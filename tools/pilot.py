"""Generate a Korean editorial suggestion with quoted manuscript and Lean evidence."""
import json
from pathlib import Path
import re

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

from editorial_intake import MODEL, REVISION

path = Path("report.json")
report = json.loads(path.read_text())
body, hint, solution, starter, reference = report.pop("sources").items()
# Checkpoint explanations and the full start/solution signatures are available
# even when an exercise appears late in a chapter or inside a mutual block.
def signatures(source):
    pattern = r"(?ms)^[ \t]*(?:private +)?(?:theorem|def|inductive) +[\w']+.*?(?= :=| where|^\s*\||\Z)"
    return [m.group().strip() for m in re.finditer(pattern, source)]


evidence = {"manuscript": dict([body, hint, solution]), "starter": starter[1],
            "declarations": signatures(reference[1])}
# Ask about one Korean paragraph grounded in the current checkpoint, rather
# than inviting the model to mistake source code for a manuscript sentence.
paragraphs = solution[1].split("## 확인 문제 복기")[-1].split("```")[0].strip().split("\n\n")
sentence = paragraphs[-1]
declaration = evidence["declarations"][-1]
prompt = ("한국어 편집자 역할이다. 아래 한국어 문장을 선언에 비추어 더 명확하게 다시 쓰고 이유를 설명한다. "
          "JSON 객체 하나만 출력한다. 필드 replacement와 reason에 각각 다른 한국어 문장을 넣는다. "
          "코드 블록을 출력하지 않는다.\n원문: " + sentence + "\n대응 선언: " + declaration +
          "\n시작 파일:\n" + starter[1] + "\n장 원고:\n" + body[1] +
          "\n단서:\n" + hint[1] + "\n풀이:\n" + solution[1])
tokenizer = AutoTokenizer.from_pretrained(MODEL, revision=REVISION)
model = AutoModelForCausalLM.from_pretrained(MODEL, revision=REVISION, torch_dtype=torch.bfloat16,
                                            low_cpu_mem_usage=True, use_safetensors=True)
messages = [{"role": "user", "content": prompt}]
inputs = tokenizer(tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True),
                   return_tensors="pt")
with torch.inference_mode():
    ids = model.generate(**inputs, max_new_tokens=300, do_sample=False)
answer = tokenizer.decode(ids[0, inputs.input_ids.shape[1]:], skip_special_tokens=True).strip()
if not answer:
    raise ValueError("empty model response")
proposal = None
try:
    parsed = json.loads(answer.strip().removeprefix("```json").removesuffix("```").strip())
    replacement, reason = parsed["replacement"].strip(), parsed["reason"].strip()
    if (all(re.search(r"[가-힣]{2}", field) for field in (replacement, reason))
            and replacement != sentence and reason != replacement
            and not any("theorem " in field or "```" in field for field in (replacement, reason))):
        proposal = {"quote": sentence, "declaration": declaration, "replacement": replacement, "reason": reason}
except (ValueError, KeyError, TypeError, AttributeError):
    pass
report.update(status="편집자 대조 대기" if proposal else "형식·언어 검사 기각",
              evidence=evidence, target=sentence, declaration=declaration, proposal=proposal, response=answer)
path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
