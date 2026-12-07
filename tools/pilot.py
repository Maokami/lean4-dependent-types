"""Generate a Korean editorial suggestion with quoted manuscript and Lean evidence."""
import json
from pathlib import Path
import re

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

from editorial_intake import MODEL, REVISION
from editorial_target import declarations

path = Path("report.json")
report = json.loads(path.read_text())
body, hint, solution, starter, reference = report.pop("sources").items()
selected = report["selected"]
sentence = selected["quote"]
declaration = selected["declaration"]
evidence = {"manuscript": dict([body, hint, solution]), "starter": starter[1],
            "declarations": list(declarations(reference[1]).values())}
# Put supporting material first and end on the selected sentence, not Lean code.
prompt = ("참고 자료 · 시작 파일\n" + starter[1] + "\n장 본문\n" + body[1] +
          "\n힌트\n" + hint[1] + "\n풀이\n" + solution[1] +
          "\n위 자료에서 편집할 문장 한 곳을 골랐습니다. 대응하는 Lean 선언은 " + declaration +
          " 입니다. 다음 한국어 문단을 초보자가 이해하도록 더 명확한 한국어로 다시 쓰세요. "
          "선언은 참고만 하세요. 코드나 번역을 출력하지 마세요. "
          "수정한 문장과 수정 이유를 각각 JSON의 replacement, reason 문자열에 쓰세요.\n원문: " + sentence)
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
