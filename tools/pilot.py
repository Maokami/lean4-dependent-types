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
# Keep manuscript and declarations inside the prompt even for the longest units.
passages = [(name, [p for p in text.split("\n\n") if len(p) > 25 and "```" not in p][:12])
            for name, text in (body, hint, solution)]
declarations = re.findall(r"^(?:theorem|def|inductive) [\w']+[^\n]*(?:\n    [^\n]+)?",
                          reference[1], re.M)
evidence = {"passages": passages, "declarations": declarations}
prompt = ("다음은 한국어 Lean 교재의 원고와 선언이다. 설명과 선언을 대조하여 "
          "초보자가 오해할 문장 하나를 골라 원문 일부, 대응 선언 이름, 한국어 수정안과 이유를 적어라. "
          "수정할 필요가 없으면 유지 이유를 적어라.\n" + json.dumps(evidence, ensure_ascii=False))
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
report.update(status="편집자 대조 대기", evidence=evidence, response=answer)
path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
