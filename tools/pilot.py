"""Review one section with a local, pinned model on the hosted runner."""
import json
import os
from pathlib import Path

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL = "Qwen/Qwen2.5-1.5B-Instruct"
REVISION = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
path = Path("docs/slots.md")
section = path.read_text().split("## 실습\n", 1)[1].split("\n## ", 1)[0].strip()
tokenizer = AutoTokenizer.from_pretrained(MODEL, revision=REVISION)
model = AutoModelForCausalLM.from_pretrained(
    MODEL, revision=REVISION, torch_dtype=torch.bfloat16, low_cpu_mem_usage=True,
    use_safetensors=True,
)
reference = {
    "url": "https://mitpress.ublish.com/book/the-little-typer",
    "chapters": ["6. Precisely How Many? (pg. 128)",
                 "14. There’s Safety in Numbers (pg. 294)"],
    "scope": "Publisher TOC checked during editing. Titles and start pages only.",
}
lean_source = Path("docs/start/Slots.lean").read_text()
context = path.read_text() + "\nSTART FILE\n" + lean_source + "\nPUBLISHER TOC\n" + str(reference)
messages = [
    {"role": "system", "content": "Review a Korean Lean 4 exercise for a beginner. "
     "Return one specific suggestion supported by a short exact quote and a step number. "
     "Compare chapter references with the provided publisher TOC and exercise instructions with the Lean starter. Cite the specific text or code you checked. "
     "If the excerpt needs no change, say so. Answer in English."},
    {"role": "user", "content": context},
]
prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
inputs = tokenizer(prompt, return_tensors="pt")
with torch.inference_mode():
    ids = model.generate(**inputs, max_new_tokens=240, do_sample=False)
answer = tokenizer.decode(ids[0, inputs.input_ids.shape[1]:], skip_special_tokens=True).strip()
if not answer:
    raise ValueError("empty model response")
Path("report.json").write_text(json.dumps({
    "sha": os.environ["GITHUB_SHA"], "event": os.environ["GITHUB_EVENT_NAME"],
    "model": MODEL, "revision": REVISION, "location": "docs/slots.md / 실습",
    "reference": reference, "starter": lean_source, "excerpt": section,
    "limits": "One chapter excerpt and starter; model cannot run Lean or verify external pages.", "response": answer,
}, ensure_ascii=False, indent=2) + "\n")
