"""Review one section with a local, pinned model on the hosted runner."""
import json
import os
from pathlib import Path

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL = "Qwen/Qwen2.5-1.5B-Instruct"
REVISION = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
unit = os.environ.get("WORKBOOK_CHAPTER") or "Bound"
path = Path(f"docs/{unit.lower()}.md")
section = path.read_text().split("## 독립 실습\n", 1)[1].split("\n## ", 1)[0].strip()
tokenizer = AutoTokenizer.from_pretrained(MODEL, revision=REVISION)
model = AutoModelForCausalLM.from_pretrained(
    MODEL, revision=REVISION, torch_dtype=torch.bfloat16, low_cpu_mem_usage=True,
    use_safetensors=True,
)
reference = {
    "url": "https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf",
    "chapters": ["6.4.6–8, pp. 303–305 (options, vectors, finite sets)",
                 "8.1.10, p. 377 (dependent functions)"],
    "scope": "Author PDF compiled 2026-12-03, checked by editor. The Lean program is original.",
}
sections = {
    'Soundness': '8.1.5–11',
    'Checker': '4.4.5, 8.1.10',
    'Universes': '8.2.1, 8.2.3–4',
    'Conversion': '8.1.4, 8.1.7',
    'Products': '8.1.2, 8.1.6, 8.1.10',
    'Cube': '8.1.10 (comparison); cube: Nederpelt and Geuvers 6.2',
    'SystemF': '8.1.10 (comparison); primary System F source: TAPL 23.3',
    'Normalization': '4.2.5',
    "Signals": "1.4.3, Fig. 1.1, p. 35 (workbook uses Boolean literals and the three if rules; figure also includes integer addition and comparison); 3.2.5, p. 123 (beta paths)", "Binding": "3.1.4, 3.6.2", "Typing": "4.1.2–5",
    "Transport": "4.1.5", "Safety": "1.4.3, 4.1.8", "Inference": "4.1.6",
}
if unit in sections:
    reference["chapters"] = [sections[unit]]
lean_source = Path(f"docs/start/{unit}.lean").read_text()
context = path.read_text() + "\nSTART FILE\n" + lean_source + "\nEDITOR READING NOTES\n" + str(reference)
focus = (
    "Compare firstTick, noShortcut and deterministic with the two-step example. "
    if unit == "Signals" else
    "Compare the worked example and counterexample with the public proof goals. "
    if unit != "Bound" else
    "Compare the universal lookup_some contract and boundary cases (n=0 and i=n) with the Lean starter. "
)
messages = [
    {"role": "system", "content": "Review a Korean Lean 4 exercise for a beginner. "
     "Return one specific suggestion supported by a short exact quote and a step number. "
     + focus + "Check the alignment of the exercise steps and the declarations. Cite a declaration or #eval line. Do not attribute workbook exercises to the textbook author. "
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
    "model": MODEL, "revision": REVISION, "location": f"{path} / 독립 실습",
    "reference": reference, "starter": lean_source, "excerpt": section,
    "limits": "One chapter excerpt and starter; model cannot run Lean or verify external pages.", "response": answer,
}, ensure_ascii=False, indent=2) + "\n")
