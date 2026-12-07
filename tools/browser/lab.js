const field = document.querySelector("#source");
const run = document.querySelector("#run");
const statusLine = document.querySelector("#status");
const grade = document.querySelector("#grade");
const download = document.querySelector("#download");
let unit;
let revision;
let dirty = false;
field.oninput = () => { dirty = true; statusLine.textContent = "저장 전"; };
window.addEventListener("beforeunload", event => { if (dirty) event.preventDefault(); });
async function load() {
  const response = await fetch("source");
  if (!response.ok) throw Error("실습 사본을 읽지 못했습니다.");
  const data = await response.json();
  document.querySelector("#unit").textContent = data.unit + " · 로컬 Lean " + data.version;
  revision = data.revision;
  field.value = data.source;
  unit = data.unit;
  grade.hidden = !data.graded;
  download.disabled = false;
  field.disabled = run.disabled = false;
}
async function check(endpoint) {
  grade.disabled = run.disabled = field.readOnly = true;
  statusLine.textContent = "검사 중";
  try {
    const response = await fetch(endpoint, {method: "POST", headers: {"Content-Type": "application/json"},
      body: JSON.stringify({revision, source: field.value})});
    if (response.status === 423) throw Error("다른 편집기에서 검사 중입니다. 입력은 그대로 있습니다. 잠시 뒤 다시 눌러 주세요.");
    if (response.status === 409) throw Error("다른 편집기가 파일을 바꿨습니다. 입력을 복사한 뒤 새로 열어 주세요.");
    if (!response.ok) throw Error("검사 요청에 실패했습니다.");
    const data = await response.json();
    revision = data.revision;
    dirty = false;
    statusLine.textContent = "수정본 저장 완료";
    document.querySelector("#diagnostic").textContent = data.diagnostic;
  } catch (error) { statusLine.textContent = error.message; }
  finally { grade.disabled = run.disabled = field.readOnly = false; }
}
run.onclick = () => check("check");
grade.onclick = () => check("grade");
download.onclick = () => {
  const link = document.createElement("a");
  const url = URL.createObjectURL(new Blob([field.value], {type: "text/plain;charset=utf-8"}));
  link.href = url;
  link.download = "Trial" + unit + ".lean";
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
};
load().catch(error => { statusLine.textContent = error.message; });
