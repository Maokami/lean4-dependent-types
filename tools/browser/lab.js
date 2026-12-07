const field = document.querySelector("#source");
const run = document.querySelector("#run");
const statusLine = document.querySelector("#status");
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
  field.disabled = run.disabled = false;
}
run.onclick = async () => {
  run.disabled = field.readOnly = true;
  statusLine.textContent = "검사 중";
  try {
    const response = await fetch("check", {method: "POST", headers: {"Content-Type": "application/json"},
      body: JSON.stringify({revision, source: field.value})});
    if (response.status === 409) throw Error("다른 편집기가 파일을 바꿨습니다. 입력을 복사한 뒤 새로 열어 주세요.");
    if (!response.ok) throw Error("검사 요청에 실패했습니다.");
    const data = await response.json();
    revision = data.revision;
    dirty = false;
    statusLine.textContent = "수정본 저장 완료";
    document.querySelector("#diagnostic").textContent = data.diagnostic;
  } catch (error) { statusLine.textContent = error.message; }
  finally { run.disabled = field.readOnly = false; }
};
load().catch(error => { statusLine.textContent = error.message; });
