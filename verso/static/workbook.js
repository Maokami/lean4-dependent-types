// The starter is generated from this book's Verso sources at build time and served beside the
// chapter, so the editor never reads the (private) source repository.
(() => {
  const lab = document.querySelector('.lean-lab');
  if (!lab) return;
  const {chapter, starter, project} = lab.dataset;
  const ko = document.documentElement.lang === 'ko';
  const t = (en, kr) => ko ? kr : en;
  const button = lab.querySelector('.lab-start');
  const status = lab.querySelector('.lab-status');
  button.hidden = false;
  button.addEventListener('click', async () => {
    button.disabled = true;
    status.textContent = t('Loading the starter…', '시작 파일을 불러오는 중…');
    try {
      const response = await fetch(new URL(starter, document.baseURI));
      if (!response.ok) throw new Error(starter);
      const source = await response.text();
      const url = 'https://live.lean-lang.org/#project=' + encodeURIComponent(project) + '&code=' + encodeURIComponent(source);
      const fullScreen = document.createElement('a');
      fullScreen.href = url;
      fullScreen.target = '_blank';
      fullScreen.rel = 'noopener';
      fullScreen.textContent = t('Open starter in a new tab ↗', '새 탭에서 실습 열기');
      button.after(fullScreen);
      const frame = document.createElement('iframe');
      frame.src = url;
      frame.title = t('Interactive Lean workbook, Chapter ', 'Lean 실습 편집기, ') + Number(chapter) + t('', '장');
      frame.id = 'workbook-editor';
      lab.append(frame);
      const toggle = document.createElement('button');
      toggle.type = 'button';
      toggle.className = 'lab-start';
      toggle.textContent = t('Hide editor', '편집기 접기');
      toggle.setAttribute('aria-controls', frame.id);
      toggle.setAttribute('aria-expanded', 'true');
      toggle.onclick = () => {
        frame.hidden = !frame.hidden;
        toggle.textContent = frame.hidden ? t('Show editor', '편집기 열기') : t('Hide editor', '편집기 접기');
        toggle.setAttribute('aria-expanded', String(!frame.hidden));
      };
      button.replaceWith(toggle);
      status.textContent = t('Use the editor’s download option to keep your work.', '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다.');
    } catch {
      status.textContent = t('The browser editor could not load the starter. Retry, or download the starter and check it with lean.', '시작 파일을 불러올 수 없습니다. 다시 시도하거나 시작 파일을 내려받아 lean으로 검사하세요.');
      button.disabled = false;
    }
  });
})();
