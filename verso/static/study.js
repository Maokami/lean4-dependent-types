(() => {
  const panel = document.querySelector('main .study');
  if (!panel) return;
  const {chapter, tag, revision, repo, site, feeds, intakeEndpoint} = panel.dataset;
  const korean = document.documentElement.lang === 'ko';
  const t = (en, ko) => korean ? ko : en;
  const edition = korean ? 'ko/' : '';
  const main = panel.closest('main');
  const url = new URL(location.href);
  const headings = [...main.querySelectorAll('h1[id],h2[id],h3[id]')].filter(h => !panel.contains(h));
  const link = (text, href) => Object.assign(document.createElement('a'), {textContent: text, href});
  function sectionAt(node) {
    return headings.filter(h => h.contains(node) || (h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING)).pop() || headings[0];
  }
  function belongsToChapter(item) {
    // Issues filed through the reader intake Worker end with a fixed location block.
    const location = /\n\nSession: (\d{2})\n\nEdition: (?:en|ko)\n\nRevision: [a-f0-9]{40}\n\nKind: (?:question|correction)\n\n<!-- reader-intake: [\w-]{43} -->$/.exec(item.body || '');
    if (location) return location[1] === chapter;
    const field = /^(?:Chapter|Session):\s*(\d{1,2})\s*$/im.exec(item.body || '');
    if (field) return Number(field[1]) === Number(chapter);
    const page = 'chapter-' + chapter + '/';
    return item.title.startsWith('[' + tag + ']') ||
      [site + page, site + 'ko/' + page].some(address => (item.body || '').includes(address));
  }
  function itemTitle(item) {
    return item.title.startsWith('[' + tag + ']') ? item.title.slice(tag.length + 2).trim() || item.title : item.title;
  }

  // A private repository cannot be listed anonymously; the panel then links to GitHub only.
  const correctionFeed = panel.querySelector('.correction-feed');
  const api = repo.replace('https://github.com/', 'https://api.github.com/repos/');
  let correctionRequest = 0;
  async function loadCorrections() {
    if (feeds !== 'on') return;
    const request = ++correctionRequest;
    correctionFeed.setAttribute('aria-busy', 'true');
    if (!correctionFeed.textContent) correctionFeed.textContent = t('Loading feedback…', '의견 기록을 불러오는 중…');
    try {
      const items = [];
      for (let page = 1; items.length < 6; page++) {
        const response = await fetch(api + '/issues?state=all&sort=updated&direction=desc&per_page=100&page=' + page);
        if (!response.ok) throw new Error();
        const issues = await response.json();
        if (request !== correctionRequest) return;
        items.push(...issues.filter(item => !item.pull_request && belongsToChapter(item)
          && !panel.querySelector('[data-review-source="issues/' + item.number + '"]')));
        if (issues.length < 100) break;
      }
      const list = document.createElement('ul');
      for (const issue of items.slice(0, 6)) {
        const row = document.createElement('li');
        const status = document.createElement('small');
        status.textContent = issue.state === 'open' ? t('Open', '검토 중')
          : issue.state_reason === 'not_planned' ? t('Closed · see decision', '종료 · 결정 보기') : t('Closed', '종료');
        row.append(link(itemTitle(issue), issue.html_url), ' ', status);
        list.append(row);
      }
      if (list.children.length) correctionFeed.replaceChildren(list);
      else correctionFeed.textContent = panel.querySelector('.published-reviews') ? ''
        : t('No feedback yet.', '아직 의견 기록이 없습니다.');
    } catch {
      if (request === correctionRequest) correctionFeed.textContent = t('Feedback could not be loaded. Open All chapter questions and feedback to check on GitHub.', '의견 기록을 불러올 수 없습니다. GitHub에서 확인하세요.');
    } finally {
      if (request === correctionRequest) correctionFeed.setAttribute('aria-busy', 'false');
    }
  }
  const history = panel.querySelector('.feedback-progress');
  history.addEventListener('toggle', () => {
    if (history.open && !correctionRequest) loadCorrections();
  });
  // Returning from GitHub can leave the same document alive, including in the back/forward cache.
  let away = false;
  function resume() {
    if (!away || document.hidden) return;
    away = false;
    if (history.open && correctionRequest) loadCorrections();
  }
  window.addEventListener('blur', () => { away = true; });
  window.addEventListener('focus', resume);
  document.addEventListener('visibilitychange', () => { if (document.hidden) away = true; else resume(); });
  window.addEventListener('pageshow', event => { if (event.persisted) { away = true; resume(); } });

  const key = 'dt-study-notes:' + edition + chapter;
  const saved = panel.querySelector('.saved div');
  let notes = [];
  try { notes = JSON.parse(localStorage.getItem(key)) || []; } catch {}
  function persist(next) {
    try { localStorage.setItem(key, JSON.stringify(next)); notes = next; draw(); return true; }
    catch { announce(t('This browser could not save the reading note.', '이 브라우저에서 문단을 저장하지 못했습니다.')); return false; }
  }
  function draw() {
    saved.replaceChildren();
    const details = saved.closest('details');
    details.hidden = !notes.length;
    details.querySelector('summary').textContent = t('Saved on this device (', '이 기기에 저장한 문단 (') + notes.length + ')';
    if (!notes.length) saved.textContent = t('Select a passage to save it on this device.', '이 기기에 저장할 문단을 선택하세요.');
    for (const [i, note] of notes.entries()) {
      const row = document.createElement('p');
      const remove = Object.assign(document.createElement('button'), {textContent: t('Remove', '삭제'), type: 'button'});
      remove.onclick = () => persist(notes.filter((_, j) => j !== i));
      const u = new URL(url); u.hash = note.passage || note.id;
      row.append(link(note.quote, u.href), ' ', remove); saved.append(row);
    }
  }
  draw();
  const menu = document.createElement('div');
  menu.className = 'study-selection';
  menu.hidden = true;
  menu.setAttribute('role', 'group');
  menu.setAttribute('aria-label', t('Share selected passage', '선택한 문단 공유'));
  const button = label => Object.assign(document.createElement('button'), {type:'button', textContent:label});
  const copy = link(t('Copy passage link', '문단 링크 복사'), '#');
  const compose = label => intakeEndpoint ? button(label) : link(label, '#');
  const ask = compose(t('Ask a question', '질문하기'));
  const propose = compose(t('Suggest a correction', '정정 제안'));
  const save = button(t('Save on this device', '이 기기에 저장'));
  const close = button(t('Close', '닫기'));
  menu.append(copy, ask, propose, save, close);
  const status = document.createElement('div');
  status.className = 'passage-status';
  status.setAttribute('role', 'status');
  document.body.append(menu, status);
  let selected, trigger, timer;
  function announce(text) {
    clearTimeout(timer);
    status.textContent = text;
    timer = setTimeout(() => { status.textContent = ''; }, 5500);
  }
  async function write(text) {
    try { await navigator.clipboard.writeText(text); return true; }
    catch { return window.prompt(t('Copy the text below, then choose OK.', '아래 내용을 복사한 뒤 확인을 누르세요.'), text) !== null; }
  }
  function hide() {
    menu.hidden = true;
    if (trigger?.isConnected) trigger.focus({preventScroll:true});
    trigger = null;
  }
  copy.onclick = async event => {
    event.preventDefault();
    if (await write(copy.href)) { hide(); announce(t('Passage link copied.', '문단 링크를 복사했습니다.')); }
  };
  for (const [control, mode] of [[ask, 'question'], [propose, 'correction']]) {
    control.onclick = event => {
      event.preventDefault();
      hide();
      panel.dispatchEvent(new CustomEvent('compose', {detail:{mode, selected}}));
    };
  }
  save.onclick = () => {
    const exists = notes.some(note => note.passage === selected.passage && note.quote === selected.quote);
    if (!exists && !persist([...notes, selected])) return;
    hide();
    announce(exists ? t('Already saved on this device.', '이미 이 기기에 저장한 문단입니다.') : t('Passage saved on this device.', '이 기기에 문단을 저장했습니다.'));
  };
  close.onclick = hide;
  const markdownQuote = text => text.split('\n').map(line => '> ' + line).join('\n');

  function choose(block, quote) {
    status.textContent = '';
    const h = sectionAt(block);
    selected = {id:h.id, passage:block.id, quote};
    const u = new URL(edition + 'chapter-' + chapter + '/', site);
    u.hash = block.id;
    copy.href = u.href;
    if (!intakeEndpoint) {
      const context = markdownQuote(quote) + '\n\n' + u.href + '\nChapter: ' + chapter + '\nRevision: ' + revision;
      const draft = fields => repo + '/issues/new?' + new URLSearchParams({...fields, title:'[' + tag + '] ', body:context});
      ask.href = draft({});
      propose.href = draft({template:'correction.md'});
    }
    menu.hidden = false;
  }
  function blockOf(node) {
    return (node.nodeType === Node.ELEMENT_NODE ? node : node.parentElement)?.closest('[data-passage]');
  }
  function quoteOf(fragment) {
    // KaTeX renders both visual and accessible copies of a formula.
    for (const math of fragment.querySelectorAll('.katex')) {
      const tex = math.querySelector('annotation')?.textContent;
      if (tex) math.replaceWith('$' + tex + '$');
    }
    for (const br of fragment.querySelectorAll('br')) br.replaceWith('\n');
    for (const block of fragment.querySelectorAll('p,pre,li')) block.append('\n');
    return fragment.textContent.trim();
  }
  function selectionChanged() {
    const sel = getSelection();
    if (!sel.rangeCount || sel.isCollapsed) {
      if (!trigger && !menu.matches(':focus-within,:hover')) menu.hidden = true;
      return;
    }
    const range = sel.getRangeAt(0).cloneRange();
    // A selection ending inside KaTeX's visual tree still quotes the whole formula.
    const formulaAt = node => (node.nodeType === Node.ELEMENT_NODE ? node : node.parentElement)?.closest('.katex');
    const firstMath = formulaAt(range.startContainer), lastMath = formulaAt(range.endContainer);
    if (firstMath) range.setStartBefore(firstMath);
    if (lastMath) range.setEndAfter(lastMath);
    const block = blockOf(range.startContainer);
    if (!block || !blockOf(range.endContainer)) {
      if (!trigger) menu.hidden = true;
      return;
    }
    const quote = quoteOf(range.cloneContents());
    if (quote) { trigger = null; choose(block, quote); }
  }
  document.addEventListener('selectionchange', selectionChanged);

  // A picker works with a tap or keyboard when dragging over typeset math is difficult.
  const picker = panel.querySelector('.passage-picker');
  const blocks = [...main.querySelectorAll('[data-passage]')];
  let picking = false;
  function stopPicking() {
    picking = false;
    main.classList.remove('picking-passage');
    for (const block of blocks) block.removeAttribute('tabindex');
  }
  picker.onclick = () => {
    picking = true;
    main.classList.add('picking-passage');
    for (const block of blocks) block.tabIndex = 0;
    blocks[0].focus();
    announce(t('Choose a passage. Use Tab and Enter, or tap a paragraph. Escape cancels.', '문단을 누르거나 Tab으로 이동해 Enter를 누르세요. Esc로 취소합니다.'));
  };
  function pick(event) {
    if (!picking || (event.type === 'keydown' && event.key !== 'Enter' && event.key !== ' ')) return;
    const block = blockOf(event.target);
    if (!block) return;
    event.preventDefault();
    stopPicking();
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    copy.focus({preventScroll:true});
  }
  main.addEventListener('click', pick, true);
  main.addEventListener('keydown', pick);
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      if (picking) { stopPicking(); status.textContent = ''; picker.focus(); }
      if (!menu.hidden) hide();
    }
  });
})();
