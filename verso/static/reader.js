// Verso links to directory indexes. Browsers require the filename on file: URLs.
if (location.protocol === 'file:') {
  document.addEventListener('DOMContentLoaded', () => {
    for (const link of document.querySelectorAll('a[href]')) {
      const url = new URL(link.href);
      if (url.protocol === 'file:' && url.pathname.endsWith('/')) {
        url.pathname += 'index.html';
        link.href = url.href;
      }
    }
  });
}

// Verso's mobile drawer uses a label and a hidden checkbox.
(() => {
  const toggle = document.getElementById('toggle-toc-click');
  const checkbox = document.getElementById('toggle-toc');
  if (!toggle || !checkbox) return;
  toggle.tabIndex = 0;
  toggle.setAttribute('role', 'button');
  toggle.setAttribute('aria-label', document.documentElement.lang === 'ko' ? '차례' : 'Table of contents');
  toggle.setAttribute('aria-controls', 'toc');
  const sync = () => toggle.setAttribute('aria-expanded', String(checkbox.checked));
  sync();
  checkbox.addEventListener('change', sync);
  toggle.addEventListener('keydown', event => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      toggle.click();
    }
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && checkbox.checked && toggle.getClientRects().length) {
      toggle.click();
      toggle.focus();
    }
  });
})();

// Keep the original sections, IDs and permalink links available to the table of contents.
(() => {
  if (!document.querySelector('main .study')) return;
  const alternate = document.querySelector('a.edition-link');
  function updateAlternate() {
    if (!alternate || alternate.pathname.endsWith('/ko/index.html')) return;
    const url = new URL(alternate.href);
    const question = new URL(location.href).searchParams.get('question');
    if (question) url.searchParams.set('question', question);
    const passage = document.getElementById(location.hash.slice(1));
    url.hash = passage?.dataset.currentPassage || location.hash;
    alternate.href = url.href;
  }
  updateAlternate();
  window.addEventListener('hashchange', updateAlternate);
  const disclosures = [...document.querySelectorAll('.chapter-appendix, main .reading-detail')];
  function showFirstEditionNotice() {
    const study = document.querySelector('main .study');
    const heading = document.querySelector('main h1');
    if (!study?.dataset.firstEdition || !heading) return;
    const korean = document.documentElement.lang === 'ko';
    const source = study.dataset.repo + '/blob/' + study.dataset.firstEdition + '/verso/DTBook/' +
      (korean ? 'Translations/' : '') + 'Ch' + study.dataset.chapter + '.lean';
    let notice = document.querySelector('.first-edition-moved');
    if (!notice) {
      notice = document.createElement('p');
      notice.className = 'passage-moved first-edition-moved';
      notice.setAttribute('role', 'status');
      const link = document.createElement('a');
      link.href = source;
      link.textContent = korean ? '저장소의 1판 원고' : 'the first edition\'s text';
      if (korean) {
        notice.append('1판 문단 링크라서 이 장의 처음으로 열었습니다. 2판의 같은 번호 장은 다른 내용을 다룹니다. 1판의 이 장은 ',
                      link, '에서 읽을 수 있습니다.');
      } else {
        notice.append('This link points into the first edition. The second edition\'s chapter with this number ' +
                      'covers different material, so the link opens the chapter. Read ', link, ' in the repository.');
      }
      const switcher = heading.nextElementSibling?.matches('.edition-switch') ? heading.nextElementSibling : heading;
      switcher.after(notice);
    }
    window.scrollTo(0, 0);
  }
  function reveal(hash) {
    let id;
    try { id = decodeURIComponent(hash.slice(1)); } catch { return; }
    let target = document.getElementById(id);
    if (target?.dataset.currentPassage) {
      const current = new URL(location.href);
      current.hash = target.dataset.currentPassage;
      location.replace(current.href);
      return;
    }
    if (!target && /^ch\d{2}-/.test(id) && !id.includes('-v2-')) {
      // Second-edition sections are tagged chNN-v2-sK, so chNN-sK... is a first-edition address.
      // That chapter number now holds different material: open the chapter and name the old source.
      showFirstEditionNotice();
      return;
    }
    if (!target && id.includes('-p-')) {
      const section = document.getElementById(id.split('-p-')[0].replace(/-v2$/, ''));
      if (section) {
        target = section;
        let notice = document.querySelector('.passage-moved:not(.first-edition-moved)');
        if (!notice) {
          notice = document.createElement('p');
          notice.className = 'passage-moved';
          notice.setAttribute('role', 'status');
        }
        notice.textContent = document.documentElement.lang === 'ko'
          ? '문단이 변경되어 해당 절의 처음으로 이동했습니다.'
          : 'This passage has changed. The link opens its section.';
        section.after(notice);
        section.scrollIntoView();
      }
    }
    if (target?.closest('details')) {
      for (let details = target.closest('details'); details; details = details.parentElement.closest('details')) {
        details.open = true;
      }
      target.scrollIntoView();
    }
  }
  reveal(location.hash);
  window.addEventListener('hashchange', () => reveal(location.hash));
  document.addEventListener('click', event => {
    const a = event.target.closest('a[href]');
    if (!a) return;
    const url = new URL(a.href);
    if (url.pathname === location.pathname && url.origin === location.origin && url.hash === location.hash) reveal(url.hash);
  });
  let closed = [];
  window.addEventListener('beforeprint', () => {
    closed = disclosures.filter(d => !d.open);
    closed.forEach(d => { d.open = true; });
  });
  window.addEventListener('afterprint', () => closed.forEach(d => { d.open = false; }));
})();
