// Runs on a generated chapter, with external requests disabled by the test server.
// The server opens the page at the first passage outside a folded section.
window.addEventListener('load', async () => {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  const panel = document.querySelector('.study');
  const dialog = document.querySelector('.reader-composer');
  const menu = document.querySelector('.study-selection');
  const blocks = document.querySelectorAll('main [data-passage]');
  const [copyAction, askAction, proposeAction, saveAction, closeAction] = [...menu.children];
  function pick(block) {
    document.querySelector('.passage-picker').click();
    block.click();
  }
  const message = dialog.querySelector('textarea');
  const subject = dialog.querySelector('input[name=subject]');
  const close = () => {
    if (!dialog.querySelector('.composer-receipt').hidden) {
      dialog.querySelector('.acknowledge-receipt').click();
      return;
    }
    dialog.querySelector('.cancel').click();
    if (!dialog.querySelector('.composer-close-guard').hidden) {
      dialog.querySelector('.save-draft').click();
    }
  };
  const korean = document.documentElement.lang === 'ko';
  const chapter = panel.dataset.chapter;
  try {
    const terms = dialog.querySelector('.contribution-terms');
    check(
      terms &&
        (korean
          ? terms.textContent.includes('저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)')
          : terms.textContent.startsWith('By submitting a contribution')),
      'Contribution terms missing',
    );
    const expected = location.hash.slice(1);
    const target = document.getElementById(expected);
    check(target?.matches('[data-passage]') && !target.closest('details'), 'Passage link did not resolve');
    const language = document.querySelector('main .edition-switch');
    check(language.previousElementSibling.matches('h1[id]') && !document.querySelector('header .edition-link'), 'Language switch placement');
    check(language.querySelector('[aria-current]').lang === document.documentElement.lang, 'Language switch lost the edition');
    const alternate = language.querySelector('a');
    if (!korean && alternate.pathname.endsWith('/ko/index.html')) {
      check(alternate.hash === '#ch' + chapter, 'Language switch lost the Korean contents entry');
    } else {
      check(alternate.hash === '#' + expected, 'Language switch lost the passage');
    }
    check(!document.querySelector('.feedback-progress').open, 'Chapter footer should start compact');
    check(
      !document.querySelector('.discussion-panel, .giscus, script[src*="giscus.app"]') &&
        menu.children.length === 5,
      'Retired Giscus / Discussions UI still present',
    );
    // Every chapter offers its exercise, homework and solution sheets as standalone Lean files plus workbook descriptors.
    const sheets = document.querySelectorAll('main section.sheet-panel');
    check(sheets.length === 1 && sheets[0].dataset.chapter === chapter, 'Sheet panel missing');
    const links = [...sheets[0].querySelectorAll('a[data-sheet]')];
    check(links.map(link => link.dataset.sheet).join() === 'exercise,homework,solutions', 'Sheet links missing');
    for (const link of links) {
      check(
        link.hasAttribute('download') &&
          link.getAttribute('href') ===
            'lean/' + (korean ? 'ko/' : '') + 'chapter-' + chapter + '-' + link.dataset.sheet + '.lean',
        'Sheet link points elsewhere',
      );
      const sheet = await fetch(link.href);
      const text = sheet.ok ? await sheet.text() : '';
      check(text.startsWith('-- SPDX-License-Identifier: Apache-2.0\n'), 'Sheet file or its licence header missing');
    }
    const descriptors = [...sheets[0].querySelectorAll('.sheet-workbook[data-workbook-descriptor]')];
    check(descriptors.length === 2, 'Interactive workbook descriptors missing');
    for (const wb of descriptors) {
      check(
        !wb.textContent.includes('Invalid workbook address.') &&
          !wb.textContent.includes('실습 주소가 올바르지 않습니다.') &&
          Boolean(wb.querySelector('.workbook-launch button')),
        'Workbook descriptor URL rejected on chapter page',
      );
    }
    check(!document.querySelector('details[data-kind="exercises"], .lean-lab'), 'First-edition exercise section left behind');

    // First-edition addresses open the chapter top with a notice, never a second-edition passage.
    async function visit(hash) {
      const changed = new Promise(done => window.addEventListener('hashchange', done, { once: true }));
      location.hash = hash;
      await changed;
      await new Promise(done => requestAnimationFrame(done));
    }
    const study = document.querySelector('main .study');
    const firstSource =
      study.dataset.repo +
      '/blob/' +
      study.dataset.firstEdition +
      '/verso/DTBook/' +
      (korean ? 'Translations/' : '') +
      'Ch' +
      chapter +
      '.lean';
    for (const old of ['ch01-s1-p-d5ce3dcef4b6', 'ch01-s1', 'ch01-p-0123456789ab']) {
      await visit(old);
      const notices = document.querySelectorAll('.first-edition-moved');
      check(
        notices.length === 1 &&
          notices[0].querySelector('a').href === firstSource &&
          notices[0].previousElementSibling === language &&
          scrollY === 0,
        'First-edition link not sent to the chapter top: ' + old,
      );
    }
    await visit('ch01-v2-s1-p-000000000000');
    const changedPassage = document.querySelector('.passage-moved:not(.first-edition-moved)');
    check(changedPassage && changedPassage.previousElementSibling.id === 'ch01-v2-s1', 'Changed passage did not open its section');
    document.querySelectorAll('.passage-moved').forEach(notice => notice.remove());
    await visit(expected);
    check(language.previousElementSibling.matches('h1[id]'), 'Notice left behind');

    pick(blocks[0]);
    const rect = menu.getBoundingClientRect();
    check(rect.width > 0 && rect.left >= 0 && rect.right <= innerWidth + 1, 'Passage menu overflow');
    askAction.click();
    subject.value = 'First passage';
    message.value = 'A question about the first passage';
    message.dispatchEvent(new Event('input'));
    close();
    pick(blocks[1]);
    askAction.click();
    check(message.value === '' && subject.value === '', 'Question draft leaked into another passage');
    close();
    pick(blocks[0]);
    askAction.click();
    check(subject.value === 'First passage' && message.value === 'A question about the first passage', 'Returning to the original passage lost its draft');
    close();
    pick(blocks[0]);
    saveAction.click();
    pick(blocks[0]);
    saveAction.click();
    check(document.querySelectorAll('.saved div > p').length === 1, 'Duplicate bookmark');
    pick(blocks[1]);
    closeAction.click();
    check(menu.hidden && document.activeElement === blocks[1], 'Close lost the reading position');
    const range = document.createRange();
    range.selectNodeContents(blocks[0]);
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    document.dispatchEvent(new Event('selectionchange'));
    check(!menu.hidden && copyAction.hash === '#' + blocks[0].id, 'Selected text lost its passage');
    askAction.click();
    const closed = new Promise(done => dialog.addEventListener('close', done, { once: true }));
    close();
    await closed;
    check(document.activeElement === blocks[0], 'Closing the composer lost the selected passage');
    getSelection().removeAllRanges();
    const publicPath = (korean ? '/ko' : '') + '/chapter-' + chapter + '/';
    let clipboard = '';
    Object.defineProperty(navigator, 'clipboard', { value: { writeText: async text => { clipboard = text; } } });
    pick(target);
    await copyAction.onclick(new Event('click'));
    check(clipboard.startsWith(panel.dataset.site) && clipboard.endsWith(publicPath + '#' + expected), 'Copy lost the edition or passage');

    const inline = Boolean(panel.dataset.intakeEndpoint);
    const repo = panel.dataset.repo;
    if (inline) {
      const requests = [];
      let answer;
      const fetchOriginal = fetch;
      window.fetch = async (url, init) => {
        if (url !== '/mock-intake') return fetchOriginal(url, init);
        requests.push(JSON.parse(init.body));
        return answer();
      };
      const originalLocation = location.href;
      let opened = 0;
      window.open = () => { opened++; };
      const form = dialog.querySelector('form');
      const submit = dialog.querySelector('[type=submit]');
      const consent = form.elements.consent;
      const receipt = dialog.querySelector('.composer-receipt');
      const received = number => !receipt.hidden && receipt.querySelector('h2').textContent.includes('#' + number);
      const enter = () => form.onsubmit(new Event('submit'));
      function fill(title) {
        subject.value = title;
        message.value = 'A proposed change on the selected passage.';
        message.dispatchEvent(new Event('input'));
      }
      const chapterQuestion = document.querySelector('[data-compose=question]');
      chapterQuestion.click();
      fill('Chapter question');
      await enter();
      close();
      check(requests.length === 0, 'An unconfirmed or closed draft was sent');
      chapterQuestion.click();
      consent.click();
      answer = () => Response.json({ status: 'blocked' }, { status: 503 });
      await enter();
      check(!subject.disabled && message.value, 'Initial verification outage locked the draft');
      answer = () => Response.json({ status: 'received', number: 240, url: repo + '/issues/240' });
      await enter();
      check(received(240), 'Chapter question lacked its receipt');
      close();
      chapterQuestion.click();
      check(!subject.value && !message.value, 'Submitted draft was restored again');
      close();
      for (const [action, mode] of [[askAction, 'question'], [proposeAction, 'correction']]) {
        pick(target);
        check(action.tagName === 'BUTTON', 'Passage action could navigate away');
        action.click();
        fill('Clarify the terminology');
        check(dialog.querySelector('.public-consent').getBoundingClientRect().height > 0, 'Public notice was hidden');
        consent.click();
        let confirm;
        const count = requests.length;
        answer = () => new Promise(resolve => { confirm = resolve; });
        const sending = enter();
        await enter();
        check(requests.length === count + 1 && submit.disabled && receipt.hidden, 'Duplicate or optimistic submit');
        const sent = requests.at(-1);
        check(
          sent.anchor === expected &&
            sent.mode === mode &&
            sent.book === 'lean4-dependent-types' &&
            sent.chapter === chapter &&
            !('session' in sent) &&
            sent.edition === (korean ? 'ko' : 'en') &&
            sent.quote &&
            sent.consent &&
            sent.title === 'Clarify the terminology',
          'Passage, chapter, edition or consent lost',
        );
        confirm(Response.json({ status: 'received', number: 241, url: repo + '/issues/241' }));
        await sending;
        check(received(241), 'Confirmed receipt did not display issue number');
        close();
        pick(target);
        action.click();
        check(!subject.value && !message.value, 'Confirmed draft was not cleared');
        close();
      }
      pick(target);
      proposeAction.click();
      fill('Failure recovery');
      consent.click();
      answer = () => Response.json({ status: 'not_sent', reason: 'limit' }, { status: 429 });
      await enter();
      check(receipt.hidden && !subject.disabled && message.value, 'Explicit rejection did not retain an editable draft');
      answer = () => { throw new Error('lost response'); };
      await enter();
      const pendingId = requests.at(-1).id;
      check(receipt.hidden && subject.disabled && message.value, 'Unknown outcome did not preserve the request');
      close();
      pick(target);
      proposeAction.click();
      check(subject.value === 'Failure recovery', 'Pending draft was lost after closing');
      answer = () => Response.json({ status: 'received', number: 242, url: repo + '/issues/242' });
      await enter();
      check(requests.at(-1).id === pendingId && requests.at(-1).retry && received(242),
        'Recovered submission lost its original ID or receipt');
      close();
      check(opened === 0 && location.href === originalLocation, 'Submitting feedback navigated away');
    } else {
      for (const [action, template] of [[askAction, 'question.md'], [proposeAction, 'correction.md']]) {
        pick(target);
        action.click();
        subject.value = 'Clarify the terminology';
        message.value = 'A detailed account of the proposed change. '.repeat(5);
        message.dispatchEvent(new Event('input'));
        let destination;
        window.open = url => { destination = new URL(url); };
        dialog.querySelector('form').requestSubmit();
        check(
          destination.href.startsWith(repo + '/issues/new') &&
            destination.searchParams.get('template') === template &&
            destination.searchParams.get('title') === '[Chapter ' + chapter + '] Clarify the terminology' &&
            destination.searchParams.get('body').includes(message.value.trim()) &&
            destination.searchParams.get('body').includes('Chapter: ' + chapter) &&
            destination.searchParams.get('body').includes(publicPath + '#' + expected),
          'GitHub handoff lost its edition or intent',
        );
        close();
      }
    }
    document.body.dataset.readerTest = 'passed';
  } catch (error) {
    document.body.dataset.readerTest = error.message;
  } finally {
    void fetch('/__reader-smoke-result', { method: 'POST', body: document.body.dataset.readerTest });
  }
});
