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
  // With Discussions configured the menu also copies a quote for the chapter thread.
  const discussions = Boolean(panel.dataset.discussionRepoId);
  const actions = [...menu.children];
  const discussAction = discussions ? actions.splice(3, 1)[0] : null;
  const [copyAction, askAction, proposeAction, saveAction, closeAction] = actions;
  function pick(block) {
    document.querySelector('.passage-picker').click();
    block.click();
  }
  const message = dialog.querySelector('textarea');
  const subject = dialog.querySelector('input[name=subject]');
  const close = () => dialog.querySelector('.cancel').click();
  const korean = document.documentElement.lang === 'ko';
  const chapter = panel.dataset.chapter;
  try {
    // The canonical contribution terms sit next to the submit button in both editions.
    const terms = dialog.querySelector('.contribution-terms');
    check(terms && terms.nextElementSibling?.matches('footer') && terms.nextElementSibling.querySelector('.primary') &&
          (korean ? terms.textContent.includes('저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)')
                  : terms.textContent.startsWith('By submitting a contribution')), 'Contribution terms missing near submit');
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
    const discussion = document.querySelector('.discussion-panel');
    if (discussions) {
      check(discussion && !discussion.open, 'Discussion panel should start closed');
      check(!document.querySelector('.giscus script'), 'Comments requested before opening discussion');
    } else {
      check(!discussion && !document.querySelector('.giscus') && menu.children.length === 5,
        'Discussions UI rendered without its configuration');
    }
    // Every chapter offers its exercise, homework and solution sheets as standalone Lean files.
    const sheets = document.querySelectorAll('main section.sheet-panel');
    check(sheets.length === 1 && sheets[0].dataset.chapter === chapter, 'Sheet panel missing');
    const links = [...sheets[0].querySelectorAll('a[data-sheet]')];
    check(links.map(link => link.dataset.sheet).join() === 'exercise,homework,solutions', 'Sheet links missing');
    for (const link of links) {
      check(link.hasAttribute('download') &&
            link.getAttribute('href') === 'lean/' + (korean ? 'ko/' : '') + 'chapter-' + chapter + '-' + link.dataset.sheet + '.lean',
            'Sheet link points elsewhere');
      const sheet = await fetch(link.href);
      const text = sheet.ok ? await sheet.text() : '';
      check(text.startsWith('-- SPDX-License-Identifier: Apache-2.0\n'), 'Sheet file or its licence header missing');
    }
    check(!document.querySelector('details[data-kind="exercises"], .lean-lab'), 'First-edition exercise section left behind');

    // First-edition addresses (PR #58 review) open the chapter top with a notice, never a second-edition passage.
    async function visit(hash) {
      const changed = new Promise(done => window.addEventListener('hashchange', done, {once:true}));
      location.hash = hash;
      await changed;
      await new Promise(done => requestAnimationFrame(done));
    }
    const study = document.querySelector('main .study');
    const firstSource = study.dataset.repo + '/blob/' + study.dataset.firstEdition + '/verso/DTBook/' +
      (korean ? 'Translations/' : '') + 'Ch' + chapter + '.lean';
    for (const old of ['ch01-s1-p-d5ce3dcef4b6', 'ch01-s1', 'ch01-p-0123456789ab']) {
      await visit(old);
      const notices = document.querySelectorAll('.first-edition-moved');
      check(notices.length === 1 && notices[0].querySelector('a').href === firstSource &&
            notices[0].previousElementSibling === language && scrollY === 0, 'First-edition link not sent to the chapter top: ' + old);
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
    // A real DOM range exercises the drag path, which does not use the picker.
    const range = document.createRange();
    range.selectNodeContents(blocks[0]);
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    document.dispatchEvent(new Event('selectionchange'));
    check(!menu.hidden && copyAction.hash === '#' + blocks[0].id, 'Selected text lost its passage');
    askAction.click();
    const closed = new Promise(done => dialog.addEventListener('close', done, {once:true}));
    close();
    await closed;
    check(document.activeElement === blocks[0], 'Closing the composer lost the selected passage');
    getSelection().removeAllRanges();
    const publicPath = (korean ? '/ko' : '') + '/chapter-' + chapter + '/';
    let clipboard = '';
    Object.defineProperty(navigator, 'clipboard', {value: {writeText: async text => { clipboard = text; }}});
    pick(target);
    await copyAction.onclick(new Event('click'));
    check(clipboard.startsWith(panel.dataset.site) && clipboard.endsWith(publicPath + '#' + expected), 'Copy lost the edition or passage');

    if (discussions) {
      pick(target);
      await discussAction.onclick();
      check(clipboard.startsWith('> ') && clipboard.includes(publicPath + '#' + expected)
        && discussion.open && document.activeElement.id === 'chapter-discussion', 'Discussion quote did not carry its passage');
      // Opening the panel loads the comments on its toggle event.
      for (let i = 0; i < 50 && !document.querySelector('.giscus script'); i++) await new Promise(done => setTimeout(done, 100));
      const giscus = document.querySelector('.giscus script')?.dataset;
      check(giscus && giscus.repo === new URL(panel.dataset.repo).pathname.slice(1)
        && giscus.repoId === panel.dataset.discussionRepoId && giscus.categoryId === panel.dataset.discussionCategoryId
        && giscus.mapping === 'specific' && giscus.term.startsWith('Chapter ' + chapter + ' · '),
        'Chapter thread lost its repository, category or title');
      discussion.open = false;
    }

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
      const submit = dialog.querySelector('.primary');
      const consent = form.elements.consent;
      const status = dialog.querySelector('.intake-status');
      const enter = () => form.onsubmit(new Event('submit'));
      function fill(title) {
        subject.value = title;
        message.value = 'A proposed change on the selected passage.';
        message.dispatchEvent(new Event('input'));
      }
      const chapterQuestion = document.querySelector('[data-compose=question]');
      check(chapterQuestion.tagName === 'BUTTON', 'Chapter action could navigate away');
      chapterQuestion.click();
      fill('Chapter question');
      await enter();
      close();
      check(requests.length === 0, 'An unconfirmed or closed draft was sent');
      chapterQuestion.click();
      consent.click();
      answer = () => Response.json({status: 'blocked'}, {status: 503});
      await enter();
      check(!subject.disabled && message.value, 'Initial verification outage locked the draft');
      answer = () => Response.json({status: 'received', number: 240, url: repo + '/issues/240'});
      await enter();
      check(status.querySelector('a')?.textContent === '#240', 'Chapter question lacked its receipt');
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
        check(requests.length === count + 1 && submit.disabled && !status.querySelector('a'), 'Duplicate or optimistic submit');
        const sent = requests.at(-1);
        check(sent.anchor === expected && sent.mode === mode && sent.book === 'lean4-dependent-types' && sent.chapter === chapter && !('session' in sent) &&
          sent.edition === (korean ? 'ko' : 'en') && sent.quote && sent.consent && sent.title === 'Clarify the terminology',
          'Passage, chapter, edition or consent lost');
        confirm(Response.json({status: 'received', number: 241, url: repo + '/issues/241'}));
        await sending;
        check(status.querySelector('a')?.textContent === '#241', 'Confirmed receipt did not display issue number');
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
      answer = () => Response.json({status: 'not_sent', reason: 'limit'}, {status: 429});
      await enter();
      check(!status.querySelector('a') && !subject.disabled && message.value, 'Explicit rejection did not retain an editable draft');
      answer = () => { throw new Error('lost response'); };
      await enter();
      const pendingId = requests.at(-1).id;
      check(!status.querySelector('a') && subject.disabled && message.value, 'Unknown outcome did not preserve the request');
      close();
      pick(target);
      proposeAction.click();
      check(subject.value === 'Failure recovery', 'Pending draft was lost after closing');
      answer = () => Response.json({status: 'received', number: 242, url: repo + '/issues/242'});
      await enter();
      check(requests.at(-1).id === pendingId && requests.at(-1).retry && status.querySelector('a')?.textContent === '#242',
        'Recovered submission lost its original ID or receipt');
      close();
      check(opened === 0 && location.href === originalLocation, 'Submitting feedback navigated away');
    } else for (const [action, path, field, value] of [
      discussions ? [askAction, '/discussions/new', 'category', 'q-a'] : [askAction, '/issues/new', 'template', null],
      [proposeAction, '/issues/new', 'template', 'correction.md']]) {
      pick(target);
      action.click();
      subject.value = 'Clarify the terminology';
      message.value = 'A detailed account of the proposed change. '.repeat(5);
      message.dispatchEvent(new Event('input'));
      let destination;
      window.open = url => { destination = new URL(url); };
      dialog.querySelector('form').requestSubmit();
      check(destination.href.startsWith(repo + path)
        && destination.searchParams.get(field) === value
        && destination.searchParams.get('title') === '[Chapter ' + chapter + '] Clarify the terminology'
        && destination.searchParams.get('body').includes(message.value.trim())
        && destination.searchParams.get('body').includes('Chapter: ' + chapter)
        && destination.searchParams.get('body').includes(publicPath + '#' + expected),
        'GitHub handoff lost its edition or intent');
      close();
    }
    document.body.dataset.readerTest = 'passed';
  } catch (error) {
    document.body.dataset.readerTest = error.message;
  } finally {
    void fetch('/__reader-smoke-result', {method:'POST', body:document.body.dataset.readerTest});
  }
});
