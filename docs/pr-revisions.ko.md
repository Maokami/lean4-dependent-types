# AI 제안 PR에 보완을 요청하는 방법

이 기능은 설정이 기본 브랜치 `main`에 병합된 뒤에 쓸 수 있다. 저장소 소유자 Maokami가 다음 두 종류의 열린 PR에 요청하면 **Continuous PR revision**이 같은 PR에 수정 커밋을 추가한다.

- **독자 제안 PR**(`[Reader feedback]`, 라벨 `reader proposal`)
- **한국어 번역 PR**(`[Korean translation]`)

새 PR을 만들거나 자동으로 승인하지 않는다. 사람이 만든 PR과 외부 fork PR은 대상이 아니다.

## 가장 간단한 방법: PR 댓글

PR의 **Conversation**에 새 댓글을 쓴다. 첫 줄을 `/revise`로 시작하고 바라는 변경을 구체적으로 적는다.

```text
/revise 7.2절의 유도에서 각 단계가 어떤 평가 규칙을 쓰는지 밝혀 주세요.
객체언어의 tt와 Lean의 True를 구분해 쓰고, 영어와 한국어를 함께 맞춰 주세요.
```

댓글을 쓰는 것이 곧 요청이다. 일반 질문, 봇 댓글, 댓글 편집은 AI를 실행하지 않는다. 요청을 바꾸거나 실패 뒤 다시 시도하려면 새 `/revise …` 댓글을 쓴다.

## 줄별로 검토하는 방법

1. **Files changed**에서 해당 줄의 `+`를 눌러 의견을 쓴다.
2. **Start a review**로 의견을 모은다.
3. **Review changes → Request changes → Submit review**를 누른다.

현재 커밋에 대한 소유자의 리뷰만 받는다. 제출하지 않은 Pending review나 **Comment**, **Approve** 리뷰는 수정 요청이 아니다. 리뷰 본문이 비어 있어도 줄별 의견이 있으면 읽는다. 검토 중에 PR 커밋이 바뀌면 새 커밋을 확인한 뒤 다시 요청한다.

## AI가 지키는 기준

이 교재는 Verso가 장마다 Lean 코드를 정교화하는 의존 타입 워크북이다. AI는 다음 기준을 지킨다.

- 객체언어와 Lean 메타언어를 구분한다.
- 규칙의 문맥·바인더·전제를 범위와 순서에 맞게 유지한다.
- 유도의 각 단계에 근거 규칙을 밝힌다.
- 산문의 주장을 옆의 Lean 진술과 맞춘다.
- 연습문제 힌트는 `:::disclosure`에, 답은 “Solutions and Further Reading” 절에 둔다.

독자 제안 PR에서는 영어와 이미 게시된 한국어를 함께 고치고, 번역 헤더를 다시 계산한다. 번역 PR에서는 그 장의 한국어 원고, 용어집, 용어 근거만 고친다.

## 요청 후 흐름과 관리자 역할

| 단계 | 자동 처리 | 관리자가 할 일 |
|---|---|---|
| 접수 | 작성자, 열린 PR, 같은 저장소의 봇 브랜치, 지원하는 PR 종류, 현재 head 확인 | 구체적인 수정 요청 제출 |
| 수정 | 관련 원고와 리뷰를 읽고 같은 PR에 커밋한 뒤, 실행한 검사와 남은 문제를 댓글로 설명 | 추가 요청이 없으면 기다림 |
| 검사 | **Reader feedback checks and decisions**가 최신 커밋에 **Textbook verification** 실행 | 초록색인지, 최신 커밋인지 확인 |
| 독자 제안 승인 | 자동 병합 없음 | `Translations/Ch*.lean`을 바꾸면 코드 소유자 **Approve** 후 **Merge pull request** |
| 번역 승인 | 최신 커밋 승인과 검사 성공을 확인하면 자동 squash 병합 | 초안이면 **Ready for review**를 누른 뒤 **Approve → Submit review** |
| 게시 | 병합 후 **Publish textbook**이 배포(Pages 설정 후) | 게시와 해당 문단 확인 |
| 거부 | 원래 의견과 결정 이력 보존 | 이유를 댓글로 쓰고 PR Close |

**번역 PR에서 Approve는 실제 병합 승인이다.** 의견만 전하려면 Comment를, 수정을 맡기려면 Request changes를 고른다. AI는 리뷰를 승인하거나 해제하지 않고, 대화 스레드를 해결 처리하지도 않는다.

## 막혔을 때

- **Actions → Continuous PR revision**의 각 단계에서 상태를 확인한다. 실행 전체가 초록색이어도 AI가 생략됐을 수 있다.

  | 단계 | 확인하는 것 |
  |---|---|
  | `pre_activation` | 요청 접수와 사용 가능 여부 |
  | `agent` | 실제 AI 작업 |
  | `safe_outputs` | 커밋 게시 결과 |

- `TEXTBOOK_AI_MODE=off`이거나 `ANTHROPIC_API_KEY`가 없으면 AI 호출 전에 멈추고 이유를 작업 요약에 남긴다. `/revise`는 소유자의 명시적 요청이므로 `manual`에서도 실행된다.
- PR head가 바뀌었거나 push가 실패했으면 성공으로 보지 않는다. 최신 커밋을 확인하고 새 댓글로 다시 요청한다.
- 워크플로, 의존성, 장 밖의 Lean 모듈, 시험, 배포 설정은 이 AI가 바꿀 수 없다. 오래된 브랜치를 기본 브랜치와 맞추는 일도 사람이 한다.

원격 쓰기는 gh-aw의 `push-to-pull-request-branch`(요청한 PR만, 최대 8파일·256KB)와 요청 PR 댓글 하나로 제한된다. 실행 상한은 25분, 40턴, 주 세션 USD 2, 100 AIC다. 최종 원고 판단과 병합 승인은 관리자가 한다.
