-- English SHA-256: 621434993ae99d6bf9008b2d5700af1ff3e12a55df5c94da057300e0c0c372e7
-- Terminology SHA-256: 708f34c0913703b933a95f78da7c920e3b88caaf4cf9fb702dbe1f7f9c4afd56

import VersoManual

open Verso.Genre Manual

#doc (Manual) "출처와 라이선스" =>
%%%
tag := "sources"
file := "sources"
number := false
%%%

이 책의 장 번호는 아래 문헌들의 장·절 번호와 독립적이다. 모든 연습문제와 Lean 코드는 이 책을 위해 새로 작성했으며, 인용 문헌의 코드나 연습문제를 번역하거나 복제하지 않는다. 각 장은 참고한 문헌을 해당 위치에서 밝히며, 이 페이지는 이를 문헌별로 모아 정리한다.

# 주 참고 문헌 · Samuel Mimram, Program = Proof
%%%
tag := "sources-mimram"
number := false
%%%

저자는 강의 페이지에서 전체 PDF와 인쇄본 주문 경로를 제공한다. 2026-12-07에 대조한 파일은 §0.10에서 2026-12-03 판본으로 표시되어 있으며, 총 527쪽에 SHA-256은 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`다. 무료 열람이 제공되지만 강의 페이지나 해당 판본이 본문의 일반적 번역·재배포 권한을 부여하지는 않는다. 아래 쪽수 링크는 이 판본을 가리킨다. [강의 페이지](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/) · [저자 PDF](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf)

* 3장 · [§4.2.5 “Weak normalization”, 193쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193)
* 4장 · [§8.1.4, 374쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374), [§8.1.5, 374쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374), [§§8.1.6–8.1.7, 375쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375), [§8.2.1, 380쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380), [§8.2.4, 388쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388)
* 5장 · [§8.1.10 “Rules for Π-types”, 377쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) 및 [§8.3.6 “Booleans”, 398쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=398)
* 6장 · [§6.5.8 “Σ-types”, 312쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=312) 및 [§8.3.4 “Dependent sums”, 395쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=395)
* 7장 · [§9.1.6 “Uniqueness of identity proofs”, 438쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438)
* 10장 · [§8.3.7 “Natural numbers”, 399쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=399)
* 11장 · [§3.3.2 “Confluence by parallel reduction”, 151쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=151) 및 [§8.2.2 “Subject reduction”, 382쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=382)

# 주 참고 문헌 · The Hitchhiker's Guide to Logical Verification
%%%
tag := "sources-hitchhiker"
number := false
%%%

Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl 외 공저의 2026년 판본으로, 아래 링크는 해당 판본의 강의 배포본을 가리킨다. 종이 위의 추론 규칙 제시, Lean 부호화, 그리고 그에 대한 형식 증명이라는 이 책 각 장의 전개 구성을 따랐다.

* 1장 · §6.3 및 §§9.5–9.6 (이 장이 따르는 전개 방식)
* 2장 · [§1.3, 6–7쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=16) 및 [§9.5, 137–138쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=147)
* 3장 · §6.7 (등식을 매개로 인덱스가 변수가 아닌 유도에 대해 귀납하기) 및 §9.6 (WHILE의 종료 상태)
* 4장 · §4.6 (항과 타입의 단일 문법) 및 §§12.1–12.2 (Lean의 우주와 `Prop`)
* 5장 · §4.6, 규칙 App′ 및 Fun′
* 6장 · §5.10 (`Vec α n`, 항에 의존하는 타입)
* 8장 · §10.6, 148–150쪽 (주석이 안내하는 검증 조건 생성기)
* 9장 · §10.3, 144쪽 (큰 걸음 의미론에 대한 Hoare 논리의 건전성)
* 10장 · §5.6 (자연수 귀납 증명과 `Nat.rec`)

# 추가 인용 문헌
%%%
tag := "sources-further"
number := false
%%%

* *Benjamin C. Pierce, Types and Programming Languages (TAPL).* MIT Press, 2002. [도서 페이지](https://www.cis.upenn.edu/~bcpierce/tapl/). 1장은 §3.5 “Evaluation”, 2장은 §§5.1, 5.3, 6.1–6.3, 9.1–9.3, 3장은 §8.3 “Safety = Progress + Preservation”을 참고한다.
* *Arthur Charguéraud, “The Locally Nameless Representation”.* Journal of Automated Reasoning, 2012. [§§2–3](https://www.chargueraud.org/research/2009/ln/main.pdf), 2장에서 de Bruijn 인덱스의 대안 표현으로 읽는다.
* *Masako Takahashi, “Parallel Reductions in λ-Calculus”.* Information and Computation, 1995. 5장에서 예고하고 11장에서 완전 전개(`cd`)로 형식화하여 합류성, 머리 생성자 분리, 단사성을 증명한다.
* *The Univalent Foundations Program, Homotopy Type Theory.* [도서 페이지](https://homotopytypetheory.org/book/). 7장에서 §1.12 “Identity types”, §2.3 “Type families are fibrations”, 보조정리 2.3.1을 참고한다.
* *Andres Löh, Conor McBride and Wouter Swierstra, “A Tutorial Implementation of a Dependently Typed Lambda Calculus”.* Fundamenta Informaticae, 2010. 8장은 [§§2.3–2.4, 1004–1007쪽](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=4)을 따르고, 9장은 [§5, 1029쪽](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=29)과 [§6, 1030쪽](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=30)을 인용한다.
* *David Thrane Christiansen, “Checking Dependent Types with Normalization by Evaluation: A Tutorial”.* 8장에서 정규화 기반 비교에 대해 [§5, 21–25쪽](https://davidchristiansen.dk/tutorials/implementing-types-hs.pdf#page=21)을 안내한다.
* *Jana Dunfield and Neel Krishnaswami, “Bidirectional Typing”.* ACM Computing Surveys, 2021. 9장에서 주석 가능성에 대해 [§3.2, 5쪽](https://arxiv.org/pdf/1908.05839v2#page=5)과 [§4.5.3, 12쪽](https://arxiv.org/pdf/1908.05839v2#page=12)을 인용한다.

# 이 책의 라이선스
%%%
tag := "sources-licence"
number := false
%%%

용어집과 `docs/` 아래의 운영 문서를 포함한 이 책의 영어·한국어 본문은 [크리에이티브 커먼즈 저작자표시 4.0 국제 라이선스 (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)를 따르며, 전문은 저장소의 `LICENSE-CONTENT` 파일에 있다. 원고의 모든 Lean 코드 블록, 사이트가 배포하는 Lean 연습·과제·해답 시트, Python·TypeScript·JavaScript 도구 및 GitHub 워크플로를 포함한 모든 코드는 [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)을 따르며, 전문은 `LICENSE` 파일에 있다. 본문을 재사용할 때는 “Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4” (한국어판 《만들며 배우는 의존 타입》)를 출처로 밝히고 원본 링크를 함께 제시한다.

위에 인용한 외부 저작물들은 이 책의 일부가 아니며 각자의 이용 조건을 유지한다. 이 책은 해당 문헌의 장과 쪽수를 인용하고 링크만 제공한다. 아래에 나열한 서드파티 구성 요소들도 각자의 라이선스를 유지한다. 사이트에 포함된 KaTeX 글꼴은 SIL Open Font License 1.1(저작권자 Design Science, Inc. 및 Khan Academy, 예약 글꼴 이름 `KaTeX_AMS`, `KaTeX_Main` 및 기타 `KaTeX_` 패밀리)을 따르며 고지문과 라이선스 전문은 [OFL-1.1-KaTeX-fonts.txt](OFL-1.1-KaTeX-fonts.txt)에 있다. SVG 도판에 쓰인 `PretendardVariable.woff2`(저작권자 2021 Kil Hyung-jin, 예약 글꼴 이름 `Pretendard`)와 `JuliaMono-Regular.woff2` / `JuliaMono-Bold.woff2`(저작권자 2020–2023 cormullion, 예약 글꼴 이름 `JuliaMono`) 또한 SIL Open Font License 1.1을 따른다. Pretendard, JuliaMono, elasticlunr.js(Copyright 2013 Oliver Nightingale, 2015 and 2017 Wei Song, 2017 Oliver Nightingale)를 포함한 모든 구성 요소의 전체 저작권 고지는 아래 목록을 보충하는 [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt)에 수록되어 있다. 이 파일에는 W3C ARIA Authoring Practices 콤보박스 예제에서 파생된 검색창 코드에 적용되는 W3C Software and Document License 2023 전문과 면책 조항도 함께 실려 있다.

기여(PR, 정정 제안 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 본다.

# 오픈소스 구성 요소
%%%
tag := "sources-software"
number := false
%%%

이 책은 모두 Apache License 2.0을 따르는 [Lean](https://lean-lang.org)과 [Verso](https://github.com/leanprover/verso)로 빌드된다. 생성된 사이트에는 다음 오픈소스 라이브러리 또는 그 파생 코드가 포함된다.

{licenseInfo}

또한 검색창은 [vscode-lean4](https://github.com/leanprover/vscode-lean4)의 `@leanprover/unicode-input`([Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0))을 사용한다.
