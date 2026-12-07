# 원서에서 무엇을 읽을까

이 실습집의 장 번호는 아래 원서의 번호와 별개다. 실습은 직접 작성했으며 원서의 코드와 연습문제를 번역해 싣지 않았다.

## 주교재 · Samuel Mimram, Program = Proof

저자가 강의 사이트에서 전체 PDF와 인쇄본 주문 경로를 제공한다. 2026-12-07 대조한 파일은 §0.10에 2026-12-03 편집본이라고 적혀 있다. 527쪽, SHA-256은 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`이다. 무료 열람 경로는 확인했고, 이 파일의 본문 번역·재배포를 포괄 허용하는 조건은 강의 페이지와 이 판본에서 확인하지 못했다. 다음 링크는 해당 판본의 쪽수 기준이다. [저자 강의실](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/) · [저자 PDF](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf)

| 원서 절과 시작 쪽 | 읽을 때 짚을 대목 | 실습집에서 할 일 |
| --- | --- | --- |
| [§0.2, 11쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11) · [§2.2, 47쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47) | 타입을 명제로 읽고 §2.2.4에서 가정으로부터 결론을 만드는 규칙을 본다. | [1장](first.md)에서 출고 명세를 쓰고 [2장](cases.md)에서 두 가지 접수 경로를 소진한다. |
| [§4.1.4, 176쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176) · [§4.1.7, 180쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=180) | 단순 타입 람다 계산의 추상화와 적용을 함의 도입·제거와 대조한다. | 1장에서 작성한 항과 전술이 어느 가정을 사용하는지 추적한다. |
| [§6.6.1–2, 316쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316) · [§8.1.4, 374쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) | 등식의 증거를 사용하는 일과 계산상 같은 항을 취급하는 일을 구별한다. | [3장](equal.md)의 변수 둘을 잇는 가설을 찾는다. |
| [§6.4.3, 300쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300) · [§6.4.5, 303쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303) | Agda의 귀납 원리에서 작은 인자에 대한 결과를 다시 쓰는 자리를 본다. | [4장](induction.md)에서 꼬리의 귀납가정으로 전체 목록의 등식을 증명한다. |
| [§6.4.6–8, 303–305쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303) · [§8.1.10, 377쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) | Agda의 유한 집합과 길이 인덱스, Π의 뒤쪽 타입에 앞 인자가 나타나는 위치를 본다. | [5장](slots.md)에서 경계를 실험하고 [6장](bound.md)에서 외부 번호의 안전한 변환을 증명한다. |

## 필요할 때 펼칠 세 책

- **Daniel P. Friedman·David Thrane Christiansen, The Little Typer**. 목록과 길이는 5장 108쪽과 6장 128쪽, 귀납에서 목표의 모양은 7장, 동등성은 8장과 16장을 골라 읽는다. 14장 294쪽은 실습집 5–6장의 유한 위치 실험과 함께 읽는다. 저자 사이트는 Pie 설치법과 정오표를 제공하고 MIT Press는 책과 목차를 제공한다. 확인한 페이지에 책 전체의 자유 재이용 허가는 없으며 출판사는 번역권과 전재 신청 절차를 안내한다. [저자 사이트](https://thelittletyper.com/) · [출판사 목차](https://mitpress.ublish.com/book/the-little-typer) · [같은 판본의 목차 PDF · ETH 도서관](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-262-53643-1_01.pdf#page=2) · [MIT Press 이용 안내](https://mitpress.mit.edu/rights-permissions/)
- **Benjamin C. Pierce, Types and Programming Languages (TAPL)**. 객체언어를 정의하고 그 언어의 평가와 타입 규칙을 대상으로 진행·보존 성질을 논증할 때 읽는다. 여기서 Lean 함수 하나가 자신의 명세를 만족함을 보이는 것과 연구 대상이 다르다. MIT Press는 인쇄본·전자책을 판매하며 확인한 페이지에 전문 재배포 허가는 없다. [출판사 도서](https://mitpress.mit.edu/9780262303828/types-and-programming-languages/) · [권리와 이용 안내](https://mitpress.mit.edu/rights-permissions/)
- **Rob Nederpelt·Herman Geuvers, Type Theory and Formal Proof: An Introduction (TTFP)**. Cambridge University Press, 2014. 실습집 1장의 함수 타입을 형식 규칙으로 다시 읽을 때는 §2.4(39쪽), 5장의 값에 의존하는 타입을 살필 때는 §5.2(105쪽)를 참고한다. 출판사가 제공하는 앞부분 PDF에서 목차와 판권면을 확인할 수 있다. 판권면은 법정 예외와 해당 단체 이용허락 계약의 범위 밖에서 책의 일부를 복제하려면 Cambridge University Press의 서면 허가가 필요하다고 명시한다. [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [판권면](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=4)

## 2장 규칙을 대조한 추가 자료

**Simon Thompson, Type Theory and Functional Programming** (Addison-Wesley, 1991). 4장 인쇄본 72쪽(논리곱 제거)과 76쪽(논리합 제거의 두 분기), 책 끝의 규칙표를 대조하며 문맥·도입·제거 판단을 종이에 쓸 때 쓴다. 저자는 절판된 원판의 PDF와 PostScript를 무료 제공한다. 공개 페이지에서는 번역·개작·재배포 허가의 세부 조건을 확인하지 못했다. [저자 배포 페이지](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/) · [4장 논리합 제거](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.pdf#page=89) · [저자 서문](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.html)
