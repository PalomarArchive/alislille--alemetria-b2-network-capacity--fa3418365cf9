# Точная двоичная пропускная способность двухуровневой сети B₂ в сценарии A.2

A.V.Blinkova · Проект «Алеметрия»

Студентка направления «Социология», Российский университет дружбы народов (РУДН), Москва, Россия / Sociology student, RUDN University, Moscow, Russia. The Alemetria project is independent research; the author’s affiliation does not imply institutional endorsement.

## Аннотация

Алеметрия исследует сохранение различий, необходимых для обоснования социологического вывода. Г. С. Батыгин (1986, с. 6–7) обособлял переходы от факта к закономерности и от факта вместе с закономерностью к действию; Г. И. Саганенко (1994, с. 5–22) — общие и предметно-специфические условия обоснованности. В концепции Ю. Н. Толстовой (2018, с. 39–40; DOI: 10.31857/S013216250003164-3), развитие которой анализирует Н. С. Бабич (2026, с. 189–190; DOI: 10.19181/4m.2026.35.2.6), измерение связывается с моделью наблюдаемого явления. Исследование привело к теореме о сохранении решений (DOI: 10.5281/zenodo.25166011), а затем к критерию возможности точной классификации при искажениях по семейству достаточных наблюдений (сопутствующая работа «Математические границы обоснованности исследовательских выводов при изменении исходных данных»).

Если разным исходным ситуациям соответствует общий возможный результат наблюдения, гарантированно различить ситуации нельзя. Отсюда возник вопрос: сколько сообщений остается гарантированно различимым при локальных искажениях в заданной сети? Сетевая теорема доказана самостоятельно, не выводится из предыдущих теорем Алеметрии и не является эмпирическим доказательством.

Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani и Julia Shapiro («Multishot Capacity of Networks with Restricted Adversaries», 2025, §5.2, таблица 2; DOI: 10.48550/arXiv.2506.03361) поставили задачу многократной пропускной способности семейства B_s в сценарии A.2. Решен частный двоичный случай B₂: два узла без памяти преобразуют соответственно 1 входной бит в 1 защищенный выходной и 3 входных бита в 2 защищенных выходных бита; не более одного измененного бита на выходе источника в каждом раунде с изменяемым положением ошибки, без обратной связи.

Для каждой фиксированной пары функций узлов граф различимости двудолен: две вершины смежны тогда и только тогда, когда множества их возможных выходов не пересекаются. Верхняя граница числа безошибочно различимых сообщений за n раундов охватывает все заранее заданные расписания функций и произвольные совместные коды на всем блоке. Точный максимум 2ⁿ (один бит на раунд при любом положительном n), достигается постоянной парой функций.

Однораундовое двоичное значение 2 уже установлено Sascha Kurz (arXiv:2212.00060v3, §4); Hojny, Kılıç, Kurz и Ravagnani (2026, §3.1, предложение 3.3) дают однораундовые нижние оценки той же топологии при размерах алфавита 4 и 5. Вклад — двудольность и универсальная многократная верхняя граница, не однораундовое значение или повторение кода. Результат ограничен двоичной B₂ в A.2, не охватывает все B_s, сеть Butterfly, сценарий A.1 или другие размеры алфавита.

A.V.Blinkova сформулировала проблему обоснованности социологического вывода при неполных или искаженных наблюдениях и разработала методологические требования Алеметрии. Исследование сохранения решений и классификации привело к вопросу о различимости при передаче с локальными ошибками. Автор интерпретировала результат социологически; исходная сетевая задача принадлежит Cotardo и соавторам.

ИИ (ChatGPT) заменил перебор доказательством двудольности графов различимости и получил верхнюю границу для любого числа раундов на основе последовательностей цветов. Эти шаги вошли в решение; ИИ использовался для формализации в Lean и проверки.

## Abstract

Alemetria investigates the preservation of distinctions needed to justify sociological conclusions. G. S. Batygin (1986, pp. 6–7) distinguished transitions from facts to regularities and from facts together with regularities to actions; G. I. Saganenko (1994, pp. 5–22) distinguished general and domain-specific conditions of justification. Yu. N. Tolstova (2018, pp. 39–40; DOI: 10.31857/S013216250003164-3), whose approach is examined by N. S. Babich (2026, pp. 189–190; DOI: 10.19181/4m.2026.35.2.6), relates measurement to a model of the observed phenomenon. The investigation led to Decision Preservation (DOI: 10.5281/zenodo.25166011) and then to a criterion for determining from sufficient observation families whether exact classification survives distortions (companion formalization “Mathematical limits of justified research conclusions under altered input data”).

When different initial situations share a possible observation, their distinction cannot be guaranteed. This motivates the question: how many messages remain guaranteed distinguishable under local distortions in a prescribed network? The network theorem is proved independently, is not deduced from earlier Alemetria theorems, and does not constitute empirical validation.

Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani and Julia Shapiro (“Multishot Capacity of Networks with Restricted Adversaries”, 2025, §5.2, Table 2; DOI: 10.48550/arXiv.2506.03361) posed the multishot capacity question for family B_s under A.2. We solve its binary B₂ subcase: two memoryless relays map one input bit to one protected output bit and three input bits to two protected output bits, respectively; at most one source-output bit altered per round with varying error location, and no feedback.

The distinguishability graph is bipartite for each fixed relay-function pair: two vertices are adjacent exactly when their possible-output sets are disjoint. The bound on zero-error messages over n rounds covers every prescribed encoder schedule and arbitrary joint block codes. The exact maximum is 2ⁿ (one bit per round for every positive n), attained by a stationary pair of functions.

The binary one-shot value 2 was already established by Sascha Kurz (arXiv:2212.00060v3, §4); Hojny, Kılıç, Kurz and Ravagnani (2026, §3.1, Proposition 3.3) give one-shot lower bounds for alphabet sizes 4 and 5 in the same topology. The contributions are bipartiteness and the universal multishot upper bound, not the one-shot value or code repetition. The result is restricted to binary B₂ under A.2, not the full B_s family, Butterfly, scenario A.1 or other alphabet sizes.

A.V.Blinkova formulated the problem of justifying sociological conclusions under incomplete or distorted observations and developed Alemetria’s methodological requirements. Research on decision preservation and classification led to the question of distinguishability under local transmission errors. The author interpreted the result sociologically; the original network problem is due to Cotardo et al.

AI (ChatGPT) replaced enumeration with a proof of bipartiteness of distinguishability graphs and derived an upper bound for any number of rounds from color sequences. These steps were retained; AI assisted Lean formalization and verification.

## Истоки и границы интерпретации
Толстова (2018, с. 39–40) рассматривает математическую модель в связи с теоретическим представлением об объекте, Бабич (2026, с. 189–190) обсуждает измерение как моделирование наблюдения. В настоящей работе предмет математической проверки ограничен явно названными наблюдениями и допустимыми изменениями. Работы социологов задают вопрос, но не являются доказательствами, рецензиями или свидетельствами о первенстве.

В B₂ эта связь мотивационная: в модели проверяется различимость сообщений, а не утверждение о респондентах.

https://doi.org/10.31857/S013216250003164-3 · https://doi.org/10.19181/4m.2026.35.2.6

## Scope and evidence
B2.theorem1 in Coloring.lean (archive src/Coloring.lean); B2.exact_multishot and B2.paper in Result.lean (archive src/Result.lean). The candidate Solution.lean imports Result, which imports the substantive proof modules. All three are selected targets.
Related mathematical literature: https://arxiv.org/abs/2506.03361

Lean checks the formal statements, not their empirical adequacy or novelty; no human peer review is implied.

## Mathematical background
- Multishot Capacity of Networks with Restricted Adversaries: https://doi.org/10.48550/arXiv.2506.03361
- Capacity of Non-Separable Networks with Restricted Adversaries: https://doi.org/10.48550/arXiv.2603.08246
- Multishot Capacity of Adversarial Networks: https://vtechworks.lib.vt.edu/bitstreams/fdc96e33-2147-42c8-96a6-e20f2e236aa8/download

The binary one-shot value 2 and its repeated lower bound are not claimed as new. Compare S. Kurz, table giving σ(N₂,2)=2 (https://arxiv.org/html/2212.00060v3#S4). The multishot upper bound for arbitrary round-dependent schedules and bipartiteness for every relay pair are the claims for review. The one-shot graph in this submission is the graph of distinguishability; reversing its edges changes the assertion.

# B₂: Библиографическое сопоставление

Hojny, C.; Kılıç, A. B.; Kurz, S.; Ravagnani, A. Capacity of Non-Separable Networks with Restricted Adversaries. arXiv:2603.08246v1, 9 March 2026. https://arxiv.org/html/2603.08246v1#S3.SS1 ; accompanying program https://github.com/christopherhojny/supplement_network_codes .
По независимой проверке Sol Ultra, раздел 3.1 и Proposition 3.3 рассматривают ту же топологию. Сопоставленный результат §3.1 не устанавливает общей верхней границы для произвольного числа раундов A.2 или двудольности всех двоичных графов различимости; Prop.3.3 относится к однораундовым нижним оценкам при q=4,5. Это сопоставление конкретных источников, не заключение о мировом приоритете.
Вместе с Kurz (однораундовое значение 2 уже известно) и Cotardo et al. (2025) этот источник очерчивает границы предлагаемой регистрации: только доказанная двудольность для каждого двоичного локального кодирования и верхняя граница для всех заранее заданных расписаний.

EN: Hojny et al. (2026, §3.1 and Proposition 3.3) study the same network topology and establish one-shot lower bounds for alphabet sizes 4 and 5 in the cited proposition. The cited result should not be conflated with the binary all-round A.2 upper bound or universal bipartiteness claimed in the present formalization. The latter are the selected mathematical claims for registry review, not assertions of historical priority.

Related public checks also considered general graph-capacity developments (Chen et al., https://arxiv.org/html/2612.24294v1), existing odd-cycle capacity formalizations (https://github.com/spectra-research/shannon-capacity-lean). These are not treated as equivalent network results.

## Scientific scope / граница самостоятельного результата
Вклад ограничен двоичной сетью B₂ и сценарием A.2 без памяти промежуточных узлов и без обратной связи. Cotardo и соавторы (2025, §5.2, Table 2) отмечают A.2 как открытую для семейства B_s; это не отдельно решённая Butterfly. Однораундовый двоичный случай уже установлен Kurz, а повторение даёт нижнюю оценку; рассматриваемый здесь вклад — верхняя граница для всех n и заранее выбранных расписаний, а также двудольность для каждой пары локальных функций.

The selected claim is restricted to the binary B₂ topology in A.2, with memoryless relay nodes and without feedback. Cotardo et al. (2025, §5.2, Table 2) mark the B_s family A.2 as unknown; the separately treated Butterfly is another network. Kurz already gives the binary one-shot value and repetition gives the lower bound. The selected contribution is the all-block-length upper bound for any prescribed schedule and bipartiteness for every fixed pair of relay functions.

Literature review is necessarily limited. No claim of worldwide priority or human peer review is made.

## Exact statement and proof provenance
Источник передаёт 1+3 бита двум промежуточным узлам, выходы которых составляют 1+2 защищённых бита. Меняется не более одного бита первого уровня в каждом раунде. Код может совместно кодировать весь блок из n раундов: независимая факторизация внешнего кода не требуется. Граф различимости (смежность означает непересечение множеств возможных выходов) двудолен для каждой фиксированной пары функций. Верхняя граница охватывает все заранее заданные расписания; одной постоянной пары достаточно для её достижения.

The source sends 1+3 bits to two intermediate nodes with 1+2 protected output bits. At most one first-layer bit is altered per round. The outer code may jointly encode the entire block, without product factorization. The distinguishability graph (adjacency means disjoint possible-output sets, not confusability) is bipartite for every fixed pair of relay functions. The upper bound covers all preassigned schedules; a single stationary pair suffices for equality.

The mathematical result is documented in the author’s private manuscript and proof archive.

The proposed entry is intended as the first public presentation of the selected result; it is based on the private proof archive identified above. This does not establish historical priority. Source relationships distinguish published antecedents from the selected proof.

25 shared definitions/abbreviations and all 3 selected statements checked against the archive; nine substantive proof modules were unchanged except module interface headers. These static cross-checks are independent of the later build and of human peer review.

The precise Kurz v3 reference is §4, following Table 1: https://arxiv.org/html/2212.00060v3#S4 .

## Technical verification
An earlier independent technical replay passed on Lean 4.33.1. The source was then migrated to pinned Lean 4.37.1 and Mathlib revision 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, changing only three dependency configuration files; all eleven Lean files are byte-identical. The clean strict Lake build of Solution passed with zero warnings. Challenge was built separately, with only three intentional statement-placeholder warnings. All three selected Challenge/Solution type printouts matched byte for byte and matched the earlier technical replay. All ten Solution modules replayed separately, and fresh kernel replay passed (exit 0). All 75 theorem axiom reports used only Classical.choice, Quot.sound or propext; 74 axiom sets match the earlier reports exactly, and one unselected auxiliary theorem (B2.gapSign_recoverable) additionally depends on the already permitted Classical.choice under the new dependency versions. The final documentation-only integration preserves the exact migrated proof, pin and Comparator configuration bytes. Comparator was not run because the local standard bubblewrap isolation probe failed with NETLINK_ROUTE permission error; no bypass. Official Palomar preflight and acceptance have not occurred. No human peer review or worldwide priority is claimed.

Ordinary reproducibility uses the pinned Lake environment; build Challenge and Solution in separate reviewed environments, restore official pinned dependencies, and use the exact comparator.json selection. No local or official Comparator success is claimed.

### Социологические первоисточники / sociological background

- Г. С. Батыгин, «Обоснование научного вывода в прикладной социологии» (М.: Наука, 1986). https://www.isras.ru/index.php?id=6011&page_id=1198&printmode=
- Ю. Н. Толстова, 2018, с. 39–40. https://doi.org/10.31857/S013216250003164-3
- Н. С. Бабич, 2026, с. 189–190. https://doi.org/10.19181/4m.2026.35.2.6

Первичный скан Батыгина, с. 6–7: https://www.isras.ru/files/File/publ/Scan_2018/Batygin_Obosnovanie_naucnogo_vyvoda_1986.pdf#page=6

Г. И. Саганенко, «Структура эмпирического результата в социологии и проблема его надежности», 1994, №3–4, с. 5–22. https://www.isras.ru/index.php?id=3850&jn=72&l=&page_id=2384 ; оригинал с.5 https://www.soc4m.ru/index.php/soc4m/article/download/3850/3598/#page=1

Рабочие официальные карточки / official bibliographic records: Толстова 2018: https://www.socis.isras.ru/index.php?at=a&id=7458&page_id=453&pid= ; Бабич 2026: https://soc4m.ru/index.php/soc4m/article/view/SCPQYW . Указанные DOI сохранены.

Бабич, первичный PDF, печатные с.189–190: https://soc4m.ru/index.php/soc4m/article/download/SCPQYW/9523/#page=9
Cotardo et al., §5.2/Table 2, exact arXiv v1: https://arxiv.org/html/2506.03361v1#S5.SS2

## Research provenance
Earlier preprint: «Точный порядок локального сравнения двоичных таблиц при ограниченном бюджете ошибок» (The Exact Order of Local Comparison of Binary Tables under a Bounded Error Budget), https://doi.org/10.5281/zenodo.25166011 ; software/code publication: Alemetria: Decision Preservation, https://doi.org/10.5281/zenodo.25617040 ; Palomar PALOMAR-2026-12-24-000320 v1. Companion work: Mathematical limits of justified research conclusions under altered input data, source code at https://github.com/alislille/alemetria-conclusions-under-data-errors/tree/f5cdf9f4fa79ae0d473edda037de959c2f2a7541 . Palomar registration and DOI are pending. This is a research-development link, not a proof dependence on the companion theorem.

## License and external dependencies

Original author-controlled material in this candidate is designated **CC-BY-NC-4.0**, Creative Commons Attribution-NonCommercial 4.0 International. The complete unmodified legal text is in `LICENSE`; canonical deed: https://creativecommons.org/licenses/by-nc/4.0/ . Earlier Apache-2.0 publications are unaffected. Any historical source comment stating that no new license had been granted records the status of the earlier private archive, not the license of this release. The license applies only to rights controlled by the author in the material, not to independent use of mathematical ideas.

External pinned dependencies are not vendored or relicensed: Mathlib and its Apache-2.0 dependencies, and Lean4 CLI under MIT, retain their own licenses and notices at the pinned upstream repositories listed in `lake-manifest.json`.


## Подробные математические условия и границы / Detailed mathematical conditions and scope

Общий принцип состоит в следующем: если разные исходные ситуации допускают один и тот же наблюдаемый результат, по этому результату нельзя гарантированно различить ситуации. Исследуя границы этого принципа при локальных искажениях, мы обратились к открытой задаче: сколько исходных сообщений может оставаться гарантированно различимым после передачи через заданную сеть? Теорема о сети не выводится формально из предыдущих теорем Алеметрии: она доказана самостоятельно.

Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani и Julia Shapiro в работе «Multishot Capacity of Networks with Restricted Adversaries» (2025, §5.2, таблица 2; DOI: 10.48550/arXiv.2506.03361) отметили как открытую задачу определения многократной пропускной способности семейства сетей B_s в сценарии A.2. В настоящей работе решен ее частный случай — двоичная двухуровневая сеть B₂. Источник передает 1+3 бита двум промежуточным узлам без памяти, имеющим 1+2 защищенных выходных бита. В каждом раунде допускается изменение не более одного бита на выходе источника; его положение может меняться от раунда к раунду. Обратная связь отсутствует.

Доказано, что граф различимости для каждой фиксированной пары функций промежуточных узлов двудолен. Из этого получена верхняя граница числа сообщений, различимых без ошибки за n раундов, для любых заранее выбранных расписаний функций и произвольных совместных кодов на всем блоке. Точный максимум составляет 2ⁿ, то есть один бит на раунд при любом положительном n; для достижения границы достаточно постоянной пары функций.

Однораундовое двоичное значение 2 уже установлено Sascha Kurz (arXiv:2212.00060v3, §4); Hojny, Kılıç, Kurz и Ravagnani (2026, §3.1, предложение 3.3) рассматривают ту же топологию и дают однораундовые нижние оценки для алфавитов размера 4 и 5. Здесь доказаны двудольность и универсальная многократная верхняя граница, а не новизна однораундового значения или повторения кода. Результат ограничен двоичной B₂ в сценарии A.2; он не распространяется на все семейство B_s или отдельно рассматриваемую сеть Butterfly. Связь с социологией состоит в происхождении вопроса о сохранении различимости, а не в выведении сетевой теоремы из эмпирических социологических предпосылок.

The common principle is that different initial situations cannot be reliably distinguished when they allow the same possible observation. Investigating the limits of this principle under local distortions led to an open question: what is the maximum number of source messages that remain guaranteed distinguishable after transmission through a prescribed network? The network theorem is proved independently; it is not a formal consequence of the earlier Alemetria theorems.

Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani and Julia Shapiro, “Multishot Capacity of Networks with Restricted Adversaries” (2025, §5.2, Table 2; DOI: 10.48550/arXiv.2506.03361), identify the multishot capacity of the B_s network family under scenario A.2 as an open question. The present work solves its binary two-level B₂ subcase. The source sends 1+3 bits to two memoryless intermediate nodes with 1+2 protected output bits. At most one source-output bit can change per round, and its location may vary between rounds. No feedback is allowed.

We prove that the distinguishability graph is bipartite for every fixed pair of relay functions. This yields an upper bound on the number of zero-error messages over n rounds for every prescribed encoder schedule and arbitrary joint block codes. The exact maximum is 2ⁿ, or one bit per round for every positive n; a stationary pair of functions suffices for equality.

The binary one-shot value 2 was already established by Sascha Kurz (arXiv:2212.00060v3, §4). Hojny, Kılıç, Kurz and Ravagnani (2026, §3.1, Proposition 3.3) address the same topology with one-shot lower bounds for alphabet sizes 4 and 5. The selected contributions are bipartiteness and the universal multishot upper bound, not the novelty of the one-shot value or code repetition. The result is restricted to binary B₂ under A.2, not the entire B_s family or the distinct Butterfly network. Sociology motivates the question of preserved distinguishability; the network theorem is not a formal consequence of empirical sociological premises.
