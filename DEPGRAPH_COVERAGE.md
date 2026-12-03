# Stage 1 source coverage

CORPUS: sources/paper_v2.tex sha256:6da24e626bdffd815cc066e11dc20e916ca97144e7c16f3b824440be4dfe4001 ; sources/notation_alignment.md sha256:cfd44e41f2a8246154fc8fee71233941ed14aa628ee44602315c53a0b5c92e04 ; sources/turaev94_ch1.md sha256:08397e807877dde7868333e5b2b06a927d6f7cf1c4177ab2bf2b16a8a26df5c4 ; sources/turaev94_ch2.md sha256:09d00286ad1fb50823afef6216e805d6e7d8662baff74e4142e555fd22e59328 ; sources/turaev94_ch11.md sha256:9bfd3910e59a6ac322dc728d0ca0d1a1f73161bb12fd18a808bfaf6bfa901da9

Each item gives its disposition at the cited lines of the pinned text. The chapter extracts include front matter, notes, and continuations across file boundaries. Printed labels are interpreted within their own chapter. Chapter XI display IDs retain the original inventory keys. Where OCR displaced an equation label, the SOURCE locator and REASON identify the equation by its mathematical content and use in the text. The first-edition statements take precedence when the lecture abbreviates a hypothesis or normalization.

## sources/paper_v2.tex

ITEM: paper.inv.preamble
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.preamble@L1-L40
DISPOSITION: EXCLUDED
REASON: TeX metadata, macros and layout have no mathematical proof content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.abstract
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.abstract@L42-L46
DISPOSITION: EXCLUDED
REASON: Survey abstract and keywords summarize the applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.introduction
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.introduction@L48-L52
DISPOSITION: EXCLUDED
REASON: Historical account of RT2 and T94; supplies no proof beyond the pinned chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.citation.RT2-T94.127b85c10b
KIND: citation
SOURCE: sources/paper_v2.tex#paper.citation.RT2-T94.127b85c10b@L50-L50
DISPOSITION: EXCLUDED
REASON: Citation RT2, T94. Historical account of RT2 and T94; supplies no proof beyond the pinned chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.conventions
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.conventions@L54-L56
DISPOSITION: NODE II.1.4, XI.1.3
REASON: Closed oriented manifolds and links in S³ set the context. Finite rank in XI.1.3 means finite projective over K, not just finite dimensional over a field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.citation.T94.0f334810a6
KIND: citation
SOURCE: sources/paper_v2.tex#paper.citation.T94.0f334810a6@L56-L56
DISPOSITION: NODE II.1.4, XI.1.3
REASON: Citation T94. Closed oriented manifolds and links in S³ set the context. Finite rank in XI.1.3 means finite projective over K, not just finite dimensional over a field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.framing
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.framing@L58-L64
DISPOSITION: NODE I.2.1#framed-link, I.2.1, II.3.1#moves
REASON: A normal field up to homotopy gives a link framing. The Seifert longitude fixes its integer, and the blackboard convention relates the sign of a curl to the local-move picture.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.twist
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.twist@L66-L66
DISPOSITION: NODE I.1.2#twist
REASON: Framing is recorded by the twist of the object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.handle-attachment
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.handle-attachment@L68-L74
DISPOSITION: EXCLUDED
REASON: Stage 2 geometric construction of the four-dimensional 2-handlebody W_L and its closed oriented boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2cce15e652
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2cce15e652@L71-L73
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 geometric construction of the four-dimensional 2-handlebody W_L and its closed oriented boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.dehn-surgery
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.dehn-surgery@L76-L80
DISPOSITION: EXCLUDED
REASON: Identification of the integer surgery description with ∂W_L concerns the Stage 2 four-dimensional carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.5245d06abe
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.5245d06abe@L77-L79
DISPOSITION: EXCLUDED
REASON: Displayed formula. Identification of the integer surgery description with ∂W_L concerns the Stage 2 four-dimensional carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.lickorish-wallace
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.lickorish-wallace@L82-L88
DISPOSITION: EXCLUDED
REASON: Existence of a surgery presentation of all closed connected oriented 3-manifolds is not needed to evaluate a supplied framed presentation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.56181de629
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.56181de629@L84-L86
DISPOSITION: EXCLUDED
REASON: Displayed formula. Existence of a surgery presentation of all closed connected oriented 3-manifolds is not needed to evaluate a supplied framed presentation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rohlin
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.rohlin@L90-L96
DISPOSITION: EXCLUDED
REASON: Cobordism vanishing and the asserted 2-handlebody realization go beyond invariance on supplied presentations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.b0d2c299c7
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.b0d2c299c7@L92-L94
DISPOSITION: EXCLUDED
REASON: Displayed formula. Cobordism vanishing and the asserted 2-handlebody realization go beyond invariance on supplied presentations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.equivalence-remark
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.equivalence-remark@L98-L98
DISPOSITION: EXCLUDED
REASON: The comparison of the two surgery/cobordism theorems does not provide a prerequisite for forward move invariance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.kirby-generators
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.kirby-generators@L100-L106
DISPOSITION: NODE Lecture.2.3#forward-moves
REASON: Records the part concerning framed isotopy, handle slides and split ±1 moves. Homeomorphic surgeries implying related presentations is a separate Stage 2 direction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.kirby-converse
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.kirby-converse@L104-L106
DISPOSITION: EXCLUDED
REASON: Homeomorphic surgeries implying finite move equivalence is the geometric converse; the frozen bound is invariance along a supplied equivalence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.theorem.Kirby-calculus.417dc07ac8
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.theorem.Kirby-calculus.417dc07ac8@L104-L106
DISPOSITION: NODE Lecture.2.3#forward-moves
REASON: The forward implication sends a supplied sequence of moves on framed links to an orientation-preserving homeomorphism of their surgeries. The reverse implication has the separate excluded record paper.inv.kirby-converse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.kirby-picture
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.kirby-picture@L108-L112
DISPOSITION: NODE Lecture.2.3#forward-moves
REASON: The figure caption lists the local changes of presentation; it is not a proof of relative generator correspondence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.kirby-relative
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.kirby-relative@L114-L114
DISPOSITION: NODE Lecture.2.3#forward-moves
REASON: Line 114 identifies the framed band sum and the split unknot and compares generators on links. The extension carrying a colored graph is a separate application obligation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: lecture.layout.kirby
KIND: heading
SOURCE: sources/paper_v2.tex#lecture.layout.kirby@L116-L117
DISPOSITION: EXCLUDED
REASON: TeX float barrier or page break following the figure group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.ribbon-outline
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.ribbon-outline@L119-L123
DISPOSITION: EXCLUDED
REASON: The section announces the subsequent structure definitions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.monoidal
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.monoidal@L125-L136
DISPOSITION: NODE I.1.1, I.1.1#coherence
REASON: Strict diagrams suppress associators and unitors by Mac Lane coherence. Equality of arbitrary target objects, or literal identity of all normalized functor constraints, does not follow from this sentence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.7eea496b20
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.7eea496b20@L127-L129
DISPOSITION: NODE I.1.1, I.1.1#coherence
REASON: Displayed formula. Strict diagrams suppress associators and unitors by Mac Lane coherence. Equality of arbitrary target objects, or literal identity of all normalized functor constraints, does not follow from this sentence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.a57357973a
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.a57357973a@L131-L134
DISPOSITION: NODE I.1.1, I.1.1#coherence
REASON: Displayed formula. Strict diagrams suppress associators and unitors by Mac Lane coherence. Equality of arbitrary target objects, or literal identity of all normalized functor constraints, does not follow from this sentence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.braiding
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.braiding@L138-L161
DISPOSITION: NODE I.1.2#braiding
REASON: Specifies the natural crossing and the two distinct hexagons using strict order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.92c1467f8e
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.92c1467f8e@L140-L142
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. Specifies the natural crossing and the two distinct hexagons using strict order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.ee358f76cf
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.ee358f76cf@L144-L148
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. Specifies the natural crossing and the two distinct hexagons using strict order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.8835f3ae9a
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.8835f3ae9a@L149-L153
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. Specifies the natural crossing and the two distinct hexagons using strict order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2c82ca3982
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2c82ca3982@L155-L159
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. Specifies the natural crossing and the two distinct hexagons using strict order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.braiding-unit
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.braiding-unit@L163-L166
DISPOSITION: NODE I.1.2#braiding-unit
REASON: Taking both unit specializations and canceling invertible braidings gives the unit crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d5f08a9095
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d5f08a9095@L164-L166
DISPOSITION: NODE I.1.2#braiding-unit
REASON: Displayed formula. Taking both unit specializations and canceling invertible braidings gives the unit crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.braiding-yb
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.braiding-yb@L167-L173
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Categorical braid relation, as distinct from the tensor-algebra universal Yang–Baxter equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.b095f44b22
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.b095f44b22@L168-L172
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Displayed formula. Categorical braid relation, as distinct from the tensor-algebra universal Yang–Baxter equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.duality
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.duality@L175-L190
DISPOSITION: NODE I.1.3
REASON: One chosen V*, evaluation V*⊗V→1 and coevaluation 1→V⊗V* with two triangle equations. No strict double-dual equality is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2defeeea59
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2defeeea59@L177-L181
DISPOSITION: NODE I.1.3
REASON: Displayed formula. One chosen V*, evaluation V*⊗V→1 and coevaluation 1→V⊗V* with two triangle equations. No strict double-dual equality is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.22fa606870
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.22fa606870@L183-L185
DISPOSITION: NODE I.1.3
REASON: Displayed formula. One chosen V*, evaluation V*⊗V→1 and coevaluation 1→V⊗V* with two triangle equations. No strict double-dual equality is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.fb4b4f5ef1
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.fb4b4f5ef1@L186-L188
DISPOSITION: NODE I.1.3
REASON: Displayed formula. One chosen V*, evaluation V*⊗V→1 and coevaluation 1→V⊗V* with two triangle equations. No strict double-dual equality is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.ribbon
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.ribbon@L192-L210
DISPOSITION: NODE I.1.4, I.1.2#twist
REASON: Natural twist, ordered double-braiding formula, and self-duality expressed at coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e4bdb4cb4e
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e4bdb4cb4e@L194-L196
DISPOSITION: NODE I.1.4, I.1.2#twist
REASON: Displayed formula. Natural twist, ordered double-braiding formula, and self-duality expressed at coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.af23b84d01
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.af23b84d01@L198-L202
DISPOSITION: NODE I.1.4, I.1.2#twist
REASON: Displayed formula. Natural twist, ordered double-braiding formula, and self-duality expressed at coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.c179f23a38
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.c179f23a38@L204-L208
DISPOSITION: NODE I.1.4, I.1.2#twist
REASON: Displayed formula. Natural twist, ordered double-braiding formula, and self-duality expressed at coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.graph
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.graph@L212-L221
DISPOSITION: NODE I.2.1, I.2.2, RibbonCategoryStructure
REASON: Bands, annuli, coupons and their coloring; tensor order at the coupon is determined by its boundaries. Turaev distinguishes recoloring under reversal from ordinary color-preserving isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.definition.colored-ribbon-graph.4c709b92b3
KIND: definition
SOURCE: sources/paper_v2.tex#paper.definition.colored-ribbon-graph.4c709b92b3@L214-L221
DISPOSITION: NODE I.2.1, I.2.2, RibbonCategoryStructure
REASON: Definition colored ribbon graph. Bands, annuli, coupons and their coloring; tensor order at the coupon is determined by its boundaries. Turaev distinguishes recoloring under reversal from ordinary color-preserving isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.links
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.links@L223-L223
DISPOSITION: NODE I.2.1
REASON: An annular component with no coupons carries its framing and object label.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.calculus
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.calculus@L225-L238
DISPOSITION: NODE RibbonOperator, RibbonWordEvaluation
REASON: Elementary identity, signed crossing, cup, cap, twist and labeled coupon evaluations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.53f62b6c77
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.53f62b6c77@L228-L238
DISPOSITION: NODE RibbonOperator, RibbonWordEvaluation
REASON: Displayed formula. Elementary identity, signed crossing, cup, cap, twist and labeled coupon evaluations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.coupon
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.coupon@L240-L252
DISPOSITION: NODE I.2.2, I.2.3#stack
REASON: Input/output word, consecutive composition and the multi-strand coupon figures.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.c1933a7e12
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.c1933a7e12@L241-L244
DISPOSITION: NODE I.2.2, I.2.3#stack
REASON: Displayed formula. Input/output word, consecutive composition and the multi-strand coupon figures.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.horizontal
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.horizontal@L254-L259
DISPOSITION: NODE I.2.3#juxtapose, I.1.3
REASON: Tensor juxtaposition and the signed convention for dual labels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.crossing-twist
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.crossing-twist@L261-L268
DISPOSITION: NODE I.1.2#twist, RibbonOperator
REASON: Positive and negative twists give mutually inverse actions, as illustrated in the figure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.hexagon-graphic
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.hexagon-graphic@L270-L282
DISPOSITION: NODE I.1.2#braiding
REASON: The two ways of crossing past two adjacent strands are identified by the hexagon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.34721dfe7e
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.34721dfe7e@L271-L275
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. The two ways of crossing past two adjacent strands are identified by the hexagon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.braid-graphic
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.braid-graphic@L284-L298
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Three-strand Reidemeister III diagram of the categorical braid relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.be11e07750
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.be11e07750@L285-L291
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Displayed formula. Three-strand Reidemeister III diagram of the categorical braid relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.naturality
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.naturality@L300-L305
DISPOSITION: NODE I.1.2#braiding
REASON: Moving a morphism through a crossing uses braiding naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.snake
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.snake@L306-L318
DISPOSITION: NODE I.1.3
REASON: Two straightening equations and figure caption of cup/cap and crossing naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.46f08d7fb7
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.46f08d7fb7@L307-L310
DISPOSITION: NODE I.1.3
REASON: Displayed formula. Two straightening equations and figure caption of cup/cap and crossing naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: lecture.layout.moves
KIND: heading
SOURCE: sources/paper_v2.tex#lecture.layout.moves@L320-L320
DISPOSITION: EXCLUDED
REASON: TeX float barrier or page break following the figure group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.assembly
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.assembly@L322-L328
DISPOSITION: NODE RibbonGraphCompleteness, RibbonWordEvaluation, RibbonOperator
REASON: The generator/equation discussion describes independence of slicing. The first edition provides the actual completeness and operator proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: lecture.layout.coupons
KIND: heading
SOURCE: sources/paper_v2.tex#lecture.layout.coupons@L330-L330
DISPOSITION: EXCLUDED
REASON: TeX float barrier or page break following the figure group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.trace
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.trace@L332-L351
DISPOSITION: NODE I.1.3, I.1.5
REASON: Categorical trace uses d c ((θf)⊗id)b and dim(V)=tr(id_V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.cdee02e326
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.cdee02e326@L335-L338
DISPOSITION: NODE I.1.3, I.1.5
REASON: Displayed formula. Categorical trace uses d c ((θf)⊗id)b and dim(V)=tr(id_V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.5055171180
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.5055171180@L340-L347
DISPOSITION: NODE I.1.3, I.1.5
REASON: Displayed formula. Categorical trace uses d c ((θf)⊗id)b and dim(V)=tr(id_V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.3ee0c08357
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.3ee0c08357@L349-L351
DISPOSITION: NODE I.1.3, I.1.5
REASON: Displayed formula. Categorical trace uses d c ((θf)⊗id)b and dim(V)=tr(id_V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.trace-closure
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.trace-closure@L352-L355
DISPOSITION: NODE I.2.7.1, I.1.5
REASON: Loop carrying a coupon evaluates to its categorical trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.7f4ead87cb
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.7f4ead87cb@L353-L355
DISPOSITION: NODE I.2.7.1, I.1.5
REASON: Displayed formula. Loop carrying a coupon evaluates to its categorical trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.theorem.Turaev-ribbon-graph-functor.b9e6239fcc
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.theorem.Turaev-ribbon-graph-functor.b9e6239fcc@L357-L363
DISPOSITION: NODE RibbonOperator
REASON: Theorem Turaev ribbon graph functor. Asserts the operator for an arbitrary ribbon target, including its value on closed graphs. Coherence and transport still require the first-edition proof and the frozen normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.operator
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.operator@L357-L365
DISPOSITION: NODE RibbonOperator
REASON: Asserts the operator for an arbitrary ribbon target, including its value on closed graphs. Coherence and transport still require the first-edition proof and the frozen normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.40f037dc46
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.40f037dc46@L359-L361
DISPOSITION: NODE RibbonOperator
REASON: Displayed formula. Asserts the operator for an arbitrary ribbon target, including its value on closed graphs. Coherence and transport still require the first-edition proof and the frozen normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rep-overview
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.rep-overview@L367-L382
DISPOSITION: NODE XI.1.3, XI.1.3.1, XI.2.3.1, XI.3.1.1
REASON: Correspondence between Hopf data and the representation operations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rep-tensor
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.rep-tensor@L384-L391
DISPOSITION: NODE XI.1.3
REASON: Coproduct acts diagonally on tensor products.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.afcc545eaf
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.afcc545eaf@L385-L390
DISPOSITION: NODE XI.1.3
REASON: Displayed formula. Coproduct acts diagonally on tensor products.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rep-dual
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.rep-dual@L393-L405
DISPOSITION: NODE XI.1.3#dual-action, XI.1.3.1, Lecture.4#opposite-dual
REASON: The action by s fixes the specified evaluation. The opposite side acts by s⁻¹, whose existence in the quasitriangular application is provided by HopfDrinfeld.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.c3c96bc8cc
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.c3c96bc8cc@L394-L396
DISPOSITION: NODE XI.1.3#dual-action, Lecture.4#opposite-dual
REASON: Underlying K-linear dual shared by the two contragredient constructions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.041d7cfbad
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.041d7cfbad@L398-L400
DISPOSITION: NODE XI.1.3#dual-action
REASON: Action by s on the side with evaluation V*⊗V→K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.3a605e0f01
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.3a605e0f01@L402-L404
DISPOSITION: NODE Lecture.4#opposite-dual
REASON: The opposite action on Hom_K(V,K) uses s⁻¹ on the argument, with its own bijectivity requirement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rep-evaluation
KIND: proof-region
SOURCE: sources/paper_v2.tex#paper.inv.rep-evaluation@L407-L420
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: The left antipode contraction proves A-linearity of evaluation into the counit module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.432eb6a3d1
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.432eb6a3d1@L408-L410
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: Displayed formula. The left antipode contraction proves A-linearity of evaluation into the counit module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.b26818b326
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.b26818b326@L412-L419
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: Displayed formula. The left antipode contraction proves A-linearity of evaluation into the counit module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rep-coevaluation
KIND: proof-region
SOURCE: sources/paper_v2.tex#paper.inv.rep-coevaluation@L420-L431
DISPOSITION: NODE XI.1.3#canonical, XI.1.3.1#evaluation
REASON: A dual basis displays coevaluation for a free module; the chapter proves the full finite-projective statement with a finite dual family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.946ff33ccc
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.946ff33ccc@L421-L424
DISPOSITION: NODE XI.1.3#canonical, XI.1.3.1#evaluation
REASON: Displayed formula. A dual basis displays coevaluation for a free module; the chapter proves the full finite-projective statement with a finite dual family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.52f72780ea
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.52f72780ea@L426-L430
DISPOSITION: NODE XI.1.3#canonical, XI.1.3.1#evaluation
REASON: Displayed formula. A dual basis displays coevaluation for a free module; the chapter proves the full finite-projective statement with a finite dual family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.double-dual
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.double-dual@L433-L443
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The ordinary linear bidual map satisfies a j_V(x)=j_V(s²(a)x); this calculation identifies the correction needed for an A-linear comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.9605b9854e
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.9605b9854e@L434-L436
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The ordinary linear bidual map satisfies a j_V(x)=j_V(s²(a)x); this calculation identifies the correction needed for an A-linear comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d954201ee0
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d954201ee0@L438-L443
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The ordinary linear bidual map satisfies a j_V(x)=j_V(s²(a)x); this calculation identifies the correction needed for an A-linear comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.pivotal
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.pivotal@L444-L462
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: Defines g=uv, the weighted bidual comparison and its A-linearity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e5b3c8f0ef
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e5b3c8f0ef@L445-L447
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The unit g=uv implements s² because the universal twist v is central.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.57a935df64
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.57a935df64@L449-L451
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The actual comparison is p_V(x)(φ)=φ(gx).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d31077f734
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d31077f734@L453-L461
DISPOSITION: NODE Lecture.4#pivotal-comparison
REASON: The calculation verifies A-linearity of p_V using s²(a)g=ga.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.sided-duality
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.sided-duality@L464-L464
DISPOSITION: NODE Lecture.4#opposite-dual, Lecture.4#pivotal-comparison, HopfRepRibbon#two-sided-duality
REASON: The lecture states how opposite duals relate in the ribbon setting. It gives no verification here of the opposite-side maps and all coherence for simultaneous rigidity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.quasitriangular
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.quasitriangular@L466-L480
DISPOSITION: NODE XI.2.1
REASON: Orders of the three R and coproduct identities coincide with XI.2.1 despite displaced OCR labels there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.definition.quasitriangular-Hopf-algebra.545a86a8ed
KIND: definition
SOURCE: sources/paper_v2.tex#paper.definition.quasitriangular-Hopf-algebra.545a86a8ed@L466-L482
DISPOSITION: NODE XI.2.1
REASON: Definition quasitriangular Hopf algebra. Orders of the three R and coproduct identities coincide with XI.2.1 despite displaced OCR labels there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.ca09da8b88
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.ca09da8b88@L468-L470
DISPOSITION: NODE XI.2.1
REASON: Displayed formula. Orders of the three R and coproduct identities coincide with XI.2.1 despite displaced OCR labels there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.9ee96f1a86
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.9ee96f1a86@L472-L474
DISPOSITION: NODE XI.2.1
REASON: Displayed formula. Orders of the three R and coproduct identities coincide with XI.2.1 despite displaced OCR labels there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.ad81e27417
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.ad81e27417@L476-L480
DISPOSITION: NODE XI.2.1
REASON: Displayed formula. Orders of the three R and coproduct identities coincide with XI.2.1 despite displaced OCR labels there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.universal-yb
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.universal-yb@L481-L481
DISPOSITION: NODE HopfYangBaxter, HopfYangBaxter#leg-identity
REASON: The lecture states that the universal Yang–Baxter equation follows from the displayed axioms, without a tensor-leg proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.r-action
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.r-action@L484-L489
DISPOSITION: NODE XI.2.3#action, XI.2.3.1
REASON: Braiding is the flip after the action of R. This does not prove the universal algebra identity for arbitrary R by faithfulness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2fe9be3ad5
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2fe9be3ad5@L485-L488
DISPOSITION: NODE XI.2.3#action, XI.2.3.1
REASON: Displayed formula. Braiding is the flip after the action of R. This does not prove the universal algebra identity for arbitrary R by faithfulness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.ribbon-hopf
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.ribbon-hopf@L491-L499
DISPOSITION: NODE XI.3.1
REASON: Positive-twist convention v, coproduct R₂₁R(v⊗v) and s(v)=v. The lecture also lists ε(v)=1; XI.3.1 does not assume it independently.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e51f858b68
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e51f858b68@L493-L497
DISPOSITION: NODE XI.3.1
REASON: Displayed formula. Positive-twist convention v, coproduct R₂₁R(v⊗v) and s(v)=v. The lecture also lists ε(v)=1; XI.3.1 does not assume it independently.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.proposition.401440ee18
KIND: proposition
SOURCE: sources/paper_v2.tex#paper.proposition.401440ee18@L501-L506
DISPOSITION: NODE XI.3.2, HopfRepRibbon
REASON: Proposition. Result is phrased for finite-dimensional representations in the lecture. XI.1.3 and XI.3.2 cover finite projective modules over K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.ribbon-rep
KIND: proposition
SOURCE: sources/paper_v2.tex#paper.inv.ribbon-rep@L501-L508
DISPOSITION: NODE XI.3.2, HopfRepRibbon
REASON: Result is phrased for finite-dimensional representations in the lecture. XI.1.3 and XI.3.2 cover finite projective modules over K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.0310fac82f
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.0310fac82f@L503-L505
DISPOSITION: NODE XI.3.2, HopfRepRibbon
REASON: Displayed formula. Result is phrased for finite-dimensional representations in the lecture. XI.1.3 and XI.3.2 cover finite projective modules over K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.weighted-trace
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.weighted-trace@L510-L521
DISPOSITION: NODE XI.3.3, HopfRepRibbon
REASON: Tr_V(ρ(uv)∘f), including the quantum dimension at f=id.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.8ebe263e70
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.8ebe263e70@L511-L515
DISPOSITION: NODE XI.3.3, HopfRepRibbon
REASON: Displayed formula. Tr_V(ρ(uv)∘f), including the quantum dimension at f=id.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.bbed873be3
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.bbed873be3@L517-L521
DISPOSITION: NODE XI.3.3, HopfRepRibbon
REASON: Displayed formula. Tr_V(ρ(uv)∘f), including the quantum dimension at f=id.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.cat-quantum-trace
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.cat-quantum-trace@L522-L526
DISPOSITION: NODE XI.3.3
REASON: Equates the coordinate-free closed diagram to the ordinary weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.fb190d8fbf
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.fb190d8fbf@L523-L525
DISPOSITION: NODE XI.3.3
REASON: Displayed formula. Equates the coordinate-free closed diagram to the ordinary weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.colored-links
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.colored-links@L528-L538
DISPOSITION: NODE RibbonOperator, XI.3.2
REASON: Evaluate each colored framed link in End(1), which for these representations is K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.09a07ffd6e
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.09a07ffd6e@L531-L533
DISPOSITION: NODE RibbonOperator, XI.3.2
REASON: Displayed formula. Evaluate each colored framed link in End(1), which for these representations is K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.fc92ff0123
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.fc92ff0123@L535-L537
DISPOSITION: NODE RibbonOperator, XI.3.2
REASON: Displayed formula. Evaluate each colored framed link in End(1), which for these representations is K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.curl
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.curl@L540-L540
DISPOSITION: NODE I.1.2#twist, RibbonOperator
REASON: Framing changes are read using positive/negative twist; the value need not change for a particular color with trivial twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.surgery-outline
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.surgery-outline@L542-L551
DISPOSITION: NODE KirbyInvariance, II.1.4
REASON: A presentation invariant must be unchanged by the appropriate moves.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.heading.sec-surgery.a5413a785d
KIND: heading
SOURCE: sources/paper_v2.tex#paper.heading.sec-surgery.a5413a785d@L543-L543
DISPOSITION: NODE KirbyInvariance, II.1.4
REASON: Section label sec:surgery. A presentation invariant must be unchanged by the appropriate moves.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.c2ade272d5
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.c2ade272d5@L548-L550
DISPOSITION: NODE KirbyInvariance, II.1.4
REASON: Displayed formula. A presentation invariant must be unchanged by the appropriate moves.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.modular
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.modular@L553-L569
DISPOSITION: NODE II.1.3, II.1.4
REASON: Finite simple family, unit and dual representatives, finite identity factorization, invertible S via trace of double braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.ee70c4b670
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.ee70c4b670@L559-L561
DISPOSITION: NODE II.1.3, II.1.4
REASON: Displayed formula. Finite simple family, unit and dual representatives, finite identity factorization, invertible S via trace of double braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d90ef549f1
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d90ef549f1@L564-L566
DISPOSITION: NODE II.1.3, II.1.4
REASON: Displayed formula. Finite simple family, unit and dual representatives, finite identity factorization, invertible S via trace of double braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.s-convention
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.s-convention@L571-L576
DISPOSITION: NODE I.2.7.3, II.1.4
REASON: Quantum dimension, S and the twist scalar of a simple object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e51426b4bd
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e51426b4bd@L572-L575
DISPOSITION: NODE I.2.7.3, II.1.4
REASON: Displayed formula. Quantum dimension, S and the twist scalar of a simple object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.09caa1dbad
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.09caa1dbad@L577-L580
DISPOSITION: NODE II.1.6, ModularUnits
REASON: Displayed formula. D is chosen subject to D²=Σdim(i)²; Δ=Σvᵢ⁻¹dim(i)².
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rank-anomaly
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.rank-anomaly@L577-L581
DISPOSITION: NODE II.1.6, ModularUnits
REASON: D is chosen subject to D²=Σdim(i)²; Δ=Σvᵢ⁻¹dim(i)².
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.kirby-color
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.kirby-color@L583-L597
DISPOSITION: NODE II.2.2#sum, SurgeryNormalization
REASON: The formal color Ω denotes a finite sum over all colorings with a product of component dimensions, not a required direct-sum object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e5db26c08a
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e5db26c08a@L585-L587
DISPOSITION: NODE II.2.2#sum, SurgeryNormalization
REASON: Displayed formula. The formal color Ω denotes a finite sum over all colorings with a product of component dimensions, not a required direct-sum object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.7f14401b49
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.7f14401b49@L589-L595
DISPOSITION: NODE II.2.2#sum, SurgeryNormalization
REASON: Displayed formula. The formal color Ω denotes a finite sum over all colorings with a product of component dimensions, not a required direct-sum object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.slide
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.slide@L599-L599
DISPOSITION: NODE Lecture.6#normalized-moves
REASON: The unnormalized Ω-weighted sum is unchanged by a slide. Lines 601–615 supply the signature normalization for the other generator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.signature
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.signature@L601-L605
DISPOSITION: NODE Lecture.6#signature-moves, II.2.1#signature
REASON: Diagonal framing, off-diagonal oriented linking, signature σ₊−σ₋; compare changes in m and σ under generator additions or deletions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2ab733512f
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2ab733512f@L602-L604
DISPOSITION: NODE Lecture.6#signature-moves, II.2.1#signature
REASON: Displayed formula. Diagonal framing, off-diagonal oriented linking, signature σ₊−σ₋; compare changes in m and σ under generator additions or deletions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.normalization
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.normalization@L607-L615
DISPOSITION: NODE SurgeryNormalization, Lecture.6#normalized-moves, KirbyInvariance
REASON: The normalizer is Δ^σ D^(−σ−m−1) for the entire weighted sum. Its change accounts for the split ±1 moves. The two sample manifold values at 615 illustrate the convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.bdab24b7a4
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.bdab24b7a4@L608-L614
DISPOSITION: NODE SurgeryNormalization, Lecture.6#normalized-moves, KirbyInvariance
REASON: The normalizer is Δ^σ D^(−σ−m−1) for the entire weighted sum. Its change accounts for the split ±1 moves. The two sample manifold values at 615 illustrate the convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.rt
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.rt@L617-L623
DISPOSITION: NODE Lecture.6#normalized-moves, Lecture.2.3#relative-generators, KirbyInvariance
REASON: The theorem states normalized move invariance for surgery links and extends it to a pair containing a colored ribbon graph at 622. The geometric comparison for the carried graph is marked as a source gap. The frozen target compares presentations along a supplied relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.209046ea1c
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.209046ea1c@L619-L621
DISPOSITION: NODE Lecture.6#normalized-moves, KirbyInvariance
REASON: The displayed scalar τ(M) lies in the fixed ground ring K. The preceding sentence gives normalized invariance on links and the following sentence extends it to pairs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.modular-hopf-outline
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.modular-hopf-outline@L625-L627
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: Order of the two separate constructions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.negligible
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.negligible@L629-L635
DISPOSITION: NODE XI.5.1#negligible, XI.4.1
REASON: XI.5.1 requires tr_q(f)=0 for every endomorphism. At line 634 the shorthand tr_q(id_Z)=0 alone is weaker: equivalence requires id_Z negligible against every test. Maps through a negligible Z do vanish.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.e684943810
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.e684943810@L631-L633
DISPOSITION: NODE XI.5.1#negligible, XI.4.1
REASON: Displayed formula. XI.5.1 requires tr_q(f)=0 for every endomorphism. At line 634 the shorthand tr_q(id_Z)=0 alone is weaker: equivalence requires id_Z negligible against every test. Maps through a negligible Z do vanish.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.modular-hopf
KIND: definition
SOURCE: sources/paper_v2.tex#paper.inv.modular-hopf@L637-L649
DISPOSITION: NODE XI.5.2
REASON: Line 638 specifies finite rank for each simple module. Finiteness of the index set I is explicit in XI.5.2 at line 445. The unit color, duals, tensor decompositions modulo negligible summands and invertible monodromy trace matrix are the other hypotheses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.da6e7d34ae
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.da6e7d34ae@L644-L646
DISPOSITION: NODE XI.5.2
REASON: Entry Sᵢⱼ is the quantum trace of R₂₁R on Vᵢ ⊗ Vⱼ. Line 647 requires invertibility over K, and XI.5.2 supplies finiteness of I.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.modular-hopf-comparison
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.modular-hopf-comparison@L651-L651
DISPOSITION: NODE HopfModular
REASON: Explains why the intermediate full subcategory is initially quasimodular.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.quasi-to-modular
KIND: theorem
SOURCE: sources/paper_v2.tex#paper.inv.quasi-to-modular@L653-L655
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: First restrict to the quasidominated full subcategory; then take its quotient by the negligible ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.hopf-to-rt
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.hopf-to-rt@L657-L665
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: First two arrows are these frozen outputs. Applying RT to the result is a downstream use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.2dadb4104c
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.2dadb4104c@L658-L665
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: Displayed formula. First two arrows are these frozen outputs. Applying RT to the result is a downstream use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.quantum-groups
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.quantum-groups@L667-L680
DISPOSITION: EXCLUDED
REASON: Stage 2 generic/h-adic modules, highest weights and formal power series for colored links.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.820570fcc0
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.820570fcc0@L670-L672
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 generic/h-adic modules, highest weights and formal power series for colored links.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d8d5640913
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d8d5640913@L674-L676
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 generic/h-adic modules, highest weights and formal power series for colored links.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.ba755cd369
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.ba755cd369@L678-L680
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 generic/h-adic modules, highest weights and formal power series for colored links.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.q-polynomial
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.q-polynomial@L681-L685
DISPOSITION: EXCLUDED
REASON: Stage 2 Laurent-polynomial claim for q=exp(−h/2), citing XI.7.5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.8ceab0dd7c
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.8ceab0dd7c@L682-L684
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 Laurent-polynomial claim for q=exp(−h/2), citing XI.7.5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.sl2
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.sl2@L687-L695
DISPOSITION: EXCLUDED
REASON: Stage 2 highest-weight modules Vₙ and identification with colored Jones polynomials.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.899b8114ba
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.899b8114ba@L688-L690
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 highest-weight modules Vₙ and identification with colored Jones polynomials.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.b85d644d83
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.b85d644d83@L692-L694
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 highest-weight modules Vₙ and identification with colored Jones polynomials.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.writhe-jones
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.writhe-jones@L697-L707
DISPOSITION: EXCLUDED
REASON: Stage 2 writhe normalization, ordinary Jones polynomial and the Kauffman bracket of Chapter XII.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.a458760c33
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.a458760c33@L698-L700
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 writhe normalization, ordinary Jones polynomial and the Kauffman bracket of Chapter XII.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.display.d31c74c019
KIND: display
SOURCE: sources/paper_v2.tex#paper.display.d31c74c019@L702-L706
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 writhe normalization, ordinary Jones polynomial and the Kauffman bracket of Chapter XII.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.wrt
KIND: claim
SOURCE: sources/paper_v2.tex#paper.inv.wrt@L709-L716
DISPOSITION: EXCLUDED
REASON: Stage 2 truncation at a root of unity and WRT application, including comparison with generic q.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.table
KIND: heading
SOURCE: sources/paper_v2.tex#paper.inv.table@L718-L738
DISPOSITION: NODE XI.1.3, XI.1.3.1, XI.2.3.1, XI.3.2, HopfModular, HopfQuasimodular
REASON: Comparative table collects the representation structures and the purification construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.heading.sec-table.5127d5decb
KIND: heading
SOURCE: sources/paper_v2.tex#paper.heading.sec-table.5127d5decb@L719-L719
DISPOSITION: NODE XI.1.3, XI.1.3.1, XI.2.3.1, XI.3.2, HopfModular, HopfQuasimodular
REASON: Section label sec:table. Comparative table collects the representation structures and the purification construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.commented-t94
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.commented-t94@L740-L755
DISPOSITION: EXCLUDED
REASON: Inactive TeX appendix restates notation covered by the live alignment source.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.heading.app-notation.ae879f6baa
KIND: heading
SOURCE: sources/paper_v2.tex#paper.heading.app-notation.ae879f6baa@L743-L743
DISPOSITION: EXCLUDED
REASON: Section label app:notation. Inactive TeX appendix restates notation covered by the live alignment source.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.commented-rt2
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.commented-rt2@L757-L772
DISPOSITION: EXCLUDED
REASON: RT2 auxiliary weights, its normalization constant C and negative inertia index are an explicitly commented comparison, not replacements for T94’s weights, Δ and signature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.commented-table
KIND: display
SOURCE: sources/paper_v2.tex#paper.inv.commented-table@L774-L792
DISPOSITION: EXCLUDED
REASON: Inactive comparison table duplicates the separate notation alignment; its final equivalence claim is not a normalization assumption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.bib-rt1
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.bib-rt1@L794-L799
DISPOSITION: EXCLUDED
REASON: Bibliographic entry for historical RT1, with the required graph results separately extracted from the local first edition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.bib-rt2
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.bib-rt2@L801-L804
DISPOSITION: EXCLUDED
REASON: Bibliographic entry for historical RT2; Chapter II’s actual uses have their own locators.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.bib-turaev
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.bib-turaev@L806-L809
DISPOSITION: EXCLUDED
REASON: Bibliographic entry for the three pinned chapters used directly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.bib-kirby
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.bib-kirby@L811-L814
DISPOSITION: EXCLUDED
REASON: Classification reference, beyond invariance on the explicitly supplied move relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: paper.inv.commented-references
KIND: citation
SOURCE: sources/paper_v2.tex#paper.inv.commented-references@L816-L833
DISPOSITION: EXCLUDED
REASON: Disabled Fenn–Rourke, Drinfeld and Jimbo references and end-of-document markup, with cited inputs of active proofs recorded at their actual uses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

## sources/notation_alignment.md

ITEM: alignment.inv.t94
KIND: heading
SOURCE: sources/notation_alignment.md#alignment.inv.t94@L1-L9
DISPOSITION: NODE II.1.4, II.1.6, SurgeryNormalization
REASON: T94 categorical family, dimensions, S, twists, chosen rank, anomaly and normalized evaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.hopf
KIND: heading
SOURCE: sources/notation_alignment.md#alignment.inv.hopf@L11-L15
DISPOSITION: NODE XI.3.1, XI.3.3
REASON: Hopf input is (A,R,v); the positive universal twist acts on V and the ordinary trace is weighted by uv.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.rt2
KIND: heading
SOURCE: sources/notation_alignment.md#alignment.inv.rt2@L17-L23
DISPOSITION: EXCLUDED
REASON: Comparison with RT2 only; d_i^RT and C do not replace dim(i) and Δ.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.table
KIND: heading
SOURCE: sources/notation_alignment.md#alignment.inv.table@L25-L28
DISPOSITION: EXCLUDED
REASON: Table headers introduce the following distinct convention rows.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.6c1fa34d88
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.6c1fa34d88@L29-L29
DISPOSITION: NODE II.1.4, XI.5.2
REASON: Definition 基础输入. Modular category carries family data; a modular Hopf algebra supplies the independently constructed category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.inputs
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.inputs@L29-L29
DISPOSITION: NODE II.1.4, XI.5.2
REASON: Modular category carries family data; a modular Hopf algebra supplies the independently constructed category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.ground-ring-field.d9b9277c6c
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.ground-ring-field.d9b9277c6c@L30-L30
DISPOSITION: NODE II.1.4, XI.1.1
REASON: Definition ground ring/field. The same ground symbol K denotes the commutative ground ring; it is not restricted globally to a field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.ring
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.ring@L30-L30
DISPOSITION: NODE II.1.4, XI.1.1
REASON: The same ground symbol K denotes the commutative ground ring; it is not restricted globally to a field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.simple-colors.60f54cc19a
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.simple-colors.60f54cc19a@L31-L31
DISPOSITION: NODE II.1.4
REASON: Definition simple colors. Simple colors indexed by I.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.colors
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.colors@L31-L31
DISPOSITION: NODE II.1.4
REASON: Simple colors indexed by I.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.quantum-dimension.63fe8b4e3b
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.quantum-dimension.63fe8b4e3b@L32-L32
DISPOSITION: NODE I.1.5, II.1.4
REASON: Definition quantum dimension. dim(i) is dim(V_i); RT2 d_i is not this scalar.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.dimension
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.dimension@L32-L32
DISPOSITION: NODE I.1.5, II.1.4
REASON: dim(i) is dim(V_i); RT2 d_i is not this scalar.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.Hopf-link-matrix.68bd4e59cb
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.Hopf-link-matrix.68bd4e59cb@L33-L33
DISPOSITION: NODE I.2.7.3, HopfModular#S
REASON: Definition Hopf link matrix. Trace of double braiding and the quantum trace of R₂₁R in the representation category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.hopf-link
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.hopf-link@L33-L33
DISPOSITION: NODE I.2.7.3, HopfModular#S
REASON: Trace of double braiding and the quantum trace of R₂₁R in the representation category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.twist-scalar.8bc21c3446
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.twist-scalar.8bc21c3446@L34-L34
DISPOSITION: NODE II.1.6, XI.3.1
REASON: Definition twist scalar. v_i is the twist scalar on a simple object, as induced by v in representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.twist
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.twist@L34-L34
DISPOSITION: NODE II.1.6, XI.3.1
REASON: v_i is the twist scalar on a simple object, as induced by v in representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.Kirby-coloring-weight.879a914874
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.Kirby-coloring-weight.879a914874@L35-L35
DISPOSITION: NODE II.2.2#sum
REASON: Definition Kirby coloring weight. The T94 sum weights by dimensions; d_i^RT is a different auxiliary weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.color-weight
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.color-weight@L35-L35
DISPOSITION: NODE II.2.2#sum
REASON: The T94 sum weights by dimensions; d_i^RT is a different auxiliary weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.rank.de23bc0838
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.rank.de23bc0838@L36-L36
DISPOSITION: NODE II.1.6, ModularUnits
REASON: Definition rank. D²=Σdim(i)²; an admissible rank is a choice, not a canonical square root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.rank
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.rank@L36-L36
DISPOSITION: NODE II.1.6, ModularUnits
REASON: D²=Σdim(i)²; an admissible rank is a choice, not a canonical square root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.anomaly-constant.6d90dd559f
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.anomaly-constant.6d90dd559f@L37-L37
DISPOSITION: NODE II.1.6, ModularUnits
REASON: Definition anomaly constant. Δ uses the inverse twist scalar and squared dimensions; RT2 C is a different convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.anomaly
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.anomaly@L37-L37
DISPOSITION: NODE II.1.6, ModularUnits
REASON: Δ uses the inverse twist scalar and squared dimensions; RT2 C is a different convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.Hopf-universal-twist.9439083efb
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.Hopf-universal-twist.9439083efb@L38-L38
DISPOSITION: NODE XI.3.1, XI.3.1.1
REASON: Definition Hopf universal twist. θ_V acts by v.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.universal-twist
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.universal-twist@L38-L38
DISPOSITION: NODE XI.3.1, XI.3.1.1
REASON: θ_V acts by v.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.quantum-trace-in-operatorname-Rep-A.91972f37a8
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.quantum-trace-in-operatorname-Rep-A.91972f37a8@L39-L39
DISPOSITION: NODE XI.3.3
REASON: Definition quantum trace in $\operatorname{Rep}(A)$. The chosen positive-twist normalization of the weighted trace uses uv.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.rep-trace
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.rep-trace@L39-L39
DISPOSITION: NODE XI.3.3
REASON: The chosen positive-twist normalization of the weighted trace uses uv.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.surgery-sum.27c7e6185b
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.surgery-sum.27c7e6185b@L40-L40
DISPOSITION: NODE II.2.2#sum
REASON: Definition surgery sum. The T94 sum uses product-of-dimensions weights over all colorings.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.sum
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.sum@L40-L40
DISPOSITION: NODE II.2.2#sum
REASON: The T94 sum uses product-of-dimensions weights over all colorings.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.signature.c9e520102c
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.signature.c9e520102c@L41-L41
DISPOSITION: NODE II.2.1#signature, Lecture.6#signature-moves
REASON: Definition signature. T94 σ is the ordinary signature, while the RT2 expression uses the negative inertia index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.signature
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.signature@L41-L41
DISPOSITION: NODE II.2.1#signature, Lecture.6#signature-moves
REASON: T94 σ is the ordinary signature, while the RT2 expression uses the negative inertia index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.3-manifold-invariant.9262393a5a
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.3-manifold-invariant.9262393a5a@L42-L42
DISPOSITION: NODE SurgeryNormalization, KirbyInvariance
REASON: Definition 3-manifold invariant. Ordinary signature in Δ^σ D^(−σ−m−1); negative index belongs to the RT2 comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.invariant
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.invariant@L42-L42
DISPOSITION: NODE SurgeryNormalization, KirbyInvariance
REASON: Ordinary signature in Δ^σ D^(−σ−m−1); negative index belongs to the RT2 comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.definition.negligible-morphisms.4b92ec93da
KIND: definition
SOURCE: sources/notation_alignment.md#alignment.definition.negligible-morphisms.4b92ec93da@L43-L43
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: Definition negligible morphisms. Modular Hopf input first gives a quasimodular category; purification is a separate quotient construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.purification
KIND: display
SOURCE: sources/notation_alignment.md#alignment.inv.purification@L43-L43
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: Modular Hopf input first gives a quasimodular category; purification is a separate quotient construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: alignment.inv.editorial
KIND: heading
SOURCE: sources/notation_alignment.md#alignment.inv.editorial@L45-L50
DISPOSITION: EXCLUDED
REASON: Editorial guidance and future reference checking; the associated conventions are mapped individually above.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

## sources/turaev94_ch1.md

ITEM: ch1.edition
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.edition@L1-L96
DISPOSITION: EXCLUDED
REASON: Reproduction front matter, author, editors, catalog metadata and title pages provide provenance and no proof input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.contents
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.contents@L97-L241
DISPOSITION: EXCLUDED
REASON: Book contents list chapter entries and page numbers, including material in other parts. Actual dependencies are inventoried at their statement or proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.appendix-1
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.appendix-1@L242-L242
DISPOSITION: EXCLUDED
REASON: Contents-only title for Appendix 1 on dimension and trace revisited; the referenced appendix body does not appear in the pinned chapter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.appendices
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.appendices@L242-L251
DISPOSITION: EXCLUDED
REASON: Contents-only entries for appendices I–IV, problems, references and index. No appendix text is included in this source and none is used as a proof here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.appendix-2
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.appendix-2@L243-L243
DISPOSITION: EXCLUDED
REASON: Contents-only title for Appendix 2 on vertex models; the referenced appendix body does not appear in the pinned chapter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.appendix-3
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.appendix-3@L244-L244
DISPOSITION: EXCLUDED
REASON: Contents-only title for Appendix 3 on gluing revisited; the referenced appendix body does not appear in the pinned chapter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.appendix-4
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.appendix-4@L245-L245
DISPOSITION: EXCLUDED
REASON: Contents-only title for Appendix 4 on 4-manifold signature from a state sum; the referenced appendix body does not appear in the pinned chapter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-history
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-history@L253-L280
DISPOSITION: EXCLUDED
REASON: Historical motivation and the high-level account of modular categories; the exact modular axioms are in chapter II.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-modular-functor
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-modular-functor@L281-L281
DISPOSITION: EXCLUDED
REASON: State modules of disjoint unions are introduced for a later-dimensional modular functor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-overview
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-overview@L281-L398
DISPOSITION: EXCLUDED
REASON: Book introduction sketches modular functors, TQFT, surgery and shadow state sums. The operative graph/surgery definitions and proofs are given in chapters I and II.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-cobordism
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-cobordism@L283-L299
DISPOSITION: EXCLUDED
REASON: TQFT operators, gluing anomaly k, closed cobordism scalar and domain of definition belong to the later TQFT construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2bd4bc0243
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2bd4bc0243@L285-L287
DISPOSITION: EXCLUDED
REASON: Displayed formula. TQFT operators, gluing anomaly k, closed cobordism scalar and domain of definition belong to the later TQFT construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.5377d6d7da
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.5377d6d7da@L291-L293
DISPOSITION: EXCLUDED
REASON: Displayed formula. TQFT operators, gluing anomaly k, closed cobordism scalar and domain of definition belong to the later TQFT construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-anomaly-free
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-anomaly-free@L301-L307
DISPOSITION: EXCLUDED
REASON: Existence of an anomaly-free TQFT and resulting two-dimensional modular functor are announced for later chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.9d286bcf57
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.9d286bcf57@L305-L307
DISPOSITION: EXCLUDED
REASON: Displayed formula. Existence of an anomaly-free TQFT and resulting two-dimensional modular functor are announced for later chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-rational-reconstruction
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-rational-reconstruction@L309-L317
DISPOSITION: EXCLUDED
REASON: Decorations of surfaces, reconstruction from the rational modular functor and invariant of decorated cobordisms exceed the frozen link and surgery anchors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.7f29dd70b8
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.7f29dd70b8@L313-L315
DISPOSITION: EXCLUDED
REASON: Displayed formula. Decorations of surfaces, reconstruction from the rational modular functor and invariant of decorated cobordisms exceed the frozen link and surgery anchors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-unitary-tqft
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-unitary-tqft@L319-L327
DISPOSITION: EXCLUDED
REASON: Positivity, unitary TQFT and resulting estimates for classical invariants are outside the 16 roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2cf52a5898
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2cf52a5898@L321-L323
DISPOSITION: EXCLUDED
REASON: Displayed formula. Positivity, unitary TQFT and resulting estimates for classical invariants are outside the 16 roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.intro-F
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.intro-F@L329-L335
DISPOSITION: NODE I.2.5, I.2.2, I.2.1#framed-link
REASON: The introduction announces the colored link and graph operator. The precise ribbon structures and framer conventions are fixed in chapter I.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-surgery-preview
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-surgery-preview@L337-L339
DISPOSITION: EXCLUDED
REASON: The introduction previews a surgery sum and extension to manifolds with colored graphs. The precise numerical formula and proof used by the roots are in chapter II.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-parametrized-theory
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-parametrized-theory@L341-L343
DISPOSITION: EXCLUDED
REASON: Parametrized surfaces and the mapping class group action concern later TQFT chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-state-sum
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-state-sum@L345-L351
DISPOSITION: EXCLUDED
REASON: The modulus-square invariant and intrinsic computation via state sums are Stage 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.7307b1f242
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.7307b1f242@L347-L349
DISPOSITION: EXCLUDED
REASON: Displayed formula. The modulus-square invariant and intrinsic computation via state sums are Stage 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-six-j
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-six-j@L353-L361
DISPOSITION: EXCLUDED
REASON: The triangulation state sum with 6j-symbols and its simplicial TQFT comparison are Stage 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.6032c2c837
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.6032c2c837@L357-L359
DISPOSITION: EXCLUDED
REASON: Displayed formula. The triangulation state sum with 6j-symbols and its simplicial TQFT comparison are Stage 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-shadows
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-shadows@L363-L373
DISPOSITION: EXCLUDED
REASON: Construction and stability of a shadow for a PL 4-manifold belong to chapters VIII–IX.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-shadow-invariant
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-shadow-invariant@L375-L381
DISPOSITION: EXCLUDED
REASON: The shadow state sum recovering the boundary invariant is chapter X material.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.fc0e894879
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.fc0e894879@L377-L379
DISPOSITION: EXCLUDED
REASON: Displayed formula. The shadow state sum recovering the boundary invariant is chapter X material.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-roots-unity
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-roots-unity@L383-L391
DISPOSITION: EXCLUDED
REASON: Lie types A–D, roots of unity and TQFTs from quantum groups belong to XI.6–7 and further work.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.49a7f7a64e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.49a7f7a64e@L385-L387
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lie types A–D, roots of unity and TQFTs from quantum groups belong to XI.6–7 and further work.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.introduction-alternative-histories
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.introduction-alternative-histories@L393-L397
DISPOSITION: EXCLUDED
REASON: Historical Hopf algebra versus modular-category perspectives, Hecke/Temperley–Lieb approaches and future applications do not prove any frozen statement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.reading-guide
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.reading-guide@L399-L458
DISPOSITION: EXCLUDED
REASON: Book-level chapter dependency diagram, reader guide, acknowledgments and dedication are independent of the presentation proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.chapter-outline
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.chapter-outline@L459-L472
DISPOSITION: EXCLUDED
REASON: Chapter title and overview anticipate the axioms recorded at their mathematical definitions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Ma2.a3dbb29365
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Ma2.a3dbb29365@L473-L473
DISPOSITION: NODE I.1.1
REASON: Citation Ma2. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.1
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.1@L473-L525
DISPOSITION: NODE I.1.1
REASON: Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.a.06e8067c1a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.a.06e8067c1a@L477-L479
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.a. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.b.f04ef97777
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.b.f04ef97777@L483-L485
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.b. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.c.34ef9a1e78
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.c.34ef9a1e78@L491-L493
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.c. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.d.f9d8df5320
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.d.f9d8df5320@L495-L497
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.d. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.e.3f0696f76e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.e.3f0696f76e@L501-L503
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.e. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.f.3c6bb4e8e1
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.f.3c6bb4e8e1@L507-L509
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.f. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.g.3c021dce90
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.g.3c021dce90@L513-L515
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.g. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.1.h.63f968d505
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.1.h.63f968d505@L519-L521
DISPOSITION: NODE I.1.1
REASON: Displayed formula 1.1.h. Strict monoidal operations and equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Ma2.5a02430797
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Ma2.5a02430797@L523-L523
DISPOSITION: NODE I.1.1#coherence
REASON: Citation Ma2. Mac Lane coherence and strictification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.1-coherence
KIND: external
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.1-coherence@L523-L525
DISPOSITION: NODE I.1.1#coherence
REASON: Mac Lane coherence and strictification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-coherent-evaluation
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-coherent-evaluation@L525-L525
DISPOSITION: NODE I.1.1#coherence, I.3.5#coherent-evaluation
REASON: Monoidal strictification supplies the general coherence input; line 635 applies it to ribbon evaluation and specifically cites XI.1.4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.first-braiding
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.first-braiding@L527-L534
DISPOSITION: NODE I.1.2#braiding
REASON: Module flip illustrates and motivates the braided tensor equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.46ad680f69
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.46ad680f69@L529-L531
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula. Module flip illustrates and motivates the braided tensor equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.2-braiding
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.2-braiding@L535-L555
DISPOSITION: NODE I.1.2#braiding
REASON: Braiding, two hexagons, and naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.a.905c8947d6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.a.905c8947d6@L537-L539
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula 1.2.a. Braiding, two hexagons, and naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.b.37a9ccab0f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.b.37a9ccab0f@L543-L545
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula 1.2.b. Braiding, two hexagons, and naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.c.622e963b2d
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.c.622e963b2d@L547-L549
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula 1.2.c. Braiding, two hexagons, and naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.d.bfd1927fa1
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.d.bfd1927fa1@L553-L555
DISPOSITION: NODE I.1.2#braiding
REASON: Displayed formula 1.2.d. Braiding, two hexagons, and naturality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.2-braiding-unit
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.2-braiding-unit@L557-L561
DISPOSITION: NODE I.1.2#braiding-unit
REASON: Braiding with the tensor unit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.e.99fd1df010
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.e.99fd1df010@L559-L561
DISPOSITION: NODE I.1.2#braiding-unit
REASON: Displayed formula 1.2.e. Braiding with the tensor unit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.2-yang-baxter
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.2-yang-baxter@L563-L567
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Yang–Baxter identity for the braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.f.ab24ae164a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.f.ab24ae164a@L565-L567
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Displayed formula 1.2.f. Yang–Baxter identity for the braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.2-twist
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.2-twist@L569-L585
DISPOSITION: NODE I.1.2#twist
REASON: Twist and balancing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.g.e97de839f1
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.g.e97de839f1@L571-L573
DISPOSITION: NODE I.1.2#twist
REASON: Displayed formula 1.2.g. Twist and balancing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.2.h.1d505a9519
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.2.h.1d505a9519@L577-L579
DISPOSITION: NODE I.1.2#twist
REASON: Displayed formula 1.2.h. Twist and balancing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.6737c7d24b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.6737c7d24b@L583-L585
DISPOSITION: NODE I.1.2#twist
REASON: Displayed formula. Twist and balancing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.2-twist-unit
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.2-twist-unit@L587-L593
DISPOSITION: NODE I.1.2#twist-unit
REASON: The twist on the unit is the identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.8540f8118f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.8540f8118f@L589-L591
DISPOSITION: NODE I.1.2#twist-unit
REASON: Displayed formula. The twist on the unit is the identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.3
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.3@L595-L613
DISPOSITION: NODE I.1.3
REASON: Right duality data and triangle identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.3.a.43fc331926
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.3.a.43fc331926@L599-L601
DISPOSITION: NODE I.1.3
REASON: Displayed formula 1.3.a. Right duality data and triangle identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.3.b.64b89145d5
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.3.b.64b89145d5@L605-L607
DISPOSITION: NODE I.1.3
REASON: Displayed formula 1.3.b. Right duality data and triangle identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.3.c.21c6cd245e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.3.c.21c6cd245e@L609-L611
DISPOSITION: NODE I.1.3
REASON: Displayed formula 1.3.c. Right duality data and triangle identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.4
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.4@L615-L623
DISPOSITION: NODE I.1.4
REASON: Ribbon compatibility.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.3.d.ffa1f3482b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.3.d.ffa1f3482b@L617-L619
DISPOSITION: NODE I.1.4
REASON: Displayed formula 1.3.d. Ribbon compatibility.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.quantum-example
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.quantum-example@L625-L625
DISPOSITION: EXCLUDED
REASON: Preview of representation examples; chapter XI supplies the actual Hopf algebra construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.4-mirror
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.4-mirror@L627-L633
DISPOSITION: NODE I.1.4#mirror
REASON: Mirror ribbon category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.4.a.832903dcc6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.4.a.832903dcc6@L629-L631
DISPOSITION: NODE I.1.4#mirror
REASON: Displayed formula 1.4.a. Mirror ribbon category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-coherent-evaluation
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-coherent-evaluation@L635-L635
DISPOSITION: NODE I.3.5#coherent-evaluation, XI.1.4
REASON: Line 635 invokes the sequence construction of Remark XI.1.4 for the ribbon structure. The explicit comparison for normalized words on fixed boundary objects still needs justification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.trace-opening
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.trace-opening@L637-L637
DISPOSITION: NODE I.1.5
REASON: Introduces the trace and dimension defined in (1.5.a) and the subsequent display.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.1.5-scalars
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.1.5-scalars@L639-L642
DISPOSITION: NODE I.1.5#scalars
REASON: Source argument for The endomorphisms of the unit commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.5-scalars
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.5-scalars@L639-L645
DISPOSITION: NODE I.1.5#scalars
REASON: The endomorphisms of the unit commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.90a2d2cd0e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.90a2d2cd0e@L641-L643
DISPOSITION: NODE I.1.5#scalars
REASON: Displayed formula. The endomorphisms of the unit commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.5
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.5@L645-L656
DISPOSITION: NODE I.1.5
REASON: Ribbon trace and dimension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.5.a.058fa2dd39
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.5.a.058fa2dd39@L649-L651
DISPOSITION: NODE I.1.5
REASON: Displayed formula 1.5.a. Ribbon trace and dimension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.dimension-display
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.dimension-display@L653-L657
DISPOSITION: NODE I.1.5
REASON: Definition of dim(V) specializes the trace formula to the identity on V.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.ce94eb440c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.ce94eb440c@L655-L657
DISPOSITION: NODE I.1.5
REASON: Displayed formula. Definition of dim(V) specializes the trace formula to the identity on V.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.trace-lemma-forward
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.trace-lemma-forward@L659-L659
DISPOSITION: NODE I.1.5.1
REASON: The reference announces that I.2 will prove the following three trace identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.1.5.1.7e346bfc25
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.1.5.1.7e346bfc25@L661-L661
DISPOSITION: NODE I.1.5.1#cyclic-tensor
REASON: Lemma 1.5.1. Trace cyclicity and tensor product via closed graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.5.1-cyclic-tensor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.5.1-cyclic-tensor@L661-L663
DISPOSITION: NODE I.1.5.1#cyclic-tensor
REASON: Trace cyclicity and tensor product via closed graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.5.1
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.5.1@L661-L665
DISPOSITION: NODE I.1.5.1
REASON: Cyclicity, multiplicativity, and scalar normalization of trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.5.1-scalar
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.5.1-scalar@L665-L665
DISPOSITION: NODE I.1.5.1#scalar
REASON: The trace on End(1) is the identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.trace-dimension-consequences
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.trace-dimension-consequences@L667-L677
DISPOSITION: NODE I.1.5.1, I.2.8.2
REASON: Conjugation invariance, dimensions of isomorphic objects, dimensions of products and the unit, and dual dimension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.graphical-notation
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.graphical-notation@L679-L777
DISPOSITION: NODE I.3.5#generator-values, I.2.2
REASON: Conventions for reading upward arrows as duals, downward arrows as colors, juxtaposition/tensor and composition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.1.55bcb55bed
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.1.55bcb55bed@L684-L684
DISPOSITION: NODE I.2.2
REASON: Figure 1.1. One downward input and output represent a morphism f:V→W colored on the coupon, as defined at 681.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.2.dc62525849
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.2.dc62525849@L704-L704
DISPOSITION: NODE I.2.2
REASON: Figure 1.2. General coupon with ordered tensor inputs and outputs, including the empty lists allowed at 686.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.3.461a76746a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.3.461a76746a@L734-L734
DISPOSITION: NODE I.2.2
REASON: Figure 1.3. The graphical syntax at 706 represents f:V*→W* using upward V and W strands or downward strands labeled by the duals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.994a33000c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.994a33000c@L738-L740
DISPOSITION: NODE I.3.5#generator-values, I.2.2
REASON: Displayed formula. Conventions for reading upward arrows as duals, downward arrows as colors, juxtaposition/tensor and composition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.4.0e2837ca7e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.4.0e2837ca7e@L742-L742
DISPOSITION: NODE I.3.5#generator-values, I.2.5
REASON: Figure 1.4. Line 736 assigns vertical downward and upward V strands the identity maps on V and V* respectively.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.graphical-unit-strand
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.graphical-unit-strand@L744-L744
DISPOSITION: NODE I.2.9.2
REASON: A unit-colored vertical arrow may be suppressed in the strict graphical syntax. Exercise I.2.9.2 separately asks for erasure on a whole band or annulus of a ribbon graph.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.c5c224fdfd
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.c5c224fdfd@L748-L750
DISPOSITION: NODE I.1.1, I.4.2.2
REASON: The two orders of applying f and g on disjoint factors both equal f⊗g, the equality depicted in Figure 1.5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.5.a83f4e57ed
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.5.a83f4e57ed@L776-L776
DISPOSITION: NODE I.1.1, I.4.2.2
REASON: Figure 1.5. Juxtaposition and stacking express interchange, displayed at 748–750 and later used to commute disjoint levels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.1.2-yang-baxter
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.1.2-yang-baxter@L778-L786
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Source argument for Yang–Baxter identity for the braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.graphical-braid
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.graphical-braid@L778-L801
DISPOSITION: NODE I.1.2#braiding, I.1.2#yang-baxter, I.1.3
REASON: Lines 778–794 introduce crossing pictures, the two hexagons and naturality, the braid identity, and an identity-coupon hexagon. Line 799 returns to the right-oriented cup, cap and snakes. The figure-specific entries follow these textual identifications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.ed6628f389
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.ed6628f389@L784-L786
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Displayed formula. Source argument for Yang–Baxter identity for the braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.f1acda0cdf
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.f1acda0cdf@L790-L792
DISPOSITION: NODE I.1.2#braiding
REASON: The displayed equation is (1.2.b) with identity coupons before and after the composite, as explained at 788–794.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.6.a5d6390e32
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.6.a5d6390e32@L797-L797
DISPOSITION: NODE I.1.2#braiding
REASON: Figure 1.6. Line 778 denotes c(V,W) and its inverse by crossings with unchanged strand colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.projective-opening
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.projective-opening@L803-L803
DISPOSITION: NODE I.1.7.1
REASON: First example introduces the ribbon category used to define ordinary trace on projective modules.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.7.1
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.7.1@L805-L831
DISPOSITION: NODE I.1.7.1
REASON: Lines 805, 813–815 and 831 describe finite projective modules, their ribbon structure and trace. Interspersed Figures 1.7–1.10 illustrate §1.2–1.6, with separate figure entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.7.04eb8294d1
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.7.04eb8294d1@L807-L808
DISPOSITION: NODE I.1.2#braiding
REASON: Figure 1.7. Line 780 identifies the diagrammatic hexagon and naturality identities (1.2.b–d).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.8.a4615687db
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.8.a4615687db@L810-L811
DISPOSITION: NODE I.1.2#yang-baxter
REASON: Figure 1.8. Line 782 uses the hexagon and naturality to prove (1.2.f), equivalently expanded at 785.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.9.0ff983b1f3
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.9.0ff983b1f3@L817-L818
DISPOSITION: NODE I.1.2#braiding
REASON: Figure 1.9. The two equalities in lines 788–794 use identity coupons to depict the first hexagon (1.2.b).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.10.67afe1dce8
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.10.67afe1dce8@L820-L829
DISPOSITION: NODE I.1.3
REASON: Figure 1.10. Line 799 specifies the right-oriented cup and cap representing coevaluation b(V) and evaluation d(V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.snake-fig-one-eleven
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.snake-fig-one-eleven@L833-L847
DISPOSITION: NODE I.1.3, I.4.6#basic
REASON: Figure 1.11 depicts the two right-oriented snake relations. Its OCR prints V and equivalence signs only; lines 799 and 2199 give the geometric identification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-1.11.49e91753c9
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-1.11.49e91753c9@L847-L847
DISPOSITION: NODE I.1.3, I.4.6#basic
REASON: Figure 1.11. Figure 1.11 depicts the two right-oriented snake relations. Its OCR prints V and equivalence signs only; lines 799 and 2199 give the geometric identification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.group-colored-example
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.group-colored-example@L849-L851
DISPOSITION: EXCLUDED
REASON: Bicharacter and sign-character ribbon categories provide examples; no in-scope proof uses this construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.8.1
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.8.1@L853-L865
DISPOSITION: NODE I.1.8.1
REASON: Left tensor-duality adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.cfc123f34c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.cfc123f34c@L855-L857
DISPOSITION: NODE I.1.8.1
REASON: Displayed formula. Left tensor-duality adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.7287bd6a00
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.7287bd6a00@L861-L863
DISPOSITION: NODE I.1.8.1
REASON: Displayed formula. Left tensor-duality adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-adjoint-companion
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-adjoint-companion@L865-L865
DISPOSITION: NODE I.1.8.1
REASON: The companion right-input adjunction is the second request following the displayed left-input maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.8-dual-morphism
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.8-dual-morphism@L867-L877
DISPOSITION: NODE I.1.8#dual-morphism
REASON: Dual of a morphism and twist compatibility.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.0ce1f8e056
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.0ce1f8e056@L869-L871
DISPOSITION: NODE I.1.8#dual-morphism
REASON: Displayed formula. Dual of a morphism and twist compatibility.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-dual-functor
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-dual-functor@L873-L873
DISPOSITION: NODE I.1.8#dual-morphism
REASON: Identities and reversal of composition are requested consequences of the dual-morphism formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-dual-twist
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-dual-twist@L873-L877
DISPOSITION: NODE I.1.8#dual-morphism
REASON: Equation (1.8.a) is the alternative expression of compatibility used with dual maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1.8.a.43d30079bc
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1.8.a.43d30079bc@L875-L877
DISPOSITION: NODE I.1.8#dual-morphism
REASON: Displayed formula 1.8.a. Equation (1.8.a) is the alternative expression of compatibility used with dual maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.1.8.3
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.1.8.3@L879-L889
DISPOSITION: NODE I.1.8.3
REASON: The dual of a tensor product reverses the factors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.6c4587bc52
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.6c4587bc52@L881-L883
DISPOSITION: NODE I.1.8.3
REASON: Displayed formula. The dual of a tensor product reverses the factors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.22b195037a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.22b195037a@L885-L887
DISPOSITION: NODE I.1.8.3
REASON: Displayed formula. The dual of a tensor product reverses the factors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-tensor-dual-arrows
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-tensor-dual-arrows@L889-L889
DISPOSITION: NODE I.1.8.3
REASON: The last part of Exercise 1.8.3 asks to tensor-dualize morphisms using the preceding object isomorphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-dual-isomorphism
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-dual-isomorphism@L891-L891
DISPOSITION: EXCLUDED
REASON: Preservation of evaluation and coevaluation under inverse isomorphisms is assigned as an exercise; no extracted proof invokes this exercise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.operator-outline
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.operator-outline@L893-L906
DISPOSITION: EXCLUDED
REASON: Section introduction previews graph construction and operator invariance; its arguments are given at the later numbered results.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.1
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.1@L907-L937
DISPOSITION: NODE I.2.1
REASON: Directed ribbon graphs and boundary-preserving isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.1.a.954481d43d
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.1.a.954481d43d@L915-L917
DISPOSITION: NODE I.2.1
REASON: Displayed formula 2.1.a. Directed ribbon graphs and boundary-preserving isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.1.b.3dcc7657d5
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.1.b.3dcc7657d5@L919-L921
DISPOSITION: NODE I.2.1
REASON: Displayed formula 2.1.b. Directed ribbon graphs and boundary-preserving isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.3-collar-transport
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.3-collar-transport@L937-L939
DISPOSITION: NODE I.2.3#collar-transport, I.2.1
REASON: Lines 937–939 fix boundary intervals and describe standard position. They give the source convention to compare with fixed-plane ambient isotopy; the relative collar and typed-color comparisons are recorded gaps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.1-standard
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.1-standard@L939-L984
DISPOSITION: NODE I.2.1#standard
REASON: Standard position and reconstruction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.standard-figures
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.standard-figures@L941-L1032
DISPOSITION: NODE I.2.1#standard
REASON: Figures 2.1–2.3 illustrate standard projections, reconstruction and replacing a full band twist by a curl.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.1.0c662ad972
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.1.0c662ad972@L980-L980
DISPOSITION: NODE I.2.1#standard
REASON: Figure 2.1. Standard position and reconstruction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.1-standard
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.1-standard@L982-L984
DISPOSITION: NODE I.2.1#standard
REASON: Source argument for Standard position and reconstruction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.2.1e542823c2
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.2.1e542823c2@L1021-L1021
DISPOSITION: NODE I.2.1#standard
REASON: Figure 2.2. Figures 2.1–2.3 illustrate standard projections, reconstruction and replacing a full band twist by a curl.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.3.fbf6885ece
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.3.fbf6885ece@L1031-L1031
DISPOSITION: NODE I.2.1#standard
REASON: Figure 2.3. Figures 2.1–2.3 illustrate standard projections, reconstruction and replacing a full band twist by a curl.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.1-framed-link
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.1-framed-link@L1033-L1035
DISPOSITION: NODE I.2.1#framed-link
REASON: Framed oriented links and annular ribbon graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.2
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.2@L1037-L1065
DISPOSITION: NODE I.2.2
REASON: Distinguishes object-coloring from v-coloring. Coupon boundary orientation orders the bottom inputs, its opposite orders the top outputs, and inward/outward directions determine signs separately on the two bases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.b0d285e6f5
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.b0d285e6f5@L1041-L1043
DISPOSITION: NODE I.2.2
REASON: The coupon color has ordered signed tensor source and target from the two intrinsic base orientations and the inward/outward sign rule at line 1039.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.4.fb06034e09
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.4.fb06034e09@L1061-L1061
DISPOSITION: NODE I.2.2
REASON: Figure 2.4. The illustrated coupon has horizontal bases and vertical bands. In this position the intrinsic signs defined at 1039 appear as downward + and upward −.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.coloring-comment
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.coloring-comment@L1067-L1067
DISPOSITION: EXCLUDED
REASON: Motivation about links colored in many ways and later surgery sums; no additional equality is asserted.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.3-stack
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.3-stack@L1069-L1071
DISPOSITION: NODE I.2.3#stack
REASON: Stacking descends to composition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.3-collar-transport
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.3-collar-transport@L1069-L1083
DISPOSITION: NODE I.2.3#collar-transport
REASON: Transport of the graph construction to the frozen carriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-RibbonCategoryStructure
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-RibbonCategoryStructure@L1069-L1083
DISPOSITION: NODE RibbonCategoryStructure
REASON: The strict monoidal category of colored graphs and its tangle subcategory.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.3-juxtapose
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.3-juxtapose@L1071-L1073
DISPOSITION: NODE I.2.3#juxtapose
REASON: Source argument for Unlinked juxtaposition descends to the tensor product.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.3-juxtapose
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.3-juxtapose@L1073-L1073
DISPOSITION: NODE I.2.3#juxtapose
REASON: Unlinked juxtaposition descends to the tensor product.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.elementary-graphs
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.elementary-graphs@L1075-L1081
DISPOSITION: NODE I.3.1.1, I.3.1#events
REASON: The named geometric generators in Figures 2.5–2.6 identify the signs and orientations used by slicing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.5.ab589f9b8f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.5.ab589f9b8f@L1076-L1076
DISPOSITION: NODE I.3.1.1, I.3.1#events
REASON: Figure 2.5. The named geometric generators in Figures 2.5–2.6 identify the signs and orientations used by slicing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.6.16a1610194
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.6.16a1610194@L1081-L1081
DISPOSITION: NODE I.3.1.1, I.3.1#events
REASON: Figure 2.6. The named geometric generators in Figures 2.5–2.6 identify the signs and orientations used by slicing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.3-subcategory
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.3-subcategory@L1083-L1083
DISPOSITION: NODE I.2.3#subcategory
REASON: Coupon-free subcategory and faithful inclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.unused-ribbon-domain
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.unused-ribbon-domain@L1085-L1085
DISPOSITION: EXCLUDED
REASON: Additional ribbon structure on the graph category is expressly unused in I.2.3; the anchor requires strict monoidal structure only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.functor-conventions
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.functor-conventions@L1087-L1087
DISPOSITION: NODE I.2.5
REASON: Covariance and strict tensor preservation are the conditions for the strict target functor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.theorem.2.5.8e0d78ed5d
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.theorem.2.5.8e0d78ed5d@L1089-L1089
DISPOSITION: NODE I.2.5
REASON: Theorem 2.5. Existence and uniqueness of the strict ribbon graph operator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.5
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.5@L1089-L1112
DISPOSITION: NODE I.2.5
REASON: Existence and uniqueness of the strict ribbon graph operator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-RibbonOperator
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-RibbonOperator@L1089-L1112
DISPOSITION: NODE RibbonOperator
REASON: Normalized operator functor on the fixed geometric category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.5-normalized-uniqueness
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.5-normalized-uniqueness@L1089-L1117
DISPOSITION: NODE I.2.5#normalized-uniqueness
REASON: Uniqueness on fixed homs and normalized diagram values.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.91412b14e7
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.91412b14e7@L1095-L1097
DISPOSITION: NODE I.2.5
REASON: Displayed formula. Existence and uniqueness of the strict ribbon graph operator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-crossing-values
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-crossing-values@L1101-L1112
DISPOSITION: NODE I.3.5#crossing-values
REASON: Evaluate Y and T in both signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.5.a.99532304f5
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.5.a.99532304f5@L1103-L1105
DISPOSITION: NODE I.3.5#crossing-values
REASON: Displayed formula 2.5.a. Evaluate Y and T in both signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.99744cf2fe
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.99744cf2fe@L1107-L1109
DISPOSITION: NODE I.3.5#crossing-values
REASON: Displayed formula. Evaluate Y and T in both signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.56a7ff1130
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.56a7ff1130@L1111-L1113
DISPOSITION: NODE I.2.5#normalized-uniqueness
REASON: Displayed formula. Uniqueness on fixed homs and normalized diagram values.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.operator-multiplicativity
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.operator-multiplicativity@L1115-L1129
DISPOSITION: NODE I.2.5
REASON: Functorial and multiplicative formulas (2.5.b,c) and the closed scalar value are consequences of the operator characterization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.5.b.ca76e70fd6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.5.b.ca76e70fd6@L1119-L1121
DISPOSITION: NODE I.2.5
REASON: Displayed formula 2.5.b. Functorial and multiplicative formulas (2.5.b,c) and the closed scalar value are consequences of the operator characterization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.5.c.0541a53e67
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.5.c.0541a53e67@L1125-L1127
DISPOSITION: NODE I.2.5
REASON: Displayed formula 2.5.c. Functorial and multiplicative formulas (2.5.b,c) and the closed scalar value are consequences of the operator characterization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.1-events
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.1-events@L1131-L1139
DISPOSITION: NODE I.3.1#events
REASON: Source argument for Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.5.d.6d070223c0
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.5.d.6d070223c0@L1133-L1135
DISPOSITION: NODE I.3.1#events
REASON: Displayed formula 2.5.d. Source argument for Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2.5.e.6f46e21d0c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2.5.e.6f46e21d0c@L1137-L1139
DISPOSITION: NODE I.3.1#events
REASON: Displayed formula 2.5.e. Source argument for Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.operator-proof-outline
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.operator-proof-outline@L1141-L1145
DISPOSITION: NODE I.2.5
REASON: The proof is reduced to generators and relations. Equality with a dot denotes equality of operators; approximation denotes isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.duality-section
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.duality-section@L1147-L1147
DISPOSITION: NODE I.2.6.1, I.2.6.2
REASON: Section applies the functor to the double dual and the two duality maps at the unit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.6.1
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.6.1@L1149-L1149
DISPOSITION: NODE I.2.6.1
REASON: Canonical double dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.6.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.6.1@L1151-L1219
DISPOSITION: NODE I.2.6.1
REASON: Source argument for Canonical double dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.083c13f917
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.083c13f917@L1153-L1155
DISPOSITION: NODE I.2.6.1
REASON: Displayed formula. Source argument for Canonical double dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.7.1eb546a22c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.7.1eb546a22c@L1179-L1179
DISPOSITION: NODE I.2.6.1
REASON: Figure 2.7. Source argument for Canonical double dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.8.a26a69fbc8
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.8.a26a69fbc8@L1219-L1219
DISPOSITION: NODE I.2.6.1
REASON: Figure 2.8. Source argument for Canonical double dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.6.2
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.6.2@L1221-L1221
DISPOSITION: NODE I.2.6.2
REASON: Evaluation and coevaluation for the unit are inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.6.2
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.6.2@L1223-L1235
DISPOSITION: NODE I.2.6.2
REASON: Source argument for Evaluation and coevaluation for the unit are inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.8e0e62da8f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.8e0e62da8f@L1225-L1227
DISPOSITION: NODE I.2.6.2
REASON: Displayed formula. Source argument for Evaluation and coevaluation for the unit are inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.92df8af06a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.92df8af06a@L1231-L1233
DISPOSITION: NODE I.2.6.2
REASON: Displayed formula. Source argument for Evaluation and coevaluation for the unit are inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.corollary-dual-remark
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.corollary-dual-remark@L1237-L1237
DISPOSITION: NODE I.2.6.1
REASON: Explanation of identity-coupon cancellation in the proof of the double-dual isomorphism.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.closure-section
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.closure-section@L1239-L1239
DISPOSITION: NODE I.2.7.1, I.2.7.2, I.2.7.3
REASON: Closure of one coupon, closure of a signed list, and zero-framed Hopf link are distinct computations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.7.1
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.7.1@L1241-L1241
DISPOSITION: NODE I.2.7.1
REASON: The one-coupon closure evaluates to trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.one-coupon-fig
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.one-coupon-fig@L1243-L1251
DISPOSITION: NODE I.2.7.1
REASON: Figure 2.9 identifies the one-band closure in Corollary 2.7.1. Its OCR merely lists Ω_f, f and V; line 1255 specifies the cap, coupon and cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.9.679185390e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.9.679185390e@L1251-L1251
DISPOSITION: NODE I.2.7.1
REASON: Figure 2.9. Figure 2.9 identifies the one-band closure in Corollary 2.7.1. Its OCR merely lists Ω_f, f and V; line 1255 specifies the cap, coupon and cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.unknot-dimension
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.unknot-dimension@L1253-L1253
DISPOSITION: NODE I.2.7.1
REASON: Identity-coupon deletion yields the untwisted unknot; reversing this particular unknot is an isotopy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.7.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.7.1@L1255-L1261
DISPOSITION: NODE I.2.7.1
REASON: Source argument for The one-coupon closure evaluates to trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.e12c04aa4a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.e12c04aa4a@L1257-L1259
DISPOSITION: NODE I.2.7.1
REASON: Displayed formula. Source argument for The one-coupon closure evaluates to trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.7.2
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.7.2@L1263-L1263
DISPOSITION: NODE I.2.7.2
REASON: Trace equals the value of the full closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.general-closure-fig
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.general-closure-fig@L1265-L1274
DISPOSITION: NODE I.2.7.2
REASON: Figure 2.10 joins matching free ends of a general endomorphism tangle. The ellipses denote multiple strands; OCR at 1270 does not assert equality of closed and open operators.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.10.144191bee9
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.10.144191bee9@L1274-L1274
DISPOSITION: NODE I.2.7.2
REASON: Figure 2.10. Figure 2.10 joins matching free ends of a general endomorphism tangle. The ellipses denote multiple strands; OCR at 1270 does not assert equality of closed and open operators.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.7.2
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.7.2@L1276-L1321
DISPOSITION: NODE I.2.7.2
REASON: Source argument for Trace equals the value of the full closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.11.2fa8f445b0
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.11.2fa8f445b0@L1321-L1321
DISPOSITION: NODE I.2.7.2
REASON: Figure 2.11. Source argument for Trace equals the value of the full closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.corollary.2.7.3.516e24681b
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.corollary.2.7.3.516e24681b@L1323-L1323
DISPOSITION: NODE I.2.7.3
REASON: Corollary 2.7.3. Evaluation of the zero-framed positive Hopf link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.7.3
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.7.3@L1323-L1335
DISPOSITION: NODE I.2.7.3
REASON: Evaluation of the zero-framed positive Hopf link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.12.2fdb78218d
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.12.2fdb78218d@L1333-L1333
DISPOSITION: NODE I.2.7.3
REASON: Figure 2.12. Evaluation of the zero-framed positive Hopf link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.7.3
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.7.3@L1335-L1335
DISPOSITION: NODE I.2.7.3
REASON: Source argument for Evaluation of the zero-framed positive Hopf link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.1.5.1-cyclic-tensor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.1.5.1-cyclic-tensor@L1337-L1369
DISPOSITION: NODE I.1.5.1#cyclic-tensor
REASON: Source argument for Trace cyclicity and tensor product via closed graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.1.5.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.1.5.1@L1337-L1375
DISPOSITION: NODE I.1.5.1
REASON: Source argument for Cyclicity, multiplicativity, and scalar normalization of trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.13.807a4cdfb7
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.13.807a4cdfb7@L1359-L1359
DISPOSITION: NODE I.1.5.1#cyclic-tensor
REASON: Figure 2.13. Source argument for Trace cyclicity and tensor product via closed graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.14.ed98bae028
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.14.ed98bae028@L1369-L1369
DISPOSITION: NODE I.1.5.1#cyclic-tensor
REASON: Figure 2.14. Source argument for Trace cyclicity and tensor product via closed graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.1.5.1-scalar
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.1.5.1-scalar@L1371-L1375
DISPOSITION: NODE I.1.5.1#scalar
REASON: Source argument for The trace on End(1) is the identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.7cb8e447a0
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.7cb8e447a0@L1373-L1375
DISPOSITION: NODE I.1.5.1#scalar
REASON: Displayed formula. Source argument for The trace on End(1) is the identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.annulus-transform-intro
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.annulus-transform-intro@L1377-L1377
DISPOSITION: NODE I.2.8.1, I.2.8.3
REASON: Annulus reversal with dualization and component splitting with tensor colors are used later.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.8.1
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.8.1@L1379-L1379
DISPOSITION: NODE I.2.8.1
REASON: Reverse the orientation and dualize the color of an annulus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.8.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.8.1@L1381-L1400
DISPOSITION: NODE I.2.8.1
REASON: Source argument for Reverse the orientation and dualize the color of an annulus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.15.f3c50108d4
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.15.f3c50108d4@L1400-L1400
DISPOSITION: NODE I.2.8.1
REASON: Figure 2.15. Source argument for Reverse the orientation and dualize the color of an annulus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.8.2
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.8.2@L1402-L1402
DISPOSITION: NODE I.2.8.2
REASON: Dimensions of an object and its dual agree.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.8.2
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.8.2@L1404-L1404
DISPOSITION: NODE I.2.8.2
REASON: Source argument for Dimensions of an object and its dual agree.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.8.3
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.8.3@L1406-L1406
DISPOSITION: NODE I.2.8.3
REASON: Split a tensor-colored annulus by cabling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.8.3
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.8.3@L1408-L1426
DISPOSITION: NODE I.2.8.3
REASON: Source argument for Split a tensor-colored annulus by cabling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-2.16.f88f974527
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-2.16.f88f974527@L1426-L1426
DISPOSITION: NODE I.2.8.3
REASON: Figure 2.16. Source argument for Split a tensor-colored annulus by cabling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.corollary.2.8.4.033845cc06
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.corollary.2.8.4.033845cc06@L1428-L1428
DISPOSITION: EXCLUDED
REASON: Corollary 2.8.4. Mirror isotopy is evaluated in the mirror ribbon category. Operator construction uses mirror braiding algebraically at I.3.5 but does not consume this subsequent corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.mirror-equality
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.mirror-equality@L1428-L1448
DISPOSITION: EXCLUDED
REASON: Mirror isotopy is evaluated in the mirror ribbon category. Operator construction uses mirror braiding algebraically at I.3.5 but does not consume this subsequent corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.eae7541975
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.eae7541975@L1430-L1432
DISPOSITION: EXCLUDED
REASON: Displayed formula. Mirror isotopy is evaluated in the mirror ribbon category. Operator construction uses mirror braiding algebraically at I.3.5 but does not consume this subsequent corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.46aaaa3b2d
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.46aaaa3b2d@L1438-L1440
DISPOSITION: EXCLUDED
REASON: Displayed formula. Mirror isotopy is evaluated in the mirror ribbon category. Operator construction uses mirror braiding algebraically at I.3.5 but does not consume this subsequent corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.80113d0ec3
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.80113d0ec3@L1444-L1446
DISPOSITION: EXCLUDED
REASON: Displayed formula. Mirror isotopy is evaluated in the mirror ribbon category. Operator construction uses mirror braiding algebraically at I.3.5 but does not consume this subsequent corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.corollary.2.8.5.d2c3330220
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.corollary.2.8.5.d2c3330220@L1450-L1450
DISPOSITION: EXCLUDED
REASON: Corollary 2.8.5. Dimension equality with the mirror category follows from the mirror annulus calculation; none of the extracted roots requires this assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.mirror-dimension
KIND: corollary
SOURCE: sources/turaev94_ch1.md#ch1.mirror-dimension@L1450-L1452
DISPOSITION: EXCLUDED
REASON: Dimension equality with the mirror category follows from the mirror annulus calculation; none of the extracted roots requires this assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-band-variants
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-band-variants@L1454-L1454
DISPOSITION: EXCLUDED
REASON: The two follow-up questions about band analogues of color substitution, orientation reversal and splitting are distinct from the consumed annulus substitution claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.9-isomorphic-color
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.9-isomorphic-color@L1454-L1454
DISPOSITION: NODE I.2.9#isomorphic-color
REASON: Replace an annulus color by an isomorphic object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.remove-unit-component
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.remove-unit-component@L1456-L1456
DISPOSITION: NODE I.2.9.2
REASON: Exercise I.2.9.2 asks for erasure of a band or annulus colored by the tensor unit. Chapter II line 599 uses the band case to evaluate the remaining l=0 summand; the exercise omits its proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-second-right-adjunction
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-second-right-adjunction@L1458-L1458
DISPOSITION: NODE I.2.9.3
REASON: Exercise 2.9.3 ends with the companion Hom(U⊗V,W) ≅ Hom(V,U*⊗W) adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.9.3
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.9.3@L1458-L1458
DISPOSITION: NODE I.2.9.3
REASON: Right tensor-duality adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.trivial-twist-example
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.trivial-twist-example@L1460-L1460
DISPOSITION: EXCLUDED
REASON: Exercise 4 treats all-identity twist categories and recovers a product of dimensions; these restricted link values are not prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.group-color-link-example
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.group-color-link-example@L1462-L1468
DISPOSITION: EXCLUDED
REASON: Exercise 5 calculates the link value for the bicharacter category of I.1.7.2 only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.545913ae35
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.545913ae35@L1464-L1466
DISPOSITION: EXCLUDED
REASON: Displayed formula. Exercise 5 calculates the link value for the bicharacter category of I.1.7.2 only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.2.9.6
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.record-I.2.9.6@L1470-L1470
DISPOSITION: NODE I.2.9.6
REASON: Divisibility by the dimension of a scalar-colored component.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-square-dual
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-square-dual@L1472-L1473
DISPOSITION: EXCLUDED
REASON: Exercise 2.9.7 asks for natural equivalence of the square of the dual functor and the identity. The consumed results use the individual double-dual isomorphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.duality-functor-trace
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.duality-functor-trace@L1472-L1474
DISPOSITION: EXCLUDED
REASON: Exercise 7 upgrades the objectwise double dual to a natural equivalence and asks for dual trace invariance. The used double-dual and annulus results have their own source proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.exercise-dualized-trace
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.exercise-dualized-trace@L1474-L1474
DISPOSITION: EXCLUDED
REASON: Exercise 2.9.7 also asks for tr(f*)=tr(f), distinct from the dual-dimension corollary used in the selected proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.generators-outline
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.generators-outline@L1476-L1486
DISPOSITION: NODE I.3.1.1, I.4.2
REASON: Describes the presentation of a strict monoidal category used in proving existence and uniqueness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.1-compose-tensor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.1-compose-tensor@L1482-L1486
DISPOSITION: NODE I.3.1#compose-tensor
REASON: Composition and tensor of realized words.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.3.1.1.b63edf7a97
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.3.1.1.b63edf7a97@L1488-L1488
DISPOSITION: NODE I.3.1.1
REASON: Lemma 3.1.1. Generation of tangles and coupon graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.1.1
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.1.1@L1488-L1494
DISPOSITION: NODE I.3.1.1
REASON: Generation of tangles and coupon graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-RibbonTangleCompleteness
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-RibbonTangleCompleteness@L1488-L1494
DISPOSITION: NODE RibbonTangleCompleteness
REASON: Tangle generation, realization and completeness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.1.a.77f083d12e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.1.a.77f083d12e@L1490-L1492
DISPOSITION: NODE I.3.1.1
REASON: Displayed formula 3.1.a. Generation of tangles and coupon graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.1-generic
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.1-generic@L1496-L1500
DISPOSITION: NODE I.3.1#generic
REASON: Choose a generic perturbation, then slice between successive heights; line 1498 asserts the relative perturbation without proving it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.1.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.1.1@L1496-L1512
DISPOSITION: NODE I.3.1.1
REASON: Source argument for Generation of tangles and coupon graphs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.1-events
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.1-events@L1500-L1510
DISPOSITION: NODE I.3.1#events
REASON: Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.1.b.15ec623290
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.1.b.15ec623290@L1502-L1504
DISPOSITION: NODE I.3.1#events
REASON: Displayed formula 3.1.b. Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.1.c.1c0f11bb73
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.1.c.1c0f11bb73@L1506-L1508
DISPOSITION: NODE I.3.1#events
REASON: Displayed formula 3.1.c. Expansions of the remaining elementary events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.2-relations
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.2-relations@L1514-L1552
DISPOSITION: NODE I.3.2#relations
REASON: Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.a.b4b6888b09
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.a.b4b6888b09@L1516-L1518
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.a. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.c434d2c32b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.c434d2c32b@L1520-L1522
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.b.a36803dd2e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.b.a36803dd2e@L1524-L1526
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.b. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.c.eca56b051e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.c.eca56b051e@L1528-L1530
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.c. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.d.b5cf1af107
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.d.b5cf1af107@L1532-L1534
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.d. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.e.f57035f469
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.e.f57035f469@L1536-L1538
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.e. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.f.6d1e6fa4fc
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.f.6d1e6fa4fc@L1540-L1542
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.f. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.g.591622650d
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.g.591622650d@L1544-L1546
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.g. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.h.da8faee08f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.h.da8faee08f@L1548-L1550
DISPOSITION: NODE I.3.2#relations
REASON: Displayed formula 3.2.h. Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.2-relations
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.2-relations@L1552-L1552
DISPOSITION: NODE I.3.2#relations
REASON: Source argument for Eight geometric tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.2-slide-inverses
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.2-slide-inverses@L1554-L1565
DISPOSITION: NODE I.3.2#slide-inverses
REASON: Derived twist slides (3.2.i–k).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.i.ca9c7ebac6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.i.ca9c7ebac6@L1556-L1558
DISPOSITION: NODE I.3.2#slide-inverses
REASON: Displayed formula 3.2.i. Derived twist slides (3.2.i–k).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.j.143a360b96
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.j.143a360b96@L1560-L1562
DISPOSITION: NODE I.3.2#slide-inverses
REASON: Displayed formula 3.2.j. Derived twist slides (3.2.i–k).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.slide-prime-other-leg
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.slide-prime-other-leg@L1563-L1566
DISPOSITION: NODE I.3.2#slide-inverses
REASON: (3.2.k) commutes the inverse twist on the other leg of the crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.2.k.d725ab35fe
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.2.k.d725ab35fe@L1564-L1566
DISPOSITION: NODE I.3.2#slide-inverses
REASON: Displayed formula 3.2.k. (3.2.k) commutes the inverse twist on the other leg of the crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.3.3.98e858f503
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.3.3.98e858f503@L1568-L1568
DISPOSITION: NODE I.3.3
REASON: Lemma 3.3. Completeness of the tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.3
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.3@L1568-L1570
DISPOSITION: NODE I.3.3
REASON: Completeness of the tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.2-coupon-relations
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.2-coupon-relations@L1572-L1572
DISPOSITION: NODE I.3.2#coupon-relations
REASON: Source argument for Coupon slides and rotation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.2-coupon-relations
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.2-coupon-relations@L1572-L1621
DISPOSITION: NODE I.3.2#coupon-relations
REASON: Coupon slides and rotation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.1.4b78cf9754
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.1.4b78cf9754@L1610-L1610
DISPOSITION: NODE I.3.2#coupon-relations
REASON: Figure 3.1. Coupon slides and rotation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.2.dca0c02797
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.2.dca0c02797@L1621-L1621
DISPOSITION: NODE I.3.2#coupon-relations
REASON: Figure 3.2. Coupon slides and rotation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.3.4.820ddaea25
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.3.4.820ddaea25@L1623-L1623
DISPOSITION: NODE I.3.4
REASON: Lemma 3.4. Completeness of the graph relations with coupons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.4
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.4@L1623-L1625
DISPOSITION: NODE I.3.4
REASON: Completeness of the graph relations with coupons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-RibbonGraphCompleteness
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-RibbonGraphCompleteness@L1623-L1625
DISPOSITION: NODE RibbonGraphCompleteness
REASON: Graph generation, realization and completeness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-generator-values
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-generator-values@L1627-L1632
DISPOSITION: NODE I.3.5#generator-values
REASON: Generator images are forced by normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.5-normalized-uniqueness
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.5-normalized-uniqueness@L1627-L1635
DISPOSITION: NODE I.2.5#normalized-uniqueness
REASON: Source argument for Uniqueness on fixed homs and normalized diagram values.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-RibbonWordEvaluation
KIND: theorem
SOURCE: sources/turaev94_ch1.md#ch1.record-RibbonWordEvaluation@L1627-L1637
DISPOSITION: NODE RibbonWordEvaluation
REASON: Word evaluation respects all graph relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.2.5
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.2.5@L1627-L1880
DISPOSITION: NODE I.2.5
REASON: Source argument for Existence and uniqueness of the strict ribbon graph operator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-RibbonOperator
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-RibbonOperator@L1627-L1880
DISPOSITION: NODE RibbonOperator
REASON: Source argument for Normalized operator functor on the fixed geometric category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.51876046b3
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.51876046b3@L1631-L1633
DISPOSITION: NODE I.3.5#generator-values
REASON: Display at line 1632 fixes negative X, both mixed Z crossings and inverse twist for extension to all graph generators.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-word-descent
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-word-descent@L1635-L1635
DISPOSITION: NODE I.3.5#word-descent
REASON: Strict word evaluation is invariant under generated equivalence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-tangle-functor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-tangle-functor@L1635-L1770
DISPOSITION: NODE I.3.5#tangle-functor
REASON: Lines 1635–1770 verify (3.2.a–h) and invoke tangle completeness for the restricted functor. The individual bent-crossing and twist-square diagrams have separate figure entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-word-descent
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-word-descent@L1635-L1880
DISPOSITION: NODE I.3.5#word-descent
REASON: The generator checks prove descent under all tangle and coupon relations; §§3.5 and the individual figure entries record the calculations for each relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-RibbonWordEvaluation
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-RibbonWordEvaluation@L1635-L1880
DISPOSITION: NODE RibbonWordEvaluation
REASON: Source argument for Word evaluation respects all graph relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-elementary
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-elementary@L1637-L1637
DISPOSITION: NODE I.3.5#elementary
REASON: Evaluation of tangle relations (a) through (f).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-bent
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-bent@L1639-L1643
DISPOSITION: NODE I.3.5#bent
REASON: Signed mixed crossing relation (g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-mate-right
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-mate-right@L1639-L1661
DISPOSITION: NODE I.3.5#mate-right
REASON: First composite of the bent crossing is an identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.5.a.12aa7d302b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.5.a.12aa7d302b@L1641-L1643
DISPOSITION: NODE I.3.5#mate-right, I.3.5#bent
REASON: Commuting a coevaluation through the braiding via the two squares gives the first inverse computation for (3.2.g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.0e80fe117a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.0e80fe117a@L1645-L1647
DISPOSITION: NODE I.3.5#mate-right
REASON: Displayed formula. First composite of the bent crossing is an identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.489d1e6662
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.489d1e6662@L1651-L1653
DISPOSITION: NODE I.3.5#mate-right
REASON: Displayed formula. First composite of the bent crossing is an identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.5.b.5f52113aed
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.5.b.5f52113aed@L1659-L1661
DISPOSITION: NODE I.3.5#mate-right
REASON: Displayed formula 3.5.b. First composite of the bent crossing is an identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.3.322afc8c53
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.3.322afc8c53@L1663-L1684
DISPOSITION: NODE I.3.5#mate-right, I.3.5#bent
REASON: Figure 3.3. The coevaluation naturality and hexagon identity of (3.5.a) is drawn at 1655.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.4.12d44a7c5a
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.4.12d44a7c5a@L1686-L1721
DISPOSITION: NODE I.3.5#mate-right, I.3.5#bent
REASON: Figure 3.4. Contracting the preceding diagram with d(W) yields one inverse composite for the bent crossing in (3.5.b), as explained at 1657.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-bent
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-bent@L1723-L1729
DISPOSITION: NODE I.3.5#bent
REASON: Source argument for Signed mixed crossing relation (g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-mate-left
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-mate-left@L1723-L1729
DISPOSITION: NODE I.3.5#mate-left
REASON: Second composite of the bent crossing is an identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.3.5.c.7d33a6b5c3
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.3.5.c.7d33a6b5c3@L1725-L1727
DISPOSITION: NODE I.3.5#mate-left, I.3.5#bent
REASON: Commuting the evaluation through the braiding establishes the opposite inverse composite in (3.2.g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-twist-square
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-twist-square@L1731-L1743
DISPOSITION: NODE I.3.5#twist-square
REASON: Evaluation of the twist-square relation (h).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.34980b88b4
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.34980b88b4@L1733-L1735
DISPOSITION: NODE I.3.5#twist-square
REASON: Displayed formula. Evaluation of the twist-square relation (h).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.89eccd7469
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.89eccd7469@L1739-L1741
DISPOSITION: NODE I.3.5#twist-square
REASON: Displayed formula. Evaluation of the twist-square relation (h).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.5.473ebddf0e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.5.473ebddf0e@L1745-L1768
DISPOSITION: NODE I.3.5#twist-square
REASON: Figure 3.5. The first diagram at 1743 contracts the ribbon compatibility identity by the evaluation d(V).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-crossing-values
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-crossing-values@L1770-L1770
DISPOSITION: NODE I.3.5#crossing-values
REASON: Source argument for Evaluate Y and T in both signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-tangle-functor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-tangle-functor@L1770-L1770
DISPOSITION: NODE I.3.5#tangle-functor
REASON: Tangle evaluation descends to a tensor functor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-coupon-slides
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-coupon-slides@L1772-L1772
DISPOSITION: NODE I.3.5#coupon-slides
REASON: Evaluation of the two coupon slide families.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.6.f1e8d27e54
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.6.f1e8d27e54@L1774-L1831
DISPOSITION: NODE I.3.5#twist-square
REASON: Figure 3.6. The second diagram at 1743 substitutes the computed inverse dual crossing to give exactly twist-square relation (3.2.h).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-3.7.d35d2cec1f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-3.7.d35d2cec1f@L1833-L1850
DISPOSITION: NODE I.3.5#crossing-values
REASON: Figure 3.7. Line 1770 identifies the diagram for F(T⁻) after (3.1.c); one proves that this value is inverse to c(W*,V*).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-coupon-direction
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-coupon-direction@L1852-L1852
DISPOSITION: NODE I.3.5#coupon-direction
REASON: Replace upwards incident bands by downward dual colors in coupon identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-coupon-slides
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-coupon-slides@L1852-L1854
DISPOSITION: NODE I.3.5#coupon-slides
REASON: Source argument for Evaluation of the two coupon slide families.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-bundle-twist
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-bundle-twist@L1856-L1872
DISPOSITION: NODE I.3.5#bundle-twist
REASON: A full twist of a bundle evaluates to the twist of its tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.e784a869e6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.e784a869e6@L1858-L1860
DISPOSITION: NODE I.3.5#bundle-twist
REASON: Displayed formula. A full twist of a bundle evaluates to the twist of its tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.5-bundle-twist
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.5-bundle-twist@L1862-L1872
DISPOSITION: NODE I.3.5#bundle-twist
REASON: Source argument for A full twist of a bundle evaluates to the twist of its tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.330f800c8b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.330f800c8b@L1864-L1866
DISPOSITION: NODE I.3.5#bundle-twist
REASON: Displayed formula. Source argument for A full twist of a bundle evaluates to the twist of its tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.93a1bf271f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.93a1bf271f@L1870-L1872
DISPOSITION: NODE I.3.5#bundle-twist
REASON: Displayed formula. Source argument for A full twist of a bundle evaluates to the twist of its tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.3.5-coupon-turn
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.3.5-coupon-turn@L1874-L1880
DISPOSITION: NODE I.3.5#coupon-turn
REASON: Evaluation of rotating an arbitrary coupon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.4b538a137c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.4b538a137c@L1876-L1878
DISPOSITION: NODE I.3.5#coupon-turn
REASON: Displayed formula. Evaluation of rotating an arbitrary coupon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.tangle-word-outline
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.tangle-word-outline@L1882-L1888
DISPOSITION: NODE I.3.3, I.3.4
REASON: Outlines the sequence of moves and heights leading to presentation completeness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.1-compose-tensor
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.1-compose-tensor@L1890-L1898
DISPOSITION: NODE I.3.1#compose-tensor
REASON: Source argument for Composition and tensor of realized words.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.2
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.2@L1890-L1900
DISPOSITION: NODE I.4.2
REASON: Word equivalence and a strict monoidal presentation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.4.2.1.cbb6a4c0dd
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.4.2.1.cbb6a4c0dd@L1902-L1902
DISPOSITION: NODE I.4.2.1
REASON: Lemma 4.2.1. External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.2.1
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.2.1@L1902-L1906
DISPOSITION: NODE I.4.2.1
REASON: External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1234a467f9
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1234a467f9@L1904-L1906
DISPOSITION: NODE I.4.2.1
REASON: Displayed formula. External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.2.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.2.1@L1908-L1916
DISPOSITION: NODE I.4.2.1
REASON: Source argument for External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.6cb1a0b576
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.6cb1a0b576@L1910-L1912
DISPOSITION: NODE I.4.2.1
REASON: Displayed formula. Source argument for External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.f932506f38
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.f932506f38@L1914-L1916
DISPOSITION: NODE I.4.2.1
REASON: Displayed formula. Source argument for External identity factors distribute over a composite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.2.2
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.2.2@L1918-L1918
DISPOSITION: NODE I.4.2.2
REASON: Two operations on disjoint factors commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.2.2
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.2.2@L1920-L1924
DISPOSITION: NODE I.4.2.2
REASON: Source argument for Two operations on disjoint factors commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.1fc394e5a8
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.1fc394e5a8@L1922-L1924
DISPOSITION: NODE I.4.2.2
REASON: Displayed formula. Source argument for Two operations on disjoint factors commute.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.lemma.4.2.3.731ec9a303
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.lemma.4.2.3.731ec9a303@L1926-L1926
DISPOSITION: NODE I.4.2.3
REASON: Lemma 4.2.3. Layered normal form for a word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.2.3
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.2.3@L1926-L1932
DISPOSITION: NODE I.4.2.3
REASON: Layered normal form for a word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.4.2.a.4054b01aef
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.4.2.a.4054b01aef@L1928-L1930
DISPOSITION: NODE I.4.2.3
REASON: Displayed formula 4.2.a. Layered normal form for a word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.2.3
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.2.3@L1934-L1942
DISPOSITION: NODE I.4.2.3
REASON: Source argument for Layered normal form for a word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.2e5c69d1a4
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.2e5c69d1a4@L1938-L1940
DISPOSITION: NODE I.4.2.3
REASON: Displayed formula. Source argument for Layered normal form for a word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.3
KIND: definition
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.3@L1944-L1944
DISPOSITION: NODE I.4.3
REASON: Read a colored tangle diagram by decreasing height.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.4
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.4@L1946-L1946
DISPOSITION: NODE I.4.4
REASON: All eight oriented second Reidemeister moves preserve the word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.4-mixed
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.4-mixed@L1946-L1948
DISPOSITION: NODE I.4.4#mixed
REASON: Oriented Reidemeister II with downward or mixed strands.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.4-mixed
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.4-mixed@L1948-L1948
DISPOSITION: NODE I.4.4#mixed
REASON: Source argument for Oriented Reidemeister II with downward or mixed strands.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.4-up
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.4-up@L1948-L1948
DISPOSITION: NODE I.4.4#up
REASON: Source argument for Reidemeister II on two upwards strands.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.4
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.4@L1948-L2050
DISPOSITION: NODE I.4.4
REASON: Source argument for All eight oriented second Reidemeister moves preserve the word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.4-up
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.4-up@L1948-L2050
DISPOSITION: NODE I.4.4#up
REASON: Reidemeister II on two upwards strands.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.1.008e1aab4f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.1.008e1aab4f@L2049-L2049
DISPOSITION: NODE I.4.4
REASON: Figure 4.1. Source argument for All eight oriented second Reidemeister moves preserve the word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.third-move-intro
KIND: heading
SOURCE: sources/turaev94_ch1.md#ch1.third-move-intro@L2051-L2051
DISPOSITION: NODE I.4.5.1
REASON: The paragraph begins the definition of oriented Ω₃ and resumes at line 2069 after the preceding section’s Figure 4.2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.second-move-fig-four-two
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.second-move-fig-four-two@L2053-L2067
DISPOSITION: NODE I.4.4#up
REASON: Figure 4.2 is the Ω₂,₇ computation with both strands up; case 8 uses its mirror at 1948. The caption interrupts the sentence about Figure 4.3 and the OCR arrows alone do not determine its crossing signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.2.4692681a04
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.2.4692681a04@L2067-L2067
DISPOSITION: NODE I.4.4#up
REASON: Figure 4.2. Figure 4.2 is the Ω₂,₇ computation with both strands up; case 8 uses its mirror at 1948. The caption interrupts the sentence about Figure 4.3 and the OCR arrows alone do not determine its crossing signs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.third-move-fig-four-three
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.third-move-fig-four-three@L2069-L2088
DISPOSITION: NODE I.4.5.1
REASON: Figure 4.3 identifies the three-line configurations for compatible crossing triples; diagrams on the two sides define goodness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.5.1
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.5.1@L2069-L2090
DISPOSITION: NODE I.4.5.1
REASON: All compatible crossing triples are good.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.3.d7a9810b0e
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.3.d7a9810b0e@L2084-L2084
DISPOSITION: NODE I.4.5.1
REASON: Figure 4.3. Figure 4.3 identifies the three-line configurations for compatible crossing triples; diagrams on the two sides define goodness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.claim.4.5.1.56662b2a33
KIND: claim
SOURCE: sources/turaev94_ch1.md#ch1.claim.4.5.1.56662b2a33@L2090-L2090
DISPOSITION: NODE I.4.5.1
REASON: Claim 4.5.1. All compatible crossing triples are good.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.5.1
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.5.1@L2092-L2153
DISPOSITION: NODE I.4.5.1
REASON: Source argument for All compatible crossing triples are good.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.5-symmetries
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.5-symmetries@L2094-L2096
DISPOSITION: NODE I.4.5#symmetries
REASON: Reflections and permutations of compatible triples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.5-down
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.5-down@L2098-L2098
DISPOSITION: NODE I.4.5#down
REASON: Third move for three downward strands.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.5-bend
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.5-bend@L2100-L2151
DISPOSITION: NODE I.4.5#bend
REASON: Bending an upward line in a compatible triple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.4.156bb46360
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.4.156bb46360@L2113-L2113
DISPOSITION: NODE I.4.5#bend
REASON: Figure 4.4. Bending an upward line in a compatible triple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.5.6beb0c95c0
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.5.6beb0c95c0@L2132-L2132
DISPOSITION: NODE I.4.5#bend
REASON: Figure 4.5. Bending an upward line in a compatible triple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.6.a892d246db
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.6.a892d246db@L2149-L2149
DISPOSITION: NODE I.4.5#bend
REASON: Figure 4.6. Bending an upward line in a compatible triple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6@L2155-L2160
DISPOSITION: NODE I.4.6
REASON: Boundary-fixed planar isotopies preserve the diagram word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6-classify
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6-classify@L2155-L2189
DISPOSITION: NODE I.4.6#classify
REASON: Classification of generic planar deformations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6-basic
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6-basic@L2157-L2159
DISPOSITION: NODE I.4.6#basic
REASON: Generic motion, height interchange, and right snake birth.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.7.1bf981eb2b
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.7.1bf981eb2b@L2170-L2170
DISPOSITION: NODE I.4.6#classify
REASON: Figure 4.7. Classification of generic planar deformations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.6
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.6@L2172-L2257
DISPOSITION: NODE I.4.6
REASON: Source argument for Boundary-fixed planar isotopies preserve the diagram word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.8.e49eebaef0
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.8.e49eebaef0@L2187-L2187
DISPOSITION: NODE I.4.6#classify
REASON: Figure 4.8. Classification of generic planar deformations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.6-basic
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.6-basic@L2191-L2199
DISPOSITION: NODE I.4.6#basic
REASON: The sentence interrupted after 2191 resumes at 2199 and treats deformations I, II and the right-oriented III; the intervening Figure 4.9 is separately assigned to the deformation classification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.733c101a98
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.733c101a98@L2193-L2195
DISPOSITION: NODE I.4.6#classify
REASON: The OCR fragments at 2193–2195 belong to Figure 4.9, the crossing-point deformation described at 2189; the surrounding sentence about type (I) resumes at 2199.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.9.0f1f933025
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.9.0f1f933025@L2197-L2197
DISPOSITION: NODE I.4.6#classify
REASON: Figure 4.9. Line 2189 omits this crossing-point deformation from the list because it factors into the four types. The caption interrupts the invariance argument at 2191–2199.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6-right-cup
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6-right-cup@L2201-L2211
DISPOSITION: NODE I.4.6#right-cup
REASON: Type IV with right-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.10.2108153021
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.10.2108153021@L2211-L2211
DISPOSITION: NODE I.4.6#right-cup
REASON: Figure 4.10. Type IV with right-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6-left-cup
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6-left-cup@L2213-L2255
DISPOSITION: NODE I.4.6#left-cup
REASON: Type IV with left-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.b7e1dd7d49
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.b7e1dd7d49@L2215-L2217
DISPOSITION: NODE I.4.6#left-cup
REASON: Displayed formula. Type IV with left-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.11.7e435655f1
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.11.7e435655f1@L2235-L2235
DISPOSITION: NODE I.4.6#left-cup
REASON: Figure 4.11. Type IV with left-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.12.0f62b192f4
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.12.0f62b192f4@L2253-L2253
DISPOSITION: NODE I.4.6#left-cup
REASON: Figure 4.12. Type IV with left-oriented cup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.6-opposite-snake
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.6-opposite-snake@L2257-L2257
DISPOSITION: NODE I.4.6#opposite-snake
REASON: Source argument for Type III in the reverse orientations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.6-opposite-snake
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.6-opposite-snake@L2257-L2267
DISPOSITION: NODE I.4.6#opposite-snake
REASON: The argument at 2257 starts with Figure 4.13 and pulls the ends through prior moves. Although it also refers to the last diagram of Figure 4.15, the pair of opposite curls depicted in Figures 4.14–4.15 is computed separately in I.4.7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.13.b111ed7e0c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.13.b111ed7e0c@L2267-L2267
DISPOSITION: NODE I.4.6#opposite-snake
REASON: Figure 4.13. Type III in the reverse orientations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.14.d0f7431ad6
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.14.d0f7431ad6@L2268-L2276
DISPOSITION: NODE I.4.7
REASON: Figure 4.14. The move Ω₀ inserts a positive and a negative curl on a strand, as specified at 2287.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.15.a6e2579510
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.15.a6e2579510@L2277-L2285
DISPOSITION: NODE I.4.7
REASON: Figure 4.15. The two curl words evaluate modulo tangle relations to φ and φ′ in the Ω₀ argument at 2289–2291. The earlier opposite-snake argument at 2257 also refers to the last diagram.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.7
KIND: lemma
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.7@L2287-L2289
DISPOSITION: NODE I.4.7
REASON: Cancelling a pair of opposite curls.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.4.7
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.4.7@L2289-L2291
DISPOSITION: NODE I.4.7
REASON: Source argument for Cancelling a pair of opposite curls.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Tr.151385f197
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Tr.151385f197@L2293-L2293
DISPOSITION: NODE I.3.3
REASON: Citation Tr. Source argument for Completeness of the tangle relations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.3
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.3@L2293-L2293
DISPOSITION: NODE I.3.3
REASON: Line 2293 first normalizes arbitrary words by I.4.2.3, realizes the resulting layers, and applies invariance under planar isotopy and the framed Reidemeister moves.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-RibbonTangleCompleteness
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-RibbonTangleCompleteness@L2293-L2293
DISPOSITION: NODE RibbonTangleCompleteness
REASON: Source argument for Tangle generation, realization and completeness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.8-normal-realization
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.8-normal-realization@L2293-L2293
DISPOSITION: NODE I.4.8#normal-realization
REASON: After normalization, realize layered words by diagrams; the read word for a twist curl is equivalent to its generator by I.4.7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.8-reidemeister
KIND: external
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.8-reidemeister@L2293-L2293
DISPOSITION: NODE I.4.8#reidemeister
REASON: Framed Reidemeister theorem for tangle diagrams.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.9-horizontal
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.9-horizontal@L2295-L2295
DISPOSITION: NODE I.4.9#horizontal
REASON: Reduce coupon isotopy to horizontal bases and integral turns.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.9-rotation-topology
KIND: external
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.9-rotation-topology@L2295-L2295
DISPOSITION: NODE I.4.9#rotation-topology
REASON: Loops of coupon frames.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-I.3.4
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-I.3.4@L2295-L2336
DISPOSITION: NODE I.3.4
REASON: Source argument for Completeness of the graph relations with coupons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.proof-RibbonGraphCompleteness
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.proof-RibbonGraphCompleteness@L2295-L2336
DISPOSITION: NODE RibbonGraphCompleteness
REASON: Source argument for Graph generation, realization and completeness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.coupon-rotation-fig-four-sixteen
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.coupon-rotation-fig-four-sixteen@L2297-L2305
DISPOSITION: NODE I.4.9#horizontal
REASON: Figure 4.16 depicts a full-turn coupon isotopy, with one top and one bottom band. The generated electrical-circuit caption at 2302 does not describe the source construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.16.6a9064171f
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.16.6a9064171f@L2305-L2305
DISPOSITION: NODE I.4.9#horizontal
REASON: Figure 4.16. Figure 4.16 depicts a full-turn coupon isotopy, with one top and one bottom band. The generated electrical-circuit caption at 2302 does not describe the source construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.9-turn
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.9-turn@L2307-L2317
DISPOSITION: NODE I.4.9#turn
REASON: Full turn of one coupon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.coupon-rotation-fig-four-seventeen
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.coupon-rotation-fig-four-seventeen@L2309-L2317
DISPOSITION: NODE I.4.9#turn
REASON: Figure 4.17 decomposes the rotation using the bundle twist. The OCR caption at 2314 mistakes the coupon illustration for a circuit; the source prose at 2307 identifies it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.17.9783bb17ee
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.17.9783bb17ee@L2317-L2317
DISPOSITION: NODE I.4.9#turn
REASON: Figure 4.17. Figure 4.17 decomposes the rotation using the bundle twist. The OCR caption at 2314 mistakes the coupon illustration for a circuit; the source prose at 2307 identifies it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.record-I.4.9-cross-coupon
KIND: proof-region
SOURCE: sources/turaev94_ch1.md#ch1.record-I.4.9-cross-coupon@L2319-L2336
DISPOSITION: NODE I.4.9#cross-coupon
REASON: Horizontal coupon motions and pushes across coupons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.coupon-slide-fig-four-eighteen
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.coupon-slide-fig-four-eighteen@L2321-L2336
DISPOSITION: NODE I.4.9#cross-coupon
REASON: Figure 4.18 is an example for the upward long strand. The generated flowchart is unrelated to the knot diagram; line 2319 describes the argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.display.Figure-4.18.e4a830fa0c
KIND: display
SOURCE: sources/turaev94_ch1.md#ch1.display.Figure-4.18.e4a830fa0c@L2336-L2336
DISPOSITION: NODE I.4.9#cross-coupon
REASON: Figure 4.18. Figure 4.18 is an example for the upward long strand. The generated flowchart is unrelated to the knot diagram; line 2319 describes the argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.notes-braiding
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.notes-braiding@L2338-L2346
DISPOSITION: EXCLUDED
REASON: Bibliographic credits for braiding, twist, duality, graphical notation and parallel Hopf structures; no cited result here replaces the numbered first-edition proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.JS1-JS3-Sh.87c55684f7
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.JS1-JS3-Sh.87c55684f7@L2340-L2340
DISPOSITION: EXCLUDED
REASON: Citation JS1, JS3, Sh. Bibliographic credits for braiding, twist, duality, graphical notation and parallel Hopf structures; no cited result here replaces the numbered first-edition proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Dr1-Dr2-Ji1-RT1.f026a5f41c
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Dr1-Dr2-Ji1-RT1.f026a5f41c@L2342-L2342
DISPOSITION: EXCLUDED
REASON: Citation Dr1, Dr2, Ji1, RT1. Bibliographic credits for braiding, twist, duality, graphical notation and parallel Hopf structures; no cited result here replaces the numbered first-edition proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.KeL-FY1-JS1-JS3-JS2.3ba84d6a67
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.KeL-FY1-JS1-JS3-JS2.3ba84d6a67@L2344-L2344
DISPOSITION: EXCLUDED
REASON: Citation KeL, FY1, JS1, JS3, JS2. Bibliographic credits for braiding, twist, duality, graphical notation and parallel Hopf structures; no cited result here replaces the numbered first-edition proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Pe-JS3.450800f68e
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Pe-JS3.450800f68e@L2346-L2346
DISPOSITION: EXCLUDED
REASON: Citation Pe, JS3. Bibliographic credits for braiding, twist, duality, graphical notation and parallel Hopf structures; no cited result here replaces the numbered first-edition proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Ye1-FY1-FY2-Tu6.d96ac6780a
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Ye1-FY1-FY2-Tu6.d96ac6780a@L2348-L2348
DISPOSITION: EXCLUDED
REASON: Citation Ye1, FY1, FY2, Tu6. Historical attribution to Yetter, Reshetikhin–Turaev and Turaev. The operator and presentation proofs themselves are supplied in I.3–4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.notes-graphs
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.notes-graphs@L2348-L2352
DISPOSITION: EXCLUDED
REASON: Historical attribution to Yetter, Reshetikhin–Turaev and Turaev. The operator and presentation proofs themselves are supplied in I.3–4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.RT1.dcdf50fbff
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.RT1.dcdf50fbff@L2350-L2350
DISPOSITION: EXCLUDED
REASON: Citation RT1. Historical attribution to Yetter, Reshetikhin–Turaev and Turaev. The operator and presentation proofs themselves are supplied in I.3–4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch1.citation.Ye1-Tu6.ab283a3d5f
KIND: citation
SOURCE: sources/turaev94_ch1.md#ch1.citation.Ye1-Tu6.ab283a3d5f@L2352-L2352
DISPOSITION: EXCLUDED
REASON: Citation Ye1, Tu6. Historical attribution to Yetter, Reshetikhin–Turaev and Turaev. The operator and presentation proofs themselves are supplied in I.3–4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

## sources/turaev94_ch2.md

ITEM: II.inv.I-4-proof-tail
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.I-4-proof-tail@L1-L9
DISPOSITION: NODE RibbonGraphCompleteness
REASON: Surviving Chapter I proof tail, separating coupon height interchange, overpasses, underpasses and Figures 4.17–4.18.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-4.17.9783bb17ee
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-4.17.9783bb17ee@L4-L4
DISPOSITION: NODE RibbonGraphCompleteness
REASON: Figure 4.17. Surviving Chapter I proof tail, separating coupon height interchange, overpasses, underpasses and Figures 4.17–4.18.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-4.18.e4a830fa0c
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-4.18.e4a830fa0c@L9-L9
DISPOSITION: NODE RibbonGraphCompleteness
REASON: Figure 4.18. Surviving Chapter I proof tail, separating coupon height interchange, overpasses, underpasses and Figures 4.17–4.18.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.I-historical-notes
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.I-historical-notes@L11-L25
DISPOSITION: EXCLUDED
REASON: Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.JS1-JS3-Sh.166dd69dd4
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.JS1-JS3-Sh.166dd69dd4@L13-L13
DISPOSITION: EXCLUDED
REASON: Citation JS1, JS3, Sh. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Dr1-Dr2-Ji1-RT1.cad2e40260
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Dr1-Dr2-Ji1-RT1.cad2e40260@L15-L15
DISPOSITION: EXCLUDED
REASON: Citation Dr1, Dr2, Ji1, RT1. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.KeL-FY1-JS1-JS3-JS2.d0e49c9fe4
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.KeL-FY1-JS1-JS3-JS2.d0e49c9fe4@L17-L17
DISPOSITION: EXCLUDED
REASON: Citation KeL, FY1, JS1, JS3, JS2. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Pe-JS3.c4bff65abb
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Pe-JS3.c4bff65abb@L19-L19
DISPOSITION: EXCLUDED
REASON: Citation Pe, JS3. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Ye1-FY1-FY2-Tu6.d96ac6780a
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Ye1-FY1-FY2-Tu6.d96ac6780a@L21-L21
DISPOSITION: EXCLUDED
REASON: Citation Ye1, FY1, FY2, Tu6. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.RT1.dcdf50fbff
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.RT1.dcdf50fbff@L23-L23
DISPOSITION: EXCLUDED
REASON: Citation RT1. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Ye1-Tu6.ab283a3d5f
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Ye1-Tu6.ab283a3d5f@L25-L25
DISPOSITION: EXCLUDED
REASON: Citation Ye1, Tu6. Historical attribution of the ribbon axioms, graphical calculus and diagram presentation, with no further mathematical premise in these notes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.outline-1
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.outline-1@L27-L33
DISPOSITION: NODE II.1.4
REASON: Purpose and structure of the modular axioms. The wider TQFT motivation belongs to later chapters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Ma2.00d7c0aa21
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Ma2.00d7c0aa21@L35-L35
DISPOSITION: NODE II.1.1
REASON: Citation Ma2. The ground ring and the bilinear ribbon Ab-category
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.1
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.1@L35-L49
DISPOSITION: NODE II.1.1
REASON: The commuting tensor-unit endomorphisms define K. Naturality and the two unit braidings identify the two scalar actions and give K-bilinearity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.5a15a0f935
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.5a15a0f935@L41-L43
DISPOSITION: NODE II.1.1
REASON: Displayed formula. The ground ring and the bilinear ribbon Ab-category
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.2
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.2@L51-L53
DISPOSITION: NODE II.1.2
REASON: Simple objects over the ground ring
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.simple-dual-remark
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.simple-dual-remark@L55-L55
DISPOSITION: EXCLUDED
REASON: Closure of abstract simple objects under isomorphism or duality is contextual; tensor products need not be simple. The used simple colors and their dual representatives are axioms in this development.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.3
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.3@L57-L71
DISPOSITION: NODE II.1.3
REASON: Domination by finitely many identity factors and its equivalent characterization by the additive span of the images of composition pairings.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.1.3.a.6287b0a02d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.1.3.a.6287b0a02d@L61-L63
DISPOSITION: NODE II.1.3
REASON: Displayed formula 1.3.a. Finite domination of an identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.c4f290066c
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.c4f290066c@L67-L69
DISPOSITION: NODE II.1.3
REASON: The images of the composition pairings into End(V) additively generate it exactly when the given family dominates V.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.direct-sum-remark
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.direct-sum-remark@L73-L73
DISPOSITION: EXCLUDED
REASON: Reformulation using direct-sum objects presupposes extra structure explicitly not needed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4@L75-L97
DISPOSITION: NODE II.1.4
REASON: Modular axioms and the monodromy matrix
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.S-symmetry
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.S-symmetry@L83-L93
DISPOSITION: NODE II.1.4#S-symmetry
REASON: Symmetry and the unit row of S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.unit-row
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.unit-row@L89-L93
DISPOSITION: NODE II.1.4#unit-row
REASON: The unit row and column calculation at line 92 is shared by both proofs of symmetry.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.a546ce37f1
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.a546ce37f1@L85-L87
DISPOSITION: NODE II.1.4#S-symmetry
REASON: Displayed formula. Symmetry and the unit row of S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.cyclic-route
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.cyclic-route@L89-L89
DISPOSITION: NODE II.1.4#cyclic-route
REASON: Line 89 gives one of the two alternative arguments for S_ij=S_ji.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.hopf-route
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.hopf-route@L89-L89
DISPOSITION: NODE II.1.4#hopf-route
REASON: Line 89 gives one of the two alternative arguments for S_ij=S_ji.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.a86a13371c
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.a86a13371c@L91-L93
DISPOSITION: NODE II.1.4#unit-row
REASON: Both unit braidings are identities; the trace of the resulting identity is the color dimension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.unit-dimension
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.unit-dimension@L99-L99
DISPOSITION: NODE II.1.4#unit-dimension
REASON: Unit quantum dimensions from an invertible Hopf matrix
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.degenerate-scalars
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.degenerate-scalars@L99-L103
DISPOSITION: NODE II.1.4#degenerate-scalars
REASON: Zero-ring boundary of deductions using dual-index separation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.dual-index
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.dual-index@L101-L101
DISPOSITION: NODE II.1.4#dual-index
REASON: Dual colors and their involution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.coherence
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.coherence@L103-L103
DISPOSITION: NODE I.1.1#coherence
REASON: Mac Lane monoidal strictification
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.4.transport
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.4.transport@L103-L103
DISPOSITION: NODE II.1.4#transport
REASON: II.1.4 reduces to strict modular categories. XI.1.4 supplies the structure-preserving sequence equivalence; the named comparisons on the frozen carriers require additional justification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.strict-proof-standing
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.strict-proof-standing@L103-L105
DISPOSITION: NODE II.1.4#transport, XI.1.4
REASON: The reduction to the strict setting uses the sequence-category equivalence described in XI.1.4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.5
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.5@L105-L107
DISPOSITION: NODE II.1.5
REASON: Orthogonality of distinct modular simple colors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.1.5.0c179254f8
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.1.5.0c179254f8@L107-L107
DISPOSITION: NODE II.1.5
REASON: Lemma 1.5. Orthogonality of distinct modular simple colors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.5.encircling
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.5.encircling@L109-L113
DISPOSITION: NODE II.1.5#encircling
REASON: Evaluating a loop about a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.1.5.a.5c545f0d6f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.1.5.a.5c545f0d6f@L111-L113
DISPOSITION: NODE II.1.5#encircling
REASON: Displayed formula 1.5.a. Evaluating a loop about a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.linear-combination
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.linear-combination@L115-L124
DISPOSITION: NODE II.1.5
REASON: Figure 1.1 and (1.5.b) commute the arbitrary morphism with encircling; an inverse row of S isolates its column.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.1.5.b.d20beec8c1
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.1.5.b.d20beec8c1@L117-L119
DISPOSITION: NODE II.1.5
REASON: Displayed formula 1.5.b. Figure 1.1 and (1.5.b) commute the arbitrary morphism with encircling; an inverse row of S isolates its column.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-1.1.55bcb55bed
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-1.1.55bcb55bed@L122-L122
DISPOSITION: NODE II.1.5
REASON: Figure 1.1. Figure 1.1 and (1.5.b) commute the arbitrary morphism with encircling; an inverse row of S isolates its column.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.1.6
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.1.6@L126-L148
DISPOSITION: NODE II.1.6
REASON: Global dimension, rank, twist eigenvalues and anomaly
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ModularUnits
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.ModularUnits@L126-L148
DISPOSITION: NODE ModularUnits
REASON: Units of the anomaly, global dimension, and every existing rank
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.1.6.a.e97da1bf2c
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.1.6.a.e97da1bf2c@L128-L130
DISPOSITION: NODE II.1.6
REASON: Displayed formula 1.6.a. Global dimension, rank, twist eigenvalues and anomaly
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.base-extension
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.base-extension@L134-L140
DISPOSITION: EXCLUDED
REASON: Optional scalar extension adjoining a rank. The frozen exports quantify over the original ring and an existing rank where required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.cfc0570d21
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.cfc0570d21@L136-L138
DISPOSITION: EXCLUDED
REASON: Displayed formula. Optional scalar extension adjoining a rank. The frozen exports quantify over the original ring and an existing rank where required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.fa3863f8ea
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.fa3863f8ea@L144-L146
DISPOSITION: NODE II.1.6
REASON: Displayed formula. Global dimension, rank, twist eigenvalues and anomaly
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.modular-examples
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.modular-examples@L150-L160
DISPOSITION: EXCLUDED
REASON: Proj(K) and graded bicharacter examples test modularity and distinguish axioms; no example is consumed.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.96a3fe98db
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.96a3fe98db@L156-L158
DISPOSITION: EXCLUDED
REASON: Displayed formula. Proj(K) and graded bicharacter examples test modularity and distinguish axioms; no example is consumed.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.field-reformulation
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.field-reformulation@L162-L162
DISPOSITION: EXCLUDED
REASON: Field or special-ring characterization by all simple isomorphism classes adds hypotheses not made in the roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.linear-trace-exercise
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.linear-trace-exercise@L164-L164
DISPOSITION: NODE II.1.9.1
REASON: Exercise II.1.9.1 asks for K-linearity of trace and dualization; these are used respectively for negligible Hom subgroups and for passing duals through differences.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.mirror-exercise
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.mirror-exercise@L166-L166
DISPOSITION: EXCLUDED
REASON: Mirror modularity and the mirror S matrix are unused by the selected identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.surgery-outline
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.surgery-outline@L168-L174
DISPOSITION: NODE SurgeryNormalization
REASON: Fixes a strict modular category with chosen rank and explains evaluation by sums over colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.2.1.signature
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.2.1.signature@L176-L180
DISPOSITION: NODE II.2.1#signature
REASON: Integer signature of the real intersection form of the oriented surgery trace; σ(∅)=0.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.surgery-presentation
KIND: external
SOURCE: sources/turaev94_ch2.md#II.inv.surgery-presentation@L182-L182
DISPOSITION: EXCLUDED
REASON: Lickorish–Wallace and the cited Rokhlin bounding result supply presentations for arbitrary abstract manifolds. Here all quantified frozen surgery inputs already carry presentations; no global surjectivity or four-dimensional filling theorem is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Li1-Wal.77f0dd1885
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Li1-Wal.77f0dd1885@L182-L182
DISPOSITION: EXCLUDED
REASON: Citation Li1, Wal. Lickorish–Wallace and the cited Rokhlin bounding result supply presentations for arbitrary abstract manifolds. Here all quantified frozen surgery inputs already carry presentations; no global surjectivity or four-dimensional filling theorem is required.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.KirbyInvariance.projections
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.KirbyInvariance.projections@L184-L186
DISPOSITION: NODE KirbyInvariance#projections
REASON: Existence and compatibility of colored surgery projections
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.2.2.sum
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.2.2.sum@L184-L198
DISPOSITION: NODE II.2.2#sum
REASON: Dimension-weighted sum over surgery colorings
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.euclidean-representatives
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.euclidean-representatives@L184-L184
DISPOSITION: NODE II.2.2#euclidean-representatives
REASON: Pass from S³ isotopy classes of links or closed ribbon graphs to representatives in ℝ³. The source asserts both existence and independence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2a71b5d916
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2a71b5d916@L188-L190
DISPOSITION: NODE II.2.2#sum
REASON: Displayed formula. Dimension-weighted sum over surgery colorings
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.ced7fbdfdb
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.ced7fbdfdb@L194-L196
DISPOSITION: NODE II.2.2#sum
REASON: Displayed formula. Dimension-weighted sum over surgery colorings
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.2.2.1.17033138b8
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.2.2.1.17033138b8@L200-L200
DISPOSITION: NODE II.2.2.1
REASON: Lemma 2.2.1. Unoriented surgery link sum
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.2.2.1
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.2.2.1@L200-L202
DISPOSITION: NODE II.2.2.1
REASON: Flipping one surgery component preserves the weighted sum. For a nontrivial scalar ring dualization reindexes the colorings; scalar equality suffices for the zero ring.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.normalized-empty-link-case
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.normalized-empty-link-case@L204-L214
DISPOSITION: NODE SurgeryNormalization, II.2.3.2
REASON: Equation (2.2.a) and Theorem 2.2.2 are the empty-Ω specialization of the normalization and invariant. Negative powers require the units obtained later.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2.2.a.536969d775
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2.2.a.536969d775@L206-L208
DISPOSITION: NODE SurgeryNormalization, II.2.3.2
REASON: Displayed formula 2.2.a. Equation (2.2.a) and Theorem 2.2.2 are the empty-Ω specialization of the normalization and invariant. Negative powers require the units obtained later.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.theorem.2.2.2.709d1577a8
KIND: theorem
SOURCE: sources/turaev94_ch2.md#ch2.theorem.2.2.2.709d1577a8@L210-L210
DISPOSITION: NODE SurgeryNormalization, II.2.3.2
REASON: Theorem 2.2.2. Equation (2.2.a) and Theorem 2.2.2 are the empty-Ω specialization of the normalization and invariant. Negative powers require the units obtained later.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.meta-questions
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.meta-questions@L216-L218
DISPOSITION: NODE II.2.1#nullity
REASON: Line 218 identifies b₁(M) as the nullity of the real surgery form. The discussion of freedom of color weights, Betti-parity corollaries and rank choices is motivational or downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Wi2.6655d096cc
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Wi2.6655d096cc@L220-L220
DISPOSITION: EXCLUDED
REASON: Citation Wi2. The evaluated empty graph at S³ and S¹×S², comparison to Witten and [RT2,TW] normalization are applications. The comparison for the particular colored Hopf graph is recorded in II.3.8.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.normalization-examples
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.normalization-examples@L220-L226
DISPOSITION: EXCLUDED
REASON: The evaluated empty graph at S³ and S¹×S², comparison to Witten and [RT2,TW] normalization are applications. The comparison for the particular colored Hopf graph is recorded in II.3.8.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2.2.b.c9e48a3ca2
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2.2.b.c9e48a3ca2@L222-L224
DISPOSITION: EXCLUDED
REASON: Displayed formula 2.2.b. The evaluated empty graph at S³ and S¹×S², comparison to Witten and [RT2,TW] normalization are applications. The comparison for the particular colored Hopf graph is recorded in II.3.8.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.RT2-TW.2e5fd3d8de
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.RT2-TW.2e5fd3d8de@L226-L226
DISPOSITION: EXCLUDED
REASON: Citation RT2, TW. The evaluated empty graph at S³ and S¹×S², comparison to Witten and [RT2,TW] normalization are applications. The comparison for the particular colored Hopf graph is recorded in II.3.8.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.lens-space-examples
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.lens-space-examples@L228-L240
DISPOSITION: EXCLUDED
REASON: Lens-space examples and circle-bundle extensions are later applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.9bcbc520ab
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.9bcbc520ab@L230-L232
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lens-space examples and circle-bundle extensions are later applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.b3890c77ba
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.b3890c77ba@L236-L238
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lens-space examples and circle-bundle extensions are later applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.closed-ribbon-graphs
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.closed-ribbon-graphs@L242-L250
DISPOSITION: NODE II.2.2#sum, KirbyInvariance#projections
REASON: The decoration is a disjoint closed colored graph; only the surgery components are summed.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.2.3.1
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.2.3.1@L242-L254
DISPOSITION: NODE II.2.3.1
REASON: With a fixed modular family and fixed v-colored graph, the dimension-weighted scalar is independent of all choices of surgery-component orientations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.SurgeryNormalization
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.SurgeryNormalization@L242-L259
DISPOSITION: NODE SurgeryNormalization
REASON: Unique normalized evaluation on sliced surgery diagrams
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.SurgeryNormalization.sliced-formula
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.SurgeryNormalization.sliced-formula@L242-L259
DISPOSITION: NODE SurgeryNormalization#sliced-formula
REASON: Interpret the presentation formula on the sliced-diagram carrier
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.1008c97a15
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.1008c97a15@L246-L248
DISPOSITION: NODE II.2.2#sum, KirbyInvariance#projections
REASON: Displayed formula. The decoration is a disjoint closed colored graph; only the surgery components are summed.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.2.3.1.e70ada9e5c
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.2.3.1.e70ada9e5c@L252-L252
DISPOSITION: NODE II.2.3.1
REASON: Lemma 2.3.1. Unoriented sum in the presence of a fixed colored graph
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.KirbyInvariance
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.KirbyInvariance@L252-L264
DISPOSITION: NODE KirbyInvariance
REASON: Normalized surgery invariant of geometric presentations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.2.3.2
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.II.2.3.2@L256-L264
DISPOSITION: NODE II.2.3.2
REASON: Topological invariance of τ for a closed oriented graph pair
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.23645a532f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.23645a532f@L258-L260
DISPOSITION: NODE II.2.3.2
REASON: Displayed formula. Topological invariance of τ for a closed oriented graph pair
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.theorem.2.3.2.0da32d966d
KIND: theorem
SOURCE: sources/turaev94_ch2.md#ch2.theorem.2.3.2.0da32d966d@L262-L262
DISPOSITION: NODE II.2.3.2
REASON: Theorem 2.3.2. Topological invariance of τ for a closed oriented graph pair
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.link-isotopy-specialization
KIND: corollary
SOURCE: sources/turaev94_ch2.md#II.inv.link-isotopy-specialization@L266-L266
DISPOSITION: EXCLUDED
REASON: Specializing an arbitrary graph invariant to annuli introduces no new premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.S3-specialization
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.S3-specialization@L268-L268
DISPOSITION: NODE II.3.8.1
REASON: For a graph in S³ the empty surgery gives D⁻¹F(Ω), used for the Hopf-link comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.connected-sum
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.connected-sum@L269-L274
DISPOSITION: EXCLUDED
REASON: Connected sum multiplicativity and analogous assertions about other graph properties are unconsumed corollaries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2.3.a.4a643ea907
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2.3.a.4a643ea907@L270-L272
DISPOSITION: EXCLUDED
REASON: Displayed formula 2.3.a. Connected sum multiplicativity and analogous assertions about other graph properties are unconsumed corollaries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.disconnected
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.disconnected@L276-L276
DISPOSITION: EXCLUDED
REASON: Extension by products over connected components is not used for the surgery-pair domain.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.reverse-gauss
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.reverse-gauss@L278-L288
DISPOSITION: EXCLUDED
REASON: Positive Gauss sum times negative Gauss sum from topological invariance is a downstream corollary. It is not an acyclic source for the unit proof here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.86051ea01f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.86051ea01f@L280-L282
DISPOSITION: EXCLUDED
REASON: Displayed formula. Positive Gauss sum times negative Gauss sum from topological invariance is a downstream corollary. It is not an acyclic source for the unit proof here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2.4.a.223f7d00c3
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2.4.a.223f7d00c3@L286-L288
DISPOSITION: EXCLUDED
REASON: Displayed formula 2.4.a. Positive Gauss sum times negative Gauss sum from topological invariance is a downstream corollary. It is not an acyclic source for the unit proof here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.gauss-examples
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.gauss-examples@L290-L296
DISPOSITION: EXCLUDED
REASON: Bicharacter Gauss-sum example does not enter generic modular arguments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.7bcb824eeb
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.7bcb824eeb@L292-L294
DISPOSITION: EXCLUDED
REASON: Displayed formula. Bicharacter Gauss-sum example does not enter generic modular arguments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.coupon-multilinearity
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.coupon-multilinearity@L298-L298
DISPOSITION: EXCLUDED
REASON: Polylinearity of the manifold invariant in all coupon variables follows after descent; the local proofs use linearity of the ribbon operator directly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.trivial-category
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.trivial-category@L300-L302
DISPOSITION: EXCLUDED
REASON: Trivial invariant and conjectural calculation for pointed categories are examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.reverse-manifold
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.reverse-manifold@L304-L316
DISPOSITION: EXCLUDED
REASON: Exercise on rank sign, orientation reversal and the mirror category is not used in the approved outputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.5f5357b265
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.5f5357b265@L306-L308
DISPOSITION: EXCLUDED
REASON: Displayed formula. Exercise on rank sign, orientation reversal and the mirror category is not used in the approved outputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2.5.a.54cb717f78
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2.5.a.54cb717f78@L312-L314
DISPOSITION: EXCLUDED
REASON: Displayed formula 2.5.a. Exercise on rank sign, orientation reversal and the mirror category is not used in the approved outputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.outline-3
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.outline-3@L318-L322
DISPOSITION: NODE II.2.3.2, ModularGroup
REASON: Proof plan links the surgery invariant to the modular-group calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Ki-FR-RT2.354288aaef
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Ki-FR-RT2.354288aaef@L324-L324
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: Citation Ki, FR, RT2. [Ki], [FR], [RT2] give background for the move systems and [Rolf] for preservation under surgery. At line 340 the source actually invokes the colored relative version; the separate undecorated converse is not a frozen four-dimensional requirement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.Kirby-citations
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.Kirby-citations@L324-L333
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: [Ki], [FR], [RT2] give background for the move systems and [Rolf] for preservation under surgery. At line 340 the source actually invokes the colored relative version; the separate undecorated converse is not a frozen four-dimensional requirement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.1.moves
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.1.moves@L324-L338
DISPOSITION: NODE II.3.1#moves
REASON: Generalized +1 moves and split −1 moves of colored surgery pairs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.1.4b78cf9754
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.1.4b78cf9754@L329-L329
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: Figure 3.1. [Ki], [FR], [RT2] give background for the move systems and [Rolf] for preservation under surgery. At line 340 the source actually invokes the colored relative version; the separate undecorated converse is not a frozen four-dimensional requirement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.citation.Rolf-Ki-FR-RT2.94df5e1816
KIND: citation
SOURCE: sources/turaev94_ch2.md#ch2.citation.Rolf-Ki-FR-RT2.94df5e1816@L333-L333
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: Citation Rolf, Ki, FR, RT2. [Ki], [FR], [RT2] give background for the move systems and [Rolf] for preservation under surgery. At line 340 the source actually invokes the colored relative version; the separate undecorated converse is not a frozen four-dimensional requirement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.relative-move
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.relative-move@L335-L340
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: Figures 3.1–3.2 and extension away from graph coupons fix move geometry and inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.2.dca0c02797
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.2.dca0c02797@L336-L336
DISPOSITION: NODE II.3.1#moves, II.3.1#pair-calculus
REASON: Figure 3.2. Figures 3.1–3.2 and extension away from graph coupons fix move geometry and inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.1.pair-calculus
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.1.pair-calculus@L338-L340
DISPOSITION: NODE II.3.1#pair-calculus
REASON: Relative Kirby calculus for a graph in a closed oriented 3-manifold
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.weights
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.weights@L342-L352
DISPOSITION: NODE II.3.2#weights
REASON: The finite twisted S system determines its weights. The unit-column equation uses S_i0=dim(i), v₀=1 and dim(0)=1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.a.796b9ed1e5
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.a.796b9ed1e5@L344-L346
DISPOSITION: NODE II.3.2#weights
REASON: Displayed formula 3.2.a. Unique auxiliary weights and the zero-framed unknot
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.b.e195c34fa8
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.b.e195c34fa8@L350-L352
DISPOSITION: NODE II.3.2#weights
REASON: At j=0, use S_i0=dim(i), v₀=1 and dim(0)=1 to obtain (3.2.b).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.primed-sum
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.primed-sum@L354-L362
DISPOSITION: NODE II.3.2#primed-sum
REASON: Primed weighted graph sum
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.auxiliary-plan
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.auxiliary-plan@L354-L366
DISPOSITION: NODE II.3.2#primed-sum, II.3.2.1
REASON: Initial reduction and convention for empty decoration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.44dea8b1b9
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.44dea8b1b9@L358-L360
DISPOSITION: NODE II.3.2#primed-sum
REASON: Displayed formula. Primed weighted graph sum
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.1
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.1@L364-L364
DISPOSITION: NODE II.3.2.1
REASON: Invariance of the primed sum under reorientation and positive moves
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.x-definition
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.x-definition@L368-L372
DISPOSITION: NODE II.3.2#weights
REASON: x is the weighted untwisted unknot.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.454d7a5887
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.454d7a5887@L370-L372
DISPOSITION: NODE II.3.2#weights
REASON: Displayed formula. x is the weighted untwisted unknot.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.3.2.2.009f4fb6d3
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.3.2.2.009f4fb6d3@L374-L374
DISPOSITION: NODE II.3.2.2#first
REASON: Lemma 3.2.2. The weighted first S contraction (3.2.c)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.2.first
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.2.first@L374-L380
DISPOSITION: NODE II.3.2.2#first
REASON: The weighted first S contraction (3.2.c)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.c.fc08431b38
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.c.fc08431b38@L376-L378
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula 3.2.c. The weighted first S contraction (3.2.c)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.2.second
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.2.second@L382-L386
DISPOSITION: NODE II.3.2.2#second
REASON: Weighted double S contraction (3.2.d)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.d.0606db35d7
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.d.0606db35d7@L384-L386
DISPOSITION: NODE II.3.2.2#second
REASON: Displayed formula 3.2.d. Weighted double S contraction (3.2.d)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.2.third
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.2.third@L388-L397
DISPOSITION: NODE II.3.2.2#third
REASON: Inverse-twist weight contraction and its unit specialization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.e.30bd746a47
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.e.30bd746a47@L390-L392
DISPOSITION: NODE II.3.2.2#third
REASON: Displayed formula 3.2.e. Inverse-twist weight contraction and its unit specialization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.first-specialization
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.first-specialization@L394-L397
DISPOSITION: NODE II.3.2.2#first, II.3.2.2#third
REASON: (3.2.c) is a specialization of (3.2.d), but is proved first and used in its proof; (3.2.f) is the zero-index instance of (3.2.e).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.contraction-specialization-closure
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.contraction-specialization-closure@L394-L398
DISPOSITION: NODE II.3.2.2#third
REASON: Equation (3.2.f), including closing math delimiter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.f.40d559b16d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.f.40d559b16d@L396-L398
DISPOSITION: NODE II.3.2.2#third
REASON: Displayed formula 3.2.f. Equation (3.2.f), including closing math delimiter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.auxiliary-units
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.auxiliary-units@L400-L406
DISPOSITION: NODE II.3.2#auxiliary-units
REASON: Auxiliary scalars x and d_i are invertible
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.73fc519a49
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.73fc519a49@L402-L404
DISPOSITION: NODE II.3.2#auxiliary-units
REASON: Displayed formula. Auxiliary scalars x and d_i are invertible
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.primed-invariance
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.primed-invariance@L408-L420
DISPOSITION: NODE II.3.2#primed-invariance
REASON: Topological invariance of the primed normalization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.negative-inertia-index
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.negative-inertia-index@L408-L408
DISPOSITION: NODE II.3.2#negative-index
REASON: The nullity equals b₁(M) and the signature equals n₊−n₋, giving the exponent in τ′ and its subsequent comparison with τ.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.g.ac3ce7be17
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.g.ac3ce7be17@L409-L409
DISPOSITION: NODE II.3.2#primed-invariance
REASON: Displayed formula 3.2.g. Topological invariance of the primed normalization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.negative-move
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.negative-move@L414-L420
DISPOSITION: NODE II.3.2#negative-move
REASON: Cancellation under a split negative stabilization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.e245303a5f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.e245303a5f@L416-L418
DISPOSITION: NODE II.3.2#negative-move
REASON: Displayed formula. Cancellation under a split negative stabilization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.invariance-plan
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.invariance-plan@L420-L424
DISPOSITION: NODE II.3.2.3
REASON: Use topological invariance of the primed quantity to calculate its auxiliary weights.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.3.2.3.9754934aeb
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.3.2.3.9754934aeb@L424-L424
DISPOSITION: NODE II.3.2.3
REASON: Lemma 3.2.3. The auxiliary weights are proportional to quantum dimensions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.3
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.3@L424-L428
DISPOSITION: NODE II.3.2.3
REASON: The auxiliary weights are proportional to quantum dimensions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.h.f58181dd2a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.h.f58181dd2a@L426-L428
DISPOSITION: NODE II.3.2.3
REASON: Displayed formula 3.2.h. The auxiliary weights are proportional to quantum dimensions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.anomaly-identities
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.anomaly-identities@L430-L442
DISPOSITION: NODE II.3.2#anomaly-identities
REASON: Rank-independent anomaly identities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.i.2acd62a07e
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.i.2acd62a07e@L432-L434
DISPOSITION: NODE II.3.2#anomaly-identities
REASON: Displayed formula 3.2.i. Rank-independent anomaly identities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.j.9a1cee0ea7
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.j.9a1cee0ea7@L438-L440
DISPOSITION: NODE II.3.2#anomaly-identities
REASON: Displayed formula 3.2.j. Rank-independent anomaly identities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.2.comparison
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.2.comparison@L444-L450
DISPOSITION: NODE II.3.2#comparison
REASON: Multiplicities, anomaly identities, unit constants and the real-form inertia formula produce the topology-dependent comparison factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.comparison-completion
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.comparison-completion@L444-L453
DISPOSITION: NODE II.2.3.2, II.3.2#comparison
REASON: Conclude invariance, before the detailed independent proofs of auxiliary formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.2.k.534aa5ac9a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.2.k.534aa5ac9a@L446-L448
DISPOSITION: NODE II.3.2#comparison
REASON: Displayed formula 3.2.k. Comparison of the normalized and primed scalar
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.3.duality
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.3.duality@L454-L464
DISPOSITION: NODE II.3.3#duality
REASON: Behavior of S and twists under duality
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.3.a.7163156bad
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.3.a.7163156bad@L456-L458
DISPOSITION: NODE II.3.3#duality
REASON: Displayed formula 3.3.a. Behavior of S and twists under duality
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.dual-index-alternate-reference
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.dual-index-alternate-reference@L460-L464
DISPOSITION: NODE II.3.3#dual-twist, II.3.3#duality-compatibility-route, II.3.3#dual-morphism-route
REASON: II.3.3 allows either the cup compatibility (I.1.3.d) or the dual-morphism formula (I.1.8.a) to derive equality of twist scalars.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.3.b.f68a7bee21
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.3.b.f68a7bee21@L462-L464
DISPOSITION: NODE II.3.3#dual-twist
REASON: Equation (3.3.b) states v_(i*)=v_i; the two allowed derivations are recorded on its node.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.3.orientation
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.3.orientation@L466-L466
DISPOSITION: NODE II.3.3#orientation
REASON: Primed weight reindexing under orientation reversal
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.3.one-strand
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.3.one-strand@L468-L479
DISPOSITION: NODE II.3.3#one-strand
REASON: Positive Kirby identity on a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3249aaa4ff
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3249aaa4ff@L470-L472
DISPOSITION: NODE II.3.3#one-strand
REASON: Displayed formula. Positive Kirby identity on a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.3.c.5be394e2f6
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.3.c.5be394e2f6@L476-L476
DISPOSITION: NODE II.3.3#one-strand
REASON: Displayed formula 3.3.c. Positive Kirby identity on a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.3.322afc8c53
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.3.322afc8c53@L479-L479
DISPOSITION: NODE II.3.3#one-strand
REASON: Figure 3.3. Positive Kirby identity on a simple strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.weighted-diagram-move
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.weighted-diagram-move@L481-L489
DISPOSITION: NODE II.3.2.1
REASON: The multistrand comparison (3.3.d) includes the separate zero-strand case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.3.d.7199e55db9
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.3.d.7199e55db9@L485-L487
DISPOSITION: NODE II.3.2.1
REASON: Displayed formula 3.3.d. The multistrand comparison (3.3.d) includes the separate zero-strand case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.3.coupon-extension
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.3.coupon-extension@L491-L502
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Multistrand identity with arbitrary endomorphism
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.ba623555da
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.ba623555da@L493-L495
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Displayed formula. Multistrand identity with arbitrary endomorphism
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.3.e.60e7eb867d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.3.e.60e7eb867d@L499-L499
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Displayed formula 3.3.e. Multistrand identity with arbitrary endomorphism
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.4.12d44a7c5a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.4.12d44a7c5a@L502-L502
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Figure 3.4. Multistrand identity with arbitrary endomorphism
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.domination-coupon-extension
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.domination-coupon-extension@L504-L507
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Decompose the arbitrary coupon by domination and apply the single-strand equation after sliding; Figure 3.5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.5.473ebddf0e
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.5.473ebddf0e@L507-L507
DISPOSITION: NODE II.3.3#coupon-extension
REASON: Figure 3.5. Decompose the arbitrary coupon by domination and apply the single-strand equation after sliding; Figure 3.5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.e-omega
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.e-omega@L509-L525
DISPOSITION: NODE II.3.2.2#first
REASON: Evaluate ω by successive simple-strand scalars and denote the weighted S row sum by e_j.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.96cf4c719e
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.96cf4c719e@L511-L513
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula. Evaluate ω by successive simple-strand scalars and denote the weighted S row sum by e_j.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.128c2492c0
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.128c2492c0@L517-L519
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula. Evaluate ω by successive simple-strand scalars and denote the weighted S row sum by e_j.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.4.a.ece241cc24
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.4.a.ece241cc24@L523-L525
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula 3.4.a. Evaluate ω by successive simple-strand scalars and denote the weighted S row sum by e_j.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.4.open-route
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.4.open-route@L527-L538
DISPOSITION: NODE II.3.4#open-route
REASON: Use the positive move calculation on an open strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.4.move-comparison
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.4.move-comparison@L527-L542
DISPOSITION: NODE II.3.4#move-comparison
REASON: Kirby comparison of the two encircling endomorphisms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.6.f1e8d27e54
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.6.f1e8d27e54@L532-L532
DISPOSITION: NODE II.3.4#open-route
REASON: Figure 3.6. Use the positive move calculation on an open strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.66a35be7da
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.66a35be7da@L534-L536
DISPOSITION: NODE II.3.4#open-route
REASON: Displayed formula. Use the positive move calculation on an open strand
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.4.closure-route
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.4.closure-route@L538-L538
DISPOSITION: NODE II.3.4#closure-route
REASON: Close the simple strand and compare its traces
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4aede28a4e
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4aede28a4e@L540-L542
DISPOSITION: NODE II.3.4#move-comparison
REASON: Displayed formula. Kirby comparison of the two encircling endomorphisms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.normalized-inverse
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.normalized-inverse@L544-L562
DISPOSITION: NODE II.3.2.2#first
REASON: Normalize S′ by unit quantum dimensions and isolate the unit component with the first column of its inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.0cc0ab0e1d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.0cc0ab0e1d@L546-L548
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula. Normalize S′ by unit quantum dimensions and isolate the unit component with the first column of its inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.572c6db009
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.572c6db009@L552-L554
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula. Normalize S′ by unit quantum dimensions and isolate the unit component with the first column of its inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.5477cf4f6e
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.5477cf4f6e@L558-L560
DISPOSITION: NODE II.3.2.2#first
REASON: Displayed formula. Normalize S′ by unit quantum dimensions and isolate the unit component with the first column of its inverse.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.5
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.5@L564-L564
DISPOSITION: NODE II.3.5
REASON: Unit morphisms into and out of a pair of simple colors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.bending-unit-maps
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.bending-unit-maps@L566-L572
DISPOSITION: NODE II.3.5
REASON: Rigid adjunction produces the displayed cup and cap generators, or zero in the nonmatching case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.8cf32a6f48
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.8cf32a6f48@L568-L570
DISPOSITION: NODE II.3.5
REASON: Displayed formula. Rigid adjunction produces the displayed cup and cap generators, or zero in the nonmatching case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.6.vacuum
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.6.vacuum@L574-L585
DISPOSITION: NODE II.3.6#vacuum
REASON: Select the unit channels in the graphical contraction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.8f9d5a8fd8
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.8f9d5a8fd8@L578-L580
DISPOSITION: NODE II.3.6#vacuum
REASON: Displayed formula. Equation before Figure 3.7 has only a visible left side; the nearby prose describes the decomposition through simple colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.missing-expansion
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.missing-expansion@L578-L585
DISPOSITION: NODE II.3.6#vacuum
REASON: Equation before Figure 3.7 has only a visible left side; the nearby prose describes the decomposition through simple colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.7.d35d2cec1f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.7.d35d2cec1f@L583-L583
DISPOSITION: NODE II.3.6#vacuum
REASON: Figure 3.7. Equation before Figure 3.7 has only a visible left side; the nearby prose describes the decomposition through simple colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.6.coefficient
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.6.coefficient@L585-L597
DISPOSITION: NODE II.3.6#coefficient
REASON: Normalize the surviving cup–cap coefficient
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.6.a.eb58489e76
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.6.a.eb58489e76@L587-L589
DISPOSITION: NODE II.3.6#coefficient
REASON: Displayed formula 3.6.a. Normalize the surviving cup–cap coefficient
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.ddc8704253
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.ddc8704253@L593-L595
DISPOSITION: NODE II.3.6#coefficient
REASON: Displayed formula. Normalize the surviving cup–cap coefficient
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.unit-coefficient-final
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.unit-coefficient-final@L599-L605
DISPOSITION: NODE II.3.2.2#second, I.2.9.2
REASON: Use Exercise I.2.9.2 to erase the l=0 band, then evaluate the surviving contribution as kk′ dim(j) x=x.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.f4e116968d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.f4e116968d@L601-L603
DISPOSITION: NODE II.3.2.2#second
REASON: Displayed formula. Erasing the unit strand leaves kk′ dim(j) x=x.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.third-contraction-proof
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.third-contraction-proof@L607-L613
DISPOSITION: NODE II.3.2.2#third
REASON: Explicit multiplier in the derivation of (3.2.e).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.f3bb99190b
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.f3bb99190b@L609-L611
DISPOSITION: NODE II.3.2.2#third
REASON: Displayed formula. Explicit multiplier in the derivation of (3.2.e).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.7.annulus
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.7.annulus@L615-L631
DISPOSITION: NODE II.3.7#annulus
REASON: Evaluate the colored unknot in two surgery presentations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.60afc96a3a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.60afc96a3a@L617-L619
DISPOSITION: NODE II.3.7#annulus
REASON: Displayed formula. Evaluate the colored unknot in two surgery presentations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.7c1eca87cc
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.7c1eca87cc@L623-L625
DISPOSITION: NODE II.3.7#annulus
REASON: Displayed formula. Evaluate the colored unknot in two surgery presentations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.01dfd40cc4
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.01dfd40cc4@L629-L631
DISPOSITION: NODE II.3.7#annulus
REASON: Displayed formula. Evaluate the colored unknot in two surgery presentations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.figure-38
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.figure-38@L633-L636
DISPOSITION: NODE II.3.2.3
REASON: Figure 3.8 is the second presentation in the annulus comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.8.fe75ba1d91
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.8.fe75ba1d91@L636-L636
DISPOSITION: NODE II.3.2.3
REASON: Figure 3.8. Figure 3.8 is the second presentation in the annulus comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.8.S-square
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.8.S-square@L638-L644
DISPOSITION: NODE II.3.8#S-square
REASON: The square of S gives global dimension times charge conjugation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.8.a.135382cdae
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.8.a.135382cdae@L640-L642
DISPOSITION: NODE II.3.8#S-square
REASON: Displayed formula 3.8.a. The square of S gives global dimension times charge conjugation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.unit-row-specialization
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.unit-row-specialization@L644-L648
DISPOSITION: EXCLUDED
REASON: Determinant consequence and unit-row specialization (3.8.b) of S²=GJ supply no independent input to the matrix relators or Verlinde inversion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.8.b.4015493c03
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.8.b.4015493c03@L646-L648
DISPOSITION: EXCLUDED
REASON: Displayed formula 3.8.b. Determinant consequence and unit-row specialization (3.8.b) of S²=GJ supply no independent input to the matrix relators or Verlinde inversion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.next-matrix-identity
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.next-matrix-identity@L650-L650
DISPOSITION: NODE II.3.8.1
REASON: Introduction to the twist-weighted identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.corollary.3.8.1.be11cab95f
KIND: corollary
SOURCE: sources/turaev94_ch2.md#ch2.corollary.3.8.1.be11cab95f@L652-L652
DISPOSITION: NODE II.3.8.1
REASON: Corollary 3.8.1. Twist-weighted Hopf-matrix contraction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.8.1
KIND: corollary
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.8.1@L652-L656
DISPOSITION: NODE II.3.8.1
REASON: Twist-weighted Hopf-matrix contraction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.8.c.27679bdafc
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.8.c.27679bdafc@L654-L656
DISPOSITION: NODE II.3.8.1
REASON: Displayed formula 3.8.c. Twist-weighted Hopf-matrix contraction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.two-twist-specialization
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.two-twist-specialization@L658-L662
DISPOSITION: EXCLUDED
REASON: (3.8.d) is the j=0 case of (3.8.c); the general identity is used directly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.8.d.5d3d08e0ca
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.8.d.5d3d08e0ca@L660-L662
DISPOSITION: EXCLUDED
REASON: Displayed formula 3.8.d. (3.8.d) is the j=0 case of (3.8.c); the general identity is used directly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.figure-39
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.figure-39@L664-L679
DISPOSITION: NODE II.3.8.1
REASON: Two presentations of the Hopf pair yield (3.8.e) and the twisted S contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.8.e.ee2cdfcf43
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.8.e.ee2cdfcf43@L666-L668
DISPOSITION: NODE II.3.8.1
REASON: Displayed formula 3.8.e. Two presentations of the Hopf pair yield (3.8.e) and the twisted S contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.9.ed8702df7d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.9.ed8702df7d@L673-L673
DISPOSITION: NODE II.3.8.1
REASON: Figure 3.9. Two presentations of the Hopf pair yield (3.8.e) and the twisted S contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.f41d92c5e3
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.f41d92c5e3@L675-L677
DISPOSITION: NODE II.3.8.1
REASON: Displayed formula. Two presentations of the Hopf pair yield (3.8.e) and the twisted S contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.9.relators
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.9.relators@L681-L698
DISPOSITION: NODE II.3.9#relators
REASON: The fourth power and projective cubic relation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ModularGroup
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.ModularGroup@L681-L701
DISPOSITION: NODE ModularGroup
REASON: Projective modular-group action with specified generator lifts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.3.9.SL-presentation
KIND: citation
SOURCE: sources/turaev94_ch2.md#II.inv.II.3.9.SL-presentation@L685-L691
DISPOSITION: NODE II.3.9#SL-presentation
REASON: Standard two-generator presentation of SL(2,ℤ)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.7650aec60b
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.7650aec60b@L687-L689
DISPOSITION: NODE II.3.9#SL-presentation
REASON: Displayed formula. Standard two-generator presentation of SL(2,ℤ)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.dad748fbb0
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.dad748fbb0@L693-L695
DISPOSITION: NODE II.3.9#relators, ModularGroup
REASON: Displayed formula. Explicit cubic-word reduction and quotient by scalar factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.integer-group-calculation
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.integer-group-calculation@L693-L701
DISPOSITION: NODE II.3.9#relators, ModularGroup
REASON: Explicit cubic-word reduction and quotient by scalar factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.a2796e182a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.a2796e182a@L697-L699
DISPOSITION: NODE II.3.9#relators, ModularGroup
REASON: Displayed formula. Explicit cubic-word reduction and quotient by scalar factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.exercise-reverse-twist
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.exercise-reverse-twist@L703-L709
DISPOSITION: EXCLUDED
REASON: Mirror or reverse-twist special case is an exercise outside the relators needed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3.10.a.387708e3ed
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3.10.a.387708e3ed@L705-L707
DISPOSITION: EXCLUDED
REASON: Displayed formula 3.10.a. Mirror or reverse-twist special case is an exercise outside the relators needed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.exercise-projector
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.exercise-projector@L711-L711
DISPOSITION: EXCLUDED
REASON: Figure 3.10 projector verification is not used by the in-scope matrix identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.exercise-mirror-representation
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.exercise-mirror-representation@L713-L716
DISPOSITION: EXCLUDED
REASON: Mirror action and the Figure 3.10 exercise are not needed for the chosen generator convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.Figure-3.10.dc64c0423d
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.Figure-3.10.dc64c0423d@L716-L716
DISPOSITION: EXCLUDED
REASON: Figure 3.10. Mirror action and the Figure 3.10 exercise are not needed for the chosen generator convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ss-outline
KIND: heading
SOURCE: sources/turaev94_ch2.md#II.inv.ss-outline@L718-L724
DISPOSITION: NODE II.4.1
REASON: Sets semisimplicity as the setting for finite-support multiplicities; later 6j symbols and TQFT applications are outside scope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.1
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.1@L726-L736
DISPOSITION: NODE II.4.1
REASON: Semisimple ribbon Ab-category with possibly infinite simple family
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.1.modular
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.1.modular@L730-L730
DISPOSITION: NODE II.4.1#modular
REASON: Modular categories satisfy the semisimple axioms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ss-duals
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.ss-duals@L732-L732
DISPOSITION: NODE II.4.1
REASON: Index notation and semisimple dual conventions. Distinct-label nonisomorphism in this paragraph implicitly presupposes nontrivial scalar ring, as noted for the modular dual-index argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.field-only
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.field-only@L734-L734
DISPOSITION: EXCLUDED
REASON: Reformulation over a field via all simple objects is not needed for general K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.2.1
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.2.1@L738-L742
DISPOSITION: NODE II.4.2.1
REASON: Finite projectivity of Hom and finite support in the color family
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.4.2.1.d551986b1e
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.4.2.1.d551986b1e@L740-L740
DISPOSITION: NODE II.4.2.1
REASON: Lemma 4.2.1. Finite projectivity of Hom and finite support in the color family
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.2.1.retract
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.2.1.retract@L744-L752
DISPOSITION: NODE II.4.2.1#retract
REASON: Finite free model for morphisms out of a simple color
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ss-retract-proof
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.ss-retract-proof@L744-L760
DISPOSITION: NODE II.4.2.1#retract, II.4.2.1
REASON: The given split maps establish the support statement and finite projectivity by the unit case and rigid adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.ad359d6cc3
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.ad359d6cc3@L748-L750
DISPOSITION: NODE II.4.2.1#retract
REASON: Displayed formula. Finite free model for morphisms out of a simple color
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.b02e948094
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.b02e948094@L756-L758
DISPOSITION: NODE II.4.2.1#retract, II.4.2.1
REASON: Displayed formula. The given split maps establish the support statement and finite projectivity by the unit case and rigid adjunction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.4.2.2.de13d6fffb
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.4.2.2.de13d6fffb@L762-L762
DISPOSITION: EXCLUDED
REASON: Lemma 4.2.2. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.composition-iso
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.composition-iso@L762-L806
DISPOSITION: EXCLUDED
REASON: Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.2.a.1f7e6fb4b4
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.2.a.1f7e6fb4b4@L764-L766
DISPOSITION: EXCLUDED
REASON: Displayed formula 4.2.a. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.2.b.a1966adb48
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.2.b.a1966adb48@L770-L772
DISPOSITION: EXCLUDED
REASON: Displayed formula 4.2.b. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.a3170be8aa
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.a3170be8aa@L780-L782
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.c8e60436c1
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.c8e60436c1@L786-L788
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2c103ab09f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2c103ab09f@L792-L794
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.48c601d657
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.48c601d657@L802-L804
DISPOSITION: EXCLUDED
REASON: Displayed formula. Lemma 4.2.2 proves the direct-sum composition isomorphism, surjectivity by domination, injectivity on individual summands and joint injectivity by Schur. Its uses here at 854–857 and 936–942 are unconsumed formulas; the proof of 4.4 instead reuses the retract of 4.2.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.4.2.3.cb1f0778ac
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.4.2.3.cb1f0778ac@L808-L808
DISPOSITION: NODE II.4.2.3
REASON: Lemma 4.2.3. Perfect trace pairing on arbitrary Hom modules
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.2.3
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.2.3@L808-L810
DISPOSITION: NODE II.4.2.3
REASON: Perfect trace pairing on arbitrary Hom modules
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.perfect-pairing-proof
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.perfect-pairing-proof@L812-L838
DISPOSITION: NODE II.4.2.3, II.4.2.3#unit-case
REASON: Both adjoints arise by symmetry; bend the unit pairing to arbitrary V with the named adjunctions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.2.3.unit-case
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.2.3.unit-case@L814-L829
DISPOSITION: NODE II.4.2.3#unit-case
REASON: Perfect trace pairing with unit source
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.3f59b61890
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.3f59b61890@L816-L818
DISPOSITION: NODE II.4.2.3#unit-case
REASON: Displayed formula. Perfect trace pairing with unit source
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.cfaa3b221f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.cfaa3b221f@L822-L824
DISPOSITION: NODE II.4.2.3#unit-case
REASON: Displayed formula. Perfect trace pairing with unit source
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.7faf7e32e8
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.7faf7e32e8@L828-L830
DISPOSITION: NODE II.4.2.3, II.4.2.3#unit-case
REASON: Displayed formula. Both adjoints arise by symmetry; bend the unit pairing to arbitrary V with the named adjunctions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.e7118896a8
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.e7118896a8@L834-L836
DISPOSITION: NODE II.4.2.3, II.4.2.3#unit-case
REASON: Displayed formula. Both adjoints arise by symmetry; bend the unit pairing to arbitrary V with the named adjunctions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.2.4
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.2.4@L840-L840
DISPOSITION: NODE II.4.2.4
REASON: Unit dimension of every simple object in a semisimple category
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.pairing-one-by-one
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.pairing-one-by-one@L842-L842
DISPOSITION: NODE II.4.2.4
REASON: The sole entry of the invertible rank-one trace pairing is the quantum dimension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.3.dimension-vector
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.3.dimension-vector@L844-L854
DISPOSITION: NODE II.4.3#dimension-vector
REASON: Finite-support K-valued simple multiplicities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.8ad29a9ff7
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.8ad29a9ff7@L850-L852
DISPOSITION: NODE II.4.3#dimension-vector
REASON: Displayed formula. Finite-support K-valued simple multiplicities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.hom-total-dim
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.hom-total-dim@L854-L857
DISPOSITION: EXCLUDED
REASON: The supplementary formula Dim Hom(V,W)=∑ Dim_i(V) Dim_i(W) uses Lemma 4.2.2; the adjacent finite-support statement is recorded separately.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.hom-dimension-consequence
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.hom-dimension-consequence@L856-L858
DISPOSITION: EXCLUDED
REASON: The total Hom dimension expansion is not used by either Verlinde proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.4.3.1.fb77c6d33e
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.4.3.1.fb77c6d33e@L860-L860
DISPOSITION: NODE II.4.3.1
REASON: Lemma 4.3.1. Trace on finite free modules
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.3.1
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.3.1@L860-L862
DISPOSITION: NODE II.4.3.1
REASON: Trace on finite free modules
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.diagonal-matrix-trace
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.diagonal-matrix-trace@L864-L864
DISPOSITION: NODE II.4.3.1
REASON: Compute the ribbon trace on a standard basis of Kⁿ and its dual.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.lemma.4.4.bfdaa87be0
KIND: lemma
SOURCE: sources/turaev94_ch2.md#ch2.lemma.4.4.bfdaa87be0@L866-L866
DISPOSITION: NODE II.4.4
REASON: Lemma 4.4. Recoloring an annulus by finitely supported simple multiplicities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.4
KIND: lemma
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.4@L866-L872
DISPOSITION: NODE II.4.4
REASON: Recoloring an annulus by finitely supported simple multiplicities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.2dd0c313b5
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.2dd0c313b5@L868-L870
DISPOSITION: NODE II.4.4
REASON: Displayed formula. Recoloring an annulus by finitely supported simple multiplicities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ss-dim-weights
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.ss-dim-weights@L872-L876
DISPOSITION: EXCLUDED
REASON: Formula (4.4.a) expands a quantum dimension; 4.5.1 evaluates a Hopf link with the full annulus expansion instead.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.4.a.d59e6b3f79
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.4.a.d59e6b3f79@L874-L876
DISPOSITION: EXCLUDED
REASON: Displayed formula 4.4.a. Formula (4.4.a) expands a quantum dimension; 4.5.1 evaluates a Hopf link with the full annulus expansion instead.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.4.coefficients
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.4.coefficients@L878-L894
DISPOSITION: NODE II.4.4#coefficients
REASON: Extract color multiplicities by tracing a split idempotent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.4.b.f406686b90
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.4.b.f406686b90@L882-L884
DISPOSITION: NODE II.4.4#coefficients
REASON: Displayed formula 4.4.b. Extract color multiplicities by tracing a split idempotent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.de11c6402f
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.de11c6402f@L890-L892
DISPOSITION: NODE II.4.4#coefficients
REASON: Displayed formula. Extract color multiplicities by tracing a split idempotent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.4.sliding
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.4.sliding@L896-L899
DISPOSITION: NODE II.4.4#sliding
REASON: Slide coupons along an annulus after inserting the decomposed identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.regroup-simple-annuli
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.regroup-simple-annuli@L898-L900
DISPOSITION: NODE II.4.4
REASON: Regroup the finite summands by index in the last display of the annulus-recoloring proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.multiplicity
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.multiplicity@L902-L908
DISPOSITION: NODE II.4.3#dimension-vector, ModularSemisimpleVerlinde, ModularVerlinde
REASON: (4.5.a) evaluates the color multiplicity at the tensor product and fixes the ordered Hom module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.5.a.8e9fbba34a
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.5.a.8e9fbba34a@L904-L906
DISPOSITION: NODE II.4.3#dimension-vector, ModularSemisimpleVerlinde, ModularVerlinde
REASON: Displayed formula 4.5.a. (4.5.a) evaluates the color multiplicity at the tensor product and fixes the ordered Hom module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.multiplicity-permutations
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.multiplicity-permutations@L910-L914
DISPOSITION: EXCLUDED
REASON: Permutation and dual-label symmetries of multiplicities are not invoked in proving either selected formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.674de7e752
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.674de7e752@L912-L914
DISPOSITION: EXCLUDED
REASON: Displayed formula. Permutation and dual-label symmetries of multiplicities are not invoked in proving either selected formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.multiplicity-finiteness
KIND: claim
SOURCE: sources/turaev94_ch2.md#II.inv.multiplicity-finiteness@L916-L916
DISPOSITION: NODE II.4.2.1, ModularSemisimpleVerlinde
REASON: Each pair i,j has finite support in k.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.f1d53db357
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.f1d53db357@L918-L920
DISPOSITION: EXCLUDED
REASON: Displayed formula. The unordered three-color multiplicity h^ijk is an alternate notation not used by the frozen exports.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.symmetric-triple
KIND: definition
SOURCE: sources/turaev94_ch2.md#II.inv.symmetric-triple@L918-L922
DISPOSITION: EXCLUDED
REASON: The unordered three-color multiplicity h^ijk is an alternate notation not used by the frozen exports.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.dimension-product
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.dimension-product@L924-L929
DISPOSITION: EXCLUDED
REASON: (4.5.b) is a specialization of the selected 4.5.1 and is obtained separately from (4.4.a).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.5.b.0420529029
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.5.b.0420529029@L926-L928
DISPOSITION: EXCLUDED
REASON: Displayed formula 4.5.b. (4.5.b) is a specialization of the selected 4.5.1 and is obtained separately from (4.4.a).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.multiplicity-matrix
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.multiplicity-matrix@L930-L942
DISPOSITION: EXCLUDED
REASON: The unconsumed (4.5.c) follows by rigid adjunction and the composition isomorphism; the selected proof uses evaluation of an actual three-component link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.5.c.5c16245dd2
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.5.c.5c16245dd2@L932-L934
DISPOSITION: EXCLUDED
REASON: Displayed formula 4.5.c. The unconsumed (4.5.c) follows by rigid adjunction and the composition isomorphism; the selected proof uses evaluation of an actual three-component link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.33590ba5d5
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.33590ba5d5@L938-L940
DISPOSITION: EXCLUDED
REASON: Displayed formula. The unconsumed (4.5.c) follows by rigid adjunction and the composition isomorphism; the selected proof uses evaluation of an actual three-component link.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.theorem.4.5.1.d3dfe0e2a8
KIND: theorem
SOURCE: sources/turaev94_ch2.md#ch2.theorem.4.5.1.d3dfe0e2a8@L944-L944
DISPOSITION: NODE ModularSemisimpleVerlinde
REASON: Theorem 4.5.1. Semisimple Verlinde–Moore–Seiberg identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ModularSemisimpleVerlinde
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.ModularSemisimpleVerlinde@L944-L950
DISPOSITION: NODE ModularSemisimpleVerlinde
REASON: Semisimple Verlinde–Moore–Seiberg identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.5.d.a378b0dc95
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.5.d.a378b0dc95@L946-L948
DISPOSITION: NODE ModularSemisimpleVerlinde
REASON: Displayed formula 4.5.d. Semisimple Verlinde–Moore–Seiberg identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.5.three-link
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.5.three-link@L952-L955
DISPOSITION: NODE II.4.5#three-link
REASON: Two evaluations of the three-component link of Figure 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.94bcf73558
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.94bcf73558@L954-L956
DISPOSITION: NODE II.4.5#three-link
REASON: Displayed formula. Two evaluations of the three-component link of Figure 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.last-equation
KIND: display
SOURCE: sources/turaev94_ch2.md#II.inv.last-equation@L958-L964
DISPOSITION: NODE ModularSemisimpleVerlinde, II.4.5.2#multiplicity-identity, ModularVerlinde
REASON: The proof of (4.5.d) is complete; the adjacent theorem (4.5.e) terminates at its display without a proof in the pinned text.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.theorem.4.5.2.3cc8592eaa
KIND: theorem
SOURCE: sources/turaev94_ch2.md#ch2.theorem.4.5.2.3cc8592eaa@L960-L960
DISPOSITION: NODE ModularVerlinde
REASON: Theorem 4.5.2. Modular multiplicity formula
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.II.4.5.2.multiplicity-identity
KIND: proof-region
SOURCE: sources/turaev94_ch2.md#II.inv.II.4.5.2.multiplicity-identity@L960-L964
DISPOSITION: NODE II.4.5.2#multiplicity-identity
REASON: The displayed (4.5.e) concludes the local extract. Its derivation is unavailable.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: II.inv.ModularVerlinde
KIND: theorem
SOURCE: sources/turaev94_ch2.md#II.inv.ModularVerlinde@L960-L964
DISPOSITION: NODE ModularVerlinde
REASON: Modular multiplicity formula
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch2.display.4.5.e.e1b43b1c17
KIND: display
SOURCE: sources/turaev94_ch2.md#ch2.display.4.5.e.e1b43b1c17@L962-L964
DISPOSITION: NODE II.4.5.2#multiplicity-identity
REASON: Displayed formula 4.5.e. The displayed (4.5.e) concludes the local extract. Its derivation is unavailable.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

## sources/turaev94_ch11.md

ITEM: XI.inv.introduction
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.introduction@L1-L9
DISPOSITION: EXCLUDED
REASON: Headings and outline motivate the category construction; no extra mathematical input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.1.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.1.statement@L11-L27
DISPOSITION: NODE XI.1.1
REASON: Hopf algebra axioms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1.1.a.ed8fa8fa37
KIND: display
SOURCE: sources/turaev94_ch11.md#hopf-loose-marker@L13-L13
DISPOSITION: NODE XI.1.1
REASON: Detached OCR label (1.1.a), attached mathematically to the coassociativity display on line 16. This line contains no equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hopf.identifications
KIND: display
SOURCE: sources/turaev94_ch11.md#XI.inv.hopf.identifications@L13-L27
DISPOSITION: NODE XI.1.1
REASON: Ordered tensor identifications and all three named Hopf equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1.1.b.215ac9455f
KIND: display
SOURCE: sources/turaev94_ch11.md#hopf-coassociativity@L15-L17
DISPOSITION: NODE XI.1.1
REASON: Equation (1.1.a): coassociativity of Δ. The extracted trailing marker (1.1.b) precedes the antipode identities at line 20.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1.1.c.93fa907ec5
KIND: display
SOURCE: sources/turaev94_ch11.md#hopf-antipode@L19-L21
DISPOSITION: NODE XI.1.1
REASON: Equation (1.1.b): both antipode contractions equal ηε. The extracted trailing marker (1.1.c) belongs to the counits at line 24.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.f58addc59e
KIND: display
SOURCE: sources/turaev94_ch11.md#hopf-counits@L23-L25
DISPOSITION: NODE XI.1.1
REASON: Equation (1.1.c): the two counit contractions of Δ are the identity, as confirmed at line 27.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.citation.Ab-Sw.f82ed45054
KIND: citation
SOURCE: sources/turaev94_ch11.md#ch11.citation.Ab-Sw.f82ed45054@L29-L29
DISPOSITION: EXCLUDED
REASON: Citation Ab, Sw. The anticomultiplicative identity and εs=ε are not consumed in these anchors; the antimultiplicative part is separately mapped.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.1.anti.statement
KIND: external
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.1.anti.statement@L29-L35
DISPOSITION: NODE XI.1.1#anti
REASON: Antipode reverses multiplication.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.axioms.anticoalgebra
KIND: citation
SOURCE: sources/turaev94_ch11.md#XI.inv.axioms.anticoalgebra@L29-L35
DISPOSITION: EXCLUDED
REASON: The anticomultiplicative identity and εs=ε are not consumed in these anchors; the antimultiplicative part is separately mapped.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.468ed47db9
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.468ed47db9@L31-L33
DISPOSITION: NODE XI.1.1#anti
REASON: Displayed formula. Antipode reverses multiplication.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hopf.linear-dual
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.hopf.linear-dual@L37-L37
DISPOSITION: EXCLUDED
REASON: Dual Hopf algebra construction for finite-projective A is independent of the dual representation constructions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.examples.group-ring
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.examples.group-ring@L39-L39
DISPOSITION: EXCLUDED
REASON: Group-ring example supplies no input to the general roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.examples.functions
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.examples.functions@L41-L47
DISPOSITION: EXCLUDED
REASON: Finite-group function algebra and its displayed structure maps are examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.0492da00c8
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.0492da00c8@L43-L45
DISPOSITION: EXCLUDED
REASON: Displayed formula. Finite-group function algebra and its displayed structure maps are examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.examples.enveloping
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.examples.enveloping@L49-L49
DISPOSITION: EXCLUDED
REASON: Lie-algebra enveloping example is not used.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.statement@L51-L63
DISPOSITION: NODE XI.1.3
REASON: Finite projective representations and their monoidal product.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.rep-duality
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.rep-duality@L51-L103
DISPOSITION: NODE HopfRepRibbon
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.proof@L53-L61
DISPOSITION: NODE XI.1.3
REASON: Derivation of Finite projective representations and their monoidal product.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.7b5f0a9451
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.7b5f0a9451@L55-L57
DISPOSITION: NODE XI.1.3
REASON: Displayed formula. Derivation of Finite projective representations and their monoidal product.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.dual-action.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.dual-action.statement@L63-L63
DISPOSITION: NODE XI.1.3#dual-action
REASON: Antipode action on the linear dual.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.canonical.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.canonical.statement@L65-L89
DISPOSITION: NODE XI.1.3#canonical
REASON: Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.0f8ecefbcb
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.0f8ecefbcb@L67-L69
DISPOSITION: NODE XI.1.3#canonical
REASON: Displayed formula. Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.canonical.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.canonical.proof@L71-L89
DISPOSITION: NODE XI.1.3#canonical
REASON: Derivation of Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1.3.a.5019c7fd9d
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.1.3.a.5019c7fd9d@L73-L75
DISPOSITION: NODE XI.1.3#canonical
REASON: Displayed formula 1.3.a. Derivation of Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.a4b8c037b1
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.a4b8c037b1@L79-L81
DISPOSITION: NODE XI.1.3#canonical
REASON: Displayed formula. Derivation of Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.a4a2d31444
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.a4a2d31444@L85-L87
DISPOSITION: NODE XI.1.3#canonical
REASON: Displayed formula. Derivation of Canonical finite-projective tensor and its transfer identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.dual.basis
KIND: display
SOURCE: sources/turaev94_ch11.md#XI.inv.dual.basis@L89-L89
DISPOSITION: NODE XI.1.3#canonical
REASON: Free-case expression illustrates the basis-independent δ already included.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.1.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.1.statement@L91-L91
DISPOSITION: NODE XI.1.3.1
REASON: Monoidal additive representation category with duality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.1.evaluation.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.1.evaluation.statement@L93-L95
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: Evaluation and coevaluation are equivariant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.1.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.1.proof@L93-L103
DISPOSITION: NODE XI.1.3.1
REASON: Derivation of Monoidal additive representation category with duality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.1.3.1.evaluation.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.1.3.1.evaluation.proof@L95-L103
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: Derivation of Evaluation and coevaluation are equivariant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.c78474752d
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.c78474752d@L99-L101
DISPOSITION: NODE XI.1.3.1#evaluation
REASON: Displayed formula. Derivation of Evaluation and coevaluation are equivariant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.strictification
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.strictification@L105-L107
DISPOSITION: NODE XI.1.4
REASON: Remark XI.1.4 constructs sequence strictification and carries ribbon, modular and semisimple structure across it; I.1.4 cites the remark and the nonstrict export comparisons consume it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasitriangular.heading
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.quasitriangular.heading@L109-L111
DISPOSITION: EXCLUDED
REASON: Introduces the subject of braiding.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.1.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.1.statement@L113-L137
DISPOSITION: NODE XI.2.1
REASON: Universal R and its ordered tensor legs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.leg-coproduct
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.leg-coproduct@L113-L137
DISPOSITION: NODE HopfYangBaxter
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.7f5b5d3513
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.7f5b5d3513@L117-L119
DISPOSITION: NODE XI.2.1
REASON: Displayed formula. Universal R and its ordered tensor legs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.a.6f4f70576b
KIND: display
SOURCE: sources/turaev94_ch11.md#R-loose-marker@L123-L123
DISPOSITION: NODE XI.2.1
REASON: Detached OCR marker (2.1.a) for the opposite-coproduct equation at line 126; the marker contains no equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.b.d36978ac1a
KIND: display
SOURCE: sources/turaev94_ch11.md#R-conjugation@L125-L127
DISPOSITION: NODE XI.2.1
REASON: Equation (2.1.a): Δᵒᵖ(a)=RΔ(a)R⁻¹, invoked under that label at line 453. The trailing OCR marker (2.1.b) belongs to the next formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.c.6ca8fcc0ad
KIND: display
SOURCE: sources/turaev94_ch11.md#R-second-coproduct@L129-L131
DISPOSITION: NODE XI.2.1
REASON: Equation (2.1.b): (id⊗Δ)R=R₁₃R₁₂, invoked at lines 163–166 and 197. The trailing marker (2.1.c) belongs to the next formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1ffbca45f6
KIND: display
SOURCE: sources/turaev94_ch11.md#R-first-coproduct@L133-L135
DISPOSITION: NODE XI.2.1
REASON: Equation (2.1.c): (Δ⊗id)R=R₁₃R₂₃, invoked under that label at lines 157–160 and 177–180.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasitriangular.lemma211
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.quasitriangular.lemma211@L139-L155
DISPOSITION: EXCLUDED
REASON: Counit and antipode identities (2.1.d–f) are not invoked in XI.2.3.1, XI.3.1.1, the trace computation or the frozen Yang–Baxter and Drinfeld deductions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.lemma.2.1.1.9beb79f214
KIND: lemma
SOURCE: sources/turaev94_ch11.md#ch11.lemma.2.1.1.9beb79f214@L141-L141
DISPOSITION: EXCLUDED
REASON: Lemma 2.1.1. Counit and antipode identities (2.1.d–f) are not invoked in XI.2.3.1, XI.3.1.1, the trace computation or the frozen Yang–Baxter and Drinfeld deductions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.d.6853808666
KIND: display
SOURCE: sources/turaev94_ch11.md#R-consequences-loose-marker@L143-L143
DISPOSITION: EXCLUDED
REASON: Detached marker (2.1.d) belongs to the two counit contractions at line 146, within the unused auxiliary Lemma XI.2.1.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.e.fd056e5e7b
KIND: display
SOURCE: sources/turaev94_ch11.md#R-counits@L145-L147
DISPOSITION: EXCLUDED
REASON: Equation (2.1.d): (ε⊗id)R=(id⊗ε)R=1; the trailing (2.1.e) is displaced. This auxiliary equation is not needed in the selected derivations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.1.f.cb5e1861fa
KIND: display
SOURCE: sources/turaev94_ch11.md#R-antipode-inverse@L149-L151
DISPOSITION: EXCLUDED
REASON: Equation (2.1.e): (s⊗id)R=(id⊗s⁻¹)R=R⁻¹; the trailing (2.1.f) is displaced. This is not the requirement of bijectivity of s itself.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.ffbd61a028
KIND: display
SOURCE: sources/turaev94_ch11.md#R-both-antipodes@L153-L155
DISPOSITION: EXCLUDED
REASON: Equation (2.1.f): (s⊗s)R=R. This auxiliary identity is unused by the selected proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasitriangular.lemma211.counits
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.quasitriangular.lemma211.counits@L157-L169
DISPOSITION: EXCLUDED
REASON: Cancels R to obtain its two counit contractions in the excluded Lemma XI.2.1.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.528d127e2f
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.528d127e2f@L159-L161
DISPOSITION: EXCLUDED
REASON: Displayed formula. Cancels R to obtain its two counit contractions in the excluded Lemma XI.2.1.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6de7e2129a
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6de7e2129a@L165-L167
DISPOSITION: EXCLUDED
REASON: Displayed formula. Cancels R to obtain its two counit contractions in the excluded Lemma XI.2.1.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasitriangular.lemma211.antipode
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.quasitriangular.lemma211.antipode@L171-L183
DISPOSITION: EXCLUDED
REASON: Contracts two legs to identify (s⊗id)R=R⁻¹ in the excluded lemma.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1a17a87fb6
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.1a17a87fb6@L173-L175
DISPOSITION: EXCLUDED
REASON: Displayed formula. Contracts two legs to identify (s⊗id)R=R⁻¹ in the excluded lemma.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.d169b1c112
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.d169b1c112@L179-L181
DISPOSITION: EXCLUDED
REASON: Displayed formula. Contracts two legs to identify (s⊗id)R=R⁻¹ in the excluded lemma.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasitriangular.lemma211.inverse
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.quasitriangular.lemma211.inverse@L185-L206
DISPOSITION: EXCLUDED
REASON: Uses s⁻¹ for the second inverse formula and deduces (s⊗s)R=R. Neither identity is used by a frozen root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.b990884822
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.b990884822@L187-L189
DISPOSITION: EXCLUDED
REASON: Displayed formula. Uses s⁻¹ for the second inverse formula and deduces (s⊗s)R=R. Neither identity is used by a frozen root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.c251e8bbda
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.c251e8bbda@L193-L195
DISPOSITION: EXCLUDED
REASON: Displayed formula. Uses s⁻¹ for the second inverse formula and deduces (s⊗s)R=R. Neither identity is used by a frozen root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.a334101d25
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.a334101d25@L199-L201
DISPOSITION: EXCLUDED
REASON: Displayed formula. Uses s⁻¹ for the second inverse formula and deduces (s⊗s)R=R. Neither identity is used by a frozen root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.139463ae9f
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.139463ae9f@L205-L207
DISPOSITION: EXCLUDED
REASON: Displayed formula. Uses s⁻¹ for the second inverse formula and deduces (s⊗s)R=R. Neither identity is used by a frozen root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.2.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.2.statement@L209-L219
DISPOSITION: NODE XI.2.2
REASON: Drinfeld element from the flipped R-matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.2.drinfeld-proposition.statement
KIND: external
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.2.drinfeld-proposition.statement@L209-L224
DISPOSITION: NODE XI.2.2#drinfeld-proposition
REASON: Drinfel’d’s identities for u.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.drinfeld.external
KIND: citation
SOURCE: sources/turaev94_ch11.md#XI.inv.drinfeld.external@L209-L225
DISPOSITION: NODE XI.2.2#drinfeld-proposition, HopfDrinfeld
REASON: Dr3, Proposition 2.1 is the cited boundary for the three properties of u.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfDrinfeld.statement
KIND: theorem
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfDrinfeld.statement@L209-L236
DISPOSITION: NODE HopfDrinfeld
REASON: Common Drinfeld unit, coproduct, antipode square and bijectivity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.identities-and-scope
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.identities-and-scope@L209-L238
DISPOSITION: NODE HopfDrinfeld
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.2.a.880839d4fa
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.2.a.880839d4fa@L211-L213
DISPOSITION: NODE XI.2.2
REASON: Displayed formula 2.2.a. Drinfeld element from the flipped R-matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.2.b.2ef0b91374
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.2.b.2ef0b91374@L217-L219
DISPOSITION: NODE XI.2.2
REASON: Displayed formula 2.2.b. Drinfeld element from the flipped R-matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfDrinfeld.bijective.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfDrinfeld.bijective.statement@L221-L236
DISPOSITION: NODE HopfDrinfeld#bijective
REASON: Recover bijectivity of the antipode from its square.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.2.c.9a2df5f3e1
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.2.c.9a2df5f3e1@L223-L225
DISPOSITION: NODE HopfDrinfeld#bijective
REASON: Displayed formula 2.2.c. Recover bijectivity of the antipode from its square.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.drinfeld.inverse-formula
KIND: display
SOURCE: sources/turaev94_ch11.md#XI.inv.drinfeld.inverse-formula@L227-L237
DISPOSITION: EXCLUDED
REASON: XI.2.2.d supplies an additional explicit formula for u⁻¹ which none of the five exports demand; use of s⁻¹ is noted separately under bijectivity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.9d649b2b5a
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.9d649b2b5a@L229-L231
DISPOSITION: EXCLUDED
REASON: Displayed formula. XI.2.2.d supplies an additional explicit formula for u⁻¹ which none of the five exports demand; use of s⁻¹ is noted separately under bijectivity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.2.d.0bde594e75
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.2.d.0bde594e75@L235-L237
DISPOSITION: EXCLUDED
REASON: Displayed formula 2.2.d. XI.2.2.d supplies an additional explicit formula for u⁻¹ which none of the five exports demand; use of s⁻¹ is noted separately under bijectivity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.action.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.action.statement@L239-L245
DISPOSITION: NODE XI.2.3#action
REASON: R-action followed by the tensor flip.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.rep-braiding
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.rep-braiding@L239-L287
DISPOSITION: NODE HopfRepRibbon
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.3.a.dd27f5e46e
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.3.a.dd27f5e46e@L243-L245
DISPOSITION: NODE XI.2.3#action
REASON: Displayed formula 2.3.a. R-action followed by the tensor flip.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.1.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.1.statement@L247-L247
DISPOSITION: NODE XI.2.3.1
REASON: Braiding on representations of a quasitriangular Hopf algebra.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.1.intertwiner.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.1.intertwiner.statement@L249-L255
DISPOSITION: NODE XI.2.3.1#intertwiner
REASON: Equivariance and invertibility of crossings.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.1.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.1.proof@L249-L287
DISPOSITION: NODE XI.2.3.1
REASON: Derivation of Braiding on representations of a quasitriangular Hopf algebra.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.62f9f16559
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.62f9f16559@L251-L253
DISPOSITION: NODE XI.2.3.1#intertwiner
REASON: Displayed formula. Equivariance and invertibility of crossings.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.1.hexagons.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.1.hexagons.statement@L257-L260
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.2.3.b.f752a89ec7
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.2.3.b.f752a89ec7@L259-L261
DISPOSITION: NODE XI.2.3.1
REASON: Displayed formula 2.3.b. Derivation of Braiding on representations of a quasitriangular Hopf algebra.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.2.3.1.hexagons.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.2.3.1.hexagons.proof@L263-L287
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Derivation of Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.3206d8f55c
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.3206d8f55c@L265-L267
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Displayed formula. Derivation of Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.5e1657ec35
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.5e1657ec35@L271-L273
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Displayed formula. Derivation of Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.e9dd2a6d7d
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.e9dd2a6d7d@L277-L279
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Displayed formula. Derivation of Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.ba1c844658
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.ba1c844658@L283-L285
DISPOSITION: NODE XI.2.3.1#hexagons
REASON: Displayed formula. Derivation of Use coproduct expansions for the two hexagons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.double
KIND: theorem
SOURCE: sources/turaev94_ch11.md#XI.inv.double@L289-L295
DISPOSITION: EXCLUDED
REASON: Theorem XI.2.4.1 and citations [Dr1],[Dr2] construct a double of a finite-dimensional Hopf algebra over a field; the roots start from a supplied R.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.theorem.2.4.1.60321fbf4d
KIND: theorem
SOURCE: sources/turaev94_ch11.md#ch11.theorem.2.4.1.60321fbf4d@L293-L293
DISPOSITION: EXCLUDED
REASON: Theorem 2.4.1. Theorem XI.2.4.1 and citations [Dr1],[Dr2] construct a double of a finite-dimensional Hopf algebra over a field; the roots start from a supplied R.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.citation.Dr1-Dr2.81d9c24dfc
KIND: citation
SOURCE: sources/turaev94_ch11.md#ch11.citation.Dr1-Dr2.81d9c24dfc@L295-L295
DISPOSITION: EXCLUDED
REASON: Citation Dr1, Dr2. Theorem XI.2.4.1 and citations [Dr1],[Dr2] construct a double of a finite-dimensional Hopf algebra over a field; the roots start from a supplied R.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.ribbon.heading
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.ribbon.heading@L297-L299
DISPOSITION: EXCLUDED
REASON: Opening summary of the universal twist construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.1.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.1.statement@L301-L309
DISPOSITION: NODE XI.3.1
REASON: Ribbon Hopf algebra and universal twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfRepRibbon.statement
KIND: theorem
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfRepRibbon.statement@L301-L329
DISPOSITION: NODE HopfRepRibbon
REASON: Ribbon structure and weighted trace on all finite projective representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.rep-ribbon-trace
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.rep-ribbon-trace@L301-L347
DISPOSITION: NODE HopfRepRibbon
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.3.1.a.a6713f02f4
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.3.1.a.a6713f02f4@L303-L305
DISPOSITION: NODE XI.3.1
REASON: Displayed formula 3.1.a. Ribbon Hopf algebra and universal twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.1.1.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.1.1.statement@L309-L311
DISPOSITION: NODE XI.3.1.1
REASON: The universal twist gives a balanced self-dual twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.lemma.3.1.1.57947d8dbd
KIND: lemma
SOURCE: sources/turaev94_ch11.md#ch11.lemma.3.1.1.57947d8dbd@L311-L311
DISPOSITION: NODE XI.3.1.1
REASON: Lemma 3.1.1. The universal twist gives a balanced self-dual twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.1.monodromy.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.1.monodromy.statement@L313-L313
DISPOSITION: NODE XI.3.1#monodromy
REASON: Monodromy acts as R₂₁R.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.1.1.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.1.1.proof@L313-L321
DISPOSITION: NODE XI.3.1.1
REASON: Derivation of The universal twist gives a balanced self-dual twist.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.1.1.self-dual.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.1.1.self-dual.statement@L315-L321
DISPOSITION: NODE XI.3.1.1#self-dual
REASON: The universal twist respects the canonical coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.1dff8cbe84
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.1dff8cbe84@L317-L319
DISPOSITION: NODE XI.3.1.1#self-dual
REASON: Displayed formula. The universal twist respects the canonical coevaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.2.statement
KIND: theorem
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.2.statement@L323-L323
DISPOSITION: NODE XI.3.2
REASON: Ribbon Ab-category of representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfRepRibbon.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfRepRibbon.proof@L323-L347
DISPOSITION: NODE HopfRepRibbon
REASON: Derivation of Ribbon structure and weighted trace on all finite projective representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.2.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.2.proof@L325-L325
DISPOSITION: NODE XI.3.2
REASON: Derivation of Ribbon Ab-category of representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.trace.link-example
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.trace.link-example@L327-L327
DISPOSITION: EXCLUDED
REASON: Link invariance is an application here; the quantum trace part is covered by XI.3.3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.3.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.3.statement@L329-L329
DISPOSITION: NODE XI.3.3
REASON: Ribbon trace as the ordinary uv-weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.trace.citations
KIND: citation
SOURCE: sources/turaev94_ch11.md#XI.inv.trace.citations@L331-L331
DISPOSITION: NODE XI.3.3, XI.3.3#ordinary-trace
REASON: Nonfree trace provenance, with the actual finite-projective computation at 335–338. II.4.3.1 is a comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.trace.full-algebra
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.trace.full-algebra@L333-L333
DISPOSITION: EXCLUDED
REASON: Comment on failure of cyclicity for arbitrary K-linear maps; the frozen trace equality quantifies over A-linear f.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.3.ordinary-trace.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.3.ordinary-trace.statement@L335-L338
DISPOSITION: NODE XI.3.3#ordinary-trace
REASON: Ordinary trace via a finite projective dual family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.3.3.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.3.3.proof@L335-L347
DISPOSITION: NODE XI.3.3
REASON: Derivation of Ribbon trace as the ordinary uv-weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.d12fd0bcb9
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.d12fd0bcb9@L337-L339
DISPOSITION: NODE XI.3.3
REASON: Displayed formula. Derivation of Ribbon trace as the ordinary uv-weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.366e913cbd
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.366e913cbd@L343-L345
DISPOSITION: NODE XI.3.3
REASON: Displayed formula. Derivation of Ribbon trace as the ordinary uv-weighted trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.ribbon.examples
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.ribbon.examples@L349-L351
DISPOSITION: EXCLUDED
REASON: The scalar Hopf algebra and Proj(K) illustrate the constructions, without entering proofs of the roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.ribbon.example-finite-abelian
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.ribbon.example-finite-abelian@L353-L369
DISPOSITION: EXCLUDED
REASON: Bicharacter and character example, its inverses, inclusion and finite-sum restriction are downstream examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.533c2f353a
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.533c2f353a@L355-L357
DISPOSITION: EXCLUDED
REASON: Displayed formula. Bicharacter and character example, its inverses, inclusion and finite-sum restriction are downstream examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6b7ad3aedf
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6b7ad3aedf@L361-L363
DISPOSITION: EXCLUDED
REASON: Displayed formula. Bicharacter and character example, its inverses, inclusion and finite-sum restriction are downstream examples.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.citation.RT1.8a05da73c6
KIND: citation
SOURCE: sources/turaev94_ch11.md#ch11.citation.RT1.8a05da73c6@L371-L371
DISPOSITION: EXCLUDED
REASON: Citation RT1. [RT1], [JS4], [Maj2], [KT], [Dr4] concern ribbon extension, categorical doubling and quasi-Hopf generalization outside the closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.extension
KIND: citation
SOURCE: sources/turaev94_ch11.md#XI.inv.extension@L371-L375
DISPOSITION: EXCLUDED
REASON: [RT1], [JS4], [Maj2], [KT], [Dr4] concern ribbon extension, categorical doubling and quasi-Hopf generalization outside the closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.citation.JS4-Maj2-KT.475cb888b7
KIND: citation
SOURCE: sources/turaev94_ch11.md#ch11.citation.JS4-Maj2-KT.475cb888b7@L373-L373
DISPOSITION: EXCLUDED
REASON: Citation JS4, Maj2, KT. [RT1], [JS4], [Maj2], [KT], [Dr4] concern ribbon extension, categorical doubling and quasi-Hopf generalization outside the closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.citation.Dr4.7e34cd7d0f
KIND: citation
SOURCE: sources/turaev94_ch11.md#ch11.citation.Dr4.7e34cd7d0f@L375-L375
DISPOSITION: EXCLUDED
REASON: Citation Dr4. [RT1], [JS4], [Maj2], [KT], [Dr4] concern ribbon extension, categorical doubling and quasi-Hopf generalization outside the closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.coideal.exercise
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.coideal.exercise@L377-L377
DISPOSITION: EXCLUDED
REASON: Exercise XI.3.6 constructs a quotient from a weaker twist premise; no root relies on this extension.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quasimodular.outline
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.quasimodular.outline@L379-L383
DISPOSITION: EXCLUDED
REASON: Section outline and Chapter XII application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.statement@L385-L385
DISPOSITION: NODE XI.4.1
REASON: Negligibility tested by reverse morphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.negligible.semisimple
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.negligible.semisimple@L385-L385
DISPOSITION: EXCLUDED
REASON: Vanishing of all negligibles in semisimple categories is background; quasimodular purification makes no semisimplicity assumption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.composition.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.composition.statement@L385-L387
DISPOSITION: NODE XI.4.1#composition
REASON: Negligible morphisms are an additive composition ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.negligible-ideal
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.negligible-ideal@L385-L411
DISPOSITION: NODE HopfQuasimodular
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.composition.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.composition.proof@L387-L387
DISPOSITION: NODE XI.4.1#composition
REASON: Derivation of Negligible morphisms are an additive composition ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.lemma.4.1.1.83cf01d2f8
KIND: lemma
SOURCE: sources/turaev94_ch11.md#ch11.lemma.4.1.1.83cf01d2f8@L389-L389
DISPOSITION: NODE XI.4.1.1
REASON: Lemma 4.1.1. Negligibles form a two-sided tensor ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.1.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.1.statement@L389-L391
DISPOSITION: NODE XI.4.1.1
REASON: Negligibles form a two-sided tensor ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.ideal.summary
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.ideal.summary@L391-L391
DISPOSITION: NODE XI.4.1#composition, XI.4.1.1
REASON: Composition, additive and two-sided tensor closure are all used.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.1.partial-trace.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.1.partial-trace.statement@L393-L397
DISPOSITION: NODE XI.4.1.1#partial-trace
REASON: Close the auxiliary strand to test a single negligible factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.1.partial-trace.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.1.partial-trace.proof@L393-L399
DISPOSITION: NODE XI.4.1.1#partial-trace
REASON: Derivation of Close the auxiliary strand to test a single negligible factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.1.1.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.1.1.proof@L393-L399
DISPOSITION: NODE XI.4.1.1
REASON: Derivation of Negligibles form a two-sided tensor ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.a09cb6c0af
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.a09cb6c0af@L395-L397
DISPOSITION: NODE XI.4.1.1#partial-trace
REASON: Displayed formula. Close the auxiliary strand to test a single negligible factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.2.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.2.statement@L401-L411
DISPOSITION: NODE XI.4.2
REASON: Ribbon purification by homwise quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.2.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.2.proof@L403-L411
DISPOSITION: NODE XI.4.2
REASON: Derivation of Ribbon purification by homwise quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfQuasimodular.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfQuasimodular.proof@L403-L435
DISPOSITION: NODE HopfQuasimodular
REASON: Derivation of Purification produces a modular family on the monoidal quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.c60496b875
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.c60496b875@L405-L407
DISPOSITION: NODE XI.4.2
REASON: Displayed formula. Derivation of Ribbon purification by homwise quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.2.ground-ring.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.2.ground-ring.statement@L409-L409
DISPOSITION: NODE XI.4.2#ground-ring
REASON: No scalar morphism is killed in the quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hermitian
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.hermitian@L413-L417
DISPOSITION: EXCLUDED
REASON: The induced Hermitian structure and Corollary II.5.1.4 are used for Chapter XII, not by purification as a modular category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.lemma.4.2.1.be76d821bb
KIND: lemma
SOURCE: sources/turaev94_ch11.md#ch11.lemma.4.2.1.be76d821bb@L415-L415
DISPOSITION: EXCLUDED
REASON: Lemma 4.2.1. The induced Hermitian structure and Corollary II.5.1.4 are used for Chapter XII, not by purification as a modular category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.quasidomination.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.quasidomination.statement@L419-L425
DISPOSITION: NODE XI.4.3#quasidomination
REASON: Finite factorization of the identity modulo negligibles.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfQuasimodular.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfQuasimodular.statement@L419-L435
DISPOSITION: NODE HopfQuasimodular
REASON: Purification produces a modular family on the monoidal quotient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.quotient-family
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.quotient-family@L419-L435
DISPOSITION: NODE HopfQuasimodular
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.7fc1b78e59
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.7fc1b78e59@L421-L423
DISPOSITION: NODE XI.4.3#quasidomination
REASON: Displayed formula. Finite factorization of the identity modulo negligibles.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.statement@L427-L429
DISPOSITION: NODE XI.4.3
REASON: Quasimodular category.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.lemma.4.3.2.65174cde0c
KIND: lemma
SOURCE: sources/turaev94_ch11.md#ch11.lemma.4.3.2.65174cde0c@L433-L433
DISPOSITION: NODE XI.4.3.2
REASON: Lemma XI.4.3.2 states modularity of the purified family; the quotient separation required by the frozen export is a subsequent application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.2.separate.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.2.separate.statement@L433-L435
DISPOSITION: NODE XI.4.3.2, XI.4.3.2#separate
REASON: XI.4.3.2 proves modularity. The separation of quotient colors over nontrivial K is an additional application of II.1.4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.2.descent.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.2.descent.statement@L435-L435
DISPOSITION: NODE XI.4.3.2#descent
REASON: Descend domination, the dual colors and the S-matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.2.separate.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.2.separate.proof@L435-L435
DISPOSITION: NODE XI.4.3.2, XI.4.3.2#separate
REASON: End of the assembled quotient theorem supplies modularity to the separation application. XI.4.3.2 does not prove this extra consequence explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.4.3.2.simple.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.4.3.2.simple.statement@L435-L435
DISPOSITION: NODE XI.4.3.2#simple
REASON: Negligible endomorphisms of each color vanish.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hopfmodular.outline
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.hopfmodular.outline@L437-L439
DISPOSITION: EXCLUDED
REASON: Outline of XI.5; formal construction and consequences are accounted for below.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.1.simple.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.1.simple.statement@L441-L441
DISPOSITION: NODE XI.5.1#simple
REASON: Simple finite-rank module and scalar endomorphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.irreducible
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.irreducible@L441-L441
DISPOSITION: EXCLUDED
REASON: Proof that irreducibility over an algebraically closed field implies scalar endomorphisms does not enter the arbitrary-ring claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.anchors.hopf-to-family
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.anchors.hopf-to-family@L441-L487
DISPOSITION: NODE HopfModular
REASON: Binding to the approved export and its source family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.1.negligible.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.1.negligible.statement@L443-L443
DISPOSITION: NODE XI.5.1#negligible
REASON: Identity criterion for a negligible module.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.2.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.2.statement@L445-L457
DISPOSITION: NODE XI.5.2
REASON: Four axioms of the modular Hopf family.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfModular.S.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfModular.S.statement@L453-L455
DISPOSITION: NODE HopfModular#S
REASON: Identify the restricted categorical S-matrix with the Hopf matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hopfmodular.examples
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.hopfmodular.examples@L459-L459
DISPOSITION: EXCLUDED
REASON: Scalar and finite abelian group examples have no negligible summands and do not supply the given modular Hopf input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.statement
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.statement@L461-L461
DISPOSITION: NODE XI.5.3
REASON: Full subcategory of quasidominated representations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfModular.statement
KIND: theorem
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfModular.statement@L461-L467
DISPOSITION: NODE HopfModular
REASON: Quasidominated modules of a modular Hopf algebra are quasimodular.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.statement
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.statement@L463-L463
DISPOSITION: NODE XI.5.3.1
REASON: The full quasidominated subcategory is closed under unit, tensors and duals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfModular.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfModular.proof@L463-L465
DISPOSITION: NODE HopfModular
REASON: Derivation of Quasidominated modules of a modular Hopf algebra are quasimodular.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.HopfModular.S.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.HopfModular.S.proof@L465-L465
DISPOSITION: NODE HopfModular#S
REASON: Derivation of Identify the restricted categorical S-matrix with the Hopf matrix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.theorem.5.3.2.95aeb03fde
KIND: theorem
SOURCE: sources/turaev94_ch11.md#ch11.theorem.5.3.2.95aeb03fde@L467-L467
DISPOSITION: NODE HopfModular
REASON: Theorem 5.3.2. Quasidominated modules of a modular Hopf algebra are quasimodular.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.hopfmodular.purified
KIND: corollary
SOURCE: sources/turaev94_ch11.md#XI.inv.hopfmodular.purified@L469-L469
DISPOSITION: NODE HopfModular, HopfQuasimodular
REASON: Downstream composition of the two anchored theorems; the examples referencing II.1.7 add no prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.congruence.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.congruence.statement@L471-L471
DISPOSITION: NODE XI.5.3.1#congruence
REASON: Congruence modulo negligibles for dual and composite maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.dual.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.dual.statement@L471-L479
DISPOSITION: NODE XI.5.3.1#dual
REASON: Dual closure of quasidominated modules.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.proof@L471-L487
DISPOSITION: NODE XI.5.3.1
REASON: Derivation of The full quasidominated subcategory is closed under unit, tensors and duals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.dual.proof
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.dual.proof@L473-L479
DISPOSITION: NODE XI.5.3.1#dual
REASON: Derivation of Dual closure of quasidominated modules.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.77f0b0271b
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.77f0b0271b@L475-L477
DISPOSITION: NODE XI.5.3.1#dual
REASON: Displayed formula. Derivation of Dual closure of quasidominated modules.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.XI.5.3.1.tensor.statement
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.XI.5.3.1.tensor.statement@L480-L487
DISPOSITION: NODE XI.5.3.1#tensor
REASON: Tensor closure using the negligible summand.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.5.3.a.4c8aae23a4
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.5.3.a.4c8aae23a4@L483-L485
DISPOSITION: NODE XI.5.3.1#tensor
REASON: Displayed formula 5.3.a. Tensor closure using the negligible summand.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.outline
KIND: heading
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.outline@L489-L495
DISPOSITION: EXCLUDED
REASON: Stage 2, quantum groups at roots of unity and their modular categories.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.relations
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.relations@L497-L523
DISPOSITION: EXCLUDED
REASON: Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6.1.a.cd98b59d75
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6.1.a.cd98b59d75@L499-L499
DISPOSITION: EXCLUDED
REASON: Displayed formula 6.1.a. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6.1.b.1a7966237e
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6.1.b.1a7966237e@L501-L503
DISPOSITION: EXCLUDED
REASON: Displayed formula 6.1.b. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6.1.c.cebf360230
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6.1.c.cebf360230@L505-L507
DISPOSITION: EXCLUDED
REASON: Displayed formula 6.1.c. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6.1.d.5019e77b27
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6.1.d.5019e77b27@L509-L511
DISPOSITION: EXCLUDED
REASON: Displayed formula 6.1.d. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.6.1.e.465c713986
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.6.1.e.465c713986@L513-L515
DISPOSITION: EXCLUDED
REASON: Displayed formula 6.1.e. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.167fc52453
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.167fc52453@L517-L519
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.d620881948
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.d620881948@L521-L523
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2: Cartan data, q and defining relations (6.1.a onward) for a quantum group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.hopf-operations
KIND: display
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.hopf-operations@L525-L541
DISPOSITION: EXCLUDED
REASON: Stage 2 coproduct, antipode and counit of U_q(g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.eedb24dc0c
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.eedb24dc0c@L527-L529
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 coproduct, antipode and counit of U_q(g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.f2f5577324
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.f2f5577324@L533-L535
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 coproduct, antipode and counit of U_q(g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: ch11.display.941aed4bd3
KIND: display
SOURCE: sources/turaev94_ch11.md#ch11.display.941aed4bd3@L539-L541
DISPOSITION: EXCLUDED
REASON: Displayed formula. Stage 2 coproduct, antipode and counit of U_q(g).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.hopf-proof
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.hopf-proof@L543-L543
DISPOSITION: EXCLUDED
REASON: Stage 2 verification for this particular Hopf algebra.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.degeneration
KIND: claim
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.degeneration@L545-L547
DISPOSITION: EXCLUDED
REASON: Stage 2 deformation limit, roots of unity and generic semisimplicity applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.quantum-groups.weyl
KIND: definition
SOURCE: sources/turaev94_ch11.md#XI.inv.quantum-groups.weyl@L549-L549
DISPOSITION: EXCLUDED
REASON: Stage 2; the pinned text ends partway through the braid/Weyl group discussion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.scalar-faithfulness
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.scalar-faithfulness@L441-L465
DISPOSITION: NODE HopfModular#scalar-faithfulness
REASON: Gap in the passage from module-simple to categorically simple for arbitrary K.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.two-sided-rigidity
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.two-sided-rigidity@L323-L327
DISPOSITION: NODE HopfRepRibbon#two-sided-duality
REASON: The first edition assembles one chosen duality; the frozen rigid witness additionally needs its opposite on the same carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.opposite-closure
KIND: proof-region
SOURCE: sources/turaev94_ch11.md#XI.inv.opposite-closure@L463-L479
DISPOSITION: NODE HopfModular#opposite-dual-closure
REASON: The subcategory proof checks the chosen dual. Opposite-side closure requires an isomorphism or an additional closure argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91

ITEM: XI.inv.assembled-quotient
KIND: lemma
SOURCE: sources/turaev94_ch11.md#XI.inv.assembled-quotient@L431-L435
DISPOSITION: NODE XI.4.3.2
REASON: All four modular axioms and simplicity hold together before any application to distinct quotient colors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
