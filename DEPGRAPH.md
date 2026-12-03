# Stage 1 proof dependencies

GRAPH_VERSION: 4
ROOTS: RibbonTangleCompleteness, KirbyInvariance, ModularGroup, ModularSemisimpleVerlinde, ModularVerlinde, HopfYangBaxter, HopfDrinfeld, HopfRepRibbon, HopfQuasimodular, HopfModular
CORPUS: sources/paper_v2.tex sha256:6da24e626bdffd815cc066e11dc20e916ca97144e7c16f3b824440be4dfe4001 ; sources/notation_alignment.md sha256:cfd44e41f2a8246154fc8fee71233941ed14aa628ee44602315c53a0b5c92e04 ; sources/turaev94_ch1.md sha256:08397e807877dde7868333e5b2b06a927d6f7cf1c4177ab2bf2b16a8a26df5c4 ; sources/turaev94_ch2.md sha256:09d00286ad1fb50823afef6216e805d6e7d8662baff74e4142e555fd22e59328 ; sources/turaev94_ch11.md sha256:9bfd3910e59a6ac322dc728d0ca0d1a1f73161bb12fd18a808bfaf6bfa901da9
CONVENTIONS: First-edition figure, direction and composition conventions. Smooth framed surfaces with vertical collars and ambient isotopy fixing the boundary planes. Signed colors and ordered coupon ports. Explicit reassociation for non-strict targets. Universal twist v acts positively, the trace weight is uv, and Δ uses the negative unit framing. A chosen rank D is separate from its square. The Kirby endpoint is invariance on presentations.
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: For each result invoked outside the five pinned sources, identify what is consumed and its use site. Local ring, category, rank and coloring hypotheses remain quantified within their statements. An argument missing from the supplied text is recorded at the bridge where it is needed.
FROZEN_ANCHORS: RibbonCategoryStructure, RibbonGraphCompleteness, RibbonTangleCompleteness, RibbonWordEvaluation, RibbonOperator, ModularUnits, SurgeryNormalization, KirbyInvariance, ModularGroup, ModularSemisimpleVerlinde, ModularVerlinde, HopfYangBaxter, HopfDrinfeld, HopfRepRibbon, HopfQuasimodular, HopfModular
FROZEN_MANIFEST: frozen-anchors.json | sha256:b18e614ed1f278bf1a05d34d6af02a866d543cffbc23ee47309a79dac7be0e09
WRITER: codex-writer-s1
GLOBAL_REVIEWER: codex-global-reviewer-01a23cabaf
GLOBAL_REVIEW_REF: docs/reviews/depgraph-global-review-r2.md

## Reading the draft

The sixteen approved declarations define the scope. The ten roots are the declared verification targets. A root can also supply a prerequisite to another target, as HopfDrinfeld does for the representation dualities. Within a declaration, existential witnesses share exactly the scope of their binders. Cross-export uses record the result applied at a use site and do not identify separately chosen witnesses.

Each edge points from the consumer to its prerequisite. A construction, carrier change, choice of parameters, use of a conditional lemma or local-move case has its own node when it can fail independently. DEPS is conjunctive. ROUTES are alternative derivations. Coverage records also identify claims outside the root closure, including downstream examples, manifold classification and the quantum-group applications.

The extraction team uses the tag `codex-extractor-s1`. The three chapter packets were prepared in separate sessions for I, II and XI. Paper and notation inventory uses the same extraction team. The central writer merges packets and owns the database. The first independent slice and global reviews requested revisions. The revised records remain proposed pending sign-off on this version. [Slice review R1](docs/reviews/depgraph-slice-review-r1.md) · [Global review R1](docs/reviews/depgraph-global-review-r1.md)

## Ribbon categories and diagrams

NODE: I.1.1
KIND: definition
TITLE: Strict monoidal operations and equations
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.1@L473-L525
PROOF_SOURCE: -
CONTRACT_ID: I.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: There is a category, a tensor bifunctor, and a unit object.
SOURCE_QUANTIFIERS: For each admissible composable tuple of morphisms and tensorable tuple of objects or morphisms.
SOURCE_CONCLUSION: Category laws, tensor interchange and identity, strict object and morphism associativity and units are (1.1.a–h).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEquiv, Turaev94.RibbonGraphs.monoidalCategoryOfAppend, Turaev94.exists_ribbonGraph_category
LEAN_NOTE: The structural word relations encode the strict laws. On graph classes, append gives the object tensor and the coherence maps transport along list equality.
NOTE: -

NODE: I.1.1#coherence
KIND: external
TITLE: Mac Lane coherence and strictification
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.1-coherence@L523-L525
PROOF_SOURCE: -
CONTRACT_ID: I.1.1#coherence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category is given.
SOURCE_QUANTIFIERS: For every monoidal category.
SOURCE_CONCLUSION: It is monoidally equivalent to a strict monoidal category; coherent associators and unit constraints may be suppressed.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Mac Lane [Ma2]; Turaev I.1.4 applies the convention to ribbon data (line 635).

NODE: I.1.2#braiding
KIND: definition
TITLE: Braiding, two hexagons, and naturality
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.2-braiding@L535-L555
PROOF_SOURCE: -
CONTRACT_ID: I.1.2#braiding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category is given.
SOURCE_QUANTIFIERS: For all objects U,V,W and all arrows f:V→V′, g:W→W′.
SOURCE_CONCLUSION: The isomorphisms c(V,W):V⊗W→W⊗V are natural in both entries and obey (1.2.b–d).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1 | sources/turaev94_ch1.md#I.1.2-braiding@L535-L551 | Supplies the tensor operation and associators implicit in the displayed identities.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.2#braiding-unit
KIND: lemma
TITLE: Braiding with the tensor unit
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.2-braiding-unit@L557-L561
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.2-braiding-unit@L557-L561
CONTRACT_ID: I.1.2#braiding-unit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A braided monoidal category is given.
SOURCE_QUANTIFIERS: For each object V.
SOURCE_CONCLUSION: The two unit braidings are identity maps in strict notation.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.1.2-braiding-unit@L557-L561 | Specialize both hexagons to units and cancel the invertible braidings.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.2#yang-baxter
KIND: lemma
TITLE: Yang–Baxter identity for the braiding
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.2-yang-baxter@L563-L567
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.2-yang-baxter@L778-L786
CONTRACT_ID: I.1.2#yang-baxter
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A braided monoidal category is given.
SOURCE_QUANTIFIERS: For all U,V,W.
SOURCE_CONCLUSION: The two three-crossing composites on U⊗V⊗W in (1.2.f) agree.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.1.2-yang-baxter@L782-L785 | Apply the first hexagon twice around a naturality square.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.2#twist
KIND: definition
TITLE: Twist and balancing
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.2-twist@L569-L585
PROOF_SOURCE: -
CONTRACT_ID: I.1.2#twist
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The monoidal category is braided.
SOURCE_QUANTIFIERS: For each V a natural invertible θ(V); for each pair V,W.
SOURCE_CONCLUSION: The twist of V⊗W is c(W,V)c(V,W)(θ(V)⊗θ(W)); the twist commutes with every morphism.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.1.2-twist@L575-L584 | The double braiding enters the tensor rule.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.2#twist-unit
KIND: lemma
TITLE: The twist on the unit is the identity
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.2-twist-unit@L587-L593
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.2-twist-unit@L587-L593
CONTRACT_ID: I.1.2#twist-unit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The braided monoidal category has a twist.
SOURCE_QUANTIFIERS: At the unique specified tensor unit.
SOURCE_CONCLUSION: θ(1)=id(1).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#twist, I.1.2#braiding-unit, I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#twist | sources/turaev94_ch1.md#I.1.2-twist-unit@L589-L593 | Balance identifies the twist with its square.
EDGE: I.1.2#braiding-unit | sources/turaev94_ch1.md#I.1.2-twist-unit@L593-L593 | Both unit crossings disappear.
EDGE: I.1.1 | sources/turaev94_ch1.md#I.1.2-twist-unit@L593-L593 | Interchange and unit laws identify multiplication with tensoring scalars.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.3
KIND: definition
TITLE: Right duality data and triangle identities
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.3@L595-L613
PROOF_SOURCE: -
CONTRACT_ID: I.1.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category is given.
SOURCE_QUANTIFIERS: For each V choose V*, b(V):1→V⊗V*, d(V):V*⊗V→1.
SOURCE_CONCLUSION: The two contraction composites (1.3.b,c) are the identities on V and V*, respectively.
CONSTANT_SCOPE: Dual data are chosen per object; V** need not be equal to V.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1 | sources/turaev94_ch1.md#I.1.3@L597-L610 | Tensor placement and unit constraints specify each contraction.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.4
KIND: definition
TITLE: Ribbon compatibility
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.4@L615-L623
PROOF_SOURCE: -
CONTRACT_ID: I.1.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category is given.
SOURCE_QUANTIFIERS: Given a braiding, twist, and duality, for every V.
SOURCE_CONCLUSION: Compatibility is (θ(V)⊗id)b(V)=(id⊗θ(V*))b(V); a category carrying all three structures compatibly is ribbon.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.3, I.1.2#twist
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.3 | sources/turaev94_ch1.md#I.1.4@L615-L623 | Uses the chosen dual and coevaluation.
EDGE: I.1.2#twist | sources/turaev94_ch1.md#I.1.4@L615-L623 | Uses the balanced braiding and twist.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.4#mirror
KIND: definition
TITLE: Mirror ribbon category
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.4-mirror@L627-L633
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.4-mirror@L627-L633
CONTRACT_ID: I.1.4#mirror
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For every ribbon category and each pair V,W.
SOURCE_CONCLUSION: Keep the monoidal category and duality, replace c(V,W) by c(W,V)⁻¹ and θ by θ⁻¹. The ribbon axioms persist.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.4 | sources/turaev94_ch1.md#I.1.4-mirror@L633-L633 | The original axioms give the mirror axioms.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.5#scalars
KIND: lemma
TITLE: The endomorphisms of the unit commute
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.5-scalars@L639-L645
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.5-scalars@L639-L642
CONTRACT_ID: I.1.5#scalars
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category is given.
SOURCE_QUANTIFIERS: For all k,k′:1→1.
SOURCE_CONCLUSION: kk′=k⊗k′=k′k; id(1) is the unit.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1 | sources/turaev94_ch1.md#I.1.5-scalars@L639-L642 | Interchange and unit laws identify the two compositions.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.5
KIND: definition
TITLE: Ribbon trace and dimension
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.5@L645-L656
PROOF_SOURCE: -
CONTRACT_ID: I.1.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For each endomorphism f:V→V and each object V.
SOURCE_CONCLUSION: tr(f)=d(V)c(V,V*)((θ(V)f)⊗id)b(V) lies in End(1); dim(V)=tr(id(V)).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.4 | sources/turaev94_ch1.md#I.1.5@L645-L656 | Ribbon data specify the composite and its order.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.7.1
KIND: definition
TITLE: Dimension and trace on finite projective modules
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.7.1@L805-L831
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.7.1@L805-L831
CONTRACT_ID: I.1.7.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K is a commutative unital ring; projective means finite projective.
SOURCE_QUANTIFIERS: For each finite projective K-module V and each K-linear endomorphism.
SOURCE_CONCLUSION: With flip, identity twist, Hom dual, evaluation and its dual copairing, Proj(K) is ribbon; Dim and Tr are its ribbon dimension and trace, the ordinary ones on finite free modules.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5, I.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5 | sources/turaev94_ch1.md#I.1.7.1@L831-L831 | Specialize the ribbon trace to the described tensor module category.
EDGE: I.1.3 | sources/turaev94_ch1.md#I.1.7.1@L813-L813 | Verify the two contractions for evaluation and its dual; the text leaves verification to linear algebra.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.8.1
KIND: lemma
TITLE: Left tensor-duality adjunction
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.8.1@L853-L865
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.8.1@L853-L865
CONTRACT_ID: I.1.8.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For each U,V,W.
SOURCE_CONCLUSION: The displayed maps Hom(U,V⊗W) ⇄ Hom(V*⊗U,W) are inverse. The exercise also asks for Hom(U⊗V,W) ≅ Hom(U,W⊗V*).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.3 | sources/turaev94_ch1.md#I.1.8.1@L853-L865 | The displayed maps insert b(V) and contract d(V); graphical cancellation uses both triangles.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source gives the maps and requests graphical verification.

NODE: I.1.8#dual-morphism
KIND: definition
TITLE: Dual of a morphism and twist compatibility
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.8-dual-morphism@L867-L877
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.8-dual-morphism@L867-L877
CONTRACT_ID: I.1.8#dual-morphism
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A monoidal category has duality; the twist assertion assumes braiding and twist.
SOURCE_QUANTIFIERS: For all f:U→V and composable pairs.
SOURCE_CONCLUSION: Formula at 870 defines f*:V*→U*; dualization takes identities to identities, reverses composition, and (1.3.d) is equivalent to θ(V*)=θ(V)*.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.3, I.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.3 | sources/turaev94_ch1.md#I.1.8-dual-morphism@L870-L873 | Insert b(U), then f, then contract d(V).
EDGE: I.1.4 | sources/turaev94_ch1.md#I.1.8-dual-morphism@L873-L877 | The exercise compares the ribbon compatibility equation with its dual-morphism form.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.8.3
KIND: lemma
TITLE: The dual of a tensor product reverses the factors
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.8.3@L879-L889
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.8.3@L879-L889
CONTRACT_ID: I.1.8.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The monoidal category is equipped with duality.
SOURCE_QUANTIFIERS: For any two objects V,W, then for any maps f,g.
SOURCE_CONCLUSION: The displayed contraction maps give (V⊗W)* ≅ W*⊗V*; under these identifications (f⊗g)*=g*⊗f*.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.3, I.1.8#dual-morphism
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.3 | sources/turaev94_ch1.md#I.1.8.3@L879-L889 | The two displayed candidates use both duality pairs; check their compositions with an identity coupon.
EDGE: I.1.8#dual-morphism | sources/turaev94_ch1.md#I.1.8.3@L889-L889 | Dualizing the tensor of arrows uses the preceding exercise.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.1
KIND: definition
TITLE: Directed ribbon graphs and boundary-preserving isotopy
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.1@L907-L937
PROOF_SOURCE: -
CONTRACT_ID: I.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The ambient strip is oriented right-handed Euclidean three-space between two boundary planes.
SOURCE_QUANTIFIERS: For each k,l≥0 and finite union of bands, annuli, coupons.
SOURCE_CONCLUSION: Base segments have half-width 1/10 at integer points and prescribed orientation; bands attach only to coupon bases or boundary, cores are directed, and isotopies preserve the data and fix boundary intervals.
CONSTANT_SCOPE: The source fixes boundary intervals. The approved smooth ambient and vertical-collar convention is stronger on representatives.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.RibbonSurface, Turaev94.RibbonGraphs.AmbientIsotopy, Turaev94.RibbonGraphs.ColoredMatching, Turaev94.RibbonGraphs.ambientIsotopic_equivalence
LEAN_NOTE: The approved carrier uses smooth vertical collars and ambient isotopies fixing both boundary planes.
NOTE: -

NODE: I.2.1#standard
KIND: lemma
TITLE: Standard position and reconstruction
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.1-standard@L939-L984
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.1-standard@L982-L984
CONTRACT_ID: I.2.1#standard
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ribbon surfaces carry the directed, ordered boundary and color data of I.2.1–2.2.
SOURCE_QUANTIFIERS: Given a ribbon graph, there exists an isotopic standard-position graph; given its diagram.
SOURCE_CONCLUSION: Coupons are front-facing rectangles with horizontal bases, cores project with transverse double points and crossing data. The diagram recovers an isotopy class by blackboard thickening.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.1-standard@L939-L984 | Deform each coupon, then the bands and annuli; replace either handed full twist by its planar curl.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.2
KIND: definition
TITLE: Signed objects and colors of coupons
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.2@L1037-L1065
PROOF_SOURCE: -
CONTRACT_ID: I.2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For each band, annulus and coupon Q with m bottom and n top incident ends, including m or n zero.
SOURCE_CONCLUSION: A colored graph assigns objects to its bands and annuli. A v-colored graph also assigns a morphism to every coupon, from the ordered tensor of its bottom signed colors to that of its top signed colors. Order the bottom attachments by the oriented coupon boundary and the top attachments by its opposite. At the bottom an outward-directed band has sign + and an inward-directed band −, and at the top their signs are − and + respectively. A negative sign selects the chosen dual. Isotopy preserves every assigned color.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.3, I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.3 | sources/turaev94_ch1.md#I.2.2@L1039-L1045 | Negative signs select the chosen dual object.
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.2@L1037-L1047 | Coupon bases, oriented incidence order and core directions specify signs and order.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.RibbonSurface.signedColor, Turaev94.RibbonGraphs.RibbonSurface.couponBoundary, Turaev94.RibbonGraphs.ColoredRibbonSurface, Turaev94.RibbonGraphs.ColoredMatching
LEAN_NOTE: -
NOTE: -

NODE: I.2.3#stack
KIND: step
TITLE: Stacking descends to composition
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.3-stack@L1069-L1071
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.3-stack@L1069-L1071
CONTRACT_ID: I.2.3#stack
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For three signed lists and each pair of composable representatives; for each boundary list.
SOURCE_CONCLUSION: Glue the upper graph onto the lower and compress. Its isotopy class defines composition, with vertical untwisted bands as identities, including the empty graph.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.2, I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.2 | sources/turaev94_ch1.md#I.2.3-stack@L1069-L1071 | Ordered ends and coloring ensure the gluing agrees.
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.3-stack@L1069-L1071 | The quotient is taken by boundary-preserving isotopy.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.exists_stackedRepresentative, Turaev94.RibbonGraphs.StackedRepresentative.ambientIsotopic_of_ambientIsotopic, Turaev94.RibbonGraphs.exists_stack_operation, Turaev94.exists_ribbonGraph_category
LEAN_NOTE: -
NOTE: SOURCE_GAP: The quoted construction asserts the category on isotopy classes; it does not build smooth collared representatives, extend isotopies through gluing, or prove unit and associativity isotopies in that model.

NODE: I.2.3#juxtapose
KIND: step
TITLE: Unlinked juxtaposition descends to the tensor product
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.3-juxtapose@L1073-L1073
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.3-juxtapose@L1071-L1073
CONTRACT_ID: I.2.3#juxtapose
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For each pair of graphs between any boundary lists.
SOURCE_CONCLUSION: Place one graph to the left of the other without linking or intersection, and append their lists. On isotopy classes this gives a strictly associative and unital tensor compatible with composition.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.3#stack, I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.3#stack | sources/turaev94_ch1.md#I.2.3-juxtapose@L1071-L1073 | The tensor must commute with vertical gluing and take identity pairs to identities.
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.3-juxtapose@L1073-L1073 | The construction chooses separated representatives in the strip.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.exists_juxtaposition, Turaev94.RibbonGraphs.IsJuxtaposition.isotopyClass_eq_juxtapose, Turaev94.RibbonGraphs.RibbonGraphHom.juxtapose_assoc, Turaev94.RibbonGraphs.stack_operation_interchange, Turaev94.exists_ribbonGraph_category
LEAN_NOTE: -
NOTE: SOURCE_GAP: The text calls strict monoidality obvious. Independence of representative and placements, existence with fixed boundary segments, and interchange in the collared model are separate obligations.

NODE: I.2.3#subcategory
KIND: step
TITLE: Coupon-free subcategory and faithful inclusion
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.3-subcategory@L1083-L1083
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.3-subcategory@L1083-L1083
CONTRACT_ID: I.2.3#subcategory
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For all boundary lists and all coupon-free representatives.
SOURCE_CONCLUSION: Tangles have the same objects; identities, stacking and tensor preserve absence of coupons. The isotopy inclusion is faithful and strictly monoidal.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1, I.2.3#stack, I.2.3#juxtapose
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.3-subcategory@L1083-L1083 | The isotopy preserves the decomposition and hence the absence of coupons.
EDGE: I.2.3#stack | sources/turaev94_ch1.md#I.2.3-subcategory@L1083-L1083 | Vertical bands and stacking preserve the subcategory.
EDGE: I.2.3#juxtapose | sources/turaev94_ch1.md#I.2.3-subcategory@L1083-L1083 | The two categories use the same tensor.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.couponFree_of_nonempty_stackedRepresentative, Turaev94.RibbonGraphs.RibbonTangleHom.toRibbonGraphHom_juxtapose, Turaev94.RibbonGraphs.exists_tangle_inclusion, Turaev94.exists_ribbonGraph_category
LEAN_NOTE: -
NOTE: -

NODE: I.2.3#collar-transport
KIND: step
TITLE: Transport of the graph construction to the frozen carriers
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.3-collar-transport@L1069-L1083
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.3-collar-transport@L937-L939
CONTRACT_ID: I.2.3#collar-transport
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Monoidal color data with chosen right duals; graph boundaries use prescribed colors, smooth vertical collars and a fixed-plane ambient equivalence.
SOURCE_QUANTIFIERS: For every boundary list and all representatives or isotopies used by the construction.
SOURCE_CONCLUSION: The source conventions must be realized on collared surfaces with the given boundary objects, coupon bracketing and equivalence classes.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1#coherence, I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1#coherence | sources/turaev94_ch1.md#I.2.3-collar-transport@L1039-L1045 | The ordered signed coupon tensors must be interpreted with fixed parentheses. Monoidal coherence supplies rebracketing, while its identification with the frozen coupon and boundary types remains an obligation.
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.3-collar-transport@L937-L939 | Source fixes the boundary intervals and preserves the graph data.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.AmbientIsotopic.exists_flat_matching, Turaev94.RibbonGraphs.StackAssembly.coloredSurface, Turaev94.RibbonGraphs.StackedRepresentative.ambientIsotopic_of_ambientIsotopic, Turaev94.exists_ribbonGraph_category
LEAN_NOTE: On the approved collared surfaces, flattening a matching near the seam allows stacking to descend. The assembled surface carries the ordered coupon morphisms.
NOTE: SOURCE_GAP: I.2.1–2.3 describe embedded surfaces meeting the planes orthogonally and isotopies constant on their intervals. No relative collar-straightening and ambient-extension proof, or typed nonstrict color transport, is supplied for the frozen model.

NODE: RibbonCategoryStructure
KIND: theorem
TITLE: The strict monoidal category of colored graphs and its tangle subcategory
STATEMENT_SOURCE: sources/turaev94_ch1.md#RibbonCategoryStructure@L1069-L1083
PROOF_SOURCE: sources/turaev94_ch1.md#RibbonCategoryStructure@L1069-L1083
CONTRACT_ID: RibbonCategoryStructure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The source fixes a strict monoidal category with duality; the approved declaration takes a monoidal category with chosen right duals.
SOURCE_QUANTIFIERS: For each color category choose a graph category and hom identifications for every pair of boundaries. For every composable pair of representatives a stack exists and every such stack computes composition. Choose the tensor, requiring existence and the tensor formula for every juxtaposition input. Choose a tangle category, hom identifications, tensor and one faithful monoidal inclusion with the prescribed comparisons and action on all arrows.
SOURCE_CONCLUSION: The homs are the fixed ambient-isotopy classes. Vertical tangles give identities. Stacking and juxtaposition are total and compute composition and tensor on all representatives. The graph unit and tensor objects are [] and append, with identity unitors and associator after transport. The tangle inclusion is identity on objects, sends every tangle class to its graph class and has identity unit and tensor comparisons.
CONSTANT_SCOPE: One graph structure supports all laws and the included tangle structure within this export. The manifest marks this anchor NOT_SPLIT.
FROZEN_FILE: Frozen/RibbonCategoryStructure.lean
FROZEN_DECL: Turaev94.exists_ribbonGraph_category
FROZEN_ANCHOR_ID: RibbonCategoryStructure.v1
FROZEN_ABI_SHA256: f622e7f928ef6b52a3a667a8ca6ced8852308c9deeaa94c7e45fe77d63f67b7f
DEPS: I.2.3#stack, I.2.3#juxtapose, I.2.3#subcategory, I.2.3#collar-transport
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.3#stack | sources/turaev94_ch1.md#RibbonCategoryStructure@L1069-L1071 | Supplies identities and all composite representatives.
EDGE: I.2.3#juxtapose | sources/turaev94_ch1.md#RibbonCategoryStructure@L1073-L1073 | Supplies appended lists and tensor representatives.
EDGE: I.2.3#subcategory | sources/turaev94_ch1.md#RibbonCategoryStructure@L1083-L1083 | Gives the strict monoidal tangle inclusion.
EDGE: I.2.3#collar-transport | sources/turaev94_ch1.md#RibbonCategoryStructure@L1069-L1083 | Relates source descriptions to the smooth, typed frozen carriers.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.exists_ribbonGraph_category
LEAN_NOTE: -
NOTE: -

NODE: I.3.1#generic
KIND: step
TITLE: Generic height and horizontal slicing
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.1-generic@L1496-L1500
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.1-generic@L1496-L1500
CONTRACT_ID: I.3.1#generic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ribbon surfaces carry the directed, ordered boundary and color data of I.2.1–2.2.
SOURCE_QUANTIFIERS: For each tangle, choose a generic diagram and separating levels for its finite set of singular heights.
SOURCE_CONCLUSION: After a small deformation extrema are nondegenerate, distinct from crossings, and all singular heights are distinct. Each slice has one local event surrounded by identities, or only identities.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1#standard
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1#standard | sources/turaev94_ch1.md#I.3.1-generic@L1496-L1498 | Start with a diagram of every input tangle.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.RibbonGraphs.StandardProjection.exists_slicedProjection_of_morseStandardProjection, Turaev94.RibbonGraphs.StandardProjection.IsGeneric.nonempty_slicedProjection
LEAN_NOTE: A standard projection with interior nondegenerate height critical points admits an isotopic complete slicing, preserving coupon-freeness for tangles. Constructing such a standard projection for each input tangle remains open.
NOTE: SOURCE_GAP: Line 1498 asserts that a small deformation makes the diagram generic. It does not construct a perturbation relative to the boundary that preserves the isotopy class and crossing data, makes the interior extrema Morse, and separates all critical and crossing heights.

NODE: I.3.1#events
KIND: display
TITLE: Expansions of the remaining elementary events
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.1-events@L1500-L1510
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.1-events@L1131-L1139
CONTRACT_ID: I.3.1#events
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For every V,W and ν=±1.
SOURCE_CONCLUSION: (2.5.d,e) express left cups/caps by the twist, Z and right dualities; (3.1.b,c) express Y and then T in terms of right cups/caps and X. These are geometric equalities of tangle classes.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1#standard
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1#standard | sources/turaev94_ch1.md#I.3.1-events@L1500-L1510 | Isotopies of the displayed local diagrams realize their expansions.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.OperatorProofs.BendChart.realizes_cupNeg, Turaev94.OperatorProofs.BendChart.realizes_capNeg, Turaev94.OperatorProofs.Crossing.realizes_crossing, Turaev94.RibbonWord.realizes_ofGenerator, Turaev94.OperatorProofs.realizes_sliceEvent
LEAN_NOTE: Each generator realizes its prescribed representative. The opposite bends and both signs of the Y and T crossings realize their expanded words, giving the same realization statement for every slice event.
NOTE: Direction of T expansion is (3.1.c); the source substitutes Y from (3.1.b). These are geometric identities independent of the operator theorem.

NODE: I.3.1.1
KIND: lemma
TITLE: Generation of tangles and coupon graphs
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.1.1@L1488-L1494
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.1.1@L1496-L1512
CONTRACT_ID: I.3.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For all V,W and both signs in (3.1.a); for every colored tangle, then every v-colored graph.
SOURCE_CONCLUSION: The X,Z crossings, two twists and right cup and cap generate tangles under tensor, composition and identities. Adding all elementary coupons generates graphs.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.1#generic, I.3.1#events, I.2.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1#generic | sources/turaev94_ch1.md#I.3.1.1@L1496-L1500 | Slice the generic diagram by its singular levels.
EDGE: I.3.1#events | sources/turaev94_ch1.md#I.3.1.1@L1500-L1510 | Replace all remaining tangle events by words.
EDGE: I.2.2 | sources/turaev94_ch1.md#I.3.1.1@L1512-L1512 | In the graph case also isolate each coupon with its ordered signed boundary and morphism.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.RibbonWord.realizes_ofGenerator, Turaev94.RibbonWord.realizesTangle_ofGenerator, Turaev94.OperatorProofs.realizes_readWord, Turaev94.RibbonGraphs.StandardProjection.exists_slicedProjection_of_morseStandardProjection
LEAN_NOTE: Every generator realizes its prescribed representative. Reading a slicing gives a generating word for that class. Generation for every input graph or tangle still requires existence of a sliced representative for every class.
NOTE: -

NODE: I.3.2#relations
KIND: display
TITLE: Eight geometric tangle relations
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.2-relations@L1514-L1552
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.2-relations@L1552-L1552
CONTRACT_ID: I.3.2#relations
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For every U,V,W and sign ν=±1; inverse notation imposes both composites equal the corresponding identities.
SOURCE_CONCLUSION: Relations (3.2.a–h) give the braid relation, two snake relations, inverse crossing and twist, twist slide, bent crossing inverse and twist square as relations of isotopy classes.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1#standard
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1#standard | sources/turaev94_ch1.md#I.3.2-relations@L1552-L1552 | Each relation is read as an isotopy of thickened diagrams; (g) is oriented Reidemeister II and (h) an elastic-band isotopy.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The eight geometric verifications are left as pictorial exercises, especially (3.2.h). They supply soundness independently of the converse completeness argument.

NODE: I.3.2#slide-inverses
KIND: lemma
TITLE: Derived twist slides (3.2.i–k)
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.2-slide-inverses@L1554-L1565
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.2-slide-inverses@L1554-L1565
CONTRACT_ID: I.3.2#slide-inverses
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For all V,W and both signs of X.
SOURCE_CONCLUSION: An ordinary or inverse twist slides past either leg of X as in (3.2.i–k).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.3.2-slide-inverses@L1554-L1565 | The exercise derives these from invertibility of X, invertibility of the twist and slide (3.2.f).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.3.2#coupon-relations
KIND: display
TITLE: Coupon slides and rotation
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.2-coupon-relations@L1572-L1621
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.2-coupon-relations@L1572-L1572
CONTRACT_ID: I.3.2#coupon-relations
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For independently arbitrary bottom and top arities, signs, arc colors and compatible coupon map; the long strand in Figure 3.1 points down.
SOURCE_CONCLUSION: Figure 3.1 has over- and under-strand slides; Figure 3.2 cancels a full right twist of the top bunch against a full left twist on the bottom across the coupon. Each n-bunch twist resolves into n(n−1) crossings and n twists.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.2 | sources/turaev94_ch1.md#I.3.2-coupon-relations@L1572-L1572 | The incidences and ordered coupon map agree on the two sides.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.2
KIND: definition
TITLE: Word equivalence and a strict monoidal presentation
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.2@L1890-L1900
PROOF_SOURCE: -
CONTRACT_ID: I.4.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Words are well typed in a strict monoidal category; structural equivalence permits subword replacement.
SOURCE_QUANTIFIERS: For every alphabet and family of relations valid in the category and all typed words.
SOURCE_CONCLUSION: Words and their values are defined recursively; equivalence is generated in subwords by the relations and strict laws. A presentation means surjectivity of word realization and equality exactly modulo that equivalence.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1 | sources/turaev94_ch1.md#I.4.2@L1890-L1898 | The generating structural replacements are (1.1.a–d,g,h).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.2.1
KIND: lemma
TITLE: External identity factors distribute over a composite
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.2.1@L1902-L1906
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.2.1@L1908-L1916
CONTRACT_ID: I.4.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Words are well typed in a strict monoidal category; structural equivalence permits subword replacement.
SOURCE_QUANTIFIERS: For every composable list of generators and two objects V,W.
SOURCE_CONCLUSION: Composing the terms id(V)⊗fᵢ⊗id(W) is structurally equivalent to whiskering the composite by those identities.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.2 | sources/turaev94_ch1.md#I.4.2.1@L1908-L1916 | Reduce to n=2 and apply interchange and identity replacements.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.2.2
KIND: lemma
TITLE: Two operations on disjoint factors commute
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.2.2@L1918-L1918
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.2.2@L1920-L1924
CONTRACT_ID: I.4.2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Words are well typed in a strict monoidal category; structural equivalence permits subword replacement.
SOURCE_QUANTIFIERS: For f:X→U and g:V→W in the alphabet.
SOURCE_CONCLUSION: (f⊗id(W))(id(X)⊗g) and (id(U)⊗g)(f⊗id(V)) are equivalent.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.2 | sources/turaev94_ch1.md#I.4.2.2@L1920-L1924 | Both words reduce to f⊗g by interchange.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.2.3
KIND: lemma
TITLE: Layered normal form for a word
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.2.3@L1926-L1932
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.2.3@L1934-L1942
CONTRACT_ID: I.4.2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Words are well typed in a strict monoidal category; structural equivalence permits subword replacement.
SOURCE_QUANTIFIERS: For every word in the alphabet.
SOURCE_CONCLUSION: It is equivalent to an identity or to a finite composite of id(Vᵢ)⊗fᵢ⊗id(Wᵢ) with one generator per layer.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.2 | sources/turaev94_ch1.md#I.4.2.3@L1934-L1942 | Induct on word rank; concatenate composites and pad tensor factors with identities before interchange.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.3
KIND: definition
TITLE: Read a colored tangle diagram by decreasing height
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.3@L1944-L1944
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.3@L1944-L1944
CONTRACT_ID: I.4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For each generic D choose horizontal cuts, including the empty-event case.
SOURCE_CONCLUSION: a(D) reads each event with identity neighbors, expands nongenerators, and composes in decreasing height. Its geometric value is the isotopy class of D.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.1#generic, I.3.1#events
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1#generic | sources/turaev94_ch1.md#I.4.3@L1944-L1944 | The ordered singular levels admit separating horizontal cuts.
EDGE: I.3.1#events | sources/turaev94_ch1.md#I.4.3@L1944-L1944 | Substitute (2.5.d,e) and (3.1.b,c) in each layer.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.StandardProjection.IsGeneric.nonempty_slicedProjection, Turaev94.OperatorProofs.realizes_readWord, Turaev94.RibbonGraphs.StandardProjection.SlicedProjection.couponFree_readWord, Turaev94.RibbonGraphs.StandardProjection.exists_slicedProjection_of_morseStandardProjection
LEAN_NOTE: Every generic projection admits a complete slicing. Its read word realizes the isotopy class of the original surface and is coupon-free for tangles. A Morse standard projection admits such a slicing after a collar-fixing ambient isotopy.
NOTE: -

NODE: I.4.4#mixed
KIND: step
TITLE: Oriented Reidemeister II with downward or mixed strands
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.4-mixed@L1946-L1948
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.4-mixed@L1948-L1948
CONTRACT_ID: I.4.4#mixed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For each model move Ω(2,i), i=1,…,6 and both colors.
SOURCE_CONCLUSION: In cases 1,2 use (3.2.d); in 3–6 the expansion of Y and (3.2.g), with signs +,−,+,− respectively, give the identity.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.4-mixed@L1948-L1948 | Read the signed crossings in the two local words.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.4-mixed@L1948-L1948 | The inverse-crossing equations cancel the products.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.4#up
KIND: step
TITLE: Reidemeister II on two upwards strands
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.4-up@L1948-L2050
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.4-up@L1948-L1948
CONTRACT_ID: I.4.4#up
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For the two model moves i=7,8.
SOURCE_CONCLUSION: Figure 4.2 uses interchange, first snake, inverse X and second snake; the mirrored calculation gives case 8.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.3.2#relations, I.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.4-up@L1948-L1948 | Expand T crossings in the diagram word.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.4-up@L1948-L1948 | Apply (3.2.b,d,c) successively.
EDGE: I.1.1 | sources/turaev94_ch1.md#I.4.4-up@L1948-L1948 | The first of four structural equivalences is interchange.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.4
KIND: lemma
TITLE: All eight oriented second Reidemeister moves preserve the word
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.4@L1946-L1946
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.4@L1948-L2050
CONTRACT_ID: I.4.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For generic D,D′ related by any of Ω(2,i), i=1,…,8.
SOURCE_CONCLUSION: a(D) and a(D′) are equivalent modulo (3.2.a–h).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.4#mixed, I.4.4#up, I.4.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.4#mixed | sources/turaev94_ch1.md#I.4.4@L1948-L1948 | Proves the six downward or mixed local cases.
EDGE: I.4.4#up | sources/turaev94_ch1.md#I.4.4@L1948-L1948 | Proves the two remaining local cases.
EDGE: I.4.2.1 | sources/turaev94_ch1.md#I.4.4@L1948-L1948 | Whisker each local computation to its ambient diagram.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.5#symmetries
KIND: step
TITLE: Reflections and permutations of compatible triples
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.5-symmetries@L2094-L2096
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.5-symmetries@L2094-L2096
CONTRACT_ID: I.4.5#symmetries
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For every compatible triple A,B,C.
SOURCE_CONCLUSION: Goodness is equivalent for (A,B,C), (B,A,bar(C)), and (bar(A),C,B); both transforms preserve compatibility.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.4 | sources/turaev94_ch1.md#I.4.5-symmetries@L2094-L2096 | Compose with mirror crossings at top and bottom and cancel by oriented Reidemeister II.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.5#down
KIND: step
TITLE: Third move for three downward strands
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.5-down@L2098-L2098
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.5-down@L2098-L2098
CONTRACT_ID: I.4.5#down
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For every compatible triple of X crossings with independent signs.
SOURCE_CONCLUSION: After symmetry the extreme signs coincide and compatibility forces all signs to match. (3.2.a) handles +++; invert crossings for ---.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.5#symmetries, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.5#symmetries | sources/turaev94_ch1.md#I.4.5-down@L2098-L2098 | Arrange matching extreme signs.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.5-down@L2098-L2098 | Use (3.2.a,d) for the two equal-sign cases.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.5#bend
KIND: step
TITLE: Bending an upward line in a compatible triple
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.5-bend@L2100-L2151
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.5-bend@L2100-L2151
CONTRACT_ID: I.4.5#bend
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For any compatible triple whose AB line is upwards.
SOURCE_CONCLUSION: For T or Y let star exchange T→Y or Y→X with colors swapped. (C,A*,B*) is compatible and its goodness implies goodness of (A,B,C).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.5-bend@L2100-L2115 | The read-word expansion gives Figure 4.4.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.5-bend@L2115-L2151 | Snake relation (3.2.b) cancels the bend in Figures 4.5–4.6.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.5.1
KIND: claim
TITLE: All compatible crossing triples are good
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.5.1@L2069-L2090
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.5.1@L2092-L2153
CONTRACT_ID: I.4.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For every oriented colored triple with a consistent strand order and common colors along the three lines.
SOURCE_CONCLUSION: The words before and after Ω₃ agree modulo the eight tangle relations.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.5#symmetries, I.4.5#bend, I.4.5#down
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.5#symmetries | sources/turaev94_ch1.md#I.4.5.1@L2153-L2153 | Remove Z at the outer crossings, also treating B,C both Z; compatibility excludes middle Z.
EDGE: I.4.5#bend | sources/turaev94_ch1.md#I.4.5.1@L2153-L2153 | Bend AB when upward; at most two bends leave all three lines down.
EDGE: I.4.5#down | sources/turaev94_ch1.md#I.4.5.1@L2153-L2153 | Apply the established all-down case.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.6#classify
KIND: step
TITLE: Classification of generic planar deformations
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6-classify@L2155-L2189
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6-classify@L2155-L2189
CONTRACT_ID: I.4.6#classify
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For every boundary-fixed planar isotopy between generic endpoints.
SOURCE_CONCLUSION: It decomposes into (I) generic isotopies, (II) switches of adjacent singular heights, (III) birth/death of extrema, (IV) strand/cup deformations. Figures 4.8–4.9 reduce maxima and crossing variants.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.1#generic
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1#generic | sources/turaev94_ch1.md#I.4.6-classify@L2155-L2160 | The classification follows the height singularities of a generic diagram.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The text asserts finiteness and completeness of this decomposition without a relative generic one-parameter proof.

NODE: I.4.6#basic
KIND: step
TITLE: Generic motion, height interchange, and right snake birth
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6-basic@L2157-L2159
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6-basic@L2191-L2199
CONTRACT_ID: I.4.6#basic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For each type I or II move and type III with Figure 1.11 orientations.
SOURCE_CONCLUSION: The word stays constant in I; disjoint operations commute in II; the two snakes give III with the indicated orientations.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.4.2.2, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.6-basic@L2191-L2199 | Reading stays identical until the order of heights changes.
EDGE: I.4.2.2 | sources/turaev94_ch1.md#I.4.6-basic@L2199-L2199 | Swap the two independent layers.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.6-basic@L2199-L2199 | Apply (3.2.b,c) to Figure 1.11.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.6#right-cup
KIND: step
TITLE: Type IV with right-oriented cup
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6-right-cup@L2201-L2211
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6-right-cup@L2201-L2211
CONTRACT_ID: I.4.6#right-cup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For the right-oriented bent strand and every allowable vertical orientation and crossing choice.
SOURCE_CONCLUSION: Read-word expansion and (3.2.b) identify the words, with the down-under case worked in Figure 4.10.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.6-right-cup@L2201-L2201 | Read the cup and crossing.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.6-right-cup@L2201-L2201 | Apply the right snake.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.6#left-cup
KIND: step
TITLE: Type IV with left-oriented cup
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6-left-cup@L2213-L2255
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6-left-cup@L2213-L2255
CONTRACT_ID: I.4.6#left-cup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For each remaining type IV move, beginning with the downward strand under the left cup.
SOURCE_CONCLUSION: Insert the auxiliary twist words Φ and Ψ; use known Reidemeister and right-cup moves, (3.2.k), concatenation, then cancel Z using Ω(2,3) inverse. Other left-oriented cases are analogous.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.4, I.4.5.1, I.4.6#right-cup, I.3.2#slide-inverses, I.4.3
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.4 | sources/turaev94_ch1.md#I.4.6-left-cup@L2219-L2255 | Apply proved crossing cancellations.
EDGE: I.4.5.1 | sources/turaev94_ch1.md#I.4.6-left-cup@L2219-L2219 | Uses the already established Reidemeister moves in the first three equivalences.
EDGE: I.4.6#right-cup | sources/turaev94_ch1.md#I.4.6-left-cup@L2219-L2219 | Straighten a right-oriented cup.
EDGE: I.3.2#slide-inverses | sources/turaev94_ch1.md#I.4.6-left-cup@L2219-L2219 | The fourth equivalence uses (3.2.k).
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.6-left-cup@L2219-L2219 | Reading of a stacked diagram is concatenation.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.6#opposite-snake
KIND: step
TITLE: Type III in the reverse orientations
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2267
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257
CONTRACT_ID: I.4.6#opposite-snake
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For the two configurations opposite to Figure 1.11.
SOURCE_CONCLUSION: Pull bottom then top ends through the explicitly listed moves, leaving opposite twists which cancel. The upward version follows by the same argument.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.4, I.4.5.1, I.4.6#right-cup, I.4.6#left-cup, I.4.6#basic, I.3.2#relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.4 | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | Use second moves to pull the ends.
EDGE: I.4.5.1 | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | Use the third move for the bottom end.
EDGE: I.4.6#right-cup | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | Type IV is used while moving the ends.
EDGE: I.4.6#left-cup | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | The required type-IV invariance includes opposite orientations.
EDGE: I.4.6#basic | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | The final pulling uses I, II and the previously proved type III cases.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.6-opposite-snake@L2257-L2257 | Inverse twists cancel by (3.2.e).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.6
KIND: lemma
TITLE: Boundary-fixed planar isotopies preserve the diagram word
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.6@L2155-L2160
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.6@L2172-L2257
CONTRACT_ID: I.4.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For any two generic diagrams isotopic in the strip relative to its boundary.
SOURCE_CONCLUSION: Their words are equivalent.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.6#classify, I.4.6#basic, I.4.6#right-cup, I.4.6#left-cup, I.4.6#opposite-snake
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.6#classify | sources/turaev94_ch1.md#I.4.6@L2191-L2191 | Reduce to four elementary deformation types.
EDGE: I.4.6#basic | sources/turaev94_ch1.md#I.4.6@L2199-L2199 | Handle I, II and first orientations of III.
EDGE: I.4.6#right-cup | sources/turaev94_ch1.md#I.4.6@L2201-L2201 | Handle the right-oriented type IV.
EDGE: I.4.6#left-cup | sources/turaev94_ch1.md#I.4.6@L2255-L2255 | Handle the left-oriented type IV.
EDGE: I.4.6#opposite-snake | sources/turaev94_ch1.md#I.4.6@L2257-L2257 | Complete type III.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.7
KIND: lemma
TITLE: Cancelling a pair of opposite curls
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.7@L2287-L2289
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.7@L2289-L2291
CONTRACT_ID: I.4.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For each generic diagram undergoing Ω₀ or its inverse.
SOURCE_CONCLUSION: Insertion of one positive and one negative curl preserves the word up to equivalence. Figure 4.15 computes the two curl words as φ and φ′.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#slide-inverses, I.3.2#relations, I.4.4, I.4.6
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#slide-inverses | sources/turaev94_ch1.md#I.4.7@L2289-L2289 | Use (3.2.k) for the first picture.
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.4.7@L2289-L2291 | Compute φ′ times (3.2.h) then use (3.2.e); cancel φφ′.
EDGE: I.4.4 | sources/turaev94_ch1.md#I.4.7@L2291-L2291 | The opposite curl computation uses the second move.
EDGE: I.4.6 | sources/turaev94_ch1.md#I.4.7@L2291-L2291 | The opposite curl also uses ambient planar isotopies.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.8#reidemeister
KIND: external
TITLE: Framed Reidemeister theorem for tangle diagrams
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.8-reidemeister@L2293-L2293
PROOF_SOURCE: -
CONTRACT_ID: I.4.8#reidemeister
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Diagrams are generic diagrams of colored ribbon tangles with the prescribed signs and colors.
SOURCE_QUANTIFIERS: For any two diagrams of isotopic ribbon tangles with common boundary.
SOURCE_CONCLUSION: Modulo boundary-fixed planar isotopy the diagrams are connected by Ω₀, Ω₂, Ω₃ and their inverses.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source attributes this to Reidemeister, see also [Tr]; Ω₀ introduces two opposite curls, not a free single curl.

NODE: I.4.8#normal-realization
KIND: step
TITLE: Realize arbitrary normal words by generic diagrams
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.8-normal-realization@L2293-L2293
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.8-normal-realization@L2293-L2293
CONTRACT_ID: I.4.8#normal-realization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Words are well typed in a strict monoidal category; structural equivalence permits subword replacement.
SOURCE_QUANTIFIERS: For every identity word or composite of one-generator layers in the tangle alphabet.
SOURCE_CONCLUSION: Each identity or layered word admits a generic diagram realizing its tangle class, whose read word is equivalent to the layered word modulo the structural and tangle relations. A twist is read through the elementary events of its signed curl.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.3, I.4.7
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.3 | sources/turaev94_ch1.md#I.4.8-normal-realization@L2293-L2293 | Put one event diagram in each layer and read the stack.
EDGE: I.4.7 | sources/turaev94_ch1.md#I.4.8-normal-realization@L2293-L2293 | When a layer is a twist, its curl diagram reads as extrema and a crossing; the two curl computations identify the expanded words with the respective twist generators.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonWord.exists_realizes, Turaev94.RibbonWord.exists_realizesTangle, Turaev94.RibbonWord.realizes_ofGenerator, Turaev94.RibbonGraphs.Curl.realizesTangle_twist
LEAN_NOTE: Every typed word has a sliced graph realization. For a coupon-free word the witness belongs to the tangle quotient and its read word is equivalent using tangle relations. The signed curl realizes the twist generator.
NOTE: SOURCE_GAP: Line 2293 identifies the words literally. With the reading of I.4.3, a sliced curl has extrema and a crossing, so the normal twist word is obtained up to equivalence using I.4.7. The text does not give a separate construction and comparison for every choice of slice.

NODE: I.3.3
KIND: lemma
TITLE: Completeness of the tangle relations
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.3@L1568-L1570
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.3@L2293-L2293
CONTRACT_ID: I.3.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For any two typed words in generators (3.1.a) with the same boundary.
SOURCE_CONCLUSION: They represent the same colored ribbon tangle exactly when they are congruent modulo (3.2.a–h) and strict monoidal laws.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#relations, I.4.2.3, I.4.8#normal-realization, I.4.8#reidemeister, I.4.4, I.4.5.1, I.4.6, I.4.7
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.3.3@L1568-L1570 | The listed relations are valid on tangle classes (soundness).
EDGE: I.4.2.3 | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | Normalize each of the two arbitrary words to an identity or a layered word before realizing it by a generic diagram.
EDGE: I.4.8#normal-realization | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | Replace normal words by their diagrams.
EDGE: I.4.8#reidemeister | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | Obtain a finite sequence of framed moves modulo planar isotopy.
EDGE: I.4.4 | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | The second moves preserve equivalence.
EDGE: I.4.5.1 | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | The third moves preserve equivalence.
EDGE: I.4.6 | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | The ambient planar isotopies preserve equivalence.
EDGE: I.4.7 | sources/turaev94_ch1.md#I.3.3@L2293-L2293 | The opposite-curl move preserves equivalence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.9#rotation-topology
KIND: external
TITLE: Loops of coupon frames
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.9-rotation-topology@L2295-L2295
PROOF_SOURCE: -
CONTRACT_ID: I.4.9#rotation-topology
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A based loop of oriented orthonormal frames is given.
SOURCE_QUANTIFIERS: For every loop in SO(3), then for every based loop of SO(2).
SOURCE_CONCLUSION: Each SO(3) loop can be deformed into SO(2); π₁(SO(2)) is generated by a 2π rotation.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unattributed topological input explicitly invoked at I.4.9.

NODE: I.4.9#horizontal
KIND: step
TITLE: Reduce coupon isotopy to horizontal bases and integral turns
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.9-horizontal@L2295-L2295
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.9-horizontal@L2295-L2295
CONTRACT_ID: I.4.9#horizontal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ribbon surfaces carry the directed, ordered boundary and color data of I.2.1–2.2.
SOURCE_QUANTIFIERS: For two standard diagrams of isotopic graphs and an isotopy between them.
SOURCE_CONCLUSION: Make each coupon move as a rigid rectangle, deform its rotation loop into the plane, and decompose the isotopy into horizontal-base motions and single signed full turns.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.9#rotation-topology, I.2.1#standard
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.9#rotation-topology | sources/turaev94_ch1.md#I.4.9-horizontal@L2295-L2295 | Use the planar representatives of frame loops and the generator of π₁(SO(2)).
EDGE: I.2.1#standard | sources/turaev94_ch1.md#I.4.9-horizontal@L2295-L2295 | Endpoints have parallel coupons with horizontal bases.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The source assumes the coupon motions can be rigidified and the frame homotopies lifted to an isotopy of the entire graph relative to endpoints and boundary.

NODE: I.4.9#turn
KIND: step
TITLE: Full turn of one coupon
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.9-turn@L2307-L2317
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.9-turn@L2307-L2317
CONTRACT_ID: I.4.9#turn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ribbon surfaces carry the directed, ordered boundary and color data of I.2.1–2.2.
SOURCE_QUANTIFIERS: For each coupon rotated by +2π or −2π, with arbitrary incident strands.
SOURCE_CONCLUSION: Factor a type (ii) isotopy into horizontal-base isotopies and the full bundle twist relation of Figure 3.2 or its inverse.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#coupon-relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#coupon-relations | sources/turaev94_ch1.md#I.4.9-turn@L2307-L2307 | Uses Figure 3.2 at the rotating coupon.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.4.9#cross-coupon
KIND: step
TITLE: Horizontal coupon motions and pushes across coupons
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2336
PROOF_SOURCE: sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2336
CONTRACT_ID: I.4.9#cross-coupon
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ribbon surfaces carry the directed, ordered boundary and color data of I.2.1–2.2.
SOURCE_QUANTIFIERS: For every type (i) isotopy, then for each downward or upward strand that passes over or under a coupon.
SOURCE_CONCLUSION: Classify into (iii) planar isotopies, (iv) Reidemeister moves away from coupons, (v) strand slides. Downward slides are Figure 3.1; bend an upward strand to use (iii), (iv) and a downward slide (Figure 4.18).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#coupon-relations, I.4.6, I.4.4, I.4.5.1, I.4.7
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#coupon-relations | sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2319 | Use both slide families with downward long strand.
EDGE: I.4.6 | sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2319 | Apply planar deformations where the upward strand is bent.
EDGE: I.4.4 | sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2319 | The reductions permit second moves.
EDGE: I.4.5.1 | sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2319 | The reductions permit third moves.
EDGE: I.4.7 | sources/turaev94_ch1.md#I.4.9-cross-coupon@L2319-L2319 | The reductions permit opposite-curl moves.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The classification of generic horizontal-coupon isotopies is stated; one example illustrates the upward strand reductions. A full relative generic-isotopy proof is not supplied.

NODE: I.3.4
KIND: lemma
TITLE: Completeness of the graph relations with coupons
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.4@L1623-L1625
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.4@L2295-L2336
CONTRACT_ID: I.3.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For any pair of well-typed graph-generator words with arbitrary numbers of coupon inputs and outputs.
SOURCE_CONCLUSION: Equality on graph isotopy classes is equivalent to (3.2.a–h), both Figure 3.1 slides, Figure 3.2 rotation and strict monoidal laws.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.4.9#horizontal, I.4.9#turn, I.4.9#cross-coupon, I.3.3, I.3.2#coupon-relations
ROUTES: -
ROUTE_FOR: -
EDGE: I.4.9#horizontal | sources/turaev94_ch1.md#I.3.4@L2295-L2295 | Normalize coupon motions.
EDGE: I.4.9#turn | sources/turaev94_ch1.md#I.3.4@L2307-L2307 | Encode each non-horizontal coupon turn.
EDGE: I.4.9#cross-coupon | sources/turaev94_ch1.md#I.3.4@L2319-L2319 | Classify strand/coupon interactions and reduce upward slides.
EDGE: I.3.3 | sources/turaev94_ch1.md#I.3.4@L2319-L2319 | Repeat the tangle proof for regions free of coupons.
EDGE: I.3.2#coupon-relations | sources/turaev94_ch1.md#I.3.4@L2307-L2319 | The additional defining equalities realize the exhibited isotopies.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.3.1#compose-tensor
KIND: step
TITLE: Composition and tensor of realized words
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.1-compose-tensor@L1482-L1486
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.1-compose-tensor@L1890-L1898
CONTRACT_ID: I.3.1#compose-tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality.
SOURCE_QUANTIFIERS: For any pair of realizable words, composable vertically or admissible side by side, and their representatives.
SOURCE_CONCLUSION: Word composition realizes the stacked class and word tensor the juxtaposed class. Every eligible representative gives that class, and construction supplies representatives.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.3#stack, I.2.3#juxtapose, I.4.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.3#stack | sources/turaev94_ch1.md#I.3.1-compose-tensor@L1890-L1890 | The recursive clause for a composite takes the composite of its represented morphisms, which in the graph category is realized by stacking.
EDGE: I.2.3#juxtapose | sources/turaev94_ch1.md#I.3.1-compose-tensor@L1890-L1890 | The recursive tensor clause takes the tensor of its represented morphisms, which here is realized by unlinked juxtaposition.
EDGE: I.4.2 | sources/turaev94_ch1.md#I.3.1-compose-tensor@L1890-L1898 | Recursive word interpretation uses exactly those categorical operations.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonGraphs.StandardProjection.SlicedProjection.exists_sliced_stack, Turaev94.RibbonGraphs.StackedRepresentative.realizes_comp_of_slicings, Turaev94.RibbonGraphs.StandardProjection.SlicedProjection.exists_sliced_juxtaposition, Turaev94.RibbonGraphs.IsJuxtaposition.realizes_tensor_of_slicings
LEAN_NOTE: Slicings of the inputs give a sliced stack and a sliced representative of the juxtaposed class. Every stack or juxtaposition of those representatives realizes the corresponding composite or tensor word. The converse in the frozen completeness statements still requires geometric soundness.
NOTE: SOURCE_GAP: The presentation is stated in terms of morphisms. The explicit two-sided representative predicates, and comparison of every slicing with stacking and juxtaposition, are not independently proved in the book.

NODE: RibbonTangleCompleteness
KIND: theorem
TITLE: Tangle generation, realization and completeness
STATEMENT_SOURCE: sources/turaev94_ch1.md#RibbonTangleCompleteness@L1488-L1494
PROOF_SOURCE: sources/turaev94_ch1.md#RibbonTangleCompleteness@L2293-L2293
CONTRACT_ID: RibbonTangleCompleteness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality. The approved parameter is monoidal with chosen right duals.
SOURCE_QUANTIFIERS: For all signed lists s,t: for every tangle choose a sliced isotopic representative; for every coupon-free word choose exactly one tangle class; universally quantify further lists, words, representatives, candidate composites or tensors, and both sliced diagrams.
SOURCE_CONCLUSION: Every colored tangle admits a coupon-free slicing; every coupon-free word realizes one class. Composition and tensor realize exactly the stacked and juxtaposed classes; two slicings realize the same class iff their words are related without coupon relations.
CONSTANT_SCOPE: Each word has its own unique realized class; each input tangle may use its own slicing. NOT_SPLIT.
FROZEN_FILE: Frozen/RibbonTangleCompleteness.lean
FROZEN_DECL: Turaev94.RibbonGraphs.ribbonTangle_word_presentation
FROZEN_ANCHOR_ID: RibbonTangleCompleteness.v1
FROZEN_ABI_SHA256: 39d07971c5260ab318354ddd4e96cebb1cf6cbd289ff15b79314234c233bd2ad
DEPS: I.3.1.1, I.3.3, I.4.3, I.3.1#compose-tensor, I.2.3#collar-transport
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1.1 | sources/turaev94_ch1.md#RibbonTangleCompleteness@L1496-L1510 | Provides coupon-free generators and realizations.
EDGE: I.3.3 | sources/turaev94_ch1.md#RibbonTangleCompleteness@L2293-L2293 | Proves equivalence exactly on tangle classes.
EDGE: I.4.3 | sources/turaev94_ch1.md#RibbonTangleCompleteness@L1944-L1944 | Reads the slicing of a generic tangle.
EDGE: I.3.1#compose-tensor | sources/turaev94_ch1.md#RibbonTangleCompleteness@L1890-L1898 | Identifies vertical and horizontal realizations on representatives.
EDGE: I.2.3#collar-transport | sources/turaev94_ch1.md#RibbonTangleCompleteness@L1488-L1498 | Transfers diagrammatic claims to the frozen geometric equivalence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: RibbonGraphCompleteness
KIND: theorem
TITLE: Graph generation, realization and completeness
STATEMENT_SOURCE: sources/turaev94_ch1.md#RibbonGraphCompleteness@L1623-L1625
PROOF_SOURCE: sources/turaev94_ch1.md#RibbonGraphCompleteness@L2295-L2336
CONTRACT_ID: RibbonGraphCompleteness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is strict monoidal with duality. The approved parameter is monoidal with chosen right duals.
SOURCE_QUANTIFIERS: For all signed lists s,t: for every graph choose a sliced isotopic representative; for every word choose exactly one class; for all compatible words and representatives characterize composites and tensors and compare every pair of slicings.
SOURCE_CONCLUSION: Every colored graph admits a slicing, every word realizes exactly one graph class, realization respects geometric stacking and unlinked juxtaposition in both directions, and equality of realized classes is precisely the word relation with coupons.
CONSTANT_SCOPE: Each word, including one with nullary coupons, has its own unique realized class. Representatives and slicings can depend on the input. NOT_SPLIT.
FROZEN_FILE: Frozen/RibbonGraphCompleteness.lean
FROZEN_DECL: Turaev94.RibbonGraphs.ribbonGraph_word_presentation
FROZEN_ANCHOR_ID: RibbonGraphCompleteness.v1
FROZEN_ABI_SHA256: 9ec3d89365167d1b787e78fe491b9c0f304ce87a699a4bd49f4590fa2d59bbef
DEPS: I.3.1.1, I.3.4, I.3.1#compose-tensor, I.2.3#collar-transport
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1.1 | sources/turaev94_ch1.md#RibbonGraphCompleteness@L1512-L1512 | Isolate coupon layers in the generation argument.
EDGE: I.3.4 | sources/turaev94_ch1.md#RibbonGraphCompleteness@L2319-L2319 | Completeness includes both coupon slides and the full coupon turn.
EDGE: I.3.1#compose-tensor | sources/turaev94_ch1.md#RibbonGraphCompleteness@L1890-L1898 | Interpret both operations on representatives.
EDGE: I.2.3#collar-transport | sources/turaev94_ch1.md#RibbonGraphCompleteness@L2295-L2319 | Realize diagram isotopies in the frozen collared equivalence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#generator-values
KIND: step
TITLE: Generator images are forced by normalization
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-generator-values@L1627-L1632
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-generator-values@L1627-L1632
CONTRACT_ID: I.3.5#generator-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each boundary list, every choice of generating colors, both signs and each coupon color f.
SOURCE_CONCLUSION: Tensor the signed objects in order. Positive X, twist, right cup/cap and coupons are prescribed. Use the inverse constraints (d,e,g) to recover negative X, inverse twist and both Z images with the signs of line 1632.
CONSTANT_SCOPE: One assignment for the fixed color category; values on all other words must extend it.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.2#relations, I.2.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.2#relations | sources/turaev94_ch1.md#I.3.5-generator-values@L1627-L1627 | Use the specified inverse relations to determine the remaining images.
EDGE: I.2.2 | sources/turaev94_ch1.md#I.3.5-generator-values@L1629-L1629 | Ordered signed boundary tensors fix source and target of each generator.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.evalGenerator, Turaev94.WordEvalProofs.eval_y, Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#elementary
KIND: step
TITLE: Evaluation of tangle relations (a) through (f)
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637
CONTRACT_ID: I.3.5#elementary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each well-typed instance of (3.2.a–f).
SOURCE_CONCLUSION: The braid relation evaluates to (1.2.f), both snake relations to (1.3.b,c), inverse crossing/twist cancel, and the twist slides by braiding naturality.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#yang-baxter, I.1.3, I.3.5#generator-values, I.1.2#braiding
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#yang-baxter | sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637 | Apply (1.2.f) for (a).
EDGE: I.1.3 | sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637 | Check (b,c) by the two triangle identities.
EDGE: I.3.5#generator-values | sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637 | Inverse morphism assignments give (d,e).
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.3.5-elementary@L1637-L1637 | Naturality gives (f).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#mate-right
KIND: step
TITLE: First composite of the bent crossing is an identity
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-mate-right@L1639-L1661
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-mate-right@L1639-L1661
CONTRACT_ID: I.3.5#mate-right
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all V,W, at ν=−1.
SOURCE_CONCLUSION: Diagram (3.5.a) transports b(W) across c using c(V,1)=id and the hexagon; tensor on the left with id(W*) and contract at the top to identify one composite of (3.5.b) and c(V,W*) with id(W*⊗V).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding-unit, I.1.2#braiding, I.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding-unit | sources/turaev94_ch1.md#I.3.5-mate-right@L1649-L1649 | The left square uses c(V,1)=id.
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.3.5-mate-right@L1649-L1652 | Naturality and the hexagon give the commutative squares.
EDGE: I.1.3 | sources/turaev94_ch1.md#I.3.5-mate-right@L1657-L1660 | The snake removes the inserted W and W* pair.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.bentCrossing_hom, Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#mate-left
KIND: step
TITLE: Second composite of the bent crossing is an identity
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-mate-left@L1723-L1729
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-mate-left@L1723-L1729
CONTRACT_ID: I.3.5#mate-left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all V,W, at ν=−1.
SOURCE_CONCLUSION: The evaluation diagram (3.5.c) gives the reverse composite of (3.5.b) and c(V,W*) as id(V⊗W*).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding, I.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.3.5-mate-left@L1723-L1729 | Use the dual commutative diagram with d(W).
EDGE: I.1.3 | sources/turaev94_ch1.md#I.3.5-mate-left@L1723-L1729 | Contract through the complementary snake.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.bentCrossing_hom, Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#bent
KIND: step
TITLE: Signed mixed crossing relation (g)
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-bent@L1639-L1643
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-bent@L1723-L1729
CONTRACT_ID: I.3.5#bent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all V,W and ν=±1.
SOURCE_CONCLUSION: The bracket in (3.2.g) evaluates to the inverse of the assigned Z; both inverse equations hold. Prove ν=−1 first and switch to the mirror braiding for ν=1.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#mate-right, I.3.5#mate-left, I.1.4#mirror
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#mate-right | sources/turaev94_ch1.md#I.3.5-bent@L1729-L1729 | One composite for ν=−1 is the identity.
EDGE: I.3.5#mate-left | sources/turaev94_ch1.md#I.3.5-bent@L1729-L1729 | The opposite composite also equals the identity.
EDGE: I.1.4#mirror | sources/turaev94_ch1.md#I.3.5-bent@L1729-L1729 | Applying the calculation to (1.4.a) gives the other sign.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.bentCrossing_hom, Turaev94.WordEvalProofs.bentCrossing_inv, Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#twist-square
KIND: step
TITLE: Evaluation of the twist-square relation (h)
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-twist-square@L1731-L1743
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-twist-square@L1731-L1743
CONTRACT_ID: I.3.5#twist-square
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each object V.
SOURCE_CONCLUSION: θ(1)=id and naturality transport θ across b(V); balancing and ribbon compatibility put θ(V)² on V. Contract with d(V) and substitute the computed inverse dual crossing to obtain (3.2.h).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#twist-unit, I.1.2#twist, I.1.4, I.1.3, I.3.5#bent
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#twist-unit | sources/turaev94_ch1.md#I.3.5-twist-square@L1731-L1734 | The twist at 1 drops out.
EDGE: I.1.2#twist | sources/turaev94_ch1.md#I.3.5-twist-square@L1731-L1734 | Balance expands θ(V⊗V*) and naturality moves the twist.
EDGE: I.1.4 | sources/turaev94_ch1.md#I.3.5-twist-square@L1737-L1737 | The twist on V* transfers to V across b(V).
EDGE: I.1.3 | sources/turaev94_ch1.md#I.3.5-twist-square@L1743-L1743 | Contract the cup–cap pair.
EDGE: I.3.5#bent | sources/turaev94_ch1.md#I.3.5-twist-square@L1743-L1743 | Substitute (3.5.b) for the inverse crossing.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.double_curl_eq_twist_squared, Turaev94.WordEvalProofs.eval_fundamental_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#tangle-functor
KIND: step
TITLE: Tangle evaluation descends to a tensor functor
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-tangle-functor@L1770-L1770
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-tangle-functor@L1635-L1770
CONTRACT_ID: I.3.5#tangle-functor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each color category and all colored tangles.
SOURCE_CONCLUSION: The assigned generator values extend to a well-defined tensor-preserving functor on tangle classes.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.3, I.3.5#elementary, I.3.5#bent, I.3.5#twist-square
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.3 | sources/turaev94_ch1.md#I.3.5-tangle-functor@L1770-L1770 | Tangle completeness reduces descent to the listed relations.
EDGE: I.3.5#elementary | sources/turaev94_ch1.md#I.3.5-tangle-functor@L1637-L1637 | Verify the first six relations.
EDGE: I.3.5#bent | sources/turaev94_ch1.md#I.3.5-tangle-functor@L1729-L1729 | Check (g) with both signs.
EDGE: I.3.5#twist-square | sources/turaev94_ch1.md#I.3.5-tangle-functor@L1743-L1743 | Check (h).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.OperatorProofs.PresentedArrows.operator, Turaev94.OperatorProofs.PresentedArrows.exists_operator_monoidal, Turaev94.RibbonGraphs.exists_tangle_inclusion
LEAN_NOTE: The functor and its monoidal comparisons are constructed on presented graph arrows. Descent to geometric tangles still requires a word presentation.
NOTE: -

NODE: I.3.5#crossing-values
KIND: step
TITLE: Evaluate Y and T in both signs
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-crossing-values@L1101-L1112
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-crossing-values@L1770-L1770
CONTRACT_ID: I.3.5#crossing-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every pair V,W, and ν=±1.
SOURCE_CONCLUSION: Y⁻ is c(V*,W) and Y⁺ its appropriately permuted inverse, while T⁻=(c(W*,V*))⁻¹ and T⁺=c(V*,W*). Negative twists map to θ(V)⁻¹.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#tangle-functor, I.3.5#generator-values, I.3.1#events, I.3.5#bent
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#tangle-functor | sources/turaev94_ch1.md#I.3.5-crossing-values@L1770-L1770 | Apply the tangle functor to inverse geometric crossings.
EDGE: I.3.5#generator-values | sources/turaev94_ch1.md#I.3.5-crossing-values@L1770-L1770 | Compute X and Z by the assigned generator values.
EDGE: I.3.1#events | sources/turaev94_ch1.md#I.3.5-crossing-values@L1770-L1770 | Expand T by (3.1.c).
EDGE: I.3.5#bent | sources/turaev94_ch1.md#I.3.5-crossing-values@L1770-L1770 | Reapply both inverse calculations with W* and V substituted.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.eval_crossing, Turaev94.WordEvalProofs.eval_strandTwist
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#coupon-direction
KIND: step
TITLE: Replace upwards incident bands by downward dual colors in coupon identities
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-direction@L1852-L1852
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-direction@L1852-L1852
CONTRACT_ID: I.3.5#coupon-direction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every elementary coupon and short upward band crossed by the long downward strand.
SOURCE_CONCLUSION: Reversal and dual labeling keep the coupon map and the relevant crossing values; the required morphism identity reduces to the all-down instance.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#generator-values, I.2.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#generator-values | sources/turaev94_ch1.md#I.3.5-coupon-direction@L1852-L1852 | F(Z⁻(V,W))=c(V,W*)=F(X⁺(V,W*)).
EDGE: I.2.2 | sources/turaev94_ch1.md#I.3.5-coupon-direction@L1852-L1852 | The signed source and target of the coupon remain the same.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.evalGenerator, Turaev94.WordEvalProofs.eval_crossing, Turaev94.WordEvalProofs.eval_coupon_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#coupon-slides
KIND: step
TITLE: Evaluation of the two coupon slide families
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-slides@L1772-L1772
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-slides@L1852-L1854
CONTRACT_ID: I.3.5#coupon-slides
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each coupon map, independently arbitrary input and output lists, and each downward passing strand.
SOURCE_CONCLUSION: The first slide is braiding naturality for the coupon map after combining incident crossings by the hexagons. Mirror braiding gives the second slide.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#coupon-direction, I.1.2#braiding, I.1.4#mirror
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#coupon-direction | sources/turaev94_ch1.md#I.3.5-coupon-slides@L1852-L1852 | Reduce signed incident strands to the all-down case.
EDGE: I.1.2#braiding | sources/turaev94_ch1.md#I.3.5-coupon-slides@L1852-L1852 | Naturality and hexagons give the all-down equation.
EDGE: I.1.4#mirror | sources/turaev94_ch1.md#I.3.5-coupon-slides@L1854-L1854 | Apply the first computation in the mirror braiding.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.eval_coupon_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#bundle-twist
KIND: step
TITLE: A full twist of a bundle evaluates to the twist of its tensor
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-bundle-twist@L1856-L1872
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-bundle-twist@L1862-L1872
CONTRACT_ID: I.3.5#bundle-twist
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all finite bundles V₁,…,Vₘ of downward parallel strands.
SOURCE_CONCLUSION: Right-hand full twist evaluates to θ(V₁⊗⋯⊗Vₘ); its left-hand inverse evaluates to θ(V₁⊗⋯⊗Vₘ)⁻¹.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#tangle-functor, I.1.2#twist, I.1.2#twist-unit
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#tangle-functor | sources/turaev94_ch1.md#I.3.5-bundle-twist@L1862-L1871 | Wind the final strand around the previous bundle and invert the resulting tangle.
EDGE: I.1.2#twist | sources/turaev94_ch1.md#I.3.5-bundle-twist@L1862-L1865 | The induction step is the balancing formula.
EDGE: I.1.2#twist-unit | sources/turaev94_ch1.md#I.3.5-bundle-twist@L1856-L1862 | At arity zero the empty bundle has identity value and θ(1)=id.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94/RibbonGraphs/WordEvalProofs/Coupons.lean:71 (eval_fullTwist)
LEAN_NOTE: -
NOTE: Induction is printed from m=1. Empty top or bottom lists are allowed by I.3.2, so the unit calculation is needed at m=0.

NODE: I.3.5#coupon-turn
KIND: step
TITLE: Evaluation of rotating an arbitrary coupon
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-turn@L1874-L1880
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-coupon-turn@L1874-L1880
CONTRACT_ID: I.3.5#coupon-turn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For arbitrary possibly empty signed input and output lists and any morphism f coloring the coupon.
SOURCE_CONCLUSION: After the direction reduction, the relation of Figure 3.2 reads θ(output) f θ(input)⁻¹=f.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#coupon-direction, I.3.5#bundle-twist, I.1.2#twist
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#coupon-direction | sources/turaev94_ch1.md#I.3.5-coupon-turn@L1874-L1874 | Apply the same reduction to all strands pointing up.
EDGE: I.3.5#bundle-twist | sources/turaev94_ch1.md#I.3.5-coupon-turn@L1874-L1877 | Replace top right twist and bottom left twist by θ and θ⁻¹.
EDGE: I.1.2#twist | sources/turaev94_ch1.md#I.3.5-coupon-turn@L1880-L1880 | Twist naturality gives the result.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.eval_coupon_relation
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#word-descent
KIND: step
TITLE: Strict word evaluation is invariant under generated equivalence
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-word-descent@L1635-L1635
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-word-descent@L1635-L1880
CONTRACT_ID: I.3.5#word-descent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every pair of parallel typed words and each finite chain of defining or structural subword replacements.
SOURCE_CONCLUSION: The morphism assigned by composing and tensoring the generator values is unchanged; hence evaluation descends to the presented graph category.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.5#elementary, I.3.5#bent, I.3.5#twist-square, I.3.5#coupon-slides, I.3.5#coupon-turn, I.4.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#elementary | sources/turaev94_ch1.md#I.3.5-word-descent@L1637-L1637 | Checks the first relations.
EDGE: I.3.5#bent | sources/turaev94_ch1.md#I.3.5-word-descent@L1729-L1729 | Checks the remaining crossing inverse.
EDGE: I.3.5#twist-square | sources/turaev94_ch1.md#I.3.5-word-descent@L1743-L1743 | Checks double twist.
EDGE: I.3.5#coupon-slides | sources/turaev94_ch1.md#I.3.5-word-descent@L1852-L1854 | Checks both coupon slides.
EDGE: I.3.5#coupon-turn | sources/turaev94_ch1.md#I.3.5-word-descent@L1874-L1880 | Checks both handednesses of the coupon turn by equality.
EDGE: I.4.2 | sources/turaev94_ch1.md#I.3.5-word-descent@L1635-L1635 | Extend equalities through strict tensor and composition and their structural laws.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.Providers.RibbonWordEvaluation.result
LEAN_NOTE: -
NOTE: -

NODE: I.3.5#coherent-evaluation
KIND: step
TITLE: Coherent evaluation for a general target
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.3.5-coherent-evaluation@L635-L635
PROOF_SOURCE: sources/turaev94_ch1.md#I.3.5-coherent-evaluation@L635-L635
CONTRACT_ID: I.3.5#coherent-evaluation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For every ribbon category and all signed lists, composites and tensors of words.
SOURCE_CONCLUSION: Transport strict calculations to chosen parenthesized objects with prescribed unit/append isomorphisms; structural word equations and all generator relations must then be equalities of arrows with those fixed endpoints.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1#coherence, XI.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1#coherence | sources/turaev94_ch1.md#I.3.5-coherent-evaluation@L635-L635 | The source appeals to strictification for ribbon categories.
EDGE: XI.1.4 | sources/turaev94_ch1.md#I.3.5-coherent-evaluation@L635-L635 | Turaev expressly invokes Remark XI.1.4 for the category of sequences and the induced braiding, twist and duality used to strictify a ribbon category.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.WordEvalProofs.eval_tensor_assoc, Turaev94.WordEvalProofs.eval_tensor_unit_right, Turaev94.Providers.RibbonWordEvaluation.result
LEAN_NOTE: -
NOTE: SOURCE_GAP: Remark XI.1.4 constructs the strict sequence category, gives the inclusion equivalence, and describes its induced ribbon structures. Identifying the transported evaluation with the fixed boundary objects, chosen duality maps, unit and append comparisons in the specified directions, and normalized generator maps requires a further comparison on the frozen carrier.

NODE: RibbonWordEvaluation
KIND: theorem
TITLE: Word evaluation respects all graph relations
STATEMENT_SOURCE: sources/turaev94_ch1.md#RibbonWordEvaluation@L1627-L1637
PROOF_SOURCE: sources/turaev94_ch1.md#RibbonWordEvaluation@L1635-L1880
CONTRACT_ID: RibbonWordEvaluation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The source uses a strict ribbon category. In the approved declaration the target has monoidal, rigid, braided, balanced, and ribbon structures; parallel words are related by the graph word congruence.
SOURCE_QUANTIFIERS: For every such category, lists s,t, two words f,g:s→t and their equivalence.
SOURCE_CONCLUSION: Evaluation gives equal arrows with the same fixed signed-list boundary objects. All tangle relations and coupon slides and rotation are included.
CONSTANT_SCOPE: No chosen functor is a premise. The word and its mate have the same boundary and one evaluation assignment. NOT_SPLIT.
FROZEN_FILE: Frozen/RibbonWordEvaluation.lean
FROZEN_DECL: Turaev94.evalWord_eq_of_wordEquiv
FROZEN_ANCHOR_ID: RibbonWordEvaluation.v1
FROZEN_ABI_SHA256: ec3a379a6c63f8862ea2bd1811342d131082963fed3db4e2cbd53b154a25f87e
DEPS: I.3.5#word-descent, I.3.5#coherent-evaluation
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.5#word-descent | sources/turaev94_ch1.md#RibbonWordEvaluation@L1635-L1880 | Every defining equation is preserved in strict notation.
EDGE: I.3.5#coherent-evaluation | sources/turaev94_ch1.md#RibbonWordEvaluation@L1635-L1635 | The strict extension must interpret structural word rules on the nonstrict target.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.evalWord_eq_of_wordEquiv
LEAN_NOTE: -
NOTE: -

NODE: I.2.5
KIND: theorem
TITLE: Existence and uniqueness of the strict ribbon graph operator
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.5@L1089-L1112
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.5@L1627-L1880
CONTRACT_ID: I.2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each strict ribbon color category there exists a unique tensor-preserving covariant F; for every signed object, pair of colors, and elementary coupon.
SOURCE_CONCLUSION: F takes + to the color and − to its chosen dual, sends positive X, right twist, right cup and cap to c,θ,b,d, sends each coupon to its color, and has the remaining signed generator values (2.5.a).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.1.1, I.3.5#generator-values, I.3.4, I.3.5#word-descent, I.3.5#crossing-values
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1.1 | sources/turaev94_ch1.md#I.2.5@L1627-L1627 | The generators determine a functor on every graph.
EDGE: I.3.5#generator-values | sources/turaev94_ch1.md#I.2.5@L1627-L1632 | Fix its values uniquely on every generator.
EDGE: I.3.4 | sources/turaev94_ch1.md#I.2.5@L1635-L1635 | The graph presentation suffices to descend to isotopy classes.
EDGE: I.3.5#word-descent | sources/turaev94_ch1.md#I.2.5@L1635-L1880 | All graph relations evaluate equally.
EDGE: I.3.5#crossing-values | sources/turaev94_ch1.md#I.2.5@L1770-L1770 | Verify the further generator values asserted in the theorem.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.exists_ribbonGraph_operator_of_inputs, Turaev94.RibbonWord.realizes_ofGenerator, Turaev94.OperatorProofs.realizes_sliceEvent
LEAN_NOTE: The prescribed representatives realize all generating words. The operator assembly still requires a presentation of the geometric graph category by words.
NOTE: -

NODE: I.2.5#normalized-uniqueness
KIND: step
TITLE: Uniqueness on fixed homs and normalized diagram values
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.5-normalized-uniqueness@L1089-L1117
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.5-normalized-uniqueness@L1627-L1635
CONTRACT_ID: I.2.5#normalized-uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For fixed signed-list and graph-class carriers, any other category with the same homs, vertical identities and prescribed stack compositions; for each normalized functor and any sliced diagram.
SOURCE_CONCLUSION: The operation choices determine the category on these exact carriers. Generator images extended by tensor and composition determine the normalized functor and its values on any slicing.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.3#stack, I.3.1.1, I.3.5#coherent-evaluation
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.3#stack | sources/turaev94_ch1.md#I.2.5-normalized-uniqueness@L1071-L1071 | Stacked representatives fix the composite of each pair of classes.
EDGE: I.3.1.1 | sources/turaev94_ch1.md#I.2.5-normalized-uniqueness@L1627-L1627 | Generation determines maps from their normalized values.
EDGE: I.3.5#coherent-evaluation | sources/turaev94_ch1.md#I.2.5-normalized-uniqueness@L1629-L1635 | Specify the object assignment and coherent append comparisons in the nonstrict target.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.OperatorProofs.category_eq_of_stacking, Turaev94.OperatorProofs.PresentedArrows.functor_eq_of_defining, Turaev94.OperatorProofs.PresentedArrows.operator_map_arrow, Turaev94.OperatorProofs.realizes_readWord
LEAN_NOTE: Anchor #1 supplies all geometric inputs for category uniqueness. Functor uniqueness and the slicing formula use a presentation of all graph arrows by words with the prescribed generator images.
NOTE: SOURCE_GAP: Theorem I.2.5 proves uniqueness of the ordinary functor for strict V. The literal equality of category structures under hom transports and the normalization of strong monoidal comparisons on the chosen recursive boundary objects require additional bookkeeping.

NODE: RibbonOperator
KIND: theorem
TITLE: Normalized operator functor on the fixed geometric category
STATEMENT_SOURCE: sources/turaev94_ch1.md#RibbonOperator@L1089-L1112
PROOF_SOURCE: sources/turaev94_ch1.md#RibbonOperator@L1627-L1880
CONTRACT_ID: RibbonOperator
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The source uses a strict ribbon category; the frozen target is a monoidal rigid braided balanced ribbon category.
SOURCE_QUANTIFIERS: For each C choose cat and the hom identification. For every composable pair a stack exists and all stacks compute its composite. Every other category with the given homs, identities and stack law equals cat. Then choose the tensor, with juxtaposition for every pair, and the tangle category and its faithful monoidal inclusion. There exists exactly one ordinary functor satisfying normalization. For every event and class characterize realization, and for every normalized functor and every graph, projection and slicing identify its value.
SOURCE_CONCLUSION: The class operations and tangle inclusion have the stated geometric and identity constraints. The normalized functor sends s to the chosen boundary object, admits identity unit comparison and inverse boundary-append comparison, and takes every defining geometric generator to its prescribed value. Each event realizes exactly its model class. On every slicing, diagram evaluation gives the image of the graph.
CONSTANT_SCOPE: One category witness is shared by all operator clauses of this export, and one normalized ordinary functor is uniquely determined there. Independent export RibbonCategoryStructure marks NOT_SPLIT; equality of witnesses is asserted by the explicit uniqueness clause here.
FROZEN_FILE: Frozen/RibbonOperator.lean
FROZEN_DECL: Turaev94.exists_ribbonGraph_operator
FROZEN_ANCHOR_ID: RibbonOperator.v1
FROZEN_ABI_SHA256: 65e4f036571fc8b7c8b9beb1d94594729bcfc0f17ed6e7d4cf11204b295c8e6a
DEPS: RibbonCategoryStructure, I.2.5, RibbonGraphCompleteness, RibbonWordEvaluation, I.2.5#normalized-uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: RibbonCategoryStructure | sources/turaev94_ch1.md#RibbonOperator@L1069-L1083 | The graph and tangle categories supply the common domain and operations.
EDGE: I.2.5 | sources/turaev94_ch1.md#RibbonOperator@L1089-L1112 | The source characterizes the operator functor and its values.
EDGE: RibbonGraphCompleteness | sources/turaev94_ch1.md#RibbonOperator@L1141-L1141 | The presentation realizes each event and identifies all slicings on the same graph class.
EDGE: RibbonWordEvaluation | sources/turaev94_ch1.md#RibbonOperator@L1635-L1635 | Evaluation is independent of the equivalent word chosen.
EDGE: I.2.5#normalized-uniqueness | sources/turaev94_ch1.md#RibbonOperator@L1627-L1635 | Track uniqueness on the fixed carrier, normalization and equality on every slice.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.exists_ribbonGraph_operator_of_inputs, Turaev94.RibbonWord.realizes_ofGenerator
LEAN_NOTE: The sealed category theorem and generator realization supply two inputs to the operator assembly. The geometric word presentation remains open.
NOTE: -

NODE: I.2.6.1
KIND: corollary
TITLE: Canonical double dual isomorphism
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.6.1@L1149-L1149
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.6.1@L1151-L1219
CONTRACT_ID: I.2.6.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each object V.
SOURCE_CONCLUSION: V and V** are canonically isomorphic: the two maps of Figure 2.7 have both composites equal to identities.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.6.1@L1151-L1157 | Evaluate the colored graphs, use isotopy and remove identity coupons, once in each order.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.6.2
KIND: corollary
TITLE: Evaluation and coevaluation for the unit are inverse
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.6.2@L1221-L1221
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.6.2@L1223-L1235
CONTRACT_ID: I.2.6.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: At the tensor unit 1.
SOURCE_CONCLUSION: b(1):1→1* and d(1):1*→1 are inverse.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.6.1, I.1.8.3, I.1.3, I.1.5#scalars
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.6.1 | sources/turaev94_ch1.md#I.2.6.2@L1223-L1226 | Identify 1** with 1 twice in the chain.
EDGE: I.1.8.3 | sources/turaev94_ch1.md#I.2.6.2@L1226-L1226 | Identify 1*⊗1** with the dual of 1*⊗1.
EDGE: I.1.3 | sources/turaev94_ch1.md#I.2.6.2@L1229-L1229 | The first snake gives d(1)b(1)=id.
EDGE: I.1.5#scalars | sources/turaev94_ch1.md#I.2.6.2@L1229-L1235 | Conjugate by any isomorphism 1→1* and commute the two scalar factors.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.7.1
KIND: corollary
TITLE: The one-coupon closure evaluates to trace
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.7.1@L1241-L1241
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.7.1@L1255-L1261
CONTRACT_ID: I.2.7.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every V and endomorphism f of V, take the particular one-band one-coupon closed graph Ω(f) of Figure 2.9.
SOURCE_CONCLUSION: F(Ω(f))=tr(f). For f=id(V), deleting the coupon gives the zero-framed unknot value dim(V) in either orientation.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.3.1#events, I.2.5, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.3.1#events | sources/turaev94_ch1.md#I.2.7.1@L1255-L1259 | Expand the left cap by (2.5.e).
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.7.1@L1253-L1261 | Evaluate the displayed isotopy, coupon, twist, crossing and right dualities.
EDGE: I.1.5 | sources/turaev94_ch1.md#I.2.7.1@L1261-L1261 | The resulting composite is exactly the ribbon trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.7.2
KIND: corollary
TITLE: Trace equals the value of the full closure
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.7.2@L1263-L1263
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.7.2@L1276-L1321
CONTRACT_ID: I.2.7.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every graph Ω representing an endomorphism of a signed boundary list η; close corresponding top and bottom ends as in Figure 2.10.
SOURCE_CONCLUSION: F(closure Ω)=tr(F(Ω)) on F(η), including lists of several strands.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5, I.2.7.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.7.2@L1276-L1276 | Replace the diagram in a box by its operator-colored coupon, slide an identity coupon and cancel it.
EDGE: I.2.7.1 | sources/turaev94_ch1.md#I.2.7.2@L1276-L1276 | Apply the single-color closure formula to F(Ω).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.7.3
KIND: corollary
TITLE: Evaluation of the zero-framed positive Hopf link
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.7.3@L1323-L1335
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.7.3@L1335-L1335
CONTRACT_ID: I.2.7.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each ordered pair of objects V,W.
SOURCE_CONCLUSION: The zero-framed Hopf link of Figure 2.12 has value tr(c(W,V)c(V,W)).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.7.2, I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.7.2 | sources/turaev94_ch1.md#I.2.7.3@L1335-L1335 | Close the graph X⁺(W,V)X⁺(V,W).
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.7.3@L1335-L1335 | Its open value is the double braiding and the closure is isotopic to the link.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.5.1#cyclic-tensor
KIND: step
TITLE: Trace cyclicity and tensor product via closed graphs
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.5.1-cyclic-tensor@L661-L663
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.5.1-cyclic-tensor@L1337-L1369
CONTRACT_ID: I.1.5.1#cyclic-tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For f:V→W, g:W→V, and separately all endomorphisms f,g.
SOURCE_CONCLUSION: tr(fg)=tr(gf) by sliding coupons around a closure; tr(f⊗g)=tr(f)tr(g) by two detached closures.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.7.2, I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.7.2 | sources/turaev94_ch1.md#I.1.5.1-cyclic-tensor@L1337-L1337 | Apply closure equals trace for Figures 2.13 and 2.14.
EDGE: I.2.5 | sources/turaev94_ch1.md#I.1.5.1-cyclic-tensor@L1337-L1337 | Use isotopy invariance and monoidal evaluation of disjoint components.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.5.1#scalar
KIND: step
TITLE: The trace on End(1) is the identity
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.5.1-scalar@L665-L665
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.5.1-scalar@L1371-L1375
CONTRACT_ID: I.1.5.1#scalar
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all k:1→1.
SOURCE_CONCLUSION: tr(k)=k. The unit braiding and twist disappear, and b(1),d(1) cancel around k.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5, I.1.2#braiding-unit, I.1.2#twist-unit, I.2.6.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5 | sources/turaev94_ch1.md#I.1.5.1-scalar@L1371-L1375 | Substitute the definition of the trace.
EDGE: I.1.2#braiding-unit | sources/turaev94_ch1.md#I.1.5.1-scalar@L1371-L1371 | Remove the unit braiding.
EDGE: I.1.2#twist-unit | sources/turaev94_ch1.md#I.1.5.1-scalar@L1371-L1371 | Remove the unit twist.
EDGE: I.2.6.2 | sources/turaev94_ch1.md#I.1.5.1-scalar@L1371-L1371 | Identify the dual of the unit and cancel the duality maps.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.1.5.1
KIND: lemma
TITLE: Cyclicity, multiplicativity, and scalar normalization of trace
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.1.5.1@L661-L665
PROOF_SOURCE: sources/turaev94_ch1.md#I.1.5.1@L1337-L1375
CONTRACT_ID: I.1.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The category carries a braiding, twist, and compatible duality.
SOURCE_QUANTIFIERS: For every f:V→W and g:W→V; every pair of endomorphisms; every k:1→1.
SOURCE_CONCLUSION: tr(fg)=tr(gf), tr(f⊗g)=tr(f)tr(g), and tr(k)=k. Taking identities gives dimension invariance under isomorphism, dimension multiplicativity and dim(1)=1 (667–675).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5.1#cyclic-tensor, I.1.5.1#scalar, I.1.1#coherence
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5.1#cyclic-tensor | sources/turaev94_ch1.md#I.1.5.1@L1337-L1369 | Proves the first two identities.
EDGE: I.1.5.1#scalar | sources/turaev94_ch1.md#I.1.5.1@L1371-L1375 | Proves the scalar identity.
EDGE: I.1.1#coherence | sources/turaev94_ch1.md#I.1.5.1@L635-L635 | Strict graphical proofs apply in the ribbon setting by coherence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.8.1
KIND: corollary
TITLE: Reverse the orientation and dualize the color of an annulus
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.8.1@L1379-L1379
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.8.1@L1381-L1400
CONTRACT_ID: I.2.8.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every graph Ω and annulus ℓ of color V, reverse the core direction and recolor it V*.
SOURCE_CONCLUSION: The two graphs have equal operator invariant.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.8.1@L1381-L1381 | Insert identity coupons on an upward segment, slide one around the annulus and cancel against the other.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.8.2
KIND: corollary
TITLE: Dimensions of an object and its dual agree
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.8.2@L1402-L1402
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.8.2@L1404-L1404
CONTRACT_ID: I.2.8.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every V.
SOURCE_CONCLUSION: dim(V*)=dim(V).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.8.1, I.2.7.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.8.1 | sources/turaev94_ch1.md#I.2.8.2@L1404-L1404 | Reverse the annulus and dualize its color.
EDGE: I.2.7.1 | sources/turaev94_ch1.md#I.2.8.2@L1404-L1404 | The zero-framed unknot gives dimension in either orientation.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.8.3
KIND: corollary
TITLE: Split a tensor-colored annulus by cabling
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.8.3@L1406-L1406
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.8.3@L1408-L1426
CONTRACT_ID: I.2.8.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For all U,V and each graph with a U⊗V-colored annulus.
SOURCE_CONCLUSION: Cutting the annulus along its core into parallel U- and V-colored annuli preserves F.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.8.3@L1408-L1408 | Insert two id(U⊗V) coupons, take one around the annulus and cancel both.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.9#isomorphic-color
KIND: claim
TITLE: Replace an annulus color by an isomorphic object
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.9-isomorphic-color@L1454-L1454
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.9-isomorphic-color@L1454-L1454
CONTRACT_ID: I.2.9#isomorphic-color
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each colored graph, annulus component and isomorphism from its color to a new object.
SOURCE_CONCLUSION: Changing only that color preserves the operator.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.9-isomorphic-color@L1454-L1454 | The exercise asks about equality of the operator values for the two graphs.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Exercise 2.9.1 asks for this property, with no proof in the cited subsection; the related questions about bands are not its assertion.

NODE: I.2.9.2
KIND: claim
TITLE: Erase a unit-colored annulus or band
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.9.2@L1456-L1456
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.9.2@L1456-L1456
CONTRACT_ID: I.2.9.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For every v-colored graph Ω and each annulus or band labeled by the tensor unit, let Ω′ be obtained by eliminating that annulus or band.
SOURCE_CONCLUSION: F(Ω)=F(Ω′) under the strict unit conventions.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.9.2@L1456-L1456 | The exercise uses the operator of I.2.5 to compare the graph before and after the erasure.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Exercise I.2.9.2 states both erasures without a proof. The band case is invoked at II.3.6, line 599, for the color indexed by 0.

NODE: I.2.9.3
KIND: claim
TITLE: Right tensor-duality adjunction
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.9.3@L1458-L1458
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.9.3@L1458-L1458
CONTRACT_ID: I.2.9.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category.
SOURCE_QUANTIFIERS: For each U,V,W.
SOURCE_CONCLUSION: Closing on the right by the displayed opposite cap and inserting the opposite cup give inverse maps Hom(U,V⊗W) ⇄ Hom(U⊗W*,V); the exercise also requests Hom(U⊗V,W) ≅ Hom(V,U*⊗W).
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.5 | sources/turaev94_ch1.md#I.2.9.3@L1458-L1458 | The displayed maps use operator values of the left-oriented cup and cap.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The maps are given as an exercise, with inverse identities to verify.

NODE: I.2.9.6
KIND: claim
TITLE: Divisibility by the dimension of a scalar-colored component
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.9.6@L1470-L1470
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.9.6@L1470-L1470
CONTRACT_ID: I.2.9.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The color category is a strict ribbon category. Every endomorphism of V is k⊗id(V) for some k∈End(1).
SOURCE_QUANTIFIERS: For every such object V and every closed graph Ω with a V-colored annulus.
SOURCE_CONCLUSION: dim(V) divides F(Ω) in the semigroup End(1).
CONSTANT_SCOPE: The scalar witness is allowed to depend on the particular cut graph.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.7.2, I.1.5.1, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.7.2 | sources/turaev94_ch1.md#I.2.9.6@L1470-L1470 | Use the hint to cut the annulus and take the trace of a scalar endomorphism.
EDGE: I.1.5.1 | sources/turaev94_ch1.md#I.2.9.6@L1470-L1470 | Multiplicativity and scalar normalization identify the trace as k dim(V).
EDGE: I.1.5 | sources/turaev94_ch1.md#I.2.9.6@L1470-L1470 | The trace of id(V) is dim(V).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: I.2.1#framed-link
KIND: lemma
TITLE: Framed oriented links and annular ribbon graphs
STATEMENT_SOURCE: sources/turaev94_ch1.md#I.2.1-framed-link@L1033-L1035
PROOF_SOURCE: sources/turaev94_ch1.md#I.2.1-framed-link@L1033-L1035
CONTRACT_ID: I.2.1#framed-link
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Links are finite disjoint smooth oriented embedded circles, with a homotopy class of nowhere-zero normal fields on each component.
SOURCE_QUANTIFIERS: For every annulus-only (0,0)-graph take its oriented cores; conversely for each framed oriented link in the open slab.
SOURCE_CONCLUSION: The transverse annular field gives a well-defined framing and the correspondence is bijective on isotopy classes. Its integer per component is linking number with the pushed-off longitude, independent of the choice of core orientation.
CONSTANT_SCOPE: All data are local to the displayed inputs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.1 | sources/turaev94_ch1.md#I.2.1-framed-link@L1035-L1035 | Apply the oriented annulus conventions to the link cores.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

## Modularity, surgery and multiplicities

NODE: II.1.1
KIND: definition
TITLE: The ground ring and the bilinear ribbon Ab-category
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.1@L35-L49
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.1@L37-L49
CONTRACT_ID: II.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Composition and tensor product are additive in each variable; there is compatible ribbon structure.
SOURCE_QUANTIFIERS: For any such category and every pair of objects.
SOURCE_CONCLUSION: K = End(1) is commutative, kf = k ⊗ f, and composition and tensor product are K-bilinear.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5#scalars, I.1.2#braiding, I.1.2#braiding-unit
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5#scalars | sources/turaev94_ch2.md#II.1.1@L37-L37 | The endomorphisms of the tensor unit commute under composition.
EDGE: I.1.2#braiding | sources/turaev94_ch2.md#II.1.1@L47-L47 | Naturality moves the scalar k across V.
EDGE: I.1.2#braiding-unit | sources/turaev94_ch2.md#II.1.1@L47-L47 | The unit braiding is the identity, so k⊗id_V=id_V⊗k. This gives bilinearity in the second tensor factor.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.1.2
KIND: definition
TITLE: Simple objects over the ground ring
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.2@L51-L53
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.2@L51-L53
CONTRACT_ID: II.1.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon Ab-category.
SOURCE_QUANTIFIERS: For each V.
SOURCE_CONCLUSION: V is simple if multiplication by k identifies K with End(V); this is equivalent to End(V) being free of rank one.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.1 | sources/turaev94_ch2.md#II.1.2@L51-L51 | Multiplication uses the tensor-unit scalar action.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.1.3
KIND: definition
TITLE: Finite domination of an identity
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.3@L57-L71
PROOF_SOURCE: -
CONTRACT_ID: II.1.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon Ab-category with a family (V_i).
SOURCE_QUANTIFIERS: For each V there must exist finitely many indices with repetitions and maps f_r:V_i→V, g_r:V→V_i.
SOURCE_CONCLUSION: V is dominated if id_V=∑ f_r g_r. Equivalently, the images of Hom(V,V_i)⊗_K Hom(V_i,V) → End(V), g⊗f ↦ fg, together generate End(V) as an additive group.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.1 | sources/turaev94_ch2.md#II.1.3@L59-L68 | The decomposition uses addition and composition in Hom.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The sum expression for the identity generates each endomorphism h by composition; conversely the additive-span condition applies to id_V.

NODE: II.1.4
KIND: definition
TITLE: Modular axioms and the monodromy matrix
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4@L75-L97
PROOF_SOURCE: -
CONTRACT_ID: II.1.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon Ab-category with finite simple family.
SOURCE_QUANTIFIERS: There is a unit index; for every i a dual representative exists; each V is dominated; S is invertible over K.
SOURCE_CONCLUSION: The family with these four axioms is modular. S_ij is the quantum trace of the positive double braiding.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.2, II.1.3, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.2 | sources/turaev94_ch2.md#II.1.4@L75-L75 | Each distinguished color is simple.
EDGE: II.1.3 | sources/turaev94_ch2.md#II.1.4@L81-L81 | The third axiom uses finite domination.
EDGE: I.1.5 | sources/turaev94_ch2.md#II.1.4@L83-L89 | The entries of S and the color dimensions use ribbon trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.1.4#S-symmetry
KIND: lemma
TITLE: Symmetry and the unit row of S
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-S-symmetry@L83-L93
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-S-symmetry@L89-L93
CONTRACT_ID: II.1.4#S-symmetry
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon category with simple-color family and unit representative.
SOURCE_QUANTIFIERS: For all i,j.
SOURCE_CONCLUSION: S_ij=S_ji and S_0i=S_i0=dim(i).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4#unit-row
ROUTES: II.1.4#cyclic-route, II.1.4#hopf-route
ROUTE_FOR: -
EDGE: II.1.4#unit-row | sources/turaev94_ch2.md#II.1.4-S-symmetry@L89-L92 | The unit row and column are common to both arguments for symmetry.
EDGE: II.1.4#cyclic-route | sources/turaev94_ch2.md#II.1.4-S-symmetry@L89-L89 | The text invokes cyclic trace.
EDGE: II.1.4#hopf-route | sources/turaev94_ch2.md#II.1.4-S-symmetry@L89-L89 | The text gives the geometric interpretation as an alternative.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.TuraevColors.hopfLinkMatrix_symm, Turaev94.TuraevColors.hopfLinkMatrix_unitColor_left
LEAN_NOTE: -
NOTE: -

NODE: II.1.4#unit-row
KIND: lemma
TITLE: The unit row and column of the Hopf matrix
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-unit-row@L89-L93
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-unit-row@L89-L93
CONTRACT_ID: II.1.4#unit-row
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon category and an indexed family with V₀ the tensor unit; S is defined by the trace of the double braiding.
SOURCE_QUANTIFIERS: For each color i.
SOURCE_CONCLUSION: S₀ᵢ=Sᵢ₀=tr(id_(V_i))=dim(i).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#braiding-unit, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.2#braiding-unit | sources/turaev94_ch2.md#II.1.4-unit-row@L89-L92 | Both unit braidings are identities.
EDGE: I.1.5 | sources/turaev94_ch2.md#II.1.4-unit-row@L89-L92 | The trace of the identity defines the quantum dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.TuraevColors.hopfLinkMatrix_symm, Turaev94.TuraevColors.hopfLinkMatrix_unitColor_left
LEAN_NOTE: -
NOTE: -

NODE: II.1.4#cyclic-route
KIND: route
TITLE: Cyclicity of the monodromy trace
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-cyclic-route@L89-L89
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-cyclic-route@L89-L89
CONTRACT_ID: II.1.4#cyclic-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The entries are traces of monodromy.
SOURCE_QUANTIFIERS: For each i,j.
SOURCE_CONCLUSION: S_ij=S_ji by cyclically permuting the two crossings.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5.1
ROUTES: -
ROUTE_FOR: II.1.4#S-symmetry
EDGE: I.1.5.1 | sources/turaev94_ch2.md#II.1.4-cyclic-route@L89-L89 | Cyclicity interchanges the crossings.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.TuraevColors.scalarTrace_monodromy_comm
LEAN_NOTE: -
NOTE: This route proves the symmetry assertion at line 89.

NODE: II.1.4#hopf-route
KIND: route
TITLE: Interchange the two components of the Hopf link
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-hopf-route@L89-L89
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-hopf-route@L89-L89
CONTRACT_ID: II.1.4#hopf-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The entries are values of the positive Hopf link.
SOURCE_QUANTIFIERS: For each i,j.
SOURCE_CONCLUSION: Interchanging the components gives S_ij=S_ji.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.7.3
ROUTES: -
ROUTE_FOR: II.1.4#S-symmetry
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.1.4-hopf-route@L89-L89 | Interchange the components in the geometric interpretation of the two entries.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: This route proves the symmetry assertion at line 89.

NODE: II.1.4#unit-dimension
KIND: lemma
TITLE: Unit quantum dimensions from an invertible Hopf matrix
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-unit-dimension@L99-L99
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-unit-dimension@L99-L99
CONTRACT_ID: II.1.4#unit-dimension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A finite family of simple ribbon colors with matrix of monodromy traces invertible over the commutative ground ring.
SOURCE_QUANTIFIERS: For every i in the family.
SOURCE_CONCLUSION: dim(i) divides each entry in row i and hence the determinant of S, so dim(i) is invertible.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.9.6
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.9.6 | sources/turaev94_ch2.md#II.1.4-unit-dimension@L99-L99 | Cutting a simple-color component shows that every entry in its row is divisible by its dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.TuraevColors.colorDim_dvd_hopfLinkMatrix, Matrix.det_updateRow_smul, Turaev94.QuasimodularCategory.isUnit_colorDim
LEAN_NOTE: -
NOTE: -

NODE: II.1.4#dual-index
KIND: lemma
TITLE: Dual colors and their involution
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-dual-index@L101-L101
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-dual-index@L101-L101
CONTRACT_ID: II.1.4#dual-index
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with its dual representatives and nontrivial scalar ring when distinct indices are separated by the S rows.
SOURCE_QUANTIFIERS: For each i, with 0 the unit index.
SOURCE_CONCLUSION: Different indices give different isomorphism classes; the dual index is unique, involutive and fixes 0.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4, I.2.6.1, I.2.6.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.4 | sources/turaev94_ch2.md#II.1.4-dual-index@L101-L101 | Equal S rows contradict nondegeneracy for distinct colors.
EDGE: I.2.6.1 | sources/turaev94_ch2.md#II.1.4-dual-index@L101-L101 | The double dual is isomorphic to the given object.
EDGE: I.2.6.2 | sources/turaev94_ch2.md#II.1.4-dual-index@L101-L101 | The dual of the unit is isomorphic to the unit.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: For 0≠1, two identical rows preclude invertibility. With a zero scalar ring, invertibility alone cannot establish uniqueness of labels or involutivity of an arbitrary representative choice.

NODE: II.1.4#transport
KIND: step
TITLE: Transport of ribbon and color data across strictification
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-transport@L103-L103
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-transport@L103-L103
CONTRACT_ID: II.1.4#transport
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon category with the family, ground ring and relevant modular or semisimple structure.
SOURCE_QUANTIFIERS: For every such input and every chosen rank when a rank is required.
SOURCE_CONCLUSION: The strict calculations must transport to the original carrier, preserving the interpreted morphisms, monodromy traces, simple-color dimensions, twists, rank and algebraic output.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1#coherence, XI.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1#coherence | sources/turaev94_ch2.md#II.1.4-transport@L103-L103 | The text invokes Mac Lane to justify working in strict modular categories.
EDGE: XI.1.4 | sources/turaev94_ch2.md#II.1.4-transport@L103-L103 | Use the sequence-category construction and extension of its monoidal equivalence to the ribbon, modular and semisimple structures needed in this strictification.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: XI.1.4 constructs the category of sequences and extends its equivalence to ribbon, modular and semisimple structures. The supplied texts do not identify all comparison maps on the particular frozen carriers, named linear ground ring and matrix and multiplicity outputs.

NODE: II.1.5#encircling
KIND: lemma
TITLE: Evaluating a loop about a simple strand
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.5-encircling@L109-L113
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.5-encircling@L109-L113
CONTRACT_ID: II.1.5#encircling
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The strand carries a simple V_j with invertible dim(j); the loop has color i.
SOURCE_QUANTIFIERS: For each such i,j.
SOURCE_CONCLUSION: The endomorphism of V_j is multiplication by S_ij/dim(j).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.2, I.2.7.1, I.2.7.3, II.1.9.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.2 | sources/turaev94_ch2.md#II.1.5-encircling@L109-L109 | Simplicity identifies the endomorphism with a scalar.
EDGE: I.2.7.1 | sources/turaev94_ch2.md#II.1.5-encircling@L109-L109 | Taking the closure recovers the trace of that scalar endomorphism.
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.1.5-encircling@L109-L109 | The resulting closed graph is the Hopf link with value S_ij.
EDGE: II.1.9.1 | sources/turaev94_ch2.md#II.1.5-encircling@L109-L109 | Taking the trace of x(i,j) id_(V_j) gives x(i,j) dim(j) by K-linearity.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.TuraevColors.hopfOperator_eq_smul, Turaev94.TuraevColors.hopfScalar_eq_mul_inv
LEAN_NOTE: -
NOTE: The proof uses this conditional computation in both modular and semisimple settings. No modular nondegeneracy is needed once dim(j) is known to be a unit.

NODE: II.1.5
KIND: lemma
TITLE: Orthogonality of distinct modular simple colors
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.5@L105-L107
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.5@L109-L124
CONTRACT_ID: II.1.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For any distinct j,r.
SOURCE_CONCLUSION: Hom(V_j,V_r)=0.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.5#encircling, II.1.4#unit-dimension, II.1.4, RibbonOperator
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.1.5@L109-L118 | Moving f through a loop equates the scaled morphisms in (1.5.b).
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.1.5@L109-L124 | The modular dimensions in the loop computation can be inverted.
EDGE: II.1.4 | sources/turaev94_ch2.md#II.1.5@L124-L124 | An inverse-matrix row picks column j and kills column r.
EDGE: RibbonOperator | sources/turaev94_ch2.md#II.1.5@L115-L115 | Isotopic coupons and encircling graphs have equal operators.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.hom_eq_zero
LEAN_NOTE: -
NOTE: -

NODE: II.1.6
KIND: definition
TITLE: Global dimension, rank, twist eigenvalues and anomaly
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.6@L126-L148
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.6@L142-L148
CONTRACT_ID: II.1.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: A global dimension G and Δ for each family; any D ∈ K satisfying D²=G is a rank.
SOURCE_CONCLUSION: G=∑dim(i)² and Δ=∑v_i⁻¹dim(i)², where the invertible scalar v_i is the twist of V_i and a positive full twist acts by v_i.
CONSTANT_SCOPE: G, Δ and v_i depend on the family; rank is neither guaranteed nor unique.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.2, I.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.2 | sources/turaev94_ch2.md#II.1.6@L142-L142 | The invertible twist on a simple color is scalar.
EDGE: I.1.4 | sources/turaev94_ch2.md#II.1.6@L142-L142 | The ribbon twist is an isomorphism.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.1.9.1
KIND: claim
TITLE: Linearity of dualization and ribbon trace
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.9.1@L164-L164
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.9.1@L164-L164
CONTRACT_ID: II.1.9.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon Ab-category with ground ring K.
SOURCE_QUANTIFIERS: For each pair U,V and all morphisms U→V, and for each object V and its endomorphisms.
SOURCE_CONCLUSION: Dualization Hom(U,V) → Hom(V*,U*) is K-linear, and trace End(V) → K is K-linear.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.1, I.1.8#dual-morphism, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.1 | sources/turaev94_ch2.md#II.1.9.1@L164-L164 | Use the given K-module structures on the morphism groups.
EDGE: I.1.8#dual-morphism | sources/turaev94_ch2.md#II.1.9.1@L164-L164 | The first map in the exercise is dualization of a morphism.
EDGE: I.1.5 | sources/turaev94_ch2.md#II.1.9.1@L164-L164 | The second map is the ribbon trace of I.1.5.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Exercise II.1.9.1 states both linearity properties and leaves their verification to the reader.

NODE: II.2.1#signature
KIND: definition
TITLE: Signature of the real intersection form of the surgery trace
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.1-signature@L176-L180
PROOF_SOURCE: -
CONTRACT_ID: II.2.1#signature
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: An integer-framed m-component surgery link in the oriented three-sphere.
SOURCE_QUANTIFIERS: For every such link.
SOURCE_CONCLUSION: σ(L) is the signature of the real intersection form on H₂(W_L;ℝ); σ(∅)=0.
CONSTANT_SCOPE: The signature is an integer attached to the framed link via the oriented surgery trace. It is independent of the categorical scalar ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The linking matrix gives the same integer signature in the lecture at lines 601–605.

NODE: II.2.1#nullity
KIND: step
TITLE: Nullity of the real surgery form equals the first Betti number
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.1-nullity@L218-L218
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.1-nullity@L218-L218
CONTRACT_ID: II.2.1#nullity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: An integer-framed m-component surgery link L in S³, its oriented trace W_L and its oriented boundary M.
SOURCE_QUANTIFIERS: For each surgery presentation.
SOURCE_CONCLUSION: The nullity of the intersection form on H₂(W_L;ℝ) equals b₁(M)=dim_ℝ H₁(M;ℝ).
CONSTANT_SCOPE: Both dimensions are nonnegative integers. They do not depend on K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: II.2.2 calls this a well-known computation. The pinned text uses it without deriving the homological identification.

NODE: II.2.2#sum
KIND: definition
TITLE: Dimension-weighted sum over surgery colorings
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.2-sum@L184-L198
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.2-sum@L184-L198
CONTRACT_ID: II.2.2#sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category, an oriented framed surgery link with m components and an optional disjoint fixed colored graph Ω.
SOURCE_QUANTIFIERS: For every link, graph and assignment λ of a simple color to each surgery component.
SOURCE_CONCLUSION: Each summand is (∏dim(λ_n))F(Γ(L,λ)∪Ω); sum over all labelings, including the empty labeling when m=0. Reindexing components preserves the sum.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: RibbonOperator, II.1.4, I.2.1#framed-link, II.2.2#euclidean-representatives
ROUTES: -
ROUTE_FOR: -
EDGE: RibbonOperator | sources/turaev94_ch2.md#II.2.2-sum@L184-L186 | Evaluate the disjoint union as a closed colored graph in the three-sphere using its Euclidean model.
EDGE: II.1.4 | sources/turaev94_ch2.md#II.2.2-sum@L186-L192 | Finite simple colors and their dimensions specify the color weights.
EDGE: I.2.1#framed-link | sources/turaev94_ch2.md#II.2.2-sum@L184-L186 | Represent the oriented framed surgery components by their colored annuli.
EDGE: II.2.2#euclidean-representatives | sources/turaev94_ch2.md#II.2.2-sum@L184-L186 | Move the closed graph into ℝ³ and use independence of the Euclidean representative before applying F.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The fixed-graph version is given explicitly at lines 242–250.

NODE: II.2.2#euclidean-representatives
KIND: step
TITLE: Pass from a closed graph in the three-sphere to Euclidean representatives
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.2-euclidean-representatives@L184-L184
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.2-euclidean-representatives@L184-L184
CONTRACT_ID: II.2.2#euclidean-representatives
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The infinity point is fixed in S³=ℝ³∪{∞}; consider framed links or closed ribbon (0,0)-graphs and their isotopies.
SOURCE_QUANTIFIERS: Every such link or graph in S³, and every two Euclidean representatives of an S³-isotopy class.
SOURCE_CONCLUSION: Each class has a representative avoiding infinity. Euclidean representatives isotopic in S³ are isotopic in ℝ³, so Euclidean evaluation transfers to S³.
CONSTANT_SCOPE: This change of ambient carrier does not depend on K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Line 184 asserts existence and isotopy independence for links and extends both to closed ribbon graphs. A proof of the relative avoidance assertion for a graph isotopy is not supplied.

NODE: II.2.2.1
KIND: lemma
TITLE: Unoriented surgery link sum
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.2.1@L200-L202
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.2.1@L202-L202
CONTRACT_ID: II.2.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category over its ground ring K, its finite family of simple colors, and a framed surgery link L with the dimension-weighted sum over all simple colorings.
SOURCE_QUANTIFIERS: For every orientation of L and every component to reverse.
SOURCE_CONCLUSION: The scalar {L} is unchanged by reversing the orientation of any one component, hence is independent of the orientation of L.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.8.1, I.2.8.2, II.1.4#degenerate-scalars, I.2.9#isomorphic-color, II.2.2#sum
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.8.1 | sources/turaev94_ch2.md#II.2.2.1@L202-L202 | Reverse the annulus and dualize its color.
EDGE: I.2.8.2 | sources/turaev94_ch2.md#II.2.2.1@L202-L202 | Dimension is invariant under duality.
EDGE: II.1.4#degenerate-scalars | sources/turaev94_ch2.md#II.2.2.1@L202-L202 | In the nontrivial case use the dual-color bijection; in the trivial case the two scalar sums are equal.
EDGE: I.2.9#isomorphic-color | sources/turaev94_ch2.md#II.2.2.1@L202-L202 | The representative of the dual color is isomorphic to the actual dual.
EDGE: II.2.2#sum | sources/turaev94_ch2.md#II.2.2.1@L202-L202 | The two weighted sums compare termwise along the bijection whenever K is nontrivial.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Over nontrivial K the dual-index involution gives a bijection of colorings. Over the zero ring all K-valued sums agree, without any assertion of label uniqueness or bijectivity.

NODE: II.2.3.1
KIND: lemma
TITLE: Unoriented sum in the presence of a fixed colored graph
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.3.1@L242-L254
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.3.1@L252-L254
CONTRACT_ID: II.2.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category over K with its finite family of simple colors and their dimension weights, a framed surgery link L in S³ and a disjoint fixed v-colored closed ribbon graph Ω.
SOURCE_QUANTIFIERS: For every such L and Ω, and every two choices of orientations for the surgery components.
SOURCE_CONCLUSION: The weighted sum {L,Ω} is orientation independent.
CONSTANT_SCOPE: The value {L,Ω} belongs to K. Only the simple colors on L are summed; the band, annulus and coupon colors of Ω stay fixed.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.2.2.1, II.2.2#sum
ROUTES: -
ROUTE_FOR: -
EDGE: II.2.2.1 | sources/turaev94_ch2.md#II.2.3.1@L254-L254 | Repeat the componentwise proof with Ω fixed, using reindexing over nontrivial K or equality of all scalar sums over the zero ring.
EDGE: II.2.2#sum | sources/turaev94_ch2.md#II.2.3.1@L244-L250 | Apply the dimension-weighted sum to Γ(L,λ)∪Ω for each coloring λ.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.1#moves
KIND: definition
TITLE: Generalized +1 moves and split −1 moves of colored surgery pairs
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.1-moves@L324-L338
PROOF_SOURCE: -
CONTRACT_ID: II.3.1#moves
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A framed link and disjoint colored graph given by a planar diagram in the oriented three-sphere.
SOURCE_QUANTIFIERS: For each local move away from coupons, and its inverse.
SOURCE_CONCLUSION: Delete a +1 surgery circle and its enclosed right-handed full twist, or insert/delete a distant −1-framed unknot; graph colors persist.
CONSTANT_SCOPE: The +1 sign refers to the right-handed twist. The split −1 sign is determined by II.3.2(f) and the change of negative inertia.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The OCR loses minus signs in the prose of lines 331–338; the factors and inertia at 414–420 fix the split negative convention.

NODE: II.3.1#pair-calculus
KIND: external
TITLE: Relative Kirby calculus for a graph in a closed oriented 3-manifold
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.1-pair-calculus@L338-L340
PROOF_SOURCE: -
CONTRACT_ID: II.3.1#pair-calculus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Pairs are framed surgery links with disjoint, optionally colored, graphs; homeomorphisms preserve orientation and graph data.
SOURCE_QUANTIFIERS: For every two such presentations.
SOURCE_CONCLUSION: They present homeomorphic pairs exactly when related by isotopy and a finite sequence of generalized +1 and split −1 moves.
CONSTANT_SCOPE: No scalar choice.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: The relative converse is cited as [RT2, §7.3]. Used to compare the two presented pairs for τ′ in Lemma 3.2.3; a global smooth four-dimensional inverse is outside this scope.

NODE: II.3.2#weights
KIND: definition
TITLE: Unique auxiliary weights and the zero-framed unknot
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-weights@L342-L352
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-weights@L342-L352
CONTRACT_ID: II.3.2#weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: There exists a unique family d ∈ K^I satisfying one equation for each j.
SOURCE_CONCLUSION: ∑_i d_i v_i v_j S_ij=dim(j); its j=0 equation is ∑d_i v_i dim(i)=1. Put x=∑d_i dim(i).
CONSTANT_SCOPE: d_i and x are determined by F independently of rank and of surgery data.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4, II.1.6, II.1.4#unit-row, I.1.2#twist-unit, I.1.5.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.4 | sources/turaev94_ch2.md#II.3.2-weights@L342-L345 | Invertibility of S solves the finite system.
EDGE: II.1.6 | sources/turaev94_ch2.md#II.3.2-weights@L342-L345 | Both twist factors are units.
EDGE: II.1.4#unit-row | sources/turaev94_ch2.md#II.3.2-weights@L348-L351 | Evaluating the j=0 column gives S_i0=dim(i).
EDGE: I.1.2#twist-unit | sources/turaev94_ch2.md#II.3.2-weights@L348-L351 | The unit twist is the identity, so v₀=1.
EDGE: I.1.5.1 | sources/turaev94_ch2.md#II.3.2-weights@L348-L351 | The quantum dimension of the unit object equals 1, giving the right side of (3.2.b).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The definition of x is at lines 368–372. The symbols d_i here are auxiliary weights, never aliases for quantum dimensions.

NODE: II.3.2#primed-sum
KIND: definition
TITLE: Primed weighted graph sum
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-primed-sum@L354-L362
PROOF_SOURCE: -
CONTRACT_ID: II.3.2#primed-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each oriented L with m components and disjoint colored Ω; sum over all λ.
SOURCE_CONCLUSION: {L,Ω}′=∑_λ (∏ d_λ(n))F(Γ(L,λ)∪Ω).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#weights, II.2.2#sum
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2-primed-sum@L354-L359 | Use the uniquely solved weights in each term.
EDGE: II.2.2#sum | sources/turaev94_ch2.md#II.3.2-primed-sum@L356-L359 | The indexing and underlying evaluated graph are those of the surgery sum.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.3#duality
KIND: lemma
TITLE: Behavior of S and twists under duality
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-duality@L454-L464
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-duality@L454-L464
CONTRACT_ID: II.3.3#duality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Simple colors and their dual representatives in a ribbon category.
SOURCE_QUANTIFIERS: For all i,j.
SOURCE_CONCLUSION: S_ij=S_i*,j* and v_i*=v_i.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.2.7.3, I.2.8.1, I.2.9#isomorphic-color, II.3.3#dual-twist
ROUTES: -
ROUTE_FOR: -
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.3.3-duality@L454-L454 | Evaluate S by a Hopf link.
EDGE: I.2.8.1 | sources/turaev94_ch2.md#II.3.3-duality@L454-L454 | Reverse both component orientations and dualize.
EDGE: I.2.9#isomorphic-color | sources/turaev94_ch2.md#II.3.3-duality@L454-L454 | Use chosen representatives of the duals.
EDGE: II.3.3#dual-twist | sources/turaev94_ch2.md#II.3.3-duality@L460-L464 | The dual-twist equality is the second assertion (3.3.b); reversing the two Hopf components supplies (3.3.a) separately.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.ModularCategory.dualityMatrix_commute_hopfLinkMatrix, Turaev94.ModularCategory.twistUnit_dual
LEAN_NOTE: Wave 2 proves the simultaneous dual-color identity and twist identity for a modular family. The source node quantifies over simple colors in a ribbon category.
NOTE: -

NODE: II.3.3#dual-twist
KIND: lemma
TITLE: Dual simple colors have the same twist scalar
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L464
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L464
CONTRACT_ID: II.3.3#dual-twist
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Simple colors of a ribbon Ab-category have scalar twists, with V_i* represented by V_(i*).
SOURCE_QUANTIFIERS: For each simple color i and its dual representative.
SOURCE_CONCLUSION: v_(i*)=v_i.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.2#twist, II.1.2
ROUTES: II.3.3#duality-compatibility-route, II.3.3#dual-morphism-route
ROUTE_FOR: -
EDGE: I.1.2#twist | sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L460 | Naturality transports the twist scalar from the actual dual to its chosen isomorphic representative.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L460 | The scalar of a simple color is uniquely determined by its action.
EDGE: II.3.3#duality-compatibility-route | sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L460 | The first proof uses ribbon compatibility in cup form (I.1.3.d).
EDGE: II.3.3#dual-morphism-route | sources/turaev94_ch2.md#II.3.3-dual-twist@L460-L460 | The source also permits the dual-morphism identity (I.1.8.a).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: IN_PROGRESS
LEAN_REF: Turaev94.ModularCategory.twistUnit_dual
LEAN_NOTE: Wave 2 proves the scalar identity for a modular family, using invertibility of its color dimensions. The source node assumes only scalar twists and dual representatives.
NOTE: -

NODE: II.3.3#duality-compatibility-route
KIND: route
TITLE: Apply ribbon compatibility to the coevaluation
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-duality-compatibility-route@L460-L464
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-duality-compatibility-route@L460-L464
CONTRACT_ID: II.3.3#duality-compatibility-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Simple colors of a ribbon Ab-category have scalar twists, with V_i* represented by V_(i*).
SOURCE_QUANTIFIERS: For each simple i.
SOURCE_CONCLUSION: Applying (I.1.3.d) to its coevaluation and canceling by the duality triangle identifies the twist of the dual with the same scalar acting on that dual.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.4, I.1.3
ROUTES: -
ROUTE_FOR: II.3.3#dual-twist
EDGE: I.1.4 | sources/turaev94_ch2.md#II.3.3-duality-compatibility-route@L460-L460 | Equation (I.1.3.d) moves the twist across the coevaluation.
EDGE: I.1.3 | sources/turaev94_ch2.md#II.3.3-duality-compatibility-route@L460-L460 | The triangle identity recovers an endomorphism of the dual from its action on the coevaluation.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.3#dual-morphism-route
KIND: route
TITLE: Take the dual of the scalar twist morphism
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-dual-morphism-route@L460-L464
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-dual-morphism-route@L460-L464
CONTRACT_ID: II.3.3#dual-morphism-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Simple colors of a ribbon Ab-category have scalar twists, with V_i* represented by V_(i*).
SOURCE_QUANTIFIERS: For each simple i.
SOURCE_CONCLUSION: Equation (I.1.8.a) identifies the twist of the dual with the dual of v_i id; that dual is v_i times the identity.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.8#dual-morphism, II.1.9.1
ROUTES: -
ROUTE_FOR: II.3.3#dual-twist
EDGE: I.1.8#dual-morphism | sources/turaev94_ch2.md#II.3.3-dual-morphism-route@L460-L460 | This is the second formulation explicitly given in II.3.3.
EDGE: II.1.9.1 | sources/turaev94_ch2.md#II.3.3-dual-morphism-route@L460-L460 | K-linearity of dualization and (id)*=id give (v_i id)*=v_i id.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.3#orientation
KIND: step
TITLE: Primed weight reindexing under orientation reversal
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-orientation@L466-L466
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-orientation@L466-L466
CONTRACT_ID: II.3.3#orientation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every i and every surgery component.
SOURCE_CONCLUSION: The weights satisfy d_i*=d_i, and reversing a component leaves the primed sum unchanged.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.3#duality, II.3.2#weights, I.2.8.2, II.2.2.1, I.2.8.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.3#duality | sources/turaev94_ch2.md#II.3.3-orientation@L466-L466 | The twisted S system is unchanged under all index dualities.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.3-orientation@L466-L466 | Uniqueness identifies the two weight families.
EDGE: I.2.8.2 | sources/turaev94_ch2.md#II.3.3-orientation@L466-L466 | The right side of the linear system is unchanged under duality.
EDGE: II.2.2.1 | sources/turaev94_ch2.md#II.3.3-orientation@L466-L466 | Repeat the reindexing of colorings in the nontrivial case; the primed sums and weights are equal automatically in the zero ring.
EDGE: I.2.8.1 | sources/turaev94_ch2.md#II.3.3-orientation@L466-L466 | Reverse the chosen annulus.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.3#one-strand
KIND: step
TITLE: Positive Kirby identity on a simple strand
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-one-strand@L468-L479
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-one-strand@L468-L474
CONTRACT_ID: II.3.3#one-strand
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every simple j.
SOURCE_CONCLUSION: The weighted sum of the twisted encircling morphisms in Figure 3.3 equals id on V_j.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.5#encircling, II.1.4#unit-dimension, II.3.2#weights
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.3.3-one-strand@L468-L471 | The loop contributes S_ij/dim(j).
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.3-one-strand@L468-L471 | The division is available for every modular color.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.3-one-strand@L471-L474 | Equation (3.2.a) sets the scalar sum to one.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.3#coupon-extension
KIND: claim
TITLE: Multistrand identity with arbitrary endomorphism
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.3-coupon-extension@L491-L502
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.3-coupon-extension@L504-L507
CONTRACT_ID: II.3.3#coupon-extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every r≥1, signed objects W_1,…,W_r and w∈End(⊗W_i^ε_i).
SOURCE_CONCLUSION: The closed diagrams of Figure 3.4 agree for this w and all strand orientations.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.3, II.3.3#one-strand, RibbonOperator, II.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.3 | sources/turaev94_ch2.md#II.3.3-coupon-extension@L504-L504 | Domination factors w as a finite sum of maps through simple colors.
EDGE: II.3.3#one-strand | sources/turaev94_ch2.md#II.3.3-coupon-extension@L504-L504 | After sliding the coupon, apply (3.3.c).
EDGE: RibbonOperator | sources/turaev94_ch2.md#II.3.3-coupon-extension@L504-L504 | Splitting and sliding a coupon preserves its graph operator.
EDGE: II.1.1 | sources/turaev94_ch2.md#II.3.3-coupon-extension@L504-L504 | Evaluation is linear in the displayed coupon variable.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2.1
KIND: lemma
TITLE: Invariance of the primed sum under reorientation and positive moves
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2.1@L364-L364
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2.1@L454-L507
CONTRACT_ID: II.3.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each L,Ω, each orientation and each generalized +1 move.
SOURCE_CONCLUSION: The primed sum is unchanged by orientation choice and generalized Kirby +1 moves.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.3#orientation, II.3.2#primed-sum, II.3.1#moves, II.3.2#weights, II.3.3#coupon-extension
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.3#orientation | sources/turaev94_ch2.md#II.3.2.1@L466-L466 | The first claim follows from the paired labelings.
EDGE: II.3.2#primed-sum | sources/turaev94_ch2.md#II.3.2.1@L481-L489 | Express both sides as primed scalar sums.
EDGE: II.3.1#moves | sources/turaev94_ch2.md#II.3.2.1@L481-L489 | The diagrams differ only by the designated local piece.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2.1@L489-L489 | The zero-linked-strand case is (3.2.b).
EDGE: II.3.3#coupon-extension | sources/turaev94_ch2.md#II.3.2.1@L489-L504 | Closing the arbitrary multistrand coupon proves (3.3.d) when r≥1.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.4#move-comparison
KIND: step
TITLE: Kirby comparison of the two encircling endomorphisms
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.4-move-comparison@L527-L542
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.4-move-comparison@L527-L542
CONTRACT_ID: II.3.4#move-comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each j,k.
SOURCE_CONCLUSION: Figure 3.6 identifies the weighted endomorphism ω with e_j dim(k)/dim(j) times id of V_j, with e_j=∑d_iS_ij.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.5#encircling
ROUTES: II.3.4#open-route, II.3.4#closure-route
ROUTE_FOR: -
EDGE: II.3.4#open-route | sources/turaev94_ch2.md#II.3.4-move-comparison@L538-L538 | The source applies the local positive move calculation to the open tangle.
EDGE: II.3.4#closure-route | sources/turaev94_ch2.md#II.3.4-move-comparison@L538-L538 | Alternatively it applies Lemma 3.2.1 to its closure.
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.3.4-move-comparison@L529-L535 | Evaluate the final diagram.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.4#open-route
KIND: route
TITLE: Use the positive move calculation on an open strand
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.4-open-route@L527-L538
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.4-open-route@L527-L538
CONTRACT_ID: II.3.4#open-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each local transformation of Figure 3.6.
SOURCE_CONCLUSION: Applying the same local argument as in Lemma 3.2.1 preserves the endomorphism.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.3#coupon-extension, II.3.3#orientation
ROUTES: -
ROUTE_FOR: II.3.4#move-comparison
EDGE: II.3.3#coupon-extension | sources/turaev94_ch2.md#II.3.4-open-route@L538-L538 | Reuse the local coupon calculation.
EDGE: II.3.3#orientation | sources/turaev94_ch2.md#II.3.4-open-route@L529-L538 | Reorientation of auxiliary circles does not change the weighted morphism.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Open-diagram version of the stated proof.

NODE: II.3.4#closure-route
KIND: route
TITLE: Close the simple strand and compare its traces
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.4-closure-route@L538-L538
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.4-closure-route@L538-L538
CONTRACT_ID: II.3.4#closure-route
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each transformation of Figure 3.6 on V_j.
SOURCE_CONCLUSION: Apply the closed positive-move lemma and recover the scalar endomorphism from its trace on simple V_j.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2.1, I.2.7.2, II.1.4#unit-dimension
ROUTES: -
ROUTE_FOR: II.3.4#move-comparison
EDGE: II.3.2.1 | sources/turaev94_ch2.md#II.3.4-closure-route@L538-L538 | The author offers the closed statement of the lemma.
EDGE: I.2.7.2 | sources/turaev94_ch2.md#II.3.4-closure-route@L538-L538 | Closing computes its ribbon trace.
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.4-closure-route@L538-L538 | For a simple strand its trace is its scalar times an invertible dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parenthetical alternative in §3.4.

NODE: II.3.2.2#first
KIND: lemma
TITLE: The weighted first S contraction (3.2.c)
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2.2-first@L374-L380
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2.2-first@L509-L562
CONTRACT_ID: II.3.2.2#first
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For all j.
SOURCE_CONCLUSION: ∑_i d_i S_ij=x δ_(j,0).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.4#move-comparison, II.1.5#encircling, II.1.4#unit-dimension, II.1.4#S-symmetry, II.1.4, II.3.2#weights
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.4#move-comparison | sources/turaev94_ch2.md#II.3.2.2-first@L538-L550 | The second evaluation of ω compares against (3.4.a).
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.3.2.2-first@L521-L524 | The first evaluation composes scalar encircling maps.
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.2.2-first@L544-L550 | Normalize S by its quantum dimensions.
EDGE: II.1.4#S-symmetry | sources/turaev94_ch2.md#II.3.2.2-first@L550-L562 | The normalized zeroth row consists of ones.
EDGE: II.1.4 | sources/turaev94_ch2.md#II.3.2.2-first@L550-L559 | Apply the inverse normalized matrix to project onto row zero.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2.2-first@L562-L562 | By definition e_0=x.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.5
KIND: lemma
TITLE: Unit morphisms into and out of a pair of simple colors
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.5@L564-L564
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.5@L566-L572
CONTRACT_ID: II.3.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For each j,r and every isomorphism q:V_j*→V_r when r=j*.
SOURCE_CONCLUSION: Both unit Hom modules vanish when r≠j*. When r=j* they are generated by the transported cup and the transported left-oriented cap.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.8.1, II.1.5, II.1.2
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.8.1 | sources/turaev94_ch2.md#II.3.5@L566-L572 | Duality identifies unit maps with maps from the dual, and conversely for the cap.
EDGE: II.1.5 | sources/turaev94_ch2.md#II.3.5@L572-L572 | Off-diagonal Hom spaces vanish.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.3.5@L572-L572 | In the matching case maps are scalar multiples of the isomorphism.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.6#vacuum
KIND: step
TITLE: Select the unit channels in the graphical contraction
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.6-vacuum@L574-L585
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.6-vacuum@L574-L585
CONTRACT_ID: II.3.6#vacuum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each j,r with a finite domination decomposition of id_(V_j⊗V_r).
SOURCE_CONCLUSION: After the decomposition in Figure 3.7 all nonunit intermediate colors disappear. The unit contribution is zero if r≠j*, and factors through the transported cup and cap otherwise.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.3, II.3.2.2#first, II.3.5
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.3 | sources/turaev94_ch2.md#II.3.6-vacuum@L574-L579 | Insert a finite decomposition through simple colors.
EDGE: II.3.2.2#first | sources/turaev94_ch2.md#II.3.6-vacuum@L585-L585 | Equation (3.2.c) annihilates all l≠0 channels.
EDGE: II.3.5 | sources/turaev94_ch2.md#II.3.6-vacuum@L585-L585 | Characterize the maps to and from the unit.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the pinned text ends the display at line 579 with an equality sign and refers at 585 to an absent expanded right-hand expression; Figure 3.7 is represented by an image reference. The factorization and elimination described in the prose remain identifiable.

NODE: II.3.6#coefficient
KIND: step
TITLE: Normalize the surviving cup–cap coefficient
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.6-coefficient@L585-L597
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.6-coefficient@L591-L597
CONTRACT_ID: II.3.6#coefficient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For j with r=j*; choose the comparison isomorphism q.
SOURCE_CONCLUSION: After combining the matching unit channels, their scalar coefficient kk′ equals dim(j)⁻¹.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.6#vacuum, II.1.5, II.1.4#unit-dimension, I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.6#vacuum | sources/turaev94_ch2.md#II.3.6-coefficient@L585-L591 | A single combined pair has the displayed forms.
EDGE: II.1.5 | sources/turaev94_ch2.md#II.3.6-coefficient@L591-L597 | Compositions from the unit through l≠0 back to the unit vanish.
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.6-coefficient@L597-L597 | The cap–cup equals dim(j) and can be canceled.
EDGE: I.1.5 | sources/turaev94_ch2.md#II.3.6-coefficient@L597-L597 | Identify the closed cap–cup with quantum dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2.2#second
KIND: lemma
TITLE: Weighted double S contraction (3.2.d)
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2.2-second@L382-L386
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2.2-second@L574-L605
CONTRACT_ID: II.3.2.2#second
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every j,r.
SOURCE_CONCLUSION: ∑_i d_i dim(i)⁻¹ S_ji S_ir=x δ_(r,j*).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.6#vacuum, II.3.6#coefficient, II.3.2#weights, I.2.9.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.6#vacuum | sources/turaev94_ch2.md#II.3.2.2-second@L585-L599 | Separate the off-dual zero case and the surviving unit term.
EDGE: II.3.6#coefficient | sources/turaev94_ch2.md#II.3.2.2-second@L599-L602 | Insert kk′ into the final contraction.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2.2-second@L599-L603 | The remaining sum equals x.
EDGE: I.2.9.2 | sources/turaev94_ch2.md#II.3.2.2-second@L599-L599 | In the l=0 summand, erase the unit-colored band in Figure 3.7 before contracting the cups and caps.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2.2#third
KIND: lemma
TITLE: Inverse-twist weight contraction and its unit specialization
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2.2-third@L388-L397
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2.2-third@L607-L613
CONTRACT_ID: II.3.2.2#third
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each r, including r=0.
SOURCE_CONCLUSION: ∑_i d_i v_i⁻¹ v_r⁻¹ S_ir=x d_r; at zero the sum is ∑_i d_i v_i⁻¹dim(i)=x d_0.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#weights, II.3.2.2#second, II.3.3#duality, II.1.4#unit-row, I.1.2#twist-unit
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2.2-third@L607-L613 | Multiply (3.2.a) by the displayed factor and sum over j.
EDGE: II.3.2.2#second | sources/turaev94_ch2.md#II.3.2.2-third@L613-L613 | Reduce the inner double-S contraction.
EDGE: II.3.3#duality | sources/turaev94_ch2.md#II.3.2.2-third@L613-L613 | Identify the twists of dual labels.
EDGE: II.1.4#unit-row | sources/turaev94_ch2.md#II.3.2.2-third@L394-L397 | Use S_i0=dim(i) when r=0.
EDGE: I.1.2#twist-unit | sources/turaev94_ch2.md#II.3.2.2-third@L394-L397 | The r=0 specialization also uses v₀=1.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2#auxiliary-units
KIND: lemma
TITLE: Auxiliary scalars x and d_i are invertible
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L406
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L406
CONTRACT_ID: II.3.2#auxiliary-units
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every i.
SOURCE_CONCLUSION: x and all d_i are units.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#weights, II.3.2.2#first, II.3.2.2#second, II.1.4, II.1.4#unit-dimension, II.1.4#degenerate-scalars
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L400 | The normalized unit equation makes a common divisor of all d_i a unit.
EDGE: II.3.2.2#first | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L400 | Using S inverse shows x divides every d_i.
EDGE: II.3.2.2#second | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L406 | The displayed inverse matrix has its i-th row divisible by d_i.
EDGE: II.1.4 | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L406 | Invert S and use invertibility of the determinant of its inverse.
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L406 | The diagonal dimension factors are units.
EDGE: II.1.4#degenerate-scalars | sources/turaev94_ch2.md#II.3.2-auxiliary-units@L400-L403 | Reindex the inverse matrix by the dual involution. Use nontrivial-ring separation when required, with scalar collapse for the trivial ring.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The common-divisor step uses (3.2.b), whose right side is 1 even for a degenerate ground ring; the incidental informal assertion that some d_i is nonzero is unnecessary.

NODE: II.3.2#negative-move
KIND: step
TITLE: Cancellation under a split negative stabilization
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-negative-move@L414-L420
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-negative-move@L414-L420
CONTRACT_ID: II.3.2#negative-move
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each pair and insertion of a distant −1-framed circle.
SOURCE_CONCLUSION: The primed bracket is multiplied by x d_0; the negative inertia increases by 1.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2.2#third, II.3.2#primed-sum, II.2.1#signature
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2.2#third | sources/turaev94_ch2.md#II.3.2-negative-move@L414-L417 | The inverse-twist unit specialization supplies the circle factor.
EDGE: II.3.2#primed-sum | sources/turaev94_ch2.md#II.3.2-negative-move@L414-L417 | Sum independently over the color of the separated circle.
EDGE: II.2.1#signature | sources/turaev94_ch2.md#II.3.2-negative-move@L414-L414 | A split negative stabilization adds one negative direction.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The OCR at 414 prints 1 without a minus, while the negative inertia increment, label L_{−1}, and v_i⁻¹ in 417 fix the intended sign.

NODE: II.3.2#negative-index
KIND: step
TITLE: Negative inertia from the number of handles, nullity and signature
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-negative-index@L408-L408
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-negative-index@L408-L408
CONTRACT_ID: II.3.2#negative-index
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: An integer-framed m-component presentation of M with surgery trace W_L and real intersection form.
SOURCE_QUANTIFIERS: For each L, including the empty link.
SOURCE_CONCLUSION: The negative inertia index σ₋(L)=(m−b₁(M)−σ(L))/2 is a nonnegative integer.
CONSTANT_SCOPE: The index, signature, Betti number and number of components are integers. Only the resulting exponent is applied to a scalar unit in K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.2.1#signature, II.2.1#nullity
ROUTES: -
ROUTE_FOR: -
EDGE: II.2.1#signature | sources/turaev94_ch2.md#II.3.2-negative-index@L408-L408 | Subtract the signature σ=n₊−n₋ from the rank n₊+n₋.
EDGE: II.2.1#nullity | sources/turaev94_ch2.md#II.3.2-negative-index@L408-L408 | The m-dimensional surgery form has nullity b₁(M), hence rank m−b₁(M).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2#primed-invariance
KIND: lemma
TITLE: Topological invariance of the primed normalization
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-primed-invariance@L408-L420
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-primed-invariance@L408-L420
CONTRACT_ID: II.3.2#primed-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For every connected closed oriented surgery pair, through each of its presentations.
SOURCE_CONCLUSION: τ′=(xd_0)^(−σ_−){L,Ω}′ is independent of its presentation.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#auxiliary-units, II.3.2.1, II.3.2#negative-index, II.3.2#negative-move, II.3.1#pair-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#auxiliary-units | sources/turaev94_ch2.md#II.3.2-primed-invariance@L408-L409 | Negative powers of xd_0 are defined.
EDGE: II.3.2.1 | sources/turaev94_ch2.md#II.3.2-primed-invariance@L412-L412 | Positive moves preserve the primed bracket and it is orientation independent.
EDGE: II.3.2#negative-index | sources/turaev94_ch2.md#II.3.2-primed-invariance@L408-L414 | Both m and σ change by the same amount under a +1 move, while b₁ is fixed, so the negative index in the exponent stays fixed.
EDGE: II.3.2#negative-move | sources/turaev94_ch2.md#II.3.2-primed-invariance@L414-L420 | The increased negative index cancels the new circle.
EDGE: II.3.1#pair-calculus | sources/turaev94_ch2.md#II.3.2-primed-invariance@L420-L420 | Move invariance descends to the topological pair.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Line 412 also asserts preservation of W_L itself; the argument uses only the explicitly described change of m and signature and invariance of b₁. This stronger incidental assertion is not required.

NODE: II.3.7#annulus
KIND: step
TITLE: Evaluate the colored unknot in two surgery presentations
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.7-annulus@L615-L631
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.7-annulus@L615-L631
CONTRACT_ID: II.3.7#annulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each j.
SOURCE_CONCLUSION: The empty and Figure 3.8 presentations of the same colored untwisted annulus in S³ give dim(j) and (xd_0)⁻¹∑d_i v_i⁻¹v_j⁻¹S_ij.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#primed-invariance, I.2.7.3, II.1.6, I.2.7.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#primed-invariance | sources/turaev94_ch2.md#II.3.7-annulus@L615-L631 | The scalar may be evaluated on either presentation.
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.3.7-annulus@L621-L624 | The linked components evaluate to the monodromy trace.
EDGE: II.1.6 | sources/turaev94_ch2.md#II.3.7-annulus@L621-L624 | The framing factors in the displayed computation are inverse twists.
EDGE: I.2.7.2 | sources/turaev94_ch2.md#II.3.7-annulus@L615-L618 | Closing the straight j-strand gives its dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: OCR at line 621 drops negative signs in framing/twisting prose; the displayed weights and σ_−=1 identify the negative presentation.

NODE: II.3.2.3
KIND: lemma
TITLE: The auxiliary weights are proportional to quantum dimensions
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2.3@L424-L428
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2.3@L615-L636
CONTRACT_ID: II.3.2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each j.
SOURCE_CONCLUSION: d_j=d_0 dim(j).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.7#annulus, II.3.2.2#third, II.3.2#auxiliary-units
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.7#annulus | sources/turaev94_ch2.md#II.3.2.3@L627-L630 | Equate the two evaluations.
EDGE: II.3.2.2#third | sources/turaev94_ch2.md#II.3.2.3@L633-L633 | The inverse-twist sum equals x d_j.
EDGE: II.3.2#auxiliary-units | sources/turaev94_ch2.md#II.3.2.3@L633-L633 | Cancel x.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.2#anomaly-identities
KIND: lemma
TITLE: Rank-independent anomaly identities
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L442
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L442
CONTRACT_ID: II.3.2#anomaly-identities
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category, with auxiliary weights d solving (3.2.a) and x the primed zero-framed unknot.
SOURCE_QUANTIFIERS: For each modular family.
SOURCE_CONCLUSION: x=Δ=d_0 G for G=∑dim(i)², and d_0=Δ/G.
CONSTANT_SCOPE: G and Δ are fixed by the color family; the identities do not need an element squaring to G.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2.3, II.3.2.2#third, II.3.2#auxiliary-units, II.3.2#weights, II.1.6
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2.3 | sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L439 | Substitute d_i=d_0 dim(i) into each weighted sum.
EDGE: II.3.2.2#third | sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L433 | At zero the negative-twist sum equals xd_0.
EDGE: II.3.2#auxiliary-units | sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L442 | Cancel d_0 to identify x and Δ, and use units x,d_0 for the quotient.
EDGE: II.3.2#weights | sources/turaev94_ch2.md#II.3.2-anomaly-identities@L436-L439 | The second sum is x by definition.
EDGE: II.1.6 | sources/turaev94_ch2.md#II.3.2-anomaly-identities@L430-L439 | Identify the negative Gauss sum and the sum of squares.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ModularUnits
KIND: theorem
TITLE: Units of the anomaly, global dimension, and every existing rank
STATEMENT_SOURCE: sources/turaev94_ch2.md#ModularUnits@L126-L148
PROOF_SOURCE: sources/turaev94_ch2.md#ModularUnits@L430-L442
CONTRACT_ID: ModularUnits
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For every modular category; simultaneously for Δ and G, then for every D satisfying D²=G.
SOURCE_CONCLUSION: Δ and G are units, and every such rank D is a unit.
CONSTANT_SCOPE: Δ and G depend only on the modular category; there is no assertion that a rank exists. Any chosen square root is covered.
FROZEN_FILE: Frozen/ModularUnits.lean
FROZEN_DECL: Turaev94.ModularCategory.isUnit_anomaly_and_globalDimension
FROZEN_ANCHOR_ID: ModularUnits.v1
FROZEN_ABI_SHA256: ebc94c7124ca697b26fe26d3242063481648932f8f0747252f08f7623a394c92
DEPS: II.3.2#anomaly-identities, II.3.2#auxiliary-units, II.1.4#transport
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#anomaly-identities | sources/turaev94_ch2.md#ModularUnits@L430-L442 | Use x=Δ=d_0 G and D²=G.
EDGE: II.3.2#auxiliary-units | sources/turaev94_ch2.md#ModularUnits@L430-L442 | x and d_0 are units; infer G, then every square root, is a unit.
EDGE: II.1.4#transport | sources/turaev94_ch2.md#ModularUnits@L103-L103 | Transport the strict calculations to the general modular carrier.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.isUnit_anomaly_and_globalDimension
LEAN_NOTE: -
NOTE: -

NODE: SurgeryNormalization#sliced-formula
KIND: step
TITLE: Interpret the presentation formula on the sliced-diagram carrier
STATEMENT_SOURCE: sources/turaev94_ch2.md#SurgeryNormalization-sliced-formula@L242-L259
PROOF_SOURCE: sources/turaev94_ch2.md#SurgeryNormalization-sliced-formula@L242-L259
CONTRACT_ID: SurgeryNormalization#sliced-formula
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category, chosen rank D, and a sliced diagram presenting an integral-framed link and colored graph.
SOURCE_QUANTIFIERS: For all component counts m and every such diagram.
SOURCE_CONCLUSION: Read the diagrammatic coloring sum and signature in the source formula to obtain a single scalar per diagram.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.2.2#sum, II.2.1#signature, RibbonWordEvaluation
ROUTES: -
ROUTE_FOR: -
EDGE: II.2.2#sum | sources/turaev94_ch2.md#SurgeryNormalization-sliced-formula@L244-L250 | Use simple dimensions as coloring weights with the fixed graph.
EDGE: II.2.1#signature | sources/turaev94_ch2.md#SurgeryNormalization-sliced-formula@L256-L259 | Identify the exponent signature with that of the diagram.
EDGE: RibbonWordEvaluation | sources/turaev94_ch2.md#SurgeryNormalization-sliced-formula@L244-L247 | Evaluate the sliced colored graph for each summand.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.KirbyCalculus.SlicedSurgeryDiagram.kirbySum, Turaev94.KirbyCalculus.SlicedSurgeryDiagram.signature, Turaev94.Providers.SurgeryNormalization.result
LEAN_NOTE: -
NOTE: SOURCE_GAP: II.2.2–2.3 describe evaluations of geometric links and graphs, and the lecture identifies the linking-matrix signature (paper:601-605). They give no separate theorem transporting the signature, slicing and sum to every member of the frozen sliced carrier.

NODE: SurgeryNormalization
KIND: theorem
TITLE: Unique normalized evaluation on sliced surgery diagrams
STATEMENT_SOURCE: sources/turaev94_ch2.md#SurgeryNormalization@L242-L259
PROOF_SOURCE: sources/turaev94_ch2.md#SurgeryNormalization@L204-L214
CONTRACT_ID: SurgeryNormalization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category over K and a chosen rank D.
SOURCE_QUANTIFIERS: For every F and rank, there is exactly one K-valued function on all component counts and sliced surgery diagrams, admitting common unit lifts of D and Δ that work for every diagram.
SOURCE_CONCLUSION: On each diagram its value is Δ^σ D^(−σ−m−1) times its dimension-weighted Kirby sum.
CONSTANT_SCOPE: D comes from the given rank, Δ from F; both unit lifts are independent of m and of the diagram.
FROZEN_FILE: Frozen/SurgeryNormalization.lean
FROZEN_DECL: Turaev94.ModularCategory.exists_unique_surgery_evaluation
FROZEN_ANCHOR_ID: SurgeryNormalization.v1
FROZEN_ABI_SHA256: e14f04d41f4c23b4cfea7ec1087356f0f0c48e28192b9cdd30116304721a1cb1
DEPS: ModularUnits, SurgeryNormalization#sliced-formula
ROUTES: -
ROUTE_FOR: -
EDGE: ModularUnits | sources/turaev94_ch2.md#SurgeryNormalization@L204-L214 | Negative integral powers require unit lifts of the chosen rank and anomaly.
EDGE: SurgeryNormalization#sliced-formula | sources/turaev94_ch2.md#SurgeryNormalization@L242-L259 | The explicit right-hand side defines the function uniquely pointwise.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.exists_unique_surgery_evaluation
LEAN_NOTE: -
NOTE: -

NODE: II.3.2#comparison
KIND: lemma
TITLE: Comparison of the normalized and primed scalar
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.2-comparison@L444-L450
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.2-comparison@L444-L450
CONTRACT_ID: II.3.2#comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category with the finite color family and a chosen rank D.
SOURCE_QUANTIFIERS: For every surgery presentation of a pair (M,Ω).
SOURCE_CONCLUSION: τ′=Δ^b₁ D^(1−b₁) τ; the factor is an invertible invariant of M.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2.3, II.3.2#anomaly-identities, II.3.2#negative-index, ModularUnits
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2.3 | sources/turaev94_ch2.md#II.3.2-comparison@L444-L444 | Replace the weights by d_0 times the simple dimensions.
EDGE: II.3.2#anomaly-identities | sources/turaev94_ch2.md#II.3.2-comparison@L444-L444 | Use x=Δ and d_0=ΔD⁻².
EDGE: II.3.2#negative-index | sources/turaev94_ch2.md#II.3.2-comparison@L444-L447 | Substitute 2σ₋(L)=m−b₁(M)−σ(L) in the exponents of τ′ to obtain (3.2.k).
EDGE: ModularUnits | sources/turaev94_ch2.md#II.3.2-comparison@L444-L450 | All signed powers of the comparison factor are defined and cancellable.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.2.3.2
KIND: theorem
TITLE: Topological invariance of τ for a closed oriented graph pair
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.2.3.2@L256-L264
PROOF_SOURCE: sources/turaev94_ch2.md#II.2.3.2@L408-L450
CONTRACT_ID: II.2.3.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category with the finite color family and a chosen rank D.
SOURCE_QUANTIFIERS: For every pair consisting of a closed connected oriented M and a closed colored graph Ω represented by surgery.
SOURCE_CONCLUSION: The normalized value is independent of presentation up to orientation- and color-preserving homeomorphism.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2#comparison, II.3.2#primed-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2#comparison | sources/turaev94_ch2.md#II.2.3.2@L444-L450 | The primed invariant differs by an invertible factor depending only on M.
EDGE: II.3.2#primed-invariance | sources/turaev94_ch2.md#II.2.3.2@L450-L450 | Equal primed invariants for homeomorphic pairs imply equality of the normalized values.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: KirbyInvariance#projections
KIND: step
TITLE: Existence and compatibility of colored surgery projections
STATEMENT_SOURCE: sources/turaev94_ch2.md#KirbyInvariance-projections@L184-L186
PROOF_SOURCE: sources/turaev94_ch2.md#KirbyInvariance-projections@L242-L254
CONTRACT_ID: KirbyInvariance#projections
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A fixed geometric framed surgery link and disjoint colored graph.
SOURCE_QUANTIFIERS: For every m, pair P and simple coloring c, choose a compatible sliced projection; compare all such projections for the same unoriented data.
SOURCE_CONCLUSION: Projection exists on every colored pair, and changing projection, component enumeration or orientation leaves the weighted sum unchanged.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: RibbonGraphCompleteness, RibbonOperator, II.2.2#sum, II.2.3.1
ROUTES: -
ROUTE_FOR: -
EDGE: RibbonGraphCompleteness | sources/turaev94_ch2.md#KirbyInvariance-projections@L184-L186 | Present the colored graph by slices modulo diagram equivalence.
EDGE: RibbonOperator | sources/turaev94_ch2.md#KirbyInvariance-projections@L184-L186 | Its scalar is independent of projection.
EDGE: II.2.2#sum | sources/turaev94_ch2.md#KirbyInvariance-projections@L186-L198 | Reindex component labelings.
EDGE: II.2.3.1 | sources/turaev94_ch2.md#KirbyInvariance-projections@L252-L254 | Orientation changes leave the weighted sum unchanged.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Turaev invokes Euclidean representatives and planar diagrams. The identification with the exact smooth sliced projection type, including the preserved labeled graph, requires a carrier comparison not supplied in II.

NODE: KirbyInvariance
KIND: theorem
TITLE: Normalized surgery invariant of geometric presentations
STATEMENT_SOURCE: sources/turaev94_ch2.md#KirbyInvariance@L252-L264
PROOF_SOURCE: sources/turaev94_ch2.md#KirbyInvariance@L408-L450
CONTRACT_ID: KirbyInvariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with a chosen rank; presentations consist of an integral-framed surgery link and a disjoint closed colored ribbon graph.
SOURCE_QUANTIFIERS: For every F and D, common lifts of D,Δ; every coloring has a projection; for any two presentations of the same unoriented data compare all projection families; there exists exactly one τ on all geometric pairs with the formula and both invariances.
SOURCE_CONCLUSION: The coloring sum is independent of unoriented presentation data. τ equals the signed normalized sum for every projection family and agrees on equal unoriented presentations and on Kirby-equivalent pairs.
CONSTANT_SCOPE: The unit lifts are fixed before the geometry; τ depends on the chosen F and rank. The output is on presentations, without quantification over a fourth-dimensional smooth inverse theorem.
FROZEN_FILE: Frozen/KirbyInvariance.lean
FROZEN_DECL: Turaev94.ModularCategory.exists_unique_kirby_invariant
FROZEN_ANCHOR_ID: KirbyInvariance.v1
FROZEN_ABI_SHA256: 1177b94f80f6dba14ec4dd33ccadaf55170fa6a1d6bf63c6d4dfce73cc688ce5
DEPS: KirbyInvariance#projections, II.2.3.2, SurgeryNormalization, II.3.1#moves, Lecture.6#normalized-moves
ROUTES: -
ROUTE_FOR: -
EDGE: KirbyInvariance#projections | sources/turaev94_ch2.md#KirbyInvariance@L242-L259 | Choose projection families and use independence to define the scalar on every pair; universal formula gives pointwise uniqueness.
EDGE: II.2.3.2 | sources/turaev94_ch2.md#KirbyInvariance@L444-L450 | The generalized invariant is constant when the surgery pairs are related by the stated moves.
EDGE: SurgeryNormalization | sources/turaev94_ch2.md#KirbyInvariance@L256-L259 | Apply the common normalized evaluation to each projected presentation.
EDGE: II.3.1#moves | sources/turaev94_ch2.md#KirbyInvariance@L338-L340 | The generalized moves preserve the colored surgery pair up to homeomorphism.
EDGE: Lecture.6#normalized-moves | sources/paper_v2.tex#KirbyInvariance@L615-L622 | Apply the normalized move equality along the supplied chain of geometric slides and split stabilizations, with the disjoint colored graph carried at each step.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.3.8#S-square
KIND: lemma
TITLE: The square of S gives global dimension times charge conjugation
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.8-S-square@L638-L644
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.8-S-square@L638-L644
CONTRACT_ID: II.3.8#S-square
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For every j,r.
SOURCE_CONCLUSION: ∑ S_ji S_ir=G δ_(r,j*); equivalently S²=GJ, with G=∑dim(i)².
CONSTANT_SCOPE: No rank choice is necessary for this expression; a chosen rank has square G.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.2.2#second, II.3.2.3, II.3.2#anomaly-identities
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.2.2#second | sources/turaev94_ch2.md#II.3.8-S-square@L638-L638 | Start from the weighted double-S contraction.
EDGE: II.3.2.3 | sources/turaev94_ch2.md#II.3.8-S-square@L638-L638 | Cancel the dimension weight using proportionality of d_i.
EDGE: II.3.2#anomaly-identities | sources/turaev94_ch2.md#II.3.8-S-square@L638-L638 | Replace x/d_0 by G.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.hopfLinkMatrix_sq
LEAN_NOTE: -
NOTE: -

NODE: II.3.8.1
KIND: corollary
TITLE: Twist-weighted Hopf-matrix contraction
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.8.1@L652-L656
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.8.1@L664-L679
CONTRACT_ID: II.3.8.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category with the finite color family and a chosen rank D.
SOURCE_QUANTIFIERS: For every j,r.
SOURCE_CONCLUSION: ΔD⁻²∑v_iS_ji S_ir=v_j⁻¹v_r⁻¹ S_(j,r*).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.2.3.2, II.3.1#moves, II.1.5#encircling, II.1.4#unit-dimension, I.2.7.3, I.2.8.1, II.1.6
ROUTES: -
ROUTE_FOR: -
EDGE: II.2.3.2 | sources/turaev94_ch2.md#II.3.8.1@L664-L679 | Evaluate τ for the same pair in two presentations related by a positive move.
EDGE: II.3.1#moves | sources/turaev94_ch2.md#II.3.8.1@L670-L670 | Figure 3.9 is reduced by a positive move along its unique surgery circle.
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.3.8.1@L670-L676 | Evaluate the graph with two linked strands by their scalar actions.
EDGE: II.1.4#unit-dimension | sources/turaev94_ch2.md#II.3.8.1@L670-L676 | Modular colors meet the unit-dimension hypothesis of the scalar actions.
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.3.8.1@L664-L667 | The empty presentation gives D⁻¹ S_(j,r*).
EDGE: I.2.8.1 | sources/turaev94_ch2.md#II.3.8.1@L670-L670 | Reverse the indicated orientation and dualize the color.
EDGE: II.1.6 | sources/turaev94_ch2.md#II.3.8.1@L670-L676 | The twists contribute v_i v_j v_r and the normalization uses Δ,D.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.hopfLinkMatrix_twist_mul, Turaev94.ModularCategory.framedUnknotSum_mul_anomaly, Turaev94.Providers.ModularGroup.result
LEAN_NOTE: -
NOTE: -

NODE: II.3.9#relators
KIND: lemma
TITLE: The fourth power and projective cubic relation
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.9-relators@L681-L698
PROOF_SOURCE: sources/turaev94_ch2.md#II.3.9-relators@L683-L698
CONTRACT_ID: II.3.9#relators
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict modular category with the finite color family and a chosen rank D.
SOURCE_QUANTIFIERS: For the matrices s′=D⁻¹S and t′=T⁻¹ where T=diag(v_i).
SOURCE_CONCLUSION: Both are invertible; s′⁴=1 and (t′ s′)³=(ΔD⁻¹)s′².
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.3.8#S-square, II.3.8.1, II.3.3#duality, II.1.4#degenerate-scalars, ModularUnits, II.1.4, II.1.6
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.8#S-square | sources/turaev94_ch2.md#II.3.9-relators@L683-L698 | Replace S² by D²J.
EDGE: II.3.8.1 | sources/turaev94_ch2.md#II.3.9-relators@L683-L698 | Convert T⁻¹SJT⁻¹ to ΔD⁻²STS.
EDGE: II.3.3#duality | sources/turaev94_ch2.md#II.3.9-relators@L683-L683 | The two duality identities imply SJ=JS and TJ=JT.
EDGE: II.1.4#degenerate-scalars | sources/turaev94_ch2.md#II.3.9-relators@L683-L691 | The charge-conjugation matrix squares to the identity. Use nontrivial-ring separation when required, with scalar collapse for the trivial ring.
EDGE: ModularUnits | sources/turaev94_ch2.md#II.3.9-relators@L691-L698 | The anomaly and rank give invertible scalar factors.
EDGE: II.1.4 | sources/turaev94_ch2.md#II.3.9-relators@L681-L691 | S is invertible by nondegeneracy.
EDGE: II.1.6 | sources/turaev94_ch2.md#II.3.9-relators@L683-L691 | Each diagonal entry of T is a unit.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.Providers.ModularGroup.result
LEAN_NOTE: -
NOTE: -

NODE: II.3.9#SL-presentation
KIND: external
TITLE: Standard two-generator presentation of SL(2,ℤ)
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.3.9-SL-presentation@L685-L691
PROOF_SOURCE: -
CONTRACT_ID: II.3.9#SL-presentation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The integer matrices s=[[0,−1],[1,0]] and t=[[1,1],[0,1]].
SOURCE_QUANTIFIERS: For the group SL(2,ℤ).
SOURCE_CONCLUSION: s,t generate and s⁴=1, (ts)³=s² give defining relations.
CONSTANT_SCOPE: The integer generators and their multiplication order are fixed.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularPresentation.existsUnique_hom
LEAN_NOTE: -
NOTE: The presentation is invoked as known without an external bibliographic attribution in this passage.

NODE: ModularGroup
KIND: theorem
TITLE: Projective modular-group action with specified generator lifts
STATEMENT_SOURCE: sources/turaev94_ch2.md#ModularGroup@L681-L701
PROOF_SOURCE: sources/turaev94_ch2.md#ModularGroup@L683-L701
CONTRACT_ID: ModularGroup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite family over K and a chosen rank D.
SOURCE_QUANTIFIERS: For each family and rank there are common unit lifts D,Δ and two invertible matrices; with the prescribed matrices there is exactly one projective homomorphism on SL(2,ℤ) carrying the two generators to their classes.
SOURCE_CONCLUSION: S²=D²J and ΔD⁻²STS=T⁻¹SJT⁻¹; s′=D⁻¹S, t′=T⁻¹ satisfy s′⁴=1 and (t′s′)³=ΔD⁻¹s′². Their classes give the stated action.
CONSTANT_SCOPE: The construction fixes the specified D and the anomaly of F before choosing generator lifts; their matrix values determine them.
FROZEN_FILE: Frozen/ModularGroup.lean
FROZEN_DECL: Turaev94.ModularCategory.exists_projective_representation
FROZEN_ANCHOR_ID: ModularGroup.v1
FROZEN_ABI_SHA256: af4d9a0ec6be23d5469a70a5cc19d3fb2684ae6742cec3ea33d99c9318350b64
DEPS: II.3.8#S-square, II.3.8.1, II.3.9#relators, II.3.9#SL-presentation, ModularUnits
ROUTES: -
ROUTE_FOR: -
EDGE: II.3.8#S-square | sources/turaev94_ch2.md#ModularGroup@L683-L683 | This supplies the displayed square identity.
EDGE: II.3.8.1 | sources/turaev94_ch2.md#ModularGroup@L683-L683 | This is the second equality in matrix notation.
EDGE: II.3.9#relators | sources/turaev94_ch2.md#ModularGroup@L691-L701 | The unit scalar in the cubic relation vanishes in PGL.
EDGE: II.3.9#SL-presentation | sources/turaev94_ch2.md#ModularGroup@L685-L691 | The generator presentation gives existence and uniqueness of the homomorphism.
EDGE: ModularUnits | sources/turaev94_ch2.md#ModularGroup@L691-L701 | The witnesses for D and Δ are units.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.exists_projective_representation
LEAN_NOTE: -
NOTE: -

NODE: II.4.1
KIND: definition
TITLE: Semisimple ribbon Ab-category with possibly infinite simple family
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.1@L726-L736
PROOF_SOURCE: -
CONTRACT_ID: II.4.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ribbon Ab-category and a family of simple objects.
SOURCE_QUANTIFIERS: There exists a unit representative; each dual has a representative; each object is finitely dominated; all distinct family labels have zero Hom.
SOURCE_CONCLUSION: These axioms define semisimplicity, without a finite-index or invertible-S requirement.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.1, II.1.2, II.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.1 | sources/turaev94_ch2.md#II.4.1@L726-L726 | Use the ribbon Ab-category convention.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.4.1@L726-L726 | The family consists of simple objects.
EDGE: II.1.3 | sources/turaev94_ch2.md#II.4.1@L726-L726 | Domination is finite on each object.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.1#modular
KIND: lemma
TITLE: Modular categories satisfy the semisimple axioms
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.1-modular@L730-L730
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.1-modular@L730-L730
CONTRACT_ID: II.4.1#modular
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For every modular category.
SOURCE_CONCLUSION: Its simple-color family, the same objects, dimensions and matrix S form a semisimple category.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4, II.1.5, II.4.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.4 | sources/turaev94_ch2.md#II.4.1-modular@L730-L730 | The normalization, duality and domination axioms are inherited.
EDGE: II.1.5 | sources/turaev94_ch2.md#II.4.1-modular@L730-L730 | Supply the Schur axiom.
EDGE: II.4.1 | sources/turaev94_ch2.md#II.4.1-modular@L730-L730 | These are exactly the four semisimple requirements.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.toSemisimpleCategory
LEAN_NOTE: -
NOTE: -

NODE: II.4.2.1#retract
KIND: step
TITLE: Finite free model for morphisms out of a simple color
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.2.1-retract@L744-L752
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.2.1-retract@L744-L754
CONTRACT_ID: II.4.2.1#retract
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For every W and finite domination of W, and each i.
SOURCE_CONCLUSION: Embedding h↦(g_rh)_r with left inverse (h_r)↦∑f_r h_r exhibits Hom(V_i,W) as a summand of the finite free module with basis the r with i(r)=i; away from these indices the Hom space vanishes.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.1, II.1.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.1 | sources/turaev94_ch2.md#II.4.2.1-retract@L744-L754 | Domination gives the splitting and Schur orthogonality kills the other summands.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.4.2.1-retract@L746-L754 | An endomorphism of a matching simple color is a scalar.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.2.1
KIND: lemma
TITLE: Finite projectivity of Hom and finite support in the color family
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.2.1@L738-L742
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.2.1@L744-L760
CONTRACT_ID: II.4.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For all V,W, and for each fixed W as i ranges over I.
SOURCE_CONCLUSION: Hom(V,W) is finitely generated projective over K, and only finitely many i have nonzero Hom(V_i,W).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.2.1#retract, I.1.8.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.1#retract | sources/turaev94_ch2.md#II.4.2.1@L752-L754 | Get finite support and finite projectivity when the source object is the tensor unit.
EDGE: I.1.8.1 | sources/turaev94_ch2.md#II.4.2.1@L754-L760 | Identify the general Hom(V,W) with Hom(1,W⊗V*).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.2.3#unit-case
KIND: step
TITLE: Perfect trace pairing with unit source
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.2.3-unit-case@L814-L829
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.2.3-unit-case@L814-L829
CONTRACT_ID: II.4.2.3#unit-case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For each W.
SOURCE_CONCLUSION: For Hom(1,W) the trace-pairing adjoint is an isomorphism. The unit-index summands detect x and an inverse sends z to ∑_(i(r)=0)z(g_r)f_r.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.1, I.1.5.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.1 | sources/turaev94_ch2.md#II.4.2.3-unit-case@L814-L820 | Expand the identity using domination and kill other colors by Schur.
EDGE: I.1.5.1 | sources/turaev94_ch2.md#II.4.2.3-unit-case@L820-L829 | The trace of an endomorphism of the tensor unit is its scalar.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.exists_unit_pairing
LEAN_NOTE: -
NOTE: -

NODE: II.4.2.3
KIND: lemma
TITLE: Perfect trace pairing on arbitrary Hom modules
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.2.3@L808-L810
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.2.3@L812-L838
CONTRACT_ID: II.4.2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For each V,W and for both adjoints of the K-bilinear pairing.
SOURCE_CONCLUSION: (x,y)↦tr(yx) identifies either Hom module with the K-linear dual of the opposite Hom module.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.2.3#unit-case, I.1.8.1, I.2.9.3, I.2.7.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.3#unit-case | sources/turaev94_ch2.md#II.4.2.3@L832-L838 | Transport the already proved unit case and exchange V,W.
EDGE: I.1.8.1 | sources/turaev94_ch2.md#II.4.2.3@L832-L838 | Bend the input to obtain α.
EDGE: I.2.9.3 | sources/turaev94_ch2.md#II.4.2.3@L832-L838 | The opposite adjunction produces β.
EDGE: I.2.7.2 | sources/turaev94_ch2.md#II.4.2.3@L838-L838 | Use the geometric closure interpretation of the trace when comparing yx and β(y)α(x).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.tracePairingEquiv, Turaev94.SemisimpleCategory.tracePairingEquiv_apply, Turaev94.TuraevColors.scalarTrace_comp_comm
LEAN_NOTE: -
NOTE: -

NODE: II.4.2.4
KIND: lemma
TITLE: Unit dimension of every simple object in a semisimple category
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.2.4@L840-L840
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.2.4@L842-L842
CONTRACT_ID: II.4.2.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For every simple object V, including the distinguished colors.
SOURCE_CONCLUSION: dim(V) is a unit of K.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.2.3, II.1.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.3 | sources/turaev94_ch2.md#II.4.2.4@L842-L842 | The trace pairing on End(V) is perfect.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.4.2.4@L842-L842 | With generator id, its one-by-one matrix is [dim(V)].
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.isUnit_scalarTrace_id_of_schur, Turaev94.SemisimpleCategory.isUnit_colorDim
LEAN_NOTE: -
NOTE: -

NODE: II.4.3#dimension-vector
KIND: definition
TITLE: Finite-support K-valued simple multiplicities
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.3-dimension-vector@L844-L854
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.3-dimension-vector@L844-L854
CONTRACT_ID: II.4.3#dimension-vector
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For every W and every i.
SOURCE_CONCLUSION: Dim_i(W)=Dim_K Hom(V_i,W)=Dim_K Hom(W,V_i), with only finitely many nonzero coefficients.
CONSTANT_SCOPE: Dim denotes projective-module trace of the identity in K. The index set can be infinite and the K-valued dimension can vanish on a nonzero module.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.2.1, II.4.2.3, I.1.7.1, I.2.8.2
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.1 | sources/turaev94_ch2.md#II.4.3-dimension-vector@L846-L854 | The Hom modules are finite projective with finite color support.
EDGE: II.4.2.3 | sources/turaev94_ch2.md#II.4.3-dimension-vector@L846-L851 | Perfect pairing identifies opposite Hom with its dual.
EDGE: I.1.7.1 | sources/turaev94_ch2.md#II.4.3-dimension-vector@L844-L844 | Use the projective-module categorical dimension, a scalar in K.
EDGE: I.2.8.2 | sources/turaev94_ch2.md#II.4.3-dimension-vector@L844-L846 | A projective module and its dual have equal dimension.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.dimensionVector_apply, Turaev94.SemisimpleCategory.finite_support_colorMultiplicity, Turaev94.SemisimpleCategory.schurPairingEquiv, Turaev94/ModularCategories/ModularProofs/Fusion.lean:27 (moduleDim_congr), Turaev94/ModularCategories/ModularProofs/Fusion.lean:33 (moduleDim_dual)
LEAN_NOTE: -
NOTE: -

NODE: II.4.3.1
KIND: lemma
TITLE: Trace on finite free modules
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.3.1@L860-L862
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.3.1@L864-L864
CONTRACT_ID: II.4.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring; categorical trace in its projective-module category.
SOURCE_QUANTIFIERS: For all n≥0 and K-linear f:Kⁿ→Kⁿ.
SOURCE_CONCLUSION: Tr(f) is the sum of matrix diagonal entries and Dim(Kⁿ)=n·1_K.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.7.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.7.1 | sources/turaev94_ch2.md#II.4.3.1@L864-L864 | Evaluation and coevaluation on a finite free basis give the usual trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.4#coefficients
KIND: step
TITLE: Extract color multiplicities by tracing a split idempotent
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.4-coefficients@L878-L894
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.4-coefficients@L886-L894
CONTRACT_ID: II.4.4#coefficients
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For every V, finite decomposition id_V=∑f_rg_r and every k; let g_rf_r=z_r id.
SOURCE_CONCLUSION: Dim_k(V)=∑_(i(r)=k)z_r.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.2.1#retract, II.4.3#dimension-vector, I.1.5.1, II.4.3.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.1#retract | sources/turaev94_ch2.md#II.4.4-coefficients@L886-L886 | Use the split finite free model H_k.
EDGE: II.4.3#dimension-vector | sources/turaev94_ch2.md#II.4.4-coefficients@L891-L891 | Take the projective dimension of Hom(V_k,V).
EDGE: I.1.5.1 | sources/turaev94_ch2.md#II.4.4-coefficients@L891-L891 | Cycle the trace from βα to αβ.
EDGE: II.4.3.1 | sources/turaev94_ch2.md#II.4.4-coefficients@L894-L894 | Compute diagonal entries on the finite free model.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.colorMultiplicity_eq_sum_filter
LEAN_NOTE: -
NOTE: -

NODE: II.4.4#sliding
KIND: step
TITLE: Slide coupons along an annulus after inserting the decomposed identity
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.4-sliding@L896-L899
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.4-sliding@L896-L899
CONTRACT_ID: II.4.4#sliding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict semisimple ribbon category, a colored closed graph with distinguished V-annulus and a finite domination decomposition.
SOURCE_QUANTIFIERS: For each term f_rg_r of id_V, setting g_rf_r=z_r id.
SOURCE_CONCLUSION: Insert and slide the two coupons; the reordered pair yields z_r times the graph with that annulus recolored by V_i(r).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: RibbonOperator, II.1.1, II.1.2
ROUTES: -
ROUTE_FOR: -
EDGE: RibbonOperator | sources/turaev94_ch2.md#II.4.4-sliding@L896-L896 | The ribbon functor preserves the insertion, isotopy and composition of coupons.
EDGE: II.1.1 | sources/turaev94_ch2.md#II.4.4-sliding@L896-L896 | The evaluated diagram is linear in the moving coupon.
EDGE: II.1.2 | sources/turaev94_ch2.md#II.4.4-sliding@L896-L896 | The composed endomorphism of the simple color acts by its scalar.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.4
KIND: lemma
TITLE: Recoloring an annulus by finitely supported simple multiplicities
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.4@L866-L872
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.4@L878-L899
CONTRACT_ID: II.4.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict semisimple category with a closed colored graph in S³ and distinguished annulus colored by V.
SOURCE_QUANTIFIERS: For all such graphs, sum over k in its possibly infinite color family.
SOURCE_CONCLUSION: F(Ω)=∑ Dim_k(V) F(Ω^k), with finite support.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.4.4#coefficients, II.4.4#sliding, II.4.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.4#coefficients | sources/turaev94_ch2.md#II.4.4@L896-L899 | Regroup z_r by color to obtain the projective multiplicity.
EDGE: II.4.4#sliding | sources/turaev94_ch2.md#II.4.4@L896-L899 | Each finite domination summand has the claimed recolored graph evaluation.
EDGE: II.4.2.1 | sources/turaev94_ch2.md#II.4.4@L872-L872 | The formal sum has finite support.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: II.4.5#three-link
KIND: step
TITLE: Two evaluations of the three-component link of Figure 4.1
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.5-three-link@L952-L955
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.5-three-link@L952-L955
CONTRACT_ID: II.4.5#three-link
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A strict semisimple category with finite-support simple multiplicities.
SOURCE_QUANTIFIERS: For each i,j,r.
SOURCE_CONCLUSION: Evaluate two meridians about the simple r-color, obtaining S_ir S_jr/dim(r); merging their colors converts the same value into ∑ h_k^ij S_kr.
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.5#encircling, II.4.2.4, I.2.7.2, I.2.8.3, II.4.4, I.2.7.3
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.5#encircling | sources/turaev94_ch2.md#II.4.5-three-link@L952-L952 | The closed product of the two encircling scalars has trace equal to their product times dim(r).
EDGE: II.4.2.4 | sources/turaev94_ch2.md#II.4.5-three-link@L950-L952 | Simple color dimensions are units already under semisimplicity.
EDGE: I.2.7.2 | sources/turaev94_ch2.md#II.4.5-three-link@L952-L952 | Trace closes the two scalar endomorphisms.
EDGE: I.2.8.3 | sources/turaev94_ch2.md#II.4.5-three-link@L952-L952 | Cable the V_i⊗V_j annulus into its two factors.
EDGE: II.4.4 | sources/turaev94_ch2.md#II.4.5-three-link@L952-L955 | Expand that tensor color into its finitely many simple coefficients.
EDGE: I.2.7.3 | sources/turaev94_ch2.md#II.4.5-three-link@L952-L955 | The resulting two-component values are S_kr.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.sum_dimensionVector_hopfLinkMatrix, Turaev94.TuraevColors.scalarTrace_monodromy_tensor, Turaev94.Providers.ModularSemisimpleVerlinde.result
LEAN_NOTE: -
NOTE: Figure 4.1 is named but its image does not occur before the end of the pinned file. The computations and applications are explicitly printed.

NODE: ModularSemisimpleVerlinde
KIND: theorem
TITLE: Semisimple Verlinde–Moore–Seiberg identity
STATEMENT_SOURCE: sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L944-L950
PROOF_SOURCE: sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L952-L958
CONTRACT_ID: ModularSemisimpleVerlinde
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semisimple ribbon Ab-category over its ground ring K with simple family, unit color, dual colors, domination and Schur orthogonality.
SOURCE_QUANTIFIERS: For every semisimple family there is a common family of unit lifts of dim(r) for every r; then for all i,j,r.
SOURCE_CONCLUSION: ∑_k Dim_k(V_i⊗V_j) S_kr = dim(r)⁻¹ S_ir S_jr as a finitely supported sum in K.
CONSTANT_SCOPE: The unit family is fixed independently of i,j,r. No rank, global dimension inverse, finite I or S inverse is required.
FROZEN_FILE: Frozen/ModularSemisimpleVerlinde.lean
FROZEN_DECL: Turaev94.SemisimpleCategory.verlinde_moore_seiberg
FROZEN_ANCHOR_ID: ModularSemisimpleVerlinde.v1
FROZEN_ABI_SHA256: 6477dcccf56cca109b4a2e3f8b06bb1f76af7c0ce84a9e99d0c328a8a5d424c3
DEPS: II.4.2.4, II.4.3#dimension-vector, II.4.5#three-link, II.1.4#transport
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.2.4 | sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L950-L950 | Lift all simple dimensions to units before taking inverses.
EDGE: II.4.3#dimension-vector | sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L902-L916 | The coefficients are dimensions of finite projective Hom modules and have finite support.
EDGE: II.4.5#three-link | sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L952-L958 | Equate the two computed link evaluations.
EDGE: II.1.4#transport | sources/turaev94_ch2.md#ModularSemisimpleVerlinde@L944-L952 | Transfer the explicit strict semisimple theorem to the general monoidal carrier.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.SemisimpleCategory.verlinde_moore_seiberg
LEAN_NOTE: -
NOTE: -

NODE: ModularVerlinde
KIND: theorem
TITLE: Modular multiplicity formula
STATEMENT_SOURCE: sources/turaev94_ch2.md#ModularVerlinde@L960-L964
PROOF_SOURCE: sources/turaev94_ch2.md#ModularVerlinde@L960-L964
CONTRACT_ID: ModularVerlinde
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For every F there are common unit lifts of G and the simple dimensions, then for every i,j,k the multiplicity Hom module is finite projective and has the stated dimension.
SOURCE_CONCLUSION: Dim_K Hom(V_k,V_i⊗V_j)=G⁻¹∑_r dim(r)⁻¹ S_ir S_jr S_(k*,r).
CONSTANT_SCOPE: G is the sum of squares and needs no chosen rank; D⁻² in the text means its inverse here. The same witnesses apply to all triples.
FROZEN_FILE: Frozen/ModularVerlinde.lean
FROZEN_DECL: Turaev94.ModularCategory.verlinde
FROZEN_ANCHOR_ID: ModularVerlinde.v1
FROZEN_ABI_SHA256: 52706e78bb9c7de131a59bc180b4f666d37584f77e16b53499434579c39719db
DEPS: II.4.5.2#multiplicity-identity, ModularUnits, II.4.2.4, II.4.1#modular, II.4.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.4.5.2#multiplicity-identity | sources/turaev94_ch2.md#ModularVerlinde@L960-L964 | The scalar equality is asserted in the final display. Its derivation is missing from the supplied text.
EDGE: ModularUnits | sources/turaev94_ch2.md#ModularVerlinde@L960-L964 | Give the asserted unit witness for G.
EDGE: II.4.2.4 | sources/turaev94_ch2.md#ModularVerlinde@L950-L964 | The simple dimensions in the denominator have unit lifts.
EDGE: II.4.1#modular | sources/turaev94_ch2.md#ModularVerlinde@L960-L960 | Discharge the semisimple premise for the module and simple-color lemmas.
EDGE: II.4.2.1 | sources/turaev94_ch2.md#ModularVerlinde@L902-L905 | Finite projectivity holds for M=Hom(V_k,V_i⊗V_j).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.verlinde
LEAN_NOTE: -
NOTE: The local text supplies the statement up to its closing display delimiter, with no proof paragraph.

NODE: II.1.4#degenerate-scalars
KIND: step
TITLE: Zero-ring boundary of deductions using dual-index separation
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.1.4-degenerate-scalars@L99-L103
PROOF_SOURCE: sources/turaev94_ch2.md#II.1.4-degenerate-scalars@L99-L103
CONTRACT_ID: II.1.4#degenerate-scalars
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular family over an arbitrary commutative ground ring, with indexed color data as in the frozen outputs.
SOURCE_QUANTIFIERS: For each application of a scalar or matrix identity involving the dual labels, including a possibly trivial K.
SOURCE_CONCLUSION: Use the derived index properties in the nontrivial case; in a zero ring the scalar and matrix equalities are automatic. Any index-level involution needed for reindexing must be specified or bypassed in that case.
CONSTANT_SCOPE: This separates the case 0=1 without imposing Nontrivial K on the exported results.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4#dual-index
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.4#dual-index | sources/turaev94_ch2.md#II.1.4-degenerate-scalars@L101-L101 | The printed argument for separating S rows gives the nontrivial-ring branch.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.dual_dual, Turaev94.ModularCategory.dualityMatrix_sq, Turaev94.Providers.ModularVerlinde.result
LEAN_NOTE: -
NOTE: SOURCE_GAP: the first-edition text moves from invertibility to distinct rows without discussing a trivial ground ring. It does not supply the vacuous scalar-equality reduction. This bridge preserves the existing scope of the frozen exports and does not infer an index bijection over the zero ring.

NODE: II.4.5.2#multiplicity-identity
KIND: step
TITLE: Derivation of the modular multiplicity identity (4.5.e)
STATEMENT_SOURCE: sources/turaev94_ch2.md#II.4.5.2-multiplicity-identity@L960-L964
PROOF_SOURCE: sources/turaev94_ch2.md#II.4.5.2-multiplicity-identity@L960-L964
CONTRACT_ID: II.4.5.2#multiplicity-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A modular category with finite simple-color family, unit color, dual colors, domination and invertible S over its ground ring K.
SOURCE_QUANTIFIERS: For each i,j,k.
SOURCE_CONCLUSION: The trace dimension of Hom(V_k,V_i⊗V_j) equals the weighted three-entry S sum in (4.5.e).
CONSTANT_SCOPE: All scalars belong to the ground ring K.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularCategory.fusionMatrix_mul_hopfLinkMatrix_apply, Turaev94.ModularCategory.hopfLinkMatrix_sq, Turaev94.Providers.ModularVerlinde.result
LEAN_NOTE: -
NOTE: SOURCE_GAP: The pinned Chapter II ends at the closing delimiter of (4.5.e). No proof or citation for this equality follows. A reviewer can compare the semisimple transform (4.5.d) and the orthogonality relation (3.8.a), but the extract does not establish which results the author uses at this step.

## Hopf algebras and purification

NODE: XI.1.1
KIND: definition
TITLE: Hopf algebra axioms
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.1@L11-L27
PROOF_SOURCE: -
CONTRACT_ID: XI.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a unital algebra; Δ and ε unital multiplicative K-linear maps, s K-linear
SOURCE_QUANTIFIERS: For each (A,Δ,ε,s)
SOURCE_CONCLUSION: Δ is coassociative and counital; both antipode contractions equal ηε.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The prose at 27 identifies the intended labels (a) coassociativity, (b) antipode, (c) counit despite displaced OCR tags.

NODE: XI.1.1#anti
KIND: external
TITLE: Antipode reverses multiplication
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.1-anti@L29-L35
PROOF_SOURCE: -
CONTRACT_ID: XI.1.1#anti
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra
SOURCE_QUANTIFIERS: For all a,b∈A
SOURCE_CONCLUSION: s(ab)=s(b)s(a) and s(1)=1.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: [Ab], [Sw] as cited in XI.1.1. Only antimultiplicativity and preservation of 1 are used here; the printed antiautomorphism wording must not supply bijectivity for a general Hopf algebra.

NODE: XI.1.3
KIND: definition
TITLE: Finite projective representations and their monoidal product
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.3@L51-L63
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.3@L53-L61
CONTRACT_ID: XI.1.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra
SOURCE_QUANTIFIERS: For each pair V,W of finite-type projective K-modules with left A-action
SOURCE_CONCLUSION: Morphisms are A-linear maps. The tensor action comes from Δ and the unit K from ε, with ordinary associators, unitors and additive morphism groups.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.1 | sources/turaev94_ch11.md#XI.1.3@L53-L61 | Coassociativity and the counit identities make the usual comparison maps A-linear.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.intertwinerEquiv, Turaev94.FiniteProjectiveRep.tensor, Turaev94.FiniteProjectiveRep.trivial, Turaev94.FiniteProjectiveRep.inducingData
LEAN_NOTE: -
NOTE: -

NODE: XI.1.3#canonical
KIND: definition
TITLE: Canonical finite-projective tensor and its transfer identity
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.3-canonical@L65-L89
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.3-canonical@L71-L89
CONTRACT_ID: XI.1.3#canonical
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V finite projective over K
SOURCE_QUANTIFIERS: For each V, choose any finite expansion δ=Σgᵢ⊗gⁱ; for each x∈V, y∈V*, f∈End_K(V)
SOURCE_CONCLUSION: δ represents the identity: y(x)=Σy(gᵢ)gⁱ(x). In particular (id⊗f*)δ=(f⊗id)δ.
CONSTANT_SCOPE: Expansion need not be a basis; δ is independent of the expansion.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.kernelEquiv_coevaluationTensor, Turaev94.FiniteProjectiveRep.sum_dual_apply_smul, dualTensorHom_comp_lTensor, dualTensorHom_comp_rTensor_dualMap
LEAN_NOTE: Under the tensor-to-endomorphism equivalence the two transfers act by postcomposition and precomposition on the identity.
NOTE: -

NODE: XI.1.3#dual-action
KIND: step
TITLE: Antipode action on the linear dual
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.3-dual-action@L63-L63
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.3-dual-action@L63-L63
CONTRACT_ID: XI.1.3#dual-action
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra; V finite projective over K with left A-action
SOURCE_QUANTIFIERS: For each V and all a∈A, φ∈V*, x∈V
SOURCE_CONCLUSION: (aφ)(x)=φ(s(a)x) gives a left action on Hom_K(V,K).
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.1#anti
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.1#anti | sources/turaev94_ch11.md#XI.1.3-dual-action@L63-L63 | Reversing the order reverses the contravariance of dualization.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.dual, TauCeti.BialgebraModule.dualEquiv_smul_apply
LEAN_NOTE: -
NOTE: -

NODE: XI.1.3.1#evaluation
KIND: step
TITLE: Evaluation and coevaluation are equivariant
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.3.1-evaluation@L93-L95
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.3.1-evaluation@L95-L103
CONTRACT_ID: XI.1.3.1#evaluation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra; V a finite projective representation
SOURCE_QUANTIFIERS: For each V, then each a∈A
SOURCE_CONCLUSION: Evaluation and coevaluation are A-linear; in particular aδ=ε(a)δ.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.1, XI.1.3#canonical, XI.1.3#dual-action
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.1 | sources/turaev94_ch11.md#XI.1.3.1-evaluation@L95-L103 | Opposite antipode contractions establish invariance of evaluation and of δ.
EDGE: XI.1.3#canonical | sources/turaev94_ch11.md#XI.1.3.1-evaluation@L97-L103 | Transfer of a dual factor across δ turns its action into multiplication by Σaⱼs(bⱼ).
EDGE: XI.1.3#dual-action | sources/turaev94_ch11.md#XI.1.3.1-evaluation@L95-L100 | Expands the dual action by the antipode.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: TauCeti.BialgebraModule.dualEval, Turaev94.FiniteProjectiveRep.smul_coevaluationTensor, Turaev94.FiniteProjectiveRep.coevaluationMap
LEAN_NOTE: -
NOTE: -

NODE: XI.1.3.1
KIND: lemma
TITLE: Monoidal additive representation category with duality
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.3.1@L91-L91
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.3.1@L93-L103
CONTRACT_ID: XI.1.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra
SOURCE_QUANTIFIERS: For every A and each finite projective representation V
SOURCE_CONCLUSION: Rep(A) has dual V*=Hom_K(V,K), evaluation φ⊗x↦φ(x), coevaluation 1↦δ, and the two triangle identities.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.3, XI.1.3.1#evaluation, XI.1.3#canonical, I.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.3 | sources/turaev94_ch11.md#XI.1.3.1@L91-L93 | The tensor products and trivial unit are those already constructed.
EDGE: XI.1.3.1#evaluation | sources/turaev94_ch11.md#XI.1.3.1@L93-L95 | Both structure maps must be morphisms in Rep(A).
EDGE: XI.1.3#canonical | sources/turaev94_ch11.md#XI.1.3.1@L93-L93 | The two triangle compositions evaluate to the identities by the finite dual-family expansion.
EDGE: I.1.3 | sources/turaev94_ch11.md#XI.1.3.1@L93-L93 | The two contraction identities are the duality axioms.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.contragredientPairing, TauCeti.BialgebraModule.dualEval_tmul, Turaev94.FiniteProjectiveRep.coevaluationMap
LEAN_NOTE: -
NOTE: -

NODE: XI.2.1
KIND: definition
TITLE: Universal R and its ordered tensor legs
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.1@L113-L137
PROOF_SOURCE: -
CONTRACT_ID: XI.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra; R∈(A⊗A)ˣ
SOURCE_QUANTIFIERS: For each (A,R), for all a∈A
SOURCE_CONCLUSION: Δᵒᵖ(a)=RΔ(a)R⁻¹, (id⊗Δ)R=R₁₃R₁₂, (Δ⊗id)R=R₁₃R₂₃; legs use the flip and units of A.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.1 | sources/turaev94_ch11.md#XI.2.1@L115-L121 | R is structure on this Hopf algebra.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Tags displaced in OCR: interpretation fixed by prose at 287 and paper:466–481.

NODE: HopfYangBaxter#leg-identity
KIND: step
TITLE: Pass from the coproduct identities to the triple product
STATEMENT_SOURCE: sources/paper_v2.tex#HopfYangBaxter-leg-identity@L471-L481
PROOF_SOURCE: sources/paper_v2.tex#HopfYangBaxter-leg-identity@L477-L481
CONTRACT_ID: HopfYangBaxter#leg-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every universal R of A
SOURCE_CONCLUSION: The identities of XI.2.1 yield R₁₂R₁₃R₂₃=R₂₃R₁₃R₁₂ in A⊗³.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.1 | sources/paper_v2.tex#HopfYangBaxter-leg-identity@L471-L481 | All three displayed universal-R axioms control the ordered products.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.rMatrix_yang_baxter
LEAN_NOTE: -
NOTE: SOURCE_GAP: The lecture asserts the implication. Neither the cited XI.2.1 passage nor this lecture passage supplies its tensor-leg derivation.

NODE: HopfYangBaxter
KIND: theorem
TITLE: Universal quantum Yang–Baxter equation
STATEMENT_SOURCE: sources/paper_v2.tex#HopfYangBaxter@L466-L481
PROOF_SOURCE: sources/paper_v2.tex#HopfYangBaxter@L477-L481
CONTRACT_ID: HopfYangBaxter
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every K,A and each universal R
SOURCE_CONCLUSION: R₁₂R₁₃R₂₃=R₂₃R₁₃R₁₂ in A⊗³.
CONSTANT_SCOPE: none
FROZEN_FILE: Frozen/HopfYangBaxter.lean
FROZEN_DECL: Turaev94.QuasitriangularHopfAlgebra.yang_baxter
FROZEN_ANCHOR_ID: HopfYangBaxter.v1
FROZEN_ABI_SHA256: a2bbcf09e381c2cfb729659d58da09e9d9e176db68faedf3a1a358ce22413387
DEPS: HopfYangBaxter#leg-identity
ROUTES: -
ROUTE_FOR: -
EDGE: HopfYangBaxter#leg-identity | sources/paper_v2.tex#HopfYangBaxter@L477-L481 | The stated implication is the source bridge to the frozen equation.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.yang_baxter
LEAN_NOTE: -
NOTE: -

NODE: XI.2.2
KIND: definition
TITLE: Drinfeld element from the flipped R-matrix
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.2@L209-L219
PROOF_SOURCE: -
CONTRACT_ID: XI.2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For each universal R and every finite decomposition R=Σαⱼ⊗βⱼ
SOURCE_CONCLUSION: u=m(s⊗id)(flip R)=Σs(βⱼ)αⱼ.
CONSTANT_SCOPE: u depends only on R and the Hopf structure, not on its expansion.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.1 | sources/turaev94_ch11.md#XI.2.2@L209-L209 | Uses the given universal R of (A,R).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.drinfeldElement_eq_sum
LEAN_NOTE: -
NOTE: -

NODE: XI.2.2#drinfeld-proposition
KIND: external
TITLE: Drinfel’d’s identities for u
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.2-drinfeld-proposition@L209-L224
PROOF_SOURCE: -
CONTRACT_ID: XI.2.2#drinfeld-proposition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every (A,R) and all a∈A
SOURCE_CONCLUSION: u is a unit, Δ(u)=(u⊗u)(R₂₁R)⁻¹ and s²(a)=uau⁻¹.
CONSTANT_SCOPE: The same element specified in XI.2.2 has all three properties.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.isUnit_drinfeldElement, Turaev94.QuasitriangularHopfAlgebra.comul_drinfeldElement_mul_monodromy, Turaev94.QuasitriangularHopfAlgebra.antipode_antipode_eq_conjugate
LEAN_NOTE: -
NOTE: XI.2.2 cites [Dr3, Proposition 2.1] and states the identities as known.

NODE: HopfDrinfeld#bijective
KIND: step
TITLE: Recover bijectivity of the antipode from its square
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfDrinfeld-bijective@L221-L236
PROOF_SOURCE: sources/turaev94_ch11.md#HopfDrinfeld-bijective@L221-L236
CONTRACT_ID: HopfDrinfeld#bijective
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For each (A,R)
SOURCE_CONCLUSION: The antipode s:A→A is bijective.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.2#drinfeld-proposition
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.2#drinfeld-proposition | sources/turaev94_ch11.md#HopfDrinfeld-bijective@L221-L236 | s² is conjugation by a unit; this forces s to be injective and surjective.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.bijective_antipode
LEAN_NOTE: -
NOTE: SOURCE_GAP: XI.2.2 states the inner square formula and then uses s⁻¹ without spelling out the bijectivity deduction.

NODE: HopfDrinfeld
KIND: theorem
TITLE: Common Drinfeld unit, coproduct, antipode square and bijectivity
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfDrinfeld@L209-L236
PROOF_SOURCE: sources/turaev94_ch11.md#HopfDrinfeld@L209-L236
CONTRACT_ID: HopfDrinfeld
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For each K,A,R there exists a single u∈Aˣ, and for every a∈A
SOURCE_CONCLUSION: Its value is m(s⊗id)(flip R), Δ(u)(R₂₁R)=u⊗u, s²(a)=uau⁻¹, and s is bijective.
CONSTANT_SCOPE: One unit fixed by A,R works for every a and both algebraic identities.
FROZEN_FILE: Frozen/HopfDrinfeld.lean
FROZEN_DECL: Turaev94.QuasitriangularHopfAlgebra.exists_drinfeldUnit
FROZEN_ANCHOR_ID: HopfDrinfeld.v1
FROZEN_ABI_SHA256: c356289774adf3bc3a967a69000be4727fca8c03da275a21fd17785bbf011d58
DEPS: XI.2.2, XI.2.2#drinfeld-proposition, HopfDrinfeld#bijective
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.2 | sources/turaev94_ch11.md#HopfDrinfeld@L209-L221 | Fixes the value of the unit.
EDGE: XI.2.2#drinfeld-proposition | sources/turaev94_ch11.md#HopfDrinfeld@L221-L224 | Supplies invertibility, the coproduct and the inner square.
EDGE: HopfDrinfeld#bijective | sources/turaev94_ch11.md#HopfDrinfeld@L224-L236 | Extracts the final conclusion about s.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasitriangularHopfAlgebra.exists_drinfeldUnit
LEAN_NOTE: -
NOTE: -

NODE: XI.2.3#action
KIND: definition
TITLE: R-action followed by the tensor flip
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.3-action@L239-L245
PROOF_SOURCE: -
CONTRACT_ID: XI.2.3#action
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1; V,W finite projective A-modules
SOURCE_QUANTIFIERS: For every V,W and each x∈V,y∈W
SOURCE_CONCLUSION: c(x⊗y)=Σβⱼy⊗αⱼx with R=Σαⱼ⊗βⱼ.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.3, XI.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.3 | sources/turaev94_ch11.md#XI.2.3-action@L239-L239 | The action is taken on tensor products of representations.
EDGE: XI.2.1 | sources/turaev94_ch11.md#XI.2.3-action@L239-L239 | Use the specified invertible R in A⊗A.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.crossing_tmul_sum
LEAN_NOTE: -
NOTE: -

NODE: XI.2.3.1#intertwiner
KIND: step
TITLE: Equivariance and invertibility of crossings
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.3.1-intertwiner@L249-L255
PROOF_SOURCE: sources/turaev94_ch11.md#XI.2.3.1-intertwiner@L249-L255
CONTRACT_ID: XI.2.3.1#intertwiner
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For all V,W, a∈A and z∈V⊗W
SOURCE_CONCLUSION: c(az)=ac(z); c is an isomorphism and natural for A-maps.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.3#action, XI.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.3#action | sources/turaev94_ch11.md#XI.2.3.1-intertwiner@L249-L252 | Compose R action with the flip.
EDGE: XI.2.1 | sources/turaev94_ch11.md#XI.2.3.1-intertwiner@L252-L255 | Use RΔ(a)=Δᵒᵖ(a)R and the inverse of R.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.crossing, Turaev94.FiniteProjectiveRep.crossingIso, Turaev94.FiniteProjectiveRep.braidedCategory
LEAN_NOTE: -
NOTE: -

NODE: XI.2.3.1#hexagons
KIND: step
TITLE: Use coproduct expansions for the two hexagons
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.3.1-hexagons@L257-L260
PROOF_SOURCE: sources/turaev94_ch11.md#XI.2.3.1-hexagons@L263-L287
CONTRACT_ID: XI.2.3.1#hexagons
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every triple U,V,W of representations
SOURCE_CONCLUSION: Crossing past a tensor product on either side equals the ordered pair of elementary crossings after inserting the usual associators.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.3#action, XI.2.1, XI.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.3#action | sources/turaev94_ch11.md#XI.2.3.1-hexagons@L263-L284 | Permuting the factors makes the first composite P₁,₂₃R₁₃R₁₂.
EDGE: XI.2.1 | sources/turaev94_ch11.md#XI.2.3.1-hexagons@L287-L287 | The two distinct coproduct identities identify the two hexagons.
EDGE: XI.1.3 | sources/turaev94_ch11.md#XI.2.3.1-hexagons@L281-L284 | The action on V⊗W uses Δ.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.braidedCategory
LEAN_NOTE: -
NOTE: -

NODE: XI.2.3.1
KIND: lemma
TITLE: Braiding on representations of a quasitriangular Hopf algebra
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.2.3.1@L247-L247
PROOF_SOURCE: sources/turaev94_ch11.md#XI.2.3.1@L249-L287
CONTRACT_ID: XI.2.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every (A,R), then each V,W∈Rep(A)
SOURCE_CONCLUSION: The flip after multiplication by R gives the braiding of Rep(A).
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.3.1#intertwiner, XI.2.3.1#hexagons
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.3.1#intertwiner | sources/turaev94_ch11.md#XI.2.3.1@L249-L255 | Obtain natural A-linear isomorphisms.
EDGE: XI.2.3.1#hexagons | sources/turaev94_ch11.md#XI.2.3.1@L257-L287 | Verify both braiding identities.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.tensorEquiv_crossing, Turaev94.FiniteProjectiveRep.braidedCategory
LEAN_NOTE: -
NOTE: -

NODE: XI.3.1
KIND: definition
TITLE: Ribbon Hopf algebra and universal twist
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.1@L301-L309
PROOF_SOURCE: -
CONTRACT_ID: XI.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For each v in the center of A
SOURCE_CONCLUSION: v must be a unit, Δ(v)=R₂₁R(v⊗v), s(v)=v; its action on each representation is θ.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.1 | sources/turaev94_ch11.md#XI.3.1@L301-L301 | The definition extends a quasitriangular Hopf algebra.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonHopfAlgebra, Turaev94.FiniteProjectiveRep.twistEquiv, Turaev94.FiniteProjectiveRep.balancedCategory
LEAN_NOTE: -
NOTE: Turaev uses v, not the inverse ribbon element used in some conventions.

NODE: XI.3.1#monodromy
KIND: step
TITLE: Monodromy acts as R₂₁R
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.1-monodromy@L313-L313
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.1-monodromy@L313-L313
CONTRACT_ID: XI.3.1#monodromy
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1
SOURCE_QUANTIFIERS: For every pair V,W of representations
SOURCE_CONCLUSION: c_{W,V}c_{V,W} on V⊗W is multiplication by R₂₁R.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.3#action
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.3#action | sources/turaev94_ch11.md#XI.3.1-monodromy@L313-L313 | The two flips conjugate the second R to R₂₁.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.tensorEquiv_crossing_crossing
LEAN_NOTE: -
NOTE: -

NODE: XI.3.1.1#self-dual
KIND: step
TITLE: The universal twist respects the canonical coevaluation
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.1.1-self-dual@L315-L321
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.1.1-self-dual@L315-L321
CONTRACT_ID: XI.3.1.1#self-dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v
SOURCE_QUANTIFIERS: For every finite projective representation V
SOURCE_CONCLUSION: (v⊗v⁻¹)δ=δ and hence twist commutes across the coevaluation.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.3#canonical, XI.1.3#dual-action, XI.3.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.3#canonical | sources/turaev94_ch11.md#XI.3.1.1-self-dual@L315-L321 | Both tensors have the same contractions against x and y.
EDGE: XI.1.3#dual-action | sources/turaev94_ch11.md#XI.3.1.1-self-dual@L315-L315 | s(v)=v identifies the actions on x and y.
EDGE: XI.3.1 | sources/turaev94_ch11.md#XI.3.1.1-self-dual@L315-L315 | Invokes s(v)=v and invertibility.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.ribbonCategory, TauCeti.RibbonCategory.coevaluation_comp_twist
LEAN_NOTE: -
NOTE: -

NODE: XI.3.1.1
KIND: lemma
TITLE: The universal twist gives a balanced self-dual twist
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.1.1@L309-L311
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.1.1@L313-L321
CONTRACT_ID: XI.3.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v
SOURCE_QUANTIFIERS: For every (A,R,v), each V,W
SOURCE_CONCLUSION: The action of v gives a natural twist compatible with the duality in Rep(A).
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.3.1#monodromy, XI.3.1, XI.3.1.1#self-dual
ROUTES: -
ROUTE_FOR: -
EDGE: XI.3.1#monodromy | sources/turaev94_ch11.md#XI.3.1.1@L313-L313 | The balancing equation becomes the stated coproduct formula.
EDGE: XI.3.1 | sources/turaev94_ch11.md#XI.3.1.1@L313-L313 | Centrality, invertibility and the coproduct give a natural isomorphism satisfying balance.
EDGE: XI.3.1.1#self-dual | sources/turaev94_ch11.md#XI.3.1.1@L315-L321 | The coevaluation identity is the compatibility condition.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.twistEquiv, Turaev94.FiniteProjectiveRep.balancedCategory, Turaev94.FiniteProjectiveRep.ribbonCategory
LEAN_NOTE: -
NOTE: -

NODE: XI.3.2
KIND: theorem
TITLE: Ribbon Ab-category of representations
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.2@L323-L323
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.2@L325-L325
CONTRACT_ID: XI.3.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v
SOURCE_QUANTIFIERS: For every ribbon Hopf algebra A
SOURCE_CONCLUSION: Rep(A) with the actions of R and v and its evaluation duality is ribbon and additive.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.2.3.1, XI.3.1.1, XI.1.3.1, I.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: XI.2.3.1 | sources/turaev94_ch11.md#XI.3.2@L325-L325 | First lemma explicitly cited for the braiding.
EDGE: XI.3.1.1 | sources/turaev94_ch11.md#XI.3.2@L325-L325 | Second lemma explicitly cited for the twist and dual compatibility.
EDGE: XI.1.3.1 | sources/turaev94_ch11.md#XI.3.2@L323-L325 | The ribbon category includes the duality and additive monoidal structure of XI.1.3.1.
EDGE: I.1.4 | sources/turaev94_ch11.md#XI.3.2@L323-L327 | Combines the ingredients into the ribbon category of Chapter I.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.contragredientPairing, Turaev94.FiniteProjectiveRep.ribbonCategory, Turaev94.Providers.HopfRepRibbon.result
LEAN_NOTE: -
NOTE: -

NODE: XI.3.3#ordinary-trace
KIND: step
TITLE: Ordinary trace via a finite projective dual family
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.3-ordinary-trace@L335-L338
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.3-ordinary-trace@L335-L338
CONTRACT_ID: XI.3.3#ordinary-trace
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V finite projective over K
SOURCE_QUANTIFIERS: For each K-linear h:V→V and every expansion δ=Σgᵢ⊗gⁱ
SOURCE_CONCLUSION: Tr(h)=Σgⁱ(h(gᵢ)).
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.3#canonical, I.1.7.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.3#canonical | sources/turaev94_ch11.md#XI.3.3-ordinary-trace@L335-L338 | Expand the canonical tensor in the evaluation formula.
EDGE: I.1.7.1 | sources/turaev94_ch11.md#XI.3.3-ordinary-trace@L335-L338 | Uses the finite-projective module trace definition by evaluation, flip and canonical coevaluation before expanding δ.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94/RibbonHopf/RepProofs/Trace.lean:27 (projectiveTrace_eq_sum)
LEAN_NOTE: -
NOTE: -

NODE: XI.3.3
KIND: lemma
TITLE: Ribbon trace as the ordinary uv-weighted trace
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.3.3@L329-L329
PROOF_SOURCE: sources/turaev94_ch11.md#XI.3.3@L335-L347
CONTRACT_ID: XI.3.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v
SOURCE_QUANTIFIERS: For all V∈Rep(A) and A-linear f:V→V
SOURCE_CONCLUSION: tr_q(f)=Tr_V(ρ(uv)∘f), viewed as multiplication on K.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.3.3#ordinary-trace, I.1.5, XI.2.3#action, XI.3.1, XI.1.3#dual-action, XI.2.2, XI.1.3#canonical
ROUTES: -
ROUTE_FOR: -
EDGE: XI.3.3#ordinary-trace | sources/turaev94_ch11.md#XI.3.3@L344-L347 | Recognize the last sum as Tr(uvf).
EDGE: I.1.5 | sources/turaev94_ch11.md#XI.3.3@L341-L344 | Insert the categorical trace formula d c ((θf)⊗id)b.
EDGE: XI.2.3#action | sources/turaev94_ch11.md#XI.3.3@L344-L344 | Expand the single crossing using R=Σαⱼ⊗βⱼ.
EDGE: XI.3.1 | sources/turaev94_ch11.md#XI.3.3@L344-L344 | The twist is the action of v.
EDGE: XI.1.3#dual-action | sources/turaev94_ch11.md#XI.3.3@L344-L344 | Moving βⱼ to the argument introduces s(βⱼ).
EDGE: XI.2.2 | sources/turaev94_ch11.md#XI.3.3@L344-L344 | Identify Σs(βⱼ)αⱼ with u.
EDGE: XI.1.3#canonical | sources/turaev94_ch11.md#XI.3.3@L341-L344 | Start with the coevaluation tensor δ.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.ribbonTrace_eq_quantumTrace, Turaev94.RibbonHopfAlgebra.quantumTrace, Turaev94.RibbonHopfAlgebra.pivotalElement
LEAN_NOTE: -
NOTE: -

NODE: HopfRepRibbon
KIND: theorem
TITLE: Ribbon structure and weighted trace on all finite projective representations
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfRepRibbon@L301-L329
PROOF_SOURCE: sources/turaev94_ch11.md#HopfRepRibbon@L323-L347
CONTRACT_ID: HopfRepRibbon
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v
SOURCE_QUANTIFIERS: For each ribbon Hopf algebra choose a braiding, rigid structure, balancing and ribbon structure on its finite projective representations. For all X,Y,x,y give the crossing, for all X,x give the twist, for each X choose one A-linear dual identification for every φ,x, and for every X and A-linear endomorphism f compare the traces.
SOURCE_CONCLUSION: Braiding acts by R followed by the flip. The twist acts by v. Evaluation under the chosen dual identification is the ordinary pairing. The ribbon trace of f is the scalar Tr_X(ρ_X(uv)∘f) times the identity of the tensor unit.
CONSTANT_SCOPE: A single choice of structures works for all finite projective modules and endomorphisms.
FROZEN_FILE: Frozen/HopfRepRibbon.lean
FROZEN_DECL: Turaev94.RibbonHopfAlgebra.exists_ribbon_rep
FROZEN_ANCHOR_ID: HopfRepRibbon.v1
FROZEN_ABI_SHA256: 7ee6ddb49e57d81a6471b84f77c90e4b1665b14d323a1ac18bf05abae981e394
DEPS: XI.3.2, XI.1.3.1, XI.3.3, HopfRepRibbon#two-sided-duality
ROUTES: -
ROUTE_FOR: -
EDGE: XI.3.2 | sources/turaev94_ch11.md#HopfRepRibbon@L323-L327 | Use the package of ribbon structure maps on the same category.
EDGE: XI.1.3.1 | sources/turaev94_ch11.md#HopfRepRibbon@L327-L338 | Its dual and evaluation are precisely the ones in the trace formula.
EDGE: XI.3.3 | sources/turaev94_ch11.md#HopfRepRibbon@L329-L347 | Compute the trace on this very ribbon structure.
EDGE: HopfRepRibbon#two-sided-duality | sources/turaev94_ch11.md#HopfRepRibbon@L323-L327 | Equip the original category with both sides of rigidity while retaining the natural evaluation used in the trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonHopfAlgebra.exists_ribbon_rep
LEAN_NOTE: -
NOTE: -

NODE: XI.4.1
KIND: definition
TITLE: Negligibility tested by reverse morphisms
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.1@L385-L385
PROOF_SOURCE: -
CONTRACT_ID: XI.4.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category
SOURCE_QUANTIFIERS: For every V,W and f:V→W, for all g:W→V
SOURCE_CONCLUSION: f is negligible exactly when tr(fg)=0 for every g.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5 | sources/turaev94_ch11.md#XI.4.1@L385-L385 | Use the categorical ribbon trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.4.1#composition
KIND: step
TITLE: Negligible morphisms are an additive composition ideal
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.1-composition@L385-L387
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.1-composition@L387-L387
CONTRACT_ID: XI.4.1#composition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category
SOURCE_QUANTIFIERS: For all composable morphisms, with at least one negligible factor; for every fixed hom group
SOURCE_CONCLUSION: Negligibles form an additive subgroup and are closed under composition on each side.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.1, I.1.5.1, II.1.9.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.4.1-composition@L387-L387 | Test each composition against arbitrary return morphisms.
EDGE: I.1.5.1 | sources/turaev94_ch11.md#XI.4.1-composition@L387-L387 | Cyclicity moves either composed factor to the reverse-morphism test.
EDGE: II.1.9.1 | sources/turaev94_ch11.md#XI.4.1-composition@L387-L387 | Linearity of trace shows that additive sums and negatives remain negligible.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source states these closure properties directly.

NODE: XI.4.1.1#partial-trace
KIND: step
TITLE: Close the auxiliary strand to test a single negligible factor
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.1.1-partial-trace@L393-L397
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.1.1-partial-trace@L393-L399
CONTRACT_ID: XI.4.1.1#partial-trace
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category; f:V→W, h:X→Y
SOURCE_QUANTIFIERS: For all g:W⊗Y→V⊗X
SOURCE_CONCLUSION: tr((f⊗h)g)=tr(fk), where k:W→V closes the Y-strand with the cup, negative cap and h as displayed in XI.4.1.1.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: RibbonOperator, I.2.7.2
ROUTES: -
ROUTE_FOR: -
EDGE: RibbonOperator | sources/turaev94_ch11.md#XI.4.1.1-partial-trace@L399-L399 | The cap and cup are evaluated by the operator of I.2.5.
EDGE: I.2.7.2 | sources/turaev94_ch11.md#XI.4.1.1-partial-trace@L399-L399 | The complete closure of the same diagram computes both traces.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.rightPartialTraceOfPairings, Turaev94.ribbonTrace_rightPartialTrace, Turaev94.rightPartialTrace_whiskerRight_comp
LEAN_NOTE: -
NOTE: -

NODE: XI.4.1.1
KIND: lemma
TITLE: Negligibles form a two-sided tensor ideal
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.1.1@L389-L391
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.1.1@L393-L399
CONTRACT_ID: XI.4.1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category; f negligible, h arbitrary
SOURCE_QUANTIFIERS: For all morphisms f,h with the indicated types
SOURCE_CONCLUSION: Both f⊗h and h⊗f are negligible.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.1.1#partial-trace, XI.4.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.1.1#partial-trace | sources/turaev94_ch11.md#XI.4.1.1@L393-L399 | Write every pairing for f⊗h as a test for f; close the other side for h⊗f.
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.4.1.1@L393-L399 | These tests vanish because f is negligible.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.negligibleMonoidalIdeal
LEAN_NOTE: -
NOTE: -

NODE: XI.4.2#ground-ring
KIND: step
TITLE: No scalar morphism is killed in the quotient
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.2-ground-ring@L409-L409
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.2-ground-ring@L409-L409
CONTRACT_ID: XI.4.2#ground-ring
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category
SOURCE_QUANTIFIERS: For every endomorphism of the unit
SOURCE_CONCLUSION: Negl(1,1)=0 and the projection is an isomorphism on the ground ring.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.5.1, XI.4.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.5.1 | sources/turaev94_ch11.md#XI.4.2-ground-ring@L409-L409 | The unit trace of a scalar equals that scalar.
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.4.2-ground-ring@L409-L409 | Test against the identity.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.4.2
KIND: definition
TITLE: Ribbon purification by homwise quotient
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.2@L401-L411
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.2@L403-L411
CONTRACT_ID: XI.4.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category
SOURCE_QUANTIFIERS: For every pair of objects V,W of C
SOURCE_CONCLUSION: Cₚ has the objects of C and Hom(V,W)/Negl(V,W) as hom groups. Composition, tensors, additions, braiding, twist and the duality maps descend via the quotient functor π; Cₚ is pure with the same scalars.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.1#composition, XI.4.1.1, XI.4.2#ground-ring
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.1#composition | sources/turaev94_ch11.md#XI.4.2@L411-L411 | Composition and sum induce operations on the cosets.
EDGE: XI.4.1.1 | sources/turaev94_ch11.md#XI.4.2@L411-L411 | Tensor product descends on both sides.
EDGE: XI.4.2#ground-ring | sources/turaev94_ch11.md#XI.4.2@L411-L411 | A trace zero modulo the ideal in the unit already vanishes before quotienting, giving purity and preservation of scalars.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.4.3#quasidomination
KIND: definition
TITLE: Finite factorization of the identity modulo negligibles
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3-quasidomination@L419-L425
PROOF_SOURCE: -
CONTRACT_ID: XI.4.3#quasidomination
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category; family {Vᵢ} in C
SOURCE_QUANTIFIERS: For each X there exists a finite list of i(r) and maps fᵣ:Vᵢ₍ᵣ₎→X, gᵣ:X→Vᵢ₍ᵣ₎
SOURCE_CONCLUSION: Quasidomination of X means id_X−Σfᵣgᵣ is negligible. In a pure category the displayed sum is an actual identity.
CONSTANT_SCOPE: The index list, allowing repeated colors, and its maps depend on X.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.4.3-quasidomination@L419-L425 | The error is tested by the definition of negligible.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasidominatedBy, Turaev94.quasidominatedBy_iff_dominatedBy
LEAN_NOTE: -
NOTE: -

NODE: XI.4.3
KIND: definition
TITLE: Quasimodular category
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3@L427-L429
PROOF_SOURCE: -
CONTRACT_ID: XI.4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category; finite family of simple objects
SOURCE_QUANTIFIERS: For a finite indexed family, all objects X of C
SOURCE_CONCLUSION: Retain modular axioms (1),(2),(4) and replace domination by quasidomination of every X.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.3#quasidomination, II.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#XI.4.3@L429-L429 | Specifies exactly the weakened domination axiom.
EDGE: II.1.4 | sources/turaev94_ch11.md#XI.4.3@L427-L427 | Take the unit, dual and nondegenerate S axioms of II.1.4.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.4.3.2#simple
KIND: step
TITLE: Negligible endomorphisms of each color vanish
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435
CONTRACT_ID: XI.4.3.2#simple
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (C,{Vᵢ}ᵢ∈I) a quasimodular category over its ground ring K
SOURCE_QUANTIFIERS: For each i∈I and k∈K
SOURCE_CONCLUSION: The trace of k id_{Vᵢ} is k dim(Vᵢ), hence Negl(Vᵢ,Vᵢ)=0 and Vᵢ remains simple in Cₚ.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.1.4#unit-dimension, XI.4.1, XI.4.3, II.1.9.1
ROUTES: -
ROUTE_FOR: -
EDGE: II.1.4#unit-dimension | sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435 | The invertible S condition for the family of simples implies that dim(Vᵢ) is a unit even before domination.
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435 | Test a negligible scalar endomorphism against the identity.
EDGE: XI.4.3 | sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435 | Simplicity makes every endomorphism a scalar.
EDGE: II.1.9.1 | sources/turaev94_ch11.md#XI.4.3.2-simple@L435-L435 | K-linearity gives tr(k id)=k dim(Vᵢ).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasimodularCategory.eq_zero_of_negligible, Turaev94/Providers/HopfQuasimodular.lean:42 (quotient_schur)
LEAN_NOTE: -
NOTE: -

NODE: XI.4.3.2#descent
KIND: step
TITLE: Descend domination, the dual colors and the S-matrix
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435
CONTRACT_ID: XI.4.3.2#descent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (C,{Vᵢ}ᵢ∈I) a quasimodular category over its ground ring K
SOURCE_QUANTIFIERS: For every X and all i,j of the fixed family
SOURCE_CONCLUSION: Projected quasidomination splittings give domination; unit and dual colors persist, and the quotient S-matrix is unchanged.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.3#quasidomination, XI.4.2, XI.4.3, II.1.4
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435 | Project id_X−Σfᵣgᵣ to zero.
EDGE: XI.4.2 | sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435 | π respects cups, caps, braiding and twist and is injective on scalars, so it preserves the entries of S.
EDGE: XI.4.3 | sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435 | Take the unit and dual colors and original nondegeneracy from the quasimodular axioms.
EDGE: II.1.4 | sources/turaev94_ch11.md#XI.4.3.2-descent@L435-L435 | Identify the descended conditions as the modular axioms.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94/Providers/HopfQuasimodular.lean:60 (quotientFamily), Turaev94/Providers/HopfQuasimodular.lean:78 (quotient_hopfLinkMatrix)
LEAN_NOTE: -
NOTE: -

NODE: XI.4.3.2#separate
KIND: application
TITLE: Separate isomorphic quotient colors over a nonzero ring
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-separate@L433-L435
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.3.2-separate@L433-L435
CONTRACT_ID: XI.4.3.2#separate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (C,{Vᵢ}ᵢ∈I) a quasimodular category over its ground ring K; K nontrivial
SOURCE_QUANTIFIERS: For every i,j, if πVᵢ≅πVⱼ
SOURCE_CONCLUSION: i=j.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.3.2, II.1.4#dual-index
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.3.2 | sources/turaev94_ch11.md#XI.4.3.2-separate@L433-L435 | Apply the modular distinct-color result only after simplicity and all four modular axioms have been obtained for the quotient.
EDGE: II.1.4#dual-index | sources/turaev94_ch11.md#XI.4.3.2-separate@L433-L435 | At the endpoint of the quotient proof, specialize the distinct-row implication at II.1.4 (line 101) to its modular family and local nontrivial K. This further application is required by the frozen export.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasimodularCategory.exists_modular_quotient
LEAN_NOTE: -
NOTE: SOURCE_GAP: XI.4.3.2 finishes at modularity. The frozen separation specializes the distinct-row argument of II.1.4 to the assembled quotient family: equal rows in an invertible matrix over nontrivial K have the same index. Nontriviality is local to separation.

NODE: HopfQuasimodular
KIND: lemma
TITLE: Purification produces a modular family on the monoidal quotient
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfQuasimodular@L419-L435
PROOF_SOURCE: sources/turaev94_ch11.md#HopfQuasimodular@L403-L435
CONTRACT_ID: HopfQuasimodular
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (C,{Vᵢ}ᵢ∈I) a quasimodular category over its ground ring K
SOURCE_QUANTIFIERS: For each quasimodular family Q choose a monoidal ideal J with exactly the negligible morphisms, and choose ribbon structures on its monoidal quotient. For all X,Y the quotient functor preserves the braiding, for all X the twist, and for each X there exists one dual isomorphism intertwining both evaluation and coevaluation. Choose a modular family F on the same index set. For all i identify its colors, and under Nontrivial K quantify over all i,j and all isomorphisms of their image colors.
SOURCE_CONCLUSION: The quotient functor preserves the indicated structure maps, using the same dual comparison for both pairings. Its modular family has F_i=πQ_i, the same unit index and the same dual-index map. Over a nontrivial K, isomorphic image colors have equal indices.
CONSTANT_SCOPE: The ideal and quotient structures are fixed for the entire family and independent of the test objects.
FROZEN_FILE: Frozen/HopfQuasimodular.lean
FROZEN_DECL: Turaev94.QuasimodularCategory.exists_modular_quotient
FROZEN_ANCHOR_ID: HopfQuasimodular.v1
FROZEN_ABI_SHA256: 87bd861f28691ed99c85a66e4d8ba8a3f8ce8ec0d42acdce91ca9c2b3c4fee4c
DEPS: XI.4.2, XI.4.3.2#separate, XI.4.3.2
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.2 | sources/turaev94_ch11.md#HopfQuasimodular@L431-L435 | Use the specified quotient by Negl with its ribbon and scalar identifications.
EDGE: XI.4.3.2#separate | sources/turaev94_ch11.md#HopfQuasimodular@L435-L435 | Supplies the nontrivial-ring separation conclusion of the frozen export.
EDGE: XI.4.3.2 | sources/turaev94_ch11.md#HopfQuasimodular@L433-L435 | The assembled modular family carries the original indices, unit and dual colors in the ribbon quotient.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasimodularCategory.exists_modular_quotient
LEAN_NOTE: -
NOTE: -

NODE: XI.5.1#simple
KIND: definition
TITLE: Simple finite-rank module and scalar endomorphisms
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.1-simple@L441-L441
PROOF_SOURCE: -
CONTRACT_ID: XI.5.1#simple
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit; A a K-algebra
SOURCE_QUANTIFIERS: For every A-module V
SOURCE_CONCLUSION: V is simple in this usage when each A-linear endomorphism is multiplication by an element of K.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.5.1#negligible
KIND: lemma
TITLE: Identity criterion for a negligible module
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.1-negligible@L443-L443
PROOF_SOURCE: sources/turaev94_ch11.md#XI.5.1-negligible@L443-L443
CONTRACT_ID: XI.5.1#negligible
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v; Z a finite projective representation
SOURCE_QUANTIFIERS: For every Z; for all A-linear endomorphisms h and maps factoring through Z
SOURCE_CONCLUSION: Z is negligible exactly when tr_q(h)=0 for every h, equivalently id_Z is negligible. Every map factoring through such Z is negligible.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.1, XI.4.1#composition
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.1 | sources/turaev94_ch11.md#XI.5.1-negligible@L443-L443 | Apply the reverse-morphism test to the identity.
EDGE: XI.4.1#composition | sources/turaev94_ch11.md#XI.5.1-negligible@L443-L443 | Factor maps through id_Z and use the composition ideal.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.isNegligibleModule, Turaev94.ModularHopfAlgebra.isNegligibleMorphism_iff, Turaev94.isNegligibleMorphism_id_iff, Turaev94.negligibleIdeal
LEAN_NOTE: -
NOTE: Zero trace of id_Z alone is only a necessary condition. The equivalence phrased at paper:634 is weaker than XI.5.1.

NODE: XI.5.2
KIND: definition
TITLE: Four axioms of the modular Hopf family
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.2@L445-L457
PROOF_SOURCE: -
CONTRACT_ID: XI.5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K a commutative ring with unit, A a Hopf K-algebra, R an invertible universal R-matrix satisfying XI.2.1, v an invertible central element with Δ(v)=R₂₁R(v⊗v) and s(v)=v; a finite family of simple finite-projective A-modules
SOURCE_QUANTIFIERS: Choose a color 0; for each i choose i*; for each pair k,l choose a finite decomposition; all i,j specify one square matrix
SOURCE_CONCLUSION: V₀=K; Vᵢ*≅(Vᵢ)*; each Vₖ⊗Vₗ is a finite sum of colors plus a negligible module; (tr_q(R₂₁R on Vᵢ⊗Vⱼ)) is invertible.
CONSTANT_SCOPE: The finite color family is fixed. The decomposition and negligible summand may depend on the ordered pair k,l.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.5.1#simple, XI.5.1#negligible, XI.3.1#monodromy, XI.3.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.1#simple | sources/turaev94_ch11.md#XI.5.2@L445-L445 | The distinguished modules are simple in the scalar-endomorphism sense.
EDGE: XI.5.1#negligible | sources/turaev94_ch11.md#XI.5.2@L451-L451 | Specifies the allowed extra summand in each tensor product.
EDGE: XI.3.1#monodromy | sources/turaev94_ch11.md#XI.5.2@L453-L453 | The monodromy operator used in S is A-linear and acts by R₂₁R.
EDGE: XI.3.3 | sources/turaev94_ch11.md#XI.5.2@L453-L453 | The matrix entry is the quantum trace of this operator; its concrete trace convention is XI.3.3.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: XI.5.3
KIND: definition
TITLE: Full subcategory of quasidominated representations
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.3@L461-L461
PROOF_SOURCE: -
CONTRACT_ID: XI.5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K
SOURCE_QUANTIFIERS: For each D=(A,{Vᵢ}) and finite projective left A-module X
SOURCE_CONCLUSION: X lies in V exactly if the fixed family quasidominates it; all A-linear maps between admitted modules are retained.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.3#quasidomination, XI.1.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#XI.5.3@L461-L461 | Determines membership by families of factorizations.
EDGE: XI.1.3 | sources/turaev94_ch11.md#XI.5.3@L461-L461 | The ambient category and morphisms are Rep(A).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularHopfAlgebra.QuasidominatedRep, Turaev94.FiniteProjectiveRep.intertwinerEquiv, Turaev94.ModularHopfAlgebra.quasidominates_iff
LEAN_NOTE: -
NOTE: -

NODE: XI.5.3.1#congruence
KIND: step
TITLE: Congruence modulo negligibles for dual and composite maps
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471
PROOF_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471
CONTRACT_ID: XI.5.3.1#congruence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a ribbon Ab-category
SOURCE_QUANTIFIERS: For every two maps differing by a negligible, and pairs of such composable maps
SOURCE_CONCLUSION: Dualization and composition preserve congruence modulo negligible differences.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.8#dual-morphism, XI.4.1.1, XI.4.1#composition, II.1.9.1
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.8#dual-morphism | sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471 | Express f* by tensor and composition with evaluation and coevaluation.
EDGE: XI.4.1.1 | sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471 | Tensoring preserves negligible differences in the dual expression.
EDGE: XI.4.1#composition | sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471 | Compose and add negligible differences.
EDGE: II.1.9.1 | sources/turaev94_ch11.md#XI.5.3.1-congruence@L471-L471 | Linear dualization gives (f−g)*=f*−g*.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, CategoryTheory.Functor.map_comp, Turaev94.RibbonQuotient.exactPairing, Turaev94.DominatedBy.rightDual
LEAN_NOTE: The proof takes color resolutions into the trace quotient, where composition and the right adjoint mate act on equality classes.
NOTE: -

NODE: XI.5.3.1#dual
KIND: step
TITLE: Dual closure of quasidominated modules
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-dual@L471-L479
PROOF_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-dual@L473-L479
CONTRACT_ID: XI.5.3.1#dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K; X is quasidominated
SOURCE_QUANTIFIERS: For every X and a quasidominating family for X
SOURCE_CONCLUSION: X* is quasidominated by the same distinguished family.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.5.3.1#congruence, XI.5.2, XI.4.3#quasidomination, II.1.9.1
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.3.1#congruence | sources/turaev94_ch11.md#XI.5.3.1-dual@L473-L476 | Dualize its identity splitting modulo negligible morphisms.
EDGE: XI.5.2 | sources/turaev94_ch11.md#XI.5.3.1-dual@L479-L479 | Identify each intermediate (Vᵢ)* with some distinguished Vᵢ* using (5.2.2).
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#XI.5.3.1-dual@L473-L479 | Reverse the maps to get the requisite finite factorizations.
EDGE: II.1.9.1 | sources/turaev94_ch11.md#XI.5.3.1-dual@L473-L476 | Expand the dual of the finite sum as the sum of duals of the terms.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularHopfAlgebra.quasidominates_rightDual
LEAN_NOTE: -
NOTE: -

NODE: XI.5.3.1#tensor
KIND: step
TITLE: Tensor closure using the negligible summand
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-tensor@L480-L487
PROOF_SOURCE: sources/turaev94_ch11.md#XI.5.3.1-tensor@L480-L487
CONTRACT_ID: XI.5.3.1#tensor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K; X,Y quasidominated
SOURCE_QUANTIFIERS: For each pair X,Y choose finite identity splittings; for each pair of factors select its color decomposition
SOURCE_CONCLUSION: id_{X⊗Y} factors modulo negligible morphisms as a finite sum through single colors. Thus X⊗Y is quasidominated.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.3#quasidomination, XI.4.1.1, XI.5.2, XI.5.1#negligible, XI.4.1#composition
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#XI.5.3.1-tensor@L480-L487 | Start with the two quasidominating splittings and end with another.
EDGE: XI.4.1.1 | sources/turaev94_ch11.md#XI.5.3.1-tensor@L484-L484 | Tensor the two congruences in (5.3.a).
EDGE: XI.5.2 | sources/turaev94_ch11.md#XI.5.3.1-tensor@L487-L487 | Resolve the intermediate Vₖ⊗Vₗ by (5.2.3).
EDGE: XI.5.1#negligible | sources/turaev94_ch11.md#XI.5.3.1-tensor@L487-L487 | The extra projection factors through a negligible module and disappears.
EDGE: XI.4.1#composition | sources/turaev94_ch11.md#XI.5.3.1-tensor@L487-L487 | Pre- and post-composition preserve the negligible error.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularHopfAlgebra.tensor_colors_quasidominated, Turaev94.DominatedBy.tensor, Turaev94.ModularHopfAlgebra.quasidominated_isMonoidal
LEAN_NOTE: -
NOTE: -

NODE: XI.5.3.1
KIND: lemma
TITLE: The full quasidominated subcategory is closed under unit, tensors and duals
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.5.3.1@L463-L463
PROOF_SOURCE: sources/turaev94_ch11.md#XI.5.3.1@L471-L487
CONTRACT_ID: XI.5.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K
SOURCE_QUANTIFIERS: For the corresponding full subcategory V; for all X,Y∈V
SOURCE_CONCLUSION: K∈V and X⊗Y,X*∈V, so V inherits the monoidal subcategory structure.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.5.3, XI.5.2, XI.5.3.1#dual, XI.5.3.1#tensor
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.3 | sources/turaev94_ch11.md#XI.5.3.1@L471-L471 | Membership is quasidomination in the full subcategory.
EDGE: XI.5.2 | sources/turaev94_ch11.md#XI.5.3.1@L471-L471 | V₀=K supplies the unit.
EDGE: XI.5.3.1#dual | sources/turaev94_ch11.md#XI.5.3.1@L471-L479 | Establish claim (i).
EDGE: XI.5.3.1#tensor | sources/turaev94_ch11.md#XI.5.3.1@L480-L487 | Establish claim (ii).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularHopfAlgebra.quasidominated_isMonoidal, Turaev94.ModularHopfAlgebra.quasidominates_rightDual, Turaev94.Providers.HopfModular.result
LEAN_NOTE: -
NOTE: -

NODE: HopfModular#S
KIND: application
TITLE: Identify the restricted categorical S-matrix with the Hopf matrix
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfModular-S@L453-L455
PROOF_SOURCE: sources/turaev94_ch11.md#HopfModular-S@L465-L465
CONTRACT_ID: HopfModular#S
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K
SOURCE_QUANTIFIERS: For each i,j∈I
SOURCE_CONCLUSION: The S-entry of the inherited category is tr_q(ρ(R₂₁R) on Vᵢ⊗Vⱼ) and its matrix is invertible.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.3.1#monodromy, I.2.7.3, XI.5.2, XI.3.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.3.1#monodromy | sources/turaev94_ch11.md#HopfModular-S@L465-L465 | Double braiding on the subcategory is the given monodromy operator.
EDGE: I.2.7.3 | sources/turaev94_ch11.md#HopfModular-S@L465-L465 | Recognize trace of double braiding as the Hopf-link evaluation.
EDGE: XI.5.2 | sources/turaev94_ch11.md#HopfModular-S@L465-L465 | Use exactly (5.2.4) for invertibility.
EDGE: XI.3.3 | sources/turaev94_ch11.md#HopfModular-S@L465-L465 | The inherited categorical trace agrees with the specified quantum trace.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.quantumTrace_monodromy, Turaev94.RibbonSubcategory.ribbonTrace_hom, Turaev94.Providers.HopfModular.result
LEAN_NOTE: -
NOTE: -

NODE: HopfModular
KIND: theorem
TITLE: Quasidominated modules of a modular Hopf algebra are quasimodular
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfModular@L461-L467
PROOF_SOURCE: sources/turaev94_ch11.md#HopfModular@L463-L465
CONTRACT_ID: HopfModular
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over the commutative ring K
SOURCE_QUANTIFIERS: For every K,A,I,H,D choose one monoidal closure of the specified full subcategory, then one braiding, rigidity, balancing and ribbon structure there. For all X,Y,x,y specify the crossing, for all X,x specify the twist, for each X choose a dual identification valid for every φ,x, and finally choose one quasimodular family Q with the prescribed colors for every i and the given unit index.
SOURCE_CONCLUSION: The full quasidominated representations form a quasimodular ribbon category. Braiding is flip after R, twist the action of v, dual evaluation the ordinary pairing, with the given colors and unit color.
CONSTANT_SCOPE: All structure maps and color identifications refer to one and the same full quasidominated category.
FROZEN_FILE: Frozen/HopfModular.lean
FROZEN_DECL: Turaev94.ModularHopfAlgebra.exists_quasimodular_rep
FROZEN_ANCHOR_ID: HopfModular.v1
FROZEN_ABI_SHA256: ee558d86c931138960d22ccacb9b7b6e0c6fc1dfe1b01df4b5f77f4c4c2021d2
DEPS: XI.5.3.1, XI.3.2, XI.5.2, HopfModular#S, XI.4.3, XI.5.3, HopfModular#scalar-faithfulness, HopfModular#opposite-dual-closure
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.3.1 | sources/turaev94_ch11.md#HopfModular@L463-L465 | The full subcategory is closed under unit, tensors and duals.
EDGE: XI.3.2 | sources/turaev94_ch11.md#HopfModular@L465-L465 | The ambient structure maps and ribbon axioms restrict.
EDGE: XI.5.2 | sources/turaev94_ch11.md#HopfModular@L465-L465 | The unit and dual axioms follow from the given choices.
EDGE: HopfModular#S | sources/turaev94_ch11.md#HopfModular@L465-L465 | Discharge nondegeneracy using the original quantum trace matrix.
EDGE: XI.4.3 | sources/turaev94_ch11.md#HopfModular@L465-L465 | Assemble the listed quasimodular axioms.
EDGE: XI.5.3 | sources/turaev94_ch11.md#HopfModular@L465-L465 | Quasidomination holds by membership, and fullness preserves the endomorphism sets.
EDGE: HopfModular#scalar-faithfulness | sources/turaev94_ch11.md#HopfModular@L465-L465 | Pass from scalar surjectivity in XI.5.1 to the bijection required by categorical simplicity.
EDGE: HopfModular#opposite-dual-closure | sources/turaev94_ch11.md#HopfModular@L465-L479 | The restricted rigid and ribbon structures require dual closure on both sides.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.ModularHopfAlgebra.exists_quasimodular_rep
LEAN_NOTE: -
NOTE: -

NODE: XI.1.4
KIND: claim
TITLE: Strictification by finite sequences, including ribbon and modular data
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.1.4@L105-L107
PROOF_SOURCE: sources/turaev94_ch11.md#XI.1.4@L105-L107
CONTRACT_ID: XI.1.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C a monoidal category; when further structure is asserted, C carries the corresponding braiding, twist, duality, ribbon, modular or semisimple structure.
SOURCE_QUANTIFIERS: For each C take finite words in its objects, including the empty word, and for any two words use morphisms in C between their tensor evaluations.
SOURCE_CONCLUSION: Concatenation gives a strict monoidal category, the single-letter inclusion is an equivalence, and the given structures extend; duality takes the reversed word of duals. The construction applies also to modular and semisimple categories.
CONSTANT_SCOPE: Tensor evaluations and coherent comparison maps are relative to the original C.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: I.1.1#coherence
ROUTES: -
ROUTE_FOR: -
EDGE: I.1.1#coherence | sources/turaev94_ch11.md#XI.1.4@L105-L107 | Interpreting tensor products of morphisms between evaluated sequences uses coherent rebracketing and unit maps.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark XI.1.4 supplies the sequence construction and existence of induced structure. Transport to the exact carriers and comparison maps of the frozen exports is accounted for at each consumer.

NODE: HopfModular#scalar-faithfulness
KIND: application
TITLE: Faithfulness of the scalar action on each modular Hopf color
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L441-L465
PROOF_SOURCE: sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L453-L465
CONTRACT_ID: HopfModular#scalar-faithfulness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra over its commutative ground ring K.
SOURCE_QUANTIFIERS: For all i and all k∈K, if k id_{Vᵢ}=0, then k=0.
SOURCE_CONCLUSION: Together with XI.5.1 scalar surjectivity, injectivity identifies K bijectively with End(Vᵢ) in the full quasidominated category.
CONSTANT_SCOPE: K is arbitrary; the argument requires the invertible S-matrix of the given family.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.5.1#simple, XI.5.2, II.1.2, II.1.9.1, XI.5.3
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.1#simple | sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L465-L465 | Gives surjectivity of the scalar action on module endomorphisms.
EDGE: XI.5.2 | sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L453-L465 | Nondegeneracy permits right multiplication by the matrix inverse after testing an annihilating scalar against the row.
EDGE: II.1.2 | sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L465-L465 | Quasimodular simplicity asks for a bijective scalar map.
EDGE: II.1.9.1 | sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L453-L465 | In the missing row argument, linearity sends scalar multiplication on the monodromy endomorphism to scalar multiplication on its quantum trace.
EDGE: XI.5.3 | sources/turaev94_ch11.md#HopfModular-scalar-faithfulness@L465-L465 | Fullness identifies the endomorphisms in the module and restricted categories.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.color_scalar_injective, Turaev94.Providers.HopfModular.result
LEAN_NOTE: -
NOTE: SOURCE_GAP: XI.5.3.2 claims the remaining axioms directly. XI.5.1 asserts only scalar surjectivity. A repair is that k id_{Vᵢ}=0 forces kSᵢⱼ=0 for every j by tensoring and taking trace; multiplying that row by S⁻¹ gives k=0. This argument is absent from the cited proof.

NODE: XI.4.3.2
KIND: lemma
TITLE: The purified distinguished family is modular
STATEMENT_SOURCE: sources/turaev94_ch11.md#XI.4.3.2@L431-L433
PROOF_SOURCE: sources/turaev94_ch11.md#XI.4.3.2@L435-L435
CONTRACT_ID: XI.4.3.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (C,{Vᵢ}) is quasimodular over its ground ring.
SOURCE_QUANTIFIERS: For the fixed family indexed by I take its images in the purification Cₚ.
SOURCE_CONCLUSION: (Cₚ,{πVᵢ}) is modular, with the same ground ring and the given unit and dual colors.
CONSTANT_SCOPE: The family in Cₚ is the image of the original one on the same index set.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.4.2, XI.4.3.2#simple, XI.4.3.2#descent
ROUTES: -
ROUTE_FOR: -
EDGE: XI.4.2 | sources/turaev94_ch11.md#XI.4.3.2@L435-L435 | Use the pure ribbon quotient with unchanged ground ring.
EDGE: XI.4.3.2#simple | sources/turaev94_ch11.md#XI.4.3.2@L435-L435 | Survival of the scalar endomorphisms proves quotient simplicity.
EDGE: XI.4.3.2#descent | sources/turaev94_ch11.md#XI.4.3.2@L435-L435 | Domination, unit, duals and the nondegenerate S-matrix descend to the same quotient.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.QuasimodularCategory.exists_modular_quotient
LEAN_NOTE: -
NOTE: -

NODE: HopfRepRibbon#two-sided-duality
KIND: application
TITLE: Assemble both duality pairings on finite projective representations
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfRepRibbon-two-sided-duality@L323-L327
PROOF_SOURCE: sources/paper_v2.tex#HopfRepRibbon-two-sided-duality@L393-L464
CONTRACT_ID: HopfRepRibbon#two-sided-duality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,R,v) a ribbon Hopf algebra over K; representations are finite projective over K.
SOURCE_QUANTIFIERS: For all V choose compatible left and right dualities on the same representation category.
SOURCE_CONCLUSION: The specified side has action via s with ordinary evaluation φ⊗x↦φ(x). The opposite side can use the inverse-antipode action and the reversed ordinary evaluation and coevaluation; these witnesses must realize the same ribbon structure.
CONSTANT_SCOPE: One choice of rigid and ribbon structures is required for all V.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.1.3.1, Lecture.4#opposite-dual, Lecture.4#pivotal-comparison
ROUTES: -
ROUTE_FOR: -
EDGE: XI.1.3.1 | sources/paper_v2.tex#HopfRepRibbon-two-sided-duality@L393-L431 | Keep the proved evaluation, coevaluation and triangles on the prescribed s-side.
EDGE: Lecture.4#opposite-dual | sources/paper_v2.tex#HopfRepRibbon-two-sided-duality@L402-L405 | Use the opposite contragredient for the second pairing.
EDGE: Lecture.4#pivotal-comparison | sources/paper_v2.tex#HopfRepRibbon-two-sided-duality@L444-L464 | The p_V comparison relates the chosen dualities through the bidual; the passage describes their ribbon compatibility.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.FiniteProjectiveRep.contragredientRightDual, Turaev94.FiniteProjectiveRep.rigidCategory, Turaev94.Providers.HopfRepRibbon.result
LEAN_NOTE: The chosen right dual uses the antipode. Braiding supplies the left pairing on the same object.
NOTE: SOURCE_GAP: XI.1.3.1 proves only the s-side pairing. The lecture states the opposite action and its relation to the pivotal comparison without verifying opposite evaluation/coevaluation equivariance, both opposite triangles, or the compatibility of the two choices with the packaged ribbon structure. These are obligations, not extra premises.

NODE: HopfModular#opposite-dual-closure
KIND: application
TITLE: Restrict the opposite duality to quasidominated modules
STATEMENT_SOURCE: sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L463-L467
PROOF_SOURCE: sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L465-L479
CONTRACT_ID: HopfModular#opposite-dual-closure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (A,{Vᵢ}) a modular Hopf algebra; V is a quasidominated finite projective representation.
SOURCE_QUANTIFIERS: For every V admitted by the full quasidominated subcategory.
SOURCE_CONCLUSION: The opposite dual representation is again quasidominated, and the restricted two-sided duality retains the specified s-side evaluation.
CONSTANT_SCOPE: The ambient dual structures and the fixed color family must work for all admitted V.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: XI.5.3.1#dual, HopfRepRibbon#two-sided-duality, Lecture.4#pivotal-comparison, XI.4.3#quasidomination
ROUTES: -
ROUTE_FOR: -
EDGE: XI.5.3.1#dual | sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L471-L479 | The printed argument shows closure for the chosen s-side dual.
EDGE: HopfRepRibbon#two-sided-duality | sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L465-L471 | The full subcategory is to inherit both pairings on the same objects as in the ambient rigid category.
EDGE: Lecture.4#pivotal-comparison | sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L465-L479 | Identifying the two restricted dual objects can use the pivotal comparison, rather than assuming closure for the s⁻¹-side.
EDGE: XI.4.3#quasidomination | sources/turaev94_ch11.md#HopfModular-opposite-dual-closure@L473-L479 | Transport a finite factorization of the identity through an A-linear isomorphism to the other dual.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: PROVED
LEAN_REF: Turaev94.RibbonSubcategory.rightDual, Turaev94.RibbonSubcategory.rigidCategory, Turaev94.Providers.HopfModular.result
LEAN_NOTE: The restricted right dual lies in the subcategory. Its braiding supplies the left pairing on that object.
NOTE: SOURCE_GAP: XI.5.3.3 checks V* for the s-action only. The second dual can be compared via φ↦φ∘ρ(g) from the s-action to the s⁻¹-action, using s(a)g=g s⁻¹(a). Neither this comparison nor the transport of the restricted opposite pairing appears in the printed proof.

## Lecture and convention bridges

NODE: Lecture.6#signature-moves
KIND: step
TITLE: Signature and component count for standard Kirby moves
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.6-signature-moves@L599-L605
PROOF_SOURCE: sources/paper_v2.tex#Lecture.6-signature-moves@L599-L615
CONTRACT_ID: Lecture.6#signature-moves
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L carries integer framings; a move is a framed handle slide or insertion/deletion of a split unknot of framing ε=±1.
SOURCE_QUANTIFIERS: For each move on an m-component L, for each ε when stabilizing
SOURCE_CONCLUSION: For a slide (m,σ) is unchanged; split insertion gives (m+1,σ+ε) and deletion reverses it.
CONSTANT_SCOPE: The sign ε is the framing of the inserted component.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: II.2.1#signature
ROUTES: -
ROUTE_FOR: -
EDGE: II.2.1#signature | sources/paper_v2.tex#Lecture.6-signature-moves@L601-L605 | Use the linking form with diagonal framings, off-diagonal linking and σ=σ₊−σ₋.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The lecture identifies the linking matrix, signature and generators, and says stabilization changes signature. It gives no framed band-sum congruence calculation for a slide. A split ε-component contributes a single [ε] block. II.3.2 separately records the effects for its own generators.

NODE: Lecture.2.3#forward-moves
KIND: step
TITLE: Forward Kirby moves on framed links
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.2.3-forward-moves@L104-L114
PROOF_SOURCE: sources/turaev94_ch2.md#Lecture.2.3-forward-moves@L324-L333
CONTRACT_ID: Lecture.2.3#forward-moves
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Integral-framed links L and L′ in the oriented three-sphere are related by framed isotopy, framed handle slides or insertion/deletion of a split ±1-framed unknot.
SOURCE_QUANTIFIERS: For every finite chain of these moves between two links.
SOURCE_CONCLUSION: The surgeries on L and L′ are orientation-preservingly homeomorphic. Line 114 identifies the slide as a framed band sum and states equivalence with Turaev’s move system on links.
CONSTANT_SCOPE: No scalar or rank is chosen.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The lecture states the forward direction at 104–106. II.3.1 identifies the equivalence of the two link move systems and cites [Rolf] for forward preservation by the Fenn–Rourke generators. The converse has a separate coverage record.

NODE: Lecture.2.3#relative-generators
KIND: step
TITLE: Carrying a colored graph through a change of surgery generators
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.2.3-relative-generators@L617-L622
PROOF_SOURCE: sources/turaev94_ch2.md#Lecture.2.3-relative-generators@L338-L340
CONTRACT_ID: Lecture.2.3#relative-generators
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Two presentations, each consisting of an integral-framed link and a disjoint closed v-colored ribbon graph, differ by a geometric slide, framed isotopy or split stabilization on the presentation.
SOURCE_QUANTIFIERS: For each such move and its inverse, with the assigned band, annulus and coupon colors.
SOURCE_CONCLUSION: The oriented surgered pairs with their colored graphs are homeomorphic. Their presentations can therefore be compared by the generalized moves of II.3.1.
CONSTANT_SCOPE: This is a geometric comparison, independent of a chosen rank.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Lecture.2.3#forward-moves, II.3.1#moves, II.3.1#pair-calculus
ROUTES: -
ROUTE_FOR: -
EDGE: Lecture.2.3#forward-moves | sources/paper_v2.tex#Lecture.2.3-relative-generators@L114-L114 | Use the forward band-sum and split-unknot comparison on the underlying surgery links.
EDGE: II.3.1#moves | sources/turaev94_ch2.md#Lecture.2.3-relative-generators@L338-L338 | Specify the relative moves away from coupons, including the graph strands and colors that must be transported.
EDGE: II.3.1#pair-calculus | sources/turaev94_ch2.md#Lecture.2.3-relative-generators@L338-L340 | Once the homeomorphism of colored pairs is supplied, apply the relative presentation theorem to compare them by generalized moves.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The lecture compares the generators on bare links at 114 and states the pair invariant at 622. Neither passage lifts its framed band sum to a homeomorphism carrying the embedded colored graph with its framing and coupon labels. II.3.1 proves preservation for its own relative generators and cites the relative converse.

NODE: Lecture.6#normalized-moves
KIND: step
TITLE: Weighted sums and signature normalization under Kirby moves
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.6-normalized-moves@L599-L622
PROOF_SOURCE: sources/turaev94_ch2.md#Lecture.6-normalized-moves@L408-L450
CONTRACT_ID: Lecture.6#normalized-moves
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix a modular category over K and a rank D. For each framed surgery link with a disjoint closed v-colored graph, let B denote the Kirby-color weighted evaluation of the pair.
SOURCE_QUANTIFIERS: For each geometric slide or split stabilization in a given chain and for every carried graph, including the empty graph.
SOURCE_CONCLUSION: The scalar Δ^σ D^(−σ−m−1) B is constant. A slide leaves B fixed. Inserting a split component of framing −1 multiplies B by Δ, and insertion with framing +1 multiplies B by D²Δ⁻¹. Deletions give the inverse factors.
CONSTANT_SCOPE: D and Δ are fixed units in K. The component count m and signature σ are integers for the current presentation.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Lecture.2.3#relative-generators, II.2.3.2, Lecture.6#signature-moves, ModularUnits
ROUTES: -
ROUTE_FOR: -
EDGE: Lecture.2.3#relative-generators | sources/paper_v2.tex#Lecture.6-normalized-moves@L617-L622 | Identify the colored pairs before applying the pair invariant to the two presentations.
EDGE: II.2.3.2 | sources/paper_v2.tex#Lecture.6-normalized-moves@L617-L622 | Apply the normalized Chapter II invariant to those presentations of the same oriented colored pair.
EDGE: Lecture.6#signature-moves | sources/paper_v2.tex#Lecture.6-normalized-moves@L599-L615 | Compare (m,σ) on the two sides. For a split insertion the changes (1,±1) determine the ratio of normalizers.
EDGE: ModularUnits | sources/paper_v2.tex#Lecture.6-normalized-moves@L607-L615 | Cancel the unit normalizers to recover the weighted slide and the two distinct stabilization factors.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Line 599 asserts the weighted slide for the Kirby color. The two insertion factors follow by comparing the displayed normalizations before and after the move.

NODE: Lecture.4#opposite-dual
KIND: application
TITLE: Opposite contragredient action in ribbon Hopf representations
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.4-opposite-dual@L393-L405
PROOF_SOURCE: sources/paper_v2.tex#Lecture.4-opposite-dual@L397-L405
CONTRACT_ID: Lecture.4#opposite-dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A is quasitriangular over K and V is a finite projective representation.
SOURCE_QUANTIFIERS: For every V, a∈A, φ∈Hom_K(V,K) and x∈V.
SOURCE_CONCLUSION: The other-sided dual has underlying linear dual with action (aφ)(x)=φ(s⁻¹(a)x); the dual using s retains evaluation V*⊗V→K.
CONSTANT_SCOPE: In this application s⁻¹ is the inverse of the antipode of this same A.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: HopfDrinfeld, XI.1.3#dual-action
ROUTES: -
ROUTE_FOR: -
EDGE: HopfDrinfeld | sources/paper_v2.tex#Lecture.4-opposite-dual@L403-L405 | Specialization to a quasitriangular Hopf algebra supplies the bijectivity required by the second formula.
EDGE: XI.1.3#dual-action | sources/paper_v2.tex#Lecture.4-opposite-dual@L397-L405 | Distinguish the action using s on the already specified side from the inverse-antipode action on the other side.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: Lecture.4#pivotal-comparison
KIND: claim
TITLE: Pivotal comparison with the double dual
STATEMENT_SOURCE: sources/paper_v2.tex#Lecture.4-pivotal-comparison@L433-L451
PROOF_SOURCE: sources/paper_v2.tex#Lecture.4-pivotal-comparison@L433-L461
CONTRACT_ID: Lecture.4#pivotal-comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A is a ribbon Hopf algebra and V is a finite projective representation (the displayed lecture computation is in finite dimension).
SOURCE_QUANTIFIERS: For every V and all a,x,φ.
SOURCE_CONCLUSION: With g=uv one has s²(a)=gag⁻¹ and p_V(x)(φ)=φ(gx) defines an A-linear isomorphism V→V** for the repeated s-dual. The plain evaluation j_V(x)(φ)=φ(x) transforms by s².
CONSTANT_SCOPE: g depends solely on the ribbon Hopf data; V** here means twice the same s-contragredient.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: HopfDrinfeld, XI.3.1, XI.1.3#dual-action, XI.1.3#canonical
ROUTES: -
ROUTE_FOR: -
EDGE: HopfDrinfeld | sources/paper_v2.tex#Lecture.4-pivotal-comparison@L444-L459 | The same invertible u implements s².
EDGE: XI.3.1 | sources/paper_v2.tex#Lecture.4-pivotal-comparison@L444-L459 | The invertible central v preserves the same conjugation for g=uv.
EDGE: XI.1.3#dual-action | sources/paper_v2.tex#Lecture.4-pivotal-comparison@L438-L442 | Twice applying the s-action converts a⋅j_V(x) into j_V(s²(a)x).
EDGE: XI.1.3#canonical | sources/paper_v2.tex#Lecture.4-pivotal-comparison@L433-L451 | Over a general ring finite projectivity gives the ordinary bidual identification used to convert j_V∘ρ(g) to an isomorphism.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: codex-extractor-s1
REVIEWER: codex-slice-reviewer-01a23cab91
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The computation proves intertwining. The source does not check monoidal coherence of the family p_V in this passage.

## Topology dashboard

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **231**
* Frozen anchors: **16**
* Versioned statement contracts: **231**
* Total edges: **603**
* Root-closure nodes: **231**
* Dependency leaves in root closure: **18**
* Assumption boundary leaves: **0**
* External boundary leaves: **7**
* Alternative routes: **6**
* Topology review queue: **0**
* Explicit source gaps: **31**
* Coverage items: **1075**; excluded: **242**

### Roots

* `RibbonTangleCompleteness` [REVIEWED; frozen] — contract `RibbonTangleCompleteness@1`
* `KirbyInvariance` [REVIEWED; frozen] — contract `KirbyInvariance@1`
* `ModularGroup` [REVIEWED; frozen] — contract `ModularGroup@1`
* `ModularSemisimpleVerlinde` [REVIEWED; frozen] — contract `ModularSemisimpleVerlinde@1`
* `ModularVerlinde` [REVIEWED; frozen] — contract `ModularVerlinde@1`
* `HopfYangBaxter` [REVIEWED; frozen] — contract `HopfYangBaxter@1`
* `HopfDrinfeld` [REVIEWED; frozen] — contract `HopfDrinfeld@1`
* `HopfRepRibbon` [REVIEWED; frozen] — contract `HopfRepRibbon@1`
* `HopfQuasimodular` [REVIEWED; frozen] — contract `HopfQuasimodular@1`
* `HopfModular` [REVIEWED; frozen] — contract `HopfModular@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `I.1.1` [REVIEWED] — Strict monoidal operations and equations
* `I.1.1#coherence` [REVIEWED] — Mac Lane coherence and strictification
* `I.2.1` [REVIEWED] — Directed ribbon graphs and boundary-preserving isotopy
* `I.4.8#reidemeister` [REVIEWED] — Framed Reidemeister theorem for tangle diagrams
* `I.4.9#rotation-topology` [REVIEWED] — Loops of coupon frames
* `II.2.1#nullity` [REVIEWED] — Nullity of the real surgery form equals the first Betti number
* `II.2.1#signature` [REVIEWED] — Signature of the real intersection form of the surgery trace
* `II.2.2#euclidean-representatives` [REVIEWED] — Pass from a closed graph in the three-sphere to Euclidean representatives
* `II.3.1#moves` [REVIEWED] — Generalized +1 moves and split −1 moves of colored surgery pairs
* `II.3.1#pair-calculus` [REVIEWED] — Relative Kirby calculus for a graph in a closed oriented 3-manifold
* `II.3.9#SL-presentation` [REVIEWED] — Standard two-generator presentation of SL(2,ℤ)
* `II.4.5.2#multiplicity-identity` [REVIEWED] — Derivation of the modular multiplicity identity (4.5.e)
* `Lecture.2.3#forward-moves` [REVIEWED] — Forward Kirby moves on framed links
* `XI.1.1` [REVIEWED] — Hopf algebra axioms
* `XI.1.1#anti` [REVIEWED] — Antipode reverses multiplication
* `XI.1.3#canonical` [REVIEWED] — Canonical finite-projective tensor and its transfer identity
* `XI.2.2#drinfeld-proposition` [REVIEWED] — Drinfel’d’s identities for u
* `XI.5.1#simple` [REVIEWED] — Simple finite-rank module and scalar endomorphisms

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `I.1.1#coherence` [REVIEWED] — Mac Lane coherence and strictification
* `I.4.8#reidemeister` [REVIEWED] — Framed Reidemeister theorem for tangle diagrams
* `I.4.9#rotation-topology` [REVIEWED] — Loops of coupon frames
* `II.3.1#pair-calculus` [REVIEWED] — Relative Kirby calculus for a graph in a closed oriented 3-manifold
* `II.3.9#SL-presentation` [REVIEWED] — Standard two-generator presentation of SL(2,ℤ)
* `XI.1.1#anti` [REVIEWED] — Antipode reverses multiplication
* `XI.2.2#drinfeld-proposition` [REVIEWED] — Drinfel’d’s identities for u

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `HopfDrinfeld#bijective` [REVIEWED] — Recover bijectivity of the antipode from its square
* `HopfModular#opposite-dual-closure` [REVIEWED] — Restrict the opposite duality to quasidominated modules
* `HopfModular#scalar-faithfulness` [REVIEWED] — Faithfulness of the scalar action on each modular Hopf color
* `HopfRepRibbon#two-sided-duality` [REVIEWED] — Assemble both duality pairings on finite projective representations
* `HopfYangBaxter#leg-identity` [REVIEWED] — Pass from the coproduct identities to the triple product
* `I.2.3#collar-transport` [REVIEWED] — Transport of the graph construction to the frozen carriers
* `I.2.3#juxtapose` [REVIEWED] — Unlinked juxtaposition descends to the tensor product
* `I.2.3#stack` [REVIEWED] — Stacking descends to composition
* `I.2.5#normalized-uniqueness` [REVIEWED] — Uniqueness on fixed homs and normalized diagram values
* `I.2.9#isomorphic-color` [REVIEWED] — Replace an annulus color by an isomorphic object
* `I.2.9.2` [REVIEWED] — Erase a unit-colored annulus or band
* `I.3.1#compose-tensor` [REVIEWED] — Composition and tensor of realized words
* `I.3.1#generic` [REVIEWED] — Generic height and horizontal slicing
* `I.3.2#relations` [REVIEWED] — Eight geometric tangle relations
* `I.3.5#coherent-evaluation` [REVIEWED] — Coherent evaluation for a general target
* `I.4.6#classify` [REVIEWED] — Classification of generic planar deformations
* `I.4.8#normal-realization` [REVIEWED] — Realize arbitrary normal words by generic diagrams
* `I.4.9#cross-coupon` [REVIEWED] — Horizontal coupon motions and pushes across coupons
* `I.4.9#horizontal` [REVIEWED] — Reduce coupon isotopy to horizontal bases and integral turns
* `II.1.4#degenerate-scalars` [REVIEWED] — Zero-ring boundary of deductions using dual-index separation
* `II.1.4#transport` [REVIEWED] — Transport of ribbon and color data across strictification
* `II.1.9.1` [REVIEWED] — Linearity of dualization and ribbon trace
* `II.2.1#nullity` [REVIEWED] — Nullity of the real surgery form equals the first Betti number
* `II.2.2#euclidean-representatives` [REVIEWED] — Pass from a closed graph in the three-sphere to Euclidean representatives
* `II.3.6#vacuum` [REVIEWED] — Select the unit channels in the graphical contraction
* `II.4.5.2#multiplicity-identity` [REVIEWED] — Derivation of the modular multiplicity identity (4.5.e)
* `KirbyInvariance#projections` [REVIEWED] — Existence and compatibility of colored surgery projections
* `Lecture.2.3#relative-generators` [REVIEWED] — Carrying a colored graph through a change of surgery generators
* `Lecture.6#signature-moves` [REVIEWED] — Signature and component count for standard Kirby moves
* `SurgeryNormalization#sliced-formula` [REVIEWED] — Interpret the presentation formula on the sliced-diagram carrier
* `XI.4.3.2#separate` [REVIEWED] — Separate isomorphic quotient colors over a nonzero ring
<!-- END PROOF DEPGRAPH GENERATED -->
