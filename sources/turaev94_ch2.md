Each isotopy of type (ii) may be presented as a composition of isotopies of type (i) and isotopies relating the left-hand and right-hand sides of the equality in Figure 3.2. See, for example, Figure 4.17.

![](images/b05e657d828dab6155ce11da44edee435ac61e0c14ad0db9beb4b2117076721f.jpg)  
Figure 4.17

Isotopies of graph diagrams of type (i) may be presented as compositions of the following transformations: (iii) ambient isotopies in $\mathbb { R } \times [ 0 , 1 ]$ keeping the bases of coupons horizontal, (iv) the Reidemeister moves described in Sections 4.4, 4.5, 4.7, proceeding far away from coupons, and (v) isotopies which push a strand of the diagram over or under a coupon. If this strand is oriented downwards then the isotopy of type (v) is the one shown in Figure 3.1. If the strand in question is oriented upwards then the isotopy of type (v) may be presented as a composition of isotopies of types (iii), (iv), and isotopies shown in Figure 3.1. An example of such a decomposition is given in Figure 4.18. We conclude that diagrams of isotopic ribbon graphs may be related by a sequence of transformations of types (iii), (iv), and the transformations shown in Figures 3.1 and 3.2. Using this fact, we prove Lemma 3.4 by repeating the proof of Lemma 3.3 with obvious changes.

![](images/e8daf00083efd19c4c20bf4ced73978634bdf28cf0fc4d6eea6fd5e5a7ba2cf6.jpg)  
Figure 4.18

## Notes

Section 1. The notion of a braiding in a monoidal category was introduced by Joyal and Street [JS1]{[JS3]. The deˇnition of a twist in a braided category was given by Shum [Sh]. These authors use the term balanced tensor category for a monoidal category with braiding and twist and the term tortile tensor category for a monoidal category with braiding, twist, and compatible duality.

In the theory of Hopf algebras the structures parallel to braiding and twist were introduced by Drinfel'd [Dr1], [Dr2], Jimbo [Ji1], and Reshetikhin and Turaev [RT1]. Hopf algebras with these structures are called quasitriangular and ribbon Hopf algebras (fo precise deˇnitions, see Chapter XI). To conform with this terminology we prefer the term ribbon category to other existing terms.

Duality in monoidal categories has been discussed by several authors (see [KeL], [FY1], [JS1]{[JS3]). The treatment given here follows [JS2]. The deˇnition of the trace generalize the one given in [KeL], [FY1].

The graphical notation for tensors over the Lie algebra $s l _ { 2 } ( \mathbb { C } )$ was ˇrst used by Penrose [Pe]. For a concise but fascinating discussion of the history of this calculus, see the introduction to [JS3]. It should be remarked that the modern art of playing with plane diagrams has been strongly in"uenced by the work of Louis Kauffman, cf. Chapter XII.

Section 2. The categories of graphs and tangles were invented by Yetter [Ye1] (see also Freyd and Yetter [FY1], [FY2]) and independently by the author, see [Tu6].

Theorem 2.5 is a generalized version of the main result of [RT1].

Sections 3 and 4. The idea to describe the categories of graphs and tangles via generators and relations is due to Yetter [Ye1] and the author [Tu6]. Here we follow [Tu6].

## Chapter II Invariants of closed 3-manifolds

## 1. Modular tensor categories

1.0. Outline. As we know, ribbon categories give rise to invariants of links in Euclidean 3-space. Unfortunately, they are far too general to yield similar invariants of links in arbitrary 3-manifolds. This leads us to a concept of modular category which is the key algebraic concept of this monograph. In Sections 2 and 3 we shall see that modular categories give rise to invariants of closed oriented 3- manifolds and links in such manifolds. Moreover, as we show in Chapter IV, modular categories give rise to 3-dimensional TQFT's.

Here we deˇne modular categories and discuss their elementary properties. Modular categories are ribbon categories satisfying several extra conditions. The most important conditions are (i) a rudimentary additivity condition (we want to add morphisms with the same source and target but need neither images or kernels of morphisms nor direct sums of objects) and (ii) existence of a ˇnite number of simple objects which in a sense dominate the category. The simple objects play here the role of irreducible modules in the representation theory, the domination replaces usual decompositions of modules into direct sums of irreducible modules. The reader should pay attention to the non-degeneracy axiom which will be crucial in Section 3.

1.1. Ab-categories. A category $\mathcal { V }$ is said to be an Ab-category if for any pair of its objects V; W, the set Hom(V; W) of ${ \mathcal { V } } .$ -morphisms $V  W$ is an additive abelian group and the composition of morphisms is bilinear (cf. [Ma2]; Ab-categories are also called pre-abelian categories). For example, the category of modules over a commutative ring with the usual addition of homomorphisms is an Ab-category. Speaking about monoidal Ab-categories we shall always assume that the tensor product of morphisms is bilinear.

Let $\mathcal { V }$ be a monoidal Ab-category. The composition of morphisms, considered as multiplication in End(&) = Hom(&; &), renders this abelian group a ring with unit $\operatorname { i d } _ { \mathbb { 1 } }$ . According to the results of Section I.1.5 this ring is commutative. It is called the ground ring of $\mathcal { V }$ and denoted by $K _ { \mathcal { V } }$ or by $K$ .

For any objects V; W of $\mathcal { V } .$ , the abelian group Hom(V; W) acquires the structure of a left K-module by the formula $k f = k \otimes f$ where $k \in K = \operatorname { E n d } ( \mathbb { 1 } )$ ) and $f \in$ Hom(V; W). This K-linear structure is compatible with composition of morphisms in $\mathcal { V }$ in the sense that this composition is K-bilinear. Indeed,

$$
(k f) \circ g = (k \otimes f) (\mathrm{id} _ {\mathbb {1}} \otimes g) = k \otimes f g = k (f \circ g)
$$

and similarly $f \circ k g = k ( f \circ g )$

It follows from the associativity of the tensor product that the tensor product of two morphisms in $\mathcal { V }$ is K-linear with respect to the ˇrst factor. The K-linearity with respect to the second factor is equivalent to the equality $k \otimes \mathrm { i d } _ { V } = \mathrm { i d } _ { V } \otimes k$ for every $k \in K$ and every object $V$ of $\mathcal { V }$ . It seems that there is no reason for this equality to hold for general monoidal Ab-categories. However, in the case which will be of interest to us, i.e., the case where $\mathcal { V }$ is a ribbon category, the equality $k \otimes \mathrm { i d } _ { V } = \mathrm { i d } _ { V } \otimes k$ is satisˇed. This follows from the naturality of the braiding $c$ in $\mathcal { V }$ and the formula $c _ { \ P _ { \_ V } } = \operatorname { i d } _ { V }$ . Thus, in the case of ribbon Ab-categories both composition and tensor product of morphisms are bilinear with respect to the module structure on the sets of morphisms.

Combining the deˇnition of Ab-category with the deˇnitions of Section I.1 we come to the notion of a ribbon Ab-category. This is a monoidal Ab-category equipped with braiding, twist, and compatible duality. For example, both categories constructed in Section I.1.7 (with the obvious additive structure on the sets of morphisms) are ribbon Ab-categories.

1.2. Simple objects. Let $\mathcal { V }$ be a ribbon Ab-category. For any $k \in K$ and any object V of $\mathcal { V }$ , the morphism $k \otimes \operatorname { i d } _ { V } : V \to V$ is called multiplication by $k$ in V. An object V of $\mathcal { V }$ is said to be simple if the formula $k \mapsto k \otimes \mathrm { i d } _ { V }$ deˇnes a bijection $K  \operatorname { E n d } ( V )$ . For example, the unit object & is simple.

Here is a convenient characterization of simple objects: an object V of $\mathcal { V }$ is simple if and only if End(V) is a free K-module of rank 1. Indeed, if V is simple then $\operatorname { E n d } ( V ) \simeq K$ with the generator id . Conversely, if End $( V ) \simeq K$ with a free generator x then $\mathrm { i d } _ { V } = k x$ and $x ^ { 2 } = k ^ { \prime } x$ with $k , k ^ { \prime } \in K$ . Hence $x = \mathrm { i d } _ { V } x = k x ^ { 2 } = k k ^ { \prime } x$ . Therefore k is invertible in K and $\mathrm { i d } _ { V }$ is a free generator of End(V).

It is easy to see that an object isomorphic or dual to a simple object is also simple. The tensor product of simple objects may be non-simple, for instance, this is usually the case in the categories of representations of quantum groups (see Chapter XI).

1.3. Domination. In the representation theory of algebras one is often concerned with decompositions of modules into direct sums of irreducible modules. In the setting of ribbon categories it is tempting to decompose objects into direct sums of simple objects. However, in general, ribbon categories do not admit direct sums. It turns out that instead of decompositions of objects in direct sums we may decompose their identity endomorphisms. This leads to the following notion of domination.

Let $\{ V _ { i } \} _ { i \in I }$ be a family of objects of a ribbon Ab-category $\mathcal { V } .$ . An object V of $\mathcal { V }$ is dominated by the family $\{ V _ { i } \} _ { i \in I }$ if there exist a ˇnite set $\{ V _ { i ( r ) } \} _ { r }$ of objects of this family (possibly with repetitions which means that the same object may appear several times) and a family of morphisms $\{ f _ { r } : V _ { i ( r ) } \to V , g _ { r } : V \to V _ { i ( r ) } \}$ r such that

$$
\mathrm{id} _ {V} = \sum_ {r} f _ {r} g _ {r}.\tag{1.3.a}
$$

(Here $i ( r ) \in I$ for all $r . )$ The deˇnition of domination may be reformulated as follows: V is dominated by $\{ V _ { i } \} _ { i \in I }$ if the images of the pairings

$$
\{(g, f) \mapsto f g: \operatorname{Hom} (V, V _ {i}) \otimes_ {K} \operatorname{Hom} (V _ {i}, V) \to \operatorname{End} (V) \} _ {i \in I}
$$

additively generate End(V).

In the case where the category $\mathcal { V }$ admits direct sums it is easy to show that $V$ is dominated by the family $\{ V _ { i } \} _ { i \in I }$ if and only if for some object $W$ of $\mathcal { V } .$ , the direct sum $V \oplus W$ splits as a direct sum of a ˇnite number of objects from this family (possibly with multiplicities). We shall not use this fact and shall never require ribbon categories at hand to admit direct sums.

1.4. Modular categories. A modular category is a pair consisting of a ribbon Ab-category $\mathcal { V }$ and a ˇnite family $\{ V _ { i } \} _ { i \in I }$ of simple objects of $\mathcal { V }$ satisfying the following four axioms.

(1.4.1) (Normalization axiom). There exists $0 \in I$ such that $V _ { 0 } = \mathbb { 1 }$

(1.4.2) (Duality axiom). For any $i \in I$ , there exists $i ^ { * } \in I$ such that the object $V _ { i ^ { * } }$ is isomorphic to $( V _ { i } ) ^ { * }$

(1.4.3) (Axiom of domination). All objects of $\mathcal { V }$ are dominated by the famil $\{ V _ { i } \} _ { i \in I }$

To formulate the next and last axiom we need some notation. For $i , j \in I$ , set

$$
\dim (i) = \dim (V _ {i}) \in K \text { and } S _ {i, j} = \operatorname{tr} (c _ {V _ {j}, V _ {i}} \circ c _ {V _ {i}, V _ {j}}) \in K
$$

where K is the ground ring of $\mathcal { V }$ . In view of Lemma I.1.5.1 we have $S _ { i , j } = S _ { j , i } .$ (This is also clear from the geometric interpretation of $S _ { i , j }$ as the invariant of the Hopf link shown in Figure I.2.12 where $V = V _ { i } , W = \dot { V _ { i } } . )$ Thus, ${ \cal { S } } = [ S _ { i , j } ] _ { i , j \in I }$ is a symmetric square matrix over $K$ . Note that

$$
S _ {0, i} = S _ {i, 0} = \operatorname{tr} (\mathrm{id} _ {V _ {i}}) = \dim (i).
$$

(1.4.4) (Non-degeneracy axiom). The square matrix ${ \cal { S } } = [ { \cal { S } } _ { i , j } ] _ { i , j \in I }$ is invertible over K.

This completes the list of axioms for modular categories. For the sake of brevity, we shall sometimes denote the modular category $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ simply by ${ \mathcal { V } } .$ . The (ˇnite) set I will be denoted by $I \ L _ { \mathcal { V } }$

Since the ring K is commutative, the non-degeneracy axiom amounts to saying that det(S) is invertible in K. Note an important implication of this axiom often used below. It follows from the result of Exercise I.2.9.6 that all terms of the i-th row of the matrix S are divisible by dim(i). Therefore, det(S) is divisible by dim(i). The invertibility of S implies that dim(i) is invertible in K for all $i \in I$ Of course, if K is a ˇeld then the invertibility of an element $a \in K$ means just that $a \neq 0$

Note that if the objects $V _ { i } , V _ { j }$ were isomorphic then the i-th and j -th rows of S would be equal. By the non-degeneracy axiom, the objects $V _ { i } , V _ { j }$ with distinct $i , j$ are not isomorphic. This implies that there is exactly one $0 \in I$ such that $V _ { 0 } = \mathbb { 1 }$ and that for any $i \in I$ , there exists exactly one $i ^ { * } \in I$ such that $V _ { i ^ { * } }$ is isomorphic to $( V _ { i } ) ^ { * }$ . The formula $i \mapsto i ^ { * }$ deˇnes an involution in I. Corollary I.2.6.2 implies that $0 ^ { * } = 0$

A modular category is called strict if its underlying monoidal category is strict. The coherence theorem of MacLane establishing equivalence of any monoidal category to a certain strict monoidal category works in the setting of modular categories as well. Therefore, without loss of generality we may restrict ourselves to strict modular categories. In the sequel, by modular category we mean a strict modular category unless explicitly stated to the contrary.

Though we are not yet prepared to study deep properties of modular categories we may apply the technique of Chapter I to establish the following analogue of the Schur lemma.

1.5. Lemma. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a modular category. For any distinct j ; $r \in { I } _ { : }$ we have Hom $( V _ { j } , V _ { r } ) = 0$

Proof. For $i \in I$ , consider the v-colored ribbon graph $H _ { j } ^ { i }$ presented by the diagram in Figure 1.1. (Here and in the ˇgures to follow the symbols $i , j , \dots$ : stand for $V _ { i } , V _ { j } , \ldots )$ Since the object $V _ { j }$ is simple, the operator invariant $F ( H _ { i } ^ { i } ) : V _ { j }  V _ { j }$ is multiplication by a certain $x ( i , j ) ~ \in ~ K$ . Hence tr $( F ( H _ { i } ^ { i } ) ) = x ( i , j )$ dim(j ). Corollary I.2.7.1 and the geometric interpretation of $S _ { i , j }$ given above imply tha $\mathrm { t r } ( F ( H _ { j } ^ { i } ) ) = S _ { i , j }$ . Therefore

$$
x (i, j) = S _ {i, j} (\dim (j)) ^ {- 1}.\tag{1.5.a}
$$

Let $f \in { \mathrm { H o m } } ( V _ { j } , V _ { r } )$ . Denote by $\Gamma _ { f }$ the v-colored ribbon graph presented in Figure I.1.1 where $V = V _ { j }$ and $W = V _ { r }$ . It is obvious that the v-colored ribbon (1,1)-graphs $\Gamma _ { f ^ { \mathrm { O } } } H _ { j } ^ { i }$ and $H _ { r } ^ { i } \circ \Gamma _ { f }$ are isotopic. Therefore their operator invariants are equal, i.e.,

$$
S _ {i, j} (\dim (j)) ^ {- 1} f = S _ {i, r} (\dim (r)) ^ {- 1} f.\tag{1.5.b}
$$

![](images/020a7d6a99d32875ba25d51c21b91ef1cb11536b4b285a2a688f91458f6643f8.jpg)  
Figure 1.1

Since S is invertible and $j \neq r$ there exist certain $\{ S _ { i } ^ { \prime } \} _ { i \in I } \in K$ such that $\sum _ { i } S _ { i , j } S _ { i } ^ { \prime }$ $\ c = ~ 1$ and $\textstyle \sum _ { i } S _ { i , r } S _ { i } ^ { \prime } = 0$ : Multiplying formula (1.5.b) by $S _ { i } ^ { \prime }$ and summing up over all $\textit { i } \in \textit { I }$ we get $( \dim ( j ) ) ^ { - 1 } f = 0$ . Therefore $f = 0$ . This shows that Hom $( V _ { j } , V _ { r } ) = 0$

1.6. Elements and $\Delta$ of K. To deˇne invariants of 3-manifolds associated with a modular category $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ we shall need an element $\mathcal { D }$ of the ground ring $K = K _ { \mathcal { V } }$ such that

$$
\mathscr {D} ^ {2} = \sum_ {i \in I} (\dim (i)) ^ {2}.\tag{1.6.a}
$$

Each such element of K is called a rank of ${ \mathcal { V } } .$ . In general, $\mathcal { D }$ may not exist and if it exists it may be non-unique. (For instance, if is a rank of $\mathcal { V }$ then $- \mathcal { D }$ is also a rank of $\mathcal { V } . )$ The 3-manifold invariant deˇned below depends on the choice of .

The existence of a rank is a technical condition which essentially does not reduce the range of our constructions. Indeed, we may always formally add to K an element satisfying (1.6.a). More exactly, set $\begin{array} { r } { \dot { \Sigma ^ { } } = \dot { \sum _ { i \in I } } ( \dot { \mathrm { d i m } } ( i ) \dot { ) } ^ { 2 } , \tilde { K } = } \end{array}$ $K [ x ] / ( x ^ { 2 } - \Sigma )$ , and pass to the category $\tilde { \mathcal { V } }$ which has the same objects as $\mathcal { V }$ but more morphisms: for any objects V; W of $\mathcal { V }$ , set

$$
\operatorname{Hom} _ {\tilde {\mathcal {V}}} (V, W) = \tilde {K} \otimes_ {K} \operatorname{Hom} _ {\mathcal {V}} (V, W)
$$

(with the obvious $\tilde { K }$ -bilinear extension of composition and tensor product). It is easy to verify that $\tilde { \mathcal { V } }$ is a modular category simultaneously with $\mathcal { V }$ and that $x \in { \tilde { K } }$ is its rank.

Besides the rank we shall need another element $\Delta = \Delta _ { \mathcal { V } }$ of K. In contrast to $\mathcal { D }$ it is uniquely determined by the modular category as follows. Since $V _ { i }$ is a simple object, the twist acts in $V _ { i }$ as multiplication by a certain $v _ { i } \in K$ . Since the twist acts via isomorphisms, $v _ { i }$ is invertible in K. The elements $\{ v _ { i } \} _ { i \in I }$ of K will be often used below. In geometric language, their role may be described as follows: when we insert one full right-hand twist in a band of a ribbon graph in $\mathbb { R } ^ { 3 }$ colored with $V _ { i }$ the operator invariant of this graph is multiplied by $v _ { i }$ . Set

$$
\Delta_ {\mathcal {V}} = \sum_ {i \in I} v _ {i} ^ {- 1} (\dim (i)) ^ {2} \in K.
$$

We shall show in Section 3 that $\Delta \mathfrak { r }$ and any rank of $\mathcal { V }$ are invertible in $K .$ .

1.7. Examples. We give here two \toy" examples of modular categories. For deeper examples, see Chapters XI and XII.

1. If K is a ˇeld then the ribbon category Proj(K) constructed in Section I.1.7.1 is modular. The set $\{ V _ { i } \} _ { i \in I }$ consists of one element K. The matrix S is the unit (1 1)-matrix.

2. Consider the ribbon category $\mathcal { V } ~ = ~ \mathcal { V } ( G , K , c , \varphi )$ constructed in Section I.1.7.2. Endow $\mathcal { V }$ with the family $\{ V _ { i } \} _ { i \in I }$ consisting of all objects of this category (they are all simple). Here $I = G$ . This category is modular if and only if G is a ˇnite group and the matrix $[ c ( g , h ) c ( h , g ) ] _ { g , h \in G }$ is invertible over $K$ Indeed, the axioms (1.4.1){(1.4.3) are straightforward. For any $g , h \in G$

$$
S _ {g, h} = c (g, h)   c (h, g)   \varphi (g)   \varphi (h) \in K.
$$

Therefore axiom (1.4.4) holds if and only if the matrix $[ c ( g , h ) c ( h , g ) ] _ { g , h \in G }$ is invertible over K. For example, if G is a ˇnite non-trivial abelian group and $c ( G , G ) = 1$ then this matrix is not invertible. This shows that axiom (1.4.4) is independent from the other axioms. If G is ˇnite and $K = \mathbb { C }$ then invertibility of S is equivalent to any of the following two conditions: (i) when g runs over G the homomorphism $h \mapsto c ( g , h ) c ( h , g ) : G \to \mathbb { C } ^ { * } \setminus \{ 0 \}$ runs over all group homomorphisms $G  \mathbb { C } ^ { * } ; ( \operatorname { i i } )$ for any $g \in G$ , there exists $h \in G$ such that $c ( g , h ) c ( h , g ) \neq 1$ . Thus, invertibility of S is equivalent to non-degeneracy of the symmetrized form c.

1.8. Remark. In the case where the ground ring is a ˇeld, the deˇnition of modular category may be reformulated in more invariant terms. It is easy to show that in this case any simple object V of $\mathcal { V }$ dominated by a ˇnite family of simple objects is actually isomorphic to one of them. Therefore in this case the family $\{ V _ { i } \} _ { i \in I }$ may be described as a set of representatives of the isomorphism classes of simple objects of $\mathcal { V } .$ . This shows that a modular category over a ˇeld K (considered up to choice of objects $\{ V _ { i } \} _ { i \in I }$ in their isomorphism classes) may be invariantly characterized as a ribbon Ab-category over K such that all objects are dominated by simple ones, the set I of isomorphism classes of simple objects is ˇnite, and axiom (1.4.4) is fulˇlled. The same remarks apply to a larger class of commutative rings K, namely, when the non-invertible elements of K form an additive subgroup of K.

1.9. Exercises. 1. Show that in any ribbon Ab-category the dualization of morphisms $f \mapsto f ^ { * }$ is linear over the ground ring K. Show that the trace of endomorphisms introduced in Section I.1.5 is linear over $K$

2. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a modular category. Show that the mirror category $\overline { { \mathcal { V } } }$ endowed with the same family of objects $\{ V _ { i } \} _ { i \in I }$ is a modular category. Any rank of $\mathcal { V }$ is a rank of $\overline { { \mathcal { V } } }$ and vice versa. The matrix $S$ determined by $( { \overline { { \mathcal { V } } } } , \{ V _ { i } \} _ { i \in I } )$ is equal to $[ S _ { i ^ { * } , j } ] _ { i , j \in I }$

## 2. Invariants of 3-manifolds

Fix a strict modular category $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ with ground ring K and rank ${ \mathcal { D } } \in K$

2.0. Outline. For every closed oriented 3-manifold M, we deˇne a K-valued invariant $\tau ( M ) = \tau _ { ( \mathcal { V } , \mathcal { D } ) } ( M ) \in K$ . This achieves one of the main goals of this book: a derivation of a homeomorphism invariant of 3-manifolds from any modular category. The remaining part of the book is, to a great extent, devoted to a study of this invariant from various viewpoints.

The construction of $\tau ( M )$ is based on a reduction to the theory of framed links in Euclidean 3-space. To this end we use the technique of surgery, well known in topology. We present M as the result of surgery on the 3-sphere $S ^ { 3 }$ along a framed link in $\mathbb { R } ^ { 3 } = S ^ { 3 } \setminus \{ \infty \}$ . This allows us to build up an invariant of M from invariants of this link corresponding to different colorings of its components by the simple objects $\{ V _ { i } \} _ { i \in I }$ . Similar constructions apply to v-colored ribbon graphs in M and yield their K-valued invariants.

2.1. Surgery on links in the 3-sphere. Let L be a framed link in $S ^ { 3 }$ with m components $L _ { 1 } , \ldots , L _ { m }$ (cf. Section I.2.1), the link $L$ is not assumed to be oriented or colored. Let U be a closed regular neighborhood of $L$ in $S ^ { 3 }$ . It consists of m disjoint solid tori $U _ { 1 } , \dots , U _ { m }$ whose cores are the corresponding components of $L$ . (A solid torus is a topological space homeomorphic to $S ^ { 1 } \times B ^ { 2 }$ where $B ^ { 2 }$ is the closed 2-disk.) For each $n = 1 , \ldots , m$ , we identify $U _ { n }$ with $S ^ { 1 } \times B ^ { 2 }$ so that $L _ { n }$ is identiˇed with $S ^ { 1 } \times 0$ where 0 is the center of $B ^ { 2 }$ and the given framing of $L _ { n }$ is identiˇed with a constant normal vector ˇeld on $S ^ { 1 } \times 0 \subset \joinrel  B ^ { 2 }$

Let $B ^ { 4 }$ be a closed 4-ball bounded by $S ^ { 3 }$ so that $U \subset S ^ { 3 } = \partial B ^ { 4 }$ . Let us glue m copies of the 2-handle $B ^ { 2 } \times B ^ { 2 }$ to $B ^ { 4 }$ along the identiˇcations $\{ U _ { n } = S ^ { 1 } \times B ^ { 2 } =$ $\partial \bar { B ^ { 2 } } \times B ^ { 2 } \} _ { n = 1 } ^ { m }$ . This gluing results in a compact connected 4-manifold denoted by $W _ { L }$ . The (closed connected) 3-manifold $\partial W _ { L }$ is formed by $S ^ { 3 } \ \backslash$ Int(U) and m copies of $B ^ { 2 } \times \partial B ^ { 2 }$ glued to $S ^ { 3 } \ \backslash$ Int $( U )$ along the boundary. We provide $\partial W _ { L }$ with the orientation extending the right-handed orientation in U. We say that the oriented 3-manifold $\partial W _ { L }$ is obtained by surgery on $S ^ { 3 }$ along $L$

The manifold $W _ { L }$ is easily seen to be orientable. We provide it with the orientation induced by the orientation of $\partial W _ { L }$ deˇned above. (We use everywhere the \outward vector ˇrst" convention. Thus, in any point of $\partial W _ { L }$ the orientation of $W _ { L }$ is determined by the tuple (a tangent vector directed outwards, a positive basis in the tangent space of $\partial W _ { L } ) )$ . The signature of $W _ { L }$ , i.e., the signature of the intersection form on $H _ { 2 } ( W _ { L } ; \mathbb { R } )$ will be denoted by $\sigma ( L )$ . If $L = \emptyset$ then, by deˇnition, $W _ { L } = B ^ { 4 }$ and $\sigma ( L ) = 0$

A classical theorem due to Lickorish [Li1] and Wallace [Wal] asserts that any closed connected oriented 3-manifold (considered up to degree 1 homeomorphisms) can be obtained by surgery on $S ^ { 3 }$ along a certain framed link. Essentially this follows from the elementary theory of handles and the theorem of V.A. Rokhlin asserting that every closed oriented 3-manifold bounds a compact oriented piecewise-linear 4-manifold.

2.2. Invariants of closed 3-manifolds. To combine surgery with the technique of Chapter I we have to pass from links in $S ^ { 3 } = \mathbb { R } ^ { 3 } \cup \{ \infty \}$ to links in $\mathbb { R } ^ { 3 }$ Fortunately, any link in $S ^ { 3 }$ may be deformed into $\mathbb { R } ^ { 3 }$ and isotopic links in $S ^ { 3 }$ give rise to isotopic links in R<sup>3</sup>. Therefore we may apply the invariant F to (colored framed oriented) links in $S ^ { 3 }$ . Similar remarks hold for ribbon (0,0)-graphs.

Now we are in a position to deˇne the invariant of 3-manifolds associated to $( \mathcal { V } , \mathcal { D } )$ . Let M be a closed connected oriented 3-manifold obtained by surgery on $S ^ { 3 }$ along a framed link L. Let $L _ { 1 } , \dots , L _ { m }$ be the components of $L$ . Fix an arbitrary orientation of L. Denote by col(L) the set of all mappings from the set of components of L into I. Clearly, col(L) is a ˇnite set consisting of $( \mathrm { c a r d } ( I ) ) ^ { m }$ elements. For each $\lambda \in \mathrm { c o l } ( L )$ , the pair (L; ') determines a colored ribbon $_ { ( 0 , 0 ) } .$ graph $\Gamma ( L , \lambda )$ formed by m annuli. The cores of these annuli are the oriented circles $L _ { 1 } , \ldots , L _ { m }$ , the normal vector ˇeld on the cores transversal to the annul represents the given framing. The color of the i-th annuli is $V _ { \lambda ( L _ { i } ) }$ . According to Theorem I.2.5 and remarks above we may consider the invariant $F ( \Gamma ( L , \lambda ) ) \in K$ Set

$$
\{L \} _ {\lambda} = \dim (\lambda) F (\Gamma (L, \lambda)) \in K \quad \text { where } \dim (\lambda) = \prod_ {n = 1} ^ {m} \dim (\lambda (L _ {n})).
$$

(Recall that dim $( i ) = \dim ( V _ { i } )$ for all $i \in I . )$ Set

$$
\{L \} = \sum_ {\lambda \in \operatorname{col} (L)} \{L \} _ {\lambda} \in K.
$$

It is clear that L does not depend on the numeration of components of $L$ .

## 2.2.1. Lemma. L does not depend on the choice of orientation in $L$ .

Proof. It sufˇces to show that L is preserved when we reverse the orientation of a component of L. Let $L ^ { \prime }$ be obtained from L by reversing the orientation of a component $L _ { n }$ . For a coloring $\lambda \in \mathsf { c o l } ( L )$ , denote by $\lambda ^ { \prime }$ the coloring of $L ^ { \prime }$ which coincides with ' on all components of $L \setminus L _ { n }$ and equals $( \lambda ( L _ { n } ) ) ^ { * } \in I$ on $L _ { n }$ . Corollary I.2.8.1 and the equality dim $( i ) = \dim ( i ^ { * } )$ ) imply that $\{ L ^ { \prime } \} _ { \lambda ^ { \prime } } = \{ L \} _ { \lambda }$ When ' runs over col(L) the coloring $\lambda ^ { \prime }$ runs over col(L0). Therefore summing up the last equality over all $\lambda \in \mathsf { c o l } ( L )$ we get $\{ L ^ { \prime } \} = \{ L \}$ . This completes the proof of the lemma.

Recall the element $\Delta = \Delta _ { \mathcal { V } }$ deˇned in Section 1.6. Set

$$
\tau (M) = \tau_ {(\mathcal {V}, \mathscr {D})} (M) = \Delta^ {\sigma (L)} \mathscr {D} ^ {- \sigma (L) - m - 1} \{L \} \in K.\tag{2.2.a}
$$

## 2.2.2. Theorem. $\tau ( M )$ is a topological invariant of M.

Theorem 2.2.2 will be generalized in Section 2.3 to ribbon graphs in 3-manifolds and proven (in the generalized form) in Section 3. The idea of the proof is as follows. We ought to show that the right-hand side of (2.2.a) does not depend on the choice of $L .$ . It is known that one and the same 3-manifold may be obtained from the 3-sphere by surgery along different framed links. Such links are related by so-called Kirby moves. It sufˇces to show the invariance of the right-hand side of (2.2.a) under these moves. The author does not know a direct proof o this fact. Instead, we introduce a slightly different expression $\tau ^ { \prime } ( M )$ and show its invariance under the Kirby moves. Then we use this invariance to relate $\tau ^ { \prime } ( M )$ to $\tau ( M )$ and to deduce the invariance of $\tau ( M )$

We caution that we use in (2.2.a) invertibility of $\Delta$ and $\mathcal { D }$ proven in Section 3.

Theorem 2.2.2 is the central result of Chapter II. It establishes a deep connection between modular categories and the topology of 3-manifolds. The main feature of this connection is that a purely algebraic object (modular category) gives rise to a topological invariant of 3-manifolds. At the moment of writing there is no known way to obtain this invariant via homological or homotopical constructions.

The deˇnition of $\tau ( M )$ given above raises several questions. It is natural to ask if this deˇnition is "exible, i.e., if we can vary the formula for $\tau ( M )$ using other colorings of $L$ or using some other expressions in place of dim('). To the author's knowledge the deˇnition of $\tau ( M )$ is not "exible. Apart from combining $\tau ( M )$ with some other invariants of M there is no known way to produce analogous topological invariants of M by varying the expression for $\tau ( M )$ . In particular, it will be clear from the results of Section 4 that non-simple objects used as colors do not lead to more general invariants. Another natural question is concerned with the role of the factor dim('). In the framework of ideas developed in thi chapter the only reasonable though tautological answer is that this factor is a component of the construction indispensable to build up a topological invariant of M. In Chapter IV we shall shed more light on the nature of this factor. It is also reasonable to ask to what extent $\tau ( M )$ depends on the choice of rank of $\mathcal { V }$ . In contrast to the ˇrst two questions there is a simple and complete answer to this one. If the ˇrst Betti number $b _ { 1 } ( M ) = \dim { H _ { 1 } ( M ; \mathbb { R } ) }$ of M is odd then $\tau ( M )$ does not depend on the choice of . If $b _ { 1 } ( M )$ is even then the product ${ \mathcal { D } } \tau ( M )$ does not depend on the choice of . This follows from the fact that ${ \mathcal { D } } ^ { 2 }$ is determined by $\{ V _ { i } \} _ { i \in I }$ and $\sigma ( L ) + m = b _ { 1 } ( M )$ (mod 2). The last equality follows from the well-known computation of $b _ { 1 } ( M )$ as the nullity of the intersection form in $H _ { 2 } ( W _ { L } ; \mathbb { R } )$ . Note also that the invariant $\tau ( M )$ does not depend on the choice of objects $\{ V _ { i } \} _ { i \in I }$ in their isomorphism classes.

The normalization of $\tau ( M )$ is chosen here to be the same as in Witten's theory of 3-manifold invariants given by path integrals (see [Wi2]). In particular,

$$
\tau (S ^ {1} \times S ^ {2}) = 1 \text { and } \tau (S ^ {3}) = \mathscr {D} ^ {- 1}.\tag{2.2.b}
$$

These formulas follow directly from deˇnitions, it sufˇces to note that $S ^ { 1 } \times S ^ { 2 }$ is obtained by surgery on $S ^ { 3 }$ along the trivial knot with zero framing and $S ^ { 3 }$ is obtained by surgery on $S ^ { 3 }$ along the empty link. In the case of modular categories associated with quantum groups at roots of unity the invariant ! coincides with the invariant constructed in [RT2], [TW] (up to normalization).

The deˇnition of the invariant $\tau = \tau _ { ( \mathcal { V } , \mathcal { D } ) }$ is ready for explicit computations. A simplest example is provided by the lens spaces of type $( n , 1 )$ with integer $n \geq 2$ The lens space $L ( n , 1 )$ may be obtained from $S ^ { 3 }$ by surgery along the trivial kno with framing n. It follows from deˇnitions that

$$
\tau (L (n, 1)) = \Delta \mathscr {D} ^ {- 3} \sum_ {i \in I} v _ {i} ^ {n} (\dim (i)) ^ {2}.
$$

The same manifold with the opposite orientation $- L ( n , 1 )$ may be obtained from $S ^ { 3 }$ by surgery along the trivial knot with framing n (recall that n is nonnegative). Therefore

$$
\tau (- L (n, 1)) = \Delta^ {- 1} \mathscr {D} ^ {- 1} \sum_ {i \in I} v _ {i} ^ {- n} (\dim (i)) ^ {2}.
$$

It is well known that the lens space $L ( n , 1 )$ is the total space of a circle bundle over $S ^ { 2 }$ . In Section X.9 we obtain similar formulas for circle bundles over arbitrar closed orientable surfaces.

2.3. Invariants of ribbon graphs in closed 3-manifolds. The deˇnition of ribbon (0,0)-graphs in $\mathbb { R } ^ { 3 }$ directly extends to arbitrary 3-manifolds. By a ribbon graph (without free ends) in a 3-manifold M, we mean an oriented surface embedded in M and decomposed in a union of a ˇnite number of directed annuli, directed bands, and coupons such that the bases of bands lie on the bases of coupons and the bands, coupons, and annuli are disjoint otherwise. The deˇnitions of ribbon graphs in M colored or v-colored over $\mathcal { V }$ are straightforward. By isotopy of ribbon graphs in M, we mean an isotopy in M preserving the splitting into annuli, bands, and coupons, the directions of the annuli and bands, and the orientation of the graph surface. By isotopy of colored or v-colored ribbon graphs, we mean colorpreserving isotopy.

The invariant of 3-manifolds deˇned in Section 2.2 generalizes to closed oriented 3-manifolds with v-colored ribbon graphs sitting inside. Let M be a closed connected oriented 3-manifold. Let ˝ be a v-colored ribbon graph over $\mathcal { V }$ in M. Present M as the result of surgery on $S ^ { 3 }$ along a framed link L with components $L _ { 1 } , \ldots , L _ { m }$ . Fix an orientation in L. Applying isotopy to ˝ we can deform it into $S ^ { 3 } \setminus U \subset M$ where U is a closed regular neighborhood of $L$ in $S ^ { 3 }$ . Thus, we may assume that $\Omega \subset S ^ { 3 } \setminus U$ . For any $\lambda \in \mathsf { c o l } ( L )$ , we form a v-colored ribbon (0,0)-graph $\Gamma ( L , \lambda ) \subset U$ as in Section 2.2. The union $\Gamma ( L , \lambda ) \cup \Omega$ is a v-colored ribbon (0,0)-graph in $S ^ { 3 }$ . Set

$$
\{L, \Omega \} = \sum_ {\lambda \in \operatorname{col} (L)} \dim (\lambda) F (\Gamma (L, \lambda) \cup \Omega) \in K.
$$

Here dim(') is deˇned by the same formula as in Section 2.2.

## 2.3.1. Lemma. L; ˝ does not depend on the choice of orientation in L.

The proof is analogous to the proof of Lemma 2.2.1.

Set

$$
\tau (M, \Omega) = \tau_ {(\mathcal {V}, \mathcal {D})} (M, \Omega) = \Delta^ {\sigma (L)} \mathcal {D} ^ {- \sigma (L) - m - 1} \{L, \Omega \}.
$$

## 2.3.2. Theorem. !(M; ˝) is a topological invariant of the pair (M; ˝).

Theorem 2.3.2 is proven in Section 3. It includes Theorem 2.2.2 as a special case because $\tau ( M , \varnothing ) = \tau ( M )$

Theorem 2.3.2 implies that $\tau ( M , \Omega )$ is an isotopy invariant of ˝. Using ribbon graphs consisting of annuli we obtain an isotopy invariant of colored framed oriented links in M.

If $M \ = \ S ^ { 3 }$ then $\tau ( M , \Omega ) = \mathcal { D } ^ { - 1 } F ( \Omega )$ (we may take $L \ = \ \theta$ to compute $\tau ( S ^ { 3 } , \Omega ) )$ . The invariant $\tau ( M , \Omega )$ ) satisˇes the following multiplicativity law:

$$
\tau (M _ {1} \# M _ {2}, \Omega_ {1} \amalg \Omega_ {2}) = \mathscr {D} \tau (M _ {1}, \Omega_ {1}) \tau (M _ {2}, \Omega_ {2})\tag{2.3.a}
$$

where $\Omega _ { 1 } , \Omega _ { 2 }$ are v-colored ribbon graphs in closed connected oriented 3-manifolds $M _ { 1 } , M _ { 2 }$ respectively. The properties of the operator invariants of ribbon graphs established in Section I.2.8 generalize in the obvious way to ribbon graphs in closed 3-manifolds, precise formulations and proofs are left to the reader. Note also that the invariant $M \mapsto { \mathcal { D } } \tau ( M )$ is multiplicative with respect to connected summation. Under certain circumstances this modiˇed invariant may be more convenient than !.

The invariant ! extends to v-colored ribbon graphs in any non-connected closed oriented 3-manifold M by the formula $\begin{array} { r } { \tau ( M , \Omega ) = \prod _ { r } \tau ( M _ { r } , \Omega _ { r } ) } \end{array}$ where $M _ { r }$ runs over connected components of M and $\Omega _ { r }$ denotes the part of ˝ lying in $M _ { r }$

2.4. Remarks and examples. 1. Presenting $S ^ { 3 }$ as the result of surgery on itself along the trivial knot with framing 1 or along the empty link we get two expressions for $\tau ( S ^ { 3 } )$ :

$$
\tau (S ^ {3}) = \mathcal {D} ^ {- 1} = \Delta \mathcal {D} ^ {- 3} \sum_ {i} v _ {i} (\dim (i)) ^ {2}.
$$

Therefore

$$
\Delta_ {\mathcal {V}} \Delta_ {\overline {{\mathcal {V}}}} = \Delta \sum_ {i} v _ {i} (\dim (i)) ^ {2} = \mathfrak {D} ^ {2}.\tag{2.4.a}
$$

For instance, in the case $\mathcal { V } ~ = ~ \mathcal { V } ( G , K , c , \varphi )$ (assuming that this category is modular) formula (2.4.a) yields

$$
\left(\sum_ {g \in G} c (g, g)\right) \left(\sum_ {g \in G} (c (g, g)) ^ {- 1}\right) = \mathscr {D} ^ {2} = \operatorname{card} (G).
$$

If $K = \mathbb { C }$ then $( c ( g , g ) ) ^ { - 1 } = { \overline { { c ( g , g ) } } }$ so that we get the well-known computation of the absolute value of a Gauss sum. This suggests that a study of modula categories may involve number-theoretic considerations.

2. The invariant $\tau$ of a v-colored ribbon graph in a 3-manifold is polylinear with respect to the colors of coupons. This polylinear function of the colors of coupons may be considered as an isotopy invariant of the underlying colored (but not v colored) ribbon graph. More exactly, let $\Omega \subset M$ be a colored ribbon graph with n coupons $Q _ { 1 } , \ldots , Q _ { n }$ . The colorings of $Q _ { i }$ form a K-module of type Hom(V; W) where V and W are objects of $\mathcal { V }$ determined by colors and directions of the bands of $\Omega$ attached to $Q _ { i }$ as in Section I.2.2. Denote this K-module by $G _ { i }$ . Choosing a color of each coupon $Q _ { 1 } , \ldots , Q _ { n }$ we transform ˝ to a v-colored ribbon graph. Its invariant $\tau$ yields a polylinear mapping $G _ { 1 } \times G _ { 2 } \times \cdot \cdot \cdot \times G _ { n } \to K$ or, what is equivalent, a K-homomorphism $G _ { 1 } \otimes G _ { 2 } \otimes \cdot \cdot \cdot \otimes G _ { n }  K$ . This homomorphism is an isotopy invariant of ˝.

3. Let K be a ˇeld and let $\mathcal { V }$ be the category Proj(K) constructed in Section I.1.7.1. Then $\mathcal { D } = 1$ is a rank of $\mathcal { V }$ and $\tau _ { ( \mathcal { V } , 1 ) } ( M ) = 1$ for any closed connected oriented 3-manifold M.

It would be interesting to compute explicitly the invariant $\tau ( M )$ corresponding to the modular category described in Section I.1.7.2. Conjecturally, it is computable from the linking form in Tors $H _ { 1 } ( M )$ and the Rokhlin invariants of spin structures on M.

2.5. Exercise. Let ˝ be a v-colored ribbon graph in a closed connected oriented 3-manifold M. Show that the product $\mathcal { D } \tilde { b } _ { 1 } ( \tilde { M ) } { + } \tilde { 1 _ { \tau } } _ { ( \mathcal { V } , \mathcal { D } ) } ( M , \Omega )$ does not depend on the choice of ,

$$
\tau_ {(\mathcal {V}, - \mathscr {D})} (M, \Omega) = (- 1) ^ {b _ {1} (M) + 1} \tau_ {(\mathcal {V}, \mathscr {D})} (M, \Omega),
$$

and

$$
\tau_ {(\mathcal {V}, \mathcal {D})} (- M, \Omega) = \tau_ {(\overline {{\mathcal {V}}}, \mathcal {D})} (M, \Omega).\tag{2.5.a}
$$

Here M denotes the manifold M with opposite orientation. (Hint: if M is obtained by surgery on $S ^ { 3 }$ along a framed link L then M is obtained by surgery on $S ^ { 3 }$ along the mirror image of L.)

## 3. Proof of Theorem 2.3.2. Action of SL(2; Z)

3.0. Outline. The main body of this section is devoted to the proof of Theorem 2.3.2. As a corollary of this theorem and its proof we establish a number of useful identities involving the matrix S. These identities will be crucially used in Section 4 and in Chapters VII and X. At the end of this section we use these identities to derive from $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ a projective linear representation of the matrix group SL(2; Z). The nature of this representation will be clariˇed in Chapter IV where we deˇne more general representations of the modular groups of surfaces.

The proof of Theorem 2.3.2 given below reveals intimate connections between the topology of 3-manifolds and the algebra of modular categories. As a geometric counterpart the proof involves the Kirby calculus of links in $S ^ { 3 }$ . It should be noted that this calculus and other ideas involved in the proof of Theorem 2.3.2 will not essentially be used in the remaining part of the book.

3.1. The Kirby calculus. It has been known for a long time that a closed oriented 3-manifold can be obtained from the 3-sphere by surgery along different framed links. For example, the surgery along a trivial link with any number of components and with framing numbers of components 1 always produces $S ^ { 3 }$ . This phenomenon gives rise to an equivalence relation in the class of framed links in $S ^ { 3 }$ : two links are equivalent if the surgery on $S ^ { 3 }$ along these links yield homeomorphic 3-manifolds. (We work here in the category of oriented 3-manifolds; by homeomorphisms we mean orientation-preserving homeomorphisms.) Kirby [Ki] introduced certain transformations (or moves) on framed links generating this equivalence relation. Another system of moves on framed links generating the same equivalence relation was introduced by Fenn and Rourke [FR]. Their moves have an advantage over the original approach of Kirby: they follow certain standard patterns and therefore can be described algebraically in terms of tangle generators. In this respect these moves are similar to Reidemeister moves on link diagrams. It was shown in [RT2] that some of the Kirby-Fenn-Rourke moves (i fact, almost half of them) can be presented as compositions of remaining moves.

We describe the Kirby moves (in the form of Fenn and Rourke) in terms of link diagrams. Recall that framed links in $S ^ { 3 } = \mathbb { R } ^ { 3 } \cup \{ \infty \}$ are represented by link diagrams in the plane $\mathbb { R } ^ { 2 } \subset \mathbb { R } ^ { 3 }$ where the framing is determined by the vector ˇeld normal to $\mathbb { R } ^ { 2 }$ . Two framed links $L , L _ { 1 }$ are related by a Kirby 1-move if they can be presented by diagrams in $\mathbb { R } ^ { 2 }$ which are identical except for pieces shown in Figure 3.1. On the right we have a system of strictly vertical untwisted unlinked bands (only two bands are shown in the ˇgure). On the left we have the same system which undergoes a full right-hand twist (r-twist) and acquires an additional unknotted component $C .$ . In other words, C is an unknotted component of L which disappears in $L _ { 1 }$ at the price of dropping out a full right-hand twis in the bunch of bands linked by C. The small positive curl in the loop presenting C shows that the framing number of C is equal to 1; this is why we use the term 1-move. More technically, the Kirby 1-move $L \mapsto L _ { 1 }$ shown in Figure 3.1 is called the 1-move along C. The inverse transformation $L _ { 1 } \mapsto L$ is called the inverse Kirby move along C.

![](images/cc402074f4695022b7ec7b6716ec8dfdc6d163631bccc01ae8a15cb23ab6998f.jpg)  
Figure 3.1

A few examples of Kirby 1-moves are given in Figure 3.2 where the number of bands linked by C is equal to 0,1,2, respectively. (In the case of two bands we use the obvious fact that, up to isotopy, exclusion of a full right-hand twist amounts to insertion of a full left-hand twist.) The ˇrst move in Figure 3.2, i.e., elimination or insertion of an unknotted component with framing 1 separated from other components is called a special Kirby 1-move. We shall also need special Kirby ( 1)-moves which eliminate or insert unknotted components with framing 1 separated from other components

It is well known that for any framed links L, L0 in $S ^ { 3 }$ related by a Kirby 1- move or a special Kirby ( 1)-move, the results of surgery on $S ^ { 3 }$ along L and $L ^ { \prime }$ are homeomorphic (see [Rolf]). A deep theorem of Kirby [Ki] as reˇned in [FR] and [RT2] afˇrms the converse. This gives a description of the homeomorphism classes of closed oriented 3-manifolds in terms of links in $S ^ { 3 }$ and Kirby moves. Namely, two closed oriented 3-manifolds obtained from $S ^ { 3 }$ by surgery along framed links $L , L ^ { \prime }$ are homeomorphic if and only if $L ^ { \prime }$ can be obtained from $L$ by a ˇnite sequence of Kirby 1-moves and special Kirby ( 1)-moves.

![](images/fa7fb0786c29adff79e13cb0c67bdd41843b961344a01f68e7fc7da60c0f4c4e.jpg)  
Figure 3.2

The Kirby calculus can be generalized to describe ribbon graphs in 3-manifolds. Let L be a framed link in $S ^ { 3 }$ and let $\Omega$ be a ribbon graph in $S ^ { 3 } \setminus L$ Surgering $S ^ { 3 }$ along L we get a 3-manifold M with $\Omega \subset M$ We say that the pair (M; ˝) is obtained by surgery on $S ^ { 3 }$ along $( L , \Omega ) .$ We deˇne generalized Kirby moves on (L; ˝) preserving (up to homeomorphism) the result of surgery. Note ˇrst that the union L ˝ is a ribbon graph in $S ^ { 3 }$ which may be presented by plane diagrams. Applying to any diagram of $L \cup \Omega$ the transformation shown in Figure 3.1 we get a diagram presenting a new pair $L _ { 1 } \cup \Omega _ { 1 } \subset S ^ { 3 }$ . It is understood that this transformation proceeds far away from coupons, which correspond to coupons of ˝. As above, the circle C is an unknotted component of L with framing 1. Each string linked by $C$ corresponds either to a component of L or to a band or an annulus of $\Omega$ . We call the transformation $( L , \Omega ) \mapsto ( L _ { 1 } , \Omega _ { 1 } )$ and the inverse transformation $( L _ { 1 } , \Omega _ { 1 } ) \mapsto ( L , \Omega )$ (generalized) Kirby 1-moves. In the case where C is not linked with the remaining part of $L \cup \Omega$ we call this move a special Kirby 1-move. Similarly, eliminating or inserting an unknotted component of L with framing 1 separated from other components of L and from ˝ we get a special Kirby ( 1)-move. Using the mirror image of Figure 3.1 with respect to the plane of the picture we get a generalized Kirby ( 1)-move. The same deˇnitions apply if ˝ is colored or v-colored. In this case Kirby moves preserve the colors of bands, annuli, and coupons of ˝.

As it was explained in the second paragraph of Section 2.3, any pair (a closed connected oriented 3-manifold M, a ribbon graph in M) considered up to homeomorphism may be obtained by surgery on $S ^ { 3 }$ along a pair $( L , \Omega )$ as above. The result of surgery on $( L , \Omega )$ is preserved under the Kirby moves on $( L , \Omega )$ . Conversely, if the results of surgery along two such pairs are homeomorphic then these pairs may be related by a ˇnite sequence of Kirby 1-moves and specia Kirby ( 1)-moves (for a proof, see [RT2, Section 7.3]). In this way we reduce the study of ribbon graphs in closed oriented 3-manifolds to a study of pairs $( L , \Omega )$ in $S ^ { 3 }$

3.2. Reduction of Theorem 2.3.2 to lemmas. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a modular category. Recall the matrix $S = [ S _ { i , j } ] _ { i , j \in I }$ and the elements $v _ { i } ,$ ; dim $( i ) \in K =$ End(&) introduced in Sections 1.4 and 1.6. Since S is invertible over K there exists a unique solution $\{ d _ { i } \} _ { i \in I } \in K$ of the following system of card(I) linear equations:

$$
\sum_ {i \in I} d _ {i} v _ {i} v _ {j} S _ {i, j} = \dim (j).\tag{3.2.a}
$$

(Here j runs over I.) In particular, substituting $j = 0$ in (3.2.a) we get

$$
\sum_ {i \in I} d _ {i} v _ {i} \dim (i) = 1.\tag{3.2.b}
$$

To prove Theorem 2.3.2 we shall replace in the deˇnition of $\tau$ the factor dim(') by $\prod _ { n } d _ { \lambda ( L _ { n } ) }$ . Formula (3.2.a) will enable us to show that this modiˇed invarian is preserved under the Kirby moves. Then we shall use this result to prove that $\{ d _ { i } \} _ { i \in I }$ are proportional to $\{ \dim ( i ) \} _ { i \in I }$ so that the modiˇed invariant is actually equivalent to $\tau .$

Let L be a framed link in $S ^ { 3 }$ and let $\Omega \subset S ^ { 3 } \setminus L$ be a v-colored ribbon graph over $\mathcal { V }$ . Using $\{ d _ { i } \} _ { i \in I }$ instead of $\{ \dim ( i ) \} _ { i \in I }$ and following the lines of Sections 2.2 and 2.3 we deˇne $\{ L , \Omega \} ^ { \prime } \in K$ as follows. Let $L _ { 1 } , \dots , L _ { m }$ be the components of $L$ . Fix an orientation of L. For any $\lambda \in \mathsf { c o l } ( L )$ , consider the v-colored ribbon (0,0)-graph $\Gamma ( L , \lambda ) \cup \Omega$ deˇned as in Sections 2.2, 2.3 and set

$$
\{L, \Omega \} _ {\lambda} ^ {\prime} = \left(\prod_ {n = 1} ^ {m} d _ {\lambda (L _ {n})}\right) F (\Gamma (L, \lambda) \cup \Omega), \quad \{L, \Omega \} ^ {\prime} = \sum_ {\lambda \in \operatorname{col} (L)} \{L, \Omega \} _ {\lambda} ^ {\prime} \in K.
$$

In the case $\Omega = \emptyset$ we shall write simply $\{ L \} _ { \lambda } ^ { \prime }$ and $\{ L \} ^ { \prime }$

3.2.1. Lemma. The element $\{ L , \Omega \} ^ { \prime } \in K$ does not depend on the choice of orientation in L. This element is invariant under the generalized Kirby 1-moves on $( L , \Omega )$

This lemma is the heart of the proof. With this lemma proven it will remain only to check the invariance under the special ( 1)-move and to relate $\{ L , \Omega \} ^ { \prime }$ to $\{ L , \Omega \}$ . To this end we have to study the elements $\{ d _ { i } \} _ { i \in I }$ in more detail.

Set $x = \{ \Theta \} ^ { \prime } = \{ \Theta , \emptyset \} ^ { \prime }$ where $\mathbb { O }$ is the trivial knot in $S ^ { 3 }$ with zero framing. It is clear that

$$
x = \sum_ {i \in I} d _ {i} \dim (i).
$$

3.2.2. Lemma. (i) For any $j \in I _ { : }$ , we have

$$
\sum_ {i \in I} d _ {i} S _ {i, j} = x \delta_ {0} ^ {j},\tag{3.2.c}
$$

where $\delta _ { k } ^ { j }$ is the Kronecker delta equal to 1 $i f j = k$ and to 0 otherwise.

(ii) For any j ; $r \in { I } _ { : }$ , we have

$$
\sum_ {i \in I} d _ {i} (\dim (i)) ^ {- 1} S _ {j, i} S _ {i, r} = x \delta_ {j *} ^ {r}.\tag{3.2.d}
$$

(iii) For any $j \in I _ { : }$ , we have

$$
\sum_ {i \in I} d _ {i} v _ {i} ^ {- 1} v _ {j} ^ {- 1} S _ {i, j} = x d _ {j}.\tag{3.2.e}
$$

Note that (3.2.c) is the case $r = 0$ of (3.2.d). It is convenient for us to separate this case because we shall ˇrst prove (3.2.c) and then (3.2.d). The substitution $j = 0$ transforms (3.2.e) into the formula

$$
\sum_ {i \in I} d _ {i} v _ {i} ^ {- 1} \mathrm{dim} (i) = x d _ {0}.\tag{3.2.f}
$$

We may draw a few conclusions from Lemma 3.2.2 concerned with invertibility of $\{ d _ { i } \} _ { i \in I }$ and x in K. It follows from the very deˇnition of the elements $\{ d _ { i } \} _ { i \in I }$ that not all of them are equal to zero. Otherwise we would have dim $( j ) = 0$ for all $j \in I$ which contradicts invertibility of dim(j ). A similar argument shows that, moreover, any common divisor of $\{ d _ { i } \} _ { i \in I }$ in K is invertible in K. Formula (3.2.c) and the invertibility of the matrix S imply that x is a common divisor of $\{ d _ { i } \} _ { i \in I }$ in K. Hence x is invertible in K. Formula (3.2.d) and the invertibility of x imply that the matrix

$$
\{x ^ {- 1} d _ {i} (\dim (i)) ^ {- 1} S _ {i, j ^ {*}} \} _ {i, j \in I}
$$

is inverse to S. Since the i-th row of this inverse matrix is divisible by $d _ { i }$ in K we may conclude that all $\{ d _ { i } \} _ { i \in I }$ are invertible in K.

Following along the lines of Section 2 we assign to an arbitrary pair (a closed connected oriented 3-manifold M, a v-colored ribbon graph ˝ in M) a certain element $\tau ^ { \prime } ( M , \Omega ) \in K$ . Present M as the result of surgery on $S ^ { 3 }$ along a framed m-component link L. Set $\sigma _ { - } ( L ) = ( m - { \mathrm { d i m } } H _ { 1 } ( M ; \mathbb { R } ) - \sigma ( L ) ) / 2$ . This is an integer equal to the number of negative eigenvalues of the intersection form of the 4-manifold $W _ { L }$ introduced in Section 2.1. Push ˝ into $S ^ { 3 } \setminus L$ . Set $\tau ^ { \prime } ( M , \Omega ) =$ $( x d _ { 0 } ) ^ { - \sigma _ { - } ( L ) } \{ L , \Omega \} ^ { \prime }$ . (Here we use invertibility of x and $d _ { 0 } . )$ Thus,$$
\tau^ {\prime} (M, \Omega) = (x d _ {0}) ^ {- \sigma_ {-} (L)} \sum_ {\lambda \in \operatorname{col} (L)} \left(\prod_ {n = 1} ^ {m} d _ {\lambda \left(L _ {n}\right)}\right) F (\Gamma (L, \lambda) \cup \Omega).\tag{3.2.g}
$$

Lemma 3.2.1 afˇrms that any Kirby 1-move applied to $( L , \Omega )$ keeps $\{ L , \Omega \} ^ { \prime }$ intact. It is easy to observe that such a move preserves the topological type of $W _ { L }$ and keeps $- \sigma _ { - } ( L )$ . (Indeed, a Kirby 1-move on $L$ either simultaneously diminishes by 1 or simultaneously increases by 1 the number of components of $L$ and the signature $\sigma ( L ) . )$ Thus, $\tau ^ { \prime } ( M , \Omega )$ is invariant under the Kirby 1-moves on $( L , \Omega )$

If a pair $( L _ { - 1 } , \Omega )$ is obtained from $( L , \Omega )$ by adding to $L$ a distant unknotted circle with framing 1 then $\sigma _ { - } ( L _ { - 1 } ) = \sigma _ { - } ( L ) + 1$ . It follows from (3.2.f) that

$$
\{L _ {- 1}, \Omega \} ^ {\prime} = \{L, \Omega \} ^ {\prime} \sum_ {i \in I} d _ {i} v _ {i} ^ {- 1} \dim (i) = \{L, \Omega \} ^ {\prime} x d _ {0}.
$$

Therefore $\tau ^ { \prime } ( M , \Omega )$ is invariant under special Kirby ( 1)-moves. In view of the results quoted in Section 3.1 we conclude that $\tau ^ { \prime } ( M , \Omega )$ is a topological invarian of $( M , \Omega )$

We shall use the topological invariance of $\tau ^ { \prime } ( M , \Omega )$ to compute $\{ d _ { i } \} _ { i \in I }$

## 3.2.3. Lemma. For any $j \in I ,$ , we have

$$
d _ {j} = d _ {0} \dim (j).\tag{3.2.h}
$$

Lemmas 3.2.1{3.2.3 imply invertibility of the elements $\Delta$ and $\mathcal { D }$ of K deˇned in Section 1.6. Indeed, substituting the expression (3.2.h) for $d _ { j }$ into (3.2.f) and factorizing out $d _ { 0 }$ we get

$$
x = \sum_ {i \in I} v _ {i} ^ {- 1} (\dim (i)) ^ {2} = \Delta .\tag{3.2.i}
$$

Therefore $\Delta$ is invertible. Substituting (3.2.h) in the expression for x we get

$$
\Delta = x = \sum_ {i \in I} d _ {i} \dim (i) = d _ {0} \sum_ {i \in I} (\dim (i)) ^ {2} = d _ {0} \mathscr {D} ^ {2}.\tag{3.2.j}
$$

Therefore $\mathcal { D }$ is invertible and $d _ { 0 } = \Delta \mathcal { D } ^ { - 2 }$

Invertibility of $\Delta$ and shows that the formulas used in Section 2 to deˇne $\tau ( M )$ and $\tau ( M , \Omega )$ make sense. Now we may compare $\tau ^ { \prime } ( M , \Omega )$ and $\tau ( M , \Omega )$ and complete the proof of Theorem 2.3.2. Substituting in (3.2.g) the expressions $d _ { j } = d _ { 0 } \dim ( j ) , x = \Delta$ , and $d _ { 0 } = \Delta \mathcal { D } ^ { - 2 }$ we get

$$
\tau^ {\prime} (M, \Omega) = \Delta^ {b _ {1} (M)} \mathscr {D} ^ {- b _ {1} (M) + 1} \tau (M, \Omega).\tag{3.2.k}
$$

This formula together with the topological invariance of $\tau ^ { \prime } ( M , \Omega )$ implies Theorem 2.3.2.

The next ˇve subsections are concerned with the proof of Lemmas 3.2.1, 3.2.2, and 3.2.3.

3.3. Proof of Lemma 3.2.1. Let $H _ { i , j }$ be the Hopf link drawn in Figure I.2.12 with V and W being $V _ { i }$ and $V _ { j }$ respectively. According to Corollary I.2.7.3 we have $S _ { i , j } = F ( H _ { i , j } )$ . Inverting the orientation of both components of $H _ { i , j }$ and trading $i , j$ for $i ^ { * } , j ^ { * }$ we get $H _ { i ^ { * } , j ^ { * } }$ . Corollary I.2.8.1 implies that

$$
S _ {i, j} = S _ {i ^ {*}, j ^ {*}}.\tag{3.3.a}
$$

Formula (I.1.3.d) (or (I.1.8.a)) applied to $V = V _ { i }$ shows that

$$
v _ {i ^ {*}} = v _ {i}.\tag{3.3.b}
$$

Formulas (3.2.a), (3.3.a), and (3.3.b) imply that $d _ { i ^ { * } } = d _ { i }$ for all $i \in I$ . This fact together with Corollary I.2.8.1 implies the ˇrst claim of Lemma 3.2.1 (cf. the proof of Lemma 2.2.1).

Let us show that for each $j \in I$ , we have equality (3.3.c) in Figure 3.3. As above, the symbol = denotes equality of the associated morphisms $V _ { j } ~ \to ~ V _ { j }$ Recall that the operator invariant $F ( H _ { j } ^ { i } )$ of the colored ribbon tangle $H _ { j } ^ { i }$ shown in Figure 1.1 is multiplication by $x ( i , j ) \in K$ given by (1.5.a). Therefore the morphism $V _ { j } ~ \to ~ V _ { j }$ associated to the tangle on the left part of Figure 3.3 is multiplication by

$$
\sum_ {i \in I} d _ {i} v _ {i} v _ {j} x (i, j) = \sum_ {i \in I} d _ {i} v _ {i} v _ {j} S _ {i, j} (\dim (j)) ^ {- 1} = 1
$$

where the last equality follows from (3.2.a). This proves (3.3.c).

(3.3.c)

![](images/03374f29911503f8ba378a8ae7a8ec3d9b94df23d7ba2eb74342b196acdb749f.jpg)  
Figure 3.3

Let $( L , \Omega )$ be a pair consisting of a framed link $L \subset S ^ { 3 }$ and a v-colored ribbon graph $\Omega \subset S ^ { 3 } \setminus L$ . Let $( L _ { 1 } , \Omega _ { 1 } )$ be another such pair obtained from $( L , \Omega )$ by a

Kirby 1-move along an unknotted component C of L. Let us prove that

$$
\{L, \Omega \} ^ {\prime} = \{L _ {1}, \Omega_ {1} \} ^ {\prime}.\tag{3.3.d}
$$

Present $L \cup \Omega$ and $L _ { 1 } \cup \Omega _ { 1 }$ by diagrams $D , D _ { 1 }$ identical except for pieces shown in Figure 3.1. Denote by r the number of strands of D linked by C. Some of these strands represent components of $L$ , the others represent bands and annuli of $\Omega .$ . If $r = 0$ then (3.3.d) follows directly from (3.2.b). Consider the case $r \geq 1$ The diagram $D ,$ considered up to ambient isotopy in the plane, may be presented as the closure of the tangle diagram in the left part of Figure 3.4 where w stands for a tangle diagram with r inputs and r outputs. Therefore it sufˇces to prove the following claim.

Claim. Let $W _ { 1 } , \ldots , W _ { r }$ be objects of $\mathcal { V } , \ \varepsilon _ { 1 } , \ldots , \varepsilon _ { r } \in \{ \pm 1 \}$ , and w an arbitrary endomorphism of

$$
W = W _ {1} ^ {\varepsilon_ {1}} \otimes \dots \otimes W _ {r} ^ {\varepsilon_ {r}}
$$

(where $W _ { k } ^ { 1 } \ : = \ : W _ { k }$ and $W _ { k } ^ { - 1 } = W _ { k } ^ { * } \ : f o r \ : k = 1 , \ldots , r ) .$ . Then we have equality (3.3.e) in Figure 3:4 where the k-th vertical strand attached to the coupon from above or from below is colored with $W _ { k }$ and is directed downwards if $\varepsilon _ { k } = 1$ and upwards otherwise.

(3.3.e)

![](images/38371bd080e58c132483f1b331f78dfe2c9277297569554dec0024bd478341a6.jpg)  
Figure 3.4

The axiom of domination applied to the identity endomorphism of $W$ implies that $w = w \circ \mathrm { i d } _ { W }$ is a sum of several morphisms of the form $f g$ where $f$ and g are certain morphisms $g : W \to V _ { j }$ and $f \colon V _ { j } \to W$ with $j \in I$ . It is clear that both sides of (3.3.e) are linear with respect to w. Therefore it sufˇces to prove (3.3.e) in the case $w = f g$ with $f , g$ as above. We replace the coupon in the left part of Figure 3.4 by two coupons colored with $f$ and $g$ and one short vertical band colored with $V _ { j }$ and directed downward. This does not change the associated morphism in $\mathcal { V }$ . Pulling up the f-colored coupon we get the v-colored ribbon graph drawn in the left part of Figure 3.5. (The curl on the j -colored band is equivalent up to isotopy to a full right-hand twist in the bunch of r strings attached to the f-colored coupon from above.) The ˇrst equality in Figure 3.5 follows from (3.3.c), the second equality is obvious since $w = f g$ . This implies (3.3.e), (3.3.d), and the lemma.

![](images/a2fb77821b008e5550e0b967573f3144a78cefc83827b7d4d0afc8b996551884.jpg)  
Figure 3.5

3.4. Proof of Lemma 3.2.2, claim (i). Fix $j , k \in I ,$ . Set

$$
e _ {j} = \sum_ {i \in I} d _ {i} S _ {i, j} \in K
$$

and

$$
\omega = \sum_ {i \in I} d _ {i} F (H _ {j} ^ {k} \circ H _ {j} ^ {i}): V _ {j} \to V _ {j}
$$

where $H _ { j } ^ { i }$ is the v-colored ribbon graph in Figure 1.1. It follows from (1.5.a) that

$$
\omega = \sum_ {i \in I} d _ {i} S _ {i, j} S _ {k, j} (\dim (j)) ^ {- 2} \mathrm{id} _ {V _ {j}} = e _ {j} S _ {j, k} (\dim (j)) ^ {- 2} \mathrm{id} _ {V _ {j}}.\tag{3.4.a}
$$

We shall compute $\omega$ in a different way. Namely, we transform a diagram of $\omega$ by a sequence of Kirby 1-moves into another diagram, see Figure 3.6. The ˇrst two transformations are the inverse Kirby 1-moves along the components $C _ { 1 }$ and $C _ { 2 }$ respectively. (To visualize this, regard the inverse moves which are just the Kirby 1-moves eliminating $C _ { 1 }$ and $C _ { 2 } . )$ The next two transformations are the Kirby 1-moves along the components $C _ { 3 }$ and $C _ { 4 }$ respectively.

To each tangle diagram in Figure 3.6 we associate a morphism $V _ { j } \ \to \ V _ { j }$ as follows. We color the oriented circle marked by k with $V _ { k }$ and the string leading from the top to the bottom with $V _ { j }$ . We orient all other circles in an arbitrary way and color them with certain $V _ { r _ { 1 } } , \ldots , V _ { r _ { n } }$ where n is the number of unoriented circles in the diagram at hand and $r _ { 1 } , \ldots , r _ { n } \in I$ . This yields a diagram of a colored ribbon tangle. Consider the associated morphism $V _ { j } \to V _ { j }$ and multiply it by $d _ { r _ { 1 } } d _ { r _ { 2 } } \ldots d _ { r _ { n } }$ . Summing up the resulting morphisms over all sequences $r _ { 1 } , \ldots , r _ { n } \in I$ we get a morphism $V _ { j } \to V _ { j }$ . For instance, the morphisms obtained in this way from the ˇrst and last diagrams in Figure 3.6 are equal respectivel to ! and

![](images/31b64d9ac961c7897eb96fba9276727333c84b47d96cedeae22f3709a531398d.jpg)  
Figure 3.6

$$
\begin{array}{c} \dim (k) \sum_ {i \in I} d _ {i} F (H _ {j} ^ {i}) = \dim (k) \sum_ {i \in I} d _ {i} S _ {i, j} (\dim (j)) ^ {- 1} \mathrm{id} _ {V _ {j}} = \\ = e _ {j} \dim (k) (\dim (j)) ^ {- 1} \mathrm{id} _ {V _ {j}}. \end{array}
$$

The arguments used to prove Lemma 3.2.1 show that the morphism constructed in this way is preserved under the Kirby 1-moves. (Instead of the proof of Lemma 3.2.1 we may refer to the result of this Lemma, it sufˇces to pass from the tangles in Figure 3.6 to their closures as deˇned in Section I.2.7.) Therefore all tangle diagrams in Figure 3.6 give rise to the same morphism. Hence,

$$
\omega = e _ {j} \dim (k) (\dim (j)) ^ {- 1} \mathrm{id} _ {V _ {j}}.
$$

Comparing this formula with (3.4.a) we get

$$
e _ {j} = e _ {j} S _ {j, k} (\dim (j) \dim (k)) ^ {- 1} = e _ {j} S _ {j, k} ^ {\prime}
$$

where $S _ { j , k } ^ { \prime } = S _ { j , k } ( \dim ( j ) \dim ( k ) ) ^ { - 1 }$ . The non-degeneracy axiom in the deˇnition of modular categories implies that the matrix $S ^ { \prime } = [ S _ { j , k } ^ { \prime } ] _ { j , k \in I }$ is invertible. Denote the inverse matrix by $S ^ { \prime \prime }$ . Since the row $\{ S _ { 0 , k } ^ { \prime } \} _ { k }$ of $S ^ { \prime }$ consists of unities, we have

$$
\sum_ {k \in I} S _ {k, 0} ^ {\prime \prime} = 1.
$$

Therefore

$$
e _ {j} = \sum_ {k \in I} e _ {j} S _ {k, 0} ^ {\prime \prime} = \sum_ {k \in I} e _ {j} S _ {j, k} ^ {\prime} S _ {k, 0} ^ {\prime \prime} = \delta_ {0} ^ {j} e _ {0}.
$$

The formula $e _ { 0 } = x$ follows from deˇnitions.

3.5. Lemma. If $r \neq j ^ { * }$ then Hom(&; $V _ { j } \otimes V _ { r } ) = \mathrm { H o m } ( V _ { j } \otimes V _ { r } , \mathbb { 1 } ) = 0$ . If $r = j ^ { * }$ and $q : V _ { j } ^ { * } \to V _ { r }$ is an isomorphism then the module Hom $( \mathbb { 1 } , V _ { j } \otimes V _ { r } )$ is generated by $( \mathrm { i d } _ { V _ { j } } \otimes q ) b _ { V _ { j } }$ and the module Hom $( V _ { j } \otimes V _ { r } , \mathbb { 1 } )$ is generated by $d _ { V _ { j } } ^ { - } ( \mathrm { i d } _ { V _ { j } } \otimes q ^ { - 1 } )$ ). Here $b _ { V _ { j } }$ is the duality morphism $\mathbb { 1 } \to V _ { j } \otimes V _ { j } ^ { * }$ and $d _ { V _ { j } } ^ { - }$ is the operator invariant $F ( \cap _ { V _ { i } } ^ { - } ) : V _ { j } \otimes V _ { j } { ^ { * } } \to \mathbb { 1 }$ of the left-oriented cap colored with $V _ { j }$

Proof. Using the graphical calculus it is easy to see that any $f \in \operatorname { H o m } ( \mathbb { 1 } , V _ { j } \otimes V _ { r } )$ may be presented in the form $f = ( \mathrm { i d } _ { V _ { j } } \otimes h _ { f } ) b _ { V _ { j } }$ where

$$
h _ {f} = (d _ {V _ {j}} \otimes \mathrm{id} _ {V _ {r}}) (\mathrm{id} _ {V _ {j} ^ {*}} \otimes f): V _ {j} ^ {*} \to V _ {r}.
$$

(cf. Exercise I.1.8.1). Therefore the formula $h \mapsto ( \mathrm { i d } _ { V _ { j } } \otimes h ) b _ { V _ { j } }$ deˇnes a surjection Hom $( V _ { i } ^ { * } , V _ { r } ) \to \mathrm { H o m } ( \mathbb { 1 } , V _ { j } \otimes V _ { r } )$ . If $r \neq j ^ { * }$ then Hom $( V _ { i } ^ { * } , V _ { r } ) = 0$ by Lemma 1.5. If $\dot { r } = j ^ { * }$ then Hom $( V _ { j } ^ { * } , V _ { r } ) = K q$ because $V _ { r }$ is simple. This implies the claim of the lemma concerning Hom(&; $V _ { j } \otimes V _ { r } )$ ). The assertion concerning Hom $( V _ { j } \otimes V _ { r } , \mathbb { 1 } )$ is proven similarly.

3.6. Proof of Lemma 3.2.2, claims (ii) and (iii). The axiom of domination implies that the identity endomorphism of $V _ { j } \otimes V _ { r }$ may be presented as a sum of a ˇnite number of compositions $f g$ where $f , g$ are certain morphisms $V _ { l } \to V _ { j } \otimes V _ { r }$

$V _ { j } \otimes V _ { r } \to V _ { l }$ respectively. Therefore

$$
\sum_ {i \in I} d _ {i} (\dim (i)) ^ {- 1} S _ {j, i} S _ {i, r} \doteq
$$

![](images/877176fb8d6ba8694399bf65840d070c4fa62a05b20b047987524d626dbc384e.jpg)  
Figure 3.7

where in the last expression the summation goes over all triples $( l \in I , f , g )$ in question. Claim (i) of Lemma 3.2.2 implies that if $l \neq 0$ then the sum in parentheses is equal to zero. It remains to consider the summands corresponding to $l = 0$ . Lemma 3.5 implies that in the case $r \neq j ^ { * }$ all these summands are equal to zero. This yields (3.2.d) for $r \neq j ^ { * }$ . Let $r = j ^ { * }$ . Lemma 3.5 shows that the morphisms $f , g$ corresponding to $l = 0$ are proportional to $( \mathrm { i d } _ { V _ { j } } \otimes q ) b _ { V _ { j } }$ and $d _ { V _ { i } } ^ { - } ( \mathrm { i d } _ { V _ { j } } \otimes q ^ { - 1 } )$ where $q$ is an isomorphism $V _ { j } ^ { * }  V _ { r }$ . Therefore without loss of generality we may assume that the decomposition of the identity endomorphism of $V _ { j } \otimes V ,$ involves only one pair $( f \colon \mathbb { 1 } \to V _ { j } \otimes V _ { r } , g : V _ { j } \otimes V _ { r } \to \mathbb { 1 } )$ ) corresponding to $l = 0$ . We have

$$
f = k \left(\mathrm{id} _ {V _ {j}} \otimes q\right) b _ {V _ {j}} \text { and } g = k ^ {\prime} d _ {V _ {j}} ^ {-} \left(\mathrm{id} _ {V _ {j}} \otimes q ^ {- 1}\right)\tag{3.6.a}
$$

with $k , k ^ { \prime } \in K$ . Let us show ˇrst that $k k ^ { \prime } = ( \dim ( j ) ) ^ { - 1 }$ . Composing this decompo sition of the identity endomorphism of $V _ { j } \otimes V _ { r }$ from the left with $d _ { V _ { i } } ^ { - } ( \mathrm { i d } _ { V _ { j } } \otimes q ^ { - 1 } )$ ) and from the right with $( \mathrm { i d } _ { V _ { j } } \otimes q ) b _ { V _ { j } }$ we get a decomposition of $d _ { V _ { i } } ^ { - } b _ { V _ { j } } : \mathbb { 1 } \to \mathbb { 1 }$ into a sum of several morphisms $\mathbb { 1 } \to \mathbb { 1 }$ passing through certain $\{ V _ { l } \} _ { l }$ with $l \neq 0$ and the morphism

$$
d _ {V _ {j}} ^ {-} \left(\mathrm{id} _ {V _ {j}} \otimes q ^ {- 1}\right) f g \left(\mathrm{id} _ {V _ {j}} \otimes q\right) b _ {V _ {j}} = k k ^ {\prime} \left(d _ {V _ {j}} ^ {-} b _ {V _ {j}}\right) ^ {2}: \mathbb {1} \rightarrow \mathbb {1}.
$$

The endomorphisms of & of the ˇrst type are equal to zero. Hence $d _ { V _ { j } } ^ { - } b _ { V _ { j } } ~ =$ $k k ^ { \prime } ( d _ { V _ { i } } ^ { - } b _ { V _ { j } } ) ^ { 2 }$ : It follows from deˇnitions that $d _ { V _ { i } } ^ { - } b _ { V _ { j } } = \dim ( j )$ . Therefore $k k ^ { \prime } =$ $( \dim ( j ) ) ^ { - 1 }$

In the case $l = 0$ the l-colored band in Figure 3.7 may be safely erased. Substituting the expressions (3.6.a) for $f$ and $g$ we easily compute that the morphism in $\mathcal { V }$ presented by the right picture in Figure 3.7 equals

$$
k k ^ {\prime} \dim (j) \sum_ {i \in I} d _ {i} \dim (i) = x.
$$

This completes the proof of (3.2.d).

The claim (iii) of the lemma follows from the claim (ii): multiplying both sides of (3.2.a) by

$$
v _ {j} ^ {- 1} v _ {r} ^ {- 1} d _ {j} (\dim (j)) ^ {- 1} S _ {j, r},
$$

summing up over all $j \in I$ , and applying (3.2.d) and (3.3.b) we get a formula equivalent to (3.2.e).

3.7. Proof of Lemma 3.2.3. Let $\Omega ^ { j }$ be the ribbon graph in $S ^ { 3 }$ consisting of one unknotted untwisted annulus with a color $j ~ \in ~ I$ . We may consider $S ^ { 3 }$ as the result of surgery on $S ^ { 3 }$ along the empty link, and use this presentation to compute $\tau ^ { \prime } ( S ^ { 3 } , \Omega ^ { j } )$ . It follows from the deˇnition of $\tau ^ { \prime }$ that

$$
\tau^ {\prime} (S ^ {3}, \Omega^ {j}) = \{\emptyset , \Omega^ {j} \} ^ {\prime} = \dim (j).
$$

We may obtain the same pair $( S ^ { 3 } , \Omega ^ { j } )$ ) by surgery on $S ^ { 3 }$ along the pair $( L , \Omega )$ shown in Figure 3.8. Here L is an unknotted circle with framing 1, and ˝ is an annulus with twisting number 1 and color j . It is clear that $\sigma _ { - } ( L ) = 1$ Therefore

$$
\tau^ {\prime} (S ^ {3}, \Omega^ {j}) = (x d _ {0}) ^ {- 1} \{L, \Omega \} ^ {\prime} = (x d _ {0}) ^ {- 1} \sum_ {i \in I} d _ {i} v _ {i} ^ {- 1} v _ {j} ^ {- 1} S _ {i, j}.
$$

Comparing these two expressions for $\tau ^ { \prime } ( S ^ { 3 } , \Omega ^ { j } )$ we get

$$
\sum_ {i \in I} d _ {i} v _ {i} ^ {- 1} v _ {j} ^ {- 1} S _ {i, j} = x d _ {0} \dim (j).
$$

Combining the last formula with (3.2.e) we get $x d _ { j } = x d _ { 0 } \dim ( j )$ : Since x is invertible in K we conclude that $d _ { j } = d _ { 0 } \dim ( j )$

![](images/7f454fd7c503fdaec6c8ed3e33792036290782b98a77f73e0c1600d77a0d61ac.jpg)  
Figure 3.8

3.8. Corollaries. Theorem 2.3.2 and its proof allow us to establish several useful identities involving the matrix S and the elements $\mathcal { D } , \Delta , \{ v _ { i } \} _ { i \in I }$ of K. It follows directly from (3.2.d), (3.2.h), and the formulas $d _ { 0 } = \Delta \mathcal { D } ^ { - 2 } = x \mathcal { D } ^ { - 2 }$ that for any $r , j \in I$ , we have

$$
\sum_ {i \in I} S _ {j, i} S _ {i, r} = \mathcal {D} ^ {2} \delta_ {j ^ {*}} ^ {r}.\tag{3.8.a}
$$

In other words $S ^ { 2 } = \mathcal { D } ^ { 2 } [ \delta _ { j * } ^ { r } ] _ { j , r }$ . Note the following curious corollary of this formula: $( \operatorname* { d e t } ( S ) ) ^ { 2 } = { \mathcal { D } } ^ { 2 \operatorname { c a r d } ( { \tilde { I } } ) }$ . Substituting $r = 0 \in I$ in (3.8.a) we get

$$
\sum_ {i \in I} \dim (i)   S _ {i, j} = \mathcal {D} ^ {2} \delta_ {j} ^ {0}.\tag{3.8.b}
$$

Another important identity is given in the following corollary.

3.8.1. Corollary. For any $r , j \in I _ { : }$ , we have

$$
\Delta \mathcal {D} ^ {- 2} \sum_ {i \in I} v _ {i} S _ {j, i} S _ {i, r} = v _ {j} ^ {- 1} v _ {r} ^ {- 1} S _ {j, r ^ {*}}.\tag{3.8.c}
$$

Substituting here $j = 0 \in I$ we get

$$
\Delta \mathscr {D} ^ {- 2} \sum_ {i \in I} v _ {i} \mathrm{dim} (i) S _ {i, r} = v _ {r} ^ {- 1} \mathrm{dim} (r).\tag{3.8.d}
$$

Proof of Corollary. Let $H _ { j , r ^ { * } }$ be the Hopf link drawn in Figure I.2.12 with V and W being $V _ { j }$ and $V _ { r ^ { * } }$ respectively. We compute $\tau ( S ^ { 3 } , H _ { j , r ^ { * } } )$ ) in two different ways. We have

$$
\tau (S ^ {3}, H _ {j, r ^ {*}}) = \mathfrak {D} ^ {- 1} F (H _ {j, r ^ {*}}) = \mathfrak {D} ^ {- 1} S _ {j, r ^ {*}}.\tag{3.8.e}
$$

The pair $( S ^ { 3 } , H _ { j , r ^ { * } } )$ may be obtained by surgery on $S ^ { 3 }$ along the pair $( L , \Omega )$ drawn in Figure 3.9. Here $L$ is a trivial knot with framing 1 linking two other components which form ˝. It is easy to see that the Kirby 1-move along the only component of L transforms (L; ˝) into $( \varnothing , H _ { j , r ^ { * } } )$ . Therefore the surgery on $S ^ { 3 }$ along $( L , \Omega )$ produces $( S ^ { 3 } , H _ { j , r ^ { * } } )$ and we may employ $( L , \Omega )$ to compute $\tau ( S ^ { 3 } , H _ { j , r ^ { * } } )$ . To this end we use (1.5.a) and Corollary I.2.8.1. This gives

![](images/ac9186e9c887ea14a83b50f340d8c5faa1c3ba9e25ccac9a961f7028aa9bfe97.jpg)  
Figure 3.9

$$
\tau (S ^ {3}, H _ {j, r ^ {*}}) = \Delta \mathcal {D} ^ {- 3} \sum_ {i \in I} v _ {i} v _ {j} v _ {r} S _ {j, i} S _ {i, r}.
$$

Comparing this formula with (3.8.e) we get (3.8.c).

3.9. Action of $S L ( 2 , \mathbb { Z } )$ . The matrix ${ \cal { S } } = [ { \cal { S } } _ { i , j } ] _ { i , j \in I }$ plays an important role in the deˇnition of modular categories. Here we show that S may be used to construct a projective linear representation of the matrix group $S L ( 2 , \mathbb { Z } )$ ). This enlightens the role of the non-degeneracy axiom (1.4.4).

Consider the diagonal square matrix $T = [ \delta _ { i } ^ { j } v _ { i } ] _ { i , j \in { I } }$ and the involutive square matrix $J = [ \delta _ { i ^ { * } } ^ { j } ] _ { i , j \in I }$ of order card(I). The rows and columns of these matrices are numerated by elements of the set I. It is easy to verify that both ${ \cal { S } } = [ { \cal { S } } _ { i , j } ] _ { i , j \in I }$ and T commute with J. The formulas (3.8.a) and (3.8.c) may be rewritten as follows: $S ^ { 2 } = \mathcal { D } ^ { 2 } J$ and $\Delta \mathcal { D } ^ { - 2 } S T S = T ^ { - 1 } S J T ^ { - 1 }$

The group SL(2; Z) is generated by two matrices

$$
s = \left[ \begin{array}{c c} 0 & - 1 \\ 1 & 0 \end{array} \right], \quad t = \left[ \begin{array}{c c} 1 & 1 \\ 0 & 1 \end{array} \right].
$$

Here is a generating system of relations: $s ^ { 4 } = 1 , ( t s ) ^ { 3 } = s ^ { 2 }$ . The assignments $s \mapsto { \mathcal { D } } ^ { - 1 } S$ and $t \mapsto T ^ { - 1 }$ deˇne a projective linear representation of $S L ( 2 , \mathbb { Z } )$ in the group of invertible matrices over K of order card(I). Indeed, $( { \mathcal { D } } ^ { - 1 } S ) ^ { 4 } = 1$ and

$$
(\mathscr {D} ^ {- 1} T ^ {- 1} S) ^ {3} = \mathscr {D} ^ {- 3} (T ^ {- 1} S J T ^ {- 1}) J ^ {- 1} S T ^ {- 1} S = \Delta \mathscr {D} ^ {- 5} S T S J ^ {- 1} S T ^ {- 1} S =
$$

$$
= \Delta \mathscr {D} ^ {- 3} S ^ {2} = \Delta \mathscr {D} ^ {- 1} (\mathscr {D} ^ {- 1} S) ^ {2}.
$$

Because of the factor $\Delta \mathcal { D } ^ { - 1 }$ we get a projective representation and not just a linear one. The nature of this representation will become clearer in Chapter IV.

3.10. Exercises. 1. Prove that for any $r \in I$

$$
\Delta^ {- 1} \sum_ {i \in I} v _ {i} ^ {- 1} \dim (i) S _ {i, r} = v _ {r} \dim (r).\tag{3.10.a}
$$

Hint: apply (3.8.d) to the mirror category or use (3.2.e).

2. Verify the equality in Figure 3.10 where i is an arbitrary element of I. Show that if the color of the left vertical strand is replaced with $j \neq i$ then the sum on the left-hand side is equal to 0. (Hint: use the same argument as in Section 3.6.)

3. Verify that the projective linear representation of $S L ( 2 , \mathbb { Z } )$ determined by the mirror modular category $\overline { { \mathcal { V } } }$ transforms the generators s; t into ${ \mathcal { D } } ^ { - 1 } S J ~ =$ $[ \mathcal { D } ^ { - 1 } S ( i , j ^ { * } ) ] _ { i , j \in I }$ and T respectively.

![](images/74d9182bba93f62f23e3dca2f748fdaf6d1287b0677b401e90984700cdd3ea89.jpg)  
Figure 3.10

## 4. Computations in semisimple categories

4.0. Outline. We introduce semisimple (ribbon) categories generalizing modular categories. The main difference is that the family of simple objects dominating a semisimple category may be inˇnite. Semisimple categories share many algebraic features of modular categories and form a natural setting for the study of modules of morphisms, multiplicities, 6j -symbols, etc.

Semisimple categories, being ribbon categories, give rise to invariants of links and ribbon graphs in $\mathbb { R } ^ { 3 }$ . However, they do not lead to invariants of 3-manifolds. This makes them less interesting for a topologist than modular categories. The reader interested mainly in 3-manifold invariants may restrict himself everywhere to modular categories.

We establish here a number of useful results concerned with modules of mor phisms in semisimple and modular categories. In particular, we establish the Verlinde-Moore-Seiberg formula computing multiplicities of tensor products in terms of the matrix S. This and other formulas obtained in this section will be used in Chapters VII and X.

4.1. Semisimple categories. Usually, by a semisimple category one means an abelian category whose objects split as direct sums of simple objects. We shall use the term \semisimple category" in a related but different sense. We restrict ourselves to ribbon categories and do not involve direct sums of objects. Here is a precise deˇnition. A semisimple category is a pair consisting of a ribbon Ab-category $\mathcal { V }$ and a family $\{ V _ { i } \} _ { i \in I }$ of simple objects of $\mathcal { V }$ satisfying axioms (1.4.1), (1.4.2), (1.4.3), and the following axiom:

(4.1.1) (Schur's axiom). For any distinct $i , j \in I$ , we have Hom $( V _ { i } , V _ { j } ) = 0$

It follows from Lemma 1.5 that all modular categories are semisimple. It is obvious that a semisimple category $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ is modular if and only if the set I is ˇnite and axiom (1.4.4) is fulˇlled. For instance, the category constructed in Section I.1.7.2 with inˇnite G is semisimple but not modular.

A part of results pertaining to modular categories directly extends to semisimple categories. It follows from the axioms that for any distinct $i , j ~ \in ~ I$ , the objects $V _ { i } , V _ { j }$ are not isomorphic. Therefore for each $i \in I .$ , there exists exactly one $i ^ { * } \in I$ such that $V _ { i ^ { * } }$ is isomorphic to $V _ { i } ^ { * }$ . The formula $i \mapsto i ^ { * }$ deˇnes an involution in the set I. Corollary I.2.6.2 implies that $0 ^ { * } = 0$ . We shall use the notation dim $( i ) = \dim ( V _ { i } )$ and $S _ { i , j } = \mathrm { t r } ( c _ { V _ { i } , V _ { i } } \circ c _ { V _ { i } , V _ { j } } )$ for $i , j \in I$

Semisimple categories over a ˇeld (considered up to the choice of objects $\{ V _ { i } \} _ { i \in I }$ in their isomorphism classes) may be invariantly characterized as ribbon Ab-categories over a ˇeld such that all objects are dominated by simple ones, and Schur's axiom (4.1.1) is fulˇlled (cf. Remark 1.8).

A semisimple category is called strict if its underlying monoidal category is strict.

4.2. Modules of morphisms. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a semisimple category with ground ring K. For objects V; W of , we may consider the K-module Hom(V; W). The next four lemmas establish basic properties of these modules.

4.2.1. Lemma. For any objects V; W of , the K-module Hom(V; W) is projective. For any object W of , there is only a ˇnite number of $i \in I$ such that Hom $( V _ { i } , W ) \neq 0$

Recall that by projective modules we mean ˇnitely generated projective modules.

Proof of Lemma. By the axiom of domination, the object W is dominated by the family $\{ V _ { i } \} _ { i \in I } . \mathrm { L e t } \ \{ V _ { i ( r ) } \} _ { i }$ be a ˇnite set consisting of objects of this family (possibly with repetitions) and let $\{ f _ { r } : V _ { i ( r ) } \to W , g _ { r } : W \to V _ { i ( r ) } \}$ be a family of morphisms such that $\begin{array} { r } { \mathrm { i d } _ { W } = \sum _ { r } f _ { r } g _ { r } } \end{array}$

Choose $i \in I$ . Set $H _ { i } = \oplus _ { r } { \mathrm { H o m } } ( V _ { i } , V _ { i ( r ) } )$ and $J _ { i } = \mathrm { H o m } ( V _ { i } , W )$ . Consider the K-linear homomorphisms

$$
h \mapsto \oplus_ {r} (g _ {r} h): J _ {i} \to H _ {i} \quad \text { and } \quad \oplus_ {r} h _ {r} \mapsto \sum_ {r} f _ {r} h _ {r}: H _ {i} \to J _ {i}.
$$

The composition $J _ { i } \to J _ { i }$ of these two homomorphisms transforms $h \in J _ { i }$ into $\begin{array} { r } { \sum _ { r } f _ { r } g _ { r } h \ = \ \mathrm { i d } _ { W } h \ = \ h } \end{array}$ . Therefore these homomorphisms are nothing but an embedding of $J _ { i }$ into $H _ { i }$ and a left inverse to this embedding. Thus, $J _ { i }$ is a direct summand of $H _ { i \cdot } \mathrm { ~ I f ~ } i \neq i ( r )$ for all r then $H _ { i } = 0$ and therefore $J _ { i } = 0$ . This proves the second claim of the lemma.

Let us prove the ˇrst claim. It follows from the axioms that Hom $( V _ { 0 } , V _ { i ( r ) } ) = 0$ if $i ( r ) \neq 0$ and Hom $( V _ { 0 } , V _ { i ( r ) } ) = K { \mathrm { ~ i f ~ } } i ( r ) = 0 $ . Thus, $H _ { 0 } = \oplus _ { r } { \mathrm { H o m } } ( V _ { 0 } , V _ { i ( r ) } )$ is a free K-module of ˇnite rank and its direct summand $J _ { 0 } = { \mathrm { H o m } } ( V _ { 0 } , W )$ is a projective module. This proves the ˇrst claim of the lemma in the case $V = V _ { 0 } = \mathbb { 1 }$ . The case of arbitrary V follows from the equalities

$$
\operatorname{Hom} (V, W) = \operatorname{Hom} (\mathbb {1} \otimes V, W) = \operatorname{Hom} (\mathbb {1}, W \otimes V ^ {*})
$$

(cf. Exercise I.1.8.1).

4.2.2. Lemma. Let V; W be objects $o f ^ { \mathrm { \ q } }$ . For each $i \in I$ , the composition of morphisms deˇnes a K-homomorphism

$$
\operatorname{Hom} (V, V _ {i}) \otimes_ {K} \operatorname{Hom} (V _ {i}, W) \to \operatorname{Hom} (V, W).\tag{4.2.a}
$$

The direct sum of these homomorphisms is an isomorphism

$$
\bigoplus_ {i \in I} (\operatorname{Hom} (V, V _ {i}) \otimes_ {K} \operatorname{Hom} (V _ {i}, W)) \to \operatorname{Hom} (V, W).\tag{4.2.b}
$$

Proof. Denote the homomorphisms (4.2.a) and (4.2.b) by $u _ { i }$ and u respectively. The semisimplicity of $\mathcal { V }$ implies that the identity endomorphism of W can be decomposed into a sum of morphisms passing through $\{ V _ { i } \} _ { i \in I }$ . Every morphism $f { \vdots }$ $V  W$ equals id<sub>W</sub>f and therefore can be decomposed into a sum of morphisms passing through $\{ V _ { i } \} _ { i \in I }$ . It is clear that each composition $V  V _ { i }  W$ belongs to the image of $u _ { i }$ . This implies surjectivity of u.

Let us prove that every homomorphism $u _ { j }$ with $j \in I$ is injective. Fix a ˇnite set $\{ V _ { i ( r ) } \}$ of objects of the family $\{ V _ { i } \} _ { i \in I }$ (possibly with repetitions) and ˇx a family of morphisms $\{ f _ { r } : V _ { i ( r ) } \to W , g _ { r } : W \to V _ { i ( r ) } \} _ { n }$ such that $\begin{array} { r } { \mathrm { i d } _ { W } = \sum _ { r } f _ { r } g _ { r } } \end{array}$ Here r runs over a certain ˇnite set R.

Let $\{ \alpha _ { q } : V \to V _ { j } , \beta _ { q } : V _ { j } \to W \} _ { q }$ be an arbitrary (ˇnite) family of morphisms such that $\begin{array} { r } { \sum _ { q } \alpha _ { q } \otimes \beta _ { q } \in \mathrm { K e r } ( u _ { j } ) } \end{array}$ . In other words ${ \textstyle \sum _ { q } } \beta _ { q } \alpha _ { q } = 0 \in \mathrm { H o m } ( V , W )$ For any q, we have

$$
\beta_ {q} = \left(\sum_ {r \in R} f _ {r} g _ {r}\right) \beta_ {q} = \sum_ {r \in R, i (r) = j} f _ {r} g _ {r} \beta_ {q}.
$$

Note that when $i ( r ) = j$ the composition $g _ { r } \beta _ { q } : V _ { j } \to V _ { j }$ is multiplication by a certain $z ( r , q ) \in K$ . Thus,

$$
\beta_ {q} = \sum_ {r \in R, i (r) = j} z (r, q) f _ {r}.
$$

Therefore

$$
\sum_ {q} \alpha_ {q} \otimes \beta_ {q} = \sum_ {q} \sum_ {r \in R, i (r) = j} z (r, q) \alpha_ {q} \otimes f _ {r} = \sum_ {q} \sum_ {r \in R, i (r) = j} g _ {r} \beta_ {q} \alpha_ {q} \otimes f _ {r}.
$$

The assumption $\begin{array} { r } { \sum _ { q } \beta _ { q } \alpha _ { q } = 0 } \end{array}$ implies that the last expression equals 0. Hence $\mathrm { K e r } ( u _ { i } ) = 0$

Now we can prove injectivity of u. Let $h \in \mathop { \mathrm { K e r } } ( u )$ . Present h as a sum $\textstyle \sum _ { j \in I } h _ { j }$ where $h _ { j } \in \mathrm { H o m } ( V , V _ { j } ) \otimes _ { K } \mathrm { H o m } ( V _ { j } , W )$ . It sufˇces to show that $g _ { r } \circ u _ { j } ( h _ { j } ) = 0$ for all $j , r .$ . Indeed, this would imply that $u _ { j } ( h _ { j } ) = \mathrm { i d } _ { W } \circ u _ { j } ( h _ { j } ) = 0$ and since $u _ { j }$ is injective we would have $h _ { j } = 0$ for all j .

We have $\begin{array} { r } { 0 = u ( h ) = \sum _ { i \in I } u _ { j } ( h _ { j } ) } \end{array}$ . If $i ( r ) \neq j$ then $g _ { r } \circ u _ { j } ( h _ { j } ) = 0$ since any morphism $V _ { j } \to V _ { i ( r ) }$ is equal to zero. If $i ( r ) = j$ then

$$
g _ {r} \circ u _ {j} (h _ {j}) = g _ {r} \circ (u (h) - \sum_ {i \in I, i \neq j} u _ {i} (h _ {i})) = g _ {r} \circ u (h) - \sum_ {i \in I, i \neq j} g _ {r} \circ u _ {i} (h _ {i}) = 0.
$$

This completes the proof of the lemma.

4.2.3. Lemma. For any objects V; W of , the pairing $( x , y ) \mapsto \operatorname { t r } ( y \circ x )$ Hom $( V , W ) \otimes _ { K } \operatorname { H o m } ( W , V ) \to K$ is non-degenerate.

We say that a K-bilinear pairing $H _ { 1 } \otimes _ { K } H _ { 2 } \to K$ is non-degenerate if the adjoint homomorphisms $H _ { 1 } \to \operatorname { H o m } ( H _ { 2 } , K )$ ) and $H _ { 2 } \to \operatorname { H o m } ( H _ { 1 } , K )$ are isomorphisms. Recall the notation $H ^ { \star } = \operatorname { H o m } ( H , K )$ where H is a K-module and Hom(H; K) is considered as a K-module in the usual way.

Proof of Lemma. Set $H _ { 1 } = \operatorname { H o m } ( V , W )$ and $H _ { 2 } = \operatorname { H o m } ( W , V )$ ). Denote by w the homomorphism $H _ { 1 } \to H _ { 2 } ^ { \star }$ adjoint to the pairing $( x , y ) \mapsto \operatorname { t r } ( y x ) : H _ { 1 } \otimes _ { K } H _ { 2 } \to$ K. We prove below that w is an isomorphism. Exchanging the roles of V and W we get that the homomorphism $H _ { 2 } \to H _ { 1 } ^ { \star }$ adjoint to the same pairing is also an isomorphism.

Consider ˇrst the case $V = \mathbb { 1 }$ so that $H _ { 1 } = \operatorname { H o m } ( \mathbb { 1 } , W )$ and $H _ { 2 } = \operatorname { H o m } ( W , \mathbb { 1 } )$ Present $\mathrm { i d } _ { W }$ in the form id $\begin{array} { r } { { \bf \Sigma } _ { w } = \sum _ { r } f _ { r } { \bf g } _ { r } } \end{array}$ where r runs over a ˇnite set R, and $f _ { r } : V _ { i ( r ) }  W , g _ { r } : W  V _ { i ( r ) }$ are certain morphisms with $i ( r ) \in I$ . For $x \in H _ { 1 }$ we have

$$
x = \sum_ {r} f _ {r} g _ {r} x = \sum_ {r, i (r) = 0} f _ {r} g _ {r} x = \sum_ {r, i (r) = 0} f _ {r} \operatorname{tr} \left(g _ {r} x\right).
$$

Here the second equality follows from the Schur axiom (4.1.1) and the third equality follows from Lemma I.1.5.1. Therefore, if $x \neq 0$ then $\operatorname { t r } ( g x ) \neq 0$ for a certain $g \in H _ { 2 }$ . This yields injectivity of w. Let us prove surjectivity. $\mathrm { L e t } z \in H _ { 2 } ^ { \star }$ Set

$$
x = \sum_ {r, i (r) = 0} z (g _ {r}) f _ {r} \in H _ {1}.
$$

We shall prove that $w ( x ) = z$ . It sufˇces to show that $\operatorname { t r } ( y x ) = z ( y )$ for any $y \in H _ { 2 }$ . We have

$$
\begin{array}{l} \operatorname{tr} (y x) = \sum_ {r, i (r) = 0} z (g _ {r}) \operatorname{tr} (y f _ {r}) = \sum_ {r, i (r) = 0} z (\operatorname{tr} (y f _ {r}) g _ {r}) = \\ \qquad = \sum_ {r, i (r) = 0} z (y f _ {r} g _ {r}) = z (y \sum_ {r, i (r) = 0} f _ {r} g _ {r}) = z (y). \end{array}
$$

In the case of arbitrary V we have canonical isomorphisms

$$
\alpha : H _ {1} \to \operatorname{Hom} (\mathbb {1}, W \otimes V ^ {*}), \quad \beta : H _ {2} \to \operatorname{Hom} (W \otimes V ^ {*}, \mathbb {1})
$$

(see Exercises I.1.8.1 and I.2.9.3). It is easy to deduce from the geometric interpretation of the trace that for any $x \in H _ { 1 } , y \in H _ { 2 }$ , we have $\operatorname { t r } ( y x ) = \operatorname { t r } ( \beta ( y ) \alpha ( x ) )$ Therefore the general case of Lemma follows from the case $V = \mathbb { 1 }$

4.2.4. Lemma. For any simple object $V o f \mathcal { V } _ { : }$ , its dimension dim(V) is invertible in K.

Proof. With respect to the generator id of $\mathrm { H o m } ( V , V ) = K$ the pairing $( x , y ) \mapsto$ tr(yx) : Hom $( V , V ) \otimes _ { K } \mathrm { H o m } ( V , V ) \to K$ is presented by the $1 \times 1 { \mathrm { - m a t r i x } } \left[ { \mathrm { t r } } ( { \mathrm { i d } } _ { V } ) \right]$ Non-degeneracy of this pairing implies that dim $( V ) = \operatorname { t r } ( \operatorname { i d } _ { V } )$ is invertible in K.

4.3. Dimension of modules of morphisms. Recall the dimension Dim of projec tive modules over a commutative ring introduced in Section I.1.7.1. Lemma I.1.5.1 implies that Dim is multiplicative with respect to tensor multiplication of modules. Corollary I.2.8.2 implies that $\mathrm { D i m } ( X ^ { \star } ) = \mathrm { D i m } ( X )$ for any projective module X. It is easy to deduce from deˇnitions that Dim is additive with respect to the direct sum of modules. At the end of this subsection we shall show that the dimension Dim and the trace Tr of endomorphisms of projective modules, introduced in Section I.1.7.1, generalize the usual dimension and trace of endomorphisms for free modules.

Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a semisimple category with ground ring K. Lemma 4.2.1 al lows us to consider for any objects $V , W$ of $\mathcal { V }$ the dimension Dim $( { \mathrm { H o m } } ( V , W ) ) \in$ K. Lemma 4.2.3 implies that Dim $( \mathrm { H o m } ( V , W ) ) = \mathrm { D i m } \left( \mathrm { H o m } ( W , V ) \right)$

For any $i \in I$ and any object W of $\mathcal { V }$ , set

$$
\operatorname{Dim} _ {i} (W) = \operatorname{Dim} \left(\operatorname{Hom} \left(V _ {i}, W\right)\right) = \operatorname{Dim} \left(\operatorname{Hom} \left(W, V _ {i}\right)\right) \in K.
$$

By Lemma 4.2.1, for any W, there is only a ˇnite number of $i \in I$ such that $\mathrm { D i m } _ { i } ( W ) \neq 0$ . Lemma 4.2.2 implies that for any objects $V , W$

$$
\mathrm{Dim} \left(\mathrm{Hom} (V, W)\right) = \sum_ {i \in I} \mathrm{Dim} _ {i} (V) \mathrm{Dim} _ {i} (W).
$$

4.3.1. Lemma. For any integer $n \geq 0 ,$ , we have Dim $( K ^ { n } ) = n \cdot 1 _ { K } \in K$ . For any K-linear homomorphism $f \colon K ^ { n } \to K ^ { n }$ , the trace $\operatorname { T r } ( f )$ is the standard trace off deˇned as the sum of the diagonal entries of a matrix off .

We note that the distinction between $n \in \mathbb { Z }$ and $n \cdot 1 _ { K } \in K$ may be essential when K has non-zero characteristic.

Proof of Lemma. Set $X = K ^ { n }$ . Since $\operatorname { D i m } ( X ) = \operatorname { T r } ( \operatorname { i d } _ { X } )$ it sufˇces to prove the part of the lemma concerned with Tr. Letf be an endomorphism of X and let $\{ f _ { r s } \}$ be the matrix of f with respect to a basis $e _ { 1 } , \ldots , e _ { n }$ of X so that $\begin{array} { r } { f ( e _ { r } ) = \sum _ { s } f _ { r s } e _ { s } } \end{array}$ for all $r = 1 , \ldots , n$ . Let $e _ { 1 } ^ { \star } , \ldots , e _ { n } ^ { \star }$ be the dual basis of $X ^ { \star } = \operatorname { H o m } _ { K } ( X , K )$ : By deˇnition $\operatorname { T r } ( f ) = d _ { X } { P _ { X , X ^ { \star } } } ( f \otimes \operatorname { i d } _ { X ^ { \star } } ) b _ { X }$ . Here the homomorphism $b _ { X } : K \to X \otimes$ $X ^ { \star }$ transforms 1 into $\scriptstyle \sum _ { r = 1 } ^ { n } e _ { r } \otimes e _ { r } ^ { \star }$ , the homomorphism $P _ { X , X ^ { \star } } : X \otimes X ^ { \star } \to X ^ { \star } \otimes X$ is the "ip $x \otimes y \mapsto y \otimes x$ , and the homomorphism $d _ { X } : X ^ { \star } \otimes X \to K$ transforms $e _ { r } ^ { \star } \otimes e _ { s }$ into $\delta _ { s } ^ { r }$ : A direct computation shows that $\textstyle { \mathrm { T r } } ( f ) = \sum _ { r = 1 } ^ { n } f _ { r r }$

4.4. Lemma. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a strict semisimple category. Let ˝ be a vcolored ribbon $( 0 , 0 ) \ – g r a p h$ in $S ^ { 3 }$ over containing an annulus component \` of color V. Let $\Omega ^ { k }$ be the same v-colored ribbon graph with the color of \` replaced by $V _ { k }$ with $k \in { I }$ . Then

$$
F (\Omega) = \sum_ {k \in I} \mathrm{Dim} _ {k} (V)   F (\Omega^ {k}).
$$

The sum on the right-hand side contains only a ˇnite number of non-zero summands and is well-deˇned even when the set I is inˇnite. Applying Lemma 4.4 to the trivial knot in $\mathbb { R } ^ { 3 }$ colored with an object V of $\mathcal { V }$ we obtain

$$
\dim (V) = \sum_ {k \in I} \operatorname{Dim} _ {k} (V) \dim (k).\tag{4.4.a}
$$

Proof of Lemma. Let $\{ V _ { i ( r ) } \} _ { r \in R }$ be a ˇnite set of objects of the family $\{ V _ { i } \} _ { i \in I }$ and let $\{ f _ { r } ~ : ~ V _ { i ( r ) } \to ~ V , g _ { r } : V \to { \ V } _ { i ( r ) } \} _ { r \in R }$ be a family of morphisms such that i $\begin{array} { r } { \operatorname { l } _ { V } = \sum _ { r \in R } f _ { r } g _ { r } } \end{array}$ . For each $r \in R$ , the morphism $g _ { r } f _ { r } : V _ { i ( r ) } \to V _ { i ( r ) }$ is multiplication by a certain element of K. Denote this element by $z _ { r }$ .

Choose $k \in { I }$ . Denote by $R _ { k }$ the subset of the set R consisting of $r \in R$ such that $i ( r ) = k$ . Let us prove that

$$
\operatorname{Dim} _ {k} (V) = \sum_ {r \in R _ {k}} z _ {r}.\tag{4.4.b}
$$

Note ˇrst that the K-module $H _ { k } = \oplus _ { r \in R } { \mathrm { H o m } } ( V _ { k } , V _ { i ( r ) } )$ is free; it has a basis numerated by elements of $R _ { k } . ~ \mathrm { A s }$ in the proof of Lemma 4.2.1 the formula $h \mapsto$ $\oplus _ { r \in R } g _ { r } h$ deˇnes a K-linear embedding Hom $( V _ { k } , V ) \to H _ { k }$ , say $\alpha _ { k }$ , and the formula $\begin{array} { r } { \bigoplus _ { r \in R } h _ { r } \mapsto \sum _ { r \in R } f _ { r } h _ { \prime } } \end{array}$ deˇnes its left inverse $H _ { k } \to \operatorname { H o m } ( V _ { k } , V )$ , say $\beta _ { k }$

Therefore

$$
\operatorname{Dim} _ {k} (V) = \operatorname{Dim} \left(\operatorname{Hom} \left(V _ {k}, V\right)\right) = \operatorname{Tr} \left(\operatorname{id} _ {\operatorname{Hom} \left(V _ {k}, V\right)}\right) = \operatorname{Tr} \left(\beta_ {k} \alpha_ {k}\right) = \operatorname{Tr} \left(\alpha_ {k} \beta_ {k}\right).
$$

Lemma 4.3.1 allows us to compute the trace Tr of $\alpha _ { k } \beta _ { k } : H _ { k } \to H _ { k }$ in the usual way using the basis of $H _ { k }$ mentioned above. It is easy to see that $\mathrm { T r } ( \alpha _ { k } \beta _ { k } ) =$ $\textstyle \sum _ { r \in R _ { k } } z _ { r }$ : This implies (4.4.b).

To compute F(˝) we use the same trick as in the proof of Corollaries I.2.8.1 and I.2.8.3. Namely, we take a vertical strand of \` directed downwards and replace a small segment of this strand by a coupon colored with $\mathrm { i d } _ { V }$ . This transformation does not change the operator invariant F of the ribbon graph. Using linearity of F with respect to colors of coupons and the equality i $\begin{array} { r } { \mathrm { d } _ { V } = \sum _ { r \in R } f _ { r } g _ { r } } \end{array}$ we get $\begin{array} { r } { F ( \Omega ) = \sum _ { r \in R } F ( \Omega _ { r } ) } \end{array}$ where $\Omega _ { r }$ is the v-colored ribbon graph obtained from ˝ by replacing the same segment of $\ell$ with two coupons colored by $f _ { r } , g _ { r }$ and a short vertical strand between them colored by $V _ { i ( r ) }$ and directed downwards. Pushing the upper coupon (colored with $f _ { r } )$ along \` we deform $\Omega _ { r }$ so that in the ˇnal position this coupon lies below the coupon colored with $g _ { r }$ . Denote the resulting v-colored ribbon graph by $\Omega _ { r } ^ { \prime }$ . Apart from the position of the two coupons on $\ell ,$ the ribbon graph $\Omega _ { r } ^ { \prime }$ differs from $\Omega _ { r }$ only in that the color of \` has been changed to $V _ { i ( r ) }$ . The isotopy invariance of F implies that $F ( \Omega _ { r } ^ { \prime } ) = F ( \Omega _ { r } )$ . Finally we replace our two coupons on $\Omega _ { r } ^ { \prime }$ by one coupon colored with the composition $g _ { r } f _ { r } : V _ { i ( r ) } \to V _ { i ( r ) }$ . Denote the resulting v-colored ribbon graph by $\Omega _ { r } ^ { \prime \prime }$ . Clearly, $F ( \Omega _ { r } ^ { \prime \prime } ) = F ( \Omega _ { r } ^ { \prime } ) = F ( \Omega _ { r } )$ . On the other hand, $g _ { r } f _ { r }$ is multiplication by $z _ { r } \in K$ and therefore $F ( \Omega _ { r } ^ { \prime \prime } ) = z _ { r } F ( \Omega ^ { i ( r ) } )$ . (Recall that $\Omega ^ { k }$ is obtained from ˝ by replacing the color of \` with $V _ { k } . )$ Combining these computations we get

$$
F (\Omega) = \sum_ {r \in R} F \left(\Omega_ {r} ^ {\prime \prime}\right) = \sum_ {r \in R} z _ {r} F \left(\Omega^ {i (r)}\right) = \sum_ {k \in I} \sum_ {r \in R _ {k}} z _ {r} F \left(\Omega^ {k}\right) = \sum_ {k \in I} \operatorname{Dim} _ {k} (V) F \left(\Omega^ {k}\right).
$$

4.5. Applications to multiplicities. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a strict semisimple category with ground ring K. For $i , j , k \in I$ , the multiplicity of $V _ { k }$ in $V _ { i } \otimes V _ { j }$ is deˇned to be

$$
h _ {k} ^ {i j} = \operatorname{Dim} _ {k} (V _ {i} \otimes V _ {j}) = \operatorname{Dim} \left(\operatorname{Hom} (V _ {k}, V _ {i} \otimes V _ {j})\right) \in K.\tag{4.5.a}
$$

Multiplicities will play an important technical role in this book.

It is obvious that

$$
h _ {k} ^ {i j} = h _ {k} ^ {j i} = h _ {i ^ {*}} ^ {k ^ {*} j} = h _ {i ^ {*}} ^ {j k ^ {*}} = h _ {j ^ {*}} ^ {i k ^ {*}} = h _ {j ^ {*}} ^ {k ^ {*} i}.
$$

Lemma 4.2.1 shows that for given $i , j$ , there exist only a ˇnite number of $k \in { I }$ such that $h _ { k } ^ { i j } \neq 0$ . A more symmetric version of multiplicities is deˇned by the formula

$$
h ^ {i j k} = \operatorname{Dim} (\operatorname{Hom} (\mathbb {1}, V _ {i} \otimes V _ {j} \otimes V _ {k})) \in K.
$$

It is clear that $h ^ { i j k }$ is an invariant of the unordered triple $\{ i , j , k \}$ and that $h ^ { i j k } =$ $h _ { k ^ { * } } ^ { i j }$

Multiplicities are closely related to the dimensions of objects of $\mathcal { V } .$ . A simple result in this direction may be obtained by application of formula (4.4.a) to $V = V _ { i } \otimes V _ { j }$ . This gives

$$
\dim (i) \dim (j) = \sum_ {k \in I} h _ {k} ^ {i j} \dim (k).\tag{4.5.b}
$$

Here is another useful formula: for any $i , j \in I$ and any object $V$ of $\mathcal { V } ,$ , we have

$$
\operatorname{Dim} _ {i} \left(V _ {j} \otimes V\right) = \sum_ {k \in I} h _ {i} ^ {j k} \operatorname{Dim} _ {k} (V).\tag{4.5.c}
$$

Indeed, Lemma 4.2.2 implies that

$$
\operatorname{Hom} \left(V _ {i}, V _ {j} \otimes V\right) = \operatorname{Hom} \left(V _ {j} ^ {*} \otimes V _ {i}, V\right) = \bigoplus_ {k \in I} \left(\operatorname{Hom} \left(V _ {j} ^ {*} \otimes V _ {i}, V _ {k}\right) \otimes \operatorname{Hom} \left(V _ {k}, V\right)\right).
$$

Computing the dimension and taking into account that Hom $( V _ { j } ^ { * } \otimes V _ { i } , V _ { k } ) =$ Hom $( V _ { i } , V _ { j } \otimes V _ { k } )$ we get (4.5.c).

4.5.1. Theorem (the Verlinde-Moore-Seiberg formula). Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a strict semisimple category. For any $i , j , r \in I $ , we have

$$
\sum_ {k \in I} h _ {k} ^ {i j} S _ {k, r} = (\dim (r)) ^ {- 1} S _ {i, r} S _ {j, r}.\tag{4.5.d}
$$

This formula generalizes formula (4.5.b) which corresponds to $r = 0$ . Invertibility of dim(r) used in (4.5.d) follows from Lemma 4.2.4.

ProofofTheorem. Denote by L the colored 3-component link in $S ^ { 3 }$ with zero framing presented in Figure 4.1. It is easy to compute that $F ( L ) = ( \dim ( r ) ) ^ { - 1 } S _ { i , r } S _ { j , r }$ (cf. the proof of Lemma 1.5). On the other hand, Corollary I.2.8.3 implies that $F ( L ) = F ( L ^ { \prime } )$ where $L ^ { \prime }$ is the Hopf link with zero framing whose components are colored with $V _ { r }$ and $V _ { i } \otimes V _ { j }$ . Lemma 4.4 implies that

$$
F (L) = F (L ^ {\prime}) = \sum_ {k \in I} h _ {k} ^ {i j} S _ {k, r}.
$$

These equalities imply (4.5.d).

4.5.2. Theorem. Let $( { \mathcal { V } } , \{ V _ { i } \} _ { i \in I } )$ be a modular category. Then for any $i , j , k \in I$

$$
h _ {k} ^ {i j} = \mathscr {D} ^ {- 2} \sum_ {r \in I} (\dim (r)) ^ {- 1} S _ {i, r} S _ {j, r} S _ {k ^ {*}, r}.\tag{4.5.e}
$$