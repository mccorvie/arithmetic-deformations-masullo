module

public import Masullo.AppendixA.Comparisons.PrimeProjection
import Masullo.AppendixA.Comparisons.ChartPresentations_Imports

/-! Complete, Appendix A.

ADI v1, §6.1, pp. 81–83 (TeX lines 5692–5760 and 5761–5785): Lemma 6.1.5 (`lem:i46-crys-graph`),
Lemma 6.1.6 (`lem:i46-crys-edges`), and the comparison conditions used in Theorem 6.1.7(i)
(`thm:qcomparisonisomorphisms`). Conventions are in the header of `Sec6a`; the interfaces `QSite`,
`DeltaSite` and `QCrysComplex` are in `Sec6b`.

* The `q`-crystalline and prismatic complexes of all smooth `S`-schemes, together with their
  pullbacks on sections over squares lying over `a₀` (in the format of `Action`, Definition 5.9.1),
  form a `QSystem`. The pullbacks are data; they are pinned by the conclusions: on affines, by the
  graph comparison of Lemma 6.1.6 (`Selected` for the pullbacks `u` of the `q`-crystalline
  complexes, `PrismSelected` for the pullbacks `v` of the prismatic complexes), and across all smooth
  schemes, by the comparison with the pullbacks of `𝒦` (`primeNat`) and between the two complexes
  (`prismSquares`, which includes `PrismSelected`).
* Isomorphisms of complexes of sheaves on `(X₀)_ét` are encoded on presheaves of sections: all sheaf
  complexes involved are K-injective, so their sections compute derived sections, and a strict roof
  of sectionwise quasi-isomorphisms of presheaves (`common`) is the presheaf-level form of an
  isomorphism in the derived category of sheaves. -/

public section
noncomputable section
namespace Masullo.ADI.Comparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI Masullo.ADI.AffineDiagram Masullo.ADI.Globalization Masullo.ADI.Primewise
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S

variable (p : Nat.Primes)

/-! ### The selected `q`-crystalline system -/

section System

/-- Paper: Complete Lemma A.6.1.5, p. 564 ("a string ending at an algebra `R` with étale coordinates"). The
structure map `Spec R → Spec S` of an object `R` of `𝒞`. -/
@[expose] def onAffines (R : AffObj) : Spec (CommRingCat.of R.ring) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S R.ring))

/-- Paper: Complete Lemma A.6.1.6, p. 564. An arrow `φ : R → R'` of `𝒞` gives an `S`-morphism
`Spec R' → Spec R`. -/
theorem onAffines_map {R R' : AffObj} (φ : R ⟶ R') :
    Spec.map (CommRingCat.ofHom (toAlg φ).toRingHom) ≫ onAffines R = onAffines R' := by
  rw [onAffines, onAffines, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (toAlg φ).comp_algebraMap

/-- Paper: Complete Definition A.4.2.1, p. 512. Every object of `𝒞` is smooth over `S`. -/
theorem onAffines_smooth (R : AffObj) : Smooth (onAffines R) := by
  obtain ⟨d, ⟨g⟩⟩ := R.admits
  have : Algebra.Smooth S R.ring := g.smooth
  rw [onAffines, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact this

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), and the proof,
p. 83 ("Their naturality follows from the maps on the diagrams just identified"). A family of
pullbacks on sections for a family `I` of complexes of sheaves of `D_p`-modules on the special fibres
of all smooth `S`-schemes: for every `S`-morphism `a : X → Y` and every square `t : V → W` lying over
`a₀`, a chain map `Γ(W, I_Y) → Γ(V, I_X)` (the format of `Action.θ`). -/
@[expose] def SitePull (I : ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)), Smooth g →
    CochainComplex (Sheaf (EtaleSite.thickening g 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ) :=
  ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
    (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
    (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
    (t : V.left ⟶ W.left), t ≫ W.hom = V.hom ≫ specialMap a ha →
      ((secFunctor Dp[p] (I g hg)).obj (op W) ⟶ (secFunctor Dp[p] (I f hf)).obj (op V))

/-- Paper: Complete Definition A.6.1.3, p. 563, and Theorem 6.1.7(i), p. 82. A `q`-crystalline system: for every
smooth `S`-scheme `Y` a `q`-crystalline complex `B Y` and a prismatic complex `Δ Y` of its Frobenius
base change, with pullbacks `u`, `v` on sections over squares lying over `a₀`. -/
structure QSystem where
  /-- The `q`-crystalline complexes `(i_p)_* qΩ_{𝔛_p/D_p}`. -/
  B : ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)), Smooth g → QSite p g
  /-- The prismatic complexes `(i_p)_* Δ_{𝔛_p^{(1)}/D_p}`. -/
  Δ : ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)), Smooth g → DeltaSite p g
  /-- The pullbacks of the `q`-crystalline complexes. -/
  u : SitePull p (fun g hg ↦ (B g hg).I)
  /-- The pullbacks of the prismatic complexes (pinned on affines by `PrismSelected`, which is part
  of `prismSquares`). -/
  v : SitePull p (fun g hg ↦ (Δ g hg).J)

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("natural for inclusions of polynomial graph factors, including those
inducing a map between different last algebras"). The isomorphisms `e_R : F(R) ≅ RΓ(Spec(R)₀, I)`
(global sections over the special fibre) identify `F : 𝒞 ⥤ C(D_p)` with the affine sections functor of
a family `I` of complexes on the special fibres of smooth `S`-schemes with pullbacks `w`: `F` of an
arrow `φ : R → R'` is the pullback `w` along `Spec R' → Spec R` on global sections. -/
@[expose] def IsAffineSectionsIso
    (I : ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)), Smooth g →
      CochainComplex (Sheaf (EtaleSite.thickening g 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ)
    (w : SitePull p I) (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (e : ∀ R : AffObj, F.obj R ≅
      (secFunctor Dp[p] (I (onAffines R) (onAffines_smooth R))).obj (op (topEtale _))) : Prop :=
  ∀ {R R' : AffObj} (φ : R ⟶ R'),
    F.map φ ≫ (e R').hom = (e R).hom ≫
      w (Spec.map (CommRingCat.ofHom (toAlg φ).toRingHom)) (onAffines_map φ)
        (onAffines_smooth R') (onAffines_smooth R) (topEtale _) (topEtale _)
        (specialMap _ (onAffines_map φ))
        ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("natural for inclusions of polynomial graph factors, including those
inducing a map between different last algebras"). `F : 𝒞 ⥤ C(D_p)` is the affine sections functor of
a family `I` of complexes on the special fibres of smooth `S`-schemes with pullbacks `w`: there are
identifications `F(R) ≅ RΓ(Spec(R)₀, I)` carrying `F` on arrows to the pullbacks `w`
(`IsAffineSectionsIso`). -/
@[expose] def affineSectionsOf
    (I : ∀ {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)), Smooth g →
      CochainComplex (Sheaf (EtaleSite.thickening g 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ)
    (w : SitePull p I) (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) : Prop :=
  ∃ e, IsAffineSectionsIso p I w F e

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("natural for inclusions of polynomial graph factors, including those
inducing a map between different last algebras"). `F : 𝒞 ⥤ C(D_p)` is the affine sections functor of
the system: `F(R) ≅ RΓ(Spec(R)₀, B)` (global sections over the special fibre), under which `F` of an
arrow `φ : R → R'` is the pullback `u` along `Spec R' → Spec R` on global sections
(`affineSectionsOf` for the `q`-crystalline complexes). -/
@[expose] def affineSections (sys : QSystem p)
    (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) : Prop :=
  affineSectionsOf p (fun g hg ↦ (sys.B g hg).I) sys.u F

/-- Paper: Complete Lemma A.6.1.6, p. 564. Characterization of `affineSections`. -/
theorem affineSections_def (sys : QSystem p)
    (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) :
    affineSections p sys F ↔
      affineSectionsOf p (fun g hg ↦ (sys.B g hg).I) sys.u F := by rfl

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), with the
proof, p. 83 ("Their naturality follows from the maps on the diagrams just identified"), and
[BS, Theorem 16.18] (prismatic comparison, "natural for maps of charts"). `F : 𝒞 ⥤ C(D_p)` is the
affine sections functor of the prismatic complexes: `F(R) ≅ RΓ(Spec(R)₀, Δ)`, under which `F` of an
arrow `φ : R → R'` is the pullback `v` (`affineSectionsOf` for the prismatic complexes). -/
@[expose] def prismAffineSections (sys : QSystem p)
    (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) : Prop :=
  affineSectionsOf p (fun g hg ↦ (sys.Δ g hg).J) sys.v F

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. Characterization of `prismAffineSections`. -/
theorem prismAffineSections_def (sys : QSystem p)
    (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) :
    prismAffineSections p sys F ↔
      affineSectionsOf p (fun g hg ↦ (sys.Δ g hg).J) sys.v F := by rfl

/-- Paper: Complete Lemmas A.6.1.4–A.6.1.6, pp. 563, 564. The isomorphisms `g_σ`, for strings `σ` with nonempty
last special fibre, identify the restriction of scalars to `S` of a strict diagram
`G : 𝒟 ⥤ C(D_p)` on strings with `σ ↦ J_p(P_σ, I_σ)` (`completeComplex`), carrying every face map of
`G` to the face map `faceComplete` of `J_p`. -/
@[expose] def IsGraphModelIso (Ch : Choices) (G : Str ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (g : ∀ (σ : Str) (hs : SpecialNonempty (last.obj σ)), (G ⋙ resDp p ⋙ restrictSh).obj σ ≅
      (completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat) : Prop :=
  ∀ {τ σ : Str} (ι : τ ⟶ σ) (hs : SpecialNonempty (last.obj σ)),
    (G ⋙ resDp p ⋙ restrictSh).map ι ≫ (g σ hs).hom = (g τ (specialNonempty_face ι hs)).hom ≫
      HomologicalComplex.extendMap
        (faceComplete p _ (faceVars Ch ι hs) _ (idealAt_face Ch p ι hs))
        ComplexShape.embeddingUpNat

/-- Paper: Complete Lemmas A.6.1.4–A.6.1.6, pp. 563, 564. A strict diagram `G : 𝒟 ⥤ C(D_p)` on strings is a model of
the primewise graph complexes: it vanishes on strings with empty last special fibre, and after
restriction of scalars to `S` it is identified with `σ ↦ J_p(P_σ, I_σ)` (`completeComplex`), the
identifications carrying every face map of `G` to the face map `faceComplete` of `J_p`
(`IsGraphModelIso`). -/
@[expose] def graphModel (Ch : Choices) (G : Str ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) : Prop :=
  (∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (G.obj σ)) ∧ ∃ g, IsGraphModelIso p Ch G g

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("The two edge maps thus give a natural zigzag of equivalences for
inclusions of graph parameters"). A functor `F : 𝒞 ⥤ C(D_p)` is related to the primewise graph
complexes by a natural zigzag: some strict graph model `G` (`graphModel`) is equivalent as a diagram
on strings (a strict roof of objectwise quasi-isomorphisms, `common`) to `σ ↦ F(t(σ))`. -/
@[expose] def edgeComparison (Ch : Choices)
    (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) : Prop :=
  ∃ G : Str ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ, graphModel p Ch G ∧ common G (last ⋙ F)

/-- Paper: Complete Lemma A.6.1.6, p. 564. The system is the one selected by the graph comparison: for all
choices `Ch`, its affine sections functor (`affineSections`, with maps the pullbacks `u`) is related
to the primewise graph complexes by a zigzag natural for all face inclusions (`edgeComparison`). -/
@[expose] def Selected (sys : QSystem p) : Prop :=
  ∀ Ch : Choices, ∃ F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ,
    affineSections p sys F ∧ edgeComparison p Ch F

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), and
[BS, Theorem 16.18]; the prismatic analogue of `Selected`. The pullbacks `v` of the prismatic complexes
are pinned on affines in the same way as the pullbacks `u` of the `q`-crystalline complexes: for all
choices `Ch`, the affine sections functor of the prismatic complexes (`prismAffineSections`, with maps
the pullbacks `v`) is related to the primewise graph complexes by a zigzag natural for all face
inclusions (`edgeComparison`). Without it the pullbacks `v` would be free data and `prismSquares`
would hold by conjugating `u` through any comparison of the K-injective complexes. -/
@[expose] def PrismSelected (sys : QSystem p) : Prop :=
  ∀ Ch : Choices, ∃ F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ,
    prismAffineSections p sys F ∧ edgeComparison p Ch F

end System

/-! ### Lemmas 6.1.5–6.1.6: the graph presentation and its naturality -/

section Graph

variable (Ch : Choices)

/-- Paper: Complete Lemma A.6.1.5, p. 564, `lem:i46-crys-graph`, TeX 5692–5729. The type of the comparison
of the lemma: for every choice `Ch`, every string `σ` ending at an algebra `R` with étale coordinates
and nonempty special fibre, and every `q`-crystalline complex `B` on `Spec(R)₀` (Definition 6.1.3), an
isomorphism `RΓ(Spec(R)₀, B) ≃ J_p(P_σ, I_σ)` in `D(S)`. -/
@[expose] def GraphComparison :=
  ∀ (Ch : Choices) (σ : Str) (hs : SpecialNonempty (last.obj σ))
    (B : QSite p (onAffines (last.obj σ))),
    DerivedCategory.Q.obj
        (restrictSh.obj ((resDp p).obj ((secFunctor Dp[p] B.I).obj (op (topEtale _))))) ≅
      DerivedCategory.Q.obj
        ((completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat)

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("The comparison of the primewise graph complex with `q`-crystalline
cohomology in Lemma 6.1.5 is given by a zigzag of equivalences natural for inclusions of polynomial
graph factors"). The comparison `κ` of Lemma 6.1.5 is, on the complexes `sys.B`, given by a natural
zigzag. For every choice `Ch` there are
* the affine sections functor `F` of the system, with identifications `e_R : F(R) ≅ RΓ(Spec(R)₀, B)`
  carrying its maps to the pullbacks `u` (`IsAffineSectionsIso`);
* a strict graph model `G` with identifications `g_σ : G(σ) ≅ J_p(P_σ, I_σ)` carrying its maps to the
  face maps of `J_p` (`IsGraphModelIso`), zero on strings with empty last special fibre;
* a strict roof `G ←l− Z −r→ F ∘ t` of objectwise quasi-isomorphisms of diagrams on strings;

such that at every string `σ` with nonempty last special fibre the isomorphism
`RΓ(Spec(R)₀, B) ≃ J_p(P_σ, I_σ)` induced by the component of the roof at `σ` is `κ`:
`g_σ ∘ l_σ = κ_σ ∘ e_{t(σ)} ∘ r_σ` in `D(S)`. -/
@[expose] def RealizesGraph (sys : QSystem p) (κ : GraphComparison p) : Prop :=
  let U := resDp p ⋙ restrictSh
  ∀ Ch : Choices, ∃ (F : AffObj ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (e : ∀ R : AffObj, F.obj R ≅
      (secFunctor Dp[p] (sys.B (onAffines R) (onAffines_smooth R)).I).obj (op (topEtale _)))
    (G : Str ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (g : ∀ (σ : Str) (hs : SpecialNonempty (last.obj σ)), (G ⋙ resDp p ⋙ restrictSh).obj σ ≅
      (completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat)
    (Z : Str ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ) (l : Z ⟶ G) (r : Z ⟶ last ⋙ F),
    IsAffineSectionsIso p (fun g hg ↦ (sys.B g hg).I) sys.u F e ∧
    (∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (G.obj σ)) ∧ IsGraphModelIso p Ch G g ∧
    (∀ σ, QuasiIso (l.app σ) ∧ QuasiIso (r.app σ)) ∧
    ∀ (σ : Str) (hs : SpecialNonempty (last.obj σ)),
      DerivedCategory.Q.map (U.map (l.app σ)) ≫ DerivedCategory.Q.map (g σ hs).hom =
        DerivedCategory.Q.map (U.map (r.app σ)) ≫
          DerivedCategory.Q.map (U.map (e (last.obj σ)).hom) ≫ (κ Ch σ hs (sys.B _ _)).hom

/-- Paper: Complete Lemma A.6.1.6, p. 564. A system on which the comparison of Lemma 6.1.5 is given by a
natural zigzag (`RealizesGraph`) is selected by the graph comparison (`Selected`). -/
theorem RealizesGraph.selected {p : Nat.Primes} {sys : QSystem p} {κ : GraphComparison p}
    (h : RealizesGraph p sys κ) : Selected p sys := by
  intro Ch
  obtain ⟨F, e, G, g, Z, l, r, he, h0, hg, hq, -⟩ := h Ch
  exact ⟨F, ⟨e, he⟩, G, ⟨h0, g, hg⟩, Z, l, r, hq⟩

section rf2B_FaceNaturality

/-- Cancellation in a ladder of squares over a roof. -/
private theorem rf2B_ladder {C : Type*} [Category* C] {Z Z' G G' F F' B B' J J' : C}
    {z : Z ⟶ Z'} {l : Z ⟶ G} {l' : Z' ⟶ G'} {r : Z ⟶ F} {r' : Z' ⟶ F'} {a : G ⟶ G'} {f : F ⟶ F'}
    {e : F ⟶ B} {e' : F' ⟶ B'} {b : B ⟶ B'} {g : G ⟶ J} {g' : G' ⟶ J'} {j : J ⟶ J'}
    {k : B ⟶ J} {k' : B' ⟶ J'} [Epi r] [Epi e] (hl : z ≫ l' = l ≫ a) (hr : z ≫ r' = r ≫ f)
    (he : f ≫ e' = e ≫ b) (hg : a ≫ g' = g ≫ j) (h : l ≫ g = r ≫ e ≫ k)
    (h' : l' ≫ g' = r' ≫ e' ≫ k') : b ≫ k' = k ≫ j := by
  rw [← cancel_epi e, ← cancel_epi r]
  calc r ≫ e ≫ b ≫ k' = z ≫ r' ≫ e' ≫ k' := by
        rw [← Category.assoc e, ← he, Category.assoc, ← Category.assoc r, ← hr, Category.assoc]
    _ = l ≫ g ≫ j := by
        rw [← h', ← Category.assoc z, hl, Category.assoc, hg]
    _ = r ≫ e ≫ k ≫ j := by
        rw [← Category.assoc l, h, Category.assoc, Category.assoc]

end rf2B_FaceNaturality

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("natural for inclusions of polynomial graph factors, including those
inducing a map between different last algebras"). A comparison `κ` realized by the zigzag is natural:
for every face inclusion `ι : τ → σ` it carries the pullback `u` of the system along the induced map
of last algebras to the face map of the primewise graph complexes. -/
theorem RealizesGraph.natural {p : Nat.Primes} {sys : QSystem p} {κ : GraphComparison p}
    (h : RealizesGraph p sys κ) (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hs : SpecialNonempty (last.obj σ)) :
    DerivedCategory.Q.map ((resDp p ⋙ restrictSh).map
        (sys.u (Spec.map (CommRingCat.ofHom (toAlg (last.map ι)).toRingHom))
          (onAffines_map (last.map ι)) (onAffines_smooth _) (onAffines_smooth _)
          (topEtale _) (topEtale _) (specialMap _ (onAffines_map (last.map ι)))
          ((Category.comp_id _).trans (Category.id_comp _).symm))) ≫
        (κ Ch σ hs (sys.B _ _)).hom =
      (κ Ch τ (specialNonempty_face ι hs) (sys.B _ _)).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap
          (faceComplete p _ (faceVars Ch ι hs) _ (idealAt_face Ch p ι hs))
          ComplexShape.embeddingUpNat) := by
  obtain ⟨F, e, G, g, Z, l, r, he, -, hg, hq, hκ⟩ := h Ch
  let V := (resDp p ⋙ restrictSh) ⋙ DerivedCategory.Q
  have : QuasiIso ((resDp p ⋙ restrictSh).map (r.app τ)) := by
    have := (hq τ).2
    rw [Functor.comp_map]
    unfold resDp restrictSh
    infer_instance
  have : IsIso (V.map (r.app τ)) := inferInstanceAs (IsIso (DerivedCategory.Q.map _))
  have : IsIso (V.map (e (last.obj τ)).hom) := inferInstance
  refine rf2B_ladder (z := V.map (Z.map ι)) (l := V.map (l.app τ)) (l' := V.map (l.app σ))
    (r := V.map (r.app τ)) (r' := V.map (r.app σ)) (a := V.map (G.map ι))
    (f := V.map (F.map (last.map ι))) (e := V.map (e (last.obj τ)).hom)
    (e' := V.map (e (last.obj σ)).hom) ?_ ?_ ?_ ?_
    (hκ τ (specialNonempty_face ι hs)) (hκ σ hs)
  · rw [← V.map_comp, ← V.map_comp, l.naturality]
  · rw [← V.map_comp, ← V.map_comp]
    exact congrArg V.map (r.naturality ι)
  · rw [← V.map_comp]
    exact (congrArg V.map (he (last.map ι))).trans (V.map_comp _ _)
  · exact (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (hg ι hs)).trans (DerivedCategory.Q.map_comp _ _))

/-- Paper: Complete Lemma A.6.1.6, p. 564, `lem:i46-crys-edges`, TeX 5730–5760. The comparison of Lemma 6.1.5 is
given by a zigzag of equivalences natural for inclusions of polynomial graph factors, including those
inducing a map between different last algebras: there are a comparison `κ` as in Lemma 6.1.5
(`GraphComparison`) and a `q`-crystalline system whose affine sections functor, with maps the
pullbacks of the system, is related to the strict diagram of primewise graph complexes with its face
maps by a natural zigzag, for all choices, whose component at every string induces `κ`
(`RealizesGraph`). This is the joint statement from which Lemma 6.1.5 (`crys_graph`) is
projected, so that both lemmas concern the same `κ`. -/
theorem crys_edges : ∃ (κ : GraphComparison p) (sys : QSystem p), RealizesGraph p sys κ := by
  sorry

/-- Paper: Complete Lemma A.6.1.5, p. 564, `lem:i46-crys-graph`, TeX 5692–5729. For a string `σ` ending at an
algebra `R` with étale coordinates and nonempty special fibre, the primewise graph complex
`J_p(P_σ, I_σ)` computes the `q`-crystalline complex of Definition 6.1.3 on `Spec R`: for every
`q`-crystalline complex `B` on `Spec(R)₀`, `RΓ(Spec(R)₀, B) ≃ J_p(P_σ, I_σ)` in `D(S)`. The
isomorphism is the value at `(Ch, σ, B)` of the comparison `κ` of `crys_edges`, which the natural
zigzag of Lemma 6.1.6 induces on the complexes of the selected system. Forward proof: a projection of
`crys_edges`, which is stated jointly with the zigzag. -/
theorem crys_graph (σ : Str) (hs : SpecialNonempty (last.obj σ))
    (B : QSite p (onAffines (last.obj σ))) :
    Nonempty (DerivedCategory.Q.obj
        (restrictSh.obj ((resDp p).obj ((secFunctor Dp[p] B.I).obj (op (topEtale _))))) ≅
      DerivedCategory.Q.obj
        ((completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨κ, -⟩ := crys_edges p
  exact ⟨κ Ch σ hs B⟩

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565 ("These identifications respect the
affine pullbacks and the changes of étale coordinates") and its proof ("Their compatibility
with the prescribed maps on presentations is the graph comparison of §4.2"). For a selected
`q`-crystalline system, the complex of every smooth `X` admits chart identifications
`RΓ(U₀, B) ≃ (q-Ω^•_{R,g})^{∧,L}_p` natural for all maps of charts (`QCrysComplex`). -/
theorem qSite_chart :
    ∃ sys : QSystem p, Selected p sys ∧
      ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
        ∃ Q : QCrysComplex p f, Q.I = (sys.B f hf).I := by
  sorry

end Graph

/-! ### The comparison conditions of Theorem 6.1.7(i) -/

section Conditions

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.9), with the proof, p. 83 ("By applying the
last-object construction, we obtain the first isomorphism in (6.1.7) with its stated pullbacks").
The first comparison of (6.1.7) is pinned on charts: the presheaves `V ↦ RΓ(V, 𝒦_X)^{∧,L}_p` and
`V ↦ RΓ(V, Q)` on `(X₀)_ét` are related by a strict roof `l`, `r` of sectionwise quasi-isomorphisms
(over `Ŝ`), which on the special fibre of every étale chart is the composite of the chart
identifications of `𝒦_X` (Proposition 5.6.2) and of `Q`. -/
@[expose] def pinned (M : GlobalModel f) (Q : QCrysComplex p f) : Prop :=
  ∃ (Z : (EtaleSite.thickening f 0).Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (l : Z ⟶ secFunctor Sh M.I ⋙ pCompletion p) (r : Z ⟶ secFunctor Dp[p] Q.I ⋙ resDp p),
      (∀ V, QuasiIso (l.app V) ∧ QuasiIso (r.app V)) ∧
      ∀ c : EtaleChartOver f,
        DerivedCategory.Q.map (l.app (op c.fibreObj)) ≫ (pCompletionDIso p).inv.app _ ≫
            (pCompletionD p).map (M.chartIso c).hom =
          DerivedCategory.Q.map (r.app (op c.fibreObj)) ≫ (Q.chartIso c).hom

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.9), first isomorphism, as complexes of sheaves of
`D_p`-modules. The family `e_V : (RΓ(V, 𝒦_X))^{∧,L}_p ≃ RΓ(V, B)` (in `D(D_p)`, the completion taken
with its `D_p`-action `L`) is the family of components of a comparison of presheaves: a strict
presheaf `T` of complexes of `D_p`-modules computing `V ↦ L(RΓ(V, 𝒦_X))` naturally (`α`) and, after
restriction of scalars, equivalent as a diagram to `V ↦ RΓ(V, 𝒦_X)^{∧,L}_p` (`pCompletion`), is
related to `V ↦ RΓ(V, B)` by a strict roof `l`, `r` of sectionwise quasi-isomorphisms, and
`e_V = α_V⁻¹ ∘ Q(l_V)⁻¹ ∘ Q(r_V)`, stated without inverses. -/
@[expose] def primeRoof (L : DPCompletion p) (M : GlobalModel f) (B : QSite p f)
    (e : ∀ V : (EtaleSite.thickening f 0).Etale,
      L.F.obj (DerivedCategory.Q.obj (sectionsCx M.I V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] B.I).obj (op V))) : Prop :=
  ∃ (T Z : (EtaleSite.thickening f 0).Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (α : T ⋙ DerivedCategory.Q ≅ secFunctor Sh M.I ⋙ DerivedCategory.Q ⋙ L.F)
    (l : Z ⟶ T) (r : Z ⟶ secFunctor Dp[p] B.I),
    (∀ V, QuasiIso (l.app V) ∧ QuasiIso (r.app V)) ∧
    common (T ⋙ resDp p) (secFunctor Sh M.I ⋙ pCompletion p) ∧
    ∀ V : (EtaleSite.thickening f 0).Etale,
      DerivedCategory.Q.map (l.app (op V)) ≫ (α.app (op V)).hom ≫ (e V).hom =
        DerivedCategory.Q.map (r.app (op V))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for (A.6.1.9), with
the proof, p. 83 ("Their naturality follows from the maps on the diagrams just identified"). The
first comparison of (6.1.7) is natural: there are comparisons `e` for all smooth `X`, each the family
of components of a presheaf comparison (`primeRoof`), carrying the completed pullbacks `θ_a` of `𝒦`
(`Action`) to the pullbacks `u` of the `q`-crystalline system. -/
@[expose] def primeNat (D : Action) (L : DPCompletion p) (sys : QSystem p) : Prop :=
  ∃ e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
        (V : (EtaleSite.thickening f 0).Etale),
        L.F.obj (DerivedCategory.Q.obj (sectionsCx (D.M f hf).I V)) ≅
          DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)),
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      primeRoof p L (D.M f hf) (sys.B f hf) (e f hf)) ∧
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
        (t : V.left ⟶ W.left) (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      L.F.map (DerivedCategory.Q.map (D.θ a ha hf hg W V t ht)) ≫ (e f hf V).hom =
        (e g hg W).hom ≫ DerivedCategory.Q.map (sys.u a ha hf hg W V t ht)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.9), second isomorphism, with the proof, p. 83
("Theorem 16.18 transports this identification to the prismatic complex ... together with the
functorial comparison of [BS, Theorem 16.18]"). The comparison `qΩ ≃ Δ` is natural and the
pullbacks `v` of the prismatic complexes are the ones of the prismatic comparison: on affines they
are the pullbacks of the affine sections functor related to the primewise graph complexes, exactly as
for the pullbacks `u` (`PrismSelected`), and there are identifications `RΓ(V, B_X) ≃ RΓ(V, Δ_X)` for
all smooth `X` and all `V`, carrying the pullbacks `u` of the `q`-crystalline complexes to the
pullbacks `v` of the prismatic complexes.
Deviation: the pullbacks `v` on affines are pinned by the graph comparison (`PrismSelected`) rather
than left free; the printed statement leaves the pullbacks on the prismatic side implicit
("natural for `S`-morphisms of smooth schemes"). -/
@[expose] def prismSquares (sys : QSystem p) : Prop :=
  PrismSelected p sys ∧
  ∃ e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
      (V : (EtaleSite.thickening f 0).Etale),
      DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.Δ f hf).J).obj (op V)),
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
      (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
      (t : V.left ⟶ W.left) (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      DerivedCategory.Q.map (sys.u a ha hf hg W V t ht) ≫ (e f hf V).hom =
        (e g hg W).hom ≫ DerivedCategory.Q.map (sys.v a ha hf hg W V t ht)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, with Lemma A.6.1.6, p. 564, and [BS, Theorem 16.18].
Non-vacuity of `prismSquares`: the system selected by the graph comparison can be chosen with
pullbacks `v` pinned on affines (`PrismSelected`) and the comparison `qΩ ≃ Δ` natural for them. -/
theorem prismSquares_nonempty : ∃ sys : QSystem p, Selected p sys ∧ prismSquares p sys := by
  sorry

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (ADI 6.1.5) (`eq:qcompspecial`), with the coefficient ring
`ℤ` ("The coefficient rings of the three derived categories of sheaves are, in the order displayed,
`ℤ`, `S_m[1/m!]` and `D_p`"). `𝒦_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` as complexes of sheaves of abelian groups:
for ordinary de Rham forms `Ω` on `(X₀)_ét` with a K-injective resolution `J`, and a termwise
`h`-torsion-free strict presheaf `T` equivalent as a diagram to `V ↦ RΓ(V, 𝒦_X)` (so that termwise
extension of scalars along `q ↦ 1` computes `− ⊗^L_Ŝ ℤ`, by the two-term free resolution of `ℤ`
over `Ŝ`), the presheaf `V ↦ T(V) ⊗_Ŝ ℤ` is equivalent as a diagram over `ℤ` to `V ↦ RΓ(V, Ω)`. -/
@[expose] def integralSpecial (M : GlobalModel f) : Prop :=
  let Z := EtaleSite.thickening f 0
  let U := (ModuleCat.restrictScalars (Int.castRingHom Sh)).mapHomologicalComplex (.up ℤ)
  let E := (ModuleCat.extendScalars.{0, 0, 0} ADII.completedBaseAug).mapHomologicalComplex (.up ℤ)
  ∃ (Ω : EtaleSite.OrdinaryForms Z)
    (J : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J)
    (T : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ),
    QuasiIso ι ∧ J.IsKInjective ∧ common T (secFunctor Sh M.I) ∧
    (∀ c n, Function.Injective (fun x : (T.obj c).X n ↦ hSh • x)) ∧
    common (T ⋙ E) (secFunctor Sh J ⋙ U)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8) (`eq:qcompaway`), with the coefficient ring
`S_m[1/m!]`, and the proof, p. 82 ("ordinary evaluation on the polynomial graphs identified
`𝒬_m[1/m!]` with the ordinary relative de Rham complex `D_m(R)[1/m!]` compatibly with the affine
diagram. By sheafifying, we obtain (6.1.6)"). `(𝒦_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` as
complexes of sheaves of `S_m[1/m!]`-modules: for a termwise `h`-torsion-free strict presheaf `T`
equivalent as a diagram to `V ↦ RΓ(V, 𝒦_X)` (so termwise extension of scalars computes
`− ⊗^L_Ŝ S_m`, by the two-term free resolution of `S_m` over `Ŝ`), a complex `Ω` of sheaves of
`S_m[1/m!]`-modules on `(X₀)_ét` whose values on the basis of charts are the localized relative de
Rham complexes `Ω^•_{R_m/S_m}[1/m!]` (naturally for maps of charts) and a K-injective resolution `J`
of `Ω`, the presheaf `V ↦ (T(V) ⊗_Ŝ S_m)[1/m!]` is equivalent as a diagram over `S_m[1/m!]` to
`V ↦ RΓ(V, J)`.
Deviation: `Ω^•_{X^{(m)}/S_m}` is regarded on `(X₀)_ét` (the topological invariance of the étale site
is not available for `EtaleSite.thickening`) and specified by its values on charts. -/
@[expose] def awaySheaf (M : GlobalModel f) (m : ℕ+) : Prop :=
  let Z := EtaleSite.thickening f 0
  let E := (ModuleCat.extendScalars.{0, 0, 0}
      (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℤ)
  ∃ (T : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (Ω J : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ) (ι : Ω ⟶ J),
    common T (secFunctor Sh M.I) ∧
    (∀ c n, Function.Injective (fun x : (T.obj c).X n ↦ hSh • x)) ∧
    Nonempty ((basisFibre f).op ⋙ secFunctor (SmLoc m) Ω ≅
      basisAff f ⋙ dFunctor m ⋙ extZ m ⋙ E) ∧
    QuasiIso ι ∧ J.IsKInjective ∧ common (T ⋙ extShZ m ⋙ E) (secFunctor (SmLoc m) J)

/-- Paper: Complete Theorem A.6.1.7(ii), p. 565, display (A.6.1.11), last three terms, and Proposition 6.1.9, p. 84.
The global comparisons at `p` for a model `M` of `𝒦_X`, the `D_p`-linear completion `L`, a
`q`-crystalline complex `B` and a prismatic complex `Δ`:
`C_q(X)^{∧,L}_p ≃ RΓ_{q-cris}(𝔛_p/D_p) ≃ RΓ_Δ(𝔛_p^{(1)}/D_p)` in `D(D_p)`. -/
@[expose] def globalPrime (M : GlobalModel f) (L : DPCompletion p)
    (B : QSite p f) (Δ : DeltaSite p f) : Prop :=
  let A := (secFunctor Dp[p] B.I).obj (op (topEtale _))
  let C := (secFunctor Dp[p] Δ.J).obj (op (topEtale _))
  Nonempty (L.F.obj (DerivedCategory.Q.obj (Cq M)) ≅ DerivedCategory.Q.obj A) ∧
    Nonempty (DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj C)

end Conditions

end Masullo.ADI.Comparison
