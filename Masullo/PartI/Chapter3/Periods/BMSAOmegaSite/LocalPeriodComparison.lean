module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockSmallEnvelope
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Wiring
public import Masullo.Foundations.ChartSite.NormalizedLimit
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal_Small

/-!
# Local period comparison on regular presentations

Complete, Theorem I.3.5.3.1, p. 102 (1:thm:s2-period, lines 7923–7954).
Compare the normalized period blocks with the derived limit over small
envelopes. The restriction square is induced by the transformation of
pointed tests. Enlarge the target by graph equations to handle arbitrary
maps of the underlying smooth rings, retaining a slot for every label.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

section Restrictions

open DerivedCategory

variable {I J K : Type 1} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {D : Type 1} [CommRing D]

private def sectionsMap {M N : I ⥤ ModuleCat.{1} D} (g : M ⟶ N) :
    diagramSections M ⟶ diagramSections N :=
  lim.rightDerivedFunctorPlus.map (Plus.Q.map
    (ObjectProperty.homMk (X := inDegreeZero M) (Y := inDegreeZero N)
      ((CochainComplex.singleFunctor _ 0).map g)))

private theorem restriction_map (M : J ⥤ ModuleCat.{1} D) (F : I ⥤ J)
    {N : I ⥤ ModuleCat.{1} D} (g : F ⋙ M ⟶ N) :
    diagramRestriction M F ≫ sectionsMap g =
      transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F) (coneRestriction D F)
        (M := M) g := by
  let L := (Functor.whiskeringLeft I J (ModuleCat.{1} D)).obj F
  have h : singleMap L (M := M) (𝟙 _) ≫
      ObjectProperty.homMk (X := inDegreeZero (F ⋙ M)) (Y := inDegreeZero N)
        ((CochainComplex.singleFunctor _ 0).map g) = singleMap L (M := M) g := by
    apply ObjectProperty.hom_ext
    change (_ ≫ (CochainComplex.singleFunctor _ 0).map (𝟙 (L.obj M))) ≫
      (CochainComplex.singleFunctor _ 0).map g = _ ≫ (CochainComplex.singleFunctor _ 0).map g
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  unfold diagramRestriction transferZero sectionsMap
  erw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← Plus.Q.map_comp, h]
  rfl

/-- A transformation between indexing functors carries the restricted
sections cone to the other restriction, even for noninvertible components. -/
private theorem restriction_change (M : J ⥤ ModuleCat.{1} D) {F G : I ⥤ J} (a : F ⟶ G) :
    diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) =
      diagramRestriction M G := by
  let L := Functor.whiskeringLeft I J (ModuleCat.{1} D)
  have h : coneRestriction D F ≫ Functor.whiskerRight (L.map a) lim =
      coneRestriction D G :=
    NatTrans.ext (funext fun N => (limit.map_pre' N a).symm)
  have e := transferZero_change lim lim (L.obj F) (L.obj G) (coneRestriction D F)
    (L.map a) (coneRestriction D G) h (M := M) (𝟙 _)
  rw [Category.comp_id] at e
  exact (restriction_map M F _).trans e

private theorem restriction_square (M : J ⥤ ModuleCat.{1} D)
    (F : I ⥤ J) (G : I ⥤ K) (H : K ⥤ J) (a : F ⟶ G ⋙ H) :
    diagramRestriction M H ≫ diagramRestriction (H ⋙ M) G =
      diagramRestriction M F ≫ sectionsMap (Functor.whiskerRight a M) :=
  (diagramRestriction_comp M G H).symm.trans (restriction_change M a).symm

end Restrictions

variable {p : Nat.Primes} [Fact p.val.Prime]

section Small

variable {B : QBase p} {A A' : SmoothZ} {t : QPresentation B A} {s : QPresentation B A'}
  [SmallEnvelopes B A t] [SmallEnvelopes B A' s]

private def smallIndex (B : QBase p) (A : SmoothZ) (t : QPresentation B A)
    [SmallEnvelopes B A t] : AsSmall.{1} SimplexCategory ⥤ (QSite B A)ᵒᵖ :=
  AsSmall.down ⋙ SmallEnvelopes.tests B A t ⋙ AsSmall.up ⋙
    (opOpEquivalence (AsSmall.{1} ((qPoints B).obj (op A)).Elements)).inverse

variable (f : A ⟶ A') (v : Fin t.n → Fin s.n)

private def smallIndexMap
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B A j) = s.coord B A' (v j)) :
    smallIndex B A t ⟶ smallIndex B A' s ⋙ (onPoints ((qPoints B).map f.op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight (smallSubstitutionNat (t := t) (s := s) f v hv)
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Restriction to small
envelopes commutes with substitution. The upper map restricts the point
along the given ring map, and the lower map uses the universal lifts. -/
theorem smallRes_substitution
    (hv : ∀ j, ((qTarget B).map f).hom (t.coord B A j) = s.coord B A' (v j)) :
    (qSections B).map f ≫ smallRes B A' s =
      smallRes B A t ≫ nerveTotalMap (smallNerveSubstitution (t := t) (s := s) f v hv) := by
  have h := congrArg (lowerSections B.ring).map
    (restriction_square (qO B A).obj (smallIndex B A t) (smallIndex B A' s)
      (onPoints ((qPoints B).map f.op)).op (smallIndexMap (t := t) (s := s) f v hv))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

end Small

section Normalization

variable {D : Type} [CommRing D] {X Y : SimplexCategory ⥤ CommAlgCat.{0} D}

/-- Postcompose the augmenting cone by the map on the actual algebras. -/
private theorem augment_map (a : X ⟶ Y) (z : Cone (levelModules X)) :
    normalizedAugmentation X z ≫ liftNormalizedMap a =
      normalizedAugmentation Y ((Cone.postcompose (nerveModulesMap a)).obj z) := by
  unfold normalizedAugmentation liftNormalizedMap
  erw [← CategoryTheory.Functor.map_comp]
  apply congrArg (liftComplex D).map
  apply HomologicalComplex.from_single_hom_ext
  let z' := (Cone.postcompose (nerveModulesMap a)).obj z
  change (augment z ≫ normMap (nerveModulesMap a)).f 0 = (augment z').f 0
  have : Mono ((inclusion (levelModules Y)).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr (cosimplicialNormSubmodule _ 0).injective_subtype
  apply (cancel_mono ((inclusion (levelModules Y)).f 0)).mp
  rw [augment_f, HomologicalComplex.comp_f, Category.assoc]
  have e : (normMap (nerveModulesMap a)).f 0 ≫ (inclusion (levelModules Y)).f 0 =
      (inclusion (levelModules X)).f 0 ≫ (nerveModulesMap a).app ⦋0⦌ := by rfl
  erw [e, ← Category.assoc, augment_f]
  rfl

private theorem restrict_map (a : X ⟶ Y) :
    liftNormalizedMap a ≫ normalizedRestriction Y =
      normalizedRestriction X ≫
        (liftComplex D).map ((CochainComplex.single₀ _).map ((nerveModulesMap a).app ⦋0⦌)) := by
  unfold normalizedRestriction liftNormalizedMap
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  apply congrArg (liftComplex D).map
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, projectZero_f, projectZero_f]
  rfl

private theorem norm_augment (i : X ≅ Y) (z : Cone (levelModules X)) :
    normalizedAugmentation X z ≫ ((liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit Y).hom =
      nerveAugmentation Y ((Cone.postcompose (nerveModulesMap i.hom)).obj z) := by
  exact (Category.assoc (normalizedAugmentation X z) (liftNormalizedMap i.hom)
    (normalizationLimit Y).hom).symm.trans
      ((congrArg (· ≫ (normalizationLimit Y).hom) (augment_map i.hom z)).trans
        (normalizationLimit_augmentation Y _))

private theorem norm_restrict (i : X ≅ Y) :
    ((liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit Y).hom ≫ nerveRestriction Y =
      normalizedRestriction X ≫ (liftComplex D).map
        ((CochainComplex.single₀ _).map ((nerveModulesMap i.hom).app ⦋0⦌)) := by
  exact (Category.assoc (liftNormalizedMap i.hom) (normalizationLimit Y).hom
    (nerveRestriction Y)).trans
      ((congrArg (liftNormalizedMap i.hom ≫ ·) (normalizationLimit_restrict Y)).trans
        (restrict_map i.hom))

private theorem norm_square {X' Y' : SimplexCategory ⥤ CommAlgCat.{0} D}
    (i : X ≅ X') (j : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (e : f ≫ j.hom = i.hom ≫ g) :
    liftNormalizedMap f ≫ ((liftNormalizedFunctor D).mapIso j ≪≫ normalizationLimit Y').hom =
      ((liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit X').hom ≫ nerveTotalMap g := by
  have w : liftNormalizedMap f ≫ liftNormalizedMap j.hom =
      liftNormalizedMap i.hom ≫ liftNormalizedMap g :=
    ((liftNormalizedFunctor D).map_commSq (CommSq.mk e)).w
  exact ((CommSq.mk w).vert_comp (CommSq.mk (normalizationLimit_natural g))).w

end Normalization

section Charts

variable {D : Type} [CommRing D] (F : Chart ⥤ CommAlgCat.{0} D)
  {Z Z' : CosimplicialObject Chart} {X Y : SimplexCategory ⥤ CommAlgCat.{0} D}

local notation "chains" => CategoryTheory.Functor.obj (Functor.whiskeringRight SimplexCategory Chart _)
  (F ⋙ modules D) ⋙ Hab.PeriodNormalization.moduleNormalization D

/-- The normalized augmentation, written with the toric cochain
functor as target. The identification on joint kernels is the identity. -/
@[expose] def toricAugmentation (Z : CosimplicialObject Chart)
    (z : Cone (levelModules (Z ⋙ F))) :
    (liftComplex D).obj ((CochainComplex.single₀ _).obj z.pt) ⟶
      (liftComplex D).obj ((chains).obj Z) :=
  normalizedAugmentation (Z ⋙ F) z

/-- Projection to degree zero in the same toric normalization. -/
@[expose] def toricRestriction (Z : CosimplicialObject Chart) :
    (liftComplex D).obj ((chains).obj Z) ⟶
      (liftComplex D).obj ((CochainComplex.single₀ _).obj ((levelModules (Z ⋙ F)).obj ⦋0⦌)) :=
  normalizedRestriction (Z ⋙ F)

/-- Use the toric cochain functor on the source. The two joint kernels,
their differentials and the maps on them agree definitionally. Check this
here before specializing the coefficients to the period ring. -/
private def chartLimit (i : Z ⋙ F ≅ X) :
    (liftComplex D).obj ((chains).obj Z) ≅ nerveTotal X :=
  (liftNormalizedFunctor D).mapIso i ≪≫ normalizationLimit X

private theorem chartLimit_augment (i : Z ⋙ F ≅ X) (z : Cone (levelModules (Z ⋙ F))) :
    toricAugmentation F Z z ≫ (chartLimit F i).hom =
      nerveAugmentation X ((Cone.postcompose (nerveModulesMap i.hom)).obj z) :=
  norm_augment i z

private theorem chartLimit_restrict (i : Z ⋙ F ≅ X) :
    (chartLimit F i).hom ≫ nerveRestriction X = toricRestriction F Z ≫
      (liftComplex D).map ((CochainComplex.single₀ _).map ((nerveModulesMap i.hom).app ⦋0⦌)) :=
  norm_restrict i

private theorem chartLimit_square (i : Z ⋙ F ≅ X) (j : Z' ⋙ F ≅ Y)
    (a : Z ⟶ Z') (g : X ⟶ Y)
    (e : Functor.whiskerRight a F ≫ j.hom = i.hom ≫ g) :
    (liftComplex D).map ((chains).map a) ≫ (chartLimit F j).hom =
      (chartLimit F i).hom ≫ nerveTotalMap g :=
  norm_square i j (Functor.whiskerRight a F) g e

end Charts

section ComparisonSquares

private theorem via_restriction {D : Type*} [Category* D]
    {T T' Q Q' L L' N N' : D}
    {a : T ⟶ T'} {d : Q ⟶ Q'} {g : L ⟶ L'} {u : N ⟶ N'}
    {i : T ⟶ Q} {j : T' ⟶ Q'} {r : Q ⟶ N} {r' : Q' ⟶ N'} [IsIso r']
    {x : T ⟶ L} {x' : T' ⟶ L'} {y : L ⟶ N} {y' : L' ⟶ N'}
    (hi : i ≫ r = x ≫ y) (hj : j ≫ r' = x' ≫ y')
    (hx : a ≫ x' = x ≫ g) (hy : g ≫ y' = y ≫ u) (hr : d ≫ r' = r ≫ u) :
    a ≫ j = i ≫ d := by
  apply (cancel_mono r').mp
  rw [Category.assoc, hj, Category.assoc, hr, ← Category.assoc i, hi]
  exact ((CommSq.mk hx).vert_comp (CommSq.mk hy)).w

end ComparisonSquares

variable (c : Cyclo p)

attribute [local instance] chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "P" => period p c.C c.ε c.roots

local instance localPeriodNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance localPeriodComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

section Labelled

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

local notation "t₁" => present c q A φ

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Apply the block comparison
on the joint kernels and then pass to the derived limit on the same small
nerve. The toric and chart-site normalizations agree definitionally. -/
def labelledN : labelledPeriod c q ≅ nerveTotal (smallNerve b A t₁) :=
  chartLimit P (blockNerveIso c q A φ)

/-- Every augmentation of the period diagram gives the corresponding
augmentation of the small nerve by the same block isomorphisms. -/
theorem labelledN_augmentation (z : Cone (levelModules (cech q ⋙ P))) :
    toricAugmentation P (cech q) z ≫ (labelledN c q A φ).hom =
      nerveAugmentation (smallNerve b A t₁)
        ((Cone.postcompose (nerveModulesMap (blockNerveIso c q A φ).hom)).obj z) :=
  chartLimit_augment P (blockNerveIso c q A φ) z

/-- Projection of the comparison to the zeroth small envelope factors
through the zeroth period block by the original comparison of algebras. -/
theorem labelledN_restrict :
    (labelledN c q A φ).hom ≫ nerveRestriction (smallNerve b A t₁) =
      toricRestriction P (cech q) ≫ (liftComplex W).map
        ((CochainComplex.single₀ _).map ((nerveModulesMap (blockNerveIso c q A φ).hom).app ⦋0⦌)) :=
  chartLimit_restrict P (blockNerveIso c q A φ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Compute the local comparison
at a single presentation by inverse restriction from the small nerve. -/
@[expose] def labelledPeriodIso (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (taylorOverPeriod c).obj A ≅ (qSections b).obj A :=
  labelledToSite_wired c q A φ (present c q A φ) (labelledN c q A φ)

/-- The defining restriction equation, with the chosen small envelopes
used on both sides. -/
theorem labelledPeriodIso_restrict :
    (labelledPeriodIso c q A φ).hom ≫ smallRes b A t₁ =
      (labelledComparison c q A φ).hom ≫ (labelledN c q A φ).hom := by
  have := smallRes_isIso_period c A t₁
  exact labelledToSite_restrict c q A φ t₁ (labelledN c q A φ)

variable {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
  (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)
  (f : A ⟶ A') (v : Fin l → Fin k)

local notation "t₂" => present c q' A' ψ
local notation "redMap" => ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized cochain
map of the specified substitution corresponds to the derived map on the
small envelopes. The label map need not be injective. -/
theorem labelledN_substitution
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (liftComplex W).map ((periodCochains p c.C c.ε c.roots).map
      (ToricNerve.substitution q q' redMap v hv)) ≫ (labelledN c q' A' ψ).hom =
    (labelledN c q A φ).hom ≫ nerveTotalMap
      (smallNerveSubstitution (t := t₁) (s := t₂) f v (present_coord_map c q A φ q' ψ f v hv)) :=
  chartLimit_square P (blockNerveIso c q A φ) (blockNerveIso c q' A' ψ)
    (ToricNerve.substitution q q' redMap v hv)
    (smallNerveSubstitution (t := t₁) (s := t₂) f v (present_coord_map c q A φ q' ψ f v hv))
    (blockNerveIso_substitution c q A φ q' ψ f v hv)

/-- The Taylor and pointed-site maps agree under the comparison for every
compatible substitution, including repetitions and changes of equations. -/
theorem labelledPeriodIso_substitution
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (taylorOverPeriod c).map f ≫ (labelledPeriodIso c q' A' ψ).hom =
      (labelledPeriodIso c q A φ).hom ≫ (qSections b).map f := by
  have := smallRes_isIso_period c A' t₂
  exact via_restriction (labelledPeriodIso_restrict c q A φ)
    (labelledPeriodIso_restrict c q' A' ψ)
    (labelledComparison_natural c q A φ q' f ψ v hv)
    (labelledN_substitution c q A φ q' ψ f v hv)
    (smallRes_substitution (t := t₁) (s := t₂) f v (present_coord_map c q A φ q' ψ f v hv))

/-- Defining formula of `labelledN` (additive, task 2464). -/
theorem labelledN_hom : (labelledN c q A φ).hom =
    liftNormalizedMap (blockNerveIso c q A φ).hom ≫
      (normalizationLimit (smallNerve b A t₁)).hom := by rfl

end Labelled

section Graph

open MvPolynomial

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) {k : ℕ}

include q in
/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Add an ordered family of
labels to a regular presentation. The old labels persist over ℤ[q] and
each new one lifts the prescribed residue. `Equations.enlarge` writes
the new equations as separate graph equations over the old polynomial
ring, proving generation and relative regularity also on every fibre. -/
theorem period_graph_enlargement (x : Fin k → red(R)) :
    ∃ U : ToricPresentation (k + l) R, Nonempty (Equations U) ∧
      (∀ j, U.ε (X (Fin.natAdd k j)) = V.ε (X j)) ∧
      ∀ i, Ideal.Quotient.mk _ (U.ε (X (Fin.castAdd l i))) = x i := by
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  let u : MvPolynomial (Fin (k + l)) S →ₐ[S] R :=
    aeval (Fin.append y (fun j => V.ε (X j)))
  have hold (j : Fin l) : u (X (Fin.natAdd k j)) = V.ε (X j) := by
    simp only [u, aeval_X, Fin.append_right]
  have hcomp : u.comp (MvPolynomial.rename (Fin.natAdd k)) = V.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, hold]
  have onto : Function.Surjective u := by
    intro z
    obtain ⟨w, hw⟩ := V.onto z
    exact ⟨MvPolynomial.rename (Fin.natAdd k) w, (DFunLike.congr_fun hcomp w).trans hw⟩
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval V.smooth u onto
  have he (j : Fin l) : U.ε (X (Fin.natAdd k j)) = V.ε (X j) := by rw [hU, hold]
  refine ⟨U, q.enlarge (Fin.natAdd k) (Fin.natAdd_injective l k) he, he, fun i => ?_⟩
  rw [hU]
  simp only [u, aeval_X, Fin.append_left, hy]

end Graph

section ArbitraryMaps

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
  {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
  (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)

/-- At a fixed smooth ring a compatible relabelling leaves the comparison unchanged. -/
private theorem relabel_period (ψ : red(R') ≃+* A.obj) (v : Fin l → Fin k)
    (hv : ∀ j, ψ.symm (φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j)))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    (labelledPeriodIso c q' A ψ).hom = (labelledPeriodIso c q A φ).hom := by
  have e := labelledPeriodIso_substitution c q A φ q' ψ (𝟙 A) v hv
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at e
  exact e

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Naturality for any smooth
ring inputs and any ring map. Keep the entire target list, adjoining one
new variable for each source label, even when their images coincide. -/
theorem labelledPeriodIso_natural (f : A ⟶ A') :
    (taylorOverPeriod c).map f ≫ (labelledPeriodIso c q' A' ψ).hom =
      (labelledPeriodIso c q A φ).hom ≫ (qSections b).map f := by
  let x (i : Fin l) := ψ.symm (f.hom.hom (φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i)))))
  obtain ⟨U, ⟨u⟩, old, new⟩ := period_graph_enlargement q' x
  have e := relabel_period c q' A' ψ u ψ (Fin.natAdd l)
    (fun j => by rw [old, RingEquiv.symm_apply_apply])
  rw [← e]
  exact labelledPeriodIso_substitution c q A φ u ψ f (Fin.castAdd k) (fun j => (new j).symm)

/-- Over the same smooth ring the component is independent of all
presentation data, even the choice of the lift over ℤ[q]. -/
theorem labelledPeriodIso_eq (ψ : red(R') ≃+* A.obj) :
    labelledPeriodIso c q' A ψ = labelledPeriodIso c q A φ := by
  apply Iso.ext
  have e := labelledPeriodIso_natural c q A φ q' ψ (𝟙 A)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at e
  exact e

end ArbitraryMaps

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A smooth ℤ-algebra with
a regular toric presentation of a smooth lift and an identification of
its special fibre. Morphisms below are all maps of the smooth ℤ-algebras. -/
structure PeriodBasis where
  A : SmoothZ
  R : Type
  [comm : CommRing R]
  [alg : Algebra S R]
  l : ℕ
  V : ToricPresentation l R
  q : Equations V
  φ : red(R) ≃+* A.obj

attribute [instance] PeriodBasis.comm PeriodBasis.alg

instance periodBasisCategory : Category PeriodBasis :=
  inferInstanceAs (Category (InducedCategory SmoothZ PeriodBasis.A))

/-- Forget the presentation, keeping the morphism of smooth rings. -/
@[expose] def periodBasisForget : PeriodBasis ⥤ SmoothZ :=
  inducedFunctor PeriodBasis.A

/-- Every underlying morphism is a unique morphism on the basis,
independently of any choice of lifts for the labels. -/
def periodBasisFullyFaithful : periodBasisForget.FullyFaithful :=
  fullyFaithfulInducedFunctor PeriodBasis.A

/-- The completed Taylor functor restricted to presented inputs. -/
@[expose] def TaylorOnBasis : PeriodBasis ⥤ DerivedCategory (ModuleCat.{1} (b).ring) :=
  periodBasisForget ⋙ taylorOverPeriod c

/-- The actual pointed q-crystalline sections functor on the same inputs. -/
@[expose] def QOnBasis : PeriodBasis ⥤ DerivedCategory (ModuleCat.{1} (b).ring) :=
  periodBasisForget ⋙ qSections b

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The local additive period
comparison. Naturality for each underlying ring map uses the two arrows
into its graph enlargement. -/
def localPeriod : TaylorOnBasis c ≅ QOnBasis c :=
  NatIso.ofComponents (fun X => periodLabelledIso c X.q X.A X.φ)
    (fun {X Y} f => periodLabelledIso_natural c X.q X.A X.φ Y.q Y.φ (periodBasisForget.map f))

/-- The component at a presentation is exactly the comparison via its
own small envelopes. -/
theorem localPeriod_app (X : PeriodBasis) :
    (localPeriod c).app X = labelledPeriodIso c X.q X.A X.φ := by
  have := smallRes_isIso_period c X.A (present c X.q X.A X.φ)
  apply Iso.ext
  apply (cancel_mono (smallRes b X.A (present c X.q X.A X.φ))).mp
  exact (periodLabelledIso_restrict_chosen c X.q X.A X.φ).trans
    ((congrArg (fun z => (labelledComparison c X.q X.A X.φ).hom ≫ z)
      (labelledN_hom c X.q X.A X.φ)).symm.trans
      (labelledPeriodIso_restrict c X.q X.A X.φ).symm)

/-- The component restricts to the computed map on the small nerve. -/
theorem localPeriod_restrict (X : PeriodBasis) :
    (localPeriod c).hom.app X ≫ smallRes b X.A (present c X.q X.A X.φ) =
      (labelledComparison c X.q X.A X.φ).hom ≫ (labelledN c X.q X.A X.φ).hom :=
  (periodLabelledIso_restrict_chosen c X.q X.A X.φ).trans
    (congrArg (fun z => (labelledComparison c X.q X.A X.φ).hom ≫ z)
      (labelledN_hom c X.q X.A X.φ)).symm

/-- The component at a presentation is definitionally the explicit period-envelope comparison
(additive, Batch 437). -/
theorem localPeriod_app_period (X : PeriodBasis) :
    (localPeriod c).app X = periodLabelledIso c X.q X.A X.φ := by rfl

end Masullo.Foundations.PrismaticSite
