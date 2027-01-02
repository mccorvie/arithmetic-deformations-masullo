module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Scalars
import StacksFrontier.Homology.DerivedComplete.CechReflection
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.RingTheory.AdicCompletion.QuotientBijective
import StacksFrontier.RingTheory.Dualizing.Ext

/-!
# The cohomology of the completed site over the original base

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11) and the sentences after it. For a
normalized global prism and `X` smooth over `A₀`, the map

`C_A^fac(X) → C_A(X)|_A → K_p(X)|_A`

given by the completion of the structure sheaf and the completion at `p` is the derived completion
of `C_A^fac(X)` at `(p, I)` over the original base `A`. The base is not assumed complete, and the
fractions are of either kind.

The argument goes through the derived extension of scalars `A → Â`. Each of the maps
`S → (S ⊗ᴸ Â)|_A`, `S ⊗ᴸ Â → C_A(X)` and `C_A(X) → K_p(X)` has a cone on which a generator of `I`,
or `p`, is invertible. This persists after restriction to `A`, where the target need not be a complex
of `Â`-modules.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Categories

private theorem bijective_comp {C : Type*} [Category* C] {W X Y Z : C} {a : W ⟶ X} {c : X ⟶ Y}
    (ha : Function.Bijective fun q : X ⟶ Z => a ≫ q)
    (hc : Function.Bijective fun q : Y ⟶ Z => c ≫ q) :
    Function.Bijective fun q : Y ⟶ Z => (a ≫ c) ≫ q := by
  have h : (fun q : Y ⟶ Z => (a ≫ c) ≫ q) = (fun q : X ⟶ Z => a ≫ q) ∘ fun q => c ≫ q :=
    funext fun q => Category.assoc a c q
  exact h ▸ ha.comp hc

private theorem paste_squares {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C) {P P' : C}
    {X X' Y Y' : D} {a : P ⟶ F.obj X} {a' : P' ⟶ F.obj X'} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    {r : P ⟶ P'} {s : X ⟶ X'} {t : Y ⟶ Y'} (h : a ≫ F.map s = r ≫ a') (h' : g ≫ t = s ≫ g') :
    (a ≫ F.map g) ≫ F.map t = r ≫ a' ≫ F.map g' := by
  rw [Category.assoc, ← F.map_comp, h', F.map_comp, ← Category.assoc, h, Category.assoc]

private theorem natural_of_unit {C : Type*} [Category* C] {P P' X X' Y Y' : C} {i : P ⟶ X}
    {i' : P' ⟶ X'} {a : P ⟶ Y} {a' : P' ⟶ Y'} {e : X ⟶ Y} {e' : X' ⟶ Y'} {r : P ⟶ P'}
    {s : X ⟶ X'} {t : Y ⟶ Y'} (hi : Function.Injective fun q : X ⟶ Y' => i ≫ q)
    (he : i ≫ e = a) (he' : i' ≫ e' = a') (hs : r ≫ i' = i ≫ s) (ht : a ≫ t = r ≫ a') :
    e ≫ t = s ≫ e' := by
  apply hi
  change i ≫ e ≫ t = i ≫ s ≫ e'
  rw [← Category.assoc, he, ht, ← he', ← Category.assoc, hs, Category.assoc]

end Categories

section Generic

variable {A S : Type u} [CommRing A] [CommRing S]

/-- Restriction of scalars takes the action of the image of a scalar to the action of the scalar. -/
theorem restrict_smul (φ : A →+* S) (a : A) (X : DerivedCategory (ModuleCat.{u} S)) :
    (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (φ a • 𝟙 X) = a • 𝟙 _ := by
  let V := ModuleCat.restrictScalars.{u} φ
  let Q := DerivedCategory.Q (C := ModuleCat.{u} S)
  let e := Q.objObjPreimageIso X
  let t := V.mapDerivedCategoryFactors
  have h (Y : CochainComplex (ModuleCat.{u} S) ℤ) :
      V.mapDerivedCategory.map (φ a • 𝟙 (Q.obj Y)) = a • 𝟙 _ := by
    have h₀ : (V.mapHomologicalComplex (ComplexShape.up ℤ)).map (φ a • 𝟙 Y) = a • 𝟙 _ := by
      ext n x
      rfl
    have h₂ : φ a • 𝟙 (Q.obj Y) = Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have h₃ := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} A)).map h₀).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    rw [h₂, ← cancel_mono (t.hom.app Y)]
    refine (t.hom.naturality (φ a • 𝟙 Y)).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
    exact congrArg (a • ·) (Category.comp_id _)
  rw [← cancel_epi (V.mapDerivedCategory.map e.hom), ← CategoryTheory.Functor.map_comp,
    Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- Derived completion at a finitely generated ideal is a reflection. -/
theorem completion_reflection (K : Ideal A) (hK : K.FG) (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete K ((completionFunctor K hK).obj X) ∧
      ∀ E, _root_.IsDerivedComplete K E → Function.Bijective
        fun q : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ q := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact ⟨h.1 X, h.2 X⟩

/-- Completeness for a principal ideal is completeness at its generator. -/
theorem complete_span_iff (a : A) (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete (Ideal.span {a}) X ↔ IsDerivedCompleteAt X a := by
  refine ⟨fun h => h a (Ideal.mem_span_singleton_self a), fun h b hb => ?_⟩
  obtain ⟨Q, -, hQ⟩ := exists_isRadical_ideal_isDerivedCompleteAt A X
  exact (hQ b).mp ((Ideal.span_singleton_le_iff_mem Q).mpr ((hQ a).mpr h) hb)

/-- Completeness for the sum of two principal ideals is completeness at both generators. -/
theorem complete_sup_iff (a b : A) (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete (Ideal.span {a} ⊔ Ideal.span {b}) X ↔
      IsDerivedCompleteAt X a ∧ IsDerivedCompleteAt X b := by
  refine ⟨fun h => ⟨h a (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)),
    h b (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))⟩, fun h c hc => ?_⟩
  obtain ⟨Q, -, hQ⟩ := exists_isRadical_ideal_isDerivedCompleteAt A X
  exact (hQ c).mp (sup_le ((Ideal.span_singleton_le_iff_mem Q).mpr ((hQ a).mpr h.1))
    ((Ideal.span_singleton_le_iff_mem Q).mpr ((hQ b).mpr h.2)) hc)

/-- The completion map at a scalar is an equivalence up to inverting it. -/
theorem completionUnit_scalarEquiv (a : A) (X : DerivedCategory (ModuleCat.{u} A)) :
    ScalarEquiv a ((completionUnit (Ideal.span {a}) (Submodule.fg_span_singleton _)).app X) := by
  have h := completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _) X
  exact .of_reflection ((complete_span_iff a _).mp h.1) fun E hE =>
    h.2 E ((complete_span_iff a E).mpr hE)

/-- Completion at one scalar preserves completeness at another. -/
theorem completionUnit_complete (a b : A) (X : DerivedCategory (ModuleCat.{u} A))
    (hX : IsDerivedCompleteAt X b) : IsDerivedCompleteAt
      ((completionFunctor (Ideal.span {a}) (Submodule.fg_span_singleton _)).obj X) b := by
  have h := completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _) X
  exact complete_of_reflection (a := a) ((complete_span_iff a _).mp h.1)
    (fun E hE => h.2 E ((complete_span_iff a E).mpr hE)) hX

private theorem homology_torsion (a : A) (n : ℕ) (X : DerivedCategory (ModuleCat.{u} A))
    (hX : a ^ n • 𝟙 X = 0) (i : ℤ) : IsIPowerTorsion A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj X) (Ideal.span {a}) := by
  have h := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map hX
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  intro x
  refine ⟨n + 1, n.succ_pos, fun c hc => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
  obtain ⟨d, rfl⟩ := hc
  rw [pow_succ, mul_assoc, mul_smul]
  exact ConcreteCategory.congr_hom h ((a * d) • x)

/-- Let `S` be flat over `A` with `A/a ≃ S/a`. The unit of the derived extension of scalars is an
equivalence up to inverting `a`. -/
theorem extensionUnit_scalarEquiv [Algebra A S] (a : A) (hS : Module.Flat A S)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {a}).map (algebraMap A S))
      (algebraMap A S) Ideal.le_comap_map)) (X : DerivedCategory (ModuleCat.{u} A)) :
    ScalarEquiv a ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A S)).adjunction.unit.app X) := by
  let φ := algebraMap A S
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 hS)
  let : PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} φ) :=
    ModuleCat.extendScalars_preservesFiniteColimits φ
  let : (ModuleCat.extendScalars.{u, u, u} φ).Additive :=
    (ModuleCat.extendScalars φ).additive_of_preserves_binary_products
  let ad := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).mapDerivedCategory
  let ad' := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    φ).adjunction
  have h := ScalarEquiv.unit ad φ (restrict_smul φ) a (fun n T hT =>
    Dualizing.PowerTorsionBaseChange.mapDerivedAdjunction_unit_isIso _ T fun i =>
      Dualizing.PowerTorsionBaseChange.extendRestrictScalars_unit_isIso_of_powerTorsion.{u, u, u}
        A S _ hS hq _ (homology_torsion a n T hT i)) X
  have e := Adjunction.unit_leftAdjointUniq_hom_app ad ad' X
  exact e ▸ h.comp_iso ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.mapIso
    ((ad.leftAdjointUniq ad').app X))

end Generic

section Site

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

local notation "Â" => AdicCompletion G.I A
local notation "V" => restrictAdic G
local notation "S(" f ")" => Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)
local notation "C(" f ")" => Functor.obj DerivedCategory.Plus.ι (completedSiteCohomology f N k)
local notation "η" => completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)
local notation "b" => UncompletedSiteCompletion.generator N

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11) (proof). The original unit
`C_A^fac(X) → K_p(X)|_A`: the completion of the structure sheaf along `I`, then the derived
completion at `p`. -/
@[expose] def siteUnit : S(f) ⟶ (V).obj (Kp f N k p) :=
  DerivedCategory.Plus.ι.map (completionTheta f N k) ≫ (V).map ((η).app C(f))

/-- The map `siteToKp` to the universe of the test category is the lift of `siteUnit`. -/
theorem siteToKp_eq_raise : siteToKp f N k p =
    (raise A).map (siteUnit f N k p) ≫ (restrictRaise (algebraMap A Â)).hom.app (Kp f N k p) := by
  rfl

/-- The map to the completed site over `A` is the unit of the extension of scalars followed by the
comparison over `Â`. -/
theorem theta_eq : DerivedCategory.Plus.ι.map (completionTheta f N k) =
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A Â)).adjunction.unit.app S(f) ≫ (V).map (completionMap f N k) :=
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  ((ad.homEquiv _ _).apply_symm_apply
    (DerivedCategory.Plus.ι.map (completionTheta f N k))).symm.trans (ad.homEquiv_unit _ _ _)

/-- The ideal of the completed base is generated by the generator of `I`. -/
theorem completedIdeal_eq : completedIdeal G = Ideal.span {algebraMap A Â b} := by
  rw [completedIdeal, (generator_spec N).1, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The completed cohomology is complete at the
generator of `I`. -/
theorem completedSite_complete [Smooth f] : IsDerivedCompleteAt C(f) (algebraMap A Â b) := by
  have h := (completedSiteCohomology_isCompletion f N k).1
  rw [completedIdeal_eq N] at h
  exact (complete_span_iff _ _).mp h

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The comparison `C_A^fac(X) ⊗ᴸ Â → C_A(X)` is an
equivalence up to inverting the generator of `I`. -/
theorem completionMap_scalarEquiv [Smooth f] :
    ScalarEquiv (algebraMap A Â b) (completionMap f N k) :=
  .of_reflection (completedSite_complete f N k) fun E hE =>
    bijective_precomp_of_reduction N _ (completedSiteCohomology_isCompletion f N k).2
      (completedIdeal_eq N ▸ (complete_span_iff _ E).mpr hE)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). Maps from `C_A(X)|_A` to a complex over `A`
which is complete at the generator of `I` are determined on `C_A^fac(X)`. -/
theorem theta_bijective [Smooth f] {E : DerivedCategory (ModuleCat.{u} A)}
    (hE : IsDerivedCompleteAt E b) : Function.Bijective fun q : (V).obj C(f) ⟶ E =>
      DerivedCategory.Plus.ι.map (completionTheta f N k) ≫ q := by
  have := N.noetherian
  have hq := AdicCompletion.quotientMap_bijective G.I (prismFg_I G)
  have h := (extensionUnit_scalarEquiv (S := Â) b (AdicCompletion.flat_of_isNoetherian (R := A) G.I)
    (by
      have h₀ := (generator_spec N).1
      convert hq using 2 <;> rw [← h₀]) S(f)).bijective hE
  have h' := ((completionMap_scalarEquiv f N k).map
    (ModuleCat.restrictScalars.{u} (algebraMap A Â)).mapDerivedCategory
    (restrict_smul (algebraMap A Â) b)).bijective hE
  rw [theta_eq]
  exact bijective_comp h h'

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11). Maps from `K_p(X)|_A` to a
complex over `A` which is complete at `I` and `p` are determined on `C_A^fac(X)`. -/
theorem siteUnit_bijective [Smooth f] {E : DerivedCategory (ModuleCat.{u} A)}
    (hb : IsDerivedCompleteAt E b) (hp : IsDerivedCompleteAt E (p.val : A)) :
    Function.Bijective fun q : (V).obj (Kp f N k p) ⟶ E => siteUnit f N k p ≫ q := by
  let F := (ModuleCat.restrictScalars.{u} (algebraMap A Â)).mapDerivedCategory
  have hs (Z : DerivedCategory (ModuleCat.{u} Â)) :
      F.map ((p.val : Â) • 𝟙 Z) = (p.val : A) • 𝟙 _ := by
    have h := restrict_smul (algebraMap A Â) (p.val : A) Z
    rwa [map_natCast] at h
  exact bijective_comp (theta_bijective f N k hb)
    (((completionUnit_scalarEquiv (p.val : Â) C(f)).map F hs).bijective hp)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). `K_p(X)` is complete at the generator of `I`
and at `p`. -/
theorem Kp_complete [Smooth f] : IsDerivedCompleteAt (Kp f N k p) (algebraMap A Â b) ∧
    IsDerivedCompleteAt (Kp f N k p) (p.val : Â) :=
  ⟨completionUnit_complete _ _ _ (completedSite_complete f N k),
    (complete_span_iff _ _).mp (completion_reflection _ _ _).1⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The restriction of `K_p(X)` to the original
base is derived complete at `(p, I)`. -/
theorem restricted_complete [Smooth f] :
    _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I) ((V).obj (Kp f N k p)) := by
  apply (isDerivedComplete_restrictScalars_iff A Â (algebraMap A Â) _ _).mpr
  have h : (Ideal.span {(p.val : A)} ⊔ G.I).map (algebraMap A Â) =
      Ideal.span {(p.val : Â)} ⊔ Ideal.span {algebraMap A Â b} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    exact congrArg (_ ⊔ ·) (completedIdeal_eq N)
  rw [h]
  exact (complete_sup_iff _ _ _).mpr (Kp_complete f N k p).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11). The original unit to
`K_p(X)|_A` is universal among the maps to derived `(p, I)`-complete complexes over `A`. -/
theorem siteUnit_universal [Smooth f] {E : DerivedCategory (ModuleCat.{u} A)}
    (hE : _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I) E) :
    Function.Bijective fun q : (V).obj (Kp f N k p) ⟶ E => siteUnit f N k p ≫ q := by
  rw [(generator_spec N).1, complete_sup_iff] at hE
  exact siteUnit_bijective f N k p hE.2 hE.1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. There is exactly one isomorphism
`LΛ_(p,I) C_A^fac(X) ≅ K_p(X)|_A` over the original base which extends the original unit. -/
theorem existsUnique_completedSiteIso [Smooth f] :
    ∃! e : (completeAtPrime G p).obj (siteCohomology f N k) ≅ (V).obj (Kp f N k p),
      (primeCompletionUnitO G p).app S(f) ≫ e.hom = siteUnit f N k p := by
  have h := completion_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G)) S(f)
  exact existsUnique_iso_of_universal
    (_root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I)) h.1
    (restricted_complete f N k p) h.2 (fun _ hE => siteUnit_universal f N k p hE)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identification
`u : LΛ_(p,I) C_A^fac(X) ≅ K_p(X)|_A` over the original base. -/
def completedSiteIso [Smooth f] :
    (completeAtPrime G p).obj (siteCohomology f N k) ≅ (V).obj (Kp f N k p) :=
  (existsUnique_completedSiteIso f N k p).choose

/-- The identification `u` extends the original unit. -/
theorem completedSiteIso_unit [Smooth f] :
    (primeCompletionUnitO G p).app S(f) ≫ (completedSiteIso f N k p).hom = siteUnit f N k p :=
  (existsUnique_completedSiteIso f N k p).choose_spec.1

/-- A map out of `LΛ_(p,I) C_A^fac(X)` into `K_p(X)|_A` is `u` as soon as it extends the original
unit. -/
theorem completedSiteIso_hom_unique [Smooth f]
    (t : (completeAtPrime G p).obj (siteCohomology f N k) ⟶ (V).obj (Kp f N k p))
    (ht : (primeCompletionUnitO G p).app S(f) ≫ t = siteUnit f N k p) :
    t = (completedSiteIso f N k p).hom :=
  ((completion_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G)) S(f)).2 _
      (restricted_complete f N k p)).injective (ht.trans (completedSiteIso_unit f N k p).symm)

/-- The original unit commutes with étale restriction. -/
theorem siteUnit_restrict [Smooth f] :
    siteUnit f N k p ≫ (V).map (KpRestriction π f N k p) =
      DerivedCategory.Plus.ι.map (siteRestriction π f N k) ≫ siteUnit (π ≫ f) N k p := by
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  have h : DerivedCategory.Plus.ι.map (completionTheta f N k) ≫
      (V).map (completedRestriction π f N k) =
      DerivedCategory.Plus.ι.map (siteRestriction π f N k) ≫
        DerivedCategory.Plus.ι.map (completionTheta (π ≫ f) N k) := by
    rw [theta_eq, theta_eq]
    exact paste_squares (V)
      (ad.unit.naturality (DerivedCategory.Plus.ι.map (siteRestriction π f N k))).symm
      (completedRestriction_comm π f N k)
  exact paste_squares (V) h ((η).naturality (completedRestriction π f N k)).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identification `u` commutes with étale
restriction. -/
theorem completedSiteIso_restrict [Smooth f] :
    (completedSiteIso f N k p).hom ≫ (V).map (KpRestriction π f N k p) =
      (completeAtPrime G p).map (siteRestriction π f N k) ≫
        (completedSiteIso (π ≫ f) N k p).hom := by
  exact natural_of_unit ((completion_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G)) S(f)).2 _
      (restricted_complete (π ≫ f) N k p)).injective
    (completedSiteIso_unit f N k p) (completedSiteIso_unit (π ≫ f) N k p)
    ((primeCompletionUnitO G p).naturality (DerivedCategory.Plus.ι.map (siteRestriction π f N k)))
    (siteUnit_restrict π f N k p)

end Site

end Masullo.ADIV.CompletedEtaleComparison
