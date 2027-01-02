module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Residue
public import Masullo.PartII.Chapter3.Relative.SmoothSiteEtalePullback
import Masullo.PartII.Chapter1.Factorial.ICrystallineCriterion
import StacksFrontier.Homology.DerivedComplete.NakayamaModule
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.KFlat.Bifunctor
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Masullo.PartII.Chapter2.Globalisation
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueFactor
import StacksFrontier.Algebra.Homology.DerivedHomologyLinear
import StacksFrontier.Homology.ExtendScalars.IndependentUniverses
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp

/-!
# Completion at `(p, I)` of derived limits

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Let `I` be the ideal of a normalized global
prism. A map of diagrams which is an equivalence modulo `I` and `p` at every index induces an
isomorphism on the derived `(p, I)`-completions of the derived limits. If in addition an index `c`
maps to an enlargement of every index, and the enlargements do not change the values modulo `I` and
`p`, then the projection of the derived limit to the value at `c` becomes an isomorphism after
completion.

No hypothesis of `I`-crystallinity is used: the criterion is a statement on the cones of `p` and of
a generator of `I`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements UncompletedSiteCompletion
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Cones

variable {A : Type u} [CommRing A]

-- If the double cone of `p` and `s` vanishes there are no maps to a complete object.
private theorem no_maps {J : Ideal A} {p s : A} (hp : p ∈ J) (hs : s ∈ J)
    {C : DerivedCategory (ModuleCat.{u} A)} (h : ScalarEquiv s (p • 𝟙 C))
    {E : DerivedCategory (ModuleCat.{u} A)} (hE : _root_.IsDerivedComplete J E) (q : C ⟶ E) :
    q = 0 :=
  DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective (hE p hp) (h.bijective (hE s hs)) q

private theorem no_maps_shift {J : Ideal A} {C : DerivedCategory (ModuleCat.{u} A)}
    (h : ∀ E : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete J E → ∀ q : C ⟶ E, q = 0)
    {E : DerivedCategory (ModuleCat.{u} A)}
    (hE : _root_.IsDerivedComplete J E) (q : C⟦(-1 : ℤ)⟧ ⟶ E) : q = 0 := by
  apply (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map_injective
  rw [Functor.map_zero]
  let e := (shiftEquiv' (DerivedCategory (ModuleCat.{u} A)) (-1 : ℤ) 1 (by omega)).unitIso.app C
  rw [← cancel_epi e.hom, comp_zero]
  exact h _ (isDerivedComplete_shift J hE 1) _

private theorem precomp_bijective {J : Ideal A} {X Y C : DerivedCategory (ModuleCat.{u} A)}
    {g : X ⟶ Y} {v : Y ⟶ C}
    {w : C ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk g v w ∈ distTriang _)
    (h : ∀ E : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete J E → ∀ q : C ⟶ E, q = 0)
    {E : DerivedCategory (ModuleCat.{u} A)}
    (hE : _root_.IsDerivedComplete J E) : Function.Bijective fun q : Y ⟶ E => g ≫ q := by
  constructor
  · intro a b hab
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hd (a - b) (by
      change g ≫ (a - b) = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr hab)
    rw [h E hE c, comp_zero] at hc
    exact sub_eq_zero.mp hc
  · intro r
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) r
      (no_maps_shift h hE _)
    exact ⟨c, hc.symm⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). Let `p`, `s` be elements of `J`, let `W` be
the cone of a map `g` of complexes and let `W'` be the cone of `p` on `W`. If `s` acts invertibly on
`W'`, then `g` becomes an isomorphism after derived completion at `J`. -/
theorem completion_isIso_of_cones {J : Ideal A} (hJ : J.FG) {p s : A} (hp : p ∈ J) (hs : s ∈ J)
    {K L W W' : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L)
    (e : W ≅ CochainComplex.mappingCone g) (e' : W' ≅ CochainComplex.mappingCone (p • 𝟙 W))
    (h : QuasiIso (s • 𝟙 W')) :
    IsIso ((completionFunctor J hJ).map (DerivedCategory.Q.map g)) := by
  let T := DerivedCategory (ModuleCat.{u} A)
  let q := DerivedCategory.Q (C := ModuleCat.{u} A)
  have hW : ScalarEquiv s (p • 𝟙 (q.obj W)) := by
    have hd := DerivedCategory.mappingCone_triangle_distinguished (p • 𝟙 W)
    have he : q.map (p • 𝟙 W) = p • 𝟙 (q.obj W) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have hi : IsIso (s • 𝟙 (q.obj (CochainComplex.mappingCone (p • 𝟙 W)))) := by
      have h₁ : IsIso (q.map (s • 𝟙 W')) := inferInstance
      have h₂ : s • 𝟙 (q.obj (CochainComplex.mappingCone (p • 𝟙 W))) =
          q.map e'.inv ≫ q.map (s • 𝟙 W') ≫ q.map e'.hom := by
        rw [← q.map_comp, ← q.map_comp, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
          e'.inv_hom_id, Functor.map_smul, CategoryTheory.Functor.map_id]
      rw [h₂]
      infer_instance
    rw [← he]
    exact ⟨_, _, _, hd, hi⟩
  have hz (E : T) (hE : _root_.IsDerivedComplete J E)
      (r : q.obj (CochainComplex.mappingCone g) ⟶ E) : r = 0 := by
    rw [← cancel_epi (q.map e.hom), comp_zero]
    exact no_maps hp hs hW hE _
  have hb {E : T} (hE : _root_.IsDerivedComplete J E) :=
    precomp_bijective (DerivedCategory.mappingCone_triangle_distinguished g) hz hE
  let η := completionUnit J hJ
  have hK := completion_reflection J hJ (q.obj K)
  have hL := completion_reflection J hJ (q.obj L)
  obtain ⟨t, ht, -⟩ := existsUnique_iso_of_universal (_root_.IsDerivedComplete J)
    (s := η.app (q.obj K)) (t := q.map g ≫ η.app (q.obj L)) hK.1 hL.1 hK.2
    (fun E hE => by
      have h₁ := (hb hE).comp (hL.2 E hE)
      have h₂ : (fun r => (q.map g ≫ η.app (q.obj L)) ≫ r) =
          (fun r : q.obj L ⟶ E => q.map g ≫ r) ∘ fun r => η.app (q.obj L) ≫ r :=
        funext fun r => Category.assoc _ _ _
      exact h₂ ▸ h₁)
  have he : (completionFunctor J hJ).map (q.map g) = t.hom :=
    (hK.2 _ hL.1).injective ((η.naturality (q.map g)).symm.trans ht.symm)
  exact he ▸ inferInstance

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The cone criterion for the values of an
`A`-linear functor `F`: the cones are formed before applying `F`. -/
theorem completion_isIso_of_functor {J : Ideal A} (hJ : J.FG) {p s : A} (hp : p ∈ J) (hs : s ∈ J)
    {B : Type*} [Category* B] [Abelian B] [Linear A B] (F : B ⥤ ModuleCat.{u} A) [F.Additive]
    (hF : ∀ (a : A) (X : B), F.map (a • 𝟙 X) = a • 𝟙 (F.obj X)) {K L : CochainComplex B ℤ}
    (g : K ⟶ L) (h : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
      (s • 𝟙 (CochainComplex.mappingCone (p • 𝟙 (CochainComplex.mappingCone g)))))) :
    IsIso ((completionFunctor J hJ).map
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map g))) := by
  let T := F.mapHomologicalComplex (.up ℤ)
  have hT (a : A) (X : CochainComplex B ℤ) : T.map (a • 𝟙 X) = a • 𝟙 (T.obj X) := by
    ext1 i
    exact hF a (X.X i)
  let W := CochainComplex.mappingCone g
  let e' : T.obj (CochainComplex.mappingCone (p • 𝟙 W)) ≅
      CochainComplex.mappingCone (p • 𝟙 (T.obj W)) :=
    CochainComplex.mappingCone.mapHomologicalComplexIso _ F ≪≫ eqToIso
      (congrArg (fun t : T.obj W ⟶ T.obj W => CochainComplex.mappingCone t) (hT p W))
  exact completion_isIso_of_cones hJ hp hs (T.map g)
    (CochainComplex.mappingCone.mapHomologicalComplexIso g F) e' (hT s _ ▸ h)

end Cones

section Limits

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) {C : Type (u+1)} [Category.{u} C]

include N in
private theorem generator : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
  rcases N.principal with h | ⟨s, r, e⟩
  · exact ⟨0, h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
  · exact ⟨s, e, Or.inr r⟩

private theorem prime_mem : (p.val : A) ∈ Ideal.span {(p.val : A)} ⊔ G.I :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

-- Adapted from the private computation of `ModeledChainExact_Residue`.
private theorem reduction_unit (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((Residue.reduction G p).map ((primeCompletionUnitO G p).app M)) := by
  let J := Ideal.span {(p.val : A)} ⊔ G.I
  let hJ : J.FG := (Submodule.fg_span_singleton _).sup (prismFg_I G)
  let a := Ideal.Quotient.mk G.I
  let b := Ideal.Quotient.mk (Ideal.span {(p.val : A ⧸ G.I)})
  have hk : J ≤ RingHom.ker (b.comp a) := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      exact (congrArg b (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero b)
  let c := Ideal.Quotient.lift J (b.comp a) hk
  let e : Residue.reduction G p ≅
      derivedBaseChange (Ideal.Quotient.mk J) ⋙ derivedBaseChange c :=
    totalDerivedExtensionScalarsComp.{u,0} a b ≪≫
      (totalDerivedExtensionScalarsComp.{u,0} (Ideal.Quotient.mk J) c).symm
  have hu := isIso_reduction_completionUnit hJ M
  exact (NatIso.isIso_map_iff e _).mpr ((derivedBaseChange c).map_isIso
    ((derivedBaseChange (Ideal.Quotient.mk J)).map ((completionUnit J hJ).app M)))

include N in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). A map of diagrams which is an equivalence
modulo `I` and `p` at every index is an isomorphism at every index after `(p, I)`-completion. -/
theorem completion_evaluation_isIso {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} (g : K ⟶ L)
    (hg : ∀ c : C, IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g)))) (c : C) :
    IsIso ((primeCompletionO G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g))) := by
  obtain ⟨s, hs, hr⟩ := generator N
  have h := (Residue.evaluation_test N p s hs hr g).mpr hg
  exact completion_isIso_of_functor _ (prime_mem p)
    (Ideal.mem_sup_right (hs ▸ Ideal.mem_span_singleton_self s))
    ((evaluation C (ModuleCat.{u} A)).obj c) (fun _ _ => rfl) g
    ((HomologicalComplex.quasiIso_iff_evaluation _).mp h c)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). A map which is an isomorphism after derived
`(p, I)`-completion is an equivalence modulo `I` and `p`. -/
theorem reduction_isIso_of_completion {M T : DerivedCategory (ModuleCat.{u} A)} (g : M ⟶ T)
    (hg : IsIso ((primeCompletionO G p).map g)) : IsIso ((Residue.reduction G p).map g) := by
  let R := Residue.reduction G p
  let η := primeCompletionUnitO G p
  have hu (X) : IsIso (R.map (η.app X)) := reduction_unit p X
  have h : R.map g ≫ R.map (η.app T) = R.map (η.app M) ≫ R.map ((primeCompletionO G p).map g) := by
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg R.map (η.naturality g)
  exact (isIso_comp_right_iff _ (R.map (η.app T))).mp (h ▸ inferInstance)

variable [EssentiallySmall.{u} C]

private theorem kInjective_model (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    (injectiveModel K).obj.IsKInjective := by
  obtain ⟨n, hn⟩ := (injectiveModel K).property
  have := injectiveModel_injective K
  exact CochainComplex.isKInjective_of_injective _ n

private theorem kInjective_cone {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [K.IsKInjective]
    [L.IsKInjective] (g : K ⟶ L) : (CochainComplex.mappingCone g).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]
  exact ObjectProperty.ext_of_isTriangulatedClosed₃
    (HomotopyCategory.subcategoryAcyclic _).rightOrthogonal _
    (HomotopyCategory.mappingCone_triangleh_distinguished g)
    ((CochainComplex.isKInjective_iff_rightOrthogonal K).mp inferInstance)
    ((CochainComplex.isKInjective_iff_rightOrthogonal L).mp inferInstance)

-- Adapted from the private model computation of `ModeledChainExact_Residue`.
private theorem modelMap {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : K ⟶ L)
    (l : injectiveModel K ⟶ injectiveModel L)
    (h : Homotopy (toInjectiveModel K ≫ l).hom (g ≫ toInjectiveModel L).hom) :
    (derivedLimit A C).map (DerivedCategory.Plus.Q.map g) ≫ (derivedByModel lim L).hom =
      (derivedByModel lim K).hom ≫ DerivedCategory.Plus.Q.map
        ((lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).mapCochainComplexPlus.map l) := by
  have hq : DerivedCategory.Plus.Q.map (toInjectiveModel K) ≫ DerivedCategory.Plus.Q.map l =
      DerivedCategory.Plus.Q.map g ≫ DerivedCategory.Plus.Q.map (toInjectiveModel L) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply DerivedCategory.Plus.ι.map_injective
    exact DerivedCategory.Q_map_eq_of_homotopy _ h
  let F : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A := lim
  have hu := isIso_unit_injectiveModel F K
  have hv := isIso_unit_injectiveModel F L
  have hn := F.rightDerivedFunctorPlusUnit.naturality l
  simp only [Functor.comp_map] at hn
  simp only [derivedByModel, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, derivedLimit]
  rw [← Category.assoc, ← Functor.map_comp, ← hq, Functor.map_comp, Category.assoc,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  symm
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

-- A lift of `g` to the injective models is an equivalence modulo `I` and `p` where `g` is.
private theorem evalLift {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : K ⟶ L)
    (l : injectiveModel K ⟶ injectiveModel L)
    (h : Homotopy (toInjectiveModel K ≫ l).hom (g ≫ toInjectiveModel L).hom) (c : C)
    (hg : IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g.hom)))) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map l.hom))) := by
  let E := ((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex (.up ℤ)
  let F := DerivedCategory.Q ⋙ Residue.reduction G p
  have hi (X : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
      IsIso (F.map (E.map (toInjectiveModel X).hom)) := by
    have hX : QuasiIso (E.map (toInjectiveModel X).hom) :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mp
        ((exists_injectiveModel X).choose_spec.choose_spec : QuasiIso (toInjectiveModel X).hom) c
    exact (Residue.reduction G p).map_isIso (DerivedCategory.Q.map _)
  have e : F.map (E.map ((toInjectiveModel K).hom ≫ l.hom)) =
      F.map (E.map (g.hom ≫ (toInjectiveModel L).hom)) :=
    congrArg (Residue.reduction G p).map (DerivedCategory.Q_map_eq_of_homotopy _
      (((evaluation C (ModuleCat.{u} A)).obj c).mapHomotopy h))
  rw [E.map_comp, E.map_comp, F.map_comp, F.map_comp] at e
  exact (isIso_comp_left_iff (F.map (E.map (toInjectiveModel K).hom)) (F.map (E.map l.hom))).mp
    ((congrArg IsIso e).mpr (IsIso.comp_isIso' hg (hi L)))

private theorem lim_smul (a : A) (X : C ⥤ ModuleCat.{u} A) :
    (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).map (a • 𝟙 X) = a • 𝟙 _ := by
  apply limit.hom_ext
  intro c
  change limMap (a • 𝟙 X) ≫ limit.π _ c = (a • 𝟙 (limit X)) ≫ limit.π _ c
  rw [limMap_π, Linear.smul_comp, Category.id_comp]
  change _ ≫ (a • 𝟙 _) = _
  rw [Linear.comp_smul, Category.comp_id]

include N in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). A map of diagrams which is an equivalence
modulo `I` and `p` at every index induces an isomorphism on the derived `(p, I)`-completions of the
derived limits. -/
theorem completion_derivedLimit_isIso {K L : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)}
    (g : K ⟶ L)
    (hg : ∀ c : C, IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g.hom)))) :
    IsIso ((completeAtPrime G p).map ((derivedLimit A C).map (DerivedCategory.Plus.Q.map g))) := by
  have := kInjective_model K
  have := kInjective_model L
  have hq : QuasiIso (toInjectiveModel K).hom := (exists_injectiveModel K).choose_spec.choose_spec
  obtain ⟨l₀, ⟨hl⟩⟩ := ADIV.Interpolation.NearbyCycles.Descent.FixedResidue.factor
    (g ≫ toInjectiveModel L).hom (toInjectiveModel K).hom
  let l : injectiveModel K ⟶ injectiveModel L := ObjectProperty.homMk l₀
  obtain ⟨s, hs, hr⟩ := generator N
  have h := (Residue.evaluation_test N p s hs hr l.hom).mpr
    fun c => evalLift p g l hl c (hg c)
  have h₁ := kInjective_cone l.hom
  have h₂ := kInjective_cone ((p.val : A) • 𝟙 (CochainComplex.mappingCone l.hom))
  let F : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A := lim
  have h₃ := homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKInjective.quasiIso_iff _).mp h))
  let B := completeAtPrime G p
  have h₄ : IsIso (B.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map l))) :=
    completion_isIso_of_functor _ (prime_mem p)
      (Ideal.mem_sup_right (hs ▸ Ideal.mem_span_singleton_self s)) F lim_smul l.hom h₃
  apply (isIso_comp_right_iff _ (B.map (derivedByModel F L).hom)).mp
  have e := (B.map_comp ((derivedLimit A C).map (DerivedCategory.Plus.Q.map g))
    (derivedByModel F L).hom).symm.trans
      ((congrArg B.map (modelMap g l hl)).trans (B.map_comp _ _))
  exact (congrArg IsIso e).mpr (IsIso.comp_isIso' (B.map_isIso (derivedByModel F K).hom) h₄)

/-- The map of diagrams induced by a natural transformation `a : 𝟭 ⟶ t` of the index category. -/
@[expose] def enlarge {t : C ⥤ C} (a : 𝟭 C ⟶ t) :
    𝟭 (C ⥤ ModuleCat.{u} A) ⟶ reindex A t where
  app X := { app d := X.map (a.app d)
             naturality d e i := by
              change X.map i ≫ X.map (a.app e) = X.map (a.app d) ≫ X.map (t.map i)
              rw [← X.map_comp, ← X.map_comp]
              exact congrArg X.map (a.naturality i) }
  naturality X Y i := by
    ext1
    funext d
    exact (i.naturality (a.app d)).symm

private def spreadCone {t : C ⥤ C} {c : C} (b : (Functor.const C).obj c ⟶ t)
    (X : C ⥤ ModuleCat.{u} A) : Cone (t ⋙ X) :=
  ⟨X.obj c, { app d := X.map (b.app d)
              naturality d e i := by
                change 𝟙 _ ≫ X.map (b.app e) = X.map (b.app d) ≫ X.map (t.map i)
                rw [Category.id_comp, ← X.map_comp, ← b.naturality i]
                exact congrArg X.map (Category.id_comp _).symm }⟩

private def spreadAt {t : C ⥤ C} {c : C} (b : (Functor.const C).obj c ⟶ t)
    (X : C ⥤ ModuleCat.{u} A) : X.obj c ⟶ limit (t ⋙ X) :=
  limit.lift (t ⋙ X) (spreadCone b X)

private theorem spreadAt_π {t : C ⥤ C} {c : C} (b : (Functor.const C).obj c ⟶ t)
    (X : C ⥤ ModuleCat.{u} A) (d : C) : spreadAt b X ≫ limit.π (t ⋙ X) d = X.map (b.app d) :=
  limit.lift_π _ _

-- The value at `c` maps to the limit of the restriction along `t` if `c` maps to every `t d`.
private def spread {t : C ⥤ C} {c : C} (b : (Functor.const C).obj c ⟶ t) :
    valueAt A C c ⟶ reindex A t ⋙ lim where
  app X := spreadAt b X
  naturality X Y i := by
    apply limit.hom_ext
    intro d
    let j : t ⋙ X ⟶ t ⋙ Y := Functor.whiskerLeft t i
    change (i.app c ≫ spreadAt b Y) ≫ limit.π (t ⋙ Y) d =
      (spreadAt b X ≫ limMap j) ≫ limit.π (t ⋙ Y) d
    rw [Category.assoc, Category.assoc, spreadAt_π, limMap_π, ← Category.assoc, spreadAt_π]
    exact (i.naturality (b.app d)).symm

private theorem value_spread {t : C ⥤ C} {c : C} (a : 𝟭 C ⟶ t)
    (b : (Functor.const C).obj c ⟶ t) (X : C ⥤ ModuleCat.{u} A) :
    limit.π X c ≫ spreadAt b X = limMap (show X ⟶ t ⋙ X from (enlarge a).app X) := by
  apply limit.hom_ext
  intro d
  rw [Category.assoc, spreadAt_π, limMap_π]
  exact (limit.w X (b.app d)).trans (limit.w X (a.app d)).symm

-- The spread map followed by the unit of the derived limit.
private def spreadUnit {t : C ⥤ C} {c : C} (b : (Functor.const C).obj c ⟶ t) :
    (valueAt A C c).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      (reindex A t).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ derivedLimit A C :=
  Functor.whiskerRight (spread b).mapCochainComplexPlus DerivedCategory.Plus.Q ≫
    Functor.whiskerLeft (reindex A t).mapCochainComplexPlus
      (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit

private theorem projection_spreadUnit {t : C ⥤ C} {c : C} (a : 𝟭 C ⟶ t)
    (b : (Functor.const C).obj c ⟶ t) : limitProjection A c ≫ spreadUnit b =
      Functor.whiskerRight (enlarge a).mapCochainComplexPlus
        (DerivedCategory.Plus.Q ⋙ derivedLimit A C) := by
  refine derived_ext _ _ (reindex_inverts A t) (NatTrans.ext (funext fun K => ?_))
  let q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  let η := (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit
  have h₁ := NatTrans.congr_app (limitProjection_fac A c) K
  have h₂ := η.naturality ((enlarge a).mapCochainComplexPlus.app K)
  have h₃ : (limitValue A c).mapCochainComplexPlus.app K ≫
      (spread b).mapCochainComplexPlus.app K =
        (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map
          ((enlarge a).mapCochainComplexPlus.app K) :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      value_spread a b (K.obj.X n))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) h₂)
  exact (q.map_comp _ _).symm.trans (congrArg q.map h₃)

private theorem spreadUnit_projection {t : C ⥤ C} {c : C} (a : 𝟭 C ⟶ t)
    (b : (Functor.const C).obj c ⟶ t) (hb : b.app c = a.app c)
    (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    (spreadUnit b).app K ≫ (limitProjection A c).app ((reindex A t).mapCochainComplexPlus.obj K) =
      DerivedCategory.Plus.Q.map ((valueAt A C c).mapCochainComplexPlus.map
        ((enlarge a).mapCochainComplexPlus.app K)) := by
  let q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  have h₁ := NatTrans.congr_app (limitProjection_fac A c)
    ((reindex A t).mapCochainComplexPlus.obj K)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (q.map_comp _ _).symm.trans (congrArg q.map ?_)
  exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
    (spreadAt_π b (K.obj.X n) c).trans (congrArg (K.obj.X n).map hb))

private theorem isIso_of_composites {D : Type*} [Category* D] {W X Y Z : D} {π : W ⟶ X}
    {v : X ⟶ Y} {ρ : Y ⟶ Z} (h : IsIso (π ≫ v)) (h' : IsIso (v ≫ ρ)) : IsIso π := by
  have hv : IsIso v := by
    have : Mono v := mono_of_mono v ρ
    have : IsSplitEpi v := ⟨⟨inv (π ≫ v) ≫ π, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
    exact isIso_of_mono_of_isSplitEpi v
  exact (isIso_comp_right_iff π v).mp h

include N in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). Let `c` be an index and let `t` be an
enlargement of the index category receiving natural maps from the identity and from `c`, which agree
at `c`. If the maps from `d` to `t d` do not change the values of `K` modulo `I` and `p`, then the
projection of the derived limit of `K` to `K(c)` is an isomorphism after derived
`(p, I)`-completion. -/
theorem completion_projection_isIso {t : C ⥤ C} {c : C} (a : 𝟭 C ⟶ t)
    (b : (Functor.const C).obj c ⟶ t) (hb : b.app c = a.app c)
    (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A))
    (hK : ∀ d : C, IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation C (ModuleCat.{u} A)).obj d).mapHomologicalComplex _).map
        ((enlarge a).mapCochainComplexPlus.app K).hom)))) :
    IsIso ((completeAtPrime G p).map ((limitProjection A c).app K)) := by
  let B := completeAtPrime G p
  have h₁ := completion_derivedLimit_isIso N p ((enlarge a).mapCochainComplexPlus.app K) hK
  have h₂ : IsIso (B.map (DerivedCategory.Plus.Q.map ((valueAt A C c).mapCochainComplexPlus.map
      ((enlarge a).mapCochainComplexPlus.app K)))) :=
    completion_evaluation_isIso N p _ hK c
  have e₁ := (B.map_comp _ _).symm.trans
    (congrArg B.map (NatTrans.congr_app (projection_spreadUnit a b) K))
  have e₂ := (B.map_comp _ _).symm.trans (congrArg B.map (spreadUnit_projection a b hb K))
  exact isIso_of_composites ((congrArg IsIso e₁).mpr h₁) ((congrArg IsIso e₂).mpr h₂)

end Limits

end Masullo.ADIV.CompletedEtaleComparison
