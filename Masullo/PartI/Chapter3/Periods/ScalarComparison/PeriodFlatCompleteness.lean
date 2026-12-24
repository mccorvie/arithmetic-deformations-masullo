module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.SiteOverD
public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodFlatCompleteness_Imports

/-!
# Flat period extension and removal of derived completion

Paper: Complete Theorem I.3.5.3.2, pp. 103–104, TeX 7979–8028.

The scalar map factors through the power series ring over ℤₚ. Its first factor
is flat by the adic flatness criterion at the variable. The second is the flat
period map sending that variable to `μ`.

After (I.3.5.3.5) the manuscript uses perfection of the site complex to remove
completion. Here finiteness of each cohomology module suffices. Its bounded-above
finite free resolution over `D` becomes a complex of derived complete modules
over `A_inf`. Flatness identifies its degree-zero cohomology with the desired
extended module. The cohomology criterion then applies to the entire complex.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADI.Scholze Masullo.ADII.Scholze
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open StacksDraft.DerivedCategoryHomology
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "W(" p ")" => WittVector p (PreTilt (valuationRing ℂ_[p]) p)
local notation "Der(" R ")" => (DerivedCategory (ModuleCat R) : Type 1)

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A prime away from the level,
the integral hypotheses on ℂₚ and the chosen system of primitive roots. -/
structure PeriodData (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime] where
  hpN : ¬ p.val ∣ N.val
  [nonunit : Fact ¬IsUnit (p.val : valuationRing ℂ_[p.val])]
  [adic : IsAdicComplete (Ideal.span {(p.val : valuationRing ℂ_[p.val])})
    (valuationRing ℂ_[p.val])]
  ε : PreTilt (valuationRing ℂ_[p.val]) p.val
  hε : IsRootSystem p.val ℂ_[p.val] ε

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The integral period ring
`A_inf(𝒪_{ℂₚ})`, with its ring structure supplied by the period data. -/
@[expose] def PeriodData.W (_d : PeriodData N p) : Type := W(p.val)

instance PeriodData.instCommRingW (d : PeriodData N p) : CommRing d.W :=
  letI := d.nonunit
  inferInstanceAs (CommRing W(p.val))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The element `[ε] - 1`. -/
@[expose] def PeriodData.μ (d : PeriodData N p) : d.W :=
  letI := d.nonunit
  mu p.val ℂ_[p.val] d.ε

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The generator of the kernel
of Fontaine's map used together with `p` for derived completion. -/
@[expose] def PeriodData.ξ (d : PeriodData N p) : d.W :=
  letI := d.nonunit
  letI := d.adic
  xi p.val ℂ_[p.val] d.ε d.hε

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The composite through the
`(p,h)`-adic completion of the Taylor base. -/
@[expose] def PeriodData.dw (d : PeriodData N p) : D(N) →+* d.W :=
  letI := d.nonunit
  letI := d.adic
  (periodMapDp p ℂ_[p.val] d.ε d.hε).comp (bettiDToDp N p d.hpN)

section Flatness

open Masullo.ADI.Globalization Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADII (h)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp" => AdicCompletion (phIdeal p S) S

private theorem taylor_h (N : ℕ+) :
    shToBettiD N (algebraMap S Sh h) = PowerSeries.X := by
  have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 := by
    rw [← map_one (algebraMap S Sh), ← map_sub]
    rfl
  rw [hh, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]

private theorem local_h (p : Nat.Primes) :
    shToDp p (algebraMap S Sh h) = algebraMap S (AdicCompletion (phIdeal p S) S) h := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.factor_mk]

private theorem betti_X (d : PeriodData N p) :
    bettiDToDp N p d.hpN PowerSeries.X = shToDp p (algebraMap S Sh h) := by
  rw [← taylor_h N]
  exact RingHom.congr_fun (bettiDToDp_spec N p d.hpN).1 _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The parameter `h` maps to `μ`. -/
theorem PeriodData.dw_X (d : PeriodData N p) : d.dw PowerSeries.X = d.μ := by
  let := d.nonunit
  let := d.adic
  change periodMapDp p ℂ_[p.val] d.ε d.hε (bettiDToDp N p d.hpN PowerSeries.X) = _
  rw [betti_X d]
  exact (RingHom.congr_fun (periodMapDp_spec p ℂ_[p.val] d.ε d.hε).1 _).trans
    (periodBase_h p.val ℂ_[p.val] d.ε d.hε)

private theorem flat_from_localization {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] (s : Submonoid R) [IsLocalization s B] (i : B →+* A)
    (hi : (i.comp (algebraMap R B)).Flat) : i.Flat := by
  let := i.toAlgebra
  let := (i.comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' rfl
  exact (Module.flat_iff_of_isLocalization B s A).mpr hi

private theorem coefficient_flat (i : B(N) →+* ℤ_[p.val]) : i.Flat := by
  apply flat_from_localization (Submonoid.powers (N : ℤ))
  rw [RingHom.ext_int (i.comp (algebraMap ℤ B(N))) (algebraMap ℤ ℤ_[p.val])]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private theorem series_flat (f : D(N) →+* PowerSeries ℤ_[p.val])
    (hf : f PowerSeries.X = PowerSeries.X) : f.Flat := by
  let i := PowerSeries.constantCoeff.comp (f.comp PowerSeries.C)
  have hc : f.comp PowerSeries.C = (PowerSeries.map i).comp PowerSeries.C :=
    IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ)) (RingHom.ext_int _ _)
  have he : f = PowerSeries.map i := by
    apply RingHom.ext_powerSeries_of_isHausdorff
      (I := Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p.val])})
    · exact RingHom.congr_fun hc
    · rw [hf, PowerSeries.map_X]
    · rw [hf]
      exact Ideal.mem_span_singleton_self _
  rw [he]
  exact Masullo.ADIII.LubinTateScalar.powerSeriesMap_flat (coefficient_flat i)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Flatness of the composite
`D → Dₚ → A_inf`. Use `Dₚ ≃ ℤₚ⟦h⟧` for both factors. -/
theorem DtoW_flat (d : PeriodData N p) : d.dw.Flat := by
  let := d.nonunit
  let := d.adic
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  have heh : e (algebraMap S Dp h) = PowerSeries.X := (he h).trans (toAp_h p)
  let f := e.toRingHom.comp (bettiDToDp N p d.hpN)
  have hf : f PowerSeries.X = PowerSeries.X := by
    rw [RingHom.comp_apply, betti_X d, local_h]
    exact heh
  let g := (periodMapDp p ℂ_[p.val] d.ε d.hε).comp e.symm.toRingHom
  have hgf : g.comp f = d.dw := RingHom.ext fun x =>
    congrArg (periodMapDp p ℂ_[p.val] d.ε d.hε) (e.symm_apply_apply _)
  have hg : g PowerSeries.X = mu p.val ℂ_[p.val] d.ε := by
    rw [← hf, ← RingHom.comp_apply, hgf]
    exact d.dw_X
  rw [← hgf, periodBaseDp_unique p.val ℂ_[p.val] d.ε d.hε g hg]
  exact (series_flat f hf).comp (periodBaseDp_flat p.val ℂ_[p.val] d.ε d.hε)

end Flatness

section Extension

variable (d : PeriodData N p)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Derived change of scalars
from `D` to the integral period ring, before completion. -/
@[expose] def extendDWFunctor : Der(D(N)) ⥤ Der(d.W) :=
  (totalDerivedExtensionScalars d.dw).functor

/-- Value of the derived change of scalars on a complex over `D`. -/
@[expose] def extendDW (K : Der(D(N))) : Der(d.W) := (extendDWFunctor d).obj K

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Flat scalar extension
commutes with cohomology, naturally in the complex over `D`. -/
def extendDWHomologyIso (i : ℤ) :
    extendDWFunctor d ⋙ DerivedCategory.homologyFunctor (ModuleCat.{0} d.W) i ≅
      DerivedCategory.homologyFunctor (ModuleCat.{0} D(N)) i ⋙ ModuleCat.extendScalars d.dw :=
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (DtoW_flat d)
  Functor.isoWhiskerRight (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso
    d.dw (DtoW_flat d)) _ ≪≫ mapDerivedCategoryHomologyIso (ModuleCat.extendScalars d.dw) i

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Derived completion at `(p,ξ)`. -/
@[expose] def completeW : Der(d.W) ⥤ Der(d.W) :=
  derivedCompletionFunctor d.W ![(p.val : d.W), d.ξ]

/-- The unit of derived `(p,ξ)`-completion on the period side. -/
@[expose] def completionUnit (K : Der(d.W)) : K ⟶ (completeW d).obj K :=
  (derivedCompletionUnit d.W ![(p.val : d.W), d.ξ]).app K

/-- The unit commutes with every map of complexes over the period ring. -/
theorem completionUnit_naturality {K L : Der(d.W)} (u : K ⟶ L) :
    u ≫ completionUnit d L = completionUnit d K ≫ (completeW d).map u :=
  (derivedCompletionUnit d.W ![(p.val : d.W), d.ξ]).naturality u

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, equation (I.3.5.3.5).
Completed derived extension from `D` to the period ring. -/
@[expose] def completedDW (K : Der(D(N))) : Der(d.W) :=
  (completeW d).obj (extendDW d K)

end Extension

section FiniteResolution

open StacksDraft.PseudoCoherence

variable {R A : Type} [CommRing R] [CommRing A]

private theorem derived_ring (I : Ideal A) [IsAdicComplete I A] :
    IsDerivedCompleteModule I (ModuleCat.of A A) := by
  rw [bijective_recurrence_iff_isDerivedCompleteModule]
  intro x hx
  have h : TauCeti.IsDerivedComplete I A := .of_isAdicComplete
  have he : (fun a : ℕ → A => fun n => a n - x • a (n + 1)) = ⇑(TauCeti.telescope A x) :=
    funext fun a => funext fun n => (TauCeti.telescope_apply x a n).symm
  exact he.symm ▸ h.bijective hx

private theorem finite_free_extend (f : R →+* A) (M : ModuleCat.{0} R)
    (hm : IsFiniteFree M) : IsFiniteFree ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  have : Module.Finite R M := hm.1
  have : Module.Free R M := hm.2
  exact ⟨inferInstanceAs (Module.Finite A (A ⊗[R] M)),
    inferInstanceAs (Module.Free A (A ⊗[R] M))⟩

-- Resolve one finite module at a time. This avoids a uniform bound on the
-- cohomology of the original complex and needs no noetherianity of A.
private theorem finite_extend_complete [IsNoetherianRing R] (f : R →+* A) (hf : f.Flat)
    (I : Ideal A) [IsAdicComplete I A] (M : ModuleCat.{0} R) (hm : Module.Finite R M) :
    IsDerivedCompleteModule I ((ModuleCat.extendScalars f).obj M) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let F := ModuleCat.extendScalars.{0,0,0} f
  let K := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M
  obtain ⟨P, hP, ⟨e⟩⟩ :=
    (pseudoCoherent_iff_boundedAbove_finite_homology K 0 M).2.2.mpr hm
  have he : P.homology 0 ≅ M :=
    (bridgeIso P 0).symm ≪≫ (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M
  let Q := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hc (i : ℤ) : IsDerivedCompleteModule I (Q.X i) := by
    have h := finite_free_extend f _ (hP.finiteFree i)
    have : Module.Finite A (Q.X i) := h.1
    have : Module.Free A (Q.X i) := h.2
    exact .of_finite_free (derived_ring I) _
  exact (IsDerivedCompleteModule.homology Q hc 0).of_iso
    ((P.sc 0).mapHomologyIso F ≪≫ F.mapIso he)

private theorem completionUnit_isIso {r : ℕ} (a : Fin r → A) (K : Der(A))
    (hK : IsDerivedComplete (Ideal.span (Set.range a)) K) :
    IsIso ((derivedCompletionUnit A a).app K) := by
  obtain ⟨hc, h⟩ := derivedCompletion_isReflection A a
  obtain ⟨v, hv⟩ := (h K K hK).surjective (𝟙 K)
  refine ⟨v, hv, (h K _ (hc K)).injective ?_⟩
  dsimp only at hv ⊢
  erw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

end FiniteResolution

section Proper

variable (d : PeriodData N p) {Y : Scheme.{0}} (g : Y ⟶ Base(N))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the extended
site complex is ordinary extension of the integral cohomology module. -/
def extendDWH (hg : Smooth g) (i : ℤ) :
    Hmod i (extendDW d (siteD g hg)) ≅
      (ModuleCat.extendScalars d.dw).obj (ModuleCat.of D(N) (cohomologyD g hg i)) :=
  (extendDWHomologyIso d i).app (siteD g hg) ≪≫
    (ModuleCat.extendScalars d.dw).mapIso (siteDH g hg i)

private theorem complete_ring :
    IsAdicComplete (Ideal.span {(p.val : d.W), d.ξ}) d.W := by
  let := d.nonunit
  let := d.adic
  exact period_isAdicComplete p.val ℂ_[p.val] d.ε d.hε

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, after (I.3.5.3.5).
For a smooth proper scheme the period extension is already derived complete.
Resolve the individual finite cohomology modules over the noetherian Taylor
base and use flatness to compute their scalar extensions. -/
theorem alreadyComplete (hg : Smooth g) (hp : IsProper g) :
    IsIso (completionUnit d (extendDW d (siteD g hg))) := by
  apply completionUnit_isIso ![(p.val : d.W), d.ξ]
  rw [Matrix.range_cons_cons_empty, isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  have := complete_ring d
  exact (finite_extend_complete d.dw (DtoW_flat d) (Ideal.span {(p.val : d.W), d.ξ})
    (ModuleCat.of D(N) (cohomologyD g hg i)) (finite_cohomologyD g hg i hp)).of_iso
      (extendDWH d g hg i).symm

end Proper

section Pullback

variable (d : PeriodData N p) {X Y Z : Over Base(N)}

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Pullback on the extension
to the period ring, before completion or inversion of `μ`. -/
@[expose] def extendDWPullback (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    extendDW d (siteD Y.hom t) ⟶ extendDW d (siteD X.hom s) :=
  (extendDWFunctor d).map (siteDPullback s t f)

/-- The period extension preserves the identity pullback. -/
theorem extendDWPullback_id (s : Smooth X.hom) :
    extendDWPullback d s s (𝟙 X) = 𝟙 _ := by
  rw [extendDWPullback, siteDPullback_id]
  exact (extendDWFunctor d).map_id _

/-- Pullback on the period extension is contravariantly functorial. -/
theorem extendDWPullback_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    extendDWPullback d s v (f ≫ g) = extendDWPullback d t v g ≫ extendDWPullback d s t f := by
  rw [extendDWPullback, siteDPullback_comp s t v]
  exact (extendDWFunctor d).map_comp _ _

/-- The unit of derived scalar extension intertwines the site pullback over
`D` and the restricted pullback over `A_inf`. -/
theorem extendDWUnit_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    let T := totalDerivedExtensionScalars.{0,0,0} d.dw
    siteDPullback s t f ≫ T.adjunction.unit.app (siteD X.hom s) =
      T.adjunction.unit.app (siteD Y.hom t) ≫
        (ModuleCat.restrictScalars d.dw).mapDerivedCategory.map (extendDWPullback d s t f) :=
  (totalDerivedExtensionScalars.{0,0,0} d.dw).adjunction.unit.naturality (siteDPullback s t f)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, equation (I.3.5.3.6).
Before inverting `μ`, the period pullback on cohomology is the scalar
extension of the integral `qPullback`. -/
theorem extendDWH_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} d.W) i).map (extendDWPullback d s t f) ≫
        (extendDWH d X.hom s i).hom =
      (extendDWH d Y.hom t i).hom ≫
        (ModuleCat.extendScalars d.dw).map (ModuleCat.ofHom (qPullback s t i f)) := by
  let e := extendDWHomologyIso d i
  let F := ModuleCat.extendScalars.{0,0,0} d.dw
  have h := e.hom.naturality (siteDPullback s t f)
  dsimp only [Functor.comp_map] at h
  dsimp only [extendDWH, Iso.trans_hom, Functor.mapIso_hom, extendDWPullback]
  erw [← Category.assoc, h, Category.assoc, ← F.map_comp, siteDH_naturality s t i f,
    F.map_comp, Category.assoc]

/-- Pullback after derived `(p,ξ)`-completion. -/
@[expose] def completedDWPullback (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    completedDW d (siteD Y.hom t) ⟶ completedDW d (siteD X.hom s) :=
  (completeW d).map (extendDWPullback d s t f)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The square comparing the
two pullbacks commutes for all smooth schemes. For proper schemes both
completion units are isomorphisms by `alreadyComplete`. -/
theorem completionUnit_siteDPullback (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    extendDWPullback d s t f ≫ completionUnit d (extendDW d (siteD X.hom s)) =
      completionUnit d (extendDW d (siteD Y.hom t)) ≫ completedDWPullback d s t f :=
  completionUnit_naturality d _

end Pullback

end Masullo.Complete.BettiLattices
