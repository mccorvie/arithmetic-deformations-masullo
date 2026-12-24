module

public import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Masullo.PartIV.Chapter2.FixedVectorRank_Line_Imports

/-! The free line and the unit cycle in the point test for Complete IV.2.5.3, pp. 425–427. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas.FixedVectorLine
open CategoryTheory Limits Pretriangulated CountableMilnorTower CochainComplex
open DerivedCategory (Q)
open Masullo.ADII.Scholze Masullo.ADIII
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
variable {R : Type} [CommRing R]

local notation "K₀" => Functor.obj (DerivedCategory.singleFunctor _ 0) (ModuleCat.of R R)

/-- The free line in degree zero has finite cohomology in every degree. -/
theorem finite_line (a : ℤ) : Module.Finite R (coh (A := R) K₀ a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have : Subsingleton (coh (A := R) K₀ a) :=
      ModuleCat.isZero_iff_subsingleton.mp (DerivedCategory.isZero_of_isGE K₀ 0 _ ha)
    infer_instance
  · let e : coh (A := R) K₀ 0 ≃ₗ[R] R :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (ModuleCat.of R R)).toLinearEquiv
    exact Module.Finite.equiv e.symm
  · have : Subsingleton (coh (A := R) K₀ a) :=
      ModuleCat.isZero_iff_subsingleton.mp (DerivedCategory.isZero_of_isLE K₀ 0 _ ha)
    infer_instance

/-- The truncation used for the tail at i = 0 vanishes on the free line. -/
theorem trunc_line :
    IsZero (((DerivedCategory.TStructure.t (C := ModuleCat.{0} R)).truncGE 3).obj K₀) := by
  let t := DerivedCategory.TStructure.t (C := ModuleCat.{0} R)
  have : t.IsLE K₀ 0 := inferInstanceAs (DerivedCategory.IsLE K₀ 0)
  have := t.isLE_of_le K₀ 0 2
  exact t.isZero_truncGE_obj_of_isLE 2 3 rfl K₀

/-- Scalar extension of the degree-zero line is nonzero over any nonzero target. -/
theorem nontrivial_line {B : Type} [CommRing B] [Nontrivial B] (f : R →+* B) :
    Nontrivial (PullbackModule f (coh K₀ 0)) := by
  let e := ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app
    (ModuleCat.of R R)).toLinearEquiv
  exact ((PullbackModule.mapEquiv f e).trans (PullbackModule.selfEquiv f)).symm.injective.nontrivial

private theorem zero_milnor {X : ℕ → CochainComplex (ModuleCat.{0} R) ℤ}
    (d : ∀ n, X (n+1) ⟶ X n) (h : ∀ n, IsZero (Q.obj (X n))) :
    ∀ D : (∏ᶜ X) ⟶ ∏ᶜ X, (∀ n, D ≫ Pi.π X n = Pi.π X n - Pi.π X (n+1) ≫ d n) →
      IsZero (Q.obj (mappingCocone D)) := by
  intro D hD
  have he : D = oneMinusShift (Functor.ofOpSequence d) := by
    apply Pi.hom_ext
    intro n
    exact (hD n).trans (by
      simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
        (oneMinusShift_π (Functor.ofOpSequence d) n).symm)
  rw [he]
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (Functor.ofOpSequence d)
  have hp : IsZero (∏ᶜ fun n => Q.obj (X n)) := by
    rw [IsZero.iff_id_eq_zero]
    apply Pi.hom_ext
    intro n
    exact (h n).eq_of_tgt _ _
  exact Triangle.isZero₁_of_isZero₂₃ _ hδ hp hp

private theorem zero_stage (t : R) {K : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : IsZero (Q.obj K)) (n : ℕ) : IsZero (Q.obj (derivedElemStage t K n)) :=
  Triangle.isZero₃_of_isZero₁₂ _ (DerivedCategory.mappingCone_triangle_distinguished
    (t ^ (n+1) • 𝟙 K)) h h

/-- The inner and outer Milnor fibres of (IV.2.5.3.6) both preserve acyclicity. -/
theorem zero_tail (p t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (h : IsZero (Q.obj K)) :
    let r := algebraMap R (Localization.Away t)
    let L := (ModuleCat.extendScalars r ⋙ ModuleCat.restrictScalars r).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let Y (n : ℕ) := L.obj (derivedElemCompletion t (derivedElemStage p K n))
    let d (n : ℕ) : Y (n+1) ⟶ Y n :=
      L.map (derivedElemCompletionMapF t (derivedElemStep p K n))
    IsZero (Q.obj (mappingCocone (Pi.lift fun n => Pi.π Y n - Pi.π Y (n+1) ≫ d n))) := by
  intro r L Y d
  refine zero_milnor d ?_ _ (fun n => Pi.lift_comp_π _ n)
  intro n
  have hc : IsZero (Q.obj (derivedElemCompletion t (derivedElemStage p K n))) :=
    zero_milnor (derivedElemStep t _) (zero_stage t (zero_stage p h n)) _
      (derivedElemOneMinusShift_π t _)
  let F := ModuleCat.extendScalars r ⋙ ModuleCat.restrictScalars r
  have hr : r.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hr
  exact (F.mapDerivedCategory.map_isZero hc).of_iso (F.mapDerivedCategoryFactors.app _).symm

open RelativeTotal in
private theorem one_closed (X : SimplexCategory ⥤ CommAlgCat.{0} R) :
    let M := (RelativeAlgebra.modules R).obj X
    let u : term M 0 := ⟨(1 : X.obj ⦋0⦌), Submodule.mem_top⟩
    (normalized M).d 0 1 u = 0 := by
  intro M u
  rw [normalized_d M 0]
  apply Subtype.ext
  refine (step_val M 0 u).trans ?_
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul]
  change (X.map _).hom (1 : X.obj ⦋0⦌) + -(X.map _).hom (1 : X.obj ⦋0⦌) = 0
  rw [map_one, map_one]
  exact add_neg_cancel (1 : X.obj ⦋1⦌)

/-- The unit of a cosimplicial algebra determines a normalized degree-zero cycle. -/
theorem unit_cycle (X : SimplexCategory ⥤ CommAlgCat.{0} R) :
    let K := prismCochains X
    let M := (RelativeAlgebra.modules R).obj X
    let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
      ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
    ∃ z : K.cycles 0, ((RelativeTotal.inclusion R).app M).f 0 (e.hom (K.iCycles 0 z)) =
      (1 : X.obj ⦋0⦌) := by
  intro K M e
  let u : ((RelativeAlgebra.cochains R).obj X).X 0 :=
    (⟨(1 : X.obj ⦋0⦌), Submodule.mem_top⟩ : RelativeTotal.term M 0)
  let k : ModuleCat.of R R ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (e.inv u))
  have hk : k ≫ K.d 0 1 = 0 := by
    have hd : K.d 0 1 (e.inv u) = 0 := by
      rw [show K.d 0 1 = _ from HomologicalComplex.extend_d_eq
        ((RelativeAlgebra.cochains R).obj X) ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f 0) (ComplexShape.embeddingUpNat_f 1)]
      erw [ModuleCat.comp_apply, ModuleCat.hom_inv_apply, ModuleCat.comp_apply, one_closed X, map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (K.d 0 1).hom (b • e.inv u) = 0
    erw [map_smul, hd, smul_zero]
  refine ⟨K.liftCycles k 1 (by simp) hk (1 : R), ?_⟩
  rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
  have h1 : k (1 : R) = e.inv u := one_smul R _
  erw [h1, ModuleCat.hom_inv_apply]
  exact RelativeTotal.inclusion_val M 0 u

section
open NumberField IsDedekindDomain
local notation "bc" => derivedBaseChangeFunctor

private theorem change_natural {A B : Type} [CommRing A] [CommRing B]
    {f g : A →+* B} (h : f = g) {X Y : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ Y)
    {Z : DerivedCategory (ModuleCat.{0} B)} (z : (bc g).obj Y ⟶ Z) :
    (bc f).map u ≫ eqToHom (congrArg (fun a => (bc a).obj Y) h) ≫ z =
      eqToHom (congrArg (fun a => (bc a).obj X) h) ≫ (bc g).map u ≫ z := by
  subst g
  simp only [eqToHom_refl, Category.id_comp]

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {x : PlaceIndex F H} {X : ObjectProperty.FullSubcategory (smoothBSchemes H)}
local notation "S" => PowerSeries (𝓞 H)

/-- Transport the two comparison maps along an isomorphism of local completions. -/
theorem transport_comparison {M N : DerivedCategory (ModuleCat.{0} S)}
    (L : PrismaticComparison G X x M)
    (e : localCompletion (g := g) x N ≅ localCompletion (g := g) x M) :
    Nonempty (PrismaticComparison G X x N) := by
  let o := PowerSeries.constantCoeff (R := x.w.adicCompletionIntegers H)
  let φ := G.localFrobenius (canonicalLocalGround g x.liesOver)
  let σ := (o.comp φ).comp PowerSeries.C
  let J : LocalComparison G x N := ⟨L.prism, e ≪≫ L.compare, L.linearization⟩
  have hJ : J.linear G = (bc φ).map e.hom ≫ L.toLocalComparison.linear G ≫ e.inv := by
    simp only [LocalComparison.linear, J, Iso.trans_hom, Iso.trans_inv, Functor.map_comp,
      Category.assoc, φ]
  refine ⟨⟨J, L.resolution, L.total, L.chainAction, L.induces, L.origin, L.origin_scalars,
    (bc o).mapIso e ≪≫ L.crystallineComparison, ?_, ?_⟩⟩
  · change (bc o).map ((e.hom ≫ L.compare.hom) ≫ L.total.hom) ≫ _ =
      (bc o).map e.hom ≫ L.crystallineComparison.hom
    rw [Category.assoc, Functor.map_comp, Category.assoc, L.compare_mod_h]
  · have h := L.frob_mod_h
    dsimp only [Iso.trans_hom, Functor.mapIso_hom] at h ⊢
    rw [hJ, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← (bc o).map_comp_assoc e.inv e.hom, e.inv_hom_id, (bc o).map_id, Category.id_comp, h]
    have h₁ := (baseChangeComp φ o).hom.naturality_assoc e.hom
      (Z := DerivedCategory.Q.obj (prismCochains L.origin.rings))
    have h₂ := (baseChangeComp o σ).inv.naturality_assoc e.hom
      (Z := DerivedCategory.Q.obj (prismCochains L.origin.rings))
    simp only [Functor.comp_map] at h₁ h₂
    rw [h₁, change_natural L.origin_scalars, h₂, (bc σ).map_comp, Category.assoc]

end

end Masullo.PartIV.Shtukas.FixedVectorLine
