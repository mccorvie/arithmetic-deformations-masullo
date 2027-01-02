module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Zero
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Summands

/-!
# The splitting criterion for a perfect complex over a complete ring
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

open FiniteRoof (mate unit_mate)
variable (I : Ideal R)
local notation "q" => Ideal.Quotient.mk I

open StacksDraft.Perfect (IsPerfect)
open HomologicalComplex

private theorem project_map {P Z : CochainComplex (ModuleCat.{u} R) ℤ} (u : Z ⟶ P) (i : ℤ) :
    project i Z ≫ H(R,i).map (Q.map u) = cyclesMap u i ≫ project i P := by
  have hn : homologyMap u i ≫ (homologyFunctorFactors _ i).inv.app P =
      (homologyFunctorFactors _ i).inv.app Z ≫ H(R,i).map (Q.map u) :=
    (homologyFunctorFactors _ i).inv.naturality u
  rw [project, project, Category.assoc, ← hn, homologyπ_naturality_assoc]

private theorem lift_cycles {P Z : CochainComplex (ModuleCat.{u} R) ℤ}
    (hd : ∀ i j, Z.d i j = 0) (c : ∀ i, Z.X i ⟶ P.cycles i) :
    ∃ u : Z ⟶ P, ∀ i, H(R,i).map (Q.map u) = (term i Z hd).hom ≫ c i ≫ project i P := by
  let u : Z ⟶ P := { f := fun i ↦ c i ≫ P.iCycles i
                     comm' := fun i j _ ↦ by
                       rw [Category.assoc, iCycles_d, comp_zero, hd, zero_comp] }
  refine ⟨u, fun i ↦ (cancel_epi (project i Z)).mp ?_⟩
  have h : cyclesMap u i = Z.iCycles i ≫ c i := by
    apply (cancel_mono (P.iCycles i)).mp
    rw [cyclesMap_i, Category.assoc]
  rw [project_map, h, ← Category.assoc (project i Z), project_term, Category.assoc]

private theorem lift_map (Z : CochainComplex (ModuleCat.{u} R) ℤ) [∀ i, Projective (Z.X i)]
    (hd : ∀ i j, Z.d i j = 0) {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K)
    {V : DerivedCategory (ModuleCat.{u} (R ⧸ I))} (a : K ⟶ res(q).obj V)
    (hs : ∀ i, Function.Surjective (change q i a))
    (he : ∀ i, Nonempty (E(q).obj (Z.X i) ≅ H(R ⧸ I,i).obj V)) :
    ∃ v : Q.obj Z ⟶ K, ∀ i, IsIso (comparison q i (v ≫ a)) := by
  obtain ⟨P, _, _, _, _, _, _, ⟨e⟩⟩ := hK
  let j := fun i ↦ Classical.choice (he i)
  let t := fun i ↦ (adj(q).homEquiv _ _) (j i).hom
  let b := fun i ↦ project i P ≫ H(R,i).map e.inv ≫ change q i a
  have hb (i : ℤ) : Epi (b i) := by
    have : Epi (change q i a) := (ModuleCat.epi_iff_surjective _).mpr (hs i)
    unfold b
    infer_instance
  let c := fun i ↦ Projective.factorThru (t i) (b i)
  obtain ⟨u, hu⟩ := lift_cycles hd c
  refine ⟨Q.map u ≫ e.inv, fun i ↦ ?_⟩
  have h : change q i ((Q.map u ≫ e.inv) ≫ a) = (term i Z hd).hom ≫ t i := by
    simp only [change, Functor.map_comp, hu, Category.assoc]
    exact congrArg ((term i Z hd).hom ≫ ·) (Projective.factorThru_comp (t i) (b i))
  rw [comparison, h, mate, Adjunction.homEquiv_naturality_left_symm]
  unfold t
  rw [Equiv.symm_apply_apply]
  infer_instance

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Split a perfect complex by
lifting the projective special-fibre cohomology and representatives of its classes. -/
theorem split_of_surjective [IsAdicComplete I R]
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K)
    {V : DerivedCategory (ModuleCat.{u} (R ⧸ I))} (a : K ⟶ res(q).obj V)
    (ha : PerfectTower.IsBaseChange q a)
    (h : ∀ i, Module.Finite (R ⧸ I) (H(R ⧸ I,i).obj V) ∧
      Module.Projective (R ⧸ I) (H(R ⧸ I,i).obj V))
    (hs : ∀ i, Function.Surjective (change q i a)) : Split K := by
  obtain ⟨Z, l, m, hl, hm, hf, hp, hd, he⟩ := summands I V (ha.isPerfect hK) h
  have hZ : IsPerfect (Q.obj Z) := ⟨Z, l, m, hl, hm, hf, fun _ ↦ inferInstance, ⟨Iso.refl _⟩⟩
  obtain ⟨v, hv⟩ := lift_map I Z hd hK a hs he
  have : IsIso v := isIso_of_isBaseChange (π := q) Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker, Ideal.jacobson_bot]; exact IsAdicComplete.le_jacobson I)
    hZ hK v ha ((zero_test q Z hd m _).mpr hv)
  exact ⟨Z, m, hm, hf, hp, hd, ⟨asIso v⟩⟩

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
