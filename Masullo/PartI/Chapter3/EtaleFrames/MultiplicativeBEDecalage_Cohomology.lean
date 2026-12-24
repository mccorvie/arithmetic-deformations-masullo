module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Maps
import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Cohomology_Imports

/-!
# Cohomology of the pair model and comparison with the free resolution
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex Masullo.ADI.Scholze

section Cohomology
universe u
variable {R : Type u} [CommRing R] (μ : R)
  (K : CochainComplex (ModuleCat.{u} R) ℤ)
local notation "E" => etaObj μ K

private theorem class_zero (i : ℤ) (z : K.cycles (i+1)) :
    (K.homologyπ (i+1)).hom z = 0 ↔
      ∃ w : K.X i, (K.d i (i+1)).hom w = (K.iCycles (i+1)).hom z := by
  have h := (K.sc (i+1)).moduleCat_pOpcycles_eq_zero_iff ((K.iCycles (i+1)).hom z)
  change (K.pOpcycles (i+1)).hom ((K.iCycles (i+1)).hom z) = 0 ↔
    ∃ n : K.X ((ComplexShape.up ℤ).prev (i+1)),
      (K.d ((ComplexShape.up ℤ).prev (i+1)) (i+1)).hom n = _ at h
  rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)] at h
  have key : (K.homologyι (i+1)).hom ((K.homologyπ (i+1)).hom z) =
      (K.pOpcycles (i+1)).hom ((K.iCycles (i+1)).hom z) :=
    ConcreteCategory.congr_hom (K.homology_π_ι (i+1)) z
  rw [← h, ← key]
  have hi := (ModuleCat.mono_iff_injective (K.homologyι (i+1))).mp inferInstance
  exact ⟨fun e ↦ by rw [e, map_zero], fun e ↦ hi (e.trans (map_zero _).symm)⟩

private def pair (i : ℤ) : K.cycles i ⟶ (E).X i :=
  ModuleCat.ofHom
    { toFun := fun z ↦ ⟨((K.iCycles i).hom z, 0),
        (ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) z).trans (smul_zero _).symm, map_zero _⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (add_zero _).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (smul_zero _).symm) }

private theorem pair_d (i : ℤ) : pair μ K i ≫ (E).d i (i+1) = 0 := by
  rw [etaObj_d]
  rfl

private def pairCycles (i : ℤ) : K.cycles i ⟶ (E).cycles i :=
  (E).liftCycles (pair μ K i) (i+1) (by simp) (pair_d μ K i)

private theorem pair_i (i : ℤ) (z : K.cycles i) :
    ((E).iCycles i).hom ((pairCycles μ K i).hom z) = (pair μ K i).hom z :=
  ConcreteCategory.congr_hom ((E).liftCycles_i (pair μ K i) (i+1) (by simp) (pair_d μ K i)) z

private theorem diff_apply (i : ℤ) (x : etaTerm μ K i) :
    ((E).d i (i+1)).hom x = etaDiff μ K i x := ConcreteCategory.congr_hom (etaObj_d μ K i) x

private theorem pair_surj (i : ℤ) : Function.Surjective (pairCycles μ K i).hom := by
  intro z
  let x : etaTerm μ K i := ((E).iCycles i).hom z
  have hx : x.val.2 = 0 := congrArg (fun y : etaTerm μ K (i+1) ↦ y.val.1)
    ((diff_apply μ K i x).symm.trans (ConcreteCategory.congr_hom ((E).iCycles_d i (i+1)) z))
  have hd : (K.d i (i+1)).hom x.val.1 = 0 := by rw [x.property.1, hx, smul_zero]
  refine ⟨K.cyclesMk x.val.1 (i+1) (by simp) hd,
    (ModuleCat.mono_iff_injective ((E).iCycles i)).mp inferInstance ?_⟩
  rw [pair_i]
  exact Subtype.ext (Prod.ext (K.i_cyclesMk _ _ _ _) hx.symm)

private theorem pair_zero (i : ℤ) (z : K.cycles i) :
    ((E).homologyπ i).hom ((pairCycles μ K i).hom z) = 0 ↔
      μ • (K.homologyπ i).hom z = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  rw [← map_smul, class_zero, class_zero, pair_i, map_smul]
  constructor
  · rintro ⟨(x : etaTerm μ K j), hx⟩
    have he : x.val.2 = (K.iCycles (j+1)).hom z :=
      congrArg (fun w : etaTerm μ K (j+1) ↦ w.val.1) ((diff_apply μ K j x).symm.trans hx)
    exact ⟨x.val.1, x.property.1.trans (congrArg (μ • ·) he)⟩
  · rintro ⟨w,hw⟩
    exact ⟨⟨(w,(K.iCycles (j+1)).hom z), hw,
      ConcreteCategory.congr_hom (K.iCycles_d (j+1) (j+1+1)) z⟩, diff_apply μ K j _⟩

private theorem ker_le (i : ℤ) : LinearMap.ker (K.homologyπ i).hom ≤
    LinearMap.ker (((E).homologyπ i).hom.comp (pairCycles μ K i).hom) := by
  intro z hz
  apply (pair_zero μ K i z).mpr
  rw [LinearMap.mem_ker.mp hz, smul_zero]

/-- A class represented by x goes to the class represented by (x,0). -/
def onCohomology (i : ℤ) : K.homology i →ₗ[R] (E).homology i :=
  LinearMap.liftOfSurjective ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance)
    ⟨_, ker_le μ K i⟩

private theorem on_class (i : ℤ) (z : K.cycles i) :
    onCohomology μ K i ((K.homologyπ i).hom z) =
      ((E).homologyπ i).hom ((pairCycles μ K i).hom z) :=
  LinearMap.equivOfSurjective_apply _ _

theorem onCohomology_surjective (i : ℤ) : Function.Surjective (onCohomology μ K i) := by
  intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((E).homologyπ i)).mp inferInstance x
  obtain ⟨y,rfl⟩ := pair_surj μ K i z
  exact ⟨_, on_class μ K i y⟩

theorem onCohomology_zero_iff (i : ℤ) (x : K.homology i) :
    onCohomology μ K i x = 0 ↔ μ • x = 0 := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance x
  rw [on_class, pair_zero]

/-- Paper: BMS Lemma 6.4. In the divided coordinates the cohomology of η
is the quotient by the subgroup killed by μ. -/
def cohomologyEquiv (i : ℤ) :
    (K.homology i ⧸ LinearMap.ker (μ • (LinearMap.id : K.homology i →ₗ[R] K.homology i))) ≃ₗ[R]
      (E).homology i := by
  have he : LinearMap.ker (onCohomology μ K i) =
      LinearMap.ker (μ • (LinearMap.id : K.homology i →ₗ[R] K.homology i)) :=
    Submodule.ext fun x ↦ onCohomology_zero_iff μ K i x
  rw [← he]
  exact (onCohomology μ K i).quotKerEquivOfSurjective (onCohomology_surjective μ K i)

variable {K} {L : CochainComplex (ModuleCat.{u} R) ℤ}

private theorem pair_natural (f : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    (cyclesMap ((etaComplex μ).map f) i).hom ((pairCycles μ K i).hom z) =
      (pairCycles μ L i).hom ((cyclesMap f i).hom z) := by
  apply (ModuleCat.mono_iff_injective ((etaObj μ L).iCycles i)).mp inferInstance
  refine (ConcreteCategory.congr_hom (cyclesMap_i ((etaComplex μ).map f) i)
    ((pairCycles μ K i).hom z)).trans ?_
  change (((etaComplex μ).map f).f i).hom
    (((etaObj μ K).iCycles i).hom ((pairCycles μ K i).hom z)) = _
  rw [pair_i, pair_i]
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (cyclesMap_i f i) z).symm
    (map_zero (f.f (i+1)).hom))

theorem onCohomology_natural (f : K ⟶ L) (i : ℤ) (x : K.homology i) :
    (homologyMap ((etaComplex μ).map f) i).hom (onCohomology μ K i x) =
      onCohomology μ L i ((homologyMap f i).hom x) := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance x
  have hf : (homologyMap f i).hom ((K.homologyπ i).hom z) =
      (L.homologyπ i).hom ((cyclesMap f i).hom z) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f i) z
  rw [hf, on_class, on_class, ← pair_natural]
  exact ConcreteCategory.congr_hom (homologyπ_naturality ((etaComplex μ).map f) i) _

/-- The cohomology quotient preserves isomorphisms. This proof also works
when μ is a zero divisor because the divided differential is recorded. -/
theorem eta_quasiIso (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((etaComplex μ).map f) := by
  rw [quasiIso_iff] at hf ⊢
  intro i
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp
    ((quasiIsoAt_iff_isIso_homologyMap f i).mp (hf i))
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (homologyMap ((etaComplex μ).map f) i).hom).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := onCohomology_surjective μ K i x
    erw [onCohomology_natural, onCohomology_zero_iff, ← map_smul] at hx
    apply (onCohomology_zero_iff μ K i z).mpr
    exact hb.1 (hx.trans (map_zero (homologyMap f i).hom).symm)
  · intro y
    obtain ⟨z,rfl⟩ := onCohomology_surjective μ L i y
    obtain ⟨w,hw⟩ := hb.2 z
    exact ⟨_, (onCohomology_natural μ f i w).trans (congrArg (onCohomology μ L i) hw)⟩

/-- Comparison induced by the augmentation of the free resolution. -/
@[expose] def comparison : leta μ ⟶ etaComplex μ :=
  Functor.whiskerRight freeCounit (etaComplex μ)

theorem comparison_quasiIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso ((comparison μ).app M) :=
  eta_quasiIso μ _ (freeCounit_quasiIso M)

end Cohomology

section Derived
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory

variable {R : CommRingCat.{0}} {μ : R} {A B : BEAlgebra R}

theorem etaHom_quasiIso (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B)
    (hf : BEQuasiIso R f) : BEQuasiIso R (etaHom h k f) :=
  eta_quasiIso μ f.map hf

/-- Natural presentation on the regular subcategory, after forgetting
operations and inverting quasi-isomorphisms. -/
def presentation (μ : R) :
    ((regularObjects μ).ι ⋙ BEAlgebra.forget R ⋙ leta μ) ⋙ Q ≅
      (etaFunctor μ ⋙ BEAlgebra.forget R) ⋙ Q := by
  let t := Functor.whiskerRight
    (Functor.whiskerLeft ((regularObjects μ).ι ⋙ BEAlgebra.forget R) (comparison μ)) Q
  have : ∀ X, IsIso (t.app X) := fun X ↦
    (isIso_Q_map_iff_quasiIso _ _).mpr (comparison_quasiIso μ X.obj.X)
  have := NatIso.isIso_of_isIso_app t
  let e := asIso t
  exact e

/-- Paper: Complete §I.3.1.3 and Definition A.7.6.11, p. 595. For regular μ
the free resolution supplies a torsion-free witness for the strict model. -/
theorem etaBE_isLEta (hμ : IsSMulRegular R μ) (h : Regular μ A) :
    Masullo.ADII.Hab.IsLEta μ (Q.obj A.X) (Q.obj (etaBE μ A h).X) := by
  obtain ⟨hc,M,hM,e,⟨i⟩⟩ := leta_isLEta hμ A.X
  have : IsIso (Q.map ((comparison μ).app A.X)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (comparison_quasiIso μ A.X)
  let j := asIso (Q.map ((comparison μ).app A.X))
  exact ⟨hc,M,hM,e,⟨i ≪≫ j⟩⟩

end Derived
end Masullo.Complete.EInfinity.BEDecalage
