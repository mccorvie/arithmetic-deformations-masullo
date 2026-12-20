module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Cotangent
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Tangent_Imports

/-! Complete Lemma II.3.1.2.1, p. 174. Apply the calculation of the additive
tangent nerve in Part I to an alternating complex in polynomial coordinates. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open ADII.Hab ADII.Hab.TangentNerve ADII.Scholze.RelativeTotal
open scoped Simplicial

section
variable {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℕ)

private theorem cycle_iff (i : ℕ) (x : K.X i) :
    K.d i (i+1) x = 0 ↔ ∃ z, K.iCycles i z = x := by
  let sc := ShortComplex.mk _ _ (K.iCycles_d i (i+1))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (sc.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1) (CochainComplex.next _ _))) x

private theorem boundary_iff (i j : ℕ) (h : (ComplexShape.up ℕ).prev i = j)
    (x : K.cycles i) : K.homologyπ i x = 0 ↔ ∃ z, K.d j i z = K.iCycles i x := by
  let sc := ShortComplex.mk _ _ (K.d_pOpcycles j i)
  have ex : Function.Exact (K.d j i).hom (K.pOpcycles i).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (sc.exact_of_g_is_cokernel (K.opcyclesIsCokernel j i h))
  have hi := (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
  refine Iff.trans ?_ (ex (K.iCycles i x))
  rw [← hi.eq_iff, map_zero]
  exact (congrArg (· = 0) (ConcreteCategory.congr_hom (K.homology_π_ι i) x)).to_iff

private theorem boundary_zero (x : K.cycles 0) : K.homologyπ 0 x = 0 ↔ x = 0 := by
  rw [boundary_iff K 0 0 (by simp)]
  have hd : K.d 0 0 = 0 := K.shape _ _ (by decide)
  rw [hd]
  constructor
  · rintro ⟨z, hz⟩
    apply (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
    exact hz.symm.trans (map_zero _).symm
  · rintro rfl
    exact ⟨0, (map_zero _).trans (map_zero _).symm⟩

end
section
variable {n : ℕ}
private theorem normalization_test {k U M : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M]
    [Module.Finite k M] [Module.Projective k M] {i : U →ₗ[k] M}
    (p : M →ₗ[k] U) (hp : p.comp i = LinearMap.id)
    (w : SymmetricAlgebra k (Module.Dual k ((Fin (n+2) → M) ⧸ diagonal i (n+1)))) :
    TangentNerve.Normalized i (n+1) w ↔
      ∀ j : Fin (n+1), reindex i j.predAbove w = 0 := by
  constructor
  · intro hw j
    let := TangentNerve.projective_quotient p hp n
    apply TangentNerve.value_ext
    intro z
    obtain ⟨y, rfl⟩ := (diagonal i n).mkQ_surjective z
    rw [TangentNerve.value_reindex, TangentNerve.select_mk, map_zero]
    exact hw _ j (by rw [Function.comp_apply, Function.comp_apply,
      Fin.predAbove_succ_self, Fin.predAbove_castSucc_self])
  · intro hw y j hj
    have he : (y ∘ j.castSucc.succAbove) ∘ j.predAbove = y := by
      funext a
      by_cases h : a = j.castSucc
      · subst a
        rw [Function.comp_apply, Function.comp_apply, Fin.predAbove_castSucc_self,
          Fin.succAbove_castSucc_self, hj]
      · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_predAbove h]
    have hv := congrArg (value ((diagonal i n).mkQ (y ∘ j.castSucc.succAbove))) (hw j)
    rw [TangentNerve.value_reindex, TangentNerve.select_mk, he, map_zero] at hv
    exact hv

end

variable {R B M : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] {d : ℕ}

local notation "Funcs[" v "," i "]" =>
  SymmetricAlgebra B (Module.Dual B ((Fin ((i)+1) → Fin d → B) ⧸ diagonal (tangent B v) i))

/-- A cosimplicial chart expressed as polynomial functions on tuples of
ambient vectors modulo the diagonal tangent action. -/
structure TangentChart (Z : CosimplicialObject (ModuleCat.{0} R)) (v : Fin d → M) where
  coord : ∀ i, Z.obj ⦋i⦌ ≃ₗ[R] Funcs[v,i]
  naturality : ∀ {i j : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (x : Z.obj ⦋i⦌),
    coord j (Z.map f x) = reindex (tangent B v) f.toOrderHom (coord i x)

namespace TangentChart

variable {Z : CosimplicialObject (ModuleCat.{0} R)} {v : Fin d → M}
variable (C :
    TangentChart (B := B) Z v)
local notation "K" => normalized Z
local notation "T" => tangent B v

private theorem differential (i : ℕ) (x : term Z i) :
    C.coord (i+1) (step Z i x).val = coboundary (T) i (C.coord i x.val) := by
  rw [step_val, map_sum, coboundary, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  have e := C.naturality (SimplexCategory.δ j) x.val
  rw [← Int.cast_smul_eq_zsmul B, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg (((-1 : B)^j.val) • ·) e

variable [Algebra ℚ B] [Module.Finite B M] [Module.Projective B M]

private theorem mem_normalized (hv : Submodule.span B (Set.range v) = ⊤)
    (i : ℕ) (x : Z.obj ⦋i⦌) : Normalized (T) i (C.coord i x) ↔ x ∈ term Z i := by
  cases i with
  | zero => exact ⟨fun _ => Submodule.mem_top, fun _ _ j => Fin.elim0 j⟩
  | succ i =>
    obtain ⟨p, hp⟩ := tangent_split hv
    rw [normalization_test p hp, mem_term]
    apply forall_congr'
    intro j
    have e : C.coord i (Z.σ j x) = reindex (T) j.predAbove (C.coord (i+1) x) :=
      C.naturality (SimplexCategory.σ j) x
    rw [← e, map_eq_zero_iff _ (C.coord i).injective]

private def evalCycle (i : ℕ) : (K).cycles i →ₗ[R] Funcs[v,i] :=
  (C.coord i).toLinearMap.comp ((term Z i).subtype.comp ((K).iCycles i).hom)

private theorem step_d (i : ℕ) (x : (K).X i) :
    ((K).d i (i+1) x : term Z (i+1)) = step Z i x := by rw [normalized_d]; rfl

private theorem evalCycle_mem (hv : Submodule.span B (Set.range v) = ⊤)
    (i : ℕ) (x : (K).cycles i) : C.evalCycle i x ∈ functionCycles (T) i := by
  let z : term Z i := (K).iCycles i x
  refine mem_functionCycles.mpr ⟨(C.mem_normalized hv i z).mpr z.property, ?_⟩
  have he : step Z i z = 0 := (step_d i z).symm.trans
    (ConcreteCategory.congr_hom ((K).iCycles_d i (i+1)) x)
  exact (C.differential i z).symm.trans (by rw [he, Submodule.coe_zero, map_zero])

private def coordinates (hv : Submodule.span B (Set.range v) = ⊤) (i : ℕ) :
    (K).cycles i →ₗ[R] functionCycles (T) i :=
  (C.evalCycle i).codRestrict ((functionCycles (T) i).restrictScalars R) (C.evalCycle_mem hv i)

private theorem coord_bijective (hv : Submodule.span B (Set.range v) = ⊤)
    (i : ℕ) : Function.Bijective (C.coordinates hv i) := by
  constructor
  · intro x y h
    apply (ModuleCat.mono_iff_injective ((K).iCycles i)).mp inferInstance
    exact Subtype.ext ((C.coord i).injective (congrArg Subtype.val h))
  · intro w
    obtain ⟨x, hx⟩ := (C.coord i).surjective w.val
    obtain ⟨hw, he⟩ := mem_functionCycles.mp w.property
    rw [← hx] at hw he
    let z : term Z i := ⟨x, (C.mem_normalized hv i _).mp hw⟩
    have hz : (K).d i (i+1) z = 0 := by
      refine (step_d i z).trans (Subtype.ext ((C.coord (i+1)).injective ?_))
      exact (C.differential i z).trans (he.trans (map_zero _).symm)
    obtain ⟨y, hy⟩ := (cycle_iff (K) i z).mp hz
    refine ⟨y, Subtype.ext ?_⟩
    exact (congrArg (fun b : term Z i => C.coord i b.val) hy).trans hx

private theorem coord_boundary (hv : Submodule.span B (Set.range v) = ⊤) (i : ℕ) (x : (K).cycles i) :
    C.coordinates hv i x ∈ functionBoundaries (T) i ↔ (K).homologyπ i x = 0 := by
  obtain ⟨p, hp⟩ := tangent_split hv
  cases i with
  | zero =>
    rw [functionBoundaries_zero p hp, Submodule.mem_bot, boundary_zero,
      map_eq_zero_iff _ (C.coord_bijective hv 0).1]
  | succ i =>
    rw [functionBoundaries_succ p hp, boundary_iff (K) (i+1) i (ComplexShape.prev_eq' _ rfl)]
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨y, rfl⟩ := (C.coord i).surjective w
      let z : term Z i := ⟨y, (C.mem_normalized hv i y).mp hw⟩
      refine ⟨z, (step_d i z).trans (Subtype.ext ((C.coord (i+1)).injective ?_))⟩
      exact (C.differential i z).trans he
    · rintro ⟨z, hz⟩
      let y : term Z i := z
      exact ⟨_, (C.mem_normalized hv i y.val).mpr y.property, (C.differential i y).symm.trans
        (congrArg (fun b : term Z (i+1) => C.coord (i+1) b.val) ((step_d i z).symm.trans hz))⟩

private theorem quotientIso {R X Y U : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup U] [Module R U]
    (f : X →ₗ[R] Y) (hf : Function.Surjective f) (g : X →ₗ[R] U) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : Y ≃ₗ[R] U, ∀ x, e (f x) = g x := by
  have hk : LinearMap.ker f = LinearMap.ker g := Submodule.ext h
  let a := f.quotKerEquivOfSurjective hf
  let b := g.quotKerEquivOfSurjective hg
  let c := Submodule.quotEquivOfEq _ _ hk
  refine ⟨a.symm.trans (c.trans b), fun x => ?_⟩
  exact congrArg (c.trans b) (a.symm_apply_apply (Submodule.Quotient.mk x))

variable [Module R M] [IsScalarTower R B M]

private theorem normalizedIso (hv : Submodule.span B (Set.range v) = ⊤) (i : ℕ) :
    ∃ e : (K).homology i ≃ₗ[R] (⋀[B]^i M), ∀ z : (K).cycles i,
      e ((K).homologyπ i z) =
        formEquiv hv i ((functionBoundaries (T) i).mkQ (C.coordinates hv i z)) := by
  let b := functionBoundaries (T) i
  let a := formEquiv hv i
  let g := (b.mkQ.restrictScalars R).comp (C.coordinates hv i)
  obtain ⟨e, he⟩ := quotientIso ((K).homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) g
    (b.mkQ_surjective.comp (C.coord_bijective hv i).2) (fun x =>
      (C.coord_boundary hv i x).symm.trans (Submodule.Quotient.mk_eq_zero b).symm)
  exact ⟨e.trans (a.restrictScalars R), fun z => congrArg a (he z)⟩

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R)

/-- The polynomial cohomology computation gives the exterior-power comparison
on alternating cochains, with the indicated action on normalized polynomials. -/
theorem alternatingIso (hv : Submodule.span B (Set.range v) = ⊤) (i : ℕ) :
    ∃ e : ModuleCat.of R (⋀[B]^i M) ≅ ((Alt).obj Z).homology i, ∀ ω (x : Z.obj ⦋i⦌),
      Represents hv i (C.coord i x) ω →
        ((Alt).obj Z).homologyι i (e.hom ω) = ((Alt).obj Z).pOpcycles i x := by
  obtain ⟨e, he⟩ := C.normalizedIso hv i
  have : QuasiIso ((inclusion R).app Z) := inclusion_quasiIso Z
  let a := isoOfQuasiIsoAt ((inclusion R).app Z) i
  refine ⟨e.symm.toModuleIso ≪≫ a, ?_⟩
  rintro _ x ⟨hx, rfl⟩
  obtain ⟨z, hz⟩ := (C.coord_bijective hv i).2 ⟨_, hx⟩
  have hv' : (((K).iCycles i z) : term Z i).val = x :=
    (C.coord i).injective (congrArg Subtype.val hz)
  rw [← hz, ← he]
  have h := ConcreteCategory.congr_hom (homologyι_naturality ((inclusion R).app Z) i)
    ((K).homologyπ i z)
  have h' := ConcreteCategory.congr_hom ((K).homology_π_ι i) z
  have eh : e.symm (e ((K).homologyπ i z)) = (K).homologyπ i z := e.symm_apply_apply _
  refine (congrArg (fun y => ((Alt).obj Z).homologyι i (a.hom y)) eh).trans (h.trans ?_)
  refine (congrArg (opcyclesMap ((inclusion R).app Z) i) h').trans ?_
  refine (ConcreteCategory.congr_hom (p_opcyclesMap ((inclusion R).app Z) i)
    ((K).iCycles i z)).trans ?_
  exact congrArg (((Alt).obj Z).pOpcycles i) ((inclusion_val Z i _).trans hv')

end TangentChart

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
