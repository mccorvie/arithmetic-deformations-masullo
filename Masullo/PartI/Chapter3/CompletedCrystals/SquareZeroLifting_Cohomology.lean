module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedStratificationNerve
import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Cohomology_Imports

/-! Elementwise consequences of the low-degree cohomology hypothesis. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

open AlgebraicTopology HomologicalComplex

namespace Step

section
variable {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L)
  {n : ℕ}
open AddCommGrpCat

private theorem unit_eval {G : AddCommGrpCat.{0}} (x : G) : asHom x (1 : ℤ) = x := by simp

private theorem prev (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.up ℕ).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i)
  | succ n => exact (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)

private theorem descent (hm : Mono (homologyMap f n))
    (x : K.X n) (hx : K.d n (n+1) x = 0) (y : L.X (n-1))
    (hy : f.f n x = L.d (n-1) n y) : ∃ b, K.d (n-1) n b = x := by
  have h := (mono_homologyMap_iff_up_to_refinements f (n-1) n (n+1)
    (prev n) (by rw [CochainComplex.next])).mp hm
  obtain ⟨A,π,hπ,b,hb⟩ := h (asHom x) (int_hom_ext _ _ (by
    rw [ConcreteCategory.comp_apply, unit_eval, hx]; rfl)) (asHom y)
    (int_hom_ext _ _ (by rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      unit_eval, unit_eval, hy]))
  obtain ⟨z,hz⟩ := (epi_iff_surjective π).mp hπ 1
  exact ⟨b z, (CategoryTheory.congr_fun hb.symm z).trans
    ((congrArg (asHom x) hz).trans (unit_eval x))⟩

private theorem ascent (he : Epi (homologyMap f n))
    (y : L.X n) (hy : L.d n (n+1) y = 0) :
    ∃ x : K.X n, K.d n (n+1) x = 0 ∧ ∃ v, y = f.f n x + L.d (n-1) n v := by
  have h := (epi_homologyMap_iff_up_to_refinements f (n-1) n (n+1)
    (prev n) (by rw [CochainComplex.next])).mp he
  obtain ⟨A,π,hπ,x,hx,v,hv⟩ := h (asHom y) (int_hom_ext _ _ (by
    rw [ConcreteCategory.comp_apply, unit_eval, hy]; rfl))
  obtain ⟨z,hz⟩ := (epi_iff_surjective π).mp hπ 1
  exact ⟨x z, CategoryTheory.congr_fun hx z, v z,
    ((unit_eval y).symm.trans (congrArg (asHom y) hz.symm)).trans (CategoryTheory.congr_fun hv z)⟩

private theorem solve (h₁ : IsIso (homologyMap f (n+1))) (h₀ : IsIso (homologyMap f n))
    (x : K.X (n+1)) (hx : K.d (n+1) (n+2) x = 0)
    (y : L.X n) (hy : L.d n (n+1) y = -(f.f (n+1) x)) :
    ∃ b : K.X n, x + K.d n (n+1) b = 0 ∧
      ∃ v : L.X (n-1), y - f.f n b + L.d (n-1) n v = 0 := by
  obtain ⟨a, ha⟩ := descent f (n := n+1) inferInstance x hx (-y)
    (by change _ = L.d n (n+1) (-y); rw [map_neg, hy, neg_neg])
  change K.X n at a
  change K.d n (n+1) a = x at ha
  have hc : L.d n (n+1) (y + f.f n a) = 0 := by
    have h : L.d n (n+1) (f.f n a) = f.f (n+1) (K.d n (n+1) a) :=
      CategoryTheory.congr_fun (f.comm n (n+1)) a
    rw [map_add, h, ha, hy, neg_add_cancel]
  obtain ⟨c,hc',v,hv⟩ := ascent f (n := n) inferInstance _ hc
  refine ⟨c-a, by rw [map_sub, hc', ha, zero_sub, add_neg_cancel], -v, ?_⟩
  rw [map_sub, map_neg, sub_sub_eq_add_sub, hv]
  abel

private theorem detect (h₀ : IsIso (homologyMap f 0)) (x : K.X 0)
    (hx : K.d 0 1 x = 0) (hy : f.f 0 x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := descent f (n := 0) inferInstance x hx 0 (by rw [hy, map_zero])
  change K.d 0 0 a = x at ha
  rw [K.shape _ _ (by decide), AddCommGrpCat.zero_apply] at ha
  exact ha.symm

end

variable {U V : Δ ⥤ AddCommGrpCat.{0}} {n : ℕ}

/-- The differential of Mathlib's alternating coface complex. -/
@[expose] def δ (U : Δ ⥤ AddCommGrpCat.{0}) {n : ℕ} :
    U.obj ⦋n⦌ ⟶ U.obj ⦋n+1⦌ :=
  ((alternatingCofaceMapComplex AddCommGrpCat).obj U).d n (n+1)

local notation "alt" => alternatingCofaceMapComplex AddCommGrpCat
local notation "d" i:max => SimplexCategory.δ i

theorem δ₀ (x : U.obj ⦋0⦌) : δ U x = U.map (d 0) x - U.map (d 1) x := by
  change AlternatingCofaceMapComplex.objD U 0 x = _
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two, CosimplicialObject.δ, sub_eq_add_neg]

theorem δ₁ (x : U.obj ⦋1⦌) :
    δ U x = U.map (d 0) x - U.map (d 1) x + U.map (d 2) x := by
  change AlternatingCofaceMapComplex.objD U 1 x = _
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_three, CosimplicialObject.δ, sub_eq_add_neg]

theorem δ₂ (x : U.obj ⦋2⦌) :
    δ U x = U.map (d 0) x - U.map (d 1) x + U.map (d 2) x - U.map (d 3) x := by
  change AlternatingCofaceMapComplex.objD U 2 x = _
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_four, CosimplicialObject.δ, sub_eq_add_neg]

variable {B D : Δ ⥤ CommRingCat.{0}} {u : B ⟶ D}
  {M N : Strat B}
local notation "U₁" => homCech M N
local notation "V₁" => homCech (CategoryTheory.Functor.obj (bc u) M) (CategoryTheory.Functor.obj (bc u) N)
local notation "F₁" => homCechMap u M N

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Jointly solve the source triangle
obstruction and the target edge discrepancy, by injectivity on H² and surjectivity on H¹. -/
theorem solve₂ (hh : H012 u) (x : (U₁).obj ⦋2⦌) (hx : δ U₁ x = 0)
    (y : (V₁).obj ⦋1⦌) (hy : δ V₁ y = -((F₁).app ⦋2⦌ x)) :
    ∃ b : (U₁).obj ⦋1⦌, x + δ U₁ b = 0 ∧
      ∃ v : (V₁).obj ⦋0⦌, y - (F₁).app ⦋1⦌ b + δ V₁ v = 0 :=
  solve ((alt).map F₁) (n := 1) (hh M N 2) (hh M N 1) x hx y hy

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Lift the intertwiner with a prescribed
image by injectivity on H¹ and surjectivity on H⁰. -/
theorem solve₁ (hh : H012 u) (x : (U₁).obj ⦋1⦌) (hx : δ U₁ x = 0)
    (y : (V₁).obj ⦋0⦌) (hy : δ V₁ y = -((F₁).app ⦋1⦌ x)) :
    ∃ b : (U₁).obj ⦋0⦌, x + δ U₁ b = 0 ∧ y - (F₁).app ⦋0⦌ b = 0 := by
  obtain ⟨b,hb,v,hv⟩ := solve ((alt).map F₁) (n := 0) (hh M N 1) (hh M N 0) x hx y hy
  rw [((alt).obj V₁).shape _ _ (by decide), AddCommGrpCat.zero_apply, add_zero] at hv
  exact ⟨b,hb,hv⟩

theorem detect₀ (hh : H012 u) (x : (U₁).obj ⦋0⦌) (hx : δ U₁ x = 0) (hy : (F₁).app ⦋0⦌ x = 0) :
    x = 0 := detect ((alt).map F₁) (hh M N 0) x hx hy

end Step
end Masullo.ADII.Site.Lifting
