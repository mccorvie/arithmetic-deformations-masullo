module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Families

/-! Pulling chart sections back to a quotient, Complete III.4.3.5.1.
A Cartesian comparison remains an equivalence after any further scalar extension.
For projective coefficients the bound on the kernel can be checked on coordinates. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite
open scoped TensorProduct
open Masullo.ADIV (chartPullback chartPullback_one_tmul)

section Cartesian
private def gen {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    {N : ModuleCat.{0} A} (x : N) : (ModuleCat.extendScalars p).obj N :=
  (ModuleCat.extendRestrictScalarsAdj p).unit.app N x

private theorem scalar_span {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (N : ModuleCat.{0} A) (z : (ModuleCat.extendScalars p).obj N) :
    ∃ (n : ℕ) (b : Fin n → B) (x : Fin n → N), z = ∑ j, b j • gen p (x j) := by
  let _ := p.toAlgebra
  change TensorProduct A B N at z
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have h : a • gen p x = (a ⊗ₜ[A] x : TensorProduct A B N) := by
      rw [gen, ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' a (1 : B) x).trans (by rw [smul_eq_mul, mul_one])
    refine ⟨1, fun _ ↦ a, fun _ ↦ x, ?_⟩
    rw [Fin.sum_univ_one]
    exact h.symm
  | add x y hx hy =>
    obtain ⟨n, b, z, hx⟩ := hx
    obtain ⟨m, c, w, hy⟩ := hy
    refine ⟨n + m, Fin.addCases b c, Fin.addCases z w, ?_⟩
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    exact congrArg₂ (· + ·) hx hy

theorem chart_span {C : Type 1} [Category.{0} C]
    (R : Cᵒᵖ ⥤ CommRingCat.{0}) (N : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) [IsIso (chartPullback R N g)] (y : N.obj j) :
    ∃ (n : ℕ) (b : Fin n → R.obj j) (x : Fin n → N.obj i), y =
      ∑ l, (b l • (N.map g (x l) : N.obj j) : N.obj j) := by
  obtain ⟨z, hz⟩ := (asIso (chartPullback R N g)).toLinearEquiv.surjective y
  obtain ⟨n, b, x, he⟩ := scalar_span _ (N.obj i) z
  refine ⟨n, b, x, hz.symm.trans ?_⟩
  rw [he]
  exact (map_sum (chartPullback R N g).hom _ _).trans
    (Finset.sum_congr rfl fun l _ ↦ ((chartPullback R N g).hom.map_smul (b l) _).trans
      (congrArg (fun w : N.obj j ↦ b l • w) (chartPullback_one_tmul R N g (x l))))

variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{0}}
    (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ}
    {B : Type} [CommRing B] {p : R.obj i →+* B} {q : R.obj j →+* B}
    (a : i ⟶ j) [IsIso (chartPullback R P a)] (h : ∀ x, p x = q ((R.map a).hom x))

include h in
private theorem extend_gen :
    ∃ t : P.obj j →ₛₗ[q] VertexTensor p B (P.obj i),
      ∀ m : P.obj i, t (P.map a m) = VertexTensor.tmul p 1 m := by
  let W := ModuleCat.of B (VertexTensor p B (P.obj i))
  let Z := (ModuleCat.restrictScalars q).obj W
  let g := (R.map a).hom
  let f : P.obj i ⟶ (ModuleCat.restrictScalars g).obj Z :=
    ModuleCat.ofHom (R := ↑(R.obj i)) (X := P.obj i) (Y := (ModuleCat.restrictScalars g).obj Z)
    { toFun := VertexTensor.tmul p 1
      map_add' := VertexTensor.tmul_add _ _
      map_smul' := by
        intro b m
        change VertexTensor.tmul p 1 (b • m) = q (g b) • VertexTensor.tmul p 1 m
        rw [VertexTensor.tmul_smul, VertexTensor.smul_tmul, smul_eq_mul, h]
        rfl }
  let e := ModuleCat.extendRestrictScalarsAdj g
  let s := (e.homEquiv _ Z).symm f
  let k := inv (chartPullback R P a) ≫ s
  refine ⟨{ __ := k.hom.toAddMonoidHom, map_smul' := k.hom.map_smul }, fun m ↦ ?_⟩
  change k (P.map a m) = f m
  have he : chartPullback R P a ≫ k = s := IsIso.hom_inv_id_assoc _ _
  refine (congrArg k (chartPullback_one_tmul R P a m).symm).trans
    ((ConcreteCategory.congr_hom he (e.unit.app _ m)).trans ?_)
  exact ConcreteCategory.congr_hom ((e.homEquiv_unit _ _ s).symm.trans
    ((e.homEquiv _ _).apply_symm_apply f)) m

/-- Base changing a Cartesian comparison along a point of the target chart. -/
theorem change_bijective : Function.Bijective (Lifts.change P a h) := by
  obtain ⟨k, hk⟩ := extend_gen P a h
  obtain ⟨v, hv⟩ := Pullback.extendVertex q k.toAddMonoidHom k.map_smulₛₗ
  have left : Function.LeftInverse v (Lifts.change P a h) := by
    intro z
    induction z using VertexTensor.inductionOn with
    | tmul b m =>
      rw [Lifts.change_tmul]
      refine (hv b (P.map a m)).trans ?_
      change b • k (P.map a m) = _
      rw [hk, VertexTensor.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨left.injective, Function.RightInverse.surjective (g := v) ?_⟩
  intro z
  induction z using VertexTensor.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b m =>
    obtain ⟨n, c, x, rfl⟩ := chart_span R P a m
    let t : P.obj j →+ VertexTensor q B (P.obj j) :=
      AddMonoidHom.mk' (VertexTensor.tmul q b) (VertexTensor.tmul_add _ _)
    let y : Fin n → P.obj j := fun l ↦ c l • (P.map a (x l) : P.obj j)
    let w := (Lifts.change P a h).comp v
    refine (congrArg w (map_sum t y Finset.univ)).trans
      ((map_sum w (fun l ↦ t (y l)) Finset.univ).trans (Eq.trans ?_ (map_sum t y Finset.univ).symm))
    apply Finset.sum_congr rfl
    intro l _
    have H : t (y l) = Lifts.change P a h (VertexTensor.tmul p (q (c l) • b) (x l)) :=
      (VertexTensor.tmul_smul q (c l) b (P.map a (x l) : P.obj j)).trans
        (Lifts.change_tmul P a h _ _).symm
    exact (congrArg w H).trans ((congrArg (Lifts.change P a h) (left _)).trans H.symm)

end Cartesian

section Quotient

variable {A B D V W : Type} [CommRing A] [CommRing B] [CommRing D]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]

theorem unit_onto (p : A →+* D) (hp : Function.Surjective p) :
    Function.Surjective (VertexTensor.tmul (N := V) p (1 : D)) := by
  intro z
  induction z using VertexTensor.inductionOn with
  | tmul b m =>
    obtain ⟨x, rfl⟩ := hp b
    exact ⟨x • m, (VertexTensor.tmul_smul p x (1 : D) m).trans
      (congrArg (fun b ↦ VertexTensor.tmul p b m) (mul_one _))⟩
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x+y, VertexTensor.tmul_add _ _ _ _⟩

/-- Transfer the bound on the ring kernel to the finite projective module. -/
theorem unit_kernel [Module.Finite A V] [Module.Projective A V]
    (p : A →+* D) (f : A →+* B) (b : B) (hf : ∀ x, p x = 0 → b ∣ f x)
    (l : V →ₛₗ[f] W) (m : V) (hm : VertexTensor.tmul p (1 : D) m = 0) :
    ∃ y : W, l m = b • y := by
  obtain ⟨n, x, g, e⟩ := frame A V
  have h (k : Fin n) : b ∣ f (g k m) := by
    apply hf
    have he := congrArg (coeff p (g k)) hm
    rwa [coeff_tmul, one_mul, map_zero] at he
  choose c hc using h
  refine ⟨∑ k, c k • l (x k), ?_⟩
  conv_lhs => rw [← e m, map_sum]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smulₛₗ, hc, mul_smul]

end Quotient
def retag {A D V W : Type} [CommRing A] [CommRing D]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] (p : A →+* D) (e : V ≃ₗ[A] W) :
    VertexTensor p D V ≃ₗ[D] VertexTensor p D W := by
  let f : VertexTensor p D V →ₗ[D] VertexTensor p D W :=
    send (RingHom.id A) (RingHom.id D) (fun _ ↦ rfl) e.toLinearMap
  let k : VertexTensor p D W →ₗ[D] VertexTensor p D V :=
    send (RingHom.id A) (RingHom.id D) (fun _ ↦ rfl) e.symm.toLinearMap
  have hf (d : D) (x : V) : f (VertexTensor.tmul p d x) = VertexTensor.tmul p d (e x) :=
    send_tmul (RingHom.id A) (RingHom.id D) (fun _ ↦ rfl) e.toLinearMap d x
  have hk (d : D) (x : W) : k (VertexTensor.tmul p d x) = VertexTensor.tmul p d (e.symm x) :=
    send_tmul (RingHom.id A) (RingHom.id D) (fun _ ↦ rfl) e.symm.toLinearMap d x
  refine LinearEquiv.ofLinearMap f k ?_ ?_
  · apply LinearMap.ext
    intro z
    induction z using VertexTensor.inductionOn with
    | tmul b x => rw [LinearMap.comp_apply, hk, hf, e.apply_symm_apply]; rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · apply LinearMap.ext
    intro z
    induction z using VertexTensor.inductionOn with
    | tmul b x => rw [LinearMap.comp_apply, hf, hk, e.symm_apply_apply]; rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]

theorem retag_tmul {C D V W : Type} [CommRing C] [CommRing D]
    [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] (p : C →+* D) (e : V ≃ₗ[C] W)
    (d : D) (m : V) :
    retag p e (VertexTensor.tmul _ d m) = VertexTensor.tmul p d (e m) :=
  send_tmul (p := p) (q := p) (RingHom.id C) (RingHom.id D) (fun _ ↦ rfl) e.toLinearMap d m

end Masullo.ADIII.LTCrystals.Points
