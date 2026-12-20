module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! # The module `H ⊗_{S,p} N`

Complete, Part II, §II.2.2.2, p. 161. For a map of rings `p : S → T` with a retraction `s : T → S`
and an ideal `H` of `T` (in the application the kernel of `s`), the module `H ⊗_{S,p} N` in which
the connections of Definition II.2.2.2.1 take their values. The whole ideal `H` is kept, not only
`H/H²`. Since `p` splits `s`, the map `H ⊗_{S,p} N → p^*N` is injective, with the explicit left
inverse `b ⊗ v ↦ (b - p(s(b))) ⊗ v`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory ModuleCat
open scoped TensorProduct

universe u

variable {S S' T T' : Type u} [CommRing S] [CommRing S'] [CommRing T] [CommRing T']

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The module `H ⊗_{S,p} N`, for an ideal `H` of `T`
considered as an `S`-module through `p`. -/
@[expose] def IdealPull (p : S →+* T) (H : Ideal T) (N : ModuleCat.{u} S) : Type u :=
  letI := p.toAlgebra
  H ⊗[S] N

section Basic

variable (p : S →+* T) (H : Ideal T) (N : ModuleCat.{u} S)

/-- The additive group `H ⊗_{S,p} N`. -/
instance instAddCommGroupIdealPull : AddCommGroup (IdealPull p H N) :=
  letI := p.toAlgebra
  (TensorProduct.addCommGroup : AddCommGroup (H ⊗[S] N))

/-- `H ⊗_{S,p} N` is a `T`-module through the factor `H`. -/
instance instModuleIdealPull : Module T (IdealPull p H N) :=
  letI := p.toAlgebra
  (TensorProduct.leftModule : Module T (H ⊗[S] N))

variable {H}

/-- The simple tensor `u ⊗ v` of `H ⊗_{S,p} N`. -/
@[expose] def idealTmul (u : H) (v : N) : IdealPull p H N :=
  letI := p.toAlgebra
  u ⊗ₜ[S] v

/-- Characterizing lemma for `idealTmul`. -/
theorem idealTmul_def (u : H) (v : N) :
    letI := p.toAlgebra
    idealTmul p N u v = (u ⊗ₜ[S] v : H ⊗[S] N) := by rfl

/-- Simple tensors are additive in the first factor. -/
theorem idealTmul_add_left (u u' : H) (v : N) :
    idealTmul p N (u + u') v = idealTmul p N u v + idealTmul p N u' v :=
  letI := p.toAlgebra
  TensorProduct.add_tmul u u' v

/-- Simple tensors are additive in the second factor. -/
theorem idealTmul_add_right (u : H) (v v' : N) :
    idealTmul p N u (v + v') = idealTmul p N u v + idealTmul p N u v' :=
  letI := p.toAlgebra
  TensorProduct.tmul_add u v v'

/-- The action of `T` on simple tensors. -/
theorem smul_idealTmul (b : T) (u : H) (v : N) :
    b • idealTmul p N u v = idealTmul p N (b • u) v := by rfl

/-- The tensor product is balanced for the action of `S` on `H` through `p`. -/
theorem idealTmul_smul (a : S) (u : H) (v : N) :
    idealTmul p N u (a • v) = idealTmul p N (p a • u) v :=
  letI := p.toAlgebra
  (TensorProduct.smul_tmul a u v).symm

variable {N} in
/-- An additive property may be checked on simple tensors. -/
theorem idealPull_induction {P : IdealPull p H N → Prop}
    (h : ∀ (u : H) (v : N), P (idealTmul p N u v)) (hadd : ∀ x y, P x → P y → P (x + y))
    (x : IdealPull p H N) : P x :=
  letI := p.toAlgebra
  TensorProduct.inductionOn (motive := fun x : H ⊗[S] N => P x) x h hadd

/-- Every element of `H ⊗_{S,p} N` is a finite sum of simple tensors `∑ u_λ ⊗ v_λ`. -/
theorem exists_sum_idealTmul (x : IdealPull p H N) :
    ∃ (n : ℕ) (u : Fin n → H) (v : Fin n → N), x = ∑ l, idealTmul p N (u l) (v l) := by
  refine idealPull_induction p (P := fun x => ∃ (n : ℕ) (u : Fin n → H) (v : Fin n → N),
    x = ∑ l, idealTmul p N (u l) (v l)) (fun u v => ⟨1, fun _ => u, fun _ => v, by simp⟩) ?_ x
  rintro _ _ ⟨n, u, v, rfl⟩ ⟨m, u', v', rfl⟩
  refine ⟨n + m, Fin.append u u', Fin.append v v', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

variable (H) in
/-- The map `H ⊗_{S,p} N → T ⊗_{S,p} N = p^*N` given by the inclusion of `H` in `T`. -/
@[expose] def idealIncl : IdealPull p H N →ₗ[T] Pull p N :=
  letI := p.toAlgebra
  let g : (H ⊗[S] N) →ₗ[T] (T ⊗[S] N) :=
    TensorProduct.AlgebraTensorModule.map (Submodule.subtype H) LinearMap.id
  { toFun := g, map_add' := map_add g, map_smul' := map_smul g }

/-- Characterizing lemma for `idealIncl`. -/
theorem idealIncl_tmul (u : H) (v : N) :
    idealIncl p H N (idealTmul p N u v) = (u : T) • pullGen p N v := by
  let := p.toAlgebra
  have e : (u : T) • pullGen p N v = ((u : T) ⊗ₜ[S] v : T ⊗[S] N) :=
    (ExtendScalars.smul_tmul p (u : T) 1 v).trans
      (congrArg (fun c : T => (c ⊗ₜ[S] v : T ⊗[S] N)) (mul_one (u : T)))
  exact e.symm

end Basic

section Map

/-- The map `H ⊗_{S,p} N → H' ⊗_{S',p'} N'`, `u ⊗ v ↦ t(u) ⊗ φ(v)`, attached to a commutative square
of rings with `t(H) ⊆ H'` and a semilinear map `φ`. -/
@[expose] def idealSquare {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {H : Ideal T} {H' : Ideal T'} (ht : H ≤ H'.comap t)
    {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N') :
    IdealPull p H N →+ IdealPull p' H' N' :=
  letI := p.toAlgebra
  TensorProduct.liftAddHom (R := S) (M := H) (N := N)
    { toFun := fun u =>
        { toFun := fun v => idealTmul p' N' (⟨t u, ht u.property⟩ : H') (φ v)
          map_zero' := by
            rw [map_zero]
            exact letI := p'.toAlgebra; TensorProduct.tmul_zero N' _
          map_add' := fun v w => by rw [map_add, idealTmul_add_right] }
      map_zero' := AddMonoidHom.ext fun v => by
        refine (congrArg (fun z : H' => idealTmul p' N' z (φ v)) (Subtype.ext (map_zero t) :
          (⟨t (0 : H), ht (0 : H).property⟩ : H') = 0)).trans ?_
        exact letI := p'.toAlgebra; TensorProduct.zero_tmul H' _
      map_add' := fun u w => AddMonoidHom.ext fun v => by
        refine (congrArg (fun z : H' => idealTmul p' N' z (φ v)) (Subtype.ext (map_add t _ _) :
          (⟨t (u + w : H), ht (u + w : H).property⟩ : H') =
            ⟨t u, ht u.property⟩ + ⟨t w, ht w.property⟩)).trans ?_
        exact idealTmul_add_left p' N' _ _ _ }
    (fun a u v => by
      refine Eq.trans ?_ ((congrArg (idealTmul p' N' (⟨t u, ht u.property⟩ : H'))
        (map_smulₛₗ φ a v)).trans (idealTmul_smul p' N' _ _ _)).symm
      refine congrArg (fun z : H' => idealTmul p' N' z (φ v)) (Subtype.ext ?_)
      exact (map_mul t (p a) u).trans (congrArg (· * t u) (RingHom.congr_fun h a)))

/-- Characterizing lemma for `idealSquare`. -/
theorem idealSquare_tmul {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {H : Ideal T} {H' : Ideal T'} (ht : H ≤ H'.comap t)
    {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N') (u : H) (v : N) :
    idealSquare t h ht φ (idealTmul p N u v) =
      idealTmul p' N' (⟨t u, ht u.property⟩ : H') (φ v) := by rfl

/-- `idealSquare` is the restriction of `pullSquare`. -/
theorem idealIncl_square {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {H : Ideal T} {H' : Ideal T'} (ht : H ≤ H'.comap t)
    {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N') (x : IdealPull p H N) :
    idealIncl p' H' N' (idealSquare t h ht φ x) = pullSquare t h φ (idealIncl p H N x) := by
  refine idealPull_induction p (P := fun x => idealIncl p' H' N' (idealSquare t h ht φ x) =
    pullSquare t h φ (idealIncl p H N x)) (fun u v => ?_) (fun x y hx hy => ?_) x
  · rw [idealSquare_tmul, idealIncl_tmul, idealIncl_tmul, map_smulₛₗ, pullSquare_gen]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The map `H ⊗_{S,p} M → H ⊗_{S,p} N`, `u ⊗ v ↦ u ⊗ g(v)`. -/
@[expose] def idealMap (p : S →+* T) (H : Ideal T) {M N : ModuleCat.{u} S} (g : M ⟶ N) :
    IdealPull p H M →+ IdealPull p H N :=
  idealSquare (r := RingHom.id S) (RingHom.id T) rfl (H' := H) (fun _ h => h) g.hom

/-- Characterizing lemma for `idealMap`. -/
theorem idealMap_tmul (p : S →+* T) {H : Ideal T} {M N : ModuleCat.{u} S} (g : M ⟶ N) (u : H)
    (v : M) : idealMap p H g (idealTmul p M u v) = idealTmul p N u (g v) := by rfl

/-- `idealMap` is the restriction of the base change of `g`. -/
theorem idealIncl_map (p : S →+* T) {H : Ideal T} {M N : ModuleCat.{u} S} (g : M ⟶ N)
    (x : IdealPull p H M) :
    idealIncl p H N (idealMap p H g x) = pullMap p g (idealIncl p H M x) := by
  refine idealPull_induction p (P := fun x => idealIncl p H N (idealMap p H g x) =
    pullMap p g (idealIncl p H M x)) (fun u v => ?_) (fun x y hx hy => ?_) x
  · rw [idealMap_tmul, idealIncl_tmul, idealIncl_tmul, map_smul, pullMap_gen]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

end Map

section Split

variable {p : S →+* T} (s : T →+* S)

/-- For a retraction `s` of `p` with kernel `H`, the map `p^*N → H ⊗_{S,p} N`,
`b ⊗ v ↦ (b - p(s(b))) ⊗ v`. -/
@[expose] def idealProj (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S) :
    Pull p N →+ IdealPull p (RingHom.ker s) N :=
  letI := p.toAlgebra
  (LinearMap.rTensor (R := S) N
    ({ toFun := fun b => ⟨b - p (s b), by
          rw [RingHom.mem_ker, map_sub, sub_eq_zero]
          exact (RingHom.congr_fun hs (s b)).symm⟩
       map_add' := fun b c => Subtype.ext (by
          change b + c - p (s (b + c)) = (b - p (s b)) + (c - p (s c))
          rw [map_add, map_add]
          ring)
       map_smul' := fun a b => Subtype.ext (by
          change p a * b - p (s (p a * b)) = p a * (b - p (s b))
          rw [map_mul, show s (p a) = a from RingHom.congr_fun hs a, map_mul]
          ring) } : T →ₗ[S] RingHom.ker s)).toAddMonoidHom

/-- Characterizing lemma for `idealProj`. -/
theorem idealProj_smul_gen (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S) (b : T) (v : N) :
    ∃ h : b - p (s b) ∈ RingHom.ker s,
      idealProj s hs N (b • pullGen p N v) = idealTmul p N ⟨b - p (s b), h⟩ v := by
  refine ⟨by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (RingHom.congr_fun hs (s b)).symm, ?_⟩
  let := p.toAlgebra
  have e : b • pullGen p N v = (b ⊗ₜ[S] v : T ⊗[S] N) :=
    (ExtendScalars.smul_tmul p b 1 v).trans
      (congrArg (fun c : T => (c ⊗ₜ[S] v : T ⊗[S] N)) (mul_one b))
  exact congrArg (idealProj s hs N) e

/-- `idealProj` is a left inverse of the inclusion. -/
theorem idealProj_incl (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S)
    (x : IdealPull p (RingHom.ker s) N) :
    idealProj s hs N (idealIncl p _ N x) = x := by
  refine idealPull_induction p (P := fun x => idealProj s hs N (idealIncl p _ N x) = x)
    (fun u v => ?_) (fun x y hx hy => ?_) x
  · rw [idealIncl_tmul]
    obtain ⟨h, e⟩ := idealProj_smul_gen s hs N (u : T) v
    rw [e]
    refine congrArg (fun z => idealTmul p N z v) (Subtype.ext ?_)
    change (u : T) - p (s u) = u
    rw [RingHom.mem_ker.1 u.property, map_zero, sub_zero]
  · rw [map_add, map_add, hx, hy]

/-- Paper: Complete §II.2.2.2, p. 161. Since `p` splits `s`, the map `H ⊗_{S,p} N → p^*N` is
injective. -/
theorem idealIncl_injective (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S) :
    Function.Injective (idealIncl p (RingHom.ker s) N) :=
  Function.LeftInverse.injective (idealProj_incl s hs N)

/-- The composite `p^*N → H ⊗_{S,p} N → p^*N` subtracts the term of order zero. -/
theorem idealIncl_proj (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S)
    (x : Pull p N) : idealIncl p _ N (idealProj s hs N x) =
    x - pullBase p (RingHom.comp_id p) N (pullBase s hs N x) := by
  refine pull_induction p N (P := fun x => idealIncl p _ N (idealProj s hs N x) =
    x - pullBase p (RingHom.comp_id p) N (pullBase s hs N x)) (fun b v => ?_)
      (fun x y hx hy => ?_) x
  · obtain ⟨h, e⟩ := idealProj_smul_gen s hs N b v
    rw [e, idealIncl_tmul, map_smulₛₗ, map_smulₛₗ, pullBase_gen, pullBase_gen, ← sub_smul]
  · rw [map_add, map_add, hx, hy, map_add, map_add]
    abel

/-- Elements of `H ⊗_{S,p} N` vanish after `s^*`. -/
theorem pullBase_incl (hs : s.comp p = RingHom.id S) (N : ModuleCat.{u} S)
    (x : IdealPull p (RingHom.ker s) N) :
    pullBase s hs N (idealIncl p _ N x) = 0 := by
  refine idealPull_induction p (P := fun x => pullBase s hs N (idealIncl p _ N x) = 0)
    (fun u v => ?_) (fun x y hx hy => ?_) x
  · rw [idealIncl_tmul, map_smulₛₗ, RingHom.mem_ker.1 u.property, zero_smul]
  · rw [map_add, map_add, hx, hy, add_zero]

end Split

end Masullo.PartII.Chapter2
