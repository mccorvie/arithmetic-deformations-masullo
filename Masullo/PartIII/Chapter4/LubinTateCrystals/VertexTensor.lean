module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Complete, Part III, Chapter 4, §III.4.3.1 (PDF p. 325). The scalar extension `J ⊗_{A, p} N` of a
module along a ring map `p : A → A'`, where `J` is an `A'`-module. In the section `p` is the map of
one vertex of a chart, and `J` is the ideal `I_r` or the ring `A_r^a`. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open scoped TensorProduct

/-! ### Scalar extension of a module along a vertex -/

section VertexTensor

variable {A A' : Type} [CommRing A] [CommRing A']

/-- The `A'`-module `J`, also regarded as an `A`-module through `p : A → A'`. -/
def AlongVertex (_p : A →+* A') (J : Type) : Type := J

section AlongVertexInstances

variable (p : A →+* A') (J : Type) [AddCommGroup J] [Module A' J]

instance instAddCommGroupAlongVertex : AddCommGroup (AlongVertex p J) :=
  inferInstanceAs (AddCommGroup J)

instance instModuleAlongVertex : Module A' (AlongVertex p J) :=
  inferInstanceAs (Module A' J)

instance instModuleSourceAlongVertex : Module A (AlongVertex p J) :=
  Module.compHom (AlongVertex p J) p

instance instSMulCommClassAlongVertex : SMulCommClass A A' (AlongVertex p J) :=
  ⟨fun a b x ↦ smul_comm (p a) b x⟩

/-- The identification of `AlongVertex p J` with `J`. -/
def AlongVertex.equiv : AlongVertex p J ≃ J := Equiv.refl J

theorem AlongVertex.equiv_add (x y : AlongVertex p J) :
    AlongVertex.equiv p J (x + y) = AlongVertex.equiv p J x + AlongVertex.equiv p J y := by rfl

/-- The larger ring `A'` acts on `AlongVertex p J` as it does on `J`. -/
theorem AlongVertex.equiv_smul (c : A') (x : AlongVertex p J) :
    AlongVertex.equiv p J (c • x) = c • AlongVertex.equiv p J x := by rfl

/-- The smaller ring `A` acts on `AlongVertex p J` through `p`. -/
theorem AlongVertex.equiv_smul_source (a : A) (x : AlongVertex p J) :
    AlongVertex.equiv p J (a • x) = p a • AlongVertex.equiv p J x := by rfl

end AlongVertexInstances

/-- Paper: Complete §III.4.3.1, (III.4.3.1.4), p. 325. The module `J ⊗_{A, p} N` for a ring map
`p : A → A'`, an `A'`-module `J` and an `A`-module `N`. For `J = A'` it is `p^* N`, and for
`J = I_r` and `p = p_0` it is the target of a Grothendieck connection. -/
def VertexTensor (p : A →+* A') (J N : Type) [AddCommGroup J] [Module A' J] [AddCommGroup N]
    [Module A N] : Type :=
  AlongVertex p J ⊗[A] N

variable (p : A →+* A') (J N : Type) [AddCommGroup J] [Module A' J] [AddCommGroup N] [Module A N]

instance instAddCommGroupVertexTensor : AddCommGroup (VertexTensor p J N) :=
  inferInstanceAs (AddCommGroup (AlongVertex p J ⊗[A] N))

/-- The larger ring acts through the left factor. -/
instance instModuleVertexTensor : Module A' (VertexTensor p J N) :=
  inferInstanceAs (Module A' (AlongVertex p J ⊗[A] N))

variable {J N}

/-- The pure tensor `a ⊗ m` of `J ⊗_{A, p} N`. -/
def VertexTensor.tmul (a : J) (m : N) : VertexTensor p J N :=
  (show AlongVertex p J from a) ⊗ₜ[A] m

theorem VertexTensor.tmul_add (a : J) (m n : N) :
    tmul p a (m + n) = tmul p a m + tmul p a n :=
  TensorProduct.tmul_add (show AlongVertex p J from a) m n

theorem VertexTensor.add_tmul (a b : J) (m : N) :
    tmul p (a + b) m = tmul p a m + tmul p b m :=
  TensorProduct.add_tmul (show AlongVertex p J from a) (show AlongVertex p J from b) m

/-- Scalars of the smaller ring pass through the tensor sign by `p`. -/
theorem VertexTensor.tmul_smul (b : A) (a : J) (m : N) :
    tmul p a (b • m) = tmul p (p b • a) m :=
  (TensorProduct.smul_tmul b (show AlongVertex p J from a) m).symm

theorem VertexTensor.smul_tmul (c : A') (a : J) (m : N) :
    c • tmul p a m = tmul p (c • a) m := by rfl

theorem VertexTensor.inductionOn {motive : VertexTensor p J N → Prop} (z : VertexTensor p J N)
    (tmul : ∀ a m, motive (VertexTensor.tmul p a m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn (motive := motive) z tmul add

/-- Maps out of `J ⊗_{A, p} N` from balanced biadditive maps. -/
def VertexTensor.lift {T : Type} [AddCommGroup T] (f : J →+ N →+ T)
    (hf : ∀ (b : A) (a : J) (m : N), f (p b • a) m = f a (b • m)) : VertexTensor p J N →+ T :=
  TensorProduct.liftAddHom (M := AlongVertex p J) f hf

theorem VertexTensor.lift_tmul {T : Type} [AddCommGroup T] (f : J →+ N →+ T)
    (hf : ∀ (b : A) (a : J) (m : N), f (p b • a) m = f a (b • m)) (a : J) (m : N) :
    VertexTensor.lift p f hf (tmul p a m) = f a m := by rfl

/-- Semilinear functoriality of `J ⊗_{A, p} N` in all its arguments. -/
def VertexTensor.map {B B' : Type} [CommRing B] [CommRing B'] {q : B →+* B'} {J' N' : Type}
    [AddCommGroup J'] [Module B' J'] [AddCommGroup N'] [Module B N'] (u : A →+* B) (u' : A' →+* B')
    (h : ∀ b, u' (p b) = q (u b)) (j : J →ₛₗ[u'] J') (n : N →ₛₗ[u] N') :
    VertexTensor p J N →+ VertexTensor q J' N' :=
  VertexTensor.lift p
    (AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun m ↦ tmul q (j a) (n m))
        fun m m' ↦ by rw [map_add, tmul_add])
      fun a a' ↦ AddMonoidHom.ext fun m ↦ by
        change tmul q (j (a + a')) (n m) = tmul q (j a) (n m) + tmul q (j a') (n m)
        rw [map_add, add_tmul])
    fun b a m ↦ by
      change tmul q (j (p b • a)) (n m) = tmul q (j a) (n (b • m))
      rw [map_smulₛₗ, map_smulₛₗ, tmul_smul, h]

theorem VertexTensor.map_tmul {B B' : Type} [CommRing B] [CommRing B'] {q : B →+* B'} {J' N' : Type}
    [AddCommGroup J'] [Module B' J'] [AddCommGroup N'] [Module B N'] (u : A →+* B) (u' : A' →+* B')
    (h : ∀ b, u' (p b) = q (u b)) (j : J →ₛₗ[u'] J') (n : N →ₛₗ[u] N') (a : J) (m : N) :
    VertexTensor.map p (q := q) u u' h j n (tmul p a m) = tmul q (j a) (n m) := by rfl

theorem VertexTensor.map_smul {B B' : Type} [CommRing B] [CommRing B'] {q : B →+* B'} {J' N' : Type}
    [AddCommGroup J'] [Module B' J'] [AddCommGroup N'] [Module B N'] (u : A →+* B) (u' : A' →+* B')
    (h : ∀ b, u' (p b) = q (u b)) (j : J →ₛₗ[u'] J') (n : N →ₛₗ[u] N') (b : A')
    (z : VertexTensor p J N) :
    VertexTensor.map p (q := q) u u' h j n (b • z) =
      u' b • VertexTensor.map p (q := q) u u' h j n z := by
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    rw [smul_tmul, map_tmul, map_tmul, smul_tmul, map_smulₛₗ]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end VertexTensor
end Masullo.ADIII.LTCrystals
