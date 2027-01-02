module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellCochains

/-!
# Testing a product on generating cells
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

variable {R S : Type} [CommRing R] [CommRing S]
variable {I : Type} [Fintype I] (φ : R →+* S) (r : LinearOrder I)

local notation "Res" => (ModuleCat.restrictScalars φ : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1))
local notation "W" T:max => cellWeight T r

variable {J : Type} [Fintype J] (s : LinearOrder J)
  {K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
  {C : Pairing (cellWeight R r) (cellWeight R s) K}

private theorem ext_two {n m : ℕ} {a : SimplexCategory} {M : ModuleCat.{0} R}
    (f g : ((W R).X (-(n : ℤ))).obj a →ₗ[R] ((cellWeight R s).X (-(m : ℤ))).obj a →ₗ[R] M)
    (h : ∀ x : Cells I a n, ∀ y : Cells J a m,
      f (cellWeightGen R r x) (cellWeightGen R s y) =
        g (cellWeightGen R r x) (cellWeightGen R s y)) : f = g := by
  have H : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply cellWeight_gen_ext R r
    intro x
    have e : ModuleCat.ofHom (f (cellWeightGen R r x)) =
        ModuleCat.ofHom (g (cellWeightGen R r x)) := cellWeight_gen_ext R s (h x)
    exact congrArg ModuleCat.Hom.hom e
  exact congrArg ModuleCat.Hom.hom H

private theorem pos {i : ℤ} {a : SimplexCategory} (hi : 0 < i)
    (z : ((W R).X i).obj a) : z = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp
    ((Functor.isZero_iff _).mp ((W R).isZero_of_isStrictlyLE 0 i hi) a)).elim z 0

theorem ext_pair {Z : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    (U : C.Universal) {p : ℤ} {x y : ((total K).obj Z).X p}
    (h : ∀ a (n m : ℕ) (u : Cells I a n) (v : Cells J a m),
      let z := C.mul a (-(n : ℤ)) (-(m : ℤ)) (cellWeightGen R r u) (cellWeightGen R s v)
      projection K Z p (-(n : ℤ) + -(m : ℤ)) _ rfl a x z =
        projection K Z p (-(n : ℤ) + -(m : ℤ)) _ rfl a y z) : x = y := by
  apply U.total_ext
  intro a i j u v
  by_cases hi : 0 < i
  · have he : C.mul a i j u v = 0 := by
      rw [pos r hi u]
      exact DFunLike.congr_fun (map_zero (C.mul a i j)) v
    simp only [he, map_zero]
  by_cases hj : 0 < j
  · simp only [pos s hj v, map_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
  let t := -(n : ℤ) + -(m : ℤ)
  let E (z : ((total K).obj Z).X p) := (C.mul a (-(n : ℤ)) (-(m : ℤ))).compr₂
    (projection K Z p t (t+p) rfl a z).hom
  have e : E x = E y := ext_two r s (M := (Z.obj a).X (t+p)) (E x) (E y) (h a n m)
  exact DFunLike.congr_fun (DFunLike.congr_fun e u) v

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
