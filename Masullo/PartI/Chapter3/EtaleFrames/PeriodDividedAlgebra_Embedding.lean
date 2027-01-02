module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra

/-!
# Restriction of all Barratt–Eccles operations along an injection

Paper: Complete I.3.5.3.1, pp. 102–103. The six identities can be checked after a degreewise injection. This will apply to preimages of the integral lattice inside localized cochains.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

/-- Compatibility on operations, unit and multiplication before checking the laws. -/
structure ActionEmbedding (A : BEOperations R) (B : BEAlgebra R) where
  map : A.X ⟶ B.X
  inj (i : ℤ) : Function.Injective (map.f i).hom
  act {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n) (x : ∀ i, A.X.X (p i)) :
    map.f _ (A.act p a x) = B.act p a (fun i => map.f _ (x i))
  one : map.f 0 A.one = B.one
  mul (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    map.f (p+q) (A.mul p q x y) = B.mul p q (map.f p x) (map.f q y)

namespace ActionEmbedding

variable {A : BEOperations R} {B : BEAlgebra R} (e : ActionEmbedding A B)

private def up (x : El A.X) : El B.X := ⟨x.1, e.map.f _ x.2⟩

private theorem up_injective : Function.Injective e.up := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  obtain ⟨rfl, he⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk i) (e.inj i (eq_of_heq he))

private theorem run (a : Op r) (x : Fin r → El A.X) :
    e.up (A.run a x) = B.run a (e.up ∘ x) :=
  congrArg (Sigma.mk (β := fun i => ↥(B.X.X i)) _)
    (e.act (fun i => (x i).1) a.val (fun i => (x i).2))

private theorem term (j : ℤ) (x : El A.X) :
    e.map.f j (A.term j x) = B.term j (e.up x) := by
  obtain ⟨i,u⟩ := x
  unfold BEOperations.term up
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

private theorem boundary (j : ℤ) (a : Op r) (x : Fin r → El A.X) :
    e.map.f j (A.firstTerm j a x) = B.firstTerm j a (e.up ∘ x) := by
  unfold firstTerm
  split
  · rw [map_zero]
  · rw [e.term, e.run]

private theorem input (j : ℤ) (a : Op r) (x : Fin r → El A.X) (i : Fin r) :
    e.map.f j (A.inputTerm j a x i) = B.inputTerm j a (e.up ∘ x) i := by
  have hd : e.up ⟨(x i).1+1, A.X.d _ _ (x i).2⟩ =
      ⟨(x i).1+1, B.X.d _ _ (e.up (x i)).2⟩ :=
    congrArg (Sigma.mk ((x i).1+1))
      (ConcreteCategory.congr_hom (e.map.comm (x i).1 ((x i).1+1)).symm (x i).2)
  dsimp only [inputTerm]
  let sign := ((∑ j, if j < i then (x j).1 else 0) - a.deg).negOnePow
  refine (map_zsmul (e.map.f j).hom (sign : ℤ) _).trans ?_
  rw [e.term, e.run, Function.comp_update, hd]
  rfl

private theorem scale (s : R) (x : El A.X) :
    e.up ⟨x.1, s • x.2⟩ = ⟨(e.up x).1, s • (e.up x).2⟩ :=
  congrArg (Sigma.mk x.1) (map_smul (e.map.f x.1).hom s x.2)

include e in
theorem laws : A.Laws where
  unit x := by
    apply e.up_injective
    rw [e.run]
    exact B.laws.unit (e.up x)
  equivariant g a x := by
    apply e.up_injective
    rw [e.run, e.scale]
    refine (B.laws.equivariant g a (e.up ∘ x)).trans ?_
    rw [e.run]
    rfl
  substitute b a d x := by
    apply e.up_injective
    rw [e.run, e.scale]
    refine (B.laws.substitute b a d (e.up ∘ x)).trans ?_
    have he : e.up (A.run a (fun i => A.run (d i) (fun j => x (b ⟨i,j⟩)))) =
        B.run a (fun i => B.run (d i) (fun j => e.up (x (b ⟨i,j⟩)))) :=
      (e.run a _).trans (congrArg (B.run a) (funext fun i => e.run (d i) _))
    rw [he]
    rfl
  differential a x := by
    apply e.inj
    rw [map_add, map_sum, e.boundary]
    simp only [e.input]
    refine (ConcreteCategory.congr_hom (e.map.comm _ _).symm _).trans ?_
    exact (congrArg (B.X.d _ _) (e.act _ _ _)).trans (B.laws.differential a (e.up ∘ x))
  nullary := by
    apply e.up_injective
    rw [e.run, show e.up ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → El B.X) from
      funext (fun i => Fin.elim0 i), B.laws.nullary]
    exact congrArg (Sigma.mk 0) e.one.symm
  binary p q x y := by
    apply e.up_injective
    have hv : e.up ∘ ![⟨p,x⟩,⟨q,y⟩] = ![⟨p,e.map.f p x⟩,⟨q,e.map.f q y⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e.run, hv, B.laws.binary]
    exact congrArg (Sigma.mk (p+q)) (e.mul p q x y).symm

end ActionEmbedding

end Masullo.Complete.EInfinity.BEDecalage
