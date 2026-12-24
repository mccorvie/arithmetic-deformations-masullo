module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Tensor

/-! # Tensoring the coproducts in the simplicial replacement -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex BarrattEccles
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace Distribution
section
variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [MonoidalClosed C]
local notation "c" => ComplexShape.up ℤ
variable {D E : Type} {X : D → CochainComplex C ℤ} {Y : CochainComplex C ℤ} (Z : CochainComplex C ℤ)
    (u : (i : D) → X i ⟶ Y) (h : IsColimit (Cofan.mk Y u))

section Left

private def mapped (p q : ℤ) :
    IsColimit (Cofan.mk (Z.X p ⊗ Y.X q) fun i ↦ Z.X p ◁ (u i).f q) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval C c q ⋙ tensorLeft (Z.X p)) _ u h

include h in
private lemma extLeft {n : ℤ} {W : C} {f g : (Z ⊗ Y).X n ⟶ W}
    (e : ∀ i, (Z ◁ u i).f n ≫ f = (Z ◁ u i).f n ≫ g) : f = g := by
  refine mapBifunctor.hom_ext fun p q a ↦ ?_
  refine Cofan.IsColimit.hom_ext (mapped Z u h p q) _ _ fun i ↦ ?_
  have hi := congrArg (fun m ↦ ιTensorObj Z (X i) p q n a ≫ m) (e i)
  rw [ι_whiskerLeft_assoc, ι_whiskerLeft_assoc] at hi
  exact hi

variable {W : CochainComplex C ℤ} (f : (i : D) → Z ⊗ X i ⟶ W)

private def descendX (n : ℤ) : (Z ⊗ Y).X n ⟶ W.X n :=
  mapBifunctorDesc fun p q (e : p+q = n) ↦
    Cofan.IsColimit.desc (mapped Z u h p q) fun i ↦
      ιTensorObj Z (X i) p q n e ≫ (f i).f n

@[reassoc]
private theorem factorX (i : D) (n : ℤ) :
    (Z ◁ u i).f n ≫ descendX Z u h f n = (f i).f n := by
  refine mapBifunctor.hom_ext fun p q a ↦ ?_
  rw [ι_whiskerLeft_assoc, descendX, ι_mapBifunctorDesc]
  exact Cofan.IsColimit.fac (mapped Z u h p q)
    (fun i ↦ ιTensorObj Z (X i) p q n a ≫ (f i).f n) i

private def descend : Z ⊗ Y ⟶ W where
  f := descendX Z u h f
  comm' i j _ := by
    refine extLeft Z u h fun a ↦ ?_
    rw [factorX_assoc, Hom.comm_assoc, factorX, Hom.comm]

/-- The tensor product distributes over an arbitrary small coproduct,
even on the infinite diagonals of an unbounded complex. -/
def left : IsColimit (Cofan.mk (Z ⊗ Y) fun i ↦ Z ◁ u i) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ descend Z u h s.inj) ?_ ?_
  · intro s i
    ext n : 1
    exact factorX Z u h s.inj i n
  · intro s m hm
    ext n : 1
    refine extLeft Z u h fun i ↦ ?_
    exact (congrArg (fun v ↦ Hom.f v n) (hm i)).trans (factorX Z u h s.inj i n).symm

def right : IsColimit (Cofan.mk (Y ⊗ Z) fun i ↦ u i ▷ Z) := by
  letI : PreservesColimit (Discrete.functor X) (tensorLeft Z) :=
    preservesColimit_of_preserves_colimit_cocone h
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (left Z u h))
  letI : PreservesColimit (Discrete.functor X) (tensorRight Z) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight Z)
  exact isColimitCofanMkObjOfIsColimit (tensorRight Z) _ u h

end Left

section Pair

variable {X' : E → CochainComplex C ℤ} {Y' : CochainComplex C ℤ} (v : (i : E) → X' i ⟶ Y') (k : IsColimit (Cofan.mk Y' v))

def pair : IsColimit (Cofan.mk (Y ⊗ Y') fun a : D × E ↦ u a.1 ⊗ₘ v a.2) := by
  refine Cofan.IsColimit.mk _ (fun s ↦
    Cofan.IsColimit.desc (right Y' u h) fun i ↦
      Cofan.IsColimit.desc (left (X i) v k) fun j ↦ s.inj (i,j)) ?_ ?_
  · rintro s ⟨i,j⟩
    change (u i ⊗ₘ v j) ≫ _ = _
    rw [tensorHom_def', Category.assoc]
    erw [Cofan.IsColimit.fac (right Y' u h), Cofan.IsColimit.fac (left (X i) v k)]
  · intro s m hm
    apply Cofan.IsColimit.hom_ext (right Y' u h)
    intro i
    rw [Cofan.IsColimit.fac]
    refine Cofan.IsColimit.hom_ext (left (X i) v k) _ _ fun j ↦ ?_
    rw [Cofan.IsColimit.fac]
    change (X i ◁ v j) ≫ (u i ▷ Y') ≫ m = s.inj (i,j)
    rw [← tensorHom_def'_assoc]
    exact hm (i,j)

end Pair

/-- Tensors of the given coproduct injections exhibit the tensor power
as the coproduct over all tuples. This includes the empty tuple. -/
def power (r : ℕ) :
    IsColimit (Cofan.mk (many fun _ : Fin r ↦ Y)
      (fun a : Fin r → D ↦ manyMap (fun i ↦ u (a i)))) := by
  induction r with
  | zero =>
    refine Cofan.IsColimit.mk _ (fun s ↦ s.inj Fin.elim0) ?_ ?_
    · intro s i
      have e : i = Fin.elim0 := Subsingleton.elim _ _
      subst i
      exact Category.id_comp _
    · intro s m hm
      exact (Category.id_comp m).symm.trans (hm Fin.elim0)
  | succ r ih =>
    refine (Cofan.isColimitEquivOfEquiv (Fin.consEquiv (fun _ : Fin (r+1) ↦ D)) _).symm ?_
    exact pair u h (fun a : Fin r → D ↦ manyMap (fun i ↦ u (a i))) ih

end
end Distribution
end Masullo.Complete.EInfinity.InjectionBar
