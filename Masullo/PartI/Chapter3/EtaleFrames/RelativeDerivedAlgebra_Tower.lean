module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Sequence

/-!
# Functorial tower of reductions at factorial precision

Paper: Complete I.3.5.4.1, p. 106. These are the strict quotient maps of alternating
cochains. Every operation is compatible with the base algebra morphism.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

open CategoryTheory Limits Opposite
variable {R : Type} [CommRing R] (t : Precision R)
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
open PrincipalTower

variable {X Y Z : SimplexCategory ⥤ CommAlgCat.{0} R}

theorem stage_ext {D : Nerve} {n : ℕ} {f g : stage t X n ⟶ D}
    (h : projectAt t X n ≫ f = projectAt t X n ≫ g) : f = g := by
  have := projectAt_epi t X n
  exact (cancel_epi _).mp h

/-- The entire varying family of powers, including precision zero. -/
@[expose] def stages (X : Nerve) : ℕᵒᵖ ⥤ (Nerve) where
  obj n := stage t X n.unop
  map u := transition t X (leOfHom u.unop)
  map_id n := by
    apply stage_ext
    rw [transition_project, Category.comp_id]
  map_comp u v := by
    apply stage_ext
    rw [transition_project, ← Category.assoc, transition_project, transition_project]

/-- The strict quotient cone out of the original cosimplicial algebra. -/
@[expose] def projections (X : Nerve) : Cone (stages t X) where
  pt := X
  π :=
    { app := fun n => projectAt t X n.unop
      naturality := fun _ _ u => (Category.id_comp _).trans
        (transition_project t X (leOfHom u.unop)).symm }

/-- A map of inputs induces a map at every precision. -/
@[expose] def mapStages (f : X ⟶ Y) : stages t X ⟶ stages t Y where
  app n := (changeTower (t.step n.unop) f).app (op 1)
  naturality n m u := by
    have e (i : ℕ) : projectAt t X i ≫ (changeTower (t.step i) f).app (op 1) =
        f ≫ projectAt t Y i := reductions_natural _ _ _
    apply stage_ext t (n := n.unop) (X := X)
    change _ ≫ transition t X (leOfHom u.unop) ≫ _ =
      _ ≫ _ ≫ transition t Y (leOfHom u.unop)
    refine Eq.trans (b := f ≫ projectAt t Y m.unop) ?_ ?_
    · exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (transition_project t X (leOfHom u.unop)))).trans (e _)
    · symm
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (e n.unop))).trans
        ((Category.assoc _ _ _).trans (congrArg (f ≫ ·)
          (transition_project t Y (leOfHom u.unop))))

theorem project_natural (f : X ⟶ Y) (n : ℕᵒᵖ) :
    projectAt t X n.unop ≫ (mapStages t f).app n = f ≫ projectAt t Y n.unop :=
  reductions_natural _ _ _

private theorem composite {C : Type*} [Category* C] {A B D A' B' D' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {f : A ⟶ B} {g : B ⟶ D}
    {p : A' ⟶ B'} {q : B' ⟶ D'} (hf : a ≫ p = f ≫ b) (hg : b ≫ q = g ≫ d) :
    (f ≫ g) ≫ d = a ≫ p ≫ q := by
  rw [← Category.assoc a, hf, Category.assoc f b, hg, Category.assoc]

/-- The quotient tower is a functor on cosimplicial algebras. -/
@[expose] def family : Nerve ⥤ ℕᵒᵖ ⥤ (Nerve) where
  obj := stages t
  map := mapStages t
  map_id X := by
    apply NatTrans.ext
    funext n
    apply stage_ext t (n := n.unop) (X := X)
    exact ((project_natural t (𝟙 X) n).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm
  map_comp {X Y Z} f g := by
    apply NatTrans.ext
    funext n
    apply stage_ext t (n := n.unop) (X := X)
    exact (project_natural t (f ≫ g) n).trans
      (composite (project_natural t f n) (project_natural t g n))

open Masullo.ADII.Hab.PrimePower.CosimplicialCup

theorem stage_quotient (X : Nerve) (r : ℕ) (i : ℤ) :
    let f := (Amap (projectAt t X r)).f i
    Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, t.step r • y = x := by
  have h := cochain_quotient (t.step r) X 1 i
  rw [pow_one] at h
  exact h

end Masullo.Complete.EInfinity.RelativeTower
