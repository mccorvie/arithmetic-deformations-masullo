module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Weights
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Pullback

/-!
# Naturality of integral inverse images

Paper: Complete I.3.5.3.1, pp. 102–103. Keep a single inverse image for each map and transport it strictly along any commuting change of the source and target algebras.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

open Masullo.ADI.Scholze
namespace Integral
variable {A B : BEAlgebra R} {μ : R}

local notation "U" => etaObj μ B.X

variable {A' B' : BEAlgebra R}

theorem factor_square (h : Regular μ B) (f : A ⟶ B)
    (h' : Regular μ B') (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (s : a ≫ f' = f ≫ b) :
    (forget h f ≫ a) ≫ f' ≫ localize μ B' h' =
      (lift h f ≫ etaHom h h' b) ≫ toLocalized h' := by
  rw [Category.assoc, ← Category.assoc a, s, Category.assoc, Category.assoc,
    toLocalized_natural, ← Category.assoc (lift h f), recovery, Category.assoc,
    Category.assoc, localize_natural]

/-- The strict change of the inverse image. -/
@[expose] def change (h : Regular μ B) (f : A ⟶ B)
    (h' : Regular μ B') (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (s : a ≫ f' = f ≫ b) : source h f ⟶ source h' f' :=
  Preimage.factor _ _ _ _ (factor_square h f h' f' a b s)

theorem change_forget (h : Regular μ B) (f : A ⟶ B)
    (h' : Regular μ B') (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (s : a ≫ f' = f ≫ b) :
    change h f h' f' a b s ≫ forget h' f' = forget h f ≫ a :=
  Preimage.factor_fst _ _ _ _ (factor_square h f h' f' a b s)

theorem change_lift (h : Regular μ B) (f : A ⟶ B)
    (h' : Regular μ B') (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (s : a ≫ f' = f ≫ b) :
    change h f h' f' a b s ≫ lift h' f' = lift h f ≫ etaHom h h' b :=
  Preimage.factor_snd _ _ _ _ (factor_square h f h' f' a b s) (eta_injective h')

theorem forget_cancel (h : Regular μ B) (f : A ⟶ B) {X : BEAlgebra R} {u v : X ⟶ source h f}
    (e : u ≫ forget h f = v ≫ forget h f) : u = v :=
  Preimage.cancel_left _ _ e

theorem change_id (h : Regular μ B) (f : A ⟶ B) :
    change h f h f (𝟙 A) (𝟙 B) ((Category.id_comp _).trans (Category.comp_id _).symm) =
      𝟙 (source h f) := by
  apply forget_cancel h f
  rw [change_forget, Category.id_comp, Category.comp_id]

theorem change_comp (h : Regular μ B) (f : A ⟶ B)
    (h' : Regular μ B') (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') {A'' B'' : BEAlgebra R} (h'' : Regular μ B'') (f'' : A'' ⟶ B'')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (s : a ≫ f' = f ≫ b) (s' : a' ≫ f'' = f' ≫ b')
    (t : (a ≫ a') ≫ f'' = f ≫ b ≫ b') :
    change h f h' f' a b s ≫ change h' f' h'' f'' a' b' s' =
      change h f h'' f'' (a ≫ a') (b ≫ b') t := by
  apply forget_cancel h'' f''
  rw [Category.assoc, change_forget, ← Category.assoc, change_forget, change_forget,
    Category.assoc]

end Integral

end Masullo.Complete.EInfinity.BEDecalage
