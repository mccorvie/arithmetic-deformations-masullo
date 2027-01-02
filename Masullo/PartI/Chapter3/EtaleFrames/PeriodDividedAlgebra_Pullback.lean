module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Projection

/-!
# Lifting squares to the inverse image algebra

Paper: Complete I.3.5.3.1, pp. 102–103. Build the lift on cochains. Uniqueness is detected before passing to any localization.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

namespace Preimage
variable {A B T : BEAlgebra R} (f : A ⟶ T) (v : B ⟶ T)

variable {X : BEAlgebra R} (a : X ⟶ A) (b : X ⟶ B)

theorem factor_mem (s : a ≫ f = b ≫ v) (i : ℤ) (x : X.X.X i) :
    (a.map.f i).hom x ∈ term f v i := by
  refine ⟨(b.map.f i).hom x, ?_⟩
  exact congrArg (fun m : X ⟶ T => (m.map.f i).hom x) s.symm

/-- Induced map to an inverse image of a strict algebra. -/
@[expose] def factor (s : a ≫ f = b ≫ v) : X ⟶ algebra f v where
  map :=
    { f := fun i => ModuleCat.ofHom ((a.map.f i).hom.codRestrict _ (factor_mem f v a b s i))
      comm' := by
        intro i j _
        refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (a.map.comm i j) x }
  action p u x := Subtype.ext (a.action p u x)

theorem factor_fst (s : a ≫ f = b ≫ v) :
    factor f v a b s ≫ fst f v = a := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.hom_ext
  intro i
  rfl

theorem factor_snd (s : a ≫ f = b ≫ v) (h : ∀ i, Function.Injective (v.map.f i).hom) :
    factor f v a b s ≫ snd f v h = b := by
  refine cancel_right v ?_ h
  rw [Category.assoc, square, ← Category.assoc, factor_fst, s]

theorem factor_unique (s : a ≫ f = b ≫ v) (u : X ⟶ algebra f v) (hu : u ≫ fst f v = a) :
    u = factor f v a b s :=
  cancel_left f v (hu.trans (factor_fst f v a b s).symm)

end Preimage

end Masullo.Complete.EInfinity.BEDecalage
