module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Intersections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Chase

/-!
# The comparison on intersecting members of a cover

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Base-compatible restrictions to the members give maps from the tensor powers to the sections on the actual fibre products.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

open PiTensorProduct
open scoped TensorProduct

variable (F : Dᵒᵖ ⥤ CommRingCat.{1}) {S : Type 1} [CommRing S] [Algebra (F.obj (op U)) S]

local notation "R" => F.obj (op U)
local notation "P" => additivePresheaf F
local notation "A" => fun n : ℕ => ⨂[R] _ : Fin n, S

/-- An algebra with maps to the members of the covering over the base.
For a singleton family take the algebra of sections of its only member. -/
structure CoverAlgebra {D : Type 1} [Category.{0} D] {U : D}
    (E : PreZeroHypercover.{1} U) (F : Dᵒᵖ ⥤ CommRingCat.{1}) (S : Type 1) [CommRing S]
    [Algebra (F.obj (op U)) S] where
  atIndex : ∀ i, S →+* F.obj (op (E.X i))
  overBase : ∀ i r, atIndex i (algebraMap (F.obj (op U)) S r) = (F.map (E.f i).op).hom r

variable (B : CoverAlgebra E F S)

@[expose] def projected {n : ℕ} (k : Fin (n+1) → E.I₀) (j : Fin (n+1)) :
    S →+* F.obj (op (meetAt E k).left) :=
  (F.map (projection E k j).op).hom.comp (B.atIndex (k j))

theorem projected_scalar {n : ℕ} (k : Fin (n+1) → E.I₀) (j : Fin (n+1)) (r : R) :
    projected E F B k j (algebraMap (R) S r) = (F.map (meetAt E k).hom.op).hom r := by
  rw [projected, RingHom.comp_apply, B.overBase]
  have e := F.map_comp (E.f (k j)).op (projection E k j).op
  rw [← op_comp, projection_w] at e
  exact ConcreteCategory.congr_hom e.symm r

@[expose] def factorMap {n : ℕ} (k : Fin (n+1) → E.I₀) :
    (A) (n+1) →+ F.obj (op (meetAt E k).left) :=
  evaluate (F.map (meetAt E k).hom.op).hom (projected E F B k) (projected_scalar E F B k)

theorem factorMap_pure {n : ℕ} (k : Fin (n+1) → E.I₀) (m : Fin (n+1) → S) :
    factorMap E F B k (tprod (R) m) = ∏ j, projected E F B k j (m j) :=
  evaluate_pure _ _ _ _

theorem factorMap_scalar {n : ℕ} (k : Fin (n+1) → E.I₀) (x : (A) (n+1)) (r : R) :
    factorMap E F B k (r • x) = (F.map (meetAt E k).hom.op).hom r * factorMap E F B k x :=
  evaluate_scalar _ _ _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
