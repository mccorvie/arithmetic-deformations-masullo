module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Algebra

/-!
# Limits of arbitrary strict small diagrams of positive algebras

Paper: Complete I.3.5.3.1, pp. 102–103. The underlying-limit theorem and creation of limits give the result in derived algebras without assumptions on the degrees of the complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

variable (A : J ⥤ ChainAlgebra R)

theorem algebras_limit : Admits (realize A) := by
  obtain ⟨e, he, hl⟩ := modules_limit A
  obtain ⟨x, hx, -⟩ := (isLimitCone_iff_exists he).1 hl
  obtain ⟨d, hd, -⟩ := TotalLoc.exists_isLimit_of_underlying (realize A) hx
  exact ⟨_, (slice.objEquiv d).property, (isLimitCone_objEquiv d).2 hd⟩

theorem underlying_limit {c : join Δ[0] (nerve (ULift.{1} J)) ⟶ (TotalLoc.derivedAlgebras R).obj}
    (hc : join.inr _ _ ≫ c = realize A) (hl : IsLimitCone c) :
    IsLimitCone (c ≫ TotalLoc.underlying R) := by
  obtain ⟨e, he, hle⟩ := modules_limit A
  obtain ⟨x, hx, -⟩ := (isLimitCone_iff_exists he).1 hle
  obtain ⟨d, hd, rfl⟩ := (isLimitCone_iff_exists hc).1 hl
  have h : (slice.objEquiv d).val ≫ TotalLoc.underlying R = (slice.objEquiv ((slice.map (𝟙 _)
      (TotalLoc.underlying R) (Category.id_comp _)).app _ d)).val := by
    rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  rw [h]
  exact (isLimitCone_objEquiv _).2 ((TotalLoc.isLimit_iff_underlying _ hx d).1 hd)

end Masullo.Complete.EInfinity.CechLimit
