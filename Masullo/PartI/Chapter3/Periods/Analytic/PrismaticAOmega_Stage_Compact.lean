module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Supports

/-!
# A relative étale family covers at one ordinary stage

Paper: Complete I.3.5.3.1, pp. 102–103. Choose finitely many open cylinders on the spectral inverse limit and pull them to a common stage. Surjectivity of that projection turns coverage of the limit into coverage of the entire ordinary stage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale ProEtaleAcyclicity

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {U : (objects S).FullSubcategory} {X Y : C}
local notation "H" => proPoints S
local notation "Pts" => ProEtale.points S

variable {I : Type} [SmallCategory I] [IsCofiltered I] {A : Set C}

/-- Every presentation by charts works, with no countability requirement. -/
theorem stage_covers (G : Geometry S) (M : Charts S A)
    (B : Stages U.obj I) (hB : ∀ {i j} (r : i ⟶ j), S.transition (B.F.map r))
    (hb : ∀ i, B.F.obj i ∈ A) {R : Sieve U} (hR : RelativeFamily S R) :
    ∃ i, ∀ y : (Pts).obj (B.F.obj i),
      y ∈ ordinarySupport S (stageSieve S R (leg S B i)) := by
  classical
  choose k hk using exists_support_leg S G B hR
  let P (z : (H).obj U) := project S (leg S B (k z)) ⁻¹'
    ordinarySupport S (stageSieve S R (leg S B (k z)))
  obtain ⟨s, hs⟩ := finite_subcover (X := B.F ⋙ S.space) (B.pointLimit S)
    (fun i => M.spectral _ (hb i)) (fun r => M.maps _ (hb _) (hb _))
    P hk (fun z => ⟨k z, _, ordinarySupport_open S M _, rfl⟩)
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (s.image k)
  refine ⟨i, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := project_onto S G B hB i y
  obtain ⟨z, hz, hx⟩ := hs x
  obtain ⟨r⟩ := hi (Finset.mem_image_of_mem k hz)
  exact project_support S G (R := R) (leg_comp S B r) hx


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
