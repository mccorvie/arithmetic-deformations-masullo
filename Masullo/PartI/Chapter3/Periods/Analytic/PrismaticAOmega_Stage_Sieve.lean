module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Separate
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts

/-!
# Recovering ordinary sieves from a pro-étale sieve

Paper: Complete I.3.5.3.1, pp. 102–103. Test every compatible pair of maps above a constant arrow. This formulation is independent of pullback choices. An arrow of a relative family contributes an ordinary arrow, and the test is preserved by further base change.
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

/-- The arrows over the ordinary target whose base changes along b lie in R. -/
@[expose] def stageSieve (R : Sieve U) (b : U ⟶ (ν S).obj Y) : Sieve Y where
  arrows {T} d := ∀ {W : (objects S).FullSubcategory}
    (a : W ⟶ (ν S).obj T) (q : W ⟶ U), a ≫ (ν S).map d = q ≫ b → R q
  downward_closed {T Z} d hd f W a q h := by
    apply hd (a ≫ (ν S).map f) q
    rw [Category.assoc, ← Functor.map_comp]
    exact h

theorem mem_stageSieve_of_square {R : Sieve U} {V : (objects S).FullSubcategory}
    {f : V ⟶ U} {a : V ⟶ (ν S).obj X} {b : U ⟶ (ν S).obj Y} {d : X ⟶ Y}
    (hf : R f) (sq : IsPullback a f ((ν S).map d) b) : stageSieve S R b d := by
  intro W s q w
  have h := R.downward_closed hf (sq.lift s q w)
  rwa [sq.lift_snd] at h

theorem stageSieve_change {R : Sieve U} {a : U ⟶ (ν S).obj X}
    {b : U ⟶ (ν S).obj Y} {g : X ⟶ Y} (hg : a ≫ (ν S).map g = b) :
    (stageSieve S R b).pullback g ≤ stageSieve S R a := by
  intro Z d hd W s q w
  change stageSieve S R b (d ≫ g) at hd
  apply hd s q
  rw [Functor.map_comp, ← Category.assoc, w, Category.assoc, hg]

/-- A relative family covers U by inverse images of arrows in ordinary sieves. -/
theorem relative_hits {R : Sieve U} (hR : RelativeFamily S R) (x : (H).obj U) :
    ∃ (T Z : C) (d : T ⟶ Z) (b : U ⟶ (ν S).obj Z),
      stageSieve S R b d ∧ project S b x ∈ Set.range ((Pts).map d) := by
  obtain ⟨V, f, hf, h, z, rfl⟩ := hR x
  obtain ⟨T, Z, d, a, b, _, sq⟩ := (relative_iff _ _).mp h
  let a' : V ⟶ (ν S).obj T := ObjectProperty.homMk a
  let b' : U ⟶ (ν S).obj Z := ObjectProperty.homMk b
  have w : a' ≫ (ν S).map d = f ≫ b' := (objects S).hom_ext sq.w
  refine ⟨T, Z, d, b', mem_stageSieve_of_square S hf
    (IsPullback.of_map (objects S).ι w sq), project S a' z, ?_⟩
  rw [← project_map, w, project_comp]


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
