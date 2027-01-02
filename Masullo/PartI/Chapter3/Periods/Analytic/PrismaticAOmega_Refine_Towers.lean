module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Bind
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Topology

/-!
# Pulling back the finite étale tower

Paper: Complete I.3.5.3.1, pp. 102–103. Use the actual pro-étale kernel of finite étale surjective transitions. The length of its blocks is unrestricted.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

theorem finite_pro {A B : Pro C} {f : A ⟶ B} (h : FiniteEtaleTower S f) :
    IsProEtale S f :=
  (isProEtale_iff S f).mpr
    ⟨B, f, 𝟙 B, h, Tower.step_iso S.etale.op (𝟙 _), Category.comp_id _⟩

variable [HasFiniteLimits C]

local instance finite_change : (FiniteEtaleTower S).IsStableUnderBaseChange where
  of_isPullback sq h := of_isPushout
    (P := Tower.blocks (Tower.step S.transition.op)) sq.unop h

/-- One finite étale tower in the sieve remains such a witness after pullback. -/
theorem finite_refines_pullback (G : FibreProducts S)
    {X Y : Sites} {R : Sieve X} (g : Y ⟶ X)
    (h : ∃ (U : Sites) (f : U ⟶ X), R f ∧ FiniteEtaleTower S f.hom) :
    ∃ (V : Sites) (p : V ⟶ Y), R.pullback g p ∧ FiniteEtaleTower S p.hom := by
  obtain ⟨U, f, hf, ht⟩ := h
  have he := (FiniteEtaleTower S).pullback_snd _ g.hom ht
  let W : Sites := ⟨_, G.closure.mem S _ (finite_pro S he) Y.property⟩
  let p : W ⟶ Y := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  let q : W ⟶ U := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  have eq : p ≫ g = q ≫ f := (objects S).hom_ext
    (pullback.condition (f := f.hom) (g := g.hom)).symm
  refine ⟨W, p, ?_, he⟩
  change R (p ≫ g)
  rw [eq]
  exact R.downward_closed hf _

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
