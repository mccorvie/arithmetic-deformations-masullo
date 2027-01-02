module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Stage
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FirstProjection

/-!
# The first two short exact sequences of a tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The connecting map of the second sequence reduces to that of the
first via multiplication by p on their common first term.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow TiltedCech
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 2} [Category.{1} C] [Abelian C]
    (q : ℕ) (X : ℕᵒᵖ ⥤ C)
local notation "σ" => successor


/-- The first shifted tower is an extension of the first finite level by
the original tower. The inclusion followed by transition is scalar q. -/
@[expose] def exactFirst : Prop :=
  ∃ (a : X ⟶ σ ⋙ X) (ha : a ≫ start (σ ⋙ X) = 0),
    (ShortComplex.mk a (start (σ ⋙ X)) ha).ShortExact ∧
      a ≫ transition X = q • 𝟙 X

/-- The analogous sequence for two shifts, with the same inclusion
applied twice. -/
@[expose] def exactPair : Prop :=
  ∃ (a : X ⟶ σ ⋙ X) (ha : a ≫ start (σ ⋙ X) = 0)
    (hb : (a ≫ Functor.whiskerLeft σ a) ≫ start (σ ⋙ σ ⋙ X) = 0),
    (ShortComplex.mk a (start (σ ⋙ X)) ha).ShortExact ∧
      a ≫ transition X = q • 𝟙 X ∧
      (ShortComplex.mk (a ≫ Functor.whiskerLeft σ a) (start (σ ⋙ σ ⋙ X)) hb).ShortExact

section

variable {A : Type 1} [CommRing A]
    (H : DerivedCategory.Plus (ℕᵒᵖ ⥤ C) ⥤ ModuleCat.{1} A) [H.IsHomological]

local notation "J" => (DerivedCategory.Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0 ⋙ H)

theorem injective_start (h₁ : exactFirst q X)
    (hq : ∀ Z, q • 𝟙 (H.obj Z) = 0) (ht : IsIso ((J).map (transition X))) :
    Function.Injective ((J).map (start (σ ⋙ X))) := by
  obtain ⟨a,ha,h,hu⟩ := h₁
  exact reduced_projection_injective H q _ h hq (transition X) hu ht

theorem image_start (h₂ : exactPair q X) (hq : ∀ Z, q • 𝟙 (H.obj Z) = 0)
    (m : (J).obj ((Functor.const ℕᵒᵖ).obj ((σ ⋙ σ ⋙ X).obj (op 0)))) :
    ∃ v : (J).obj (σ ⋙ X), (J).map (start (σ ⋙ X)) v =
      (J).map (down (σ ⋙ X)) m := by
  obtain ⟨a,ha,hb,h,hu,k⟩ := h₂
  let S := ShortComplex.mk a (start (σ ⋙ X)) ha
  let T := ShortComplex.mk (a ≫ Functor.whiskerLeft σ a) (start (σ ⋙ σ ⋙ X)) hb
  have hw : Functor.whiskerLeft σ a ≫ transition (σ ⋙ X) = transition X ≫ a :=
    NatTrans.ext <| funext fun n => (a.naturality (homOfLE (Nat.le_succ n.unop)).op).symm
  let t : T ⟶ S := ShortComplex.homMk (q • 𝟙 X) (transition (σ ⋙ X)) (down (σ ⋙ X))
    (by
      change (q • 𝟙 X) ≫ a = (a ≫ Functor.whiskerLeft σ a) ≫ transition (σ ⋙ X)
      rw [Category.assoc, hw, ← Category.assoc, hu])
    (start_down (σ ⋙ X)).symm
  exact reduced_projection_image H q S T h k hq t (𝟙 X) rfl m

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
