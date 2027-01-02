module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Restriction

/-!
# A marking for a limit functor

Paper: Complete I.3.5.5.1, pp. 107–108. Use an invertible projection after restriction to prescribe a comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

def ho_section {Z : SSet.{1}} (r : Y ⟶ X) (s : X ⟶ Z) (v : Z ⟶ Y)
    (h : s ≫ v ≫ r = 𝟙 X) :
    mapHomotopyCategory s ⋙ mapHomotopyCategory v ⋙ mapHomotopyCategory r ≅
      𝟭 X.HomotopyCategory :=
  eqToIso (by
    have e := congrArg (fun m => SSet.hoFunctor.map m) h
    rw [SSet.hoFunctor.map_comp, SSet.hoFunctor.map_comp, SSet.hoFunctor.map_id] at e
    exact congrArg Cat.Hom.toFunctor e)

variable [Y.Quasicategory] {c : join Δ[0] K ⟶ Y}
local notation "pt" => HomotopyCategory.mk (NatTrans.app c (op ⦋0⦌) (joinApex K))

private theorem limit_leg_lift (hc : IsLimitCone c) (k : K _⦋0⦌)
    (p : ((ihom K).obj Y) _⦋0⦌) (hp : ℒ (jbase K ≫ c) = p)
    (e : hm p ≅ hm p) :
    let i := (evalAt_app_ihomObj₀Equiv_symm k (jbase K ≫ c)).symm.trans
      (congrArg ((evalAt k Y).app _) hp)
    let l : pt ⟶ (atH k).obj (hm p) :=
      homMk ((joinLeg k).map c) ≫ eqToHom (congrArg HomotopyCategory.mk i)
    ∃ a : pt ≅ pt, a.hom ≫ l = l ≫ (atH k).map e.hom := by
  subst p
  obtain ⟨a, ha⟩ := lift_automorphism hc e
  refine ⟨a, ?_⟩
  dsimp only
  rw [← Category.assoc, ha, componentsOf]
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.assoc]
  rfl

private theorem cast_after {C : Type*} [Category* C] {a b d : C} {f : a ⟶ b}
    {h : b = d} (hf : IsIso f) : IsIso (f ≫ eqToHom h) := by infer_instance

theorem prescribe_limit (hc : IsLimitCone c) (k : K _⦋0⦌)
    (r : Y ⟶ X) (s : X ⟶ (ihom K).obj Y)
    (hs : s ≫ evalAt k Y ≫ r = 𝟙 X) (d : X _⦋0⦌)
    (hd : ℒ (jbase K ≫ c) = s.app _ d)
    (hl : (((joinLeg k).map c).map r).IsEquivalence)
    {y : Y.HomotopyCategory} (α : pt ≅ y)
    (β : (mapHomotopyCategory r).obj (pt) ≅ (mapHomotopyCategory r).obj y) :
    ∃ γ : pt ≅ y, (mapHomotopyCategory r).map γ.hom = β.hom := by
  let i := (evalAt_app_ihomObj₀Equiv_symm k (jbase K ≫ c)).symm.trans
    (congrArg ((evalAt k Y).app _) hd)
  refine prescribe_iso _ _ _ (ho_section r s (evalAt k Y) hs) (d := hm d)
    (homMk ((joinLeg k).map c) ≫ eqToHom (congrArg HomotopyCategory.mk i)) ?_
    (limit_leg_lift hc k _ hd) α β
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk]
  have hi : IsIso (homMk (((joinLeg k).map c).map r)) := hl.isIso_homotopyCategoryHomMk
  erw [eqToHom_map]
  exact cast_after hi

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
