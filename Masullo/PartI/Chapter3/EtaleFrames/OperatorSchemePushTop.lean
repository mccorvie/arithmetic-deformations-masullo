module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAtTop

/-!
# Identifying the pushforward at the terminal open

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the effect of pushforward at a terminal
index by the comparison between the two global sections functors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable {C B T H : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T] [Category.{0} H]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (L : GrothendieckTopology H) (A : Type 1) [CommRing A]
    (u : C ⥤ B) (v : B ⥤ T) (r : C ⥤ H) (s : H ⥤ T)
    [u.IsContinuous J K] [v.IsContinuous K N] [r.IsContinuous J L] [s.IsContinuous L N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat r] [RepresentablyFlat s]
    (e : r ⋙ s ≅ u ⋙ v)

variable {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (t : I ⥤ Hᵒᵖ) (c : x ⋙ r.op ⟶ t)
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))} {Z : DerivedCategory (Sheaf N (ModuleCat.{1} A))}
    (g : Y ⟶ (derivedPush K N A v).obj Z)

open GlobalComparison
local notation "V" => (ModuleCat A : Type 2)
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ V) i
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
local notation "T₀" J:max => totalRightDerived (sheafToPresheaf J V)
local notation "U" => ρ (Functor.op u)
local notation "P₀" => derivedPush J K A u

private theorem exactIdentity {X₀ Y₀ Z₀ : Type 2} [Category.{1} X₀] [Category.{1} Y₀] [Category.{1} Z₀]
    [Abelian X₀] [Abelian Y₀] [Abelian Z₀]
    (F : X₀ ⥤ Y₀) (G : Y₀ ⥤ Z₀) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    exactTransfer F G (F ⋙ G) (𝟙 _) = (cmp F G).inv := by
  have e := forwardIdentity F G
  unfold forward at e
  have d := (cancel_epi (cmp F G).hom).mp (e.trans (Category.comp_id _).symm)
  rw [exactTransfer, d, Category.id_comp]

theorem terminal_transfer (z : C) (ht : IsTerminal (u.obj z)) :
    exactTransfer U (ev (op z)) (ev (op (u.obj z))) (terminalArrow A u z ht) =
      (cmp U (ev (op z))).inv := by
  have h : terminalArrow A u z ht = 𝟙 (ev (op (u.obj z))) := by
    apply NatTrans.ext
    funext W
    change W.map (ht.from (u.obj z)).op = 𝟙 _
    rw [ht.hom_ext (ht.from (u.obj z)) (𝟙 _), op_id, W.map_id]
  rw [h]
  exact exactIdentity _ _

theorem pushRows_factor (Y₁ : DerivedCategory (Sheaf K V)) :
    (pushRows J K A u x Y₁).hom =
      (D (ρ x)).map ((sectionsReindex J K A u).hom.app Y₁) ≫
        (cmp U (ρ x)).hom.app ((T₀ K).obj Y₁) := by
  have w : (Functor.whiskeringLeft I Bᵒᵖ V).map (𝟙 (x ⋙ u.op)) =
      𝟙 ((U) ⋙ (ρ x)) := by
    apply NatTrans.ext
    funext G
    apply NatTrans.ext
    funext i
    exact G.map_id _
  change (D (ρ x)).map ((T₀ J).map (𝟙 ((P₀).obj Y₁)) ≫
    (sectionsReindex J K A u).hom.app Y₁) ≫
    (moveOpen A u x (x ⋙ u.op) (𝟙 _)).app ((T₀ K).obj Y₁) = _
  erw [(T₀ J).map_id, Category.id_comp, moveOpen, w, forwardIdentity U (ρ x)]

variable (i : I)
local notation "E" => ev i
local notation "z" => Opposite.unop (Functor.obj x i)
local notation "W" => ev (op z)
local notation "F" => D E

theorem pushRows_at (Y₁ : DerivedCategory (Sheaf K V)) :
    (F).map (pushRows J K A u x Y₁).hom ≫
      (cmp (ρ (x ⋙ u.op)) E).hom.app ((T₀ K).obj Y₁) =
    (cmp (ρ x) E).hom.app ((T₀ J).obj ((P₀).obj Y₁)) ≫
      (D W).map ((sectionsReindex J K A u).hom.app Y₁) ≫
      (cmp U W).hom.app ((T₀ K).obj Y₁) := by
  erw [pushRows_factor, (F).map_comp, Category.assoc]
  erw [compAssoc U (ρ x) E, ← Category.assoc,
    (cmp (ρ x) E).hom.naturality ((sectionsReindex J K A u).hom.app Y₁), Category.assoc]
  rfl

private theorem pushTopPaste {B₀ : Type*} [Category* B₀]
    {M₀ N₀ P₁ Q₁ T₁ S₁ R₁ : B₀} (r₁ : M₀ ≅ N₀) (a₁ : M₀ ⟶ P₁)
    (b₁ : N₀ ⟶ Q₁) (v₁ : P₁ ⟶ T₁) (g₁ : T₁ ≅ Q₁) (s₁ : R₁ ≅ P₁)
    (h₁ : S₁ ≅ Q₁) (f₁ : S₁ ⟶ R₁) [Mono v₁]
    (w₁ : r₁.hom ≫ b₁ = a₁ ≫ v₁ ≫ g₁.hom)
    (w₂ : h₁.hom ≫ g₁.inv = f₁ ≫ s₁.hom ≫ v₁) :
    r₁.inv ≫ a₁ ≫ s₁.inv = (b₁ ≫ h₁.inv) ≫ f₁ := by
  rw [← cancel_mono (s₁.hom ≫ v₁), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, ← w₂, Category.assoc, Iso.inv_hom_id_assoc, ← cancel_epi r₁.hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, w₁, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem push_terminal (hs : IsTerminal z) (ht : IsTerminal (u.obj z))
    (Y₁ : DerivedCategory (Sheaf K V)) :
    (F).map (pushRows J K A u x Y₁).inv ≫ (atTop J A x i hs).hom.app ((P₀).obj Y₁) =
      (atTop K A (x ⋙ u.op) i ht).hom.app Y₁ ≫ (sectionsPush J K A u).hom.app Y₁ := by
  have h := sectionsPush_terminal J K A u hs ht Y₁
  erw [terminal_transfer A u z ht] at h
  erw [atTop_hom, atTop_hom]
  exact pushTopPaste ((F).mapIso (pushRows J K A u x Y₁))
    ((cmp (ρ x) E).hom.app _) ((cmp (ρ (x ⋙ u.op)) E).hom.app _)
    ((D W).map ((sectionsReindex J K A u).hom.app Y₁)) ((cmp U W).app _)
    ((terminalProjection J A hs).app _) ((terminalProjection K A ht).app _)
    _ (pushRows_at J K A u x i Y₁) h

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
