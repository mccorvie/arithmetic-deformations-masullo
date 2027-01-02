module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenRestriction_Derived

/-!
# Local inversion of the map on diagrams of sections

Paper: Complete I.3.5.3.1, pp. 102–103. If the chart sees an isomorphism after the exact inverse image then every family of opens contained in that chart sees an isomorphism on derived sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {L : B ⥤ C} {U : C ⥤ B}

    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {A : Type 1} [CommRing A] [L.Full] [L.Faithful] [L.IsContinuous K J]
    [U.IsContinuous J K] [RepresentablyFlat U]

    {I : Type} [SmallCategory I]
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ V) u
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "T" N:max => totalRightDerived (sheafToPresheaf N V)

variable {X Y : DerivedCategory (Sheaf J (ModuleCat.{1} A))}

theorem restrict_map (a : L ⊣ U) (h : Supported a) (f : X ⟶ Y)
    (hf : IsIso ((derivedPull J K A U).map f)) :
    IsIso ((D (ρ L.op)).map ((T J).map f)) := by
  apply (NatIso.isIso_map_iff (sectionsOnOpen J K A a h) f).mp
  exact (T K).map_isIso ((derivedPull J K A U).map f)

omit [L.Full] [L.Faithful] [L.IsContinuous K J] [U.IsContinuous J K] [RepresentablyFlat U] in
theorem select_in_image (x : I ⥤ Cᵒᵖ) (y : I ⥤ Bᵒᵖ) (e : x ≅ y ⋙ L.op)
    {P Q : DerivedCategory (Cᵒᵖ ⥤ V)} (d : P ⟶ Q)
    (hd : IsIso ((D (ρ L.op)).map d)) : IsIso ((D (ρ x)).map d) := by
  apply (NatIso.isIso_map_iff (derivedIso
    ((Functor.whiskeringLeft _ _ V).mapIso e)) d).mpr
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso (ρ L.op) (ρ y)) d).mp
  exact (D (ρ y)).map_isIso ((D (ρ L.op)).map d)

omit [L.Full] [L.Faithful] [L.IsContinuous K J] [U.IsContinuous J K] [RepresentablyFlat U] in
def chartIso (a : L ⊣ U) (h : Supported a) (x : I ⥤ Cᵒᵖ)
    (hx : ∀ i, ∃ Y, Nonempty ((x.obj i).unop ⟶ L.obj Y)) : x ≅ (x ⋙ U.op) ⋙ L.op := by
  let k : x ⟶ (x ⋙ U.op) ⋙ L.op := Functor.whiskerLeft x (NatTrans.op a.counit)
  have hk : IsIso k := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ k ?_
    intro i
    obtain ⟨Y, ⟨g⟩⟩ := hx i
    have := h g
    exact inferInstanceAs (IsIso ((a.counit.app (x.obj i).unop).op))
  exact asIso k

open PointwiseEta

theorem sectionsAcross_open (a : L ⊣ U) (h : Supported a)
    (x : I ⥤ Cᵒᵖ) (hx : ∀ i, ∃ Y, Nonempty ((x.obj i).unop ⟶ L.obj Y))
    {Z : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (y : I ⥤ Bᵒᵖ) (k : x ⋙ U.op ⟶ y) [IsIso k]
    (f : X ⟶ (derivedPush J K A U).obj Z)
    (hf : IsIso ((derivedPull J K A U).map f)) :
    IsIso (sectionsAcross J K U x y k f) := by
  have : IsIso (moveOpen A U x y k) := by apply forward_isIso
  have hd := select_in_image x _ (chartIso a h x hx) _ (restrict_map J K a h f hf)
  unfold sectionsAcross across
  rw [Functor.map_comp]
  refine IsIso.comp_isIso' (IsIso.comp_isIso' hd ?_) ?_
  · apply Functor.map_isIso
  · exact ((asIso (moveOpen A U x y k)).app _).isIso_hom

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
