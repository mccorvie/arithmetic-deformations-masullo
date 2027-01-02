module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Identification

/-!
# Detection over the enlarged period ring

Paper: Complete I.3.5.3.1, pp. 102–103. Restriction along the universe lift reflects isomorphisms. Use it on the two arrows separately, with the canonical comparison for décalage and the presentation of formal sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open GlobalComparison


section

variable {A B : Type*} [Category* A] [Category* B] (f : A ⥤ B)

theorem reflects (g : B ⥤ A) (e : f ⋙ g ≅ 𝟭 A) : f.ReflectsIsomorphisms := by
  have := reflectsIsomorphisms_of_iso e.symm
  exact reflectsIsomorphisms_of_comp f g

theorem left [f.ReflectsIsomorphisms] (a : A ⥤ A) (b : B ⥤ B)
    (e : f ⋙ b ≅ a ⋙ f) {X Y : A} (m : X ⟶ Y) (h : IsIso (b.map (f.map m))) :
    IsIso (a.map m) := by
  have hj : IsIso (f.map (a.map m)) := by
    change IsIso ((a ⋙ f).map m)
    rw [← NatIso.naturality_2 e.symm m]
    change IsIso (e.inv.app X ≫ b.map (f.map m) ≫ e.hom.app Y)
    infer_instance
  exact isIso_of_reflects_iso _ f

theorem right [f.ReflectsIsomorphisms] {P Q : B} {X Y : A}
    (m : X ⟶ Y) (a : P ⟶ Q) (b : Q ≅ f.obj Y) (d : P ≅ f.obj X)
    (e : a ≫ b.hom = d.hom ≫ f.map m) (h : IsIso a) : IsIso m := by
  have hj : IsIso (f.map m) := by
    rw [← d.inv_hom_id_assoc (f.map m), ← e]
    infer_instance
  exact isIso_of_reflects_iso _ f

end

variable (R : Type) [CommRing R]
local notation "Lower" => ModuleCat.restrictScalars (largeUp R)
local notation "D" F:max => Functor.mapDerivedCategory F

theorem reflectsLower :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory.ReflectsIsomorphisms :=
  reflects _ _ (scalarCancellation R)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
