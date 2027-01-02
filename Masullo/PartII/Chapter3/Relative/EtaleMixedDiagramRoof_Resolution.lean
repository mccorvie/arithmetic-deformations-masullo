module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Compare

/-!
# Detecting restriction isomorphisms on resolutions

Use the unit of the derived functor at termwise injectives to test the
specified restriction on any pair of resolutions. The vertical map of
ordinary sections is the one obtained from the given comparison of complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory PerfectTower
open Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

private theorem pasting {D : Type*} [Category* D] {a b c d e f g k : D}
    (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (i : a ⟶ e) (s : e ⟶ f) (r : f ⟶ d)
    (p : g ⟶ e) (q : k ⟶ d) (w : g ⟶ k)
    [IsIso i] [IsIso z] [IsIso p] [IsIso q] [IsIso w]
    (h : (x ≫ y) ≫ z = i ≫ s ≫ r) (l : p ≫ s ≫ r = w ≫ q) :
    IsIso (x ≫ y) := by
  have : IsIso (p ≫ s ≫ r) := l.symm ▸ inferInstanceAs (IsIso (w ≫ q))
  have := IsIso.of_isIso_comp_left p (s ≫ r)
  have : IsIso ((x ≫ y) ≫ z) := h.symm ▸ inferInstanceAs (IsIso (i ≫ s ≫ r))
  exact IsIso.of_isIso_comp_right _ z

end

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (G : D ⥤ E) (L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (t : F ⟶ L ⋙ G)

local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "der(" H ")" => Functor.rightDerivedFunctorPlus H
local notation "unit(" H ")" => Functor.rightDerivedFunctorPlusUnit H

/-- A commutative square from a given restriction to a pair of injective models
detects invertibility of the derived restriction. -/
theorem transfer_of_resolutions {X P : CochainComplex.Plus C} {Y I : CochainComplex.Plus D}
    (a : cx(L).obj X ⟶ Y) (b : cx(L).obj P ⟶ I)
    (i : X ⟶ P) (j : Y ⟶ I) (hi : QuasiIso i.hom) (hj : QuasiIso j.hom)
    (hp : ∀ n, Injective (P.obj.X n)) (hI : ∀ n, Injective (I.obj.X n))
    (h : a ≫ j = cx(L).map i ≫ b)
    (hb : IsIso (t.mapCochainComplexPlus.app P ≫ cx(G).map b)) :
    IsIso ((transfer F G L t).app X ≫ der(G).map (Plus.Q.map a)) := by
  have hi₀ : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hi
  have hj₀ : IsIso (Plus.Q.map j) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hj
  have hp₀ := unit_isIso_of_injective F P hp
  have hI₀ := unit_isIso_of_injective G I hI
  refine pasting _ _ (der(G).map (Plus.Q.map j)) (der(F).map (Plus.Q.map i))
    ((transfer F G L t).app P) (der(G).map (Plus.Q.map b)) (unit(F).app P)
    (unit(G).app I) (Plus.Q.map (t.mapCochainComplexPlus.app P ≫ cx(G).map b)) ?_ ?_
  · have e : der(F).map (Plus.Q.map i) ≫ (transfer F G L t).app P =
        (transfer F G L t).app X ≫ der(G).map (Plus.Q.map (cx(L).map i)) :=
      (transfer F G L t).naturality i
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h, Functor.map_comp,
      Functor.map_comp, ← Category.assoc, ← e, Category.assoc]
  · have e : unit(G).app (cx(L).obj P) ≫ der(G).map (Plus.Q.map b) =
        Plus.Q.map (cx(G).map b) ≫ unit(G).app I :=
      ((unit(G)).naturality b).symm
    rw [← Category.assoc, transfer_unit, Category.assoc, e, Functor.map_comp, Category.assoc]

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
