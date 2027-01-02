module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalArrow

/-!
# Restriction of scalars and strict representatives

Paper: Complete I.3.5.3.1, pp. 102–103. The isomorphism for
commuting restriction of scalars with reindexing agrees with the prescribed
factorizations of the strict complexes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits Opposite DerivedCategory
open FormalLeg.PushComposition PointwiseEta
attribute [local instance] HasDerivedCategory.standard
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "Ch" B:max => CochainComplex B ℤ

variable {I J : Type} [SmallCategory I] [SmallCategory J] (k : J ⥤ I)

open Masullo.Complete.EInfinity.CechLimit.Restriction

section

variable {C L B : Type 2} [Category.{1} C] [Category.{1} L] [Category.{1} B]
    [Abelian C] [Abelian L] [Abelian B] (F : C ⥤ L) (G : L ⥤ B)
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem exact_comp (X : Ch C) :
    (Functor.mapDerivedCategoryCompIso F G).hom.app (Q.obj X) ≫ (φ (F ⋙ G)).hom.app X =
      (D G).map ((φ F).hom.app X) ≫ (φ G).hom.app ((H F).obj X) := by
  have h := represents_comp F G X
  rw [compFac_hom_app] at h
  exact h.trans ((congrArg (_ ≫ ·) (Q.map_id _)).trans (Category.comp_id _))

end

variable {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "V" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "W" w:max => Functor.obj (Functor.whiskeringLeft _ _ N) w
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "low" => H (ModuleCat.restrictScalars ψ.toRingHom : V ⥤ N)

private theorem scalarExchange_fac (T : Ch (I ⥤ V)) :
    (scalarExchange ψ k).hom.app (Q.obj T) ≫
        (D (E J)).map ((φ (P k)).hom.app T) ≫ (φ (E J)).hom.app ((H (P k)).obj T) =
      (D (W k)).map ((φ (E I)).hom.app T) ≫ (φ (W k)).hom.app ((H (E I)).obj T) := by
  rw [← exact_comp (P k) (E J), ← exact_comp (E I) (W k)]
  unfold scalarExchange
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rfl

private theorem lowerSquare {B : Type*} [Category* B] {a b c d e f g : B}
    (p : a ≅ b) (q : e ≅ f) {s : a ⟶ c} {i : c ⟶ d} {j : d ⟶ g}
    {z : b ⟶ g} {l : d ⟶ e} {u : g ⟶ f}
    (h : s ≫ i ≫ j = p.hom ≫ z) (w : l ≫ q.hom = j ≫ u) :
    (z ≫ u) ≫ q.inv = p.inv ≫ s ≫ i ≫ l := by
  apply (cancel_mono q.hom).mp
  rw [Category.assoc _ q.inv, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, Category.assoc, w, ← Category.assoc i,
    ← Category.assoc s, h, Category.assoc, Iso.inv_hom_id_assoc]

/-- A strict map on large modules and its scalar restriction give compatible
arrows in the derived diagram categories. -/
theorem strictArrow_lower {T : I ⥤ CochainComplex V ℤ} {U : J ⥤ CochainComplex V ℤ}
    (a : k ⋙ T ⟶ U) :
    strictArrow k (T := T ⋙ low) (X := U ⋙ low) (Functor.whiskerRight a (low)) ≫
        (φ (E J)).inv.app (collectQ.obj U) =
      (D (W k)).map ((φ (E I)).inv.app (collectQ.obj T)) ≫
        (scalarExchange ψ k).hom.app (Q.obj (collectQ.obj T)) ≫
        (D (E J)).map (strictArrow k a) := by
  have h : (D (E J)).map (Q.map (collectQ.map a)) ≫ (φ (E J)).hom.app (collectQ.obj U) =
      (φ (E J)).hom.app ((H (P k)).obj (collectQ.obj T)) ≫
        Q.map (collectQ.map (Functor.whiskerRight a (low))) :=
    (φ (E J)).hom.naturality (collectQ.map a)
  unfold strictArrow
  rw [(D (E J)).map_comp]
  exact lowerSquare ((D (W k)).mapIso ((φ (E I)).app (collectQ.obj T)))
    ((φ (E J)).app (collectQ.obj U)) (scalarExchange_fac k ψ (collectQ.obj T)) h

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
