module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalComparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Evaluation

/-!
# Restriction of a strict diagram and décalage

Paper: Complete I.3.5.3.1, pp. 102–103. The map between strict
complexes after a change of index defines a single morphism in the derived
category of diagrams. Its image under décalage is computed by the two-entry
complex on the original rows.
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

section

variable {V : Type 2} [Category.{1} V] [Abelian V]
    {T U : I ⥤ CochainComplex V ℤ} {X Y : J ⥤ CochainComplex V ℤ}
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t

/-- Change of diagram on strict representatives, with its actual factorization. -/
@[expose] def strictArrow (a : k ⋙ T ⟶ X) :
    (D (ρ k)).obj (Q.obj (collectQ.obj T)) ⟶ Q.obj (collectQ.obj X) :=
  (φ (ρ k)).hom.app (collectQ.obj T) ≫ Q.map (collectQ.map a)

theorem strictArrow_square (a : T ⟶ U) (b : X ⟶ Y) (u : k ⋙ T ⟶ X) (v : k ⋙ U ⟶ Y)
    (e : u ≫ b = Functor.whiskerLeft k a ≫ v) :
    strictArrow k u ≫ Q.map (collectQ.map b) =
      (D (ρ k)).map (Q.map (collectQ.map a)) ≫ strictArrow k v := by
  have h : (D (ρ k)).map (Q.map (collectQ.map a)) ≫ (φ (ρ k)).hom.app (collectQ.obj U) =
      (φ (ρ k)).hom.app (collectQ.obj T) ≫ Q.map (collectQ.map (Functor.whiskerLeft k a)) :=
    (φ (ρ k)).hom.naturality (collectQ.map a)
  unfold strictArrow
  erw [Category.assoc, ← Category.assoc ((D (ρ k)).map _), h, Category.assoc]
  erw [← Q.map_comp, ← Q.map_comp, ← collectQ.map_comp u, ← collectQ.map_comp, e]

end

open Masullo.ADI.Scholze Masullo.Complete.EInfinity BEDecalage

section

variable {A : Type 1} [CommRing A] (x : A)
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "η" i:max => derived x i

private theorem reindex_fac (T : CochainComplex (I ⥤ V) ℤ) :
    (reindex x k).hom.app (Q.obj T) ≫ (η J).map ((φ (ρ k)).hom.app T) ≫
        (factor x J).hom.app ((H (ρ k)).obj T) =
      (D (ρ k)).map ((factor x I).hom.app T) ≫ (φ (ρ k)).hom.app ((resolved x I).obj T) := by
  have h := reindex_represents x k T
  rw [compFac_hom_app, compFac_hom_app] at h
  exact h.trans ((congrArg (_ ≫ ·) (Q.map_id _)).trans (Category.comp_id _))

private theorem reindex_strict (T : I ⥤ CochainComplex V ℤ) :
    (reindex x k).hom.app (Q.obj (collectQ.obj T)) ≫
        (η J).map ((φ (ρ k)).hom.app (collectQ.obj T)) ≫ (onStrict x (k ⋙ T)).hom =
      (D (ρ k)).map (onStrict x T).hom ≫ (φ (ρ k)).hom.app (collectQ.obj (T ⋙ etaComplex x)) := by
  have h : (D (ρ k)).map (Q.map (comparison x T)) ≫
        (φ (ρ k)).hom.app (collectQ.obj (T ⋙ etaComplex x)) =
      (φ (ρ k)).hom.app ((resolved x I).obj (collectQ.obj T)) ≫ Q.map (comparison x (k ⋙ T)) :=
    (φ (ρ k)).hom.naturality (comparison x T)
  change _ ≫ _ ≫ (factor x J).hom.app ((H (ρ k)).obj (collectQ.obj T)) ≫
      Q.map (comparison x (k ⋙ T)) =
    (D (ρ k)).map ((factor x I).hom.app (collectQ.obj T) ≫ Q.map (comparison x T)) ≫ _
  erw [← Category.assoc ((η J).map _), ← Category.assoc, reindex_fac, Category.assoc,
    (D (ρ k)).map_comp, Category.assoc, h]
  rfl

/-- Compatibility with a change of both diagram index and coefficients. -/
theorem strictArrow_eta {T : I ⥤ CochainComplex V ℤ} {U : J ⥤ CochainComplex V ℤ}
    (a : k ⋙ T ⟶ U) :
    (reindex x k).hom.app (Q.obj (collectQ.obj T)) ≫
        (η J).map (strictArrow k a) ≫ (onStrict x U).hom =
      (D (ρ k)).map (onStrict x T).hom ≫
        strictArrow k (T := T ⋙ etaComplex x) (Functor.whiskerRight a (etaComplex x)) := by
  unfold strictArrow
  erw [(η J).map_comp, Category.assoc, onStrict_natural x (T := k ⋙ T) a,
    ← Category.assoc ((η J).map _), ← Category.assoc, reindex_strict, Category.assoc]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
