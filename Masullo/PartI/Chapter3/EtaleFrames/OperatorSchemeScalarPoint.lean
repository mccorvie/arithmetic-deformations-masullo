module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAtTop

/-!
# Restriction of scalars on a single component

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
variable {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "V" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "W" w:max => Functor.obj (Functor.whiskeringLeft _ _ N) w
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "low" => H (ModuleCat.restrictScalars ψ.toRingHom : V ⥤ N)

open CoverRows
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
local notation "L" => (ModuleCat.restrictScalars ψ.toRingHom : V ⥤ N)
local notation "e" i:max => Functor.obj (CategoryTheory.evaluation _ V) i
local notation "f" i:max => Functor.obj (CategoryTheory.evaluation _ N) i

/-- Evaluation commutes with the actual scalar restriction on the entire diagram. -/
@[expose] def scalarAt (i : I) :
    D (E I) ⋙ D (f i) ≅ D (e i) ⋙ D L :=
  cmp (E I) (f i) ≪≫ (cmp (e i) L).symm

theorem scalarAt_composition (i : J) (Y : DerivedCategory (I ⥤ V)) :
    (D (f i)).map ((scalarExchange ψ k).hom.app Y) ≫
      (scalarAt ψ i).hom.app ((D (P k)).obj Y) ≫
      (D L).map ((cmp (P k) (e i)).hom.app Y) =
    (cmp (W k) (f i)).hom.app ((D (E I)).obj Y) ≫
      (scalarAt ψ (k.obj i)).hom.app Y := by
  change (D (f i)).map ((cmp (E I) (W k)).hom.app Y ≫ (cmp (P k) (E J)).inv.app Y) ≫
      ((cmp (E J) (f i)).hom.app _ ≫ (cmp (e i) L).inv.app _) ≫ _ =
    _ ≫ (cmp (E I) (W k ⋙ f i)).hom.app _ ≫ (cmp (P k ⋙ e i) L).inv.app _
  erw [Functor.map_comp, Category.assoc, Category.assoc ((cmp (E J) (f i)).hom.app _)]
  apply (cancel_mono ((cmp (P k ⋙ e i) L).hom.app Y)).mp
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    compAssoc (P k), Iso.inv_hom_id_app_assoc,
    ← compAssoc (P k) (E J) (f i), ← (D (f i)).map_comp_assoc ((cmp (P k) (E J)).inv.app Y),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    compAssoc (E I), Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

theorem scalarAt_factor (i : I) (K : Ch (I ⥤ V)) {Y : DerivedCategory (I ⥤ V)}
    (b : Q.obj K ⟶ Y) :
    (φ (f i)).inv.app ((H (E I)).obj K) ≫
        (D (f i)).map ((φ (E I)).inv.app K ≫ (D (E I)).map b) ≫
        (scalarAt ψ i).hom.app Y =
      (φ L).inv.app ((H (e i)).obj K) ≫ (D L).map ((φ (e i)).inv.app K ≫ (D (e i)).map b) := by
  apply (cancel_mono ((cmp (e i) L).hom.app Y)).mp
  erw [Category.assoc, Category.assoc, scalarAt, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc ((cmp (E I) (f i)).hom.app _), Iso.inv_hom_id_app, Category.comp_id,
    factor_comp_value (E I) (f i), Category.assoc, factor_comp_value (e i) L]
  rfl

theorem scalarAt_column (i : I) (T : I ⥤ Ch V) (U : I ⥤ Ch N) (a : U ⟶ T ⋙ low)
    {Y : DerivedCategory (I ⥤ V)} (b : Q.obj (collectQ.obj T) ⟶ Y) :
    (collectQEval U i).inv ≫
      (D (f i)).map (Q.map (collectQ.map a) ≫
        (φ (E I)).inv.app (collectQ.obj T) ≫ (D (E I)).map b) ≫ (scalarAt ψ i).hom.app Y =
    Q.map (a.app i) ≫ (φ L).inv.app (T.obj i) ≫
      (D L).map ((collectQEval T i).inv ≫ (D (e i)).map b) := by
  erw [(D (f i)).map_comp (Q.map (collectQ.map a)), Category.assoc,
    ← Category.assoc (collectQEval U i).inv, factor_natural (f i) (collectQ.map a),
    Category.assoc, scalarAt_factor ψ i (collectQ.obj T) b]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
