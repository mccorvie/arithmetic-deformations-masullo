module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Restrict

/-!
# Change of diagrams on the terms of the extensions by zero
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory DerivedCategory HomologicalComplex VerticalTotal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v w
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

section

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
  [Abelian C] [Abelian D] [Abelian B] (F : C ⥤ B) (G : D ⥤ B) [F.Additive] [G.Additive]
  (X : CochainComplex C ℕ) (Y : CochainComplex D ℕ)

theorem extend_coefficients
    (t : (F.mapHomologicalComplex (.up ℕ)).obj X ⟶ (G.mapHomologicalComplex (.up ℕ)).obj Y)
    {n : ℕ} {m : ℤ} (e : (emb).f n = m) :
    F.map (X.extendXIso emb e).hom ≫ t.f n =
      ((mapHomologicalComplexExtendIso F X emb).inv ≫ extendMap t emb ≫
        (mapHomologicalComplexExtendIso G Y emb).hom).f m ≫ G.map (Y.extendXIso emb e).hom := by
  have he := congrArg (fun z ↦ z.f m) (mapHomologicalComplexExtendIso F X emb).hom_inv_id
  rw [comp_f, id_f, mapHomologicalComplexExtendIso_hom_f F X _ e] at he
  rw [comp_f, extendMap_mapHomologicalComplexExtendIso_f G Y t _ e]
  rw [← cancel_epi ((((F.mapHomologicalComplex (.up ℕ)).obj X).extendXIso emb e).hom ≫
      F.map (X.extendXIso emb e).inv)]
  simp only [← Category.assoc, he, Category.id_comp]
  simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id]
  rw [← Category.assoc (F.map _), ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  erw [Category.comp_id]

end

variable {K L : Type v} [Category.{u} K] [Category.{u} L]
  {J : Type w} [Category.{u} J] {R S : Type u} [CommRing R] [CommRing S]
  {X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ} {Y : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {Z : J ⥤ K} {V : J ⥤ L} (w : L ⥤ K) (σ : R →+* S)

local notation "rN" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℕ)

theorem change_degree (t : w ⋙ X ⟶ Y ⋙ (rN)) {n : ℕ} {m : ℤ} (e : (emb).f n = m) (i : L) :
    ((degreewise.obj X).extendXIso emb e).hom.app (w.obj i) ≫ (t.app i).f n =
      ((change w σ t).hom.f m).app i ≫ (ModuleCat.restrictScalars σ).map
        (((degreewise.obj Y).extendXIso emb e).hom.app i) :=
  NatTrans.congr_app (extend_coefficients (pullDiagram w R) (restrictDiagram σ L)
    (degreewise.obj X) (degreewise.obj Y) (transpose w σ t) e) i

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
