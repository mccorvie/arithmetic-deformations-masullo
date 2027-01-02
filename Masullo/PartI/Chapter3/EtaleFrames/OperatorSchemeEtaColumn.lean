module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Evaluation

/-!
# The value of a comparison from the pair complex

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation of the complex of pairs recovers the specific canonical identification with derived décalage, including the comparison from the functorial free resolution.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t

private theorem passEta {B C : Type*} [Category* B] [Category* C] (E : B ⥤ C)
    (P : B ⥤ B) (L : C ⥤ C) (s : P ⋙ E ≅ E ⋙ L)
    {U X Y Z : B} {T R W N : C} (r : P.obj X ≅ U) (d : E.obj U ≅ T)
    (e : E.obj X ≅ R) (f : L.obj R ≅ T) (g : X ⟶ Y) (b : P.obj Y ⟶ Z)
    (a : E.obj Y ⟶ W) (c : E.obj Z ⟶ N) (l : L.obj W ⟶ N)
    (hr : E.map r.hom ≫ d.hom = s.hom.app X ≫ L.map e.hom ≫ f.hom)
    (hb : E.map b ≫ c = s.hom.app Y ≫ L.map a ≫ l) :
    d.inv ≫ E.map (r.inv ≫ P.map g ≫ b) ≫ c =
      f.inv ≫ L.map (e.inv ≫ E.map g ≫ a) ≫ l := by
  have h : E.map (P.map g) ≫ s.hom.app Y = s.hom.app X ≫ L.map (E.map g) :=
    s.hom.naturality g
  rw [← cancel_epi d.hom, Iso.hom_inv_id_assoc, ← cancel_epi (E.map r.hom),
    ← E.map_comp_assoc, Iso.hom_inv_id_assoc, E.map_comp, Category.assoc, hb,
    reassoc_of% h, ← Category.assoc (E.map r.hom) d.hom, hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← L.map_comp_assoc e.hom, Iso.hom_inv_id_assoc, L.map_comp, Category.assoc]

local notation "E₀" i:max => D (ev i)
local notation "η" => derived x I
local notation "L" => moduleLEta x

theorem eta_column (T : I ⥤ CochainComplex V ℤ) (i : I)
    {Y Z : DerivedCategory (I ⥤ V)} {W N : DerivedCategory V}
    (g : Q.obj (collectQ.obj T) ⟶ Y) (b : (η).obj Y ⟶ Z)
    (a : (E₀ i).obj Y ⟶ W) (c : (E₀ i).obj Z ⟶ N) (l : (L).obj W ⟶ N)
    (hb : (E₀ i).map b ≫ c = (atRow x i).hom.app Y ≫ (L).map a ≫ l) :
    (collectQEval (T ⋙ etaComplex x) i).inv ≫
      (E₀ i).map ((onStrict x T).inv ≫ (η).map g ≫ b) ≫ c =
    (moduleLEtaFactors x).inv.app (T.obj i) ≫
      (L).map ((collectQEval T i).inv ≫ (E₀ i).map g ≫ a) ≫ l :=
  passEta (E₀ i) (η) (L) (atRow x i) (onStrict x T) (collectQEval _ i) (collectQEval T i)
    ((moduleLEtaFactors x).app (T.obj i)) g b a c l (onStrict_evaluation x T i) hb

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
