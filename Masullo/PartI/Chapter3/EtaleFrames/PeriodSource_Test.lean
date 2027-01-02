module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Bounded
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Resolved
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Terminal

/-!
# Reading completion through the outer limit

Take the unit on all four rows. If the completed augmentation satisfies
descent then the original augmented fraction presents the completion
of the base. No commutation of completion with an infinite totalization
is assumed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)
local notation "C₀" => derivedCompletionFunctor R b
local notation "η" => derivedCompletionUnit R b

open Masullo.Complete.EInfinity Holim Holim.Detection
local notation "Ch" => CochainComplex M ℤ
local notation "N" => (ModuleCat R : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (U)
local notation "VL" => CategoryTheory.Functor.mapHomologicalComplex (U) (ComplexShape.up ℤ)
local notation "big" => test I R

open CechLimit
local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom R b)
local notation "u" => cechHomResolvedUnit R b
local notation "Cn" => (Functor.const I : Ch ⥤ I ⥤ Ch)
local notation "C(" X ")" => Functor.obj (Cn) X
local notation "w(" a ")" => Functor.whiskerRight a (F)
local notation "s(" a ")" => Functor.whiskerLeft a (u)

variable {j : I}

@[expose] def constantIso (h : IsTerminal j) :
    Q ⋙ L ≅ Cn ⋙ big :=
  (U).mapDerivedCategoryFactors ≪≫ Functor.isoWhiskerLeft (VL) (Restriction.repeatIso R h)

@[expose] def constantCompleted (h : IsTerminal j) (X : Ch) :
    (L).obj ((C₀).obj (Q.obj X)) ≅ (big).obj (C(X) ⋙ F) :=
  (L).mapIso ((resolutionIso b).app X).symm ≪≫ (constantIso (R := R) h).app _ ≪≫
    (big).mapIso (Functor.constComp I X (F)).symm

theorem constant_unit (h : IsTerminal j) (X : Ch) :
    (L).map ((η).app (Q.obj X)) ≫ (constantCompleted b h X).hom =
      ((constantIso (R := R) h).app X).hom ≫ (big).map s(C(X)) := by
  have he : (η).app (Q.obj X) ≫ ((resolutionIso b).app X).inv =
      Q.map ((u).app X) := (Iso.comp_inv_eq _).mpr (resolution_unit b X).symm
  erw [constantCompleted, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    ← (L).map_comp, he]
  have e : (Cn).map ((u).app X) ≫ (Functor.constComp I X (F)).inv = s(C(X)) := by
    refine NatTrans.ext (funext fun i => ?_)
    exact Category.comp_id _
  erw [Iso.trans_hom, ← Category.assoc, (constantIso (R := R) h).hom.naturality,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc, ← (big).map_comp, e]
  rfl

section

private theorem through {C D₂ : Type*} [Category* C] [Category* D₂]
    {A Y Z B : C} {v w : D₂} (T : C ⥤ D₂) (F₂ : C ⥤ C) (t : 𝟭 C ⟶ F₂)
    (a : A ⟶ Y) (l : Z ⟶ Y) (r : Z ⟶ B)
    (i : v ≅ T.obj A) (k : w ≅ T.obj (F₂.obj A)) (f : v ⟶ w)
    (hi : f ≫ k.hom = i.hom ≫ T.map (t.app A))
    (hl : IsIso (T.map l)) (ha : IsIso (T.map (F₂.map a)))
    (hs : IsIso (T.map (F₂.map l))) (hr : IsIso (T.map (F₂.map r)))
    (hb : IsIso (T.map (t.app B))) :
    ∃ e : w ≅ T.obj B, f ≫ e.hom = i.hom ≫ T.map a ≫ inv (T.map l) ≫ T.map r := by
  have natural {x y} (m : x ⟶ y) :
      T.map (t.app x) ≫ T.map (F₂.map m) = T.map m ≫ T.map (t.app y) := by
    rw [← T.map_comp, ← t.naturality, Functor.id_map, T.map_comp]
  have mid : T.map (t.app Y) ≫ inv (T.map (F₂.map l)) =
      inv (T.map l) ≫ T.map (t.app Z) := by
    apply (cancel_epi (T.map l)).mp
    rw [← Category.assoc, ← natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  refine ⟨k ≪≫ asIso (T.map (F₂.map a)) ≪≫ (asIso (T.map (F₂.map l))).symm ≪≫
    asIso (T.map (F₂.map r)) ≪≫ (asIso (T.map (t.app B))).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, hi, Category.assoc, ← Category.assoc (T.map (t.app A)), natural,
    Category.assoc, ← Category.assoc (T.map (t.app Y)), mid, Category.assoc,
    ← Category.assoc (T.map (t.app Z)), natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

variable {X : CochainComplex (ModuleCat.{0} R) ℤ}
variable {Y Z B : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem test_completion (h : IsTerminal j) (a : C(X) ⟶ Y) (l : Z ⟶ Y) (r : Z ⟶ B)
    (hl : ∀ i, QuasiIso (l.app i)) (hr : ∀ i, Presents b (Q.map (r.app i)))
    (ha : IsIso ((big).map w(a))) :
    letI := test_iso l hl
    ∃ e : (L).obj ((C₀).obj (Q.obj X)) ≅ (big).obj B,
      (L).map ((η).app (Q.obj X)) ≫ e.hom =
        ((constantIso (R := R) h).app X).hom ≫ (big).map a ≫ inv ((big).map l) ≫ (big).map r := by
  let H := (Functor.whiskeringRight I _ _).obj (F)
  let t : 𝟭 _ ⟶ H :=
    { app d := s(d)
      naturality _ _ v := NatTrans.ext (funext fun i => (u).naturality (v.app i)) }
  have hq (i) : QuasiIso (w(l).app i) := by
    have := hl i
    exact cechHomResolved_quasiIso R b (l.app i)
  exact through (big) H t a l r ((constantIso (R := R) h).app X) (constantCompleted b h X)
    _ (constant_unit b h X) (test_iso l hl) ha (test_iso w(l) hq)
    (test_iso w(r) (fun i => resolved_quasi (hr i)))
    (test_iso s(B) (fun i => target_quasi (hr i)))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
