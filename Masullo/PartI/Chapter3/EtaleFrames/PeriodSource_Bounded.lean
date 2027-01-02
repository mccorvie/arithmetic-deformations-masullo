module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Family
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Diagram
import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark

/-!
# Comparing the two Čech limits for connective complexes

Truncation is functorial in the diagram. It is needed because the
singleton of a chain algebra uses the simplex resolution, which is
only quasi-isomorphic to a nonnegative complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits DerivedCategory DerivedCompletion CoherentChange
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "M" => (ModuleCat R : Type 1)

open Masullo.Complete.EInfinity Holim Holim.Detection
local notation "Ch" => CochainComplex M ℤ
local notation "N" => (ModuleCat R : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (U)
local notation "small" => (totalFunctor R I ⋙ Q)
local notation "Str" => (totalFunctor R I ⋙ Q ⋙ L)
local notation "big" => test I R

variable {X Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem test_iso (a : X ⟶ Y) (h : ∀ i, QuasiIso (a.app i)) : IsIso ((big).map a) :=
  large_inv (collectQ.map a) ((HomologicalComplex.quasiIso_iff_evaluation _).mpr h)

theorem strings_iso (a : X ⟶ Y) (h : ∀ i, QuasiIso (a.app i)) : IsIso ((small).map a) :=
  (isIso_Q_map_iff_quasiIso _ _).mpr (CechLimit.pointwise (R := CommRingCat.of R) a h)

@[expose] def positivePart (R : Type) [CommRing R] :
    CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj X := X.truncGE 0
  map f := CochainComplex.truncGEMap f 0
  map_id _ := HomologicalComplex.truncGEMap_id _ _
  map_comp _ _ := HomologicalComplex.truncGEMap_comp _ _ _

@[expose] def truncateAtZero (R : Type) [CommRing R] :
    𝟭 _ ⟶ positivePart R where
  app X := X.πTruncGE 0
  naturality _ _ f := (CochainComplex.πTruncGE_naturality f 0).symm

local notation "p₀" => positivePart R
local notation "q(" X ")" => Functor.whiskerLeft X (truncateAtZero R)

theorem bounded (X : I ⥤ Ch) (i : I) : ((X ⋙ p₀).obj i).IsStrictlyGE 0 :=
  inferInstanceAs (((X.obj i).truncGE 0).IsStrictlyGE 0)

theorem truncate_quasi (h : ∀ i, (X.obj i).IsGE 0) (i : I) :
    QuasiIso (q(X).app i) :=
  ((X.obj i).quasiIso_πTruncGE_iff 0).mpr (h i)

@[expose] def limitMark (X : I ⥤ Ch) (h : ∀ i, (X.obj i).IsGE 0) :
    (Str).obj X ≅ (big).obj X := by
  have ha := strings_iso q(X) (truncate_quasi h)
  have hb := test_iso q(X) (truncate_quasi h)
  exact (L).mapIso (asIso ((small).map q(X))) ≪≫
    Marks.component (X ⋙ p₀) (bounded X) ≪≫ (asIso ((big).map q(X))).symm

section

private theorem paste {C : Type*} [Category* C] {x y a d e f g i : C}
    (u : x ⟶ y) (v : a ⟶ d) (w : e ⟶ f) (t : g ⟶ i)
    (p : x ≅ a) (r : y ≅ d) (s : a ≅ e) (z : d ≅ f) (l : g ≅ e) (m : i ≅ f)
    (hu : u ≫ r.hom = p.hom ≫ v) (hv : v ≫ z.hom = s.hom ≫ w)
    (ht : t ≫ m.hom = l.hom ≫ w) :
    u ≫ (r ≪≫ z ≪≫ m.symm).hom = (p ≪≫ s ≪≫ l.symm).hom ≫ t := by
  apply (cancel_mono m.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ht, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hu, Category.assoc, hv]

end

theorem limitMark_natural (a : X ⟶ Y) (h : ∀ i, (X.obj i).IsGE 0)
    (k : ∀ i, (Y.obj i).IsGE 0) :
    (Str).map a ≫ (limitMark Y k).hom = (limitMark X h).hom ≫ (big).map a := by
  let f := Functor.whiskerRight a (p₀)
  have e : a ≫ q(Y) = q(X) ≫ f :=
    NatTrans.ext (funext fun i => (truncateAtZero R).naturality (a.app i))
  exact paste _ ((Str).map f) ((big).map f) _ _ _ _ _ _ _
    (CechLimit.Rows.pass_square (Str) e) (Marks.component_natural f (bounded X) (bounded Y))
    (CechLimit.Rows.pass_square (big) e)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
