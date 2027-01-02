module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRepresentatives
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocal

/-!
# Restriction of classes from a test with exact residue sequence
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison

attribute [local instance] HasDerivedCategory.standard

universe u


open Masullo.ADIV.Interpolation.NearbyCycles.Descent LiftConstants
open CategoryTheory Opposite

variable {p : Nat.Primes} [Fact p.val.Prime] {A B : CommRingCat.{u}}
    {a : A ⟶ A} {b : B ⟶ B}

local notation "H" => cohom
local notation "D" => sections p
local notation:max "M" r:arg => (Subtype.val p) ^ (r : ℕ)



theorem on_cohom {K L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : K ⟶ L) (hg : QuasiIso g) (n : ℤ) : IsIso ((H n).map g) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (cohom_bijective g hg n)

/-- The isomorphism from reduced locally constant integers to the
fixed classes, when the Artin–Schreier sequence is exact. -/
@[expose] def solubleIso (a : A ⟶ A) (ha : ∀ x, Sharp.modMap p.val a.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : A)) (he : (residueSequence p A).ShortExact) (r : ℕ) (n : ℤ) :
    (H n).obj ((red (M r)).obj ((D).obj A)) ≅ (H n).obj (raw A a (M r)) := by
  have h₁ := on_cohom _ (fromFunctions_quasi p A a ha hr he r) n
  have h₂ := on_cohom _ (toComplete_quasi p A a hr r) n
  exact @asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm

theorem soluble_unit (a : A ⟶ A) (ha : ∀ x, Sharp.modMap p.val a.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : A)) (he : (residueSequence p A).ShortExact) (r : ℕ) (n : ℤ) :
    (H n).map ((red (M r)).map (constant p A)) ≫ (solubleIso a ha hr he r n).hom =
      (H n).map (rawUnit A a (M r)) := by
  let u := toComplete p A a (M r)
  have hu := on_cohom u (toComplete_quasi p A a hr r) n
  apply (cancel_mono ((H n).map u)).mp
  have h : (solubleIso a ha hr he r n).hom ≫ (H n).map u =
      (H n).map (fromFunctions p A a ha (M r)) :=
    (assoc ((H n).map (fromFunctions p A a ha (M r))) (inv ((H n).map u)) _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id ((H n).map u))).trans (comp_id _))
  rw [assoc, h]
  exact (((H n).map_comp _ _).symm.trans ((congrArg (H n).map
    (rawUnit_square p A a ha (M r))).trans ((H n).map_comp _ _))).symm

theorem soluble_change (ha : ∀ x, Sharp.modMap p.val a.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : A)) (he : (residueSequence p A).ShortExact) (g : A ⟶ B) (h : a ≫ g = g ≫ b)
    (hb : ∀ x, Sharp.modMap p.val b.hom x = x ^ p.val)
    (hs : IsLeftRegular (p.val : B)) (r : ℕ) (n : ℤ) :
    (solubleIso a ha hr he r n).hom ≫ (H n).map (rawMap g h (M r)) =
      (H n).map ((red (M r)).map ((D).map g)) ≫ (H n).map (fromFunctions p B b hb (M r)) ≫
        inv ((H n).map (toComplete p B b (M r))) (I := on_cohom _ (toComplete_quasi p B b hs r) n) := by
  let u := toComplete p A a (M r)
  let v := toComplete p B b (M r)
  have hu := on_cohom u (toComplete_quasi p A a hr r) n
  have hv := on_cohom v (toComplete_quasi p B b hs r) n
  have hs₀ : (solubleIso a ha hr he r n).hom ≫ (H n).map u =
      (H n).map (fromFunctions p A a ha (M r)) :=
    (assoc ((H n).map (fromFunctions p A a ha (M r))) (inv ((H n).map u)) _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id ((H n).map u))).trans (comp_id _))
  apply (cancel_mono ((H n).map v)).mp
  rw [assoc, assoc, assoc, IsIso.inv_hom_id, comp_id]
  erw [← (H n).map_comp, complete_natural, (H n).map_comp, ← assoc, hs₀, ← (H n).map_comp,
    functions_natural p g h ha hb, (H n).map_comp]
  rfl

private theorem by_values {U W D₀ E : AddCommGrpCat.{u}} (m : ℕ)
    (f : U ⟶ W) (i : (H 0).obj ((red m).obj U) ⟶ D₀)
    (j : D₀ ⟶ E) (w : (H 0).obj ((red m).obj W) ⟶ E)
    (h : i ≫ j = (H 0).map ((red m).map f) ≫ w) {t s : U} (he : f t = f s) :
    j (i (scalarClass m U t)) = j (i (scalarClass m U s)) := by
  have e : scalarClass m U ≫ i ≫ j = f ≫ scalarClass m W ≫ w := by
    rw [h, ← assoc, scalar_natural, assoc]
  exact (ConcreteCategory.congr_hom e t).trans
    ((congrArg (scalarClass m W ≫ w) he).trans (ConcreteCategory.congr_hom e s).symm)

theorem soluble_constant (ha : ∀ x, Sharp.modMap p.val a.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : A)) (he : (residueSequence p A).ShortExact)
    (g : A ⟶ B) (h : a ≫ g = g ≫ b)
    (hb : ∀ x, Sharp.modMap p.val b.hom x = x ^ p.val)
    (hs : IsLeftRegular (p.val : B)) (r : ℕ)
    (t : (D).obj A) (z : ULift.{u+1} ℤ) (ht : (D).map g t = constant p B z) :
    (H 0).map (rawMap g h (M r)) ((solubleIso a ha hr he r 0).hom (scalarClass (M r) _ t)) =
      (H 0).map (rawMap g h (M r)) ((H 0).map (rawUnit A a (M r)) (scalarClass (M r) _ z)) := by
  have h₁ := by_values (M r) ((D).map g) _ _ _
    (soluble_change ha hr he g h hb hs r 0) (s := constant p A z) (t := t) ht
  refine h₁.trans (congrArg ((H 0).map (rawMap g h (M r))) ?_)
  have h₂ := ConcreteCategory.congr_hom (scalar_natural (M r) (constant p A)) z
  exact (congrArg (solubleIso a ha hr he r 0).hom h₂.symm).trans
    (ConcreteCategory.congr_hom (soluble_unit a ha hr he r 0) (scalarClass (M r) _ z))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
