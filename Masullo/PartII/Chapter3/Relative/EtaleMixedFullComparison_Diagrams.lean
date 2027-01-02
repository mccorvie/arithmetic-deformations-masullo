module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Span
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientDeRham

/-!
# Ordinary forms over the bundled finite ring

Complete II.3.5.2.2, pp. 189–190. Use the same projections as in
the polynomial calculation, with their codomains expressed in the
module categories of the perfect tower.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open AlgebraicGeometry CategoryTheory DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham
open AmbientForms (restrict)
open AlternatingRoof (onBase)
open DiagramRoof (sections plus arrow)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

section Values

variable (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- The single total diagram on the mixed charts. -/
@[expose] def middle :
    Chart (fibreStructure f C) ⥤ CochainComplex (ModuleCat.{u} (levelRing C a n)) ℕ :=
  (PolynomialRoof.totals g f).diagram C a n

/-- The ordinary forms diagram on the same charts. -/
@[expose] def ordinary (s : ChartSection C a.len n) :
    Chart (fibreStructure f C) ⥤ CochainComplex (ModuleCat.{u} (levelRing C a n)) ℕ :=
  AmbientChange.diagram f C a n s

/-- The ring projection. -/
@[expose] def rings : middle f C a n ⟶ AlternatingRoof.diagram f C a n :=
  PolynomialRoof.toRings f C a n

/-- The projection to ordinary forms. -/
@[expose] def deRham (s : ChartSection C a.len n) : middle f C a n ⟶ ordinary f C a n s :=
  PolynomialRoof.toForms f C a n s

/-- The ring projection is a quasi-isomorphism at every chart. -/
theorem rings_quasiIso (W : Chart (fibreStructure f C)) : QuasiIso ((rings f C a n).app W) :=
  PolynomialRoof.toRings_quasiIso f C a n W

/-- The ordinary projection is a quasi-isomorphism at every chart. -/
theorem deRham_quasiIso (s : ChartSection C a.len n) (W : Chart (fibreStructure f C)) :
    QuasiIso ((deRham f C a n s).app W) :=
  PolynomialRoof.toForms_quasiIso f C a n s W

end Values

/-- Ordinary forms on the lifted charts, with coefficients in the row ring. -/
@[expose] def forms (a : SimplexCategory) (s : ChartSection C a.len n) :
    Plus (ModuleCat.{u} (levelRing C a n)) :=
  sections (plus (ordinary f C a n s))

/-- The polynomial comparison over the bundled coefficient algebra. -/
@[expose] def nerveForms (a : SimplexCategory) (s : ChartSection C a.len n) :
    sections (plus (AlternatingRoof.diagram f C a n)) ≅ forms f a s :=
  span (rings f C a n) (deRham f C a n s) (rings_quasiIso f C a n) (deRham_quasiIso f C a n s)

section Orders

variable (a : SimplexCategory) (s : ChartSection C a.len n)

/-- Reduction in the polynomial diagram. -/
@[expose] def middleDown (h : r ≤ n) (C : Chart g) :
    middle f C a n ⟶ middle f C a r ⋙ restrict (levelMap C a h).hom.toRingHom :=
  (PolynomialRoof.totals g f).transition C a h

/-- Reduction in the diagram of ordinary forms. -/
@[expose] def ordinaryDown (h : r ≤ n) :
    ordinary f C a n s ⟶ ordinary f C a r (reduceSection a h s) ⋙
      restrict (levelMap C a h).hom.toRingHom :=
  AmbientChange.transition f a s h

/-- Derived restriction to the reduction of the chosen section. -/
@[expose] def down (h : r ≤ n) :
    forms f a s ⟶ (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus.obj
      (forms f a (reduceSection a h s)) :=
  arrow (X := ordinary f C a n s) (U := ordinary f C a r (reduceSection a h s))
    (𝟭 _) (levelMap C a h).hom.toRingHom (ordinaryDown f a s h)

end Orders

section Transport

variable (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len n) (v : ChartSection D b.len n)

/-- Transport in the polynomial diagram. -/
@[expose] def middleChange (n : ℕ+) :
    transport f t ⋙ middle f C a n ⟶ middle f D b n ⋙ restrict (onBase t θ n) :=
  (PolynomialRoof.totals g f).baseChange t θ (le_refl n)

/-- Transport of the ordinary forms for a compatible pair of lifts. -/
@[expose] def ordinaryChange
    (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    transport f t ⋙ ordinary f C a n s ⟶ ordinary f D b n v ⋙ restrict (onBase t θ n) where
  app W := (AmbientChange.baseChange f θ s v t (le_refl n) h).app W
  naturality _ _ τ := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((AmbientChange.baseChange f θ s v t (le_refl n) h).naturality τ) q) x

/-- The semilinear transport of forms over the given change of coefficient algebras. -/
@[expose] def change (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    forms f a s ⟶ (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus.obj
      (forms f b v) :=
  arrow (transport f t) (levelChange t θ n).hom.toRingHom
    (AlternatingRoof.retype (AlternatingRoof.changeRing t θ n) (ordinaryChange f t θ s v h))

end Transport

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
