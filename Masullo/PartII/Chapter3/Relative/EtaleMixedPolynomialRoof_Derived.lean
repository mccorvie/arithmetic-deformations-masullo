module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof_Diagrams
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Paste

/-!
# Comparison with ordinary forms after deriving the chart limit

Complete II.3.5.2.2, pp. 189–190. Both diagram maps are quasi-isomorphisms
before taking derived limits. The ring leg is inverted only after taking
derived sections.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof

open AlgebraicGeometry CategoryTheory DerivedCategory DiagramRoof
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

section Components

variable (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- The ring projection on derived sections. -/
@[expose] def ringsIso :
    sections (plus ((totals g f).diagram C a n)) ≅ sections (plus ((cochains g f).diagram C a n)) :=
  iso (toRings f C a n) (toRings_quasiIso f C a n)

/-- The projection to ordinary forms on derived sections. -/
@[expose] def formsIso (s : ChartSection C a.len n) :
    sections (plus ((totals g f).diagram C a n)) ≅ sections (plus (AmbientChange.diagram f C a n s)) :=
  iso (toForms f C a n s) (toForms_quasiIso f C a n s)

/-- Paper: Complete II.3.5.2.2, p. 189. The derived limit of the crystalline
nerve diagram computes the derived limit of ordinary forms on the lifted charts. -/
@[expose] def nerveIso (s : ChartSection C a.len n) :
    sections (plus ((cochains g f).diagram C a n)) ≅ sections (plus (AmbientChange.diagram f C a n s)) :=
  (ringsIso f C a n).symm ≪≫ formsIso f C a n s

end Components

variable {f} in
/-- Reduction in order as a derived arrow for either action. -/
@[expose] def actionDown (P : Action g f) (C : Chart g) (a : SimplexCategory) (h : r ≤ n) :
    sections (plus (P.diagram C a n)) ⟶
      (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus.obj
        (sections (plus (P.diagram C a r))) :=
  arrow (X := P.diagram C a n) (U := P.diagram C a r)
    (𝟭 _) (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom (P.transition C a h)

section Orders

variable (a : SimplexCategory) (s : ChartSection C a.len n)

/-- The order reduction on the lifted diagrams, after taking derived limits. -/
@[expose] def transition (h : r ≤ n) :
    sections (plus (AmbientChange.diagram f C a n s)) ⟶
      (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus.obj
        (sections (plus (AmbientChange.diagram f C a r (s.change (𝟙 C) (𝟙 a) h)))) :=
  arrow (X := AmbientChange.diagram f C a n s)
    (U := AmbientChange.diagram f C a r (s.change (𝟙 C) (𝟙 a) h))
    (𝟭 _) (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom (AmbientChange.transition f a s h)

/-- Order reduction on the two diagrams independent of the choice of lift. -/
theorem ringsIso_down (C : Chart g) (a : SimplexCategory) (h : r ≤ n) :
    (ringsIso f C a n).hom ≫ actionDown (cochains g f) C a h =
    actionDown (totals g f) C a h ≫
      (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus.map
        (ringsIso f C a r).hom :=
  iso_square (𝟭 _) (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom
    (toRings f C a n) (toRings f C a r) (toRings_quasiIso f C a n) (toRings_quasiIso f C a r)
    ((totals g f).transition C a h) ((cochains g f).transition C a h) (toRings_transition f C a h)

/-- Order reduction on the comparison with forms. -/
theorem formsIso_down (h : r ≤ n) :
    (formsIso f C a n s).hom ≫ transition f a s h =
      actionDown (totals g f) C a h ≫
        (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus.map
          (formsIso f C a r (s.change (𝟙 C) (𝟙 a) h)).hom :=
  iso_square (𝟭 _) (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom (toForms f C a n s) (toForms f C a r (s.change (𝟙 C) (𝟙 a) h))
    (toForms_quasiIso f C a n s) (toForms_quasiIso f C a r (s.change (𝟙 C) (𝟙 a) h))
    ((totals g f).transition C a h) (AmbientChange.transition f a s h) (toForms_transition f a s h)

/-- The comparison respects order reduction with the induced section. -/
theorem nerveIso_down (h : r ≤ n) :
    (nerveIso f C a n s).hom ≫ transition f a s h =
      actionDown (cochains g f) C a h ≫
        (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus.map
          (nerveIso f C a r (s.change (𝟙 C) (𝟙 a) h)).hom :=
  paste (ModuleCat.restrictScalars.{u} (baseTruncationMap (𝟙 C) (𝟙 a) h).toRingHom).mapDerivedCategoryPlus
    (ringsIso f C a n).symm (ringsIso f C a r).symm
    (formsIso f C a n s) (formsIso f C a r (s.change (𝟙 C) (𝟙 a) h))
    (DiagramRoof.reverse _ _ _ (ringsIso_down f C a h)) (formsIso_down f a s h)

end Orders

section Transport

variable (t : C ⟶ D) (θ : a ⟶ b)

/-- Transport on ordinary forms over compatible sections at any orders. -/
@[expose] def baseChange (hn : r ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection D b.len r)
    (h : v.hom.comp (baseChartMap t).toRingHom = ((baseTruncationMap t θ hn).toRingHom).comp s.hom) :
    sections (plus (AmbientChange.diagram f C a n s)) ⟶
      (ModuleCat.restrictScalars.{u} (baseTruncationMap t θ hn).toRingHom).mapDerivedCategoryPlus.obj
        (sections (plus (AmbientChange.diagram f D b r v))) :=
  arrow (transport f t) (baseTruncationMap t θ hn).toRingHom (AmbientChange.baseChange f θ s v t hn h)

/-- The diagram comparison on rings intertwines the transported maps. -/
theorem ringsIso_change (hn : r ≤ n) :
    (ringsIso f C a n).hom ≫ arrow (transport f t) (baseTruncationMap t θ hn).toRingHom ((cochains g f).baseChange t θ hn) =
      arrow (transport f t) (baseTruncationMap t θ hn).toRingHom ((totals g f).baseChange t θ hn) ≫
        (ModuleCat.restrictScalars.{u} (baseTruncationMap t θ hn).toRingHom).mapDerivedCategoryPlus.map (ringsIso f D b r).hom :=
  iso_square (transport f t) (baseTruncationMap t θ hn).toRingHom (toRings f C a n) (toRings f D b r)
    (toRings_quasiIso f C a n) (toRings_quasiIso f D b r)
    ((totals g f).baseChange t θ hn) ((cochains g f).baseChange t θ hn)
    (toRings_baseChange f t θ hn)

/-- Transport on the comparison with forms. -/
theorem formsIso_change (hn : r ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection D b.len r) (h : v.hom.comp (baseChartMap t).toRingHom = ((baseTruncationMap t θ hn).toRingHom).comp s.hom) :
    (formsIso f C a n s).hom ≫ baseChange f t θ hn s v h =
      arrow (transport f t) (baseTruncationMap t θ hn).toRingHom ((totals g f).baseChange t θ hn) ≫
        (ModuleCat.restrictScalars.{u} (baseTruncationMap t θ hn).toRingHom).mapDerivedCategoryPlus.map (formsIso f D b r v).hom :=
  iso_square (transport f t) (baseTruncationMap t θ hn).toRingHom (toForms f C a n s) (toForms f D b r v)
    (toForms_quasiIso f C a n s) (toForms_quasiIso f D b r v)
    ((totals g f).baseChange t θ hn) (AmbientChange.baseChange f θ s v t hn h)
    (toForms_baseChange f t θ hn s v h)

/-- Paper: Complete II.3.5.2.2, p. 190. Naturality over compatible lifts
for simultaneous changes of base, simplex and order. -/
theorem nerveIso_change (hn : r ≤ n)
    (s : ChartSection C a.len n) (v : ChartSection D b.len r) (h : v.hom.comp (baseChartMap t).toRingHom = ((baseTruncationMap t θ hn).toRingHom).comp s.hom) :
    (nerveIso f C a n s).hom ≫ baseChange f t θ hn s v h =
      arrow (transport f t) (baseTruncationMap t θ hn).toRingHom ((cochains g f).baseChange t θ hn) ≫
        (ModuleCat.restrictScalars.{u} (baseTruncationMap t θ hn).toRingHom).mapDerivedCategoryPlus.map (nerveIso f D b r v).hom :=
  paste (ModuleCat.restrictScalars.{u} (baseTruncationMap t θ hn).toRingHom).mapDerivedCategoryPlus
    (ringsIso f C a n).symm (ringsIso f D b r).symm
    (formsIso f C a n s) (formsIso f D b r v)
    (DiagramRoof.reverse _ _ _ (ringsIso_change f t θ hn)) (formsIso_change f t θ hn s v h)

end Transport

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof
