module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Derived
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Squares

/-!
# From the finite rows to the ordinary de Rham diagrams

Complete II.3.5.2.2, pp. 189–190. The two legs of the polynomial
comparison and the normalized inclusion give a single comparison over
each actual finite coefficient ring. The two squares start with the
specified morphisms of rows.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open AlgebraicGeometry CategoryTheory DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham

universe u
attribute [local instance] HasDerivedCategory.standard

section Identity

open DiagramRoof (sections plus arrow)
open AmbientForms (restrict)

variable {R S : Type u} [CommRing R] [CommRing S]
  {K : Type (u+1)} [Category.{u} K]
  {M X Y : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {N U V : K ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  [EssentiallySmall.{u} K]

private theorem span_id (σ : R →+* S)
    (i : M ⟶ X) (j : M ⟶ Y) (a : N ⟶ U) (b : N ⟶ V)
    (hi : ∀ k, QuasiIso (i.app k)) (hj : ∀ k, QuasiIso (j.app k))
    (ha : ∀ k, QuasiIso (a.app k)) (hb : ∀ k, QuasiIso (b.app k))
    (s : M ⟶ N ⋙ restrict σ) (t : X ⟶ U ⋙ restrict σ)
    (r : Y ⟶ V ⋙ restrict σ)
    (h : i ≫ t = s ≫ Functor.whiskerRight a (restrict σ))
    (k : j ≫ r = s ≫ Functor.whiskerRight b (restrict σ)) :
    (span i j hi hj).hom ≫ arrow (X := Y) (U := V) (𝟭 K) σ r = arrow (X := X) (U := U) (𝟭 K) σ t ≫
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (span a b ha hb).hom :=
  span_square (𝟭 K) σ i j a b hi hj ha hb s t r h k

end Identity

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

/-- Paper: Complete II.3.5.2.2, p. 189. Comparison of the given normalized
row with the derived limit of the ordinary forms diagram for a single lift. -/
@[expose] def rowFormsIso (a : SimplexCategory) (s : ChartSection C a.len n) :
    rowComplex f C a n ≅ forms f a s :=
  AlternatingRoof.rowIso f C a n ≪≫ nerveForms f a s

section Orders

variable (a : SimplexCategory) (s : ChartSection C a.len n)

/-- The span of quasi-isomorphisms intertwines order reduction. -/
theorem nerveForms_down (h : r ≤ n) :
    (nerveForms f a s).hom ≫ down f a s h =
      DiagramRoof.arrow (X := AlternatingRoof.diagram f C a n) (U := AlternatingRoof.diagram f C a r)
        (𝟭 _) (levelMap C a h).hom.toRingHom (AlternatingRoof.down f C a h) ≫
        (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus.map
          (nerveForms f a (reduceSection a h s)).hom :=
  span_id (levelMap C a h).hom.toRingHom
    (rings f C a n) (deRham f C a n s) (rings f C a r) (deRham f C a r (reduceSection a h s))
    (rings_quasiIso f C a n) (deRham_quasiIso f C a n s)
    (rings_quasiIso f C a r) (deRham_quasiIso f C a r (reduceSection a h s))
    (middleDown f a h C) (AlternatingRoof.down f C a h) (ordinaryDown f a s h)
    (rings_down f a h C) (deRham_down f a s h)

/-- Paper: Complete II.3.5.2.2, p. 190. The actual row transition is
identified with restriction of forms, for every pair of orders. -/
theorem rowFormsIso_down (h : r ≤ n) :
    (rowFormsIso f a s).hom ≫ down f a s h =
      rowTransition f C a h ≫
        (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus.map
          (rowFormsIso f a (reduceSection a h s)).hom :=
  DiagramRoof.paste (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus
    (AlternatingRoof.rowIso f C a n) (AlternatingRoof.rowIso f C a r)
    (nerveForms f a s) (nerveForms f a (reduceSection a h s))
    (AlternatingRoof.rowIso_down f C a h) (nerveForms_down f a s h)

end Orders

section Transport

variable (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len n) (v : ChartSection D b.len n)
/-- The span intertwines transport over the chosen scalar map. -/
theorem nerveForms_change (h : v.hom.comp (baseChartMap t).toRingHom =
    (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    (nerveForms f a s).hom ≫ change f t θ s v h =
      DiagramRoof.arrow (transport f t) (levelChange t θ n).hom.toRingHom
        (AlternatingRoof.transportMap f t θ n) ≫
        (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus.map
          (nerveForms f b v).hom :=
  span_square_of_eq (transport f t) (AlternatingRoof.changeRing t θ n)
    (rings f C a n) (deRham f C a n s) (rings f D b n) (deRham f D b n v)
    (rings_quasiIso f C a n) (deRham_quasiIso f C a n s)
    (rings_quasiIso f D b n) (deRham_quasiIso f D b n v)
    (middleChange f t θ n) (AlternatingRoof.onNerve f t θ n) (ordinaryChange f t θ s v h)
    (rings_change f t θ n) (deRham_change f t θ s v h)

/-- Paper: Complete II.3.5.2.2, p. 190. The actual row base change is
identified with transport of ordinary forms. -/
theorem rowFormsIso_change (h : v.hom.comp (baseChartMap t).toRingHom = (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    (rowFormsIso f a s).hom ≫ change f t θ s v h =
      rowBaseChange f t θ n ≫
        (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus.map
          (rowFormsIso f b v).hom :=
  DiagramRoof.paste (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus
    (AlternatingRoof.rowIso f C a n) (AlternatingRoof.rowIso f D b n)
    (nerveForms f a s) (nerveForms f b v)
    (AlternatingRoof.rowIso_change f t θ n) (nerveForms_change f t θ s v h)

end Transport

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
