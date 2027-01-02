module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineFunctorialityPolynomial
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineFunctorialitySite
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Path
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_DeRham
import Masullo.PartII.Chapter2.Globalisation.Functoriality_Descent

/-! # Naturality of the affine crystalline comparison

Complete II.2.3.2.1, pp. 166–167. Descend the maps of resolutions used in
`fac_classical_natural`, retaining their formulas on every presentation.
The intermediate object is derived global sections on the small crystalline
site, with pullback induced by change of closed ring. The first square uses
the polynomial map of completed PD envelopes, even for a target presentation
which does not name the images of the generators.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.AffineCrystallineFunctoriality
open CategoryTheory AlgebraicGeometry FactorialNerve
attribute [local instance] HasDerivedCategory.standard
universe u

section

/-- Paper: Complete II.2.3.2.1, pp. 166–167. Small crystalline sections
over the zero PD base as a functor on smooth affine algebras. -/
@[expose] def smallSite (B : Type u) [CommRing B] :
    SmoothAlgebra B ⥤ DerivedCategory (ModuleCat.{u+1} B) where
  obj R := DerivedCategory.Plus.ι.obj
    (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B R.ring))))
  map f := pullback f
  map_id := pullback_id
  map_comp := pullback_comp

private def toSite (B : Type u) [CommRing B] : crystallineDiagram B ≅ smallSite B :=
  NatIso.ofComponents siteComparison (fun f => site_square f)

private theorem paste {C : Type*} [Category* C] {X Y Z U V W : C}
    {x : X ⟶ U} {y : Y ⟶ V} {z : Z ⟶ W} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : U ⟶ V} {b : V ⟶ W} (h : x ≫ a = f ≫ y) (i : y ≫ b = g ≫ z) :
    x ≫ a ≫ b = (f ≫ g) ≫ z := by rw [← Category.assoc, h, Category.assoc, i, Category.assoc]

end

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "B" => A ⧸ G.I
local notation "P" => Presentation.projection (A ⧸ G.I)
local notation "K" => reduced N k

section
private theorem represented_iso {S : Type u} [CommRing S]
    {X L : CochainComplex (ModuleCat.{u + 1} S) ℕ} (f : X ⟶ L) :
    IsIso (representedBy.map f) ↔ QuasiIso f := by
  change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) ↔ _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]

private def derivedComparison (D : SmoothAlgebra B ⥤ CochainComplex (ModuleCat.{u+1} B) ℕ)
    (v : ∀ V : Presentation B, (K).obj V ⟶ D.obj V.R)
    (hq : ∀ V, QuasiIso (v V))
    (hn : ∀ {V W : Presentation B} (g : V ⟶ W),
      representedBy.map ((K).map g) ≫ representedBy.map (v W) =
        representedBy.map (v V) ≫ representedBy.map (D.map g.base))
    (hc : G.IsICrystalline) :
    reducedPresentations N k ≅ (P) ⋙ D ⋙ representedBy :=
  NatIso.ofComponents (fun V =>
    have : IsIso (presentationReduction N k V ≫ representedBy.map (v V)) :=
      IsIso.comp_isIso' (presentationReduction_isIso N k V hc)
        ((represented_iso _).mpr (hq V))
    @asIso _ _ _ _ _ this) (by
      intro V W g
      exact paste (reduction_square N k g) (hn g))

private def crystalline (hc : G.IsICrystalline) :
    reducedPresentations N k ≅ (P) ⋙ crystallineDiagram B :=
  derivedComparison N k (SmoothAlgebra.toAlgebra B ⋙ thickeningAlgebras ⋙ algebraCochains)
    (toCrystalline N k hc) (toCrystalline_quasiIso N k hc) (toCrystalline_natural N k hc) hc

private def forms (hc : G.IsICrystalline) :
    reducedPresentations N k ≅ (P) ⋙ formsDiagram B :=
  derivedComparison N k (SmoothAlgebra.toAlgebra B ⋙ liftedForms)
    (deRham N k hc) (deRham_quasiIso N k hc) (deRham_natural N k hc) hc

/-- The filtered-colimit arrow is invertible at every presentation. -/
theorem unit_iso (hc : G.IsICrystalline) :
    ∀ V, IsIso ((reducedUnit N k).app V) := by
  obtain ⟨_,_,h,_⟩ := fac_classical_natural N k hc
  exact h

end

/-- Paper: Complete II.2.3.2.1, pp. 166–167. Polynomial substitution on
the reduced presentation depends only on the affine map. The formula works
for every pair of generating sets, including different sets over the same ring. -/
theorem action_formula (hc : G.IsICrystalline) {V W : Presentation B} {f : V.R ⟶ W.R}
    (p : PolynomialLift (V := V) (W := W) f) :
    polynomialAction N k hc p = (reducedUnit N k).app V ≫
      (reducedAffine N k).map f ≫ (@asIso _ _ _ _ _ (unit_iso N k hc W)).inv := by
  let i := @asIso _ _ _ _ _ (unit_iso N k hc W)
  exact ((i.eq_comp_inv).mpr (polynomial_square N k hc p)).trans (Category.assoc _ _ _)

/-- Substitutions over isomorphisms are invertible, including introduction
or elimination of redundant generators over an identity map. -/
theorem action_isIso (hc : G.IsICrystalline) {V W : Presentation B} {f : V.R ⟶ W.R} [IsIso f]
    (p : PolynomialLift (V := V) (W := W) f) :
    IsIso (polynomialAction N k hc p) := by
  rw [action_formula]
  exact IsIso.comp_isIso' (unit_iso N k hc V)
    (IsIso.comp_isIso' ((reducedAffine N k).map_isIso f)
      (@asIso _ _ _ _ _ (unit_iso N k hc W)).isIso_inv)

/-- Paper: Complete II.2.3.2.1, pp. 166–167. The three consecutive
equivalences commute with all affine maps and every polynomial substitution
over them. For each presentation the composites are the specified evaluation
on PD thickenings and the comparison with forms. -/
theorem affine_specialization (hc : G.IsICrystalline) :
    ∃ (e : reducedAffine N k ≅ smallSite B) (d : smallSite B ≅ formsDiagram B),
      (∀ V, IsIso ((reducedUnit N k).app V)) ∧
      (∀ {V W : Presentation B} (g : V ⟶ W),
        (reducedPresentations N k).map g ≫ (reducedUnit N k).app W =
          (reducedUnit N k).app V ≫ (reducedAffine N k).map g.base) ∧
      (∀ {V W : Presentation B} {f : V.R ⟶ W.R}
          (p : PolynomialLift (V := V) (W := W) f),
        polynomialAction N k hc p ≫ (reducedUnit N k).app W =
          (reducedUnit N k).app V ≫ (reducedAffine N k).map f) ∧
      (∀ {R S : SmoothAlgebra B} (f : R ⟶ S),
        (reducedAffine N k).map f ≫ e.hom.app S = e.hom.app R ≫ pullback f) ∧
      (∀ {R S : SmoothAlgebra B} (f : R ⟶ S),
        pullback f ≫ d.hom.app S = d.hom.app R ≫ (formsDiagram B).map f) ∧
      (∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R =
        (presentationReduction N k V ≫ representedBy.map (toCrystalline N k hc V)) ≫
          (siteComparison V.R).hom) ∧
      ∀ V, (reducedUnit N k).app V ≫ e.hom.app V.R ≫ d.hom.app V.R =
        presentationReduction N k V ≫ representedBy.map (deRham N k hc V) := by
  let c := crystalline N k hc
  let z := forms N k hc
  have hu := unit_iso N k hc
  obtain ⟨a,ha⟩ := descend_comparison (reducedUnit N k) hu c
  obtain ⟨b,hb⟩ := descend_comparison c.hom (fun V => (c.app V).isIso_hom) z
  let e := a ≪≫ toSite B
  let d := (toSite B).symm ≪≫ b
  refine ⟨e,d,hu,fun g => (reducedUnit N k).naturality g,fun p => polynomial_square N k hc p,
    fun f => e.hom.naturality f,fun f => d.hom.naturality f,?_,?_⟩
  · intro V
    exact (Category.assoc _ (a.hom.app V.R) (siteComparison V.R).hom).symm.trans
      (congrArg (· ≫ (siteComparison V.R).hom) (ha V))
  · intro V
    change _ ≫ (a.hom.app V.R ≫ ((toSite B).app V.R).hom) ≫
      ((toSite B).app V.R).inv ≫ b.hom.app V.R = z.hom.app V
    rw [Category.assoc (a.hom.app V.R), Iso.hom_inv_id_assoc]
    exact (Category.assoc ((reducedUnit N k).app V) (a.hom.app V.R) (b.hom.app V.R)).symm.trans
      ((congrArg (· ≫ b.hom.app V.R) (ha V)).trans (hb V))

end Masullo.PartII.Chapter2.AffineCrystallineFunctoriality
