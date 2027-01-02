module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Augmentation

/-!
# Evaluating the Čech comparison on one member of a family

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluation preserves the coproducts in each
total degree. We compare the maps of complexes before localizing, then cancel
the isomorphisms coming from the degree-zero model and Čech descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial ComplexShape HomologicalComplex₂.TotalMap

attribute [local instance] HasDerivedCategory.standard

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ch" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Total

variable {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y]
    (F : X ⥤ Y) [F.Additive]
    [∀ x : CosimplicialObject (Ch X), (cechDouble.obj x).HasTotal (up ℤ)]
    [∀ y : CosimplicialObject (Ch Y), (cechDouble.obj y).HasTotal (up ℤ)]
    [∀ x : CosimplicialObject (Ch X), (mapBicomplex F (cechDouble.obj x)).HasTotal (up ℤ)]

private theorem across_invertible (Z : CosimplicialObject (Ch X))
    [∀ n : ℤ, PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ⁻¹' {n})) F] :
    IsIso (totalAcross F Z) :=
  (HomologicalComplex₂.total.mapIso (K := cechDouble.obj (Z ⋙ ch F))
    (L := mapBicomplex F (cechDouble.obj Z))
    ((HomologicalComplex₂.flipFunctor _ _ _).mapIso (mapChains (ch F) Z)) (up ℤ) ≪≫
      totalIso (c₁₂ := up ℤ) F (cechDouble.obj Z)).isIso_hom

private theorem entry_ext (Z : CosimplicialObject (Ch Y)) {k : ℤ} {B : Y}
    {f g : (cechTotal.obj Z).X k ⟶ B}
    (h : ∀ (p : ℤ) (n : ℕ) (e : p + (n : ℤ) = k),
      entry Z p n k e ≫ f = entry Z p n k e ≫ g) : f = g := by
  refine HomologicalComplex₂.total.hom_ext (K := cechDouble.obj Z) (up ℤ) fun p q e => ?_
  by_cases hq : q < 0
  · exact (cechDouble_isZero Z p q hq).eq_of_src _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
  apply (cancel_epi (cechDoubleTerm Z p n).inv).mp
  erw [← Category.assoc, ← Category.assoc]
  exact h p n e

private theorem across_natural {Z U : CosimplicialObject (Ch X)} (g : Z ⟶ U) :
    cechTotal.map (Functor.whiskerRight g (ch F)) ≫ totalAcross F U =
      totalAcross F Z ≫ (ch F).map (cechTotal.map g) := by
  refine HomologicalComplex.hom_ext _ _ fun k => entry_ext (Z ⋙ ch F) fun p n e => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
    entry_map, Category.assoc, entry_across, ← Category.assoc, entry_across,
    Functor.mapHomologicalComplex_map_f, ← F.map_comp, entry_map, F.map_comp]
  rfl

end Total

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]

section Values

variable (N L : Ch (Cᵒᵖ ⥤ ModuleCat.{1} A)) (S : SimplicialObject C)

/-- The complex of values of `N` on each object of a simplicial nerve. -/
@[expose] def nerveValues : CosimplicialObject (Ch (ModuleCat.{1} A)) where
  obj n := (ch ((CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (S.rightOp.obj n))).obj N
  map σ := (NatTrans.mapHomologicalComplex
    ((CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{1} A)).map (S.rightOp.map σ)) (up ℤ)).app N
  map_id n := HomologicalComplex.hom_ext _ _ fun i => (S.rightOp ⋙ N.X i).map_id n
  map_comp σ τ := HomologicalComplex.hom_ext _ _ fun i => (S.rightOp ⋙ N.X i).map_comp σ τ

variable {N L} in
/-- A map of presheaf complexes evaluated at all the powers of the nerve. -/
@[expose] def nerveValuesMap (g : N ⟶ L) : nerveValues N S ⟶ nerveValues L S where
  app n := (ch ((CategoryTheory.evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (S.rightOp.obj n))).map g
  naturality _ _ σ := HomologicalComplex.hom_ext _ _ fun i => (g.f i).naturality (S.rightOp.map σ)

end Values

local notation "ev" d:max =>
  Functor.obj (CategoryTheory.evaluation (Opposite D) (ModuleCat A : Type 2)) (op d)

section Comparison

variable (N L : Ch (Cᵒᵖ ⥤ ModuleCat.{1} A)) (P : SimplicialObject (D ⥤ C)) (d : D)

variable {N L} in
/-- The component in simplicial degree `n` and complex degree `i` is evaluation at the
corresponding object of the family. -/
theorem nerveValuesMap_app (g : N ⟶ L) (n : SimplexCategory) (i : ℤ) :
    ((nerveValuesMap (nerveAt P d) g).app n).f i = (g.f i).app (op ((P.obj (op n)).obj d)) :=
  rfl

/-- Totalizing values on the nerve at `d` computes the value of the total complex. -/
def nerveValuesTotalIso :
    cechTotal.obj (nerveValues N (nerveAt P d)) ≅
      (ch (ev d)).obj (cechTotal.obj (nerveSections N P)) :=
  @asIso _ _ _ _ _ (across_invertible (ev d) (nerveSections N P))

/-- The forward comparison is the coproduct map induced by evaluation. -/
theorem nerveValuesTotalIso_def :
    (nerveValuesTotalIso N P d).hom = totalAcross (ev d) (nerveSections N P) := by rfl

variable {N L} in
/-- The comparison on complexes intertwines the two maps induced by `g`. -/
theorem nerveValuesTotalIso_naturality (g : N ⟶ L) :
    cechTotal.map (nerveValuesMap (nerveAt P d) g) ≫ (nerveValuesTotalIso L P d).hom =
      (nerveValuesTotalIso N P d).hom ≫ (ch (ev d)).map (cechTotal.map (nerveSectionsMap P g)) :=
  across_natural (ev d) (nerveSectionsMap P g)

end Comparison

section Inversion

private theorem inverts_square {X Y : Type*} [Category* X] [Category* Y] (W : X ⥤ Y)
    {B E U T : X} (f : B ⟶ E) (g : U ⟶ T) (i : B ≅ U) (j : E ≅ T)
    (h : f ≫ j.hom = i.hom ≫ g) : IsIso (W.map f) ↔ IsIso (W.map g) := by
  rw [← isIso_comp_right_iff _ (W.map j.hom), ← W.map_comp, h, W.map_comp,
    isIso_comp_left_iff]

private theorem inverts_after_iso {X Y : Type*} [Category* X] [Category* Y] (W : X ⥤ Y)
    {B L U : X} (i : B ≅ L) (f : L ⟶ U) : IsIso (W.map (i.hom ≫ f)) ↔ IsIso (W.map f) := by
  rw [W.map_comp, isIso_comp_left_iff]

variable {E : Type*} [Category* E]

private theorem inverts_evaluation (W : DerivedCategory (ModuleCat.{1} A) ⥤ E) (d : D)
    {B L : Ch (Dᵒᵖ ⥤ ModuleCat.{1} A)} (f : B ⟶ L) :
    IsIso (W.map ((ev d).mapDerivedCategory.map (Q.map f))) ↔
      IsIso (W.map (Q.map ((ch (ev d)).map f))) :=
  inverts_square W _ _ ((ev d).mapDerivedCategoryFactors.app B)
    ((ev d).mapDerivedCategoryFactors.app L) ((ev d).mapDerivedCategoryFactors.hom.naturality f)

open ProperPullback FormalLeg

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {P : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J : GrothendieckTopology C} {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (a : Augments P T) (h : CechCovering J T P)
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (HomologicalComplex.single _ (up ℤ) 0).obj M ⟶ R.presheaves)

private theorem inverts_sections (F : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{1} A) ⥤ E) :
    IsIso (F.map (mapToSections R a h g)) ↔
      IsIso (F.map (Q.map (cechTotal.map (nerveSectionsMap P g)))) := by
  rw [mapToSections, F.map_comp, isIso_comp_right_iff]
  exact (inverts_after_iso (Q ⋙ F) (degreeZeroTotal (nerveModules M P))
    (cechTotal.map ((nerveSingle M P).hom ≫ nerveSectionsMap P g))).trans
      (inverts_after_iso (cechTotal ⋙ Q ⋙ F) (nerveSingle M P) (nerveSectionsMap P g))

/-- Paper: Complete I.3.5.3.1, pp. 102–103. After derived evaluation at `d`, any functor
inverts the comparison with sections exactly when it inverts the localized total map
obtained by evaluating the representative `g` on the powers at `d`. -/
theorem mapToSections_value_iff (d : D) (W : DerivedCategory (ModuleCat.{1} A) ⥤ E) :
    IsIso (W.map ((ev d).mapDerivedCategory.map (mapToSections R a h g))) ↔
      IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap (nerveAt P d) g)))) := by
  refine (inverts_sections R a h g ((ev d).mapDerivedCategory ⋙ W)).trans ?_
  refine (inverts_evaluation W d (cechTotal.map (nerveSectionsMap P g))).trans ?_
  exact (inverts_square (Q ⋙ W) _ _
    (nerveValuesTotalIso _ P d) (nerveValuesTotalIso _ P d)
    (nerveValuesTotalIso_naturality P d g)).symm

end Inversion

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
