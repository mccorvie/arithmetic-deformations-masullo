module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Laurent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Nerve

/-!
# Naturality of the affine formula

Complete, Theorem II.3.8.4.1, p. 211. The explicit comparison of the sheaf-level fixed points with the
affine formula commutes with restriction along every map of affine charts over `X`, and with reduction
of the coefficients from `pʳ⁺¹` to `pʳ`. Hence the affine formula is a functor on affine charts with
values in the derived category, and the comparison is an isomorphism of functors.

An affine chart here contains a Čech–Alexander diagram and its Laurent localization. We do not assert
that every affine model over `X` has such data.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti AlgebraicTopology
open HomologicalComplex NearbyCech NearbyRoof
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

/-- Two composites with an isomorphism agree if their squares with its other factor agree. -/
theorem factor_square {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {c₁ : X₁ ⟶ Y₁} {c₂ : X₂ ⟶ Y₂}
    {t₁ : Y₁ ⟶ Z₁} {t₂ : Y₂ ⟶ Z₂} {d₁ : X₁ ⟶ Z₁} {d₂ : X₂ ⟶ Z₂} {x : X₁ ⟶ X₂} {y : Y₁ ⟶ Y₂} {z : Z₁ ⟶ Z₂}
    (h₁ : c₁ ≫ t₁ = d₁) (h₂ : c₂ ≫ t₂ = d₂) (hx : x ≫ d₂ = d₁ ≫ z) (hy : y ≫ t₂ = t₁ ≫ z)
    (hi : IsIso t₂) : x ≫ c₂ = c₁ ≫ y := by
  rw [← cancel_mono t₂, Category.assoc, Category.assoc, h₂, hx, hy, ← h₁, Category.assoc]

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}

section Maps

variable {R R' : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} {x : target P R ⟶ X}
  {x' : target P R' ⟶ X} {D : RelativeCech p R} {D' : RelativeCech p R'}
  {f : affineModel x' ⟶ affineModel x} (α : siteNerve x D ⟶ siteNerve x' D' ⋙ (siteMap f.down.left).op)
  {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen) (E' : RelativeLaurent D' o.gen)

/-- The map of affine Laurent complexes induced by a map of nerves. -/
@[expose] def affineRestriction : affineLaurentComplex E ⟶ affineLaurentComplex E' :=
  extendMap ((alternatingCofaceMapComplex AddCommGrpCat.{u}).map
    (Functor.whiskerRight (laurentChange α E E') (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u}))) embeddingUpNat

theorem affineRestriction_frob : affineLaurentFrobenius E ≫ affineRestriction α E E' =
    affineRestriction α E E' ≫ affineLaurentFrobenius E' := by
  let W := ((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u} RingCat.{u} ⋙
    forget₂ RingCat.{u} AddCommGrpCat.{u})) ⋙ alternatingCofaceMapComplex AddCommGrpCat.{u} ⋙
      embeddingUpNat.extendFunctor _
  exact (W.map_comp _ _).symm.trans ((congrArg W.map (laurentChange_frob α E E')).trans (W.map_comp _ _))

/-- Restriction of the affine formula along a map of affine charts. -/
@[expose] def affineValueRestriction (r : ℕ+) : affineValue E r ⟶ affineValue E' r :=
  (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map
    (fibreSquare (p.val ^ r.val) _ _ (one_sub_square _ (affineRestriction_frob α E E')))

/-- The comparison of cochains commutes with restriction. -/
theorem affineCochains_restriction :
    (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map (affineRestriction α E E') ≫
        affineCochains x' E' = affineCochains x E ≫ cechRestriction P X f α := by
  let W := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  have h₁ := mappedCochains_naturality AddCommGrpCat.uliftFunctor.{u+1, u}
    (Functor.whiskerRight (laurentChange α E E') (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u}))
  have h₂ : W.map (laurentGroupsChange α E E') ≫ W.map (laurentToSheaf x' E') =
      W.map (laurentToSheaf x E) ≫ W.map (Functor.whiskerRight (Functor.whiskerRight (chartTests α)
        (deltaO P X).obj) (additiveLocalization (denominators P))) :=
    (W.map_comp _ _).symm.trans ((congrArg W.map (laurentToSheaf_change α E E')).trans (W.map_comp _ _))
  have h₃ : W.map (Functor.whiskerRight (Functor.whiskerRight (chartTests α)
        (deltaO P X).obj) (additiveLocalization (denominators P))) = cechRestriction P X f α :=
    (cochainsRestriction_app _ _ _ _ _ α (modelTriangle X f) (deltaO P X)).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h₃)).trans (Category.assoc _ _ _).symm

/-- The comparison of the affine formula with the fibre on the nerve commutes with restriction. -/
theorem affineToCech_restriction (r : ℕ+) :
    affineValueRestriction α E E' r ≫ affineToCech x' E' r =
      affineToCech x E r ≫ cechFibreRestriction P X f α r :=
  mappedFibre_square _ _ _ _ _ _ _ _ _ (affineCochains_restriction α E E') _

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison with the affine formula commutes with
restriction along every map of affine charts over `X`. -/
theorem affineComparison_natural (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    DerivedCategory.Q.map (presheafRestriction P X f r) ≫ (affineComparison x' E' hp r).hom =
      (affineComparison x E hp r).hom ≫ DerivedCategory.Q.map (affineValueRestriction α E E' r) := by
  refine factor_square (affineComparison_roof x E hp r) (affineComparison_roof x' E' hp r)
    (chartComparison_natural P X f α hp (siteNerve_isNerve x D) (siteNerve_isNerve x' D') r) ?_
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_affineToCech x' E' r))
  rw [← Functor.map_comp, affineToCech_restriction, Functor.map_comp]

end Maps

section Step

variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (x : target P R ⟶ X)
  {D : RelativeCech p R} {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison with the affine formula commutes with
reduction of the coefficients from `pʳ⁺¹` to `pʳ`. -/
theorem affineComparison_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    DerivedCategory.Q.map (presheafStep P X (affineModel x) r) ≫ (affineComparison x E hp r).hom =
      (affineComparison x E hp (r + 1)).hom ≫ DerivedCategory.Q.map (affineStep E r) := by
  refine factor_square (affineComparison_roof x E hp (r + 1)) (affineComparison_roof x E hp r)
    (chartComparison_step P X (affineModel x) (siteNerve x D) hp (siteNerve_isNerve x D) r) ?_
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_affineToCech x E r))
  rw [← Functor.map_comp, affineToCech_step, Functor.map_comp]

end Step

variable (X) in
/-- An affine chart over `X` with the data of the affine formula: a map from the formal target of an
algebra, a Čech–Alexander diagram, and its Laurent localization at a fixed generator. -/
structure LaurentChart (o : P.obj.prism.Orientation) where
  /-- The algebra. -/
  ring : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)
  /-- The map to `X`. -/
  toTarget : target P ring ⟶ X
  /-- The Čech–Alexander diagram. -/
  cech : RelativeCech p ring
  /-- The Laurent localization. -/
  laurent : RelativeLaurent cech o.gen

section Charts

variable {o : P.obj.prism.Orientation}

/-- The underlying chart with a nerve. -/
@[expose] def LaurentChart.toNerve (V : LaurentChart X o) : NerveChart P X where
  model := affineModel V.toTarget
  nerve := siteNerve V.toTarget V.cech
  isNerve := siteNerve_isNerve V.toTarget V.cech

/-- Maps of affine charts are maps of formal targets over `X`. -/
instance instLaurentChartCategory : Category (LaurentChart X o) :=
  inferInstanceAs (Category (InducedCategory (NerveChart P X) LaurentChart.toNerve))

variable (X o) in
/-- The inclusion of the affine charts into the charts with nerves. -/
@[expose] def laurentCharts : LaurentChart X o ⥤ NerveChart P X := inducedFunctor _

/-- The comparison commutes with the chosen lifts of maps of affine charts. -/
theorem affineComparison_lift (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    {V W : (LaurentChart X o)ᵒᵖ} (g : V ⟶ W) :
    ((laurentCharts X o ⋙ chartModels P X).op ⋙ presheafValues P X r).map g ≫
        (affineComparison W.unop.toTarget W.unop.laurent hp r).hom =
      (affineComparison V.unop.toTarget V.unop.laurent hp r).hom ≫
        DerivedCategory.Q.map (affineValueRestriction (nerveLift P X ((laurentCharts X o).map g.unop))
          V.unop.laurent W.unop.laurent r) :=
  affineComparison_natural (nerveLift P X ((laurentCharts X o).map g.unop)) V.unop.laurent
    W.unop.laurent hp r

variable (X o) in
/-- The affine formula, as a functor on affine charts with values in the derived category. -/
@[expose] def affineValues (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (LaurentChart X o)ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  transportFunctor ((laurentCharts X o ⋙ chartModels P X).op ⋙ presheafValues P X r)
    (fun V => DerivedCategory.Q.obj (affineValue V.unop.laurent r))
    (fun {V W} g => DerivedCategory.Q.map (affineValueRestriction
      (nerveLift P X ((laurentCharts X o).map g.unop)) V.unop.laurent W.unop.laurent r))
    (fun V => affineComparison V.unop.toTarget V.unop.laurent hp r)
    (fun g => affineComparison_lift hp r g)

/-- Every lift of a map of affine charts to the nerves computes the maps of `affineValues`. -/
theorem affineValues_map (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    {V W : (LaurentChart X o)ᵒᵖ} (g : V ⟶ W) (α : siteNerve V.unop.toTarget V.unop.cech ⟶
      siteNerve W.unop.toTarget W.unop.cech ⋙
        (siteMap ((laurentCharts X o ⋙ chartModels P X).map g.unop).down.left).op) :
    (affineValues X o hp r).map g =
      DerivedCategory.Q.map (affineValueRestriction α V.unop.laurent W.unop.laurent r) :=
  (cancel_epi (affineComparison V.unop.toTarget V.unop.laurent hp r).hom).mp
    ((affineComparison_lift hp r g).symm.trans
      (affineComparison_natural α V.unop.laurent W.unop.laurent hp r))

variable (X o) in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The value of the sheaf-level fixed points is isomorphic
to the affine formula, as functors on the affine charts over `X`. -/
@[expose] def affineComparisonNat (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (laurentCharts X o ⋙ chartModels P X).op ⋙ presheafValues P X r ≅ affineValues X o hp r :=
  NatIso.ofComponents (fun V => affineComparison V.unop.toTarget V.unop.laurent hp r) fun g =>
    affineComparison_lift hp r g

end Charts

end Masullo.Foundations.PrismaticSite.NearbyLaurent
