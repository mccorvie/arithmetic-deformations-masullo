module

public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal
public import Masullo.PartI.Chapter3.Absolute.QOmegaBridge
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Towers
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Imports

/-!
# Multiplicative comparisons for the intrinsic q-de Rham complex

Complete, Part I, Chapter 3, §§I.3.2 and I.3.5. All the algebra diagrams use
the positive commutative ℐ-chain model of §I.1.6.4. We retain the strict maps
before passing to complexes, including the scalar twist before totalization.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher Higher.IAlgebra
  Masullo.Complete.Crystals Masullo.Complete.Globalisation TaylorGlobal
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "Cos" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)

local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)
local notation "Norm" => normalization ⋙ Ext
local notation "Rw(" G ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) G
local notation "Tw(" σ ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlg σ)

section Scalars

/-- View an external product as an ℋ-bilinear map using the given scalar homomorphism. -/
@[expose] def restrictProduct {B : CommRingCat.{0}} (t : Habiro →+* B)
    {L N P : ModuleCat.{0} B} (b : L →ₗ[B] N →ₗ[B] P) :
    (ModuleCat.restrictScalars t).obj L →ₗ[Habiro]
      (ModuleCat.restrictScalars t).obj N →ₗ[Habiro] (ModuleCat.restrictScalars t).obj P :=
  LinearMap.mk₂ Habiro (fun x y => b x y)
    (fun x y z => LinearMap.congr_fun (map_add b x y) z)
    (fun a x y => LinearMap.congr_fun (b.map_smul (t a) x) y)
    (fun x y z => map_add (b x) y z)
    (fun a x y => (b x).map_smul (t a) y)

local notation "rc" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars taylor)
  (ComplexShape.up ℤ)

private theorem qca353_cast (C : CochainComplex (ModuleCat.{0} Sh) ℤ)
    {m n : ℤ} (e : m = n) (x : C.X m) :
    (((rc).obj C).XIsoOfEq e).hom x = (C.XIsoOfEq e).hom x := by
  subst n
  rfl

/-- Restriction from Ŝ along the Taylor homomorphism on all levels,
including the unit at the empty set and the external products. -/
@[expose] def restrictObject (A : ChainAlgebra (CommRingCat.of Sh)) : CA :=
  { level := fun I => (rc).obj (A.level I)
    rename := fun u => (rc).map (A.rename u)
    rename_id := fun I => by rw [A.rename_id, (rc).map_id]
    rename_comp := fun u v => by rw [A.rename_comp, (rc).map_comp]
    positive := fun u hi => by
      have := A.positive u hi
      exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _
    unit := A.unit
    mul := fun I J p q => restrictProduct (B := CommRingCat.of Sh) taylor (A.mul I J p q)
    laws :=
      { unit_closed := A.laws.unit_closed
        natural := fun u v p q x y => A.laws.natural u v p q x y
        left_unit := fun I p x => A.laws.left_unit I p x
        right_unit := fun I p x => A.laws.right_unit I p x
        assoc := fun I J K p q r x y z => A.laws.assoc I J K p q r x y z
        comm := fun I J p q x y => A.laws.comm I J p q x y
        leibniz := fun I J p q x y => by
          exact (A.laws.leibniz I J p q x y).trans
            (congrArg₂ (· + ·) (qca353_cast _ _ _).symm
              (congrArg ((if Even p then (1 : ℤ) else -1) • ·) (qca353_cast _ _ _).symm)) } }

/-- Restrict an algebra map along the Taylor homomorphism. -/
@[expose] def restrictMap {A B : ChainAlgebra (CommRingCat.of Sh)} (f : A ⟶ B) :
    restrictObject A ⟶ restrictObject B :=
  { app := fun I => (rc).map (f.app I)
    natural := fun u => by
      erw [← (rc).map_comp, f.natural, (rc).map_comp]
      rfl
    unit := f.unit
    mul := fun I J p q x y => f.mul I J p q x y }

/-- Restriction of scalars along ℋ → Ŝ for commutative ℐ-chain algebras. -/
@[expose] def restrictTaylor : ChainAlgebra (CommRingCat.of Sh) ⥤ CA where
  obj := restrictObject
  map := restrictMap
  map_id A := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (rc).map_id (A.level I)
  map_comp f g := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (rc).map_comp (f.app I) (g.app I)

local notation "hI" => Ideal.span (Set.singleton h)

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The coefficient tower of
ordinary Ŝ-algebras S/(hˢ) with the finite Taylor action and the quotient maps. -/
@[expose] def coefficients : ℕᵒᵖ ⥤ CommAlgCat.{0} Sh :=
  Functor.ofOpSequence
    (X := fun n => letI := (AdicCompletion.evalₐ hI n).toRingHom.toAlgebra
                   CommAlgCat.of Sh (S ⧸ hI ^ n))
    (fun n => by
      letI := (AdicCompletion.evalₐ hI n).toRingHom.toAlgebra
      letI := (AdicCompletion.evalₐ hI (n + 1)).toRingHom.toAlgebra
      let f : (S ⧸ hI ^ (n+1)) →ₐ[Sh] (S ⧸ hI ^ n) :=
        { toRingHom := Ideal.Quotient.factorPow hI (Nat.le_succ n)
          commutes' := fun x => AdicCompletion.factor_evalₐTC (Nat.le_succ n) x }
      exact CommAlgCat.ofHom f)

end Scalars

local notation "ResA" => IAlgebra.presentation.functor ⋙ restrictTaylor
local notation "Poly" => RelativeTotal.tensorTower RelativeTotal.polynomialTower

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. Equation (I.3.5.1.1).
The algebra completion condition on a specified map `η`. The two maps into
the reduction tower are the composite of `η` with the projections and the
structure map from the discrete polynomial coefficients. Their coproduct
property in the localization of **whole towers of families** expresses
derived tensor product over ℋ. In particular it fixes the transition maps.
The cone itself is tested over Ŝ.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
@[expose] def IsTaylorLimit {J : Type*} [Category* J] (M : DiscreteModel)
    {C : J ⥤ CA} {X : J ⥤ IAlgebra} (η : C ⟶ X ⋙ ResA) : Prop :=
  ∃ (D : ℕᵒᵖ ⥤ J ⥤ IAlgebra) (π : (Functor.const ℕᵒᵖ).obj X ⟶ D)
    (s : coefficients ⋙ M.embed ⋙ Functor.const J ⟶ D),
    IsHomotopyLimitCone (diagramEquivalences weakEquivalences J) π ∧
    let U := (Functor.whiskeringRight J _ _).obj (ResA)
    let Q := (diagramEquivalences (diagramEquivalences (WH) J) ℕᵒᵖ).Q
    let left : (Functor.const ℕᵒᵖ).obj C ⟶ D ⋙ U :=
      (Functor.const ℕᵒᵖ).map η ≫ (Functor.constComp ℕᵒᵖ X U).inv ≫ Functor.whiskerRight π U
    Nonempty (IsColimit (BinaryCofan.mk (Q.map left) (Q.map (Functor.whiskerRight s U))))

section Schemes

local notation "EH" => Ev ⋙ DerivedCategory.Q
local notation "ιD" => DerivedCategory.Plus.ι
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. A multiplicative realization of the
map before Taylor completion. The source computes the site diagram with its
actual precision index and the projections to the affine rule. The target
computes sections after étale hypersheafification. The map of algebra cones
lifts the unit on all affine étale charts, with no affineness assumption on Y.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
@[expose] def IsSiteToEtale (M : PairedSite.HabiroModel) (Y : Sch)
    {C E : CA} (f : C ⟶ E)
    (c : (EH).obj C ≅ (ιD).obj (cohomology Y)) (e : (EH).obj E ≅ M.sections Y) : Prop :=
  let J := Y.obj.AffineEtaleᵒᵖ
  let H := Descent.chartRings Y ⋙ habiroAlgebraFunctor
  IsHomotopyLimit (WH) (diagram Y ⋙ (RelativeAlgebra.discrete Habiro).embed) C ∧
  ∃ (B L : J ⥤ CA) (j : H ⟶ B) (u : B ⟶ L)
    (π : (Functor.const J).obj C ⟶ B) (ρ : (Functor.const J).obj E ⟶ L)
    (b : B ⋙ EH ≅ chartRule Y ⋙ DerivedCategory.Q)
    (Z : J ⥤ Cx) (l : L ⋙ Ev ⟶ Z) (r : (M.model Y).val ⟶ Z),
    diagramEquivalences (WH) J j ∧
    IsHomotopyLimitCone (WH) π ∧ IsHomotopyLimitCone (WH) ρ ∧
    π ≫ u = (Functor.const J).map f ≫ ρ ∧
    IsLocalQuasiIso (AlgebraicGeometry.Scheme.AffineEtale.topology Y.obj)
      (Functor.whiskerRight u (Ev)) ∧
    IsChartProjection Y (fun U => c.inv ≫ (EH).map (π.app (op U)) ≫ b.hom.app (op U)) ∧
    ∀ U : J,
      let A := (Descent.chartRings Y).obj U
      QuasiIso (l.app U) ∧ QuasiIso (r.app U) ∧
      (EH).map (j.app U) ≫ b.hom.app U =
        habiroAlgebraToCohomology.app A ≫ Masullo.Complete.UncompletedCrystalline.strictIso.hom.app A ∧
      (EH).map (u.app U) ≫ DerivedCategory.Q.map (l.app U) =
        b.hom.app U ≫ DerivedCategory.Q.map ((M.model Y).unit.app U) ≫
          DerivedCategory.Q.map (r.app U) ∧
      (EH).map (ρ.app U) ≫ DerivedCategory.Q.map (l.app U) =
        e.hom ≫ DerivedCategory.Q.map (limit.π (M.model Y).val U) ≫ DerivedCategory.Q.map (r.app U)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The étale sections of qΩ,
with their maps to all affine étale charts. The common algebra functor is
compared to the strict chart model by `qOmegaEtIso` and the unit of
the given hypersheaf model. A replacement of the diagram permits strict cone maps.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
@[expose] def IsOmegaSections {P : DiscreteModel} (T : Totalization P)
    (a : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ⋙ Res ≅ qOmega)
    (Y : Sch) (L : HyperModel (AlgebraicGeometry.Scheme.AffineEtale.topology Y.obj) (qOmegaEt Y))
    {X : IAlgebra}
    (e : (underlying ⋙ DerivedCategory.Q ⋙ Res).obj X ≅ L.sections) : Prop :=
  let J := Y.obj.AffineEtaleᵒᵖ
  let V := underlying ⋙ DerivedCategory.Q ⋙ Res
  ∃ (B : J ⥤ IAlgebra) (w : Descent.chartRings Y ⋙ algebraFunctor T ⟶ B)
    (π : (Functor.const J).obj X ⟶ B),
    diagramEquivalences weakEquivalences J w ∧
    IsHomotopyLimitCone weakEquivalences π ∧
    ∀ U : J,
      ∃ i : V.obj (B.obj U) ≅ DerivedCategory.Q.obj (L.val.obj U),
        V.map (w.app U) ≫ i.hom =
          a.hom.app ((Descent.chartRings Y).obj U) ≫ (qOmegaEtIso Y).hom.app U ≫
            DerivedCategory.Q.map (L.unit.app U) ∧
        V.map (π.app U) ≫ i.hom =
          e.hom ≫ DerivedCategory.Q.map (limit.π L.val U)

section Global
open AlgebraicGeometry

/- The comparison is assembled in three stages. First identify the chart
projections and completions in the derived category. Then construct strict
quotient cones on regular models. Finally transport the site data through
a replacement of the incoming arrow and use the same completed model for
both comparison maps. -/
local notation "Vg" => underlying ⋙ DerivedCategory.Q ⋙ Res
local notation "Sp" => TaylorNatural.smoothSpec.rightOp
local notation "DH" => DerivedCategory (ModuleCat Habiro)
local notation "Ht" => algebraMap S Habiro h
local notation "redH" => derivedReduction (Ht)
local notation "QH" => DerivedCategory.Q (C := (ModuleCat Habiro : Type 1))

section Projections

variable (M : PairedSite.HabiroModel) (Y : Sch)

private def chartIso (U : Y.obj.AffineEtaleᵒᵖ) :
    qOmega.obj ((Descent.chartRings Y).obj U) ≅ (QH).obj ((etaleOmega M Y).val.obj U) :=
  (qOmegaEtIso Y).app U ≪≫
    @asIso _ _ _ _ ((QH).map ((etaleOmega M Y).unit.app U))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (qOmegaEt_unit Y (M.model Y) U))

private def chartEval (U : Y.obj.AffineEtaleᵒᵖ) :
    (etaleOmega M Y).sections ⟶ qOmega.obj ((Descent.chartRings Y).obj U) :=
  (QH).map (limit.π (etaleOmega M Y).val U) ≫ (chartIso M Y U).inv

private theorem chartEval_fac (U : Y.obj.AffineEtaleᵒᵖ) :
    chartEval M Y U ≫ (chartIso M Y U).hom = (QH).map (limit.π (etaleOmega M Y).val U) :=
  by erw [chartEval, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem chartEval_map {U V : Y.obj.AffineEtaleᵒᵖ} (k : U ⟶ V) :
    chartEval M Y U ≫ qOmega.map ((Descent.chartRings Y).map k) = chartEval M Y V := by
  let i : Descent.chartRings Y ⋙ qOmega ⟶ (etaleOmega M Y).val ⋙ (QH) :=
    (qOmegaEtIso Y).hom ≫ Functor.whiskerRight (etaleOmega M Y).unit (QH)
  have hi : qOmega.map ((Descent.chartRings Y).map k) ≫ (chartIso M Y V).hom =
      (chartIso M Y U).hom ≫ (QH).map ((etaleOmega M Y).val.map k) := i.naturality k
  apply (cancel_mono (chartIso M Y V).hom).mp
  erw [Category.assoc, hi, ← Category.assoc, chartEval_fac, chartEval_fac,
    ← Functor.map_comp, limit.w]

variable {Y} {X : Sch} (f : X ⟶ Y)

private theorem chartEval_pair (p : PairedSite.ChartPairs f) :
    omegaPullback M f ≫ chartEval M X ((PairedSite.pairSource f).obj p) =
      chartEval M Y ((PairedSite.pairTarget f).obj p) ≫ qOmega.map ((PairedSite.pairRingMap f).app p) := by
  let U := (PairedSite.pairTarget f).obj p
  let V := (PairedSite.pairSource f).obj p
  let v := (PairedSite.pairRingMap f).app p
  let w := taylorCompletionComplex.map ((M.pull f).app p)
  have hi : qOmega.map v ≫ (chartIso M X V).hom = (chartIso M Y U).hom ≫ (QH).map w := by
    let F := habiroCohomologyComplex ⋙ taylorCompletionComplex ⋙ (QH)
    have h₁ : qOmega.map v ≫ (qOmegaEtIso X).hom.app V =
        (qOmegaEtIso Y).hom.app U ≫ F.map v := by
      let a := Functor.isoWhiskerRight Masullo.Complete.UncompletedCrystalline.strictIso
        taylorCompletionFunctor
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (a.hom.naturality v)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (taylorCompletionComplexIso_natural (habiroCohomologyComplex.map v))).trans
              (Category.assoc _ _ _).symm)))
    have h₂ : F.map v ≫ (QH).map ((etaleOmega M X).unit.app V) =
        (QH).map ((etaleOmega M Y).unit.app U) ≫ (QH).map w := by
      erw [← (QH).map_comp, ← (QH).map_comp]
      exact congrArg (QH).map (omegaPullback_unit M f p).symm
    change qOmega.map v ≫ (qOmegaEtIso X).hom.app V ≫ (QH).map ((etaleOmega M X).unit.app V) =
      ((qOmegaEtIso Y).hom.app U ≫ (QH).map ((etaleOmega M Y).unit.app U)) ≫ (QH).map w
    erw [← Category.assoc, h₁, Category.assoc _ (F.map v), h₂, Category.assoc _ _ ((QH).map w)]
    rfl
  apply (cancel_mono (chartIso M X V).hom).mp
  erw [Category.assoc (omegaPullback M f), Category.assoc (chartEval M Y U) (qOmega.map v),
    hi, ← Category.assoc (chartEval M Y U) (chartIso M Y U).hom, chartEval_fac, chartEval_fac]
  exact omegaPullback_chart M f p

private theorem chartEval_pull (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V))
    (hu : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    omegaPullback M f ≫ chartEval M X (op V) = chartEval M Y (op U) ≫ qOmega.map u := by
  obtain ⟨p, a, b, h⟩ := PairedSite.exists_chartPair f V U u hu
  rw [← chartEval_map M X b.hom, ← Category.assoc, chartEval_pair,
    Category.assoc, ← qOmega.map_comp, h, qOmega.map_comp, ← Category.assoc, chartEval_map]

private def whole (A : Sm) : (TaylorNatural.smoothSpec.obj (op A)).obj.AffineEtale :=
  Descent.affineBaseChart A

private theorem whole_terminal (A : Sm) : Nonempty (IsTerminal (whole A)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun V => MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage V.hom).op trivial ?_) ?_⟩
  · exact (Category.comp_id _).trans (Spec.map_preimage _)
  · intro V m
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply Spec.map_injective
    exact ((Category.comp_id _).symm.trans
      (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w m)).trans (Spec.map_preimage _).symm

private def affineEval (A : Sm) :
    (etaleOmega M (TaylorNatural.smoothSpec.obj (op A))).sections ≅ qOmega.obj A := by
  let L := etaleOmega M (TaylorNatural.smoothSpec.obj (op A))
  have := isIso_π_of_isInitial (initialOpOfTerminal (whole_terminal A).some) L.val
  exact (QH).mapIso (asIso (limit.π L.val (op (whole A)))) ≪≫
    (chartIso M (TaylorNatural.smoothSpec.obj (op A)) (op (whole A))).symm

private def chartArrow (U : Y.obj.AffineEtaleᵒᵖ) :
    TaylorNatural.smoothSpec.obj (op ((Descent.chartRings Y).obj U)) ⟶ Y :=
  ObjectProperty.homMk U.unop.hom

private theorem affineEval_chart (U : Y.obj.AffineEtaleᵒᵖ) :
    omegaPullback M (chartArrow U) ≫ (affineEval M ((Descent.chartRings Y).obj U)).hom =
      chartEval M Y U := by
  refine (chartEval_pull M (chartArrow U) U.unop (whole ((Descent.chartRings Y).obj U)) (𝟙 ((Descent.chartRings Y).obj U)) ?_).trans ?_
  · exact (congrArg (· ≫ U.unop.hom) (Spec.map_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _).symm)
  · erw [qOmega.map_id, Category.comp_id]

end Projections

private theorem qca_r_isIso {A B : IAlgebra} (f : A ⟶ B) (hf : weakEquivalences f) :
    IsIso ((Vg).map f) := by
  have : IsIso (DerivedCategory.Q.map (underlying.map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  exact (Res).map_isIso (DerivedCategory.Q.map (underlying.map f))

private def chartCone {C : Type*} [Category* C] (F : Schᵒᵖ ⥤ C) (Y : Sch) :
    (Functor.const Y.obj.AffineEtaleᵒᵖ).obj (F.obj (op Y)) ⟶ Descent.chartRings Y ⋙ Sp ⋙ F where
  app U := F.map (chartArrow U).op
  naturality U V f := by
    refine (Category.id_comp _).trans
      ((congrArg F.map ?_).trans (F.map_comp (chartArrow U).op ((Sp).map ((Descent.chartRings Y).map f))))
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w f.unop).symm)

private theorem chartCone_post {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)
    {X : C} {B L : J ⥤ C} (c : (Functor.const J).obj X ⟶ B) (j : B ⟶ L)
    (hc : IsHomotopyLimitCone W c) (hj : diagramEquivalences W J j) :
    IsHomotopyLimitCone W (c ≫ j) := by
  let Q := (diagramEquivalences W J).Q
  have : IsIso (Q.map j) := (diagramEquivalences W J).Q_inverts _ hj
  intro A
  let e := Iso.homCongr (Iso.refl ((derivedConst W J).obj (W.Q.obj A))) (asIso (Q.map j))
  simpa only [e, Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    asIso_hom, Functor.map_comp, Category.assoc] using e.bijective.comp (hc A)

private theorem affineAgreement {P : DiscreteModel} {T : Totalization P} (G : Descent.GlobalModel T) :
    ∃ (W : Sm ⥤ IAlgebra) (l : (Sp) ⋙ G.value ⟶ W) (r : algebraFunctor T ⟶ W),
      diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r := by
  obtain ⟨spec, α, W, l, r, hl, hr⟩ := G.affineAgreement
  let j : spec ≅ TaylorNatural.smoothSpec :=
    (Descent.smoothSchemes.fullyFaithfulι.whiskeringRight Smᵒᵖ).preimageIso α
  let k : (Sp) ≅ spec.rightOp := (Functor.leftOpRightOpEquiv Sm Sch).functor.mapIso j.op
  refine ⟨W, (Functor.isoWhiskerRight k G.value).hom ≫ l, r, ?_, hr⟩
  intro A
  change QuasiIso (underlying.map (((Functor.isoWhiskerRight k G.value).hom ≫ l).app A))
  rw [NatTrans.comp_app, Functor.map_comp, quasiIso_iff_comp_left]
  exact hl A

private theorem compareCharts {P : DiscreteModel} {T : Totalization P} (G : Descent.GlobalModel T)
    (M : PairedSite.HabiroModel)
    (z : ∀ X : Sch, (Vg).obj (G.value.obj (op X)) ≅ (etaleOmega M X).sections)
    (hz : ∀ {X Y : Sch} (f : X ⟶ Y),
      (Vg).map (G.value.map f.op) ≫ (z X).hom = (z Y).hom ≫ omegaPullback M f)
    (hlim : ∀ Y, IsHomotopyLimitCone weakEquivalences (chartCone G.value Y)) :
    ∃ a : algebraFunctor T ⋙ Vg ≅ qOmega,
      ∀ Y, IsOmegaSections T a Y (etaleOmega M Y) (z Y) := by
  obtain ⟨W, l, r, hl, hr⟩ := affineAgreement G
  have : IsIso (Functor.whiskerRight l (Vg)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A => qca_r_isIso _ (hl A)
  have : IsIso (Functor.whiskerRight r (Vg)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A => qca_r_isIso _ (hr A)
  let b : ((Sp) ⋙ G.value) ⋙ Vg ≅ qOmega := NatIso.ofComponents
    (fun A => z (TaylorNatural.smoothSpec.obj (op A)) ≪≫ affineEval M A) (by
      intro A B f
      let g := TaylorNatural.smoothSpec.map f.op
      have h : omegaPullback M g ≫ (affineEval M B).hom = (affineEval M A).hom ≫ qOmega.map f :=
        chartEval_pull M g (whole A) (whole B) f
          ((Category.comp_id (Spec.map f.hom)).trans (Category.id_comp _).symm)
      change (Vg).map (G.value.map g.op) ≫ (z _).hom ≫ (affineEval M B).hom =
        ((z _).hom ≫ (affineEval M A).hom) ≫ qOmega.map f
      rw [← Category.assoc, hz, Category.assoc, h, Category.assoc])
  let d := (asIso (Functor.whiskerRight l (Vg))).symm ≪≫ b
  let a := asIso (Functor.whiskerRight r (Vg)) ≪≫ d
  refine ⟨a, fun Y => ⟨Descent.chartRings Y ⋙ W, Functor.whiskerLeft (Descent.chartRings Y) r,
    chartCone G.value Y ≫ Functor.whiskerLeft (Descent.chartRings Y) l, fun U => hr _,
    chartCone_post _ _ _ (hlim Y) (fun U => hl _), ?_⟩⟩
  intro U
  let A := (Descent.chartRings Y).obj U
  refine ⟨d.app A ≪≫ chartIso M Y U, ?_, ?_⟩
  · exact (Category.assoc ((Vg).map (r.app A)) (d.hom.app A) (chartIso M Y U).hom).symm
  · have hl' : (Vg).map (l.app A) ≫ d.hom.app A =
        (z (TaylorNatural.smoothSpec.obj (op A))).hom ≫ (affineEval M A).hom :=
      (asIso (Functor.whiskerRight l (Vg))).hom_inv_id_app_assoc A (b.hom.app A)
    change (Vg).map (G.value.map (chartArrow U).op ≫ l.app A) ≫
      d.hom.app A ≫ (chartIso M Y U).hom = _
    erw [Functor.map_comp, Category.assoc, ← Category.assoc ((Vg).map (l.app A)),
      hl', Category.assoc, ← Category.assoc, hz (chartArrow U), Category.assoc,
      ← Category.assoc (omegaPullback M _), affineEval_chart, chartEval_fac]

private theorem comparisonOfReduction {L H : DH} (m : L ⟶ H)
    (hm : IsIso ((redH).map m)) (hc : IsDerivedCompleteAt H (Ht)) :
    ∃ e : H ≅ taylorCompletionFunctor.obj L, m ≫ e.hom = taylorCompletionUnit.app L := by
  have := isIso_taylorCompletionFunctor_map hm
  have := isIso_taylorCompletionUnit_app hc
  refine ⟨asIso (taylorCompletionUnit.app H) ≪≫ (asIso (taylorCompletionFunctor.map m)).symm, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc]
  exact (congrArg (· ≫ _) (taylorCompletionUnit.naturality m)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (asIso (taylorCompletionFunctor.map m)).hom_inv_id).trans (Category.comp_id _)))

private theorem comparisonNatural {L L' H H' : DH} {m : L ⟶ H} {m' : L' ⟶ H'}
    (f : L' ⟶ L) (g : H' ⟶ H) (nat : f ≫ m = m' ≫ g)
    (hm' : IsIso ((redH).map m')) {e : H ≅ taylorCompletionFunctor.obj L}
    {e' : H' ≅ taylorCompletionFunctor.obj L'}
    (he : m ≫ e.hom = taylorCompletionUnit.app L)
    (he' : m' ≫ e'.hom = taylorCompletionUnit.app L') :
    g ≫ e.hom = e'.hom ≫ taylorCompletionFunctor.map f := by
  apply (bijective_precomp_of_taylor_reduction hm' (taylorCompletion_complete
    (isTaylorCompletion_obj L) _ (Ideal.mem_span_singleton_self _))).injective
  dsimp only
  rw [← Category.assoc, ← nat, Category.assoc, he, ← Category.assoc, he']
  exact taylorCompletionUnit.naturality f

private def realization {E : Schᵒᵖ ⥤ CA} {Y : Schᵒᵖ ⥤ IAlgebra}
    (θ : E ⟶ Y ⋙ ResA) : E ⋙ EH ⟶ Y ⋙ Vg :=
  Functor.whiskerRight θ (EH) ≫ Functor.whiskerLeft (Y ⋙ underlying)
    (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv

private theorem sectionComparison (M : PairedSite.HabiroModel)
    (E : Schᵒᵖ ⥤ CA) (Y : Schᵒᵖ ⥤ IAlgebra) (θ : E ⟶ Y ⋙ ResA)
    (e : ∀ X : Sch, (EH).obj (E.obj (op X)) ≅ M.sections X)
    (he : ∀ {X X' : Sch} (f : X ⟶ X'),
      (EH).map (E.map f.op) ≫ (e X).hom = (e X').hom ≫ M.pullback f)
    (ht : ∀ X, IsIso ((redH).map ((EH).map (θ.app X))))
    (hc : ∀ X, IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht)) :
    ∃ y : ∀ X : Sch, (Vg).obj (Y.obj (op X)) ≅ taylorCompletionFunctor.obj (M.sections X),
      (∀ X, (realization θ).app (op X) ≫ (y X).hom =
        (e X).hom ≫ taylorCompletionUnit.app (M.sections X)) ∧
      ∀ {X X' : Sch} (f : X ⟶ X'), (Vg).map (Y.map f.op) ≫ (y X).hom =
        (y X').hom ≫ taylorCompletionFunctor.map (M.pullback f) := by
  let m (X : Sch) := (e X).inv ≫ (realization θ).app (op X)
  have hm (X : Sch) : IsIso ((redH).map (m X)) := by
    let p := (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors
    change IsIso ((redH).map ((e X).inv ≫ (EH).map (θ.app (op X)) ≫
      p.inv.app (underlying.obj (Y.obj (op X)))))
    erw [(redH).map_comp, (redH).map_comp]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso ((redH).map (e X).inv)))
      (IsIso.comp_isIso' (ht _) ((redH).map_isIso (p.inv.app _)))
  choose y hy using fun X => comparisonOfReduction (m X) (hm X) (hc _)
  refine ⟨y, fun X => ?_, ?_⟩
  · exact (Iso.inv_comp_eq (e X)).mp ((Category.assoc _ _ _).symm.trans (hy X))
  intro X X' f
  refine comparisonNatural (M.pullback f) ((Vg).map (Y.map f.op)) ?_ (hm X') (hy X) (hy X')
  have h : (EH).map (E.map f.op) ≫ (realization θ).app (op X) =
      (realization θ).app (op X') ≫ (Vg).map (Y.map f.op) := (realization θ).naturality f.op
  dsimp only [m]
  apply (cancel_epi (e X').hom).mp
  rw [← Category.assoc, ← he f, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc (e X').inv, Iso.hom_inv_id_assoc, h]

section Completeness
open Descent

private theorem cover_value_iso {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (Y : Covered) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj (G.value.obj (op Y.base))) ≅
      DerivedCategory.Q.obj ((sections Y.cover).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨_, l, r, hl, hr⟩ := G.on_covers
  obtain ⟨_, a, b, ha, hb⟩ := T.comparison
  let D := diagonal Y.cover.U
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  have : IsIso (Q.map (underlying.map (l.app (op Y)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hl (op Y))
  have : IsIso (Q.map (underlying.map (r.app (op Y)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr (op Y))
  have : IsIso (Q.map (a.app D)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha D)
  have : IsIso (Q.map (b.app D)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hb D)
  let e₁ := asIso (Q.map (underlying.map (l.app (op Y)))) ≪≫
    (asIso (Q.map (underlying.map (r.app (op Y))))).symm
  let e₂ := asIso (Q.map (a.app D)) ≪≫ (asIso (Q.map (b.app D))).symm
  exact ⟨e₁ ≪≫ e₂⟩

private theorem cover_sections_complete (Y : Covered) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj ((sections Y.cover).extend ComplexShape.embeddingUpNat)) := by
  apply complete_normalized_diagonal (Y.cover.U.rightOp ⋙ onFamilies commonFunctor)
  intro a
  let U := Y.cover.U.obj (op a)
  exact complete_normalized_product (fun i ↦ common (U.obj i).unop) _
    (fun i ↦ cochains_complete (U.obj i).unop)

private theorem valueComplete {P : DiscreteModel} {T : Totalization P} (G : GlobalModel T)
    (X : Schᵒᵖ) : IsDerivedCompleteAt ((Vg).obj (G.value.obj X)) (Ht) := by
  obtain ⟨U⟩ := exists_cover X.unop
  let Y : Covered := ⟨X.unop, U⟩
  obtain ⟨e⟩ := cover_value_iso G Y
  refine (isDerivedComplete_restrictScalars_iff Habiro Sh taylor (Ideal.span {Ht})
    (DerivedCategory.Q.obj (underlying.obj (G.value.obj X)))).mpr ?_ _ (Ideal.mem_span_singleton_self _)
  rw [Ideal.map_span, Set.image_singleton, taylor_algebraMap]
  intro r hr
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e _).mpr
    (cover_sections_complete Y r hr)

end Completeness

section CoefficientMaps

local notation "BA" => ChainAlgebra (CommRingCat.of Sh)
local notation "∅ᵢ" => FintypeCat.of (Fin 0)
local notation "h₀" => algebraMap S Sh h

private def emptyIn (I : FintypeCat.{0}) : (Fin 0) ↪ I := ⟨Fin.elim0, fun i => Fin.elim0 i⟩

private def unitAt (B : BA) (I : FintypeCat.{0}) : (B.level I).X 0 :=
  (B.rename (I := ∅ᵢ) (J := I) (emptyIn I)).f 0 B.unit

private theorem unitAt_empty (B : BA) : unitAt B ∅ᵢ = B.unit := by
  have h : emptyIn ∅ᵢ = Function.Embedding.refl (Fin 0) :=
    Function.Embedding.ext fun i => Fin.elim0 i
  rw [unitAt, h, B.rename_id]
  rfl

private theorem unitAt_natural (B : BA) {I J : FintypeCat.{0}} (u : I ↪ J) :
    (B.rename u).f 0 (unitAt B I) = unitAt B J := by
  have h : (emptyIn I).trans u = emptyIn J := Function.Embedding.ext fun i => Fin.elim0 i
  unfold unitAt
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← B.rename_comp, h]

private theorem unitAt_map {A B : BA} (f : A ⟶ B) (I : FintypeCat.{0}) :
    (f.app I).f 0 (unitAt A I) = unitAt B I := by
  unfold unitAt
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, f.natural, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, f.unit]

private theorem unitAt_mul (B : BA) (I J : FintypeCat.{0}) :
    B.mul I J 0 0 (unitAt B I) (unitAt B J) = unitAt B (FintypeCat.of (I ⊕ J)) := by
  have he := eq_of_heq (B.laws.left_unit ∅ᵢ 0 B.unit)
  let v : (Fin 0 ⊕ Fin 0) ↪ I ⊕ J := (Equiv.emptySum (Fin 0) (Fin 0)).toEmbedding.trans
    (emptyIn (FintypeCat.of (I ⊕ J)))
  have hv : (emptyIn I).sumMap (emptyIn J) = v :=
    Function.Embedding.ext fun i => isEmptyElim i
  refine (B.laws.natural (I := ∅ᵢ) (J := ∅ᵢ) (K := I) (L := J) (emptyIn I) (emptyIn J)
    0 0 B.unit B.unit).symm.trans ?_
  rw [hv]
  dsimp only [v]
  rw [B.rename_comp (J := ∅ᵢ), HomologicalComplex.comp_f, ModuleCat.comp_apply, he]
  rfl

variable {A : CommAlgCat.{0} Sh} (P : DiscreteAlgebras (CommRingCat.of Sh))

private theorem generated (hA : Function.Surjective (algebraMap Sh A))
    (I : FintypeCat.{0}) (x : ((P.embed.obj A).level I).X 0) :
    ∃ r : Sh, x = r • unitAt (P.embed.obj A) I := by
  obtain ⟨r, hr⟩ := hA ((P.value A I).hom x)
  refine ⟨r, (ConcreteCategory.bijective_of_isIso (P.value A I).hom).injective ?_⟩
  rw [map_smul, unitAt, ← ModuleCat.comp_apply, P.injection, P.unit_value]
  exact hr.symm.trans (by rw [Algebra.smul_def, mul_one])

private theorem uniqueMap (hA : Function.Surjective (algebraMap Sh A)) {B : BA}
    (f g : P.embed.obj A ⟶ B) : f = g := by
  apply ChainAlgebra.Hom.ext
  funext I
  apply HomologicalComplex.hom_ext
  intro p
  by_cases hp : p = 0
  · subst p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := generated P hA I x
    erw [map_smul, map_smul, unitAt_map, unitAt_map]
  · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem levelLift (hA : Function.Surjective (algebraMap Sh A)) (B : BA)
    (hk : ∀ r : Sh, algebraMap Sh A r = 0 → r • B.unit = 0) (I : FintypeCat.{0}) :
    ∃ l : (P.embed.obj A).level I ⟶ B.level I,
      l.f 0 (unitAt (P.embed.obj A) I) = unitAt B I := by
  let u := LinearMap.toSpanSingleton Sh _ (unitAt (P.embed.obj A) I)
  let v := LinearMap.toSpanSingleton Sh _ (unitAt B I)
  have hu : Function.Surjective u := fun x =>
    (generated P hA I x).imp fun _ e => e.symm
  have hv : LinearMap.ker u ≤ LinearMap.ker v := by
    intro r hr
    change r • unitAt (P.embed.obj A) I = 0 at hr
    have e := congrArg (P.value A I).hom hr
    rw [map_smul, unitAt, ← ModuleCat.comp_apply, P.injection, P.unit_value, map_zero] at e
    have er : algebraMap Sh A r = 0 := by
      change r • (1 : A) = 0 at e
      rwa [Algebra.smul_def, mul_one] at e
    change r • unitAt B I = 0
    rw [unitAt, ← map_smul, hk _ er, map_zero]
  let f := ModuleCat.ofHom (u.liftOfSurjective hu ⟨v, hv⟩)
  have hf : f (unitAt (P.embed.obj A) I) = unitAt B I := by
    have e : f (u 1) = v 1 := LinearMap.equivOfSurjective_apply hu hv
    simpa only [u, v, LinearMap.toSpanSingleton_apply_one] using e
  let m (p : ℤ) : ((P.embed.obj A).level I).X p ⟶ (B.level I).X p :=
    if hp : p = 0 then by subst p; exact f else 0
  refine ⟨{ f := m, comm' := ?_ }, hf⟩
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    obtain rfl : q = 1 := by change (0 : ℤ) + 1 = q at hpq; omega
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := generated P hA I x
    change (f ≫ (B.level I).d 0 1) _ =
      (((P.embed.obj A).level I).d 0 1 ≫ (0 : _ ⟶ (B.level I).X 1)) _
    rw [comp_zero, ModuleCat.comp_apply, map_smul, hf, map_smul, unitAt, ← ModuleCat.comp_apply,
      HomologicalComplex.Hom.comm, ModuleCat.comp_apply, B.laws.unit_closed, map_zero, smul_zero]
    rfl
  · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem scalarLift (hA : Function.Surjective (algebraMap Sh A)) (B : BA)
    (hk : ∀ r : Sh, algebraMap Sh A r = 0 → r • B.unit = 0) :
    Nonempty (P.embed.obj A ⟶ B) := by
  choose l hl using levelLift P hA B hk
  refine ⟨{ app := l, natural := ?_, unit := ?_, mul := ?_ }⟩
  · intro I J u
    apply HomologicalComplex.hom_ext
    intro p
    by_cases hp : p = 0
    · subst p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨r, rfl⟩ := generated P hA I x
      change ((l J).f 0) (((P.embed.obj A).rename u).f 0 (r • unitAt _ I)) =
        (B.rename u).f 0 (((l I).f 0) (r • unitAt _ I))
      rw [map_smul, map_smul, map_smul, map_smul, unitAt_natural, hl, hl, unitAt_natural]
    · exact (P.zero_off A I p hp).eq_of_src _ _
  · simpa only [unitAt_empty] using hl ∅ᵢ
  · intro I J p q x y
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        obtain ⟨r, rfl⟩ := generated P hA I x
        obtain ⟨s, rfl⟩ := generated P hA J y
        simp only [map_smul, LinearMap.smul_apply, hl]
        erw [unitAt_mul, unitAt_mul B, hl]
      · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A J q hq)
        rw [Subsingleton.elim y 0]
        simp only [map_zero]
    · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A I p hp)
      rw [Subsingleton.elim x 0]
      simp only [map_zero, LinearMap.zero_apply]

private theorem coeffSurj (n : ℕ) :
    Function.Surjective (algebraMap Sh (coefficients.obj (op n))) :=
  AdicCompletion.surjective_evalₐ _ _

private theorem coeffLift (M : DiscreteModel) (n : ℕ) (D : IAlgebra)
    (hk : (h₀)^n • (presentation.functor.obj D).unit = 0) :
    Nonempty (M.embed.obj (coefficients.obj (op n)) ⟶ D) := by
  let A := coefficients.obj (op n)
  let B := presentation.functor.obj D
  have hv (r : Sh) (hr : algebraMap Sh A r = 0) : r • B.unit = 0 := by
    change r ∈ RingHom.ker (AdicCompletion.evalₐ (Ideal.span {h}) n).toRingHom at hr
    rw [AdicCompletion.ker_evalₐ_eq_map_pow _ (Submodule.fg_span_singleton _), Ideal.map_pow,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨a, rfl⟩ := hr
    erw [mul_comm, mul_smul, hk, smul_zero]
  obtain ⟨l⟩ := scalarLift M.presentation (coeffSurj n) B hv
  exact ⟨presentation.fullyFaithfulFunctor.preimage (M.embed_presentation.some.hom.app A ≫ l)⟩

private theorem coeffUnique (M : DiscreteModel) (n : ℕ) (D : IAlgebra)
    (f g : M.embed.obj (coefficients.obj (op n)) ⟶ D) : f = g := by
  apply presentation.functor.map_injective
  apply (cancel_epi (M.embed_presentation.some.inv.app (coefficients.obj (op n)))).mp
  exact uniqueMap M.presentation (coeffSurj n) _ _

private theorem coefficientMap {J : Type*} [Category* J]
    (M : DiscreteModel) (D : ℕᵒᵖ ⥤ J ⥤ IAlgebra)
    (hk : ∀ (n : ℕ) j, (h₀)^n • (presentation.functor.obj ((D.obj (op n)).obj j)).unit = 0) :
    Nonempty (coefficients ⋙ M.embed ⋙ Functor.const J ⟶ D) := by
  let f (n : ℕᵒᵖ) (j : J) := (coeffLift M n.unop _ (hk n.unop j)).some
  refine ⟨{ app := fun n => { app := f n
                              naturality := fun _ _ _ => coeffUnique M n.unop _ _ _ }
            naturality := ?_ }⟩
  exact fun m n u => NatTrans.ext (funext fun j => coeffUnique M m.unop _ _ _)

end CoefficientMaps

private theorem preCone {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)
    {A B : C} {D : J ⥤ C} (u : A ⟶ B) (hu : W u)
    {c : (Functor.const J).obj B ⟶ D} (hc : IsHomotopyLimitCone W c) :
    IsHomotopyLimitCone W ((Functor.const J).map u ≫ c) := by
  let Q := (diagramEquivalences W J).Q
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ Q := Localization.Construction.fac _ _
  have hn : (derivedConst W J).map (W.Q.map u) ≫ eqToHom (Functor.congr_obj fac B) =
      eqToHom (Functor.congr_obj fac A) ≫ Q.map ((Functor.const J).map u) :=
    by simpa only [eqToHom_app, Functor.comp_map] using (eqToHom fac).naturality u
  have : IsIso (W.Q.map u) := W.Q_inverts u hu
  intro X
  have hb := ((asIso (W.Q.map u)).homToEquiv (Z := W.Q.obj X)).bijective
  simpa only [Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
    Category.assoc, reassoc_of% hn] using (hc X).comp hb

local notation "hs" => algebraMap S Sh h

private def StrictQuotients {J : Type*} [Category* J] {Y : J ⥤ IAlgebra}
    {D : ℕᵒᵖ ⥤ J ⥤ IAlgebra} (π : (Functor.const ℕᵒᵖ).obj Y ⟶ D) : Prop :=
  ∀ (j : J) (n : ℕ) (i : ℤ),
    let p := (underlying.map ((π.app (op n)).app j)).f i
    Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (hs) ^ n • y

private theorem quotientLimit {J : Type*} [Category* J] {Y : J ⥤ IAlgebra}
    {D : ℕᵒᵖ ⥤ J ⥤ IAlgebra} {π : (Functor.const ℕᵒᵖ).obj Y ⟶ D}
    {X : J ⥤ IAlgebra} (u : X ⟶ Y) (hu : diagramEquivalences weakEquivalences _ u)
    (hq : StrictQuotients ((Functor.const ℕᵒᵖ).map u ≫ π))
    (hc : ∀ j, Nonempty (IsLimit ((((evaluation J IAlgebra).obj j) ⋙ underlying).mapCone
      (⟨Y, π⟩ : Cone D)))) :
    IsHomotopyLimitCone (diagramEquivalences weakEquivalences J) ((Functor.const ℕᵒᵖ).map u ≫ π) := by
  apply preCone _ u hu
  apply Precision.tower_family π (fun j => (hc j).some)
  intro j n
  let q := (Functor.const ℕᵒᵖ).map u ≫ π
  have hp : Epi (underlying.map ((q.app (op n)).app j)) :=
    HomologicalComplex.epi_of_epi_f _ fun i => (ModuleCat.epi_iff_surjective _).mpr (hq j n i).1
  apply epi_of_epi_fac (f := underlying.map ((q.app (op (n+1))).app j))
    (h := underlying.map ((q.app (op n)).app j))
  erw [← Functor.map_comp, ← NatTrans.comp_app, ← q.naturality, Functor.const_obj_map,
    Category.id_comp]

section SpanExtension

/-- Paper: Complete Theorem I.1.6.4.3, p. 46, and Theorem I.3.5.1.1, p. 98.
Reconstruction: for a single span B ← D → X of positive ℐ-algebras,
resolve the right leg functorially by T → R over D → X and extend it
to a square with B → Z. When D → B is weak, require T → D, R → X
and R → Z to be weak. No universal property is required of Z. -/
private theorem algebraSpanExtension : Nonempty (Roofs.Exchange (WH)) := by
  sorry

end SpanExtension

section ScalarExtension

variable (P : DiscreteModel) (J : Type 1) [Category.{0} J]

local notation "Vt" => diagramEquivalences (diagramEquivalences (WH) J) ℕᵒᵖ
local notation "Ct" => (coefficients ⋙ P.embed ⋙ Functor.const J) ⋙
  Functor.obj (Functor.whiskeringRight J _ _) (ResA)

/-- Paper: Complete Theorem I.3.5.1.1, p. 98.
Reconstruction: strictification for the discrete scalar tower. Only objects
and arrows under the scalars must lift, with no uniqueness of lifts. -/
private theorem strictCoefficientActions : BaseChange.PresentsUnder (Vt) (Ct) :=
  Roofs.tower algebraSpanExtension.some _

private theorem restrictedScalar (n : ℕ) :
    ScalarQuotient.IsScalar ((Ht)^n) ((ResA).obj (P.embed.obj (coefficients.obj (op n)))) := by
  let M := P.presentation
  let A := coefficients.obj (op n)
  let B := M.embed.obj A
  apply ScalarQuotient.of_iso (restrictTaylor.mapIso (P.embed_presentation.some.app A))
  constructor
  · intro I p hp
    have hi := ModuleCat.isZero_iff_subsingleton.mp (M.zero_off A I p hp)
    exact ModuleCat.isZero_iff_subsingleton.mpr hi
  intro I
  let v := (M.value A I).hom
  have hi := (ConcreteCategory.bijective_of_isIso v).injective
  have hv (r : Habiro) :
      v (r • ScalarQuotient.unitAt (restrictObject B) I) = taylorLevel n r := by
    change (M.value A I).hom (taylor r • unitAt B I) = _
    rw [map_smul, unitAt, ← ModuleCat.comp_apply, M.injection, M.unit_value]
    change taylor r • (1 : A) = _
    rw [Algebra.smul_def, mul_one]
    exact AdicCompletion.evalₐ_liftRingHom _ taylorLevel taylorLevel_compat n r
  constructor
  · intro x
    obtain ⟨r, hr⟩ := taylorLevel_surjective n (v x)
    exact ⟨r, hi (hr.symm.trans (hv r).symm)⟩
  · intro r
    rw [← map_pow, ← Ideal.mem_span_singleton, ← taylorLevel_ker, RingHom.mem_ker, ← hv]
    exact ⟨fun h => (congrArg v h).trans (map_zero _), fun h => hi (h.trans (map_zero _).symm)⟩

private theorem regularCoefficientModels : BaseChange.HasQuotientModels (Ct) :=
  BaseChange.models _ (fun n _ => restrictedScalar P n.unop)

end ScalarExtension

private theorem exactTaylorProjection {A B : IAlgebra} (n : ℕ) (p : A ⟶ B)
    (hr : ∀ i, IsSMulRegular ((underlying.obj A).X i) (hs))
    (hp : ∀ i, let q := (underlying.map p).f i
      Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, x = (hs)^n • y) :
    BaseChange.ExactQuotient ((Ht)^n) ((Ev).map ((ResA).map p)) := by
  apply BaseChange.exact_of_quotient
  · intro i
    have hreg := (hr i).pow n
    rw [← taylor_algebraMap, ← map_pow] at hreg
    exact hreg
  · intro i
    have hq := hp i
    rw [← taylor_algebraMap, ← map_pow] at hq
    exact hq

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. Multiplicative base change.
When the map induces equivalences on the polynomial tower and the target
has h-regular terms, its strict quotients give the binary coproduct in
the localization of towers of families. -/
private theorem quotientCoproduct (P : DiscreteModel) {J : Type 1} [Category.{0} J]
    {C : J ⥤ CA} {Z : J ⥤ IAlgebra}
    (η : C ⟶ Z ⋙ ResA) (hη : ∀ X, IsIso ((Poly).map ((EH).map (η.app X))))
    (hr : ∀ X i, IsSMulRegular ((underlying.obj (Z.obj X)).X i) (hs))
    {D : ℕᵒᵖ ⥤ J ⥤ IAlgebra} (π : (Functor.const ℕᵒᵖ).obj Z ⟶ D)
    (s : coefficients ⋙ P.embed ⋙ Functor.const J ⟶ D) (hq : StrictQuotients π) :
    let U := (Functor.whiskeringRight J _ _).obj (ResA)
    let Q := (diagramEquivalences (diagramEquivalences (WH) J) ℕᵒᵖ).Q
    let left : (Functor.const ℕᵒᵖ).obj C ⟶ D ⋙ U :=
      (Functor.const ℕᵒᵖ).map η ≫ (Functor.constComp ℕᵒᵖ Z U).inv ≫ Functor.whiskerRight π U
    Nonempty (IsColimit (BinaryCofan.mk (Q.map left) (Q.map (Functor.whiskerRight s U)))) := by
  intro U Q left
  let f := (Functor.const ℕᵒᵖ).map η ≫ (Functor.constComp ℕᵒᵖ Z U).inv
  refine BaseChange.tower (strictCoefficientActions P J) (regularCoefficientModels P J)
    left (Functor.whiskerRight s U) f (Functor.whiskerRight π U) ((Category.assoc _ _ _).symm) ?_ ?_
  · intro n j
    change IsIso ((Poly).map ((EH).map (η.app j ≫ 𝟙 _)))
    rw [Category.comp_id]
    exact hη j
  · intro n j
    exact exactTaylorProjection n.unop ((π.app n).app j) (hr j) (hq j n.unop)

/-- The completion test only needs the comparison at h. Propagate to all
powers on complexes, then use the strict quotient tower with its canonical
coefficient maps to apply the multiplicative base change criterion. -/
private theorem taylorLimit (P : DiscreteModel) {J : Type 1} [Category.{0} J]
    {C : J ⥤ CA} {Y : J ⥤ IAlgebra}
    (η : C ⟶ Y ⋙ ResA) (hη : ∀ X, IsIso ((redH).map ((EH).map (η.app X))))
    (hr : ∀ X I i, IsSMulRegular (((presentation.functor.obj (Y.obj X)).level I).X i) (hs))
    (hc : ∀ X, IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht)) :
    IsTaylorLimit P η := by
  have hc' (X : J) : IsDerivedCompleteAt
      (DerivedCategory.Q.obj (underlying.obj (Y.obj X))) (hs) := by
    have e := (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro Sh taylor
      (DerivedCategory.Q.obj (underlying.obj (Y.obj X))) (Ht)).mp
      (isDerivedCompleteAt_iff_isIso.mp (hc X))
    rw [taylor_algebraMap] at e
    exact isDerivedCompleteAt_iff_isIso.mpr e
  obtain ⟨D, c, u, hu, hl, hq⟩ := TaylorQuotients.exists_tower Y hr hc'
  let π := (Functor.const ℕᵒᵖ).map u ≫ c.π
  have hπ : StrictQuotients π := fun X n i => hq n X (FintypeCat.of (Fin 1)) i
  have hk (n : ℕ) (X : J) :
      (hs)^n • (presentation.functor.obj ((D.obj (op n)).obj X)).unit = 0 := by
    let f := presentation.functor.map (u.app X ≫ (c.π.app (op n)).app X)
    rw [← f.unit, ← map_smul]
    exact ((hq n X (FintypeCat.of (Fin 0)) 0).2 _).mpr ⟨_, rfl⟩
  obtain ⟨s⟩ := coefficientMap P D hk
  exact ⟨D, π, s, quotientLimit u hu hπ hl,
    quotientCoproduct P η (fun X => RelativeTotal.polynomial_map_iso (hη X))
      (fun X i => hr X (FintypeCat.of (Fin 1)) i) π s hπ⟩

/-- An affine comparison before completion. The span has to be a span of
diagrams to extend over the charts of an arbitrary smooth scheme. -/
private def AffineReduction (E : Schᵒᵖ ⥤ CA) : Prop :=
  ∃ (W : Sm ⥤ CA) (a : W ⟶ habiroAlgebraFunctor) (b : W ⟶ (Sp) ⋙ E),
    diagramEquivalences (WH) _ a ∧ ∀ A, IsIso ((redH).map ((EH).map (b.app A)))

section SiteModels
open Masullo.Complete.UncompletedCrystalline
local notation "C₀" => Descent.smoothSchemes.ι.op ⋙ Comparison.globalAlgebra
local notation "Z₀" => (C₀) ⋙ Ev
local notation "ch(" X ")" => Descent.chartRings X ⋙ Sp
local notation "ModH" => (ModuleCat Habiro : Type 1)

private def siteAffine : habiroAlgebraFunctor ⟶ (Sp) ⋙ C₀ := Comparison.affineMap

private theorem siteAffine_weak : diagramEquivalences (WH) Sm siteAffine :=
  fun A => Comparison.affineMap_weak A

private theorem siteCharts (X : Sch) : IsHomotopyLimitCone (WH) (chartCone (C₀) X) :=
  Comparison.chart_limit X

private theorem siteDiagram (X : Sch) :
    IsHomotopyLimit (WH) (diagram X ⋙ (RelativeAlgebra.discrete Habiro).embed)
      ((C₀).obj (op X)) := by
  apply Comparison.finite_limit
  exact (Comparison.transportCone (WH) (chartCone (C₀) X) (siteCharts X)
    (Functor.whiskerLeft (Descent.chartRings X) siteAffine) (fun _ => siteAffine_weak _)).1

private theorem siteInput : IsIso habiroAlgebraToCohomology := by
  apply isIso_habiroAlgebraToCohomology
  have h : IsIso (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (Comparison.actual_unit A)
  have : IsIso (habiroCohomologyUnit ≫ strictIso.hom) := strictIso_fac.symm ▸ h
  exact IsIso.of_isIso_comp_right habiroCohomologyUnit strictIso.hom

private def siteChartsIso (X : Sch) :
    (ch(X) ⋙ C₀) ⋙ EH ≅ chartRule X ⋙ DerivedCategory.Q := by
  have : IsIso (Functor.whiskerRight siteAffine (EH)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (siteAffine_weak A)
  have := siteInput
  exact Functor.isoWhiskerLeft (Descent.chartRings X)
    ((asIso (Functor.whiskerRight siteAffine (EH))).symm ≪≫
      asIso habiroAlgebraToCohomology ≪≫ strictIso)

private theorem siteChartsIso_fac (X : Sch) (U : X.obj.AffineEtaleᵒᵖ) :
    let A := (Descent.chartRings X).obj U
    (EH).map (siteAffine.app A) ≫ (siteChartsIso X).hom.app U =
      habiroAlgebraToCohomology.app A ≫ strictIso.hom.app A := by
  have : IsIso (Functor.whiskerRight siteAffine (EH)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (siteAffine_weak A)
  intro A
  exact (asIso (Functor.whiskerRight siteAffine (EH))).hom_inv_id_app_assoc A
    (habiroAlgebraToCohomology.app A ≫ strictIso.hom.app A)

private def sectionsLift (F : Schᵒᵖ ⥤ Cx) (X : Sch)
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : ch(X) ⋙ F ⟶ V) :
    F.obj (op X) ⟶ limit V :=
  limit.lift V ⟨_, chartCone F X ≫ l⟩

private theorem sectionsLift_π (F : Schᵒᵖ ⥤ Cx) (X : Sch)
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : ch(X) ⋙ F ⟶ V) (U : X.obj.AffineEtaleᵒᵖ) :
    sectionsLift F X l ≫ limit.π V U = F.map (chartArrow U).op ≫ l.app U :=
  limit.lift_π _ _

/-- Paper: Complete §I.2.3.1, p. 63, and Theorem I.3.2.1.4, p. 85.
Reconstruction: replace the affine bar algebra on the smooth site by an
étale hypersheaf of algebras. Test descent additively against injective
models of the new values, independently of the paired-site comparison. -/
private theorem etaleAlgebraReplacement :
    ∃ (E : Schᵒᵖ ⥤ CA) (f : (C₀) ⟶ E), ∀ X : Sch,
      IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj)
        (Functor.whiskerLeft ch(X) (Functor.whiskerRight f (Ev))) ∧
      ∀ V : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev),
        (∀ U, QuasiIso (V.unit.app U)) ∧ QuasiIso (sectionsLift (E ⋙ Ev) X V.unit) := by
  sorry

/-- Paper: Complete (I.2.3.1.3), p. 63, and Theorem I.3.2.1.4, p. 85.
Reconstruction: compare a local equivalence of presheaf complexes with
the given paired injective models. The comparison is only additive.
No descent of F or quasi-isomorphism on sections is assumed here. -/
private theorem pairedUnit (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
    {F : Schᵒᵖ ⥤ Cx} (u : (Z₀) ⟶ F)
    (hu : ∀ X : Sch, IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj)
      (Functor.whiskerLeft ch(X) u)) :
    ∃ (c : ∀ X : Sch, (QH).obj ((Z₀).obj (op X)) ≅ (ιD).obj (cohomology X))
      (l : ∀ X : Sch, ch(X) ⋙ F ⟶ (M.model X).val),
      (∀ X, IsChartProjection X (fun U => (c X).inv ≫
        (EH).map ((chartCone (C₀) X).app (op U)) ≫ (siteChartsIso X).hom.app (op U))) ∧
      (∀ X U, (QH).map ((Functor.whiskerLeft ch(X) u).app U) ≫ (QH).map ((l X).app U) =
        (siteChartsIso X).hom.app U ≫ (QH).map ((M.model X).unit.app U)) ∧
      (∀ X, (QH).map (u.app (op X)) ≫ (QH).map (sectionsLift F X (l X)) =
        (c X).hom ≫ PairedSite.siteToEtale N M X) ∧
      (∀ {X Y : Sch} (g : X ⟶ Y), (QH).map (F.map g.op) ≫ (QH).map (sectionsLift F X (l X)) =
        (QH).map (sectionsLift F Y (l Y)) ≫ M.pullback g) := by
  refine Paired.comparison N M u hu siteChartsIso ?_
  intro X U
  refine (siteChartsIso_fac X U).trans ?_
  let A := (Descent.chartRings X).obj U
  have h := NatTrans.congr_app strictIso_fac A
  rw [NatTrans.comp_app, Functor.whiskerRight_app] at h
  erw [habiroAlgebraToCohomology, NatTrans.comp_app, Category.assoc, h, (QH).map_comp]
  rfl

private theorem local_factor {I : Type 1} [Category.{0} I] [EssentiallySmall.{0} I]
    (J : GrothendieckTopology I) {F G H K : Iᵒᵖ ⥤ Cx} (u : F ⟶ G) (l : G ⟶ K) (v : H ⟶ K)
    (b : F ⋙ QH ≅ H ⋙ QH) (hu : IsLocalQuasiIso J u) (hv : IsLocalQuasiIso J v)
    (he : ∀ i, (QH).map (u.app i) ≫ (QH).map (l.app i) = b.hom.app i ≫ (QH).map (v.app i)) :
    IsLocalQuasiIso J l := by
  intro n
  let T := (Functor.whiskeringRight Iᵒᵖ _ _).obj (DerivedCategory.homologyFunctor ModH n)
  let Qw := (Functor.whiskeringRight Iᵒᵖ _ _).obj (QH)
  have hl {A B : Iᵒᵖ ⥤ Cx} (w : A ⟶ B) :
      J.W (T.map (Qw.map w)) ↔
        J.W (Functor.whiskerRight w (HomologicalComplex.homologyFunctor ModH (.up ℤ) n)) := by
    let a := DerivedCategory.homologyFunctorFactors ModH n
    exact MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
      (Functor.isoWhiskerLeft A a) (Functor.isoWhiskerLeft B a)
      (NatTrans.ext (funext fun i => (a.hom.naturality (w.app i)).symm)))
  have e : Qw.map u ≫ Qw.map l = b.hom ≫ Qw.map v := NatTrans.ext (funext he)
  have h := (J.W_iff _).mp ((hl u).mpr (hu n))
  have h' := (J.W_iff _).mp ((hl v).mpr (hv n))
  apply (hl l).mp
  rw [J.W_iff, ← isIso_comp_left_iff ((presheafToSheaf J ModH).map (T.map (Qw.map u))),
    ← Functor.map_comp, ← T.map_comp, e, T.map_comp, Functor.map_comp]
  infer_instance

private theorem etaleCharts (E : Schᵒᵖ ⥤ CA) (X : Sch)
    (V : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev))
    (hv : ∀ U, QuasiIso (V.unit.app U)) (hd : QuasiIso (sectionsLift (E ⋙ Ev) X V.unit)) :
    IsHomotopyLimitCone (WH) (chartCone E X) := by
  let k := (equivSmallModel.{0} X.obj.AffineEtale).symm.op
  obtain ⟨b, hb⟩ := V.bounded
  apply Comparison.Replacement.of_test k _
  exact (Comparison.Replacement.injective_iff k (chartCone E X) V.unit hv b hb
    (fun n => (sheafificationAdjunction (Scheme.AffineEtale.topology X.obj) ModH).map_injective _ (V.injective n))
    _ (limit.isLimit V.val) _ (fun i => sectionsLift_π (E ⋙ Ev) X V.unit i)).mpr hd

private theorem site_mod_h (E : Schᵒᵖ ⥤ CA) (f : (C₀) ⟶ E)
    (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
    (c : ∀ X : Sch, (EH).obj ((C₀).obj (op X)) ≅ (ιD).obj (cohomology X))
    (e : ∀ X : Sch, (EH).obj (E.obj (op X)) ≅ M.sections X)
    (hf : ∀ X, (EH).map (f.app (op X)) ≫ (e X).hom = (c X).hom ≫ PairedSite.siteToEtale N M X) :
    AffineReduction E := by
  refine ⟨habiroAlgebraFunctor, 𝟙 _, siteAffine ≫ Functor.whiskerLeft (Sp) f, ?_, ?_⟩
  · intro A
    change QuasiIso ((Ev).map (𝟙 _))
    rw [(Ev).map_id]
    infer_instance
  intro A
  let X := TaylorNatural.smoothSpec.obj (op A)
  have : IsIso ((EH).map (siteAffine.app A)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (siteAffine_weak A)
  have := PairedSite.siteToEtale_reduction N M X
  change IsIso ((redH).map ((EH).map (siteAffine.app A ≫ f.app (op X))))
  rw [Functor.map_comp, Functor.map_comp, isIso_comp_left_iff,
    ← isIso_comp_right_iff _ ((redH).map (e X).hom), ← Functor.map_comp, hf, Functor.map_comp]
  infer_instance

end SiteModels

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Realize the unit of étale
hypersheafification before completion by a strict map of Habiro diagrams.
The étale diagram satisfies descent on affine charts, and the affine unit
is an equivalence modulo h. -/
private theorem strictSiteModels :
    ∃ (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
      (C E : Schᵒᵖ ⥤ CA) (f : C ⟶ E)
      (c : ∀ X : Sch, (EH).obj (C.obj (op X)) ≅ (ιD).obj (cohomology X))
      (e : ∀ X : Sch, (EH).obj (E.obj (op X)) ≅ M.sections X),
      (∀ X : Sch, IsSiteToEtale M X (f.app (op X)) (c X) (e X)) ∧
      (∀ X : Sch, (EH).map (f.app (op X)) ≫ (e X).hom =
        (c X).hom ≫ PairedSite.siteToEtale N M X) ∧
      (∀ {X X' : Sch} (g : X ⟶ X'),
        (EH).map (E.map g.op) ≫ (e X).hom = (e X').hom ≫ M.pullback g) ∧
      (∀ X, IsHomotopyLimitCone (WH) (chartCone E X)) ∧ AffineReduction E := by
  obtain ⟨N⟩ := PairedSite.nonempty_naturalComparison
  obtain ⟨M⟩ := PairedSite.nonempty_habiroModel
  obtain ⟨E, f, h⟩ := etaleAlgebraReplacement
  obtain ⟨c, l, hc, hl, hf, hn⟩ := pairedUnit N M (Functor.whiskerRight f (Ev)) (fun X => (h X).1)
  let V (X : Sch) : HyperModel (Scheme.AffineEtale.topology X.obj)
      ((Descent.chartRings X ⋙ Sp) ⋙ E ⋙ Ev) :=
    { val := (M.model X).val
      isSheaf := (M.model X).isSheaf
      injective := (M.model X).injective
      bounded := (M.model X).bounded
      unit := l X
      isLocal := local_factor _ _ _ _ (siteChartsIso X) (h X).1 (M.model X).isLocal (hl X) }
  have hd (X : Sch) := (h X).2 (V X)
  have he (X : Sch) := etaleCharts E X (V X) (hd X).1 (hd X).2
  let e (X : Sch) : (EH).obj (E.obj (op X)) ≅ M.sections X :=
    @asIso _ _ _ _ ((QH).map (sectionsLift (E ⋙ Ev) X (l X)))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hd X).2)
  refine ⟨N, M, _, E, f, c, e, ?_, hf, hn, he, site_mod_h E f N M c e hf⟩
  intro X
  let F := Descent.chartRings X ⋙ Sp
  refine ⟨siteDiagram X, _, _, Functor.whiskerLeft (Descent.chartRings X) siteAffine,
    Functor.whiskerLeft F f, chartCone _ X, chartCone E X, siteChartsIso X,
    (M.model X).val, l X, 𝟙 _, fun _ => siteAffine_weak _, siteCharts X, he X, ?_,
    (h X).1, hc X, ?_⟩
  · exact NatTrans.ext (funext fun U => f.naturality (chartArrow U).op)
  intro U
  refine ⟨(hd X).1 U, quasiIso_of_isIso _, siteChartsIso_fac X U, ?_, ?_⟩
  · erw [NatTrans.id_app, (QH).map_id, Category.comp_id]
    exact hl X U
  · erw [NatTrans.id_app, (QH).map_id, Category.comp_id]
    exact ((QH).map_comp ((E ⋙ Ev).map (chartArrow U).op) ((l X).app U)).symm.trans ((congrArg (QH).map
      (sectionsLift_π (E ⋙ Ev) X (l X) U).symm).trans ((QH).map_comp _ _))

section Reductions

variable {J : Type 1} [Category.{0} J]

/-- An equivalence after derived reduction at h, at every object. -/
private def ModEquiv {D E : J ⥤ CA} (u : D ⟶ E) : Prop :=
  ∀ X, IsIso ((redH).map ((EH).map (u.app X)))

private theorem modEquiv_of_weak {D E : J ⥤ CA} {u : D ⟶ E}
    (hu : diagramEquivalences (WH) _ u) : ModEquiv u := by
  intro X
  have : IsIso ((EH).map (u.app X)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((Ev).map (u.app X))).mpr (hu X)
  exact (redH).map_isIso _

private theorem modEquiv_restrict {D E : J ⥤ IAlgebra} {u : D ⟶ E}
    (hu : diagramEquivalences weakEquivalences _ u) :
    ModEquiv (Functor.whiskerRight u (ResA)) := by
  apply modEquiv_of_weak
  intro X
  have : QuasiIso (underlying.map (u.app X)) := hu X
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (underlying.map (u.app X))
    (ModuleCat.restrictScalars taylor)

private theorem ModEquiv.comp {D E F : J ⥤ CA} {u : D ⟶ E} {v : E ⟶ F}
    (hu : ModEquiv u) (hv : ModEquiv v) : ModEquiv (u ≫ v) := by
  intro X
  have := hu X
  have := hv X
  rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem ModEquiv.cancel {D E F : J ⥤ CA} {u : D ⟶ E} {v : E ⟶ F}
    (h : ModEquiv (u ≫ v)) (hv : ModEquiv v) : ModEquiv u := by
  intro X
  have := hv X
  have e := h X
  rwa [NatTrans.comp_app, Functor.map_comp, Functor.map_comp, isIso_comp_right_iff] at e

/-- Zigzags of strict maps of diagrams, each invertible modulo h. -/
private def ModZigzag : (J ⥤ CA) → (J ⥤ CA) → Prop :=
  Relation.EqvGen fun D E => ∃ u : D ⟶ E, ModEquiv u

/-- A map along which arrows lift after a weak replacement of their source. -/
private def LiftsArrows {D E : J ⥤ CA} (j : D ⟶ E) : Prop :=
  ∀ {C : J ⥤ CA} (f : C ⟶ E), ∃ (C' : J ⥤ CA) (i : C' ⟶ C) (g : C' ⟶ D),
    diagramEquivalences (WH) _ i ∧ i ≫ f = g ≫ j

/-- Paper: Complete Theorem I.3.2.1.4, p. 85.
Reconstruction: locality of a complete algebra for a single arrow invertible
modulo h. Represent the resulting morphism by a span with a weak left leg
along which arrows lift. There are no descent or regularity conditions. -/
private theorem extendToComplete {Y : J ⥤ IAlgebra}
    (hc : ∀ X, IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht))
    {D E : J ⥤ CA} (u : D ⟶ E) (θ : D ⟶ Y ⋙ ResA) (hu : ModEquiv u) (ht : ModEquiv θ) :
    ∃ (F : J ⥤ CA) (j : F ⟶ E) (v : F ⟶ Y ⋙ ResA),
      diagramEquivalences (WH) _ j ∧ LiftsArrows j ∧ ModEquiv v := by
  refine Spans.extend Spans.squares u θ (fun X => ?_) hu ht
  let e := (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (e.app (underlying.obj (Y.obj X))) (Ht)).mp (hc X)

private def ModSpan (Y : J ⥤ IAlgebra) (E : J ⥤ CA) : Prop :=
  ∃ (D : J ⥤ CA) (u : D ⟶ E) (θ : D ⟶ Y ⋙ ResA), ModEquiv u ∧ ModEquiv θ

private theorem modSpan_iff {Y : J ⥤ IAlgebra}
    (hc : ∀ X, IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht))
    {E F : J ⥤ CA} (h : ModZigzag E F) : ModSpan Y E ↔ ModSpan Y F := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel E F h =>
    obtain ⟨w, hw⟩ := h
    constructor
    · rintro ⟨D, u, θ, hu, ht⟩
      exact ⟨D, u ≫ w, θ, hu.comp hw, ht⟩
    · rintro ⟨D, u, θ, hu, ht⟩
      obtain ⟨B, j, v, hj, hl, hv⟩ := extendToComplete hc u θ hu ht
      obtain ⟨A, i, g, hi, e⟩ := hl w
      have hi' := modEquiv_of_weak hi
      have hg : ModEquiv (g ≫ j) := e ▸ hi'.comp hw
      exact ⟨A, i, g ≫ v, hi', (hg.cancel (modEquiv_of_weak hj)).comp hv⟩

section DiscreteComparison
local notation "Coeff" => RelativeTotal.restrictAlgebras taylor

private def moduleIso (A : CommAlgCat.{0} Sh) :
    (ModuleCat.restrictScalars taylor).obj (ModuleCat.of Sh A) ≅
      ModuleCat.of Habiro ((Coeff).obj A) :=
  { hom := ModuleCat.homEquiv.symm
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => Algebra.smul_def (taylor r) (show A from x) }
    inv := ModuleCat.homEquiv.symm
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => (Algebra.smul_def (taylor r) (show A from x)).symm }
    hom_inv_id := rfl
    inv_hom_id := rfl }

private def restrictedDiscrete (P : DiscreteAlgebras (CommRingCat.of Sh)) : Totals.Discrete where
  embed := P.embed ⋙ restrictTaylor
  zero_off A I p hp := by
    have hsub := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A I p hp)
    exact ModuleCat.isZero_iff_subsingleton.mpr hsub
  value A I := (ModuleCat.restrictScalars taylor).mapIso (P.value A I) ≪≫ moduleIso A
  injection A {I J} u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (P.injection A u) x
  map_value {A B} f I := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (P.map_value f I) x
  unit_value A := P.unit_value A
  mul_value A I J x y := P.mul_value A I J x y

private def restrictEmbed (P : DiscreteModel) :
    (Coeff) ⋙ (RelativeAlgebra.discrete Habiro).embed ≅ P.embed ⋙ ResA :=
  Totals.discreteIso (restrictedDiscrete P.presentation) ≪≫
    Functor.isoWhiskerRight P.embed_presentation.some.symm restrictTaylor

end DiscreteComparison

/-- Paper: Complete Theorem I.1.6.4.3, p. 46, and Theorem I.3.2.1.4, p. 85.
Reconstruction: compare the two orders of restricting scalars and taking
the homotopy limit of the same cosimplicial algebra. Only a zigzag after
reduction is needed. No comparison of the two affine nerves is assumed. -/
private theorem totalizationRestriction {P : DiscreteModel} (T : Totalization P) :
    let W := (Functor.whiskeringRight SimplexCategory _ _).obj
      (RelativeTotal.restrictAlgebras taylor)
    ModZigzag ((Affine.commonFunctor ⋙ W) ⋙ RelativeAlgebra.functor Habiro)
      (algebraFunctor T ⋙ ResA) := by
  obtain ⟨e⟩ := Totals.family T (ResA) rfl (restrictEmbed P) Affine.commonFunctor
  obtain ⟨D, a, b, ha, hb⟩ := Spans.of_iso Spans.squares e
  exact .trans _ D _ (.symm _ _ (.rel _ _ ⟨a, modEquiv_of_weak ha⟩))
    (.rel _ _ ⟨b, modEquiv_of_weak hb⟩)

private theorem affineTaylorReduction {P : DiscreteModel} (T : Totalization P) :
    ModZigzag habiroAlgebraFunctor (algebraFunctor T ⋙ ResA) := by
  obtain ⟨u, hu⟩ := AlgebraExpansion.exists_comparison
  exact .trans _ _ _ (.rel _ _ ⟨u, hu⟩) (totalizationRestriction T)

private theorem affineZigzag {P : DiscreteModel} {T : Totalization P} (G : Descent.GlobalModel T)
    {E : Schᵒᵖ ⥤ CA} (ha : AffineReduction E) :
    ModZigzag ((Sp) ⋙ E) ((Sp) ⋙ G.value ⋙ ResA) := by
  obtain ⟨D, a, b, ha, hb⟩ := ha
  obtain ⟨W, l, r, hl, hr⟩ := affineAgreement G
  have hm : ModZigzag ((Sp) ⋙ E) habiroAlgebraFunctor :=
    .trans _ D _ (.symm _ _ (.rel _ _ ⟨b, hb⟩)) (.rel _ _ ⟨a, modEquiv_of_weak ha⟩)
  have hn : ModZigzag (algebraFunctor T ⋙ ResA) ((Sp) ⋙ G.value ⋙ ResA) :=
    .trans _ (W ⋙ ResA) _ (.rel _ _ ⟨_, modEquiv_restrict hr⟩)
      (.symm _ _ (.rel _ _ ⟨_, modEquiv_restrict hl⟩))
  exact .trans _ _ _ hm (.trans _ _ _ (affineTaylorReduction T) hn)

/-- Paper: Complete Theorem I.3.2.1.4, p. 85.
Reconstruction: étale descent for the global model and extension of a
zigzag modulo h from smooth affines to smooth schemes. This only compares
objects up to zigzag, without choosing a direction for the comparison. -/
private theorem chartGluing {P : DiscreteModel} (T : Totalization P) :
    ∃ G : Descent.GlobalModel T,
      (∀ X, IsHomotopyLimitCone weakEquivalences (chartCone G.value X)) ∧
      ∀ E : Schᵒᵖ ⥤ CA, (∀ X, IsHomotopyLimitCone (WH) (chartCone E X)) →
        ModZigzag ((Sp) ⋙ E) ((Sp) ⋙ G.value ⋙ ResA) → ModZigzag E (G.value ⋙ ResA) := by
  sorry

end Reductions

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Extend the affine Taylor
comparison over étale charts. Resolve the incoming arrow together with
its target so that the comparison is strict and the completed model has
h-regular terms. Only reduction modulo h is required of this lift. -/
private theorem liftAffineReduction {P : DiscreteModel} (T : Totalization P)
    {C E : Schᵒᵖ ⥤ CA} (f : C ⟶ E)
    (hlim : ∀ X, IsHomotopyLimitCone (WH) (chartCone E X)) (ha : AffineReduction E) :
    ∃ (G : Descent.GlobalModel T) (Y : Schᵒᵖ ⥤ IAlgebra) (r : Y ⟶ G.value)
      (C' E' : Schᵒᵖ ⥤ CA) (f' : C' ⟶ E') (i : C' ⟶ C) (j : E' ⟶ E) (θ : E' ⟶ Y ⋙ ResA),
      diagramEquivalences weakEquivalences _ r ∧
      (∀ X, IsHomotopyLimitCone weakEquivalences (chartCone G.value X)) ∧
      (∀ X I n, IsSMulRegular (((presentation.functor.obj (Y.obj X)).level I).X n) (hs)) ∧
      diagramEquivalences (WH) _ i ∧ diagramEquivalences (WH) _ j ∧
      i ≫ f = f' ≫ j ∧ ∀ X, IsIso ((redH).map ((EH).map (θ.app X))) := by
  obtain ⟨G, hg, he⟩ := chartGluing T
  obtain ⟨Y, r, hr, hreg⟩ := RegularReplacement.cover G.value
  have hc (X : Schᵒᵖ) : IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht) := by
    have : IsIso ((Vg).map (r.app X)) := qca_r_isIso _ (hr X)
    exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso (asIso ((Vg).map (r.app X))) _).mpr
      (valueComplete G X)
  have h : ModSpan Y (G.value ⋙ ResA) := by
    refine ⟨_, _, 𝟙 _, modEquiv_restrict hr, ?_⟩
    intro X
    rw [NatTrans.id_app, (EH).map_id, (redH).map_id]
    infer_instance
  obtain ⟨D, u, θ, hu, ht⟩ := (modSpan_iff hc (he E hlim (affineZigzag G ha))).mpr h
  obtain ⟨E', j, v, hj, hl, hv⟩ := extendToComplete hc u θ hu ht
  obtain ⟨C', i, g, hi, e⟩ := hl f
  exact ⟨G, Y, r, C', E', g, i, j, v, hr, hg, hreg, hi, hj, e, hv⟩

private def habiroIso {A B : CA} {i : A ⟶ B} (hi : (WH) i) :
    (EH).obj A ≅ (EH).obj B :=
  @asIso _ _ _ _ ((EH).map i)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ ((Ev).map i)).mpr hi)

private theorem siteReplacement {M : PairedSite.HabiroModel} {X : Sch}
    {C E C' E' : CA} {f : C ⟶ E} {f' : C' ⟶ E'} {i : C' ⟶ C} {j : E' ⟶ E}
    (hi : (WH) i) (hj : (WH) j) (comm : i ≫ f = f' ≫ j)
    {c : (EH).obj C ≅ (ιD).obj (cohomology X)} {e : (EH).obj E ≅ M.sections X}
    (h : IsSiteToEtale M X f c e) :
    IsSiteToEtale M X f' (habiroIso hi ≪≫ c) (habiroIso hj ≪≫ e) := by
  obtain ⟨⟨a, ha⟩, B, L, k, u, π, ρ, b, Z, l, r, hk, hp, hρ, hu, hl, hπ, hU⟩ := h
  let J := X.obj.AffineEtaleᵒᵖ
  refine ⟨?_, B, L, k, u, (Functor.const J).map i ≫ π, (Functor.const J).map j ≫ ρ,
    b, Z, l, r, hk, preCone _ i hi hp, preCone _ j hj hρ, ?_, hl, ?_, ?_⟩
  · have : IsIso ((WH).Q.map i) := (WH).Q_inverts i hi
    refine ⟨(derivedConst (WH) _).map ((WH).Q.map i) ≫ a, fun D => ?_⟩
    have hb := ((asIso ((WH).Q.map i)).homToEquiv (Z := (WH).Q.obj D)).bijective
    simpa only [Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
      Category.assoc] using (ha D).comp hb
  · rw [Category.assoc, hu, ← Category.assoc, ← Functor.map_comp, comm, Functor.map_comp,
      Category.assoc]
  · convert hπ using 1
    funext U
    rw [NatTrans.comp_app, Functor.const_map_app, Functor.map_comp, Iso.trans_inv, Category.assoc,
      Category.assoc]
    exact congrArg (c.inv ≫ ·) ((habiroIso hi).inv_hom_id_assoc _)
  · intro U
    obtain ⟨hl', hr, h₁, h₂, h₃⟩ := hU U
    refine ⟨hl', hr, h₁, h₂, ?_⟩
    rw [NatTrans.comp_app, Functor.const_map_app, Functor.map_comp, Category.assoc, h₃,
      Iso.trans_hom, Category.assoc]
    rfl

private theorem replaceSquare {N : PairedSite.NaturalComparison} {M : PairedSite.HabiroModel}
    {C E C' E' : Schᵒᵖ ⥤ CA} {f : C ⟶ E} {f' : C' ⟶ E'} {i : C' ⟶ C} {j : E' ⟶ E}
    (hi : diagramEquivalences (WH) _ i) (hj : diagramEquivalences (WH) _ j) (comm : i ≫ f = f' ≫ j)
    {c : ∀ X : Sch, (EH).obj (C.obj (op X)) ≅ (ιD).obj (cohomology X)}
    {e : ∀ X : Sch, (EH).obj (E.obj (op X)) ≅ M.sections X}
    (hf : ∀ X : Sch, (EH).map (f.app (op X)) ≫ (e X).hom =
      (c X).hom ≫ PairedSite.siteToEtale N M X)
    (he : ∀ {X X' : Sch} (g : X ⟶ X'),
      (EH).map (E.map g.op) ≫ (e X).hom = (e X').hom ≫ M.pullback g) :
    let c' (X : Sch) := habiroIso (hi (op X)) ≪≫ c X
    let e' (X : Sch) := habiroIso (hj (op X)) ≪≫ e X
    (∀ X : Sch, (EH).map (f'.app (op X)) ≫ (e' X).hom =
      (c' X).hom ≫ PairedSite.siteToEtale N M X) ∧
    (∀ {X X' : Sch} (g : X ⟶ X'),
      (EH).map (E'.map g.op) ≫ (e' X).hom = (e' X').hom ≫ M.pullback g) := by
  constructor
  · intro X
    change (EH).map (f'.app (op X)) ≫ (EH).map (j.app (op X)) ≫ (e X).hom =
      ((EH).map (i.app (op X)) ≫ (c X).hom) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app, ← comm, NatTrans.comp_app,
      Functor.map_comp, Category.assoc, hf, Category.assoc]
  · intro X X' g
    change (EH).map (E'.map g.op) ≫ (EH).map (j.app (op X)) ≫ (e X).hom =
      ((EH).map (j.app (op X')) ≫ (e X').hom) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, j.naturality, Functor.map_comp, Category.assoc,
      he, Category.assoc]

private theorem siteReduction (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
    {C E : Schᵒᵖ ⥤ CA} (f : C ⟶ E)
    (c : ∀ X : Sch, (EH).obj (C.obj (op X)) ≅ (ιD).obj (cohomology X))
    (e : ∀ X : Sch, (EH).obj (E.obj (op X)) ≅ M.sections X)
    (hf : ∀ X : Sch, (EH).map (f.app (op X)) ≫ (e X).hom =
      (c X).hom ≫ PairedSite.siteToEtale N M X) (U : Schᵒᵖ) :
    IsIso ((redH).map ((EH).map (f.app U))) := by
  induction U using Opposite.rec with
  | op X =>
    have : IsIso ((redH).map (PairedSite.siteToEtale N M X)) :=
      PairedSite.siteToEtale_reduction N M X
    rw [← isIso_comp_right_iff _ ((redH).map (e X).hom), ← Functor.map_comp, hf,
      Functor.map_comp]
    infer_instance

private theorem qca_cancel_nat {D : Type*} [Category* D] {A B X Y U V : D}
    (g : A ⟶ B) (x : A ≅ X) (y : B ≅ Y) (u : X ⟶ U) (v : Y ⟶ V) [IsIso v]
    (p : X ⟶ Y) (q : U ⟶ V) (h : p ≫ v = u ≫ q)
    (hn : g ≫ y.hom ≫ v = x.hom ≫ u ≫ q) : g ≫ y.hom = x.hom ≫ p := by
  apply (cancel_mono v).mp
  rw [Category.assoc, hn, Category.assoc, h]

private theorem qca_unit {D : Type*} [Category* D] {A B C E F G K : D}
    (f : A ⟶ B) (c : A ⟶ C) (e : B ⟶ E) (p : C ⟶ E)
    (q : C ⟶ F) (s : E ⟶ G) (i : F ≅ G) (m : B ⟶ K) (y : K ⟶ G)
    (hf : f ≫ e = c ≫ p) (hq : q ≫ i.hom = p ≫ s) (hm : m ≫ y = e ≫ s) :
    f ≫ m ≫ y ≫ i.inv = c ≫ q := by
  rw [← Category.assoc m, hm, Category.assoc e, ← Category.assoc f, hf, Category.assoc,
    ← Category.assoc p, ← hq, Category.assoc q, Iso.hom_inv_id, Category.comp_id]

private theorem omegaComparison {P : DiscreteModel} {T : Totalization P}
    (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
    (G : Descent.GlobalModel T) {Y : Schᵒᵖ ⥤ IAlgebra} (r : Y ⟶ G.value)
    (hr : diagramEquivalences weakEquivalences _ r)
    (y : ∀ U : Sch, (Vg).obj (Y.obj (op U)) ≅ taylorCompletionFunctor.obj (M.sections U))
    (hn : ∀ {U U' : Sch} (g : U ⟶ U'),
      (Vg).map (Y.map g.op) ≫ (y U).hom = (y U').hom ≫ taylorCompletionFunctor.map (M.pullback g)) :
    ∃ z : ∀ U : Sch, (Vg).obj (G.value.obj (op U)) ≅ (etaleOmega M U).sections,
      (∀ U, (Vg).map (r.app (op U)) ≫ (z U).hom = (y U).hom ≫ etaleCompletion M U) ∧
      ∀ {U U' : Sch} (g : U ⟶ U'), (Vg).map (G.value.map g.op) ≫ (z U).hom =
        (z U').hom ≫ omegaPullback M g := by
  have hv (U : Sch) : IsIso ((Vg).map (r.app (op U))) := qca_r_isIso _ (hr _)
  have he (U : Sch) := etaleCompletion_isIso M U
  let z (U : Sch) := (asIso ((Vg).map (r.app (op U)))).symm ≪≫ y U ≪≫ asIso (etaleCompletion M U)
  have hz (U : Sch) : (Vg).map (r.app (op U)) ≫ (z U).hom =
      (y U).hom ≫ etaleCompletion M U := by
    simp only [z, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, IsIso.hom_inv_id_assoc]
  refine ⟨z, hz, ?_⟩
  intro U U' g
  apply (cancel_epi ((Vg).map (r.app (op U')))).mp
  erw [← Functor.map_comp_assoc, ← r.naturality, Functor.map_comp_assoc, hz U,
    ← Category.assoc, hn, Category.assoc, (comparison_natural N M g).2,
    ← Category.assoc (y U').hom, ← hz U',
    Category.assoc]

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Clause c5. The two arrows of
(I.3.2.1.5) are natural algebra equivalences with common target the étale
sections of qΩ. The outer terms are algebra Taylor limits of the site and
the étale hypersheaf sections, respectively. Their comparison before completion
is induced by the unit on charts. The resulting triangle commutes in algebras.
After forgetting, the legs are `siteToOmega` and `etaleCompletion` and
the pullbacks are the three given pullbacks for every morphism of smooth schemes.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem global_comparisons {P : DiscreteModel} (T : Totalization P) :
    let V := underlying ⋙ DerivedCategory.Q ⋙ Res
    ∃ (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
      (G : Descent.GlobalModel T) (a : algebraFunctor T ⋙ V ≅ qOmega)
      (C E : Schᵒᵖ ⥤ CA) (f : C ⟶ E)
      (X Y : Schᵒᵖ ⥤ IAlgebra) (η : C ⟶ X ⋙ ResA) (θ : E ⟶ Y ⋙ ResA)
      (l : X ⟶ G.value) (r : Y ⟶ G.value)
      (x : ∀ U : Sch, V.obj (X.obj (op U)) ≅ (ιD).obj (completedSiteCohomology U))
      (y : ∀ U : Sch, V.obj (Y.obj (op U)) ≅ taylorCompletionFunctor.obj (M.sections U))
      (z : ∀ U : Sch, V.obj (G.value.obj (op U)) ≅ (etaleOmega M U).sections),
      diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r ∧
      IsTaylorLimit P η ∧ IsTaylorLimit P θ ∧
      η ≫ Functor.whiskerRight l (ResA) = f ≫ θ ≫ Functor.whiskerRight r (ResA) ∧
      (∀ U : Sch, IsOmegaSections T a U (etaleOmega M U) (z U) ∧
        ∃ (c : (EH).obj (C.obj (op U)) ≅ (ιD).obj (cohomology U))
          (e : (EH).obj (E.obj (op U)) ≅ M.sections U),
          IsSiteToEtale M U (f.app (op U)) c e ∧
          (EH).map (f.app (op U)) ≫ e.hom = c.hom ≫ PairedSite.siteToEtale N M U ∧
          (EH).map (η.app (op U)) ≫
            (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
              (underlying.obj (X.obj (op U))) ≫ (x U).hom =
            c.hom ≫ (ιD).map (completionMap U) ∧
          (EH).map (θ.app (op U)) ≫
            (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
              (underlying.obj (Y.obj (op U))) ≫ (y U).hom =
            e.hom ≫ taylorCompletionUnit.app (M.sections U) ∧
          V.map (l.app (op U)) ≫ (z U).hom = (x U).hom ≫ siteToOmega N M U ∧
          V.map (r.app (op U)) ≫ (z U).hom = (y U).hom ≫ etaleCompletion M U) ∧
      ∀ {U U' : Sch} (g : U ⟶ U'),
        V.map (X.map g.op) ≫ (x U).hom = (x U').hom ≫ (ιD).map (PairedSite.completedPullback g) ∧
        V.map (Y.map g.op) ≫ (y U).hom =
          (y U').hom ≫ taylorCompletionFunctor.map (M.pullback g) ∧
        V.map (G.value.map g.op) ≫ (z U).hom = (z U').hom ≫ omegaPullback M g := by
  intro V
  obtain ⟨N, M, C₀, E₀, f₀, c₀, e₀, hs₀, hf₀, he₀, hlim, ha⟩ := strictSiteModels
  obtain ⟨G, Y, r, C, E, f, i, j, θ, hr, hg, hreg, hi, hj, comm, ht⟩ :=
    liftAffineReduction T f₀ hlim ha
  let c (U : Sch) := habiroIso (hi (op U)) ≪≫ c₀ U
  let e (U : Sch) := habiroIso (hj (op U)) ≪≫ e₀ U
  obtain ⟨hf, he⟩ := replaceSquare hi hj comm hf₀ he₀
  have hc (U : Schᵒᵖ) : IsDerivedCompleteAt (V.obj (Y.obj U)) (Ht) := by
    have : IsIso (V.map (r.app U)) := qca_r_isIso _ (hr U)
    exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso (asIso (V.map (r.app U))) _).mpr
      (valueComplete G U)
  obtain ⟨y, hy, hn⟩ := sectionComparison M E Y θ e he ht hc
  obtain ⟨z, hz, hz'⟩ := omegaComparison N M G r hr y hn
  obtain ⟨a, hω⟩ := compareCharts G M z hz' hg
  let t (U : Sch) := PairedSite.completedComparison N M U
  let x (U : Sch) := y U ≪≫ (t U).symm
  have hx (U : Sch) :
      V.map (r.app (op U)) ≫ (z U).hom = (x U).hom ≫ siteToOmega N M U := by
    rw [hz U]
    exact ((Category.assoc (y U).hom (t U).inv ((t U).hom ≫ etaleCompletion M U)).trans
      (congrArg ((y U).hom ≫ ·) ((t U).inv_hom_id_assoc (etaleCompletion M U)))).symm
  have hft (U : Schᵒᵖ) : IsIso ((redH).map ((EH).map ((f ≫ θ).app U))) := by
    rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (siteReduction N M f c e hf U) (ht U)
  refine ⟨N, M, G, a, C, E, f, Y, Y, f ≫ θ, θ, r, r, x, y, z, hr, hr,
    taylorLimit P _ hft hreg hc, taylorLimit P _ ht hreg hc, Category.assoc _ _ _, ?_, ?_⟩
  · intro U
    have hsi : IsSiteToEtale M U (f.app (op U)) (c U) (e U) :=
      siteReplacement (hi _) (hj _) (NatTrans.congr_app comm (op U)) (hs₀ U)
    let u := (EH).map (θ.app (op U))
    let v := (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
      (underlying.obj (Y.obj (op U)))
    have hu : (u ≫ v) ≫ (y U).hom = (e U).hom ≫ taylorCompletionUnit.app (M.sections U) := hy U
    refine ⟨hω U, c U, e U, hsi, hf U, ?_, (Category.assoc _ _ _).symm.trans hu, hx U, hz U⟩
    let d := (EH).map (f.app (op U))
    have eq := qca_unit d (c U).hom (e U).hom (PairedSite.siteToEtale N M U)
      ((ιD).map (completionMap U)) (taylorCompletionUnit.app (M.sections U)) (t U)
      (u ≫ v) (y U).hom (hf U) (PairedSite.completionMap_completedComparison N M U) hu
    rw [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    exact (congrArg (d ≫ ·) (Category.assoc u v (x U).hom).symm).trans eq
  · intro U U' g
    have ht' := siteToOmega_isIso N M U
    refine ⟨qca_cancel_nat _ (x U') (x U) _ _ _ _ (comparison_natural N M g).1 ?_, hn g, hz' g⟩
    rw [← hx U, ← Category.assoc (x U').hom, ← hx U']
    erw [← V.map_comp_assoc, r.naturality, V.map_comp_assoc, hz' g, Category.assoc]

end Global

end Schemes

section Frames

/-- Paper: Complete Theorem I.3.2.4.1, p. 88. Clause c6. All comparisons use one strict
algebra functor on smooth lifts, including maps between differently framed lifts.
The algebra leg for each presentation is totalization of the substitution into
the common nerve. The same natural zigzag `l,r` identifies its evaluation with
the printed last arrow, after the finite identification. The preceding three
arrows are the specified cochain maps to the double complex, so this presents
the framed complexes by the finite diagonal algebras.
Deviation: the print asserts coherence in the derived ∞-category of complexes.
The multiplicative model starts at the finite diagonals. No strict product
on the Jackson complex is asserted.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem framed_comparisons {M : DiscreteModel} (T : Totalization M) :
    let K := specialFiber ⋙ algebraFunctor T
    (∀ {R R' R'' : smoothLifts.FullSubcategory} (f : R ⟶ R') (g : R' ⟶ R''),
      K.map (f ≫ g) = K.map f ≫ K.map g) ∧
    ∃ (W : Cos ⥤ CochainComplex (ModuleCat Sh) ℤ)
      (l : T.total ⋙ underlying ⟶ W) (r : Norm ⟶ W),
      (∀ D, QuasiIso (l.app D)) ∧ (∀ D, QuasiIso (r.app D)) ∧
      ∀ (R : smoothLifts.FullSubcategory) (d : ℕ),
        (∀ E : EtaleFrame d R.obj,
          ∃ (k : ℕ) (F : FramedPresentation d k R.obj), F.toEtaleFrame = E) ∧
        ∀ (k : ℕ) (F : FramedPresentation d k R.obj),
          let A := specialFiber.obj R
          let P := F.presentation
          let v := liftMap P A (RingEquiv.refl _)
          let i := (exists_finiteIdentification P).exists.choose
          let a : T.total.obj (finiteCech P) ⟶ K.obj R := T.total.map v
          weakEquivalences a ∧
          (∀ {R' : smoothLifts.FullSubcategory} (f : R ⟶ R'),
            a ≫ K.map f = T.total.map (v ≫ Affine.commonMap (specialFiber.map f))) ∧
          QuasiIso ((Hh).map F.comparison) ∧ QuasiIso ((Hh).map P.eta) ∧
          QuasiIso ((Hh).map P.iota) ∧
          underlying.map a ≫ l.app (Affine.common A) = l.app (finiteCech P) ≫ W.map v ∧
          (Ext).map (lastArrow P A (RingEquiv.refl _)) ≫ r.app (Affine.common A) =
            (Ext).map i.hom ≫ r.app (finiteCech P) ≫ W.map v := by
  intro K
  obtain ⟨W, l, r, hl, hr⟩ := T.comparison
  refine ⟨fun f g => K.map_comp f g, W, l, r, hl, hr, ?_⟩
  intro R d
  refine ⟨exists_framedPresentation R.property, ?_⟩
  intro k F A P v i a
  obtain ⟨hc, he, hi, _⟩ := affine_zigzag F A (RingEquiv.refl _)
  refine ⟨(total_weak_iff T v).mpr (quasiIso_lift P A _),
    fun f => (T.total.map_comp v (Affine.commonMap (specialFiber.map f))).symm,
    hc, he, hi, l.naturality v, ?_⟩
  have fac : lastArrow P A (RingEquiv.refl _) = i.hom ≫ normalizeMap v := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (P.termwise_h_complete (normalizedCochains P.cech) (Or.inl rfl) n).surjective y
    apply Subtype.ext
    refine (lastArrow_apply_val P A _ n x).trans ?_
    exact ((normalizeMap_apply_val v n (i.hom.f n _)).trans
      (congrArg (v.app ⦋n⦌) ((exists_finiteIdentification P).exists.choose_spec n x))).symm
  erw [fac, (Ext).map_comp i.hom (normalizeMap v), Category.assoc]
  exact congrArg ((Ext).map i.hom ≫ ·) (r.naturality v)

end Frames

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The actual Habiro comparison
induces an isomorphism on the whole derived polynomial tower. This uses only
the comparison modulo h and works independently of the unreduced comparison.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem habiro_input_reductions :
    IsIso (Functor.whiskerRight habiroAlgebraToCohomology (Poly)) := by
  have hu := isIso_habiroCohomologyUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hu
  have : ∀ A : Sm, IsIso ((Functor.whiskerRight habiroAlgebraToCohomology (Poly)).app A) := by
    intro A
    apply RelativeTotal.polynomial_map_iso
    let R := derivedReduction (algebraMap S Habiro h)
    have hi : IsIso (R.map (habiroCohomologyUnit.app A)) :=
      inferInstanceAs (IsIso ((Functor.whiskerRight habiroCohomologyUnit R).app A))
    change IsIso (R.map (habiroAlgebraToTotal.hom.app A ≫ habiroCohomologyUnit.app A))
    rw [R.map_comp]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The algebra of the common nerve
over ℋ computes the uncompleted input via its specified map to C_ℋ.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem habiro_input : IsIso habiroAlgebraToCohomology := by
  obtain ⟨_, _, _, _, _, _, _, _, hu, _⟩ := comparison_natural_mul
  apply isIso_habiroAlgebraToCohomology
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have hi : IsIso (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) := by
    have : ∀ A : Sm, IsIso ((Functor.whiskerRight habiroCohomologyComplexUnit
        DerivedCategory.Q).app A) := by
      intro A
      change IsIso (DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A))
      have := hu A
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (habiroCohomologyUnit ≫ e.hom) := he.symm ▸ hi
  exact IsIso.of_isIso_comp_right habiroCohomologyUnit e.hom

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. Evaluating the common algebra
gives the intrinsic functor over Ŝ, and restriction gives `qOmega` via the
same comparison. Its components realize the derived limit with the polynomial
coefficients S/(hˢ).
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem intrinsic_comparison {M : DiscreteModel} (T : Totalization M) :
    ∃ (e : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅ qOmegaSh)
      (a : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ⋙ Res ≅ qOmega),
      a = Functor.isoWhiskerRight e (Res) ≪≫ qOmegaSh_restrict_iso ∧
      ∀ A : Sm, Pretriangulated.IsDerivedLimit ((Poly).obj (habiroCohomology.obj A))
        ((Res).obj (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A)))) := by
  obtain ⟨_, v, _, _⟩ := qOmegaSh_iso_algebraFunctor T
  let e := v ≪≫ qOmegaShIsoCochains.symm
  let a := Functor.isoWhiskerRight e (Res) ≪≫ qOmegaSh_restrict_iso
  refine ⟨e, a, rfl, fun A => ?_⟩
  exact RelativeTotal.transportLimit (Iso.refl _) (a.app A)
    (RelativeTotal.polynomial_limit (isTaylorCompletion_obj (habiroCohomology.obj A)))

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. Clause c1. The same functorial
Ŝ-algebra as in the frame comparisons is the algebra homotopy limit of the
derived base changes of C_ℋ to S/(hˢ). The span allows a resolution of the
Habiro input. The completion unit is fixed by the displayed square, with
the canonical comparisons to `qOmegaSh` and `qOmega`.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem intrinsic_algebra_limit {M : DiscreteModel} (T : Totalization M) :
    let K := algebraFunctor T
    IsHomotopyLimit (diagramEquivalences weakEquivalences Sm)
      (Affine.commonFunctor ⋙ Rw(M.embed)).flip K ∧
    IsIso habiroAlgebraToCohomology ∧
    IsIso (Functor.whiskerRight habiroAlgebraToCohomology (Poly)) ∧
    ∃ (C : Sm ⥤ CA) (w : C ⟶ habiroAlgebraFunctor)
      (Y : Sm ⥤ IAlgebra) (r : Y ⟶ K) (η : C ⟶ Y ⋙ ResA)
      (e : K ⋙ underlying ⋙ DerivedCategory.Q ≅ qOmegaSh)
      (a : K ⋙ underlying ⋙ DerivedCategory.Q ⋙ Res ≅ qOmega),
      diagramEquivalences (WH) Sm w ∧
      diagramEquivalences weakEquivalences Sm r ∧
      IsTaylorLimit M η ∧
      a = Functor.isoWhiskerRight e (Res) ≪≫ qOmegaSh_restrict_iso ∧
      ∀ A : Sm,
        DerivedCategory.Q.map ((Ev).map ((η ≫ Functor.whiskerRight r (ResA)).app A)) ≫
            (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
              (underlying.obj (K.obj A)) ≫ a.hom.app A =
          DerivedCategory.Q.map ((Ev).map (w.app A)) ≫
            habiroAlgebraToCohomology.app A ≫ taylorCompletionUnit.app (habiroCohomology.obj A) := by
  intro K
  refine ⟨algebraFunctor_limit T, habiro_input, habiro_input_reductions, ?_⟩
  sorry

section Frobenius

local notation "Pc(" p ")" => Affine.commonFunctor ⋙
  Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (primeCompletionFunctor p)
local notation "Rs(" σ ")" => ModuleCat.restrictScalars σ

private theorem qca353_frobenius_natural {p : Nat.Primes} (F : Frobenius p)
    {A B : Sm} (f : A ⟶ B) :
    (Pc(p)).map f ≫ F.toCosimplicialHom B =
      F.toCosimplicialHom A ≫ (Tw(qPow (p : ℕ))).map ((Pc(p)).map f) := by
  apply NatTrans.ext
  funext n
  exact CommAlgCat.hom_ext (AlgHom.ext (F.laws.natural f n))

private theorem qca353_completion_natural (p : Nat.Primes) {A B : Sm} (f : A ⟶ B) :
    Affine.commonFunctor.map f ≫ toCompletedCommon p B =
      toCompletedCommon p A ≫ (Pc(p)).map f := by
  apply NatTrans.ext
  funext n
  exact (completionUnit p).naturality ((Affine.commonMap f).app n)

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. Clause c2. The completion map
and the Frobenius are natural transformations of ℐ-chain algebras. The target
totalizes the very same diagram with scalars pulled back by `q ↦ q^p`. Both
totalizations compute the algebra limits for the entire family. The normalization
comparison carries the completion map to the universal map from qΩ and the
algebra Frobenius to the specified semilinear morphism of that completion.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem frobenius_on_completion {M : DiscreteModel} (T : Totalization M) (p : Nat.Primes) :
    let σ := qPow (p : ℕ)
    let D := Pc(p)
    let Dσ := D ⋙ Tw(σ)
    let K := D ⋙ T.total
    let L := Dσ ⋙ T.total
    IsHomotopyLimit (diagramEquivalences weakEquivalences Sm)
      (D ⋙ Rw(M.embed)).flip K ∧
    IsHomotopyLimit (diagramEquivalences weakEquivalences Sm)
      (Dσ ⋙ Rw(M.embed)).flip L ∧
    ∃ (F : Frobenius p) (η : algebraFunctor T ⟶ K) (φ : K ⟶ L)
      (u : Tw(σ) ⋙ normalization ≅ normalization ⋙
        Functor.mapHomologicalComplex (Rs(σ)) (ComplexShape.up ℕ))
      (τ : (T.total ⋙ underlying) ⋙ DerivedCategory.Q ≅ (Norm) ⋙ DerivedCategory.Q),
      (∀ (C : Cos) (n : ℕ) (x : (normalize (C ⋙ restrictAlg σ)).X n),
        ((u.hom.app C).f n x).val = (x.val : C.obj ⦋n⦌)) ∧
      ∀ A : Sm,
        η.app A = T.total.map (toCompletedCommon p A) ∧
        φ.app A = F.onTotalization T A ∧
        (IsDerivedComplete (Ideal.span {((p : ℕ) : Sh)}) ((Qh).obj (normalize (D.obj A))) ∧
          ∀ B : DerivedCategory (ModuleCat Sh), IsDerivedComplete (Ideal.span {((p : ℕ) : Sh)}) B →
            Function.Bijective (fun g : (Qh).obj (normalize (D.obj A)) ⟶ B =>
              qOmegaShToPrimeCompletion p A ≫ g)) ∧
        DerivedCategory.Q.map (underlying.map (η.app A)) ≫ τ.hom.app (D.obj A) =
          τ.hom.app (Affine.common A) ≫ qOmegaShIsoCochains.inv.app A ≫ qOmegaShToPrimeCompletion p A ∧
        DerivedCategory.Q.map (underlying.map (φ.app A)) ≫
          τ.hom.app (Dσ.obj A) ≫ (Qh).map (u.hom.app (D.obj A)) ≫
          DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
            (Rs(σ)) (normalize (D.obj A)) ComplexShape.embeddingUpNat).hom ≫
          (Rs(σ)).mapDerivedCategoryFactors.inv.app
            ((normalize (D.obj A)).extend ComplexShape.embeddingUpNat) =
          τ.hom.app (D.obj A) ≫ qOmegaShFrobenius F A := by
  intro σ D Dσ K L
  obtain ⟨F⟩ := exists_frobenius p
  let η : Affine.commonFunctor ⟶ D :=
    { app := toCompletedCommon p
      naturality := fun _ _ f => qca353_completion_natural p f }
  let φ : D ⟶ Dσ :=
    { app := F.toCosimplicialHom
      naturality := fun _ _ f => qca353_frobenius_natural F f }
  obtain ⟨u, τ, hu, hτ⟩ := qOmegaSh_frobenius_total T F
  refine ⟨T.limit_family Sm D, T.limit_family Sm Dσ, F, Functor.whiskerRight η T.total,
    Functor.whiskerRight φ T.total, u, τ, hu, ?_⟩
  intro A
  refine ⟨rfl, rfl, qOmegaShToPrimeCompletion_derivedCompletion p A, ?_, hτ A⟩
  erw [qOmegaShToPrimeCompletion_def, Iso.inv_hom_id_app_assoc]
  exact τ.hom.naturality (toCompletedCommon p A)

end Frobenius

section Witnesses

/-- The first positive Taylor coefficient ring retains the integral unit. -/
theorem coefficients_nontrivial : Nontrivial (coefficients.obj (op 1)) := by
  change Nontrivial (S ⧸ (Ideal.span {h}) ^ 1)
  rw [pow_one, Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
  intro hu
  have h₁ := hu.map (Polynomial.evalRingHom (1 : ℤ))
  rw [h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_one,
    sub_self] at h₁
  exact not_isUnit_zero h₁

/-- The first transition of the restricted coefficient algebras carries
the unit to an element whose external square is nonzero.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem restricted_product_witness :
    ∃ M : DiscreteModel,
      let d := M.presentation.embed
      let B := restrictTaylor.obj (d.obj (coefficients.obj (op 1)))
      let f := restrictTaylor.map (d.map (coefficients.map (homOfLE (Nat.le_succ 1)).op))
      let I := FintypeCat.of (Fin 0)
      let x := (f.app I).f 0 (restrictTaylor.obj (d.obj (coefficients.obj (op 2)))).unit
      B.mul I I 0 0 x x ≠ 0 := by
  obtain ⟨M⟩ := exists_discreteModel
  refine ⟨M, ?_⟩
  intro d B f I x
  have hu : x = B.unit := f.unit
  rw [hu]
  let A := coefficients.obj (op 1)
  have : Nontrivial A := coefficients_nontrivial
  intro hz
  have he := M.presentation.mul_value A I I (d.obj A).unit (d.obj A).unit
  have hz' : (d.obj A).mul I I 0 0 (d.obj A).unit (d.obj A).unit = 0 := hz
  have ho : (M.presentation.value A I).hom (d.obj A).unit = 1 := M.presentation.unit_value A
  rw [hz', map_zero, ho, one_mul] at he
  exact zero_ne_one he

/-- Paper: Complete Theorem I.3.2.4.1, p. 88, and Proposition I.3.5.2.2, p. 101.
For each prime a single totalization has a nonzero value on the framed line,
a weak equivalence from its finite diagonal algebra and a Frobenius moving q
on the integral point.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem frame_frobenius_witness (p : Nat.Primes) :
    let P := Translation.frame
    ∃ (M : DiscreteModel) (T : Totalization M) (A : Sm)
      (e : (MvPolynomial (Fin 1) S ⧸ Ideal.span {algebraMap S (MvPolynomial (Fin 1) S) h}) ≃+* A.obj)
      (F : Frobenius p) (B : Sm) (_ : B.obj ≃+* ℤ),
      P.partialOp 0 (P.t 0) ≠ 0 ∧
      weakEquivalences (T.total.map (liftMap P.presentation A e)) ∧
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      let q := algebraMap Sh ((completedCommon p B).obj ⦋0⦌) (algebraMap S Sh Polynomial.X)
      F.phi B ⦋0⦌ q ≠ q := by
  intro P
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨A, e, hd, _, hn⟩ := framed_line_witness
  obtain ⟨F⟩ := exists_frobenius p
  obtain ⟨B, b, _, hq⟩ := frobenius_witness p F
  obtain ⟨w⟩ := underlying_comparison T
  exact ⟨M, T, A, e, F, B, b, hd, (total_weak_iff T _).mpr (quasiIso_lift _ _ _),
    fun hz => hn (hz.of_iso (w.app A).symm), hq⟩

/-- Paper: Complete Theorem I.3.5.1.1, p. 98, and Theorem I.3.2.1.4, p. 85.
Joint specialization of the two limit assertions on the integral line.
The affine algebra and the étale algebra both have nonzero underlying objects.
This witness depends on the two open multiplicative comparisons.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem limit_witness :
    ∃ (P : DiscreteModel) (T : Totalization P) (A : Sm) (_ : A.obj ≃+* Polynomial ℤ)
      (B : Sm ⥤ CA) (w : B ⟶ habiroAlgebraFunctor)
      (Y : Sm ⥤ IAlgebra) (r : Y ⟶ algebraFunctor T) (η : B ⟶ Y ⋙ ResA)
      (M : PairedSite.HabiroModel) (G : Descent.GlobalModel T)
      (a : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ⋙ Res ≅ qOmega),
      diagramEquivalences (WH) Sm w ∧
      diagramEquivalences weakEquivalences Sm r ∧
      IsTaylorLimit P η ∧
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      let U := TaylorSite.affineScheme A
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj (G.value.obj (op U)))) ∧
      (∃ z, IsOmegaSections T a U (etaleOmega M U) (X := G.value.obj (op U)) z) ∧
      ∃ (C E : CA) (f : C ⟶ E)
        (c : (Ev ⋙ DerivedCategory.Q).obj C ≅ DerivedCategory.Plus.ι.obj (cohomology U))
        (e : (Ev ⋙ DerivedCategory.Q).obj E ≅ M.sections U), IsSiteToEtale M U f c e := by
  obtain ⟨P⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization P
  obtain ⟨A, i, hn, _, _⟩ := qOmegaSh_line_witness
  obtain ⟨_, _, _, B, w, Y, r, η, b, _, hw, hr, hη, _⟩ := intrinsic_algebra_limit T
  obtain ⟨_, M, G, a, C, E, f, _, _, _, _, _, _, _, _, z, _, _, _, _, _, hU, _⟩ :=
    global_comparisons T
  let U := TaylorSite.affineScheme A
  obtain ⟨hz, c, e, hf, _⟩ := hU U
  refine ⟨P, T, A, i, B, w, Y, r, η, M, G, a, hw, hr, hη, fun h₀ => hn (h₀.of_iso (b.app A).symm),
    ?_, ⟨z U, hz⟩, C.obj (op U), E.obj (op U), f.app (op U), c, e, hf⟩
  intro h₀
  exact hn (h₀.of_iso (qOmegaShIsoCochains.app A ≪≫ ((TaylorNatural.globalCochainsIso G).app A).symm))

end Witnesses

end Masullo.Complete.CrystallineSite.QOmegaAlgebra
