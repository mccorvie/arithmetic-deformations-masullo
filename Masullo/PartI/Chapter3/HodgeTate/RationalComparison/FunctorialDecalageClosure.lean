module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FunctorialDecalage
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FirstPoint
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AtOneNormalization
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FormsBaseChange
public import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.ChartRows
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Hyper
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import StacksFrontier.Homology.ExtendScalars.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-! Complete, Theorem I.3.1.3.1, pp. 76–78. The first fibre and functorial étale descent. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.FunctorialDecalage

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "ext" => ComplexShape.embeddingUpNat.extendFunctor _
local notation "t[" c "]" => algebraMap S Habiro c
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "B[" f "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
  (ComplexShape.up ℕ))
local notation "D[" m "]" => (deRham ⋙ B[algebraMap ℤ k[m]])
local notation "N[" ν "," m "," hc "]" =>
  (decalageFunctor _ (NaturalEta.nerve ν) (NaturalEta.regular ν m hc) ⋙ G[m])

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section First

local notation "rat" => B[algebraMap ℤ k[1]]
local notation "h₁" => (Or.inl (rfl : qInt 1 = qInt 1) : qInt 1 = qInt 1 ∨ 1 < 1 ∧ qInt 1 = cycl 1)
local notation "K₁[" ν "]" => (FirstPoint.nerve ν ⋙ B[zetaHom 1])

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Forget the unit décalage, then interchange
specialization and extension by zero. -/
@[expose] def forgetEtaOne (ν : Enlargement) : N[ν,1,h₁] ≅ K₁[ν] ⋙ ext := by
  have ht : t[qInt 1] = 1 := by rw [qInt_one, map_one]
  let reg := NaturalEta.regular ν 1 h₁
  let e A := NaturalEta.oneIso ht (reg A)
  let ρ A := mapHomologicalComplexExtendIso (ModuleCat.extendScalars (zetaHom 1))
    ((FirstPoint.nerve ν).obj A) upN
  refine NatIso.ofComponents (fun A => G[1].mapIso (e A) ≪≫ (ρ A).symm) ?_
  intro A B f
  let g := (NaturalEta.nerve ν).map f
  let u := NaturalEta.lift t[qInt 1] (reg A) (reg B) g
  have h : G[1].map u ≫ G[1].map (e B).hom = G[1].map (e A).hom ≫ G[1].map g := by
    have hh := congrArg G[1].map (NaturalEta.oneIso_naturality ht (reg A) (reg B) g)
    erw [Functor.map_comp, Functor.map_comp] at hh
    exact hh
  have hp : G[1].map g ≫ (ρ B).inv = (ρ A).inv ≫ extendMap (K₁[ν].map f) upN :=
    mapHomologicalComplexExtendIso_inv_naturality _ _ ((FirstPoint.nerve ν).map f) upN
  change G[1].map u ≫ G[1].map (e B).hom ≫ (ρ B).inv =
    (G[1].map (e A).hom ≫ (ρ A).inv) ≫ extendMap (K₁[ν].map f) upN
  erw [← Category.assoc, h, Category.assoc, hp, Category.assoc]
  rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Taylor specialization followed by the
projection to normalized cochains and the Čech inclusion into the classical total complex. -/
@[expose] def atOneLeft (ν : Enlargement) : K₁[ν] ⟶ classicalTotal ⋙ rat :=
  (FirstPoint.nerveIso ν).hom ≫ Functor.whiskerRight (atOneNormalization ≫ classicalFromCech) rat

local notation "right₁" => (Functor.whiskerRight classicalFromForms rat)
local notation "unit₁[" ν "]" => (Functor.whiskerRight (decalageUnitEnlarged ν 1 h₁) G[1])
local notation "Q₊" => (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. After precomposition with the completion
unit and postcomposition with the forms augmentation, the comparison is the rationalized
classical Čech map. This equation is in the category of diagrams on all smooth algebras. -/
@[expose] def DeRhamNormalizedAtOne (ν : Enlargement)
    (Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1) : Prop :=
  Functor.whiskerRight unit₁[ν] DerivedCategory.Q ≫ Θ.hom ≫ Functor.whiskerRight right₁ Q₊ =
    Functor.whiskerRight (forgetEtaOne ν).hom DerivedCategory.Q ≫
      Functor.whiskerRight (atOneLeft ν) Q₊

/-- Rationalization preserves objectwise integral quasi-isomorphisms. -/
theorem atOne_rational_quasiIso {F W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : F ⟶ W) (hi : ∀ A, QuasiIso (i.app A)) (A : SmoothZ) :
    QuasiIso ((Functor.whiskerRight i rat).app A) := by
  have hf : (algebraMap ℤ k[1]).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap ℤ k[1])) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (ModuleCat.extendScalars (algebraMap ℤ k[1])).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := hi A
  exact quasiIso_map_of_preservesHomology (i.app A) _

/-- The classical left leg is an objectwise quasi-isomorphism. -/
theorem quasiIso_atOneLeft (ν : Enlargement) (A : SmoothZ) :
    QuasiIso ((atOneLeft ν).app A) := by
  have h := atOne_rational_quasiIso (atOneNormalization ≫ classicalFromCech) (fun X =>
    quasiIso_comp (hφ := quasiIso_atOneNormalization X) (hφ' := quasiIso_classicalFromCech X)
      _ _) A
  exact quasiIso_comp (hφ' := h) ((FirstPoint.nerveIso ν).hom.app A) _

private theorem fdc317_invert {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℤ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) :
    IsIso (Functor.whiskerRight u DerivedCategory.Q) := by
  have : ∀ A, IsIso ((Functor.whiskerRight u DerivedCategory.Q).app A) := fun A =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h A)
  exact NatIso.isIso_of_isIso_app _

private theorem fdc317_ext {k : Type} [CommRing k]
    {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F')
    (h : ∀ A, QuasiIso (u.app A)) : IsIso (Functor.whiskerRight u Q₊) :=
  fdc317_invert (Functor.whiskerRight u ext)
    (fun A => (quasiIso_extendMap_iff (u.app A) _).mpr (h A))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The classical equation fixes a unique
natural comparison at order one. -/
theorem enlargedComparison_atOne_unique (ν : Enlargement) :
    ∃! Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1, DeRhamNormalizedAtOne ν Θ := by
  have := fdc317_invert unit₁[ν] (quasiIso_decalageUnitEnlarged ν 1 h₁)
  have := fdc317_ext right₁ (atOne_rational_quasiIso classicalFromForms quasiIso_classicalFromForms)
  have := fdc317_ext (atOneLeft ν) (quasiIso_atOneLeft ν)
  let a := asIso (Functor.whiskerRight unit₁[ν] DerivedCategory.Q)
  let b := Functor.isoWhiskerRight (forgetEtaOne ν) DerivedCategory.Q
  let l := asIso (Functor.whiskerRight (atOneLeft ν) Q₊)
  let r := asIso (Functor.whiskerRight right₁ Q₊)
  refine ⟨a.symm ≪≫ b ≪≫ l ≪≫ r.symm, ?_, ?_⟩
  · change a.hom ≫ (a.inv ≫ b.hom ≫ l.hom ≫ r.inv) ≫ r.hom = b.hom ≫ l.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  · intro Θ h
    change a.hom ≫ Θ.hom ≫ r.hom = b.hom ≫ l.hom at h
    apply Iso.ext
    change Θ.hom = a.inv ≫ b.hom ≫ l.hom ≫ r.inv
    rw [← Category.assoc b.hom, ← h]
    erw [Category.assoc a.hom, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The same natural equivalence has the
Bockstein normalization above order one and the classical normalization at order one.
Heterogeneous equality transports the endpoints along the equalities of orders and scalars. -/
theorem exists_enlargedComparison_all_m (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    ∃ Θ : enlargedFibre ν m hc ≅ deRhamFibre m,
      (∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        BetaNormalizedEnlarged ν m hc hm b Θ) ∧
      (m = 1 → ∃ Θ₁ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1,
        HEq Θ Θ₁ ∧ DeRhamNormalizedAtOne ν Θ₁) := by
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
  · subst m
    have e : c = qInt 1 := hc.elim id fun h => (Nat.lt_irrefl 1 h.1).elim
    subst c
    obtain ⟨Θ, hΘ, _⟩ := enlargedComparison_atOne_unique ν
    exact ⟨Θ, fun h => (Nat.lt_irrefl 1 h).elim, fun _ => ⟨Θ, HEq.rfl, hΘ⟩⟩
  obtain ⟨Θ, hΘ⟩ := exists_enlargedComparison ν m hc
  exact ⟨Θ, hΘ, fun h => (hm.ne h.symm).elim⟩

end First

open AlgebraicGeometry Opposite Scholze.GlobalFibre Scholze.SpecialComparison.GaussManin
local notation "τ" => ComplexShape.embeddingUpNat.truncGE'Functor _
local notation "sh[" Y "," k "]" => (Functor.mapHomologicalComplex (sheafify Y k) (ComplexShape.up ℕ))

section Hyper

variable (Y : SmSch) {k : Type} [CommRing k]

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Sheafification on the affine étale basis,
transport to the small site and right derived sections at its terminal object. -/
@[expose] def chartSections (k : Type) [CommRing k] :
    CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} k) ℕ ⥤ DerivedCategory (ModuleCat.{0} k) :=
  sh[Y.obj,k] ⋙ bounded _ ⋙ DerivedCategory.Plus.Q ⋙
    (sectionsFunctor Y.obj k).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The functor on nonnegative diagrams uses
the actual chart comparison in each degree. -/
@[expose] def diagramSections (k : Type) [CommRing k] :
    (SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) ⥤ DerivedCategory (ModuleCat.{0} k) :=
  (show (SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) ⥤ CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} k) ℕ from
    { obj := Descent.chartComplex Y
      map := fun i => chartComparison Y i
      map_id := fun F => by
        ext n : 1
        apply NatTrans.ext
        funext U
        exact chartComparison_app Y (𝟙 F) n U
      map_comp := fun i j => by
        ext n : 1
        apply NatTrans.ext
        funext U
        rw [comp_f, NatTrans.comp_app, chartComparison_app, chartComparison_app, chartComparison_app]
        rfl }) ⋙ chartSections Y k

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Functorial hypercohomology of the connective
part of an integer-indexed diagram. The good truncation discards no cohomology for either
completed fibre, as witnessed by the quasi-isomorphisms from nonnegative models below. -/
@[expose] def etaleHyperFunctor (k : Type) [CommRing k] :
    (SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℤ) ⥤ DerivedCategory (ModuleCat.{0} k) :=
  (Functor.whiskeringRight _ _ _).obj τ ⋙ diagramSections Y k

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Derived étale sections of a connective diagram. -/
@[expose] def etaleHyper (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℤ) := (etaleHyperFunctor Y k).obj F

/-- Derived chart sections invert objectwise quasi-isomorphisms. -/
theorem diagramSections_isIso {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F')
    (hu : ∀ A, QuasiIso (u.app A)) : IsIso ((diagramSections Y k).map u) := by
  have : QuasiIso (chartComparison Y u) := by
    apply (quasiIso_iff_evaluation _).mpr
    intro X
    have he : (((evaluation _ _).obj X).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (chartComparison Y u) = u.app ((Descent.chartRings Y).obj X) := by
      ext n : 1
      exact chartComparison_app Y u n X
    rw [he]
    exact hu _
  have := bounded_iso (sh[Y.obj,k].map (chartComparison Y u))
  exact ((sectionsFunctor Y.obj k).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_isIso
    (DerivedCategory.Plus.Q.map ((bounded _).map (sh[Y.obj,k].map (chartComparison Y u))))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The isomorphism induced by a specified
objectwise quasi-isomorphism of affine diagrams. -/
@[expose] def hyperMapIso {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℤ} (u : F ⟶ F')
    (hu : ∀ A, QuasiIso (u.app A)) : etaleHyper Y F ≅ etaleHyper Y F' := by
  have h : IsIso ((etaleHyperFunctor Y k).map u) := by
    apply diagramSections_isIso Y (Functor.whiskerRight u τ)
    intro A
    apply (quasiIso_extendMap_iff (truncGE'Map (u.app A) upN) upN).mp
    exact (quasiIso_truncGEMap_iff (u.app A) upN).mpr
      (fun _ j _ => (quasiIso_iff _).mp (hu A) j)
  exact @asIso _ _ _ _ _ h

/-- Good truncation after extension by zero recovers the original complex. -/
@[expose] def truncateExtendIso (k : Type) [CommRing k] :
    𝟭 (CochainComplex (ModuleCat.{0} k) ℕ) ≅ ext ⋙ τ := by
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} k)
  let e (K : CochainComplex (ModuleCat.{0} k) ℕ) : K ≅ (K.extend upN).truncGE' upN :=
    E.preimageIso (@asIso _ _ _ _ _ ((HomologicalComplex.isIso_πTruncGE_iff (K.extend upN) upN).mpr inferInstance))
  refine NatIso.ofComponents e ?_
  intro K L f
  apply E.map_injective
  change E.map (f ≫ E.preimage _) = E.map (E.preimage _ ≫ _)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
  exact (πTruncGE_naturality (extendMap f upN) upN).symm

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On extensions by zero the functor agrees
naturally with applying derived global sections directly to the chart complex. -/
@[expose] def hyperExtend (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) :
    (diagramSections Y k).obj F ≅ etaleHyper Y (F ⋙ ext) :=
  (diagramSections Y k).mapIso (Functor.isoWhiskerLeft F (truncateExtendIso k))

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The inducing arrow is exactly
`chartComparison` of the given map, also after passage through the integer model. -/
theorem hyperExtend_chart {F F' : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (u : F ⟶ F') :
    (hyperExtend Y F).hom ≫ (etaleHyperFunctor Y k).map (Functor.whiskerRight u ext) =
      (chartSections Y k).map (chartComparison Y u) ≫ (hyperExtend Y F').hom := by
  let a := Functor.isoWhiskerLeft F (truncateExtendIso k)
  let b := Functor.isoWhiskerLeft F' (truncateExtendIso k)
  have h : a.hom ≫ Functor.whiskerRight (Functor.whiskerRight u ext) τ = u ≫ b.hom := by
    apply NatTrans.ext
    funext A
    exact ((truncateExtendIso k).hom.naturality (u.app A)).symm
  have he := congrArg (diagramSections Y k).map h
  rw [Functor.map_comp, Functor.map_comp] at he
  exact he

end Hyper

section Bridge

/-- The affine resolution becomes a resolution on the full site after
sheafification and transport across the equivalence of sites. -/
private theorem fdc317_resolution {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful]
    (a₀ : L ⊣ R) (e : D ≌ E) [e.functor.Additive] [e.inverse.Additive]
    (P : CochainComplex C ℕ) (I : CochainComplex E ℕ)
    (f : P ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((e.inverse.mapHomologicalComplex (ComplexShape.up ℕ)).obj I))
    (hf : QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℕ)).map f)) :
    ∃ j : (e.functor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((L.mapHomologicalComplex (ComplexShape.up ℕ)).obj P) ⟶ I, QuasiIso j := by
  let a := a₀.mapHomologicalComplexAdjunction (ComplexShape.up ℕ)
  let u := e.toAdjunction.mapHomologicalComplexAdjunction (ComplexShape.up ℕ)
  let T := (e.inverse.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let g := (a.homEquiv P T).symm f
  have : QuasiIso g := by
    dsimp only [g]
    rw [a.homEquiv_counit, quasiIso_iff_comp_right]
    exact hf
  refine ⟨(u.homEquiv _ I).symm g, ?_⟩
  rw [u.homEquiv_counit, quasiIso_iff_comp_right]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology g e.functor

private theorem fdc317_additive {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : e.functor.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

private def fdc317_resIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] {K I : CochainComplex C ℕ}
    (i : K ⟶ I) [QuasiIso i] [∀ n, Injective (I.X n)] :
    (bounded C ⋙ DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι).obj K ≅
      DerivedCategory.Q.obj (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend upN) := by
  have := bounded_iso i
  have := unit_iso G I
  exact (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapIso
    (asIso (DerivedCategory.Plus.Q.map ((bounded C).map i))) ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso
      (G.rightDerivedFunctorPlusUnit.app ((bounded C).obj I))).symm ≪≫
    DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso G I upN).symm

variable (Y : SmSch) {k : Type} [CommRing k]

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Compute the functorial sections by the
injective resolution used in §I.3.2.1. -/
theorem diagramSections_comparison (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) :
    Nonempty ((diagramSections Y k).obj F ≅ Descent.etaleSections Y F) := by
  obtain ⟨I, f, hI, hf, ⟨e⟩⟩ := Descent.exists_chart_resolution Y F
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} k)
  have : E.functor.Additive := fdc317_additive E
  have : E.inverse.Additive := fdc317_additive E.symm
  let a := sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} k)
  obtain ⟨i, hi⟩ := fdc317_resolution a E (Descent.chartComplex Y F) I f hf
  exact ⟨@fdc317_resIso _ _ _ _ _ _ _ (sectionsFunctor Y.obj k) _ _ I i hi hI ≪≫ e.symm⟩

/-- The coordinates on the chosen sections in which to read the chart equations. -/
@[expose] def sectionsCoordinates (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ) :
    (diagramSections Y k).obj F ≅ Descent.etaleSections Y F :=
  (diagramSections_comparison Y F).some

end Bridge

section Descent

local notation "O[" m "," hc "]" =>
  (decalageFunctor _ (totalComplexFunctor habiroData ⋙ ext) (habiro_regular m hc) ⋙ G[m])

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Strict affine arrows from the specified
specialized nerve to a nonnegative model and from there to the common complex of the
comparison. The right endpoint carries its identification with the base change of forms. -/
structure AffineZigzag (m : ℕ) [NeZero m] (P : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ) where
  K : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℕ
  D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℕ
  W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℕ
  φ : P ⟶ K ⋙ ext
  ω : D[m] ≅ D
  l : K ⟶ W
  r : D ⟶ W
  hφ : ∀ A, QuasiIso (φ.app A)
  hl : ∀ A, QuasiIso (l.app A)
  hr : ∀ A, QuasiIso (r.app A)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. Choose the arrows together from
`rational_natural` above order one. At one take the specified classical arrows. -/
@[expose] def enlargedZigzag (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    {z : AffineZigzag m N[ν,m,hc] // IsIso z.φ} := by
  by_cases h : m = 1
  · subst m
    have e : c = qInt 1 := hc.elim id fun h => (Nat.lt_irrefl 1 h.1).elim
    subst c
    exact ⟨⟨_, _, _, (forgetEtaOne ν).hom, Iso.refl _, atOneLeft ν,
      Functor.whiskerRight classicalFromForms B[algebraMap ℤ k[1]], fun A => by
        change QuasiIso ((forgetEtaOne ν).hom.app A)
        infer_instance, quasiIso_atOneLeft ν,
      atOne_rational_quasiIso classicalFromForms quasiIso_classicalFromForms⟩,
      (inferInstance : IsIso (forgetEtaOne ν).hom)⟩
  obtain ⟨_, h₀⟩ := Classical.indefiniteDescription _ (rational_natural ν m hc)
  obtain ⟨K, h₁⟩ := Classical.indefiniteDescription _ h₀
  obtain ⟨D, h₂⟩ := Classical.indefiniteDescription _ h₁
  obtain ⟨W, h₃⟩ := Classical.indefiniteDescription _ h₂
  obtain ⟨κ, h₄⟩ := Classical.indefiniteDescription _ h₃
  obtain ⟨ω, h₅⟩ := Classical.indefiniteDescription _ h₄
  obtain ⟨l, h₆⟩ := Classical.indefiniteDescription _ h₅
  obtain ⟨r, h₇⟩ := Classical.indefiniteDescription _ h₆
  have hnat {A B : SmoothZ} (f : A ⟶ B) := h₇.2.1 f
  have hqi := h₇.2.2.1
  let e : K ⋙ ext ≅ N[ν,m,hc] := NatIso.ofComponents κ (by
    intro A B f
    obtain ⟨uf, huf, hsq, -⟩ := hnat f
    have he : uf = NaturalEta.lift t[c] (NaturalEta.regular ν m hc A)
        (NaturalEta.regular ν m hc B) ((NaturalEta.nerve ν).map f) := by
      ext i x
      exact Subtype.ext ((huf i x).trans (NaturalEta.lift_val _ _ _ _ i x).symm)
    rw [he] at hsq
    exact hsq)
  exact ⟨⟨K, D, W, e.inv, NaturalForms.baseChangeNatIso k[m] D ω
    (fun f => ((hnat f).choose_spec).2.2), l, r, fun A => by
      change QuasiIso (e.inv.app A)
      infer_instance, fun A => (hqi A).1, fun A => (hqi A).2⟩, (inferInstance : IsIso e.inv)⟩

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The strict prime-power zigzag,
including the comparison from the original nerve of the Habiro envelopes. -/
@[expose] def habiroZigzag (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (hm : IsPrimePow m) : AffineZigzag m O[m,hc] := by
  have hc' : IsCyclOrQInt m c := hc.elim Or.inr (fun h => Or.inl h.2)
  let h₀ := Original.prime_natural_named ν hm hc'
  obtain ⟨K, h₁⟩ := Classical.indefiniteDescription _ h₀
  obtain ⟨D, h₂⟩ := Classical.indefiniteDescription _ h₁
  obtain ⟨W, h₃⟩ := Classical.indefiniteDescription _ h₂
  obtain ⟨φ, h₄⟩ := Classical.indefiniteDescription _ h₃
  obtain ⟨ω, h₅⟩ := Classical.indefiniteDescription _ h₄
  obtain ⟨l, h₆⟩ := Classical.indefiniteDescription _ h₅
  obtain ⟨r, h₇⟩ := Classical.indefiniteDescription _ h₆
  have hnat {A B : SmoothZ} (f : A ⟶ B) := h₇.2.2.1 f
  have hqi := h₇.2.2.2.1
  exact ⟨K, D, W, { app := φ, naturality := fun A B f => (hnat f).1 },
    NaturalForms.baseChangeNatIso k[m] D ω (fun f => (hnat f).2), l, r,
    h₇.1, fun A => (hqi A).1, fun A => (hqi A).2⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Descend the two specified arrows to the
common complex and invert the right arrow. -/
@[expose] def AffineZigzag.sectionsIso {m : ℕ} [NeZero m]
    {P : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P) (Y : SmSch) :
    (diagramSections Y k[m]).obj z.K ≅ (diagramSections Y k[m]).obj z.D :=
  @asIso _ _ _ _ _ (diagramSections_isIso Y z.l z.hl) ≪≫
    (@asIso _ _ _ _ _ (diagramSections_isIso Y z.r z.hr)).symm

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Descent along the completion unit,
the comparison with the nonnegative model, and the two affine arrows. -/
@[expose] def AffineZigzag.descend {m : ℕ} [NeZero m]
    {P F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P)
    (Y : SmSch) (u : P ⟶ F) (hu : ∀ A, QuasiIso (u.app A)) :
    etaleHyper Y F ≅ etaleHyper Y (D[m] ⋙ ext) :=
  (hyperMapIso Y u hu).symm ≪≫ hyperMapIso Y z.φ z.hφ ≪≫ (hyperExtend Y z.K).symm ≪≫
    z.sectionsIso Y ≪≫ (diagramSections Y k[m]).mapIso z.ω.symm ≪≫ hyperExtend Y D[m]

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Étale hypercohomology comparison for
the completed enlarged model, with décalage taken before descent. -/
@[expose] def etaleHyperIsoEnlarged (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) :
    etaleHyper Y (completedLEtaEnlarged ν m hc ⋙ G[m]) ≅ etaleHyper Y (D[m] ⋙ ext) :=
  (enlargedZigzag ν m hc).val.descend Y
    (Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m])
    (quasiIso_decalageUnitEnlarged ν m hc)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Étale hypercohomology comparison for
the completed original model at prime powers. -/
@[expose] def etaleHyperIsoHabiro (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) (hm : IsPrimePow m) :
    etaleHyper Y (completedLEtaHabiro m hc ⋙ G[m]) ≅ etaleHyper Y (D[m] ⋙ ext) :=
  (habiroZigzag ν m hc hm).descend Y
    (Functor.whiskerRight (decalageUnitHabiro m hc) G[m])
    (quasiIso_decalageUnitHabiro m hm.one_lt hc)

/-- Good truncation is a quasi-isomorphism on every completed diagram compared through
these arrows. In particular this applies to the units in both named comparisons. -/
theorem AffineZigzag.connective {m : ℕ} [NeZero m]
    {P F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P)
    (u : P ⟶ F) (hu : ∀ A, QuasiIso (u.app A)) (A : SmoothZ) :
    QuasiIso (HomologicalComplex.πTruncGE (F.obj A) upN) := by
  have := hu A
  have := z.hφ A
  rw [HomologicalComplex.quasiIso_πTruncGE_iff_isSupported,
    ← isSupported_iff_of_quasiIso (u.app A), isSupported_iff_of_quasiIso (z.φ.app A)]
  exact inferInstanceAs (IsSupported ((z.K.obj A).extend upN) upN)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. The maps inducing the descended comparison
are the specified chart comparisons, including for the prime-power zigzag. -/
theorem AffineZigzag.sectionsIso_chart {m : ℕ} [NeZero m]
    {P : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k[m]) ℤ} (z : AffineZigzag m P) (Y : SmSch) :
    (z.sectionsIso Y).hom ≫ (chartSections Y k[m]).map (chartComparison Y z.r) =
      (chartSections Y k[m]).map (chartComparison Y z.l) := by
  let a := @asIso _ _ _ _ _ (diagramSections_isIso Y z.l z.hl)
  let b := @asIso _ _ _ _ _ (diagramSections_isIso Y z.r z.hr)
  change (a.hom ≫ b.inv) ≫ b.hom = a.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On the chosen injective-resolution
sections, the comparison is induced by precisely the two named chart maps. The model
of the source is identified with the nerve before completion, and its comparison with
the completed object is the specified unit. The forms identification is `z.ω`. -/
theorem etaleDescent_pinned (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (Y : SmSch) :
    let z := (enlargedZigzag ν m hc).val
    let u := Functor.whiskerRight (decalageUnitEnlarged ν m hc) G[m]
    ∃ (κ : z.K ⋙ ext ≅ N[ν,m,hc]) (e : Descent.etaleSections Y z.K ≅ Descent.etaleSections Y z.D)
      (d : Descent.etaleSections Y D[m] ≅ Descent.etaleSections Y z.D),
      κ.inv = z.φ ∧ (∀ A, QuasiIso ((κ.hom ≫ u).app A)) ∧
      (sectionsCoordinates Y z.K).hom ≫ e.hom ≫ (sectionsCoordinates Y z.D).inv ≫
        (chartSections Y k[m]).map (chartComparison Y z.r) =
          (chartSections Y k[m]).map (chartComparison Y z.l) ∧
      (sectionsCoordinates Y D[m]).hom ≫ d.hom =
        (chartSections Y k[m]).map (chartComparison Y z.ω.hom) ≫ (sectionsCoordinates Y z.D).hom ∧
      (∀ X n, ((chartComparison Y z.l).f n).app X =
        (z.l.app ((Descent.chartRings Y).obj X)).f n) ∧
      (∀ X n, ((chartComparison Y z.r).f n).app X =
        (z.r.app ((Descent.chartRings Y).obj X)).f n) := by
  intro z u
  have : IsIso z.φ := (enlargedZigzag ν m hc).property
  let κ := (asIso z.φ).symm
  refine ⟨κ, (sectionsCoordinates Y z.K).symm ≪≫ z.sectionsIso Y ≪≫ sectionsCoordinates Y z.D,
    (sectionsCoordinates Y D[m]).symm ≪≫ (diagramSections Y k[m]).mapIso z.ω ≪≫
      sectionsCoordinates Y z.D, rfl, ?_, ?_, ?_,
    fun X n => chartComparison_app Y z.l n X, fun X n => chartComparison_app Y z.r n X⟩
  · intro A
    exact quasiIso_comp (hφ' := quasiIso_decalageUnitEnlarged ν m hc A) (κ.hom.app A) _
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    erw [Iso.hom_inv_id_assoc]
    exact z.sectionsIso_chart Y
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    rfl

end Descent

section Units

open KaehlerDifferential exteriorPower
variable (k : Type) [Field k] [CharZero k]
local notation "R[" A "]" => (k ⊗[ℤ] A)
local notation "DR" => (deRham ⋙ B[algebraMap ℤ k])

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The empty wedge with coefficient one,
written in the scalar extension of the integral complex. -/
@[expose] def unitForm (A : SmoothZ) : ((DR).obj A).X 0 :=
  (NaturalForms.baseChangeIso k A).inv.f 0
    (ιMulti R[A.obj] 0 (fun _ => D k R[A.obj] 1))

/-- The empty wedge with coefficient one is closed. -/
theorem unitForm_closed (A : SmoothZ) : ((DR).obj A).d 0 1 (unitForm k A) = 0 := by
  let g := (NaturalForms.baseChangeIso k A).inv
  let x := ιMulti R[A.obj] 0 (fun _ => D k R[A.obj] 1)
  have hd : (deRhamComplexOver k A).d 0 1 x = 0 := by
    have h := deRhamComplex_d_smul_ιMulti_D (A := k) (B := R[A.obj]) 0 (fun _ => 1)
    rw [one_smul] at h
    exact h.trans ((ιMulti R[A.obj] 1).map_coord_zero (0 : Fin 1) (by simp))
  exact (ConcreteCategory.congr_hom (g.comm 0 1) x).trans
    ((congrArg (g.f 1) hd).trans (map_zero _))

/-- Every pullback takes the constant unit to the constant unit. -/
theorem unitForm_natural {A B : SmoothZ} (f : A ⟶ B) :
    ((DR).map f).f 0 (unitForm k A) = unitForm k B := by
  let e := (NaturalForms.baseChangeIso k B).hom.f 0
  apply (ModuleCat.mono_iff_injective e).mp inferInstance
  have h := NaturalForms.baseChangeIso_map k f 0 1 (fun _ => 1)
  dsimp only at h
  simp only [map_one, one_smul] at h
  refine h.trans ?_
  exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NaturalForms.baseChangeIso k B).inv_hom_id 0) _).symm

/-- Flatness over ℤ ensures that the unit survives extension to a characteristic-zero field on nonempty affine charts. -/
theorem unitForm_ne_zero (A : SmoothZ) [Nontrivial A.obj] : unitForm k A ≠ 0 := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have := Algebra.Smooth.flat ℤ A.obj
  have h : Function.Injective (algebraMap ℤ k) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective (α := k)
  have : Nontrivial R[A.obj] :=
    (Algebra.TensorProduct.includeRight_injective (B := A.obj) h).nontrivial
  intro he
  have hh := (ModuleCat.mono_iff_injective ((NaturalForms.baseChangeIso k A).inv.f 0)).mp
    inferInstance (he.trans (map_zero _).symm)
  let e := zeroEquiv R[A.obj] (Ω[R[A.obj]⁄k])
  have heq := congrArg e hh
  exact one_ne_zero ((zeroEquiv_ιMulti _).symm.trans
    (heq.trans (map_zero e)))

end Units

section Detection

open Descent
variable (Y : SmSch)

/-- Degree zero has no boundaries, so its homology is the kernel of the first differential. -/
private def fdc317_degreeZeroIso {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) : K.homology 0 ≅ kernel (K.d 0 1) :=
  K.isoHomologyπ₀.symm ≪≫ (K.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso
    (limit.isLimit _)

/-- Left exactness suffices in degree zero, even after passing to a resolution. -/
private theorem fdc317_mono_of_zero_sections {C : Type*} [Category* C] [Abelian C]
    {B : Type} [CommRing B] (G : C ⥤ ModuleCat.{0} B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    {K I : CochainComplex C ℕ} (i : K ⟶ I) [QuasiIso i]
    (hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) 0).obj (DerivedCategory.Q.obj
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat)))) :
    Mono (G.map (K.d 0 1)) := by
  let L := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat B) 0).app
    (L.extend ComplexShape.embeddingUpNat) ≪≫
    L.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl
  have hL := hz.of_iso e.symm
  have hi : IsIso (HomologicalComplex.homologyMap i 0) :=
    (quasiIsoAt_iff_isIso_homologyMap i 0).mp ((quasiIso_iff i).mp ‹QuasiIso i› 0)
  apply Preadditive.mono_of_isZero_kernel
  exact hL.of_iso ((PreservesKernel.iso G (K.d 0 1)).symm ≪≫
    G.mapIso ((fdc317_degreeZeroIso K).symm ≪≫ asIso (HomologicalComplex.homologyMap i 0) ≪≫
      fdc317_degreeZeroIso I) ≪≫ PreservesKernel.iso G (I.d 0 1) ≪≫ (fdc317_degreeZeroIso L).symm)

private def fdc317_chartAdj (B : Type) [CommRing B] : sheafify Y.obj B ⊣ restrictCharts Y B :=
  (sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} B)).comp
    (Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)).toAdjunction

/-- A covering sieve of a nonempty affine chart contains a nonempty chart. -/
private theorem fdc317_nonempty_member (U : Y.obj.AffineEtale) [Nontrivial U.left.unop]
    (R : Sieve U) (hR : R ∈ Scheme.AffineEtale.topology Y.obj U) :
    ∃ (V : Y.obj.AffineEtale) (f : V ⟶ U), R f ∧ Nontrivial V.left.unop := by
  have h := (Functor.IsDenseSubsite.coverPreserving (Scheme.AffineEtale.topology Y.obj)
    Y.obj.smallEtaleTopology (Scheme.AffineEtale.Spec Y.obj)).cover_preserve hR
  obtain ⟨W, _, _, hW⟩ := (Scheme.mem_smallGrothendieckTopology (P := @Etale) _ _).mp h
  let x : PrimeSpectrum U.left.unop := Classical.arbitrary _
  obtain ⟨j, u, _⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp W.mem₀).1 x
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ Y.obj) :=
    inferInstanceAs (Category Y.obj.Etale)
  obtain ⟨V, f, a, hf, _⟩ := hW _ _ ⟨j⟩
  exact ⟨V, f, hf, PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨a.left u⟩⟩

private theorem fdc317_section_nonzero {B : Type} [CommRing B]
    {P Q : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B} (φ : P ⟶ Q)
    [Presheaf.IsLocallyInjective (Scheme.AffineEtale.topology Y.obj) φ]
    (U : Y.obj.AffineEtale) [Nontrivial U.left.unop] (x : P.obj (op U))
    (hx : ∀ (V : Y.obj.AffineEtale) (f : V ⟶ U), Nontrivial V.left.unop → P.map f.op x ≠ 0) :
    φ.app (op U) x ≠ 0 := by
  intro he
  have h := Presheaf.equalizerSieve_mem (Scheme.AffineEtale.topology Y.obj) φ
    (X := op U) x 0 (he.trans (map_zero (φ.app (op U)).hom).symm)
  obtain ⟨V, f, hf, hV⟩ := fdc317_nonempty_member Y U _ h
  exact hx V f hV (Eq.trans hf (map_zero (P.map f.op).hom))

section DetectUnit

variable {B : Type} [CommRing B]

private theorem fdc317_chartAdj_locally_injective (P : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) :
    Presheaf.IsLocallyInjective (Scheme.AffineEtale.topology Y.obj) ((fdc317_chartAdj Y B).unit.app P) := by
  let J := Scheme.AffineEtale.topology Y.obj
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)
  let a := (sheafificationAdjunction J (ModuleCat.{0} B)).comp E.toAdjunction
  change Presheaf.IsLocallyInjective J (a.unit.app P)
  rw [Adjunction.comp_unit_app]
  change Presheaf.IsLocallyInjective J
    (toSheafify J P ≫ (sheafToPresheaf J _).map (E.unitIso.hom.app _))
  infer_instance

private theorem fdc317_chart_mono_of_zero_sections
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (U : Y.obj.AffineEtale) [IsIso U.hom] (hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) 0).obj ((diagramSections Y B).obj F))) :
    Mono (((restrictCharts Y B).map ((sheafify Y.obj B).map
      ((chartComplex Y F).d 0 1))).app (op U)) := by
  let T : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let G := sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (evaluation _ _).obj (op T)
  let K := ((sheafify Y.obj B).mapHomologicalComplex (ComplexShape.up ℕ)).obj (chartComplex Y F)
  obtain ⟨I, i, hi, hI⟩ := exists_injective K
  let e := fdc317_resIso (sectionsFunctor Y.obj B) i
  have hz' := hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) 0).mapIso e).symm
  have hm : Mono (G.map (K.d 0 1)) := fdc317_mono_of_zero_sections G i hz'
  let j := asIso U.hom
  let t : (Scheme.AffineEtale.Spec Y.obj).obj U ≅ T :=
    MorphismProperty.Over.isoMk j (Category.comp_id j.hom)
  let f := (K.d 0 1).hom
  have hm' : Mono (f.app (op T)) := hm
  let g := (K.X 0).obj.map t.inv.op
  have hg : IsIso g := (K.X 0).obj.map_isIso _
  have hc : Mono (g ≫ f.app (op T)) := mono_comp g (f.app (op T))
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hc (f.naturality t.inv.op).symm

/-- A cycle on a terminal chart whose restrictions survive on every nonempty chart
survives both sheafification and the injective resolution. -/
private theorem fdc317_sections_nonzero_of_cycle
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (U : Y.obj.AffineEtale) [IsIso U.hom] [Nontrivial U.left.unop]
    (x : (F.obj ((chartRings Y).obj (op U))).X 0)
    (hd : (F.obj ((chartRings Y).obj (op U))).d 0 1 x = 0)
    (hx : ∀ (V : Y.obj.AffineEtale) (f : V ⟶ U), Nontrivial V.left.unop →
      (F.map ((chartRings Y).map f.op)).f 0 x ≠ 0) :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) 0).obj ((diagramSections Y B).obj F)) := by
  intro hz
  let P := chartComplex Y F
  let u := (fdc317_chartAdj Y B).unit
  have := fdc317_chartAdj_locally_injective Y (P.X 0)
  apply fdc317_section_nonzero Y (u.app (P.X 0)) U x hx
  let d := ((restrictCharts Y B).map ((sheafify Y.obj B).map (P.d 0 1))).app (op U)
  apply (ModuleCat.mono_iff_injective d).mp (fdc317_chart_mono_of_zero_sections Y F U hz)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (P.d 0 1)) (op U)) x
  exact he.symm.trans ((congrArg (fun z => (u.app (P.X 1)).app (op U) z) hd).trans
    ((map_zero ((u.app (P.X 1)).app (op U)).hom).trans (map_zero d.hom).symm))

end DetectUnit

end Detection

section Line

/-- The smooth polynomial algebra on one variable, with the carrier exposed for computing
its terminal étale chart and the value of the unit. -/
@[expose] def polynomialLine : SmoothZ :=
  ⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ), by
    show Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ)
    exact ⟨inferInstance, inferInstance⟩⟩

local notation "line" => Descent.affineBase polynomialLine
local notation "H⁰" => DerivedCategory.homologyFunctor _ 0

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. On an affine smooth scheme with nonzero
coordinate ring, the constant form one survives sheafification and gives nonzero H⁰. -/
theorem etaleHyper_forms_nonzero (A : SmoothZ) [Nontrivial A.obj] (m : ℕ) [NeZero m] :
    ¬ IsZero ((H⁰).obj (etaleHyper (Descent.affineBase A) (D[m] ⋙ ext))) := by
  intro hz
  let Y := Descent.affineBase A
  let U : Y.obj.AffineEtale := Descent.affineBaseChart A
  have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Spec A.obj)))
  have : Nontrivial U.left.unop := inferInstanceAs (Nontrivial A.obj)
  apply fdc317_sections_nonzero_of_cycle Y D[m] U (unitForm k[m] A) (unitForm_closed k[m] A) _
    (hz.of_iso ((H⁰).mapIso (hyperExtend Y D[m])))
  intro V f hV
  have : Nontrivial ((Descent.chartRings Y).obj (op V)).obj := hV
  exact fun h => unitForm_ne_zero k[m] ((Descent.chartRings Y).obj (op V))
    ((unitForm_natural k[m] ((Descent.chartRings Y).map f.op)).symm.trans h)

/-- Paper: Complete Theorem I.3.1.3.1, p. 78. Joint nonvanishing on Spec ℤ[x₀] for
the first and second enlarged fibres and the original prime-power fibre at order two. -/
theorem etaleHyper_line_witness (ν : Enlargement) :
    (¬ IsZero ((H⁰).obj (etaleHyper line (completedLEtaEnlarged ν 1
      (c := qInt 1) (Or.inl rfl) ⋙ G[1])))) ∧
    (¬ IsZero ((H⁰).obj (etaleHyper line (completedLEtaEnlarged ν 2
      (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩) ⋙ G[2])))) ∧
    (¬ IsZero ((H⁰).obj (etaleHyper line (completedLEtaHabiro 2
      (c := cycl 2) (Or.inr ⟨one_lt_two, rfl⟩) ⋙ G[2])))) := by
  have : Nontrivial polynomialLine.obj := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) ℤ))
  have hc : cycl 2 = qInt 2 ∨ 1 < 2 ∧ cycl 2 = cycl 2 := Or.inr ⟨one_lt_two, rfl⟩
  exact ⟨fun h => etaleHyper_forms_nonzero polynomialLine 1 (h.of_iso
      ((H⁰).mapIso (etaleHyperIsoEnlarged ν 1 (c := qInt 1) (Or.inl rfl) line)).symm),
    fun h => etaleHyper_forms_nonzero polynomialLine 2 (h.of_iso
      ((H⁰).mapIso (etaleHyperIsoEnlarged ν 2 hc line)).symm),
    fun h => etaleHyper_forms_nonzero polynomialLine 2 (h.of_iso
      ((H⁰).mapIso (etaleHyperIsoHabiro ν 2 hc line Nat.prime_two.isPrimePow)).symm)⟩

end Line

section Classes

local notation "h₁" => (Or.inl (rfl : qInt 1 = qInt 1) : qInt 1 = qInt 1 ∨ 1 < 1 ∧ qInt 1 = cycl 1)
local notation "H[" n "]" => (DerivedCategory.homologyFunctor (ModuleCat k[1]) (n : ℤ))
local notation "Q₊" => (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)
local notation "u[" ν "]" => (Functor.whiskerRight
  (Functor.whiskerRight (decalageUnitEnlarged ν 1 h₁) G[1]) DerivedCategory.Q)
local notation "l[" ν "]" => (Functor.whiskerRight (Iso.hom (forgetEtaOne ν)) DerivedCategory.Q ≫
  Functor.whiskerRight (atOneLeft ν) Q₊)
local notation "r₁" => (Functor.whiskerRight
  (Functor.whiskerRight classicalFromForms B[algebraMap ℤ k[1]]) Q₊)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The class of a closed form, transported
from nonnegative cochain homology to the derived fibre. -/
@[expose] def formClass (A : SmoothZ) (n : ℕ) (x : (D[1].obj A).X n)
    (hx : (D[1].obj A).d n (n+1) x = 0) :
    H[n].obj ((deRhamFibre 1).obj A) :=
  let K := D[1].obj A
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat k[1]) (n : ℤ)).app
    (K.extend upN) ≪≫ K.extendHomologyIso upN (j := n) (j' := (n : ℤ)) rfl
  let z : (K.sc n).moduleCatLeftHomologyData.K := ⟨x, by
    change K.d n ((ComplexShape.up ℕ).next n) x = 0
    rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    exact hx⟩
  e.inv (K.homologyπ n ((K.sc n).moduleCatCyclesIso.inv z))

private theorem fdc317_transport {k : Type} [Field k] {C : Type*} [Category* C]
    (H : C ⥤ ModuleCat.{0} k) {P F D W : C} (u : P ⟶ F) (l : P ⟶ W)
    (r : D ⟶ W) (θ : F ⟶ D) [IsIso l] [IsIso r]
    (h : u ≫ θ ≫ r = l) (x : H.obj D) :
    ∃! z : H.obj P, H.map l z = H.map r x ∧ H.map θ (H.map u z) = x := by
  have hi := (ModuleCat.mono_iff_injective (H.map l)).mp inferInstance
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (H.map l)).mp inferInstance (H.map r x)
  refine ⟨z, ⟨hz, ?_⟩, fun y hy => hi (hy.1.trans hz.symm)⟩
  apply (ModuleCat.mono_iff_injective (H.map r)).mp inferInstance
  rw [← h, Functor.map_comp, Functor.map_comp] at hz
  exact hz

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. A class is represented on the nerve
by requiring its Čech image to be the augmentation of the form. Its image through
completion and the normalized comparison is the given de Rham class. -/
theorem DeRhamNormalizedAtOne.classes {ν : Enlargement}
    {Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1} (h : DeRhamNormalizedAtOne ν Θ)
    (A : SmoothZ) (n : ℕ) (x : H[n].obj ((deRhamFibre 1).obj A)) :
    ∃! z : H[n].obj (DerivedCategory.Q.obj (N[ν,1,h₁].obj A)),
      H[n].map (l[ν].app A) z = H[n].map ((r₁).app A) x ∧
      H[n].map (Θ.hom.app A) (H[n].map (u[ν].app A) z) = x := by
  have := fdc317_ext (atOneLeft ν) (quasiIso_atOneLeft ν)
  have := fdc317_ext (Functor.whiskerRight classicalFromForms B[algebraMap ℤ k[1]])
    (atOne_rational_quasiIso classicalFromForms quasiIso_classicalFromForms)
  have : IsIso (Functor.whiskerRight (forgetEtaOne ν).hom DerivedCategory.Q) :=
    inferInstanceAs
    (IsIso (Functor.isoWhiskerRight (forgetEtaOne ν) DerivedCategory.Q).hom)
  have : IsIso l[ν] := by infer_instance
  exact fdc317_transport H[n] (u[ν].app A) (l[ν].app A) ((r₁).app A) (Θ.hom.app A)
    (NatTrans.congr_app h A) x

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The empty wedge with coefficient one
on the classical Čech side maps to one on every smooth algebra. -/
theorem DeRhamNormalizedAtOne.unit {ν : Enlargement}
    {Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1} (h : DeRhamNormalizedAtOne ν Θ) (A : SmoothZ) :
    let x := formClass A 0 (unitForm k[1] A) (unitForm_closed k[1] A)
    ∃! z : H[(0 : ℕ)].obj (DerivedCategory.Q.obj (N[ν,1,h₁].obj A)),
      H[(0 : ℕ)].map (l[ν].app A) z = H[(0 : ℕ)].map ((r₁).app A) x ∧
      H[(0 : ℕ)].map (Θ.hom.app A) (H[(0 : ℕ)].map (u[ν].app A) z) = x :=
  h.classes A 0 (formClass A 0 (unitForm k[1] A) (unitForm_closed k[1] A))

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The class represented by a closed
elementary wedge in the classical total complex goes to its de Rham class. -/
theorem DeRhamNormalizedAtOne.wedge {ν : Enlargement}
    {Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1} (h : DeRhamNormalizedAtOne ν Θ)
    (A : SmoothZ) (n : ℕ) (b : k[1] ⊗[ℤ] A.obj) (a : Fin n → k[1] ⊗[ℤ] A.obj) :
    let y := (NaturalForms.baseChangeIso k[1] A).inv.f n
      (b • exteriorPower.ιMulti (k[1] ⊗[ℤ] A.obj) n
        (fun i => KaehlerDifferential.D k[1] (k[1] ⊗[ℤ] A.obj) (a i)))
    ∀ hy : (D[1].obj A).d n (n+1) y = 0,
      let x := formClass A n y hy
      ∃! z : H[n].obj (DerivedCategory.Q.obj (N[ν,1,h₁].obj A)),
        H[n].map (l[ν].app A) z = H[n].map ((r₁).app A) x ∧
        H[n].map (Θ.hom.app A) (H[n].map (u[ν].app A) z) = x := by
  intro y hy
  exact h.classes A n (formClass A n y hy)

/-- The constant unit has nonzero class on every nonempty smooth affine scheme. -/
theorem formClass_unit_ne_zero (A : SmoothZ) [Nontrivial A.obj] :
    formClass A 0 (unitForm k[1] A) (unitForm_closed k[1] A) ≠ 0 := by
  let K := D[1].obj A
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat k[1]) ((0 : ℕ) : ℤ)).app
    (K.extend upN) ≪≫ K.extendHomologyIso upN (j := 0) (j' := ((0 : ℕ) : ℤ)) rfl
  let z : (K.sc 0).moduleCatLeftHomologyData.K :=
    ⟨unitForm k[1] A, by
      change K.d 0 ((ComplexShape.up ℕ).next 0) (unitForm k[1] A) = 0
      rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
      exact unitForm_closed k[1] A⟩
  let g := (K.sc 0).moduleCatCyclesIso.inv ≫ K.homologyπ 0 ≫ e.inv
  intro h
  have hz : z = 0 := (ModuleCat.mono_iff_injective g).mp inferInstance
    (h.trans (map_zero g.hom).symm)
  exact unitForm_ne_zero k[1] A (congrArg Subtype.val hz)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The component on ℤ[x₀] differs from its
negative, detected by the nonzero class of the constant unit in degree zero. -/
theorem enlargedComparison_atOne_ne_neg (ν : Enlargement)
    (Θ : enlargedFibre ν 1 h₁ ≅ deRhamFibre 1) :
    Θ.hom.app polynomialLine ≠ -(Θ.hom.app polynomialLine) := by
  have : Nontrivial polynomialLine.obj := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) ℤ))
  let H := DerivedCategory.homologyFunctor (ModuleCat k[1]) ((0 : ℕ) : ℤ)
  let e := H.mapIso (Θ.app polynomialLine)
  let x := formClass polynomialLine 0 (unitForm k[1] polynomialLine)
    (unitForm_closed k[1] polynomialLine)
  intro h
  have he : e.hom = -e.hom := (congrArg H.map h).trans H.map_neg
  have hx : e.hom (e.inv x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have hn : x = -x := hx.symm.trans ((ConcreteCategory.congr_hom he (e.inv x)).trans
    (congrArg Neg.neg hx))
  have hz : (2 : k[1]) • x = 0 := by
    rw [two_smul]
    exact (neg_eq_iff_add_eq_zero.mp hn.symm)
  exact formClass_unit_ne_zero polynomialLine ((smul_eq_zero.mp hz).resolve_left two_ne_zero)

end Classes
end Masullo.ADII.Hab.FunctorialDecalage
