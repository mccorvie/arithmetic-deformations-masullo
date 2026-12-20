module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.DerivedSections
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Labelled charts, the factorial sections and the étale sections

Paper: Complete Theorem II.3.7.1.4, p. 205 (setup), with Lemma II.2.1.2.1, p. 159, and
Definition II.1.6.1.1, p. 155. The cosimplicial diagram of h-factorial completions on labelled
affine étale charts, C_A^fac and C_A^et.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Charts

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A small category equivalent to the opposite
of the affine étale schemes over X. Arrows go in the direction of ring maps, as in the limit over
(U,V) which computes C^fac. -/
@[expose] def AffineCharts (X : Scheme.{u}) : Type u := SmallModel.{u} (X.AffineEtaleᵒᵖ)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The category structure on the small model of
affine étale charts. -/
instance instCategoryAffineCharts (X : Scheme.{u}) : SmallCategory (AffineCharts X) :=
  inferInstanceAs (SmallCategory (SmallModel.{u} (X.AffineEtaleᵒᵖ)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The affine étale X-scheme of an index in the
small model. -/
@[expose] def chartModel (X : Scheme.{u}) : AffineCharts X ⥤ X.AffineEtaleᵒᵖ :=
  (equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).inverse

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The same affine chart as an object of the
small étale site of X. -/
@[expose] def chartOpen (X : Scheme.{u}) : AffineCharts X ⥤ X.Etaleᵒᵖ :=
  chartModel X ⋙ (Scheme.AffineEtale.Spec X).op

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The ring Γ(U, 𝒪) of an affine étale chart U
→ X, functorial in ring maps. -/
@[expose] def chartRing (X : Scheme.{u}) : AffineCharts X ⥤ CommRingCat.{u} :=
  chartOpen X ⋙ (Scheme.Etale.forget X).op ⋙ (Over.forget X).op ⋙ Scheme.Γ

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A pair (U, V) of an affine scheme U étale
over X and a finite set V of functions which generate Γ(U, 𝒪) as an algebra over A₀ = A/I. -/
structure EtaleChart where
  base : AffineCharts X
  V : Finset ((chartRing X).obj base)
  generates : Function.Surjective (MvPolynomial.eval₂Hom
    (openScalars (((chartOpen X).obj base).unop.hom ≫ f) ⊤)
    (Subtype.val : V → (chartRing X).obj base))

namespace EtaleChart
variable {f}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An arrow of labelled charts is a map of
rings over X which takes generators into generators. -/
@[ext] structure Hom (C D : EtaleChart f) where
  base : C.base ⟶ D.base
  members : ∀ v ∈ C.V, (chartRing X).map base v ∈ D.V

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Labelled étale charts form a small
category. -/
instance instCategoryEtaleChart : SmallCategory (EtaleChart f) where
  Hom := Hom
  id C := ⟨𝟙 _, fun v hv => by rw [CategoryTheory.Functor.map_id]; exact hv⟩
  comp g h := ⟨g.base ≫ h.base, fun v hv => by
    rw [CategoryTheory.Functor.map_comp]; exact h.members _ (g.members v hv)⟩
  id_comp g := Hom.ext (Category.id_comp _)
  comp_id g := Hom.ext (Category.comp_id _)
  assoc g h k := Hom.ext (Category.assoc _ _ _)

variable (f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Forget the finite set of generators of a
chart. -/
@[expose] def forgetGenerators : EtaleChart f ⥤ AffineCharts X where
  obj := base
  map := Hom.base

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure morphism U → X → Spec(A₀) of
an étale chart. -/
@[expose] def toBase (C : EtaleChart f) :
    ((chartOpen X).obj C.base).unop.left ⟶ Spec (CommRingCat.of (A ⧸ G.I)) :=
  ((chartOpen X).obj C.base).unop.hom ≫ f

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A labelled étale chart is a chart, in the
sense of the diagonal presentations already formalized, of the smooth scheme U over A₀, with the
whole of U as its affine open. -/
@[expose] def diagonal (C : EtaleChart f) : DiagonalChart C.toBase where
  U := ⊤
  affine := isAffineOpen_top (Spec ((chartModel X).obj C.base).unop.left.unop)
  V := C.V
  generates := C.generates

variable {C D : EtaleChart f} {a b : SimplexCategory} (N : Normalization G)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The substitution T_(j,v) ↦ T_(θ(j),g(v)) for
an arrow g of charts and a map θ of simplices. -/
@[expose] def substitution (g : C ⟶ D) (θ : a ⟶ b) :
    MvPolynomial (Fin (a.len + 1) × C.diagonal.V) A →ₐ[A]
      MvPolynomial (Fin (b.len + 1) × D.diagonal.V) A :=
  MvPolynomial.rename fun i =>
    (θ.toOrderHom i.1, ⟨(chartRing X).map (Hom.base g) i.2.val, Hom.members g _ i.2.property⟩)

local notation "F(" C "," a ")" =>
  N.fractions (DiagonalChart.polynomialLambda (EtaleChart.diagonal C) (SimplexCategory.len a) N)
    (DiagonalChart.kernel (EtaleChart.diagonal C) (SimplexCategory.len a))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The substitution extends uniquely to the
prime-power Adams algebras of fractions, since it commutes with the Adams operations and respects
the kernels of the presentations. -/
theorem existsUnique_fractionMap (g : C ⟶ D) (θ : a ⟶ b) :
    ∃! φ : F(C, a) →ₐ[A] F(D, b), ∀ x,
      φ (algebraMap (MvPolynomial (Fin (a.len + 1) × C.diagonal.V) A) _ x) =
        algebraMap (MvPolynomial (Fin (b.len + 1) × D.diagonal.V) A) _ (substitution g θ x) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The induced map F_C^a → F_D^b of algebras of
fractions. -/
def fractionMap (g : C ⟶ D) (θ : a ⟶ b) : F(C, a) →ₐ[A] F(D, b) :=
  (existsUnique_fractionMap N g θ).exists.choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of `fractionMap`. -/
theorem fractionMap_def (g : C ⟶ D) (θ : a ⟶ b) :
    fractionMap N g θ = (existsUnique_fractionMap N g θ).exists.choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A substitution preserves every ideal G_r =
b_r M_r of the I-factorial filtration. -/
theorem fractionMap_level (g : C ⟶ D) (θ : a ⟶ b) (n : ℕ) :
    (C.diagonal.fractionFactorialSystem a.len N).level n ≤
      ((D.diagonal.fractionFactorialSystem b.len N).level n).comap
        (fractionMap N g θ).toRingHom := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The induced map D_(U,V)^a → D_(U',V')^b of
I-factorial completions. -/
@[expose] def factorialMap (g : C ⟶ D) (θ : a ⟶ b) :
    C.diagonal.fractionFactorialLimit a.len N →ₐ[A] D.diagonal.fractionFactorialLimit b.len N :=
  FactorialLimit.limitMap _ _ (fractionMap N g θ) (fractionMap_level N g θ)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The map of factorial completions as an arrow
of commutative A-algebras. -/
@[expose] def factorialArrow (g : C ⟶ D) (θ : a ⟶ b) :
    C.diagonal.fractionFactorialLimit a.len N ⟶ D.diagonal.fractionFactorialLimit b.len N :=
  ConcreteCategory.ofHom (C := CommAlgCat A) (factorialMap N g θ)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Identity substitutions act as the
identity. -/
theorem factorialMap_id (C : EtaleChart f) (a : SimplexCategory) :
    factorialMap N (𝟙 C) (𝟙 a) = AlgHom.id A _ := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Successive substitutions compose. -/
theorem factorialMap_comp {C' : EtaleChart f} {c : SimplexCategory} (g : C ⟶ D) (h : D ⟶ C')
    (θ : a ⟶ b) (η : b ⟶ c) :
    factorialMap N (g ≫ h) (θ ≫ η) = (factorialMap N h η).comp (factorialMap N g θ) := by
  sorry

variable (f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cosimplicial diagram a ↦ ((U,V) ↦
D_(U,V)^a) of commutative A-algebras on labelled étale charts. -/
@[expose] def factorialDiagram : SimplexCategory ⥤ EtaleChart f ⥤ CommAlgCat.{u} A where
  obj a :=
    { obj := fun C => C.diagonal.fractionFactorialLimit a.len N
      map := fun g => factorialArrow N g (𝟙 a)
      map_id := fun C => CommAlgCat.hom_ext (factorialMap_id N C a)
      map_comp := fun g h => by
        refine CommAlgCat.hom_ext ?_
        have := factorialMap_comp N g h (𝟙 a) (𝟙 a)
        rwa [Category.comp_id] at this }
  map θ :=
    { app := fun C => factorialArrow N (𝟙 C) θ
      naturality := fun C D g => by
        refine CommAlgCat.hom_ext ?_
        have h₁ := factorialMap_comp N g (𝟙 D) (𝟙 _) θ
        have h₂ := factorialMap_comp N (𝟙 C) g θ (𝟙 _)
        rw [Category.comp_id, Category.id_comp] at h₁ h₂
        exact h₁.symm.trans h₂ }
  map_id a := by
    ext C : 2
    exact CommAlgCat.hom_ext (factorialMap_id N C a)
  map_comp θ η := by
    ext C : 2
    refine CommAlgCat.hom_ext ?_
    have := factorialMap_comp N (𝟙 C) (𝟙 C) θ η
    rwa [Category.comp_id] at this

end EtaleChart

variable (N : Normalization G)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The underlying module of a commutative
algebra. -/
@[expose] def modules (A : Type u) [CommRing A] : CommAlgCat.{u} A ⥤ ModuleCat.{u} A :=
  forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The diagram (U,V) ↦ C_(H_A,V)(Γ(U)) = Tot
D_(U,V)^• of complexes of A-modules, with the alternating sum of cofaces.
Deviation: the H_A-module structure is forgotten to A. Totalizations are the unnormalized
alternating complexes, as elsewhere in the project. The algebra structure of the cosimplicial ring
D_(U,V)^• is kept in `EtaleChart.factorialDiagram`; its normalized-to-alternating comparison with
the product is used for the multiplicative statements (see `smoothChain`). -/
@[expose] def chartComplex : CochainComplex (EtaleChart f ⥤ ModuleCat.{u} A) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (EtaleChart.factorialDiagram f N ⋙ (Functor.whiskeringRight _ _ _).obj (modules A))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cohomology C_A^fac(Y) of the global
prismatic site with coefficients in 𝒪_fac, as a functor of Y étale over X. At Y it is the derived
limit of C_(H_A,V)(Γ(U)) over all labelled affine étale charts with a map U → Y over X.
Deviation: we take the limit formula of Lemma II.2.1.2.1, p. 159, as the definition, since the site
P_fac(X/A) with its factorial orders is not available in the library. The limit over all labelled
charts is computed by the derived right Kan extension of that lemma. -/
@[expose] def factorialSections : X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  derivedRan (EtaleChart.forgetGenerators f ⋙ chartOpen X) (chartComplex f N)

end Charts

section Etale

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restrict a sheaf of A-modules on the small
étale site of X to the labelled affine charts. -/
@[expose] def restrictToCharts :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} A) ⥤ (EtaleChart f ⥤ ModuleCat.{u} A) :=
  sheafToPresheaf _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (EtaleChart.forgetGenerators f ⋙ chartOpen X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The affine presheaf U ↦ colim_V K(U,V). It
is the left Kan extension along the functor which forgets V, rewritten on the affine étale site. -/
@[expose] def labelColimit :
    (EtaleChart f ⥤ ModuleCat.{u} A) ⥤ (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :=
  (EtaleChart.forgetGenerators f).lan ⋙
    (Functor.whiskeringLeft _ _ _).obj (equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).functor

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The labelled charts with a fixed underlying
affine étale scheme b. -/
@[expose] def LabelSet (b : AffineCharts X) : Type u :=
  {C : EtaleChart f // C.base = b}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Two generating sets on the same affine
scheme have a common enlargement. Thus the colimit over V in C_(H_A)(R) = colim_V C_(H_A,V)(R) is
filtered. -/
theorem labelSet_filtered (b : AffineCharts X) :
    ∀ C D : LabelSet f b, ∃ (E : LabelSet f b) (g : C.val ⟶ E.val) (g' : D.val ⟶ E.val),
      EtaleChart.Hom.base g = eqToHom (C.property.trans E.property.symm) ∧
        EtaleChart.Hom.base g' = eqToHom (D.property.trans E.property.symm) := by
  sorry

/-- Paper: Complete Definition II.1.6.1.1, p. 155 (non-vacuity). When X is smooth over A₀, every
affine étale chart has a finite generating set, so the label sets are nonempty. Without smoothness
this fails, for example for the identity chart of the spectrum of a polynomial ring in infinitely
many variables over ℤ. -/
theorem labelsExist [Smooth f] (b : AffineCharts X) : Nonempty (LabelSet f b) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The étale sheaf on X associated to U ↦
colim_V K(U,V). It is first sheafified on the affine étale site and then transported to the small
étale site. -/
@[expose] def associatedSheaf :
    (EtaleChart f ⥤ ModuleCat.{u} A) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} A) :=
  labelColimit f ⋙ presheafToSheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).functor

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The associated sheaf is left adjoint to
restriction to labelled charts. The unit sends the complex of a chart (U,V) to colim_V and then to
the sections of the sheaf over U. -/
@[expose] def associatedSheafAdjunction : associatedSheaf (A := A) f ⊣ restrictToCharts f :=
  (((EtaleChart.forgetGenerators f).lanAdjunction (ModuleCat.{u} A)).comp
    ((equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).symm.congrLeft
      (E := ModuleCat.{u} A)).toAdjunction).comp
    ((sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).comp
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).toAdjunction)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The associated sheaf functor preserves zero
maps, as a left adjoint. -/
instance instAdditiveAssociatedSheaf :
    (associatedSheaf (A := A) f).PreservesZeroMorphisms :=
  haveI := (associatedSheafAdjunction (A := A) f).isLeftAdjoint
  inferInstance

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction to charts preserves zero maps,
as a right adjoint. -/
instance instAdditiveRestrictToCharts :
    (restrictToCharts (A := A) f).PreservesZeroMorphisms :=
  haveI := (associatedSheafAdjunction (A := A) f).isRightAdjoint
  inferInstance

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The bounded below complex of étale sheaves
associated to the affine functor R ↦ C_(H_A)(R) = colim_V C_(H_A,V)(R). -/
@[expose] def etaleComplex : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ :=
  ((associatedSheaf f).mapHomologicalComplex _).obj (chartComplex f N)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A nonnegative complex of étale sheaves of
A-modules has a resolution by injective sheaves. -/
theorem sheafResolution_exists
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ) :
    ∃ (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ) (i : K ⟶ I),
      QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A chosen injective resolution of the complex
of étale sheaves attached to C_(H_A). -/
@[expose] def etaleResolution : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ :=
  (sheafResolution_exists (etaleComplex f N)).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The quasi-isomorphism from the étale complex
to its injective resolution. -/
@[expose] def etaleResolutionMap : etaleComplex f N ⟶ etaleResolution f N :=
  (sheafResolution_exists (etaleComplex f N)).choose_spec.choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The sections of the injective resolution
over all étale X-schemes. -/
@[expose] def etaleSectionsComplex : CochainComplex (X.Etaleᵒᵖ ⥤ ModuleCat.{u} A) ℕ :=
  ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} A)).mapHomologicalComplex _).obj
    (etaleResolution f N)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cohomology C_A^et(Y) = RΓ(Y_ét, 𝒞_(H_A))
as a functor of Y étale over X.
Deviation: the complexes are bounded below, so the étale hypersheaf 𝒞_(H_A) is represented by an
injective resolution of the complex of associated sheaves. The small étale site of X replaces the
big site. -/
@[expose] def etaleSections : X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  toDerived (etaleSectionsComplex f N)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). On each chart (U,V) the complex
C_(H_A,V)(Γ(U)) maps to the sections over U of the associated complex of sheaves. -/
@[expose] def etaleUnitMap : chartComplex f N ⟶
    ((restrictToCharts f).mapHomologicalComplex _).obj (etaleComplex f N) where
  f n := (associatedSheafAdjunction f).unit.app ((chartComplex f N).X n)
  comm' n m _ :=
    ((associatedSheafAdjunction f).unit.naturality ((chartComplex f N).d n m)).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The map C_(H_A,V)(Γ(U)) → C_(H_A)(Γ(U)) →
C_A^et(U), natural in the labelled chart (U,V). -/
@[expose] def etaleChartMap : toDerived (chartComplex f N) ⟶
    (EtaleChart.forgetGenerators f ⋙ chartOpen X) ⋙ etaleSections f N :=
  toDerivedMap (L := ((restrictToCharts f).mapHomologicalComplex _).obj (etaleResolution f N))
    (etaleUnitMap f N ≫
      ((restrictToCharts f).mapHomologicalComplex _).map (etaleResolutionMap f N))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The condition specifying the map C_A^fac →
C_A^et. On each chart (U,V) it is the projection of the derived limit to C_(H_A,V)(Γ(U)) followed by
the passage to the colimit over V and to the sections of the étale hypersheaf over U. -/
@[expose] def IsFactorialToEtale (θ : factorialSections f N ⟶ etaleSections f N) : Prop :=
  Functor.whiskerLeft (EtaleChart.forgetGenerators f ⋙ chartOpen X) θ =
    derivedRanProjection _ (chartComplex f N) ≫ etaleChartMap f N

end Etale

end Masullo.ADIV.CompletedSupplements
