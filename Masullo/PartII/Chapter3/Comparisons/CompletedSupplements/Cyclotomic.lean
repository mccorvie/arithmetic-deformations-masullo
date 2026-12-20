module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Adams
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The cyclotomic chain and non-vacuity witnesses

Paper: Complete Corollary II.3.3.3.3, pp. 180–181, Equation (II.3.3.3.5). The comparison of
C_A(U) with the q-de Rham complex over ℤ⟦q−1⟧ on affine étale schemes, the polynomial bridge from
the diagram over ℤ[q], the framed complexes, and joint witnesses.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section CyclotomicChain

open ADII ADII.Hab

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => Affine.smoothRings.FullSubcategory
local notation "C₀" => PowerSeries ℤ

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The cyclotomic global prism over ℤ⟦q−1⟧
with h = q−1. Here I = (h), the generator of J_p is [p]_q, which is Φ_p(q), and φ_p sends q to q^p.
Deviation: A = ℤ[q] is not I-adically complete, and the global prisms of the library are. We use its
completion, which has the same completed cohomology C_A. -/
structure IsCyclotomicBase (G : GlobalPrism C₀) (N : Normalization G) : Prop where
  ideal_eq : G.I = Ideal.span {PowerSeries.X}
  generator (p : Nat.Primes) : N.d p = QCrys.qInteger (1 + PowerSeries.X) p.val
  frobenius (p : Nat.Primes) (a : C₀) :
    G.phi p a = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) a

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The q-de Rham complex qΩ_R over ℤ⟦q−1⟧ of a smooth
ℤ-algebra R, in the derived category. -/
@[expose] def taylorCohomology : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  Affine.cochains ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙
    DerivedCategory.Q

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Restriction of scalars along the Taylor
expansion ℋ → ℤ⟦q−1⟧. -/
@[expose] def restrictTaylor : DerivedCategory (ModuleCat.{0} Sh) ⥤
    DerivedCategory (ModuleCat.{0} Habiro) :=
  (ModuleCat.restrictScalars.{0} taylor).mapDerivedCategory

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Restriction of scalars along the
identification of power series in h with the (q−1)-adic completion of ℤ[q]. -/
@[expose] def restrictCoordinate :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} C₀) :=
  (ModuleCat.restrictScalars.{0} Scholze.periodTaylorEquiv.symm.toRingHom).mapDerivedCategory

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). Restricting q-de Rham cochains termwise
along the Taylor expansion agrees with restriction on the derived category. -/
@[expose] def restrictedCochainsIso : TaylorNatural.restrictedCochains ≅
    taylorCohomology ⋙ restrictTaylor :=
  Functor.isoWhiskerLeft Affine.cochains
    (Functor.isoWhiskerRight
      (NatIso.ofComponents
        (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
          (ModuleCat.restrictScalars.{0} taylor) K ComplexShape.embeddingUpNat).symm)
        (fun f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
          (ModuleCat.restrictScalars.{0} taylor) _ f ComplexShape.embeddingUpNat) :
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙
            (ModuleCat.restrictScalars.{0} taylor).mapHomologicalComplex (.up ℤ) ≅
          (ModuleCat.restrictScalars.{0} taylor).mapHomologicalComplex (.up ℕ) ⋙
            ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro)).symm
      DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh))
        (ModuleCat.restrictScalars.{0} taylor).mapDerivedCategoryFactors.symm)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180, Equation (II.3.3.3.5). The equivalence LΛ_(q−1)
C_(H_A)(R) ≃ LΛ_(q−1) C_ℋ(R) ≃ qΩ_R, natural in the smooth ℤ-algebra R. The second step is the
Taylor comparison of Part I. -/
def completedCyclotomicComparison :
    cyclotomicCohomology ⋙ taylorCompletionFunctor ≅ taylorCohomology ⋙ restrictTaylor :=
  Functor.isoWhiskerRight cyclotomicComparison taylorCompletionFunctor ≪≫
    TaylorNatural.completedComparison ≪≫ restrictedCochainsIso

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of
`completedCyclotomicComparison`. -/
theorem completedCyclotomicComparison_def :
    completedCyclotomicComparison =
      Functor.isoWhiskerRight cyclotomicComparison taylorCompletionFunctor ≪≫
        TaylorNatural.completedComparison ≪≫ restrictedCochainsIso := by
  rfl

variable {G : GlobalPrism C₀} {X : Scheme.{0}}
variable (f : X ⟶ Spec (CommRingCat.of (C₀ ⧸ G.I))) (N : Normalization G)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). For X smooth over A₀ = ℤ the ring of
functions of an affine étale X-scheme is smooth over ℤ. -/
theorem affineEtale_smooth [Smooth f] (hG : G.I = Ideal.span {PowerSeries.X})
    (U : X.AffineEtaleᵒᵖ) : Affine.smoothRings
      (((Scheme.AffineEtale.Spec X).op ⋙ (Scheme.Etale.forget X).op ⋙ (Over.forget X).op ⋙
        Scheme.Γ).obj U) := by
  sorry

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The functor taking an affine étale
X-scheme to its ring of functions, a smooth ℤ-algebra. -/
@[expose] def affineRings [Smooth f] (hG : G.I = Ideal.span {PowerSeries.X}) :
    X.AffineEtaleᵒᵖ ⥤ SmoothZ :=
  ObjectProperty.lift _ ((Scheme.AffineEtale.Spec X).op ⋙ (Scheme.Etale.forget X).op ⋙
    (Over.forget X).op ⋙ Scheme.Γ) (affineEtale_smooth f hG)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180. The functor U ↦ C_A(U) = LΛ_I C_A^fac(U) on affine
étale X-schemes. -/
@[expose] def affineCompletedSections : X.AffineEtaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} C₀) :=
  (Scheme.AffineEtale.Spec X).op ⋙ factorialSections f N ⋙
    completionFunctor G.I G.locallyPrincipal.fg

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The element 1 in degree zero of the q-de
Rham cochains. -/
@[expose] def cochainOne (A : SmoothZ) : ModuleCat.of Sh Sh ⟶ (Affine.cochains.obj A).X 0 :=
  ModuleCat.ofHom (Y := (Affine.cochains.obj A).X 0)
    (LinearMap.toSpanSingleton Sh (Affine.normalizedTerm (Affine.common A) 0)
      ⟨1, Submodule.mem_top⟩)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The element 1 is a cocycle. -/
theorem cochainOne_d (A : SmoothZ) : cochainOne A ≫ (Affine.cochains.obj A).d 0 1 = 0 := by
  sorry

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The unit of qΩ_R in the derived
category. -/
@[expose] def taylorUnit (A : SmoothZ) :
    (DerivedCategory.singleFunctor (ModuleCat.{0} Sh) 0).obj (ModuleCat.of Sh Sh) ⟶
      taylorCohomology.obj A :=
  degreeZeroClass (cochainOne A) (cochainOne_d A)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The identification of the two models of
ℤ⟦q−1⟧ as a map of modules. -/
@[expose] def coordinateUnitMap : ModuleCat.of C₀ C₀ ⟶
    (ModuleCat.restrictScalars.{0} Scholze.periodTaylorEquiv.symm.toRingHom).obj
      (ModuleCat.of Sh Sh) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{0}
      Scholze.periodTaylorEquiv.symm.toRingHom).obj (ModuleCat.of Sh Sh))
    { toFun := Scholze.periodTaylorEquiv.symm
      map_add' := map_add Scholze.periodTaylorEquiv.symm
      map_smul' := map_mul Scholze.periodTaylorEquiv.symm }

/-- Paper: Complete Corollary II.3.3.3.3, p. 180, Equation (II.3.3.3.5). On the cyclotomic base
there is an equivalence C_A(U) ≃ qΩ_(Γ(U)), natural in the affine étale X-scheme U and compatible
with the units. For X = Spec(R) and U = X this is C_A(Spec(R)) ≃ qΩ_R. -/
theorem cyclotomicSections_exists [Smooth f] (hG : IsCyclotomicBase G N) :
    ∃ β : affineCompletedSections f N ≅
        affineRings f hG.ideal_eq ⋙ taylorCohomology ⋙ restrictCoordinate,
      ∀ U : X.AffineEtaleᵒᵖ,
        factorialUnit f N ((Scheme.AffineEtale.Spec X).op.obj U) ≫
            (completionUnit G.I G.locallyPrincipal.fg).app _ ≫ β.hom.app U =
          (DerivedCategory.singleFunctor (ModuleCat.{0} C₀) 0).map coordinateUnitMap ≫
            ((ModuleCat.restrictScalars.{0}
              Scholze.periodTaylorEquiv.symm.toRingHom).mapDerivedCategorySingleFunctor 0).inv.app
                (ModuleCat.of Sh Sh) ≫
              restrictCoordinate.map (taylorUnit ((affineRings f hG.ideal_eq).obj U)) := by
  sorry

/-- Paper: Complete Corollary II.3.3.3.3, p. 180, Equation (II.3.3.3.5). A chosen natural
equivalence C_A(U) ≃ qΩ_(Γ(U)). -/
def cyclotomicSections [Smooth f] (hG : IsCyclotomicBase G N) :
    affineCompletedSections f N ≅
      affineRings f hG.ideal_eq ⋙ taylorCohomology ⋙ restrictCoordinate :=
  (cyclotomicSections_exists f N hG).choose

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of
`cyclotomicSections`. -/
theorem cyclotomicSections_def [Smooth f] (hG : IsCyclotomicBase G N) :
    cyclotomicSections f N hG = (cyclotomicSections_exists f N hG).choose := by
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180, Equation (II.3.3.3.5). On a smooth affine chart
with étale framing g the cohomology C_A(Spec(R)) is computed by the framed complex q-Ω_(R,g), the
last member of the chain. The framing is given on a smooth lift of R over ℤ[q], with the
identification of its fibre at q = 1. -/
def framedSections [Smooth f] (hG : IsCyclotomicBase G N) (U : X.AffineEtaleᵒᵖ)
    {m k : ℕ} {R : CommAlgCat.{0} S} (F : FramedPresentation m k R)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* ((affineRings f hG.ideal_eq).obj U).obj) :
    (affineCompletedSections f N).obj U ≅ restrictCoordinate.obj
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q).obj
        ((ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)).obj F.L)) :=
  (cyclotomicSections f N hG).app U ≪≫
    restrictCoordinate.mapIso (Affine.framedEquiv F _ φ).symm

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The definition of `framedSections`. -/
theorem framedSections_def [Smooth f] (hG : IsCyclotomicBase G N) (U : X.AffineEtaleᵒᵖ)
  {m k : ℕ} {R : CommAlgCat.{0} S} (F : FramedPresentation m k R)
  (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* ((affineRings f hG.ideal_eq).obj U).obj) :
    framedSections f N hG U F φ = (cyclotomicSections f N hG).app U ≪≫
      restrictCoordinate.mapIso (Affine.framedEquiv F _ φ).symm := by
  rfl

section PolynomialBridge

variable {N}

local notation "R[" hG "]" =>
  EtaleChart.forgetGenerators f ⋙ chartModel X ⋙ affineRings f (IsCyclotomicBase.ideal_eq hG)

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The label set of a chart of X, regarded as
a generating set of the polynomial ring of the corresponding smooth ℤ-algebra, generates it. -/
theorem labelsGenerate [Smooth f] (hG : IsCyclotomicBase G N) (C : EtaleChart f) :
    C.V ∈ Affine.generatingSets ((R[hG]).obj C).obj := by
  sorry

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The generating set of the smooth ℤ-algebra
of a labelled chart given by its labels. -/
@[expose] def VZ [Smooth f] (hG : IsCyclotomicBase G N) (C : EtaleChart f) :
    Affine.generatingSets ((R[hG]).obj C).obj :=
  ⟨_, labelsGenerate f hG C⟩

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). The value of `VZ`. -/
theorem VZ_val [Smooth f] (hG : IsCyclotomicBase G N) (C : EtaleChart f) :
    (VZ f hG C).val = C.V := by
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (helper). Equal ring maps induce the same map of
stages, whatever the proofs that they respect the generating sets. -/
theorem stageCongr {U V : Affine.smoothRings.FullSubcategory} {g k : U ⟶ V}
    {W : Affine.generatingSets U.obj} {Z : Affine.generatingSets V.obj}
    {h : ∀ x ∈ W.val, g.hom.hom x ∈ Z.val} {l : ∀ x ∈ W.val, k.hom.hom x ∈ Z.val}
    (e : g = k) :
    Hab.stageMap adamsData g W Z h = Hab.stageMap adamsData k W Z l := by
  subst e
  rfl

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The diagram C ↦ C_(H_A,V)(Γ(U)) over the
polynomial base ℤ[q], before any completion: the Čech nerve of the h-factorial completions of the
prime-power Adams algebras of the smooth ℤ-algebra Γ(U) with the generating set V. -/
@[expose] def polynomialStages [Smooth f] (hG : IsCyclotomicBase G N) :
    EtaleChart f ⥤ SimplexCategory ⥤ CommAlgCat.{0} Habiro where
  obj C := Hab.cech adamsData (Affine.stage ((R[hG]).obj C) (VZ f hG C))
  map {C D} g := Hab.stageMap adamsData ((R[hG]).map g) (VZ f hG C) (VZ f hG D)
    (EtaleChart.Hom.members g)
  map_id C := (stageCongr ((R[hG]).map_id C)).trans (Hab.stageMap_id _ _)
  map_comp {C D E} g k := (stageCongr ((R[hG]).map_comp g k)).trans
    (Hab.stageMap_comp _ _ _ _ _ _ _ _).symm

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The complexes of ℋ-modules of the diagram
`polynomialStages`, with the alternating sum of cofaces. -/
@[expose] def polynomialCharts [Smooth f] (hG : IsCyclotomicBase G N) :
    CochainComplex (EtaleChart f ⥤ ModuleCat.{0} Habiro) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    ((polynomialStages f hG).flip ⋙ (Functor.whiskeringRight _ _ _).obj (modules Habiro))

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (setup). The Taylor completion of the derived limit
of the polynomial diagram over all labelled affine étale charts of X: the middle term of
(II.3.3.3.5), built before any change of base to ℤ⟦h⟧. -/
@[expose] def polynomialSections [Smooth f] (hG : IsCyclotomicBase G N) :
    X.AffineEtaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  (Scheme.AffineEtale.Spec X).op ⋙
    derivedRan (EtaleChart.forgetGenerators f ⋙ chartOpen X) (polynomialCharts f hG) ⋙
    taylorCompletionFunctor

/-- Paper: Complete Corollary II.3.3.3.3, p. 180, Equation (II.3.3.3.5). The two arrows which bridge
the polynomial diagram over ℤ[q] and the completed sections over ℤ⟦h⟧. First, the Taylor
completion of C_(H_A)(Γ(U)) ≃ C_ℋ(Γ(U)) over all affine étale U agrees with the Taylor completion
of the derived limit of the polynomial charts. Second, this limit is the restriction of scalars of
C_A(U) = LΛ_I C_A^fac(U) along ℋ → ℤ⟦h⟧, with the identification of the Taylor completion. -/
theorem polynomialBridge [Smooth f] (hG : IsCyclotomicBase G N) :
    Nonempty ((affineRings f hG.ideal_eq ⋙ habiroCohomology ⋙ taylorCompletionFunctor) ≅
      polynomialSections f hG) ∧
    Nonempty (polynomialSections f hG ≅
      affineCompletedSections f N ⋙
        (ModuleCat.restrictScalars.{0} Scholze.periodTaylorEquiv.toRingHom).mapDerivedCategory ⋙
          restrictTaylor) := by
  sorry

end PolynomialBridge

end CyclotomicChain

section Witnesses

open ADII ADII.Hab

local notation "S" => Polynomial ℤ
local notation "C₀" => PowerSeries ℤ
local notation "LZ" => LaurentPolynomial ℤ

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (non-vacuity). The multiplicative group over A₀ =
ℤ. -/
@[expose] def torusMap {G : GlobalPrism C₀} (e : (C₀ ⧸ G.I) ≃+* ℤ) :
    Spec (CommRingCat.of LZ) ⟶ Spec (CommRingCat.of (C₀ ⧸ G.I)) :=
  Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : ℤ →+* LZ).comp e.toRingHom))

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (non-vacuity). The hypotheses on the base and on
the smooth scheme hold together for the multiplicative group over the cyclotomic base, and C_A of it
is nonzero. -/
theorem cyclotomicTorus_witness :
    ∃ (G : GlobalPrism C₀) (N : Normalization G) (e : (C₀ ⧸ G.I) ≃+* ℤ),
      IsCyclotomicBase G N ∧ G.IsICrystalline ∧ Smooth (torusMap e) ∧
        ¬ IsZero ((completionFunctor G.I G.locallyPrincipal.fg).obj
          ((factorialSections (torusMap e) N).obj (wholeSpace _))) := by
  obtain ⟨G, N, e, hI, -, hc, hd, hs, ⟨m⟩, -, -⟩ := integral_torus_fibre
  have hs' : Smooth (torusMap e) := hs
  refine ⟨G, N, e, ⟨hI, fun p => (hd p).1, fun p => (hd p).2⟩, hc, hs', fun hz => ?_⟩
  obtain ⟨i, -⟩ := factorialSections_completion (torusMap e) N hc
  have h₁ : IsZero (PrismaticOpen.RGamma (torusMap e) N) := hz.of_iso i.symm
  have hadd : (derivedReduction G).Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
      (Ideal.Quotient.mk G.I)).additive
  have h₂ := (DerivedCategory.homologyFunctor _ 1).map_isZero
    ((derivedReduction G).map_isZero h₁)
  have h₃ := ModuleCat.subsingleton_of_isZero h₂
  have h₄ := m.symm.injective (h₃.elim (m.symm (1, 0)) (m.symm (0, 0)))
  exact one_ne_zero (congrArg Prod.fst h₄)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (non-vacuity). For the multiplicative group over the
cyclotomic base there are a chart, a nonzero test prism and elements s_v as above, and the prismatic
cohomology is nonzero at every prime. -/
theorem prismTest_witness (G : GlobalPrism C₀) (N : Normalization G) (e : (C₀ ⧸ G.I) ≃+* ℤ)
    (hG : IsCyclotomicBase G N) (p : Nat.Primes) :
    (∃ (C : EtaleChart (torusMap e)) (T : PrismTest (torusMap e) N p) (_ : RootMarks C T),
      Nontrivial T.ring) ∧
      ¬ IsZero ((prismaticSections (torusMap e) N p).obj (wholeSpace _)) := by
  sorry

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (non-vacuity). The hypotheses of the framed
comparison hold together on the affine line, with a coordinate whose q-derivative is nonzero. -/
theorem framedSections_witness :
    ∃ (G : GlobalPrism C₀) (N : Normalization G) (hG : IsCyclotomicBase G N) (X : Scheme.{0})
      (f : X ⟶ Spec (CommRingCat.of (C₀ ⧸ G.I))) (_ : Smooth f) (U : X.AffineEtaleᵒᵖ) (m k : ℕ)
      (R : CommAlgCat.{0} S) (F : FramedPresentation m k R)
      (_ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* ((affineRings f hG.ideal_eq).obj U).obj)
      (i : Fin m), F.partialOp i (F.t i) ≠ 0 := by
  obtain ⟨G, N, e, hG, -, -, -⟩ := cyclotomicTorus_witness
  obtain ⟨A, φ, hd, -, -⟩ := Affine.framed_line_witness
  let f : Spec A.obj ⟶ Spec (CommRingCat.of (C₀ ⧸ G.I)) :=
    Spec.map (CommRingCat.ofHom ((algebraMap ℤ A.obj).comp e.toRingHom))
  have hf : Smooth f := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    apply (RingHom.Smooth.of_bijective e.bijective).comp
    exact (RingHom.smooth_algebraMap).mpr A.property
  have hid : Etale (𝟙 (Spec A.obj)) := inferInstance
  exact ⟨G, N, hG, Spec A.obj, f, hf, op (Scheme.AffineEtale.mk (𝟙 (Spec A.obj))), 1, _,
    CommAlgCat.of S (MvPolynomial (Fin 1) S),
    Translation.frame, φ.trans (Scheme.ΓSpecIso A.obj).commRingCatIsoToRingEquiv.symm, 0, hd⟩

/-- Paper: Complete Corollary II.3.3.3.3, p. 180 (non-vacuity). The new prime-power Adams envelope
is not a trivial stand-in. On the line, with the identity presentation, the image of the coordinate
generator in the degree zero envelope is not a scalar from ℋ, and the cohomology C_(H_A)(R) is
nonzero. -/
theorem adamsWitness :
    ∃ (R : Affine.smoothRings.FullSubcategory) (a : R.obj ≃+* Polynomial ℤ)
      (V : Affine.generatingSets R.obj) (i : Fin V.val.card),
      a (V.val.equivFin.symm i).val = Polynomial.X ∧
      let U := (Affine.stage R V).blocks 0
      let t := toAdamsEnvelope U
        (algebraMap (MvPolynomial (Fin (1 * V.val.card)) (Polynomial ℤ)) (adamsFractions U)
          (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))))
      (∀ s : Habiro, algebraMap Habiro (adamsEnvelope U) s ≠ t) ∧
      ¬ IsZero (cyclotomicCohomology.obj R) := by
  sorry

end Witnesses

end Masullo.ADIV.CompletedSupplements
