module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Masullo.PartIV.Chapter2.HigherDirectImages_Imports

/-! Complete IV.2.5.3, pp. 425–428. The structure complex, two ranks and the
shtuka on the higher direct image. We keep the geometric comparison as data. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

open AlgebraicGeometry Opposite Limits Masullo.ADII.Scholze Masullo.ADII.Higher

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)

attribute [local instance] HasExt.standard

/-- Paper: Complete (IV.2.5.3.1), p. 425. Small functorial model of GΩ_X,
with the site identification given by DeformedDeRhamAlgebraModel.underlying. -/
@[expose] def structureComplex (C : DeformedDeRhamAlgebraModel G) (X : Sm) :
    DerivedCategory (ModuleCat.{0} S) :=
  (C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q).obj (op X)

/-- Paper: Complete (IV.2.5.3.1), p. 425. Cohomology pullback on the same
global model. -/
@[expose] def structurePullback (C : DeformedDeRhamAlgebraModel G)
    {X Y : Sm} (f : X ⟶ Y) (a : ℤ) :
    coh (A := S) (structureComplex G C Y) a →ₗ[S] coh (A := S) (structureComplex G C X) a :=
  ((C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{0} S) a).map f.op).hom

/-- Paper: Complete Theorem IV.2.5.3.1, p. 427. Geometric generic fibre for
the finite étale coefficient systems.
Deviation: Uses the accepted stand-in `GeometricEtale` (`Masullo.PartIV.Shtukas.GeometricEtale`, Ruling C) axiomatizing geometric étale cohomology `H^i_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p)` and its comparison isomorphisms rather than constructing étale cohomology natively. -/
@[expose] def geometricFibre (X : Sm) : Scheme :=
  pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom
    (algebraMap (𝓞 H) (AlgebraicClosure H))).op)

/-- Paper: Complete Theorem IV.2.5.3.1, p. 427. An integral model of geometric
pro-étale cohomology for proper X. Derived reductions compute the geometric
étale groups with the corresponding finite constant coefficients. -/
structure GeometricEtale (X : Sm) (v : HeightOneSpectrum (𝓞 F)) where
  E : CochainComplex (ModuleCat.{0} (v.adicCompletionIntegers F)) ℤ
  complete : IsDerivedElemComplete (canonicalLocalUniformizer v) E
  finite (i : ℕ) : Module.Finite (v.adicCompletionIntegers F) (E.homology (i : ℤ))
  reduction (n i : ℕ) :
    let O := v.adicCompletionIntegers F
    let A := O ⧸ Ideal.span {canonicalLocalUniformizer v ^ (n+1)}
    let V := (constantSheaf (geometricFibre X).smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} A))
    ((derivedElemStage (canonicalLocalUniformizer v) E n).homology (i : ℤ)) ≃+ Sheaf.H V i

/-- Paper: Complete (IV.2.5.3.8), p. 427. Geometric Betti number with
L-coefficients.
Deviation: Uses the accepted stand-in `GeometricEtale` (`Masullo.PartIV.Shtukas.GeometricEtale`, Ruling C) axiomatizing geometric étale cohomology `H^i_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p)` and its comparison isomorphisms rather than constructing étale cohomology natively. -/
@[expose] def geometricBetti {X : Sm} {v : HeightOneSpectrum (𝓞 F)}
    (B : GeometricEtale X v) (i : ℕ) : ℕ :=
  Module.finrank (v.adicCompletion F)
    (PullbackModule (v.adicCompletionIntegers F).subtype (B.E.homology (i : ℤ)))

/-- Paper: Complete III.4.4.3.3 as used in IV.2.5.3, p. 427. Input of the
geometric comparison. Use one Laurent resolution for all degrees.
Its termwise Frobenius induces the given geometric action. -/
structure GeometricComparison (X : Sm) (x : PlaceIndex F H)
    (K : DerivedCategory (ModuleCat.{0} S)) (L : PrismaticComparison G X x K) where
  A : WittPeriod G x
  etale : GeometricEtale X x.v
  operator :
    let J := (ModuleCat.restrictScalars A.coeff).mapDerivedCategory.obj
      (geometricLaurent G x A K)
    J ⟶ J
  fixed : IsFixedFibre (DerivedCategory.Q.obj etale.E)
    ((ModuleCat.restrictScalars A.coeff).mapDerivedCategory.obj (geometricLaurent G x A K)) operator
  action (a : ℤ) :
    let J := coh (A := A.W) (geometricLaurent G x A K) a
    J →ₛₗ[A.varphi.toRingHom] J
  acts (a : ℤ) :
    let e := ((ModuleCat.restrictScalars A.coeff).mapDerivedCategoryHomologyIso a).app
      (geometricLaurent G x A K)
    let f := (DerivedCategory.homologyFunctor (ModuleCat.{0} (x.v.adicCompletionIntegers F)) a).map
      operator
    ∀ z, (e.inv ≫ f ≫ e.hom).hom z = action a z
  realization : LaurentResolution G x A K L
  induced (a : ℤ) :
    let u := (DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a).map realization.compare.hom
    ∀ z, u (action a z) =
      cohomologyUnit A.varphi.toRingHom realization.action.derived a (u z)

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. Extend local classes by
the normalized map on the very same prisms used for the geometric action. -/
@[expose] def GeometricComparison.extend {X : Sm} {x : PlaceIndex F H}
    {K : DerivedCategory (ModuleCat.{0} S)} {L : PrismaticComparison G X x K}
    (T : GeometricComparison G X x K L) (a : ℤ) :
    coh (A := D[x]) (localCompletion (g := g) x K) a →ₛₗ[T.A.inc.comp T.A.u]
      coh (A := T.A.W) (geometricLaurent G x T.A K) a :=
  let f := T.A.inc.comp T.A.u
  cohomologyUnit f ((bc f).map (L.compare.hom ≫ L.total.hom) ≫
    T.realization.scalar.derived ≫ T.realization.compare.inv) a

/-- Paper: Complete Example IV.2.5.4.5, p. 430. Realize the specified
derived arrow to normalized prism cochains by a multiplicative map on a
common model. The quasi-isomorphism on the source allows a resolution of
the given chain algebra. The singleton equation fixes the underlying map. -/
structure CupComparison {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (C : ChainAlgebra (CommRingCat.of A)) (R : SimplexCategory ⥤ CommAlgCat.{0} B)
    (k : (bc f).obj (DerivedCategory.Q.obj (C.level (FintypeCat.of (Fin 1)))) ⟶
      DerivedCategory.Q.obj (prismCochains R)) where
  common : ChainAlgebra (CommRingCat.of A)
  left : common ⟶ C
  qi : RelativeAlgebra.weakEquivalences A left
  right (I : FintypeCat.{0}) : common.level I ⟶
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((RelativeAlgebra.functor B).obj R).level I)
  rename {I J : FintypeCat.{0}} (u : I ↪ J) :
    common.rename u ≫ right J = right I ≫
      ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((RelativeAlgebra.functor B).obj R).rename u)
  unit : (right (FintypeCat.of (Fin 0))).f 0 common.unit = ((RelativeAlgebra.functor B).obj R).unit
  cup (I J : FintypeCat.{0}) (p q : ℤ) (z : (common.level I).X p) (w : (common.level J).X q) :
    (right (FintypeCat.of (I ⊕ J))).f (p+q) (common.mul I J p q z w) =
      ((RelativeAlgebra.functor B).obj R).mul I J p q ((right I).f p z) ((right J).f q w)
  realizes :
    let i := FintypeCat.of (Fin 1)
    let r := ModuleCat.restrictScalars.{0} f
    let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
      f).adjunction
    DerivedCategory.Q.map (left.app i) ≫ adj.homEquiv _ _ k ≫
      r.mapDerivedCategoryFactors.hom.app _ =
        DerivedCategory.Q.map (right i ≫ (r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((RelativeAlgebra.κ B).app R))

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. The Part III comparisons
for the structure sheaf, with naturality at all smooth proper objects. -/
structure StructureComparisons (C : DeformedDeRhamAlgebraModel G) where
  prism (X : Sm) (h : IsProper X.obj.hom) (x : PlaceIndex F H) :
    PrismaticComparison G X x (structureComplex G C X)
  period (X : Sm) (h : IsProper X.obj.hom) (x : PlaceIndex F H) :
    GeometricComparison G X x (structureComplex G C X) (prism X h x)
  comparisonCup (X : Sm) (h : IsProper X.obj.hom) (x : PlaceIndex F H) :
    let L := prism X h x
    CupComparison (localDiscMap x.w) (C.G.obj (op X)) L.resolution.rings
      (toLocalCompletion (g := g) x (structureComplex G C X) ≫ L.compare.hom ≫ L.total.hom)
  frobeniusCup (X : Sm) (h : IsProper X.obj.hom) (x : PlaceIndex F H) :
    let L := prism X h x
    let R := L.resolution.rings
    CupComparison φ[x] ((RelativeAlgebra.functor D[x]).obj R) R
      ((bc φ[x]).map (DerivedCategory.Q.map ((RelativeAlgebra.κ D[x]).app R)) ≫
        L.chainAction.derived)
  natural {X Y : Sm} (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom) (f : X ⟶ Y)
      (x : PlaceIndex F H) (a : ℤ) :
    let W (Z : Sm) := localCompletion (g := g) x (structureComplex G C Z)
    ∃ u : coh (A := D[x]) (W Y) a →ₗ[D[x]] coh (A := D[x]) (W X) a,
      u.comp (localScalarMap (g := g) x (structureComplex G C Y) a) =
        (localScalarMap (g := g) x (structureComplex G C X) a).comp
          (PullbackModule.map (localDiscMap x.w) (structurePullback G C f a)) ∧
      ∀ m, u (cohomologyUnit φ[x] ((prism Y k x).linear G) a m) =
        cohomologyUnit φ[x] ((prism X h x).linear G) a (u m)

section Comparisons

open DirectImage

section PrimeComparison

/-- Paper: Complete IV.2.5.3.1, p. 427. Finiteness on the algebraic geometric
fibre for the single coefficient group ℤ/p in degree i. -/
private theorem proper_mod_p_finite (X : Sm) (h : IsProper X.obj.hom)
    (i p : ℕ) [Fact p.Prime] :
    Finite (Sheaf.H ((constantSheaf (geometricFibre X).smallEtaleTopology
      AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod p)))) i) := by sorry

/-- Paper: Complete IV.2.5.3.1, p. 427, after (IV.2.5.3.9). The formal
functions step for the completed forms. Compare their rank with that of
algebraic de Rham cohomology extended to the completed coefficient ring. -/
private theorem proper_forms_rank (X : Sm) (h : IsProper X.obj.hom)
    (x : PlaceIndex F H) (i : ℕ) :
    let V := x.w.adicCompletionIntegers H
    Module.finrank (ULift.{1} V)
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} V)) (i : ℤ)).obj
        (Eta.formsSections (g := g) x X)) =
      Module.finrank V (V ⊗[𝓞 H] (@relDeRhamCoh (𝓞 H) _ X.obj.left X.obj.hom X.property i)) := by
  sorry

/-- Paper: Complete IV.2.5.3.1, p. 427. The rational dimension comparison
for the algebraic de Rham group and the ordinary p-adic limit on the
geometric fibre. The argument via BMS1 Theorem 1.8(ii),(iv) also requires
identifying these groups after base change to the completed algebraic closure. -/
private theorem proper_rational_rank (X : Sm) (h : IsProper X.obj.hom)
    (i p : ℕ) [Fact p.Prime]
    (hf : Module.Finite ℤ_[p] (Prime.integral (geometricFibre X).smallEtaleTopology i p)) :
    Module.finrank H (H ⊗[𝓞 H] (@relDeRhamCoh (𝓞 H) _ X.obj.left X.obj.hom X.property i)) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]]
        (Prime.integral (geometricFibre X).smallEtaleTopology i p)) := by
  sorry

end PrimeComparison

/-- Paper: Complete IV.2.5.3.1, p. 427. Prime-power form of the numerical
proper comparison. For completed forms the rank over the coefficient DVR
is the growth rate of the orders of the geometric étale groups. This step
uses formal functions and comparison after passage to the completed
algebraic closure. -/
private theorem proper_prime_growth (X : Sm) (h : IsProper X.obj.hom)
    (x : PlaceIndex F H) (i : ℕ) :
    let V := x.w.adicCompletionIntegers H
    Prime.Growth (geometricFibre X) (residueChar x.v) i (Module.finrank (ULift.{1} V)
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} V)) (i : ℤ)).obj
        (Eta.formsSections (g := g) x X))) := by
  intro V
  let p := residueChar x.v
  have : Fact p.Prime := ⟨residueChar_prime x.v⟩
  let J := (geometricFibre X).smallEtaleTopology
  let M := @relDeRhamCoh (𝓞 H) _ X.obj.left X.obj.hom X.property i
  have hf := proper_mod_p_finite X h i p
  have hr := proper_rational_rank X h i p (Prime.integral_finite J i p hf)
  rw [(TensorProduct.isBaseChange (𝓞 H) M H).finrank_eq,
    (TensorProduct.isBaseChange ℤ_[p] (Prime.integral J i p) ℚ_[p]).finrank_eq] at hr
  rw [proper_forms_rank (g := g) X h x i, (TensorProduct.isBaseChange (𝓞 H) M V).finrank_eq, hr]
  exact Prime.growth_of_finite J i p hf

private theorem geometric_comparison {X : Sm} (h : IsProper X.obj.hom) (x : PlaceIndex F H)
    {K : DerivedCategory (ModuleCat.{0} S)} (L : PrismaticComparison G X x K) :
    Nonempty (GeometricComparison G X x K L) := by
  obtain ⟨A, _⟩ := fixedRank_witness G x
  obtain ⟨T, hT⟩ := Laurent.realization A h L
  obtain ⟨q, Φ, m, hq, fixed, acts, induced⟩ := Complete.fixed_model G x A K L T
  obtain ⟨hc, hf, stage⟩ := Complete.integral_fibre G x A K L T q
  change Laurent.FiniteComparison A (geometricFibre X) T.rings T.action.chain at hT
  let red (n i : ℕ) := (stage n i).some.trans (hT q hq n i).some
  let B : GeometricEtale X x.v :=
    { E := CochainComplex.mappingCocone (q - 𝟙 _)
      complete := hc
      finite := fun i => by
        have := Prime.residue_finite x.v (geometricFibre X) i _
          (proper_prime_growth (g := g) X h x i)
        exact hf i (Finite.of_injective (red 0 i) (red 0 i).injective)
      reduction := red }
  exact ⟨⟨A, B, Φ, fixed, m, acts, T, induced⟩⟩

private theorem cup_of_roof {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    {C : ChainAlgebra (CommRingCat.of A)} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
    {k : (bc f).obj (DerivedCategory.Q.obj (C.level (FintypeCat.of (Fin 1)))) ⟶
      DerivedCategory.Q.obj (prismCochains Y)} (w : Nonempty (Cup.Roof f C Y k)) :
    Nonempty (CupComparison f C Y k) := by
  obtain ⟨⟨W, E, l, hl, t, h⟩⟩ := w
  obtain ⟨D⟩ := Cup.change_exists W
  refine ⟨⟨E, l, hl, fun I => t.app I ≫ D.right I, ?_, ?_, ?_, ?_⟩⟩
  · intro I J u
    rw [← Category.assoc, t.natural, Category.assoc, D.rename, Category.assoc]
  · exact (congrArg ((D.right (FintypeCat.of (Fin 0))).f 0) t.unit).trans D.unit
  · intro I J p q z w
    exact (congrArg ((D.right (FintypeCat.of (I ⊕ J))).f (p+q)) (t.mul I J p q z w)).trans
      (D.cup _ _ _ _ _ _)
  · intro i r adj
    rw [Category.assoc, ← D.square]
    exact h

end Comparisons

/-- Paper: Complete IV.2.5.3, p. 425. The comparisons recalled from Part III
can be chosen simultaneously on the structure complex. -/
theorem structureComparisons_exist : ∃ C, Nonempty (StructureComparisons G C) := by
  obtain ⟨C, L, roof, nat⟩ := DirectImage.Descent.comparisons G
  refine ⟨C, ⟨⟨L, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun X h x => (geometric_comparison G h x (L X h x)).some
  · exact fun X h x => (cup_of_roof (roof X h x)).some
  · exact fun X h x => (cup_of_roof (DirectImage.Cup.frobenius G (L X h x))).some
  · exact fun h k f x a => nat h k f x a

section PullbackLinearAlgebra

private def pullbackBasis {A B M : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] {n : ℕ} (f : A →+* B) (b : Module.Basis (Fin n) A M) :
    Module.Basis (Fin n) B (PullbackModule f M) :=
  Module.Basis.ofEquivFun ((PullbackModule.mapEquiv f b.equivFun).trans (PullbackModule.piEquiv f n))

private theorem pullbackBasis_apply {A B M : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] {n : ℕ} (f : A →+* B) (b : Module.Basis (Fin n) A M)
    (j : Fin n) : pullbackBasis f b j = PullbackModule.tmul f 1 (b j) := by
  simp only [pullbackBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, PullbackModule.piEquiv_symm_single, PullbackModule.mapEquiv_symm_tmul]
  congr 1
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  rw [Module.Basis.equivFun_self]
  simp only [Pi.single_apply, eq_comm (a := k)]

private theorem pullback_toMatrix {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {n : ℕ} (f : A →+* B) (b : Module.Basis (Fin n) A M) (c : Module.Basis (Fin n) A N)
    (m : M →ₗ[A] N) :
    LinearMap.toMatrix (pullbackBasis f b) (pullbackBasis f c) (PullbackModule.map f m) =
      (LinearMap.toMatrix b c m).map f := by
  ext j k
  rw [LinearMap.toMatrix_apply, pullbackBasis_apply]
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply, PullbackModule.map_tmul,
    pullbackBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul, one_mul, Module.Basis.equivFun_apply]

private theorem pullback_ext₂ {A B C M N : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {f : A →+* B} {g : B →+* C}
    {l r : PullbackModule g (PullbackModule f M) →ₗ[C] N}
    (h : ∀ z, l (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 z)) =
      r (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 z))) : l = r := by
  have hp : l.comp (PullbackModule.toBase g (PullbackModule f M)) =
      r.comp (PullbackModule.toBase g (PullbackModule f M)) := by
    apply PullbackModule.semilinear_ext
    intro z
    simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using h z
  apply PullbackModule.semilinear_ext
  intro z
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun hp z

end PullbackLinearAlgebra

section PunctureInjectivity

private theorem punctureMap_injective (x : PlaceIndex F H) (j : ℕ) :
    Function.Injective (punctureMap G x j) := by
  let D := LocalDisc F H x.w (𝓞 F)
  let B := LocalDiscInv F H x.v x.w (𝓞 F)
  let C := DivisionDisc G x.v x.w (𝓞 F) (j + 1)
  let I := Ideal.span {divisionFactorInv G x.v x.w (𝓞 F) (j + 1)}
  let e : D[x] ≃+* D := RingEquiv.ofBijective (LocalDisc.fromBase F H x.w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H x.w).injective,
     PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H x.w).surjective⟩
  have : IsDomain D := e.symm.injective.isDomain e.symm
  have : IsNoetherianRing D := isNoetherianRing_of_ringEquiv _ e
  let t : D := e (PowerSeries.C π[x])
  have ht : t ≠ 0 := by
    intro hz
    exact (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible x.v)).ne_zero
      (PowerSeries.C_injective ((e.injective (hz.trans e.map_zero.symm)).trans
        PowerSeries.C.map_zero.symm))
  have := localDiscInv_isLocalization_any_uniformizer (canonicalLocalGround g x.liesOver) (𝓞 F)
    (canonicalLocalUniformizer x.v) (canonicalLocalUniformizer_irreducible x.v)
  have : IsLocalization.Away t B := this
  have : IsDomain B := IsLocalization.Away.isDomain B ht
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers t) B inferInstance
  have : IsDomain C := divisionDisc_isDomain G x.liesOver (j + 1)
  have := puncturedDivisionDisc_isFractionRing G x.liesOver (j + 1)
  have hI : I ≠ ⊤ := by
    intro he
    exact (divisionFactorDisc_irreducible G x.liesOver (j + 1)).not_isUnit
      ((Ideal.span_singleton_eq_top.mp he).map (algebraMap B C))
  have hDB : Function.Injective (algebraMap D B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hBC : Function.Injective (algebraMap B C) :=
    AdicCompletion.of_injective_iff.mpr (IsHausdorff.of_isDomain I hI)
  exact (IsFractionRing.injective C _).comp (hBC.comp (hDB.comp e.injective))

end PunctureInjectivity

section LocalRanks
variable {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
variable (X : (smoothBSchemes H).FullSubcategory) (i : ℕ) (x : PlaceIndex F H)

local notation "KX" => structureComplex G C X
local notation "Mi" => coh (A := S) KX (i : ℤ)
local notation "Ni" => PullbackModule (localDiscMap x.w) Mi

section CompletionBound

open CochainComplex

private theorem completion_lower_bound {R : Type 1} [CommRing R] (t : R)
    (K : CochainComplex (ModuleCat.{1} R) ℤ) [K.IsStrictlyGE 0] :
    (derivedElemCompletion t K).IsStrictlyGE (-1) := by
  have ht (n : ℕ) : (derivedElemStage t K n).IsStrictlyGE (-1) :=
    isStrictlyGE_mappingCone ((t ^ (n + 1)) • 𝟙 K) 0 0 (-1)
  have hp : (∏ᶜ derivedElemStage t K).IsStrictlyGE (-1) := by
    rw [isStrictlyGE_iff]
    intro a ha
    have hz (n : ℕ) : Subsingleton ((derivedElemStage t K n).X a) :=
      ModuleCat.isZero_iff_subsingleton.mp ((derivedElemStage t K n).isZero_of_isStrictlyGE (-1) a ha)
    let e := PreservesProduct.iso (HomologicalComplex.eval _ _ a) (derivedElemStage t K) ≪≫
      ModuleCat.piIsoPi _
    exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (∀ n : ℕ, (derivedElemStage t K n).X a)))) e
  let f := derivedElemOneMinusShift t K
  have := isStrictlyGE_mappingCone f (-1) (-1) (-2)
  exact (mappingCone f).isStrictlyGE_shift (-2) (-1) (-1) (by decide)

end CompletionBound

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The structure complex
is bounded below, even in the absence of any upper bound. -/
theorem structure_boundedBelow (hX : IsProper X.obj.hom) :
    ∃ b, (DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).IsGE KX b := by
  obtain ⟨I, _, _, _, ⟨e⟩⟩ := deformationSiteSheafComplex_spec G X (deformationStructureSheaf G X)
  have hsite := CochainComplex.isStrictlyGE_of_iso e.symm 0
  have hd : (deformedDeRham G X).IsGE (-1) := by
    rw [deformedDeRham_def, deformedDeRhamComplex_def]
    have := completion_lower_bound (ULift.up.{1} (PowerSeries.X : S))
      (deformationSiteSheafComplex G X (deformationStructureSheaf G X))
    infer_instance
  let K := (C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S)).obj (op X)
  let L := ((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hl : (DerivedCategory.Q.obj L).IsGE (-1) :=
    DerivedCategory.TStructure.t.isGE_of_iso (C.underlying X).symm (-1)
  have := (DerivedCategory.isGE_Q_obj_iff L (-1)).mp hl
  have : (moduleCatLift S).Faithful :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} S ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := S)).toRingHom).Faithful)
  refine ⟨-1, (DerivedCategory.isGE_Q_obj_iff K (-1)).mpr ?_⟩
  rw [CochainComplex.isGE_iff]
  intro a ha
  exact (ShortComplex.exact_map_iff_of_faithful (K.sc a) (moduleCatLift S)).mp
    (CochainComplex.exactAt_of_isGE L (-1) a ha)

/-- Paper: Complete Theorem IV.2.5.3.1, (IV.2.5.3.2), p. 425. K_w is obtained by completion.
The map D ⊗ Mⁱ → Hⁱ(K_w) is the natural one. -/
theorem directImage_local (hX : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i) :
    Function.Bijective (localScalarMap (g := g) x KX i) :=
  localScalar_bijective (g := g) x KX i (structure_boundedBelow G X hX) hf i (Or.inr rfl)

section GeometricExtension

private theorem cohomologyUnit_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) (z : coh K a) :
    let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
    cohomologyUnit f m a z =
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map (adj.homEquiv K J m) ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J).hom z := by
  rw [cohomologyUnit_eq]
  rfl

private theorem cohomologyUnit_naturality {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {J J' : DerivedCategory (ModuleCat.{0} B)}
    (l : K ⟶ K') (m : (bc f).obj K' ⟶ J') (e : J ≅ J') (a : ℤ) (z : coh K a) :
    (DerivedCategory.homologyFunctor _ a).map e.hom
      (cohomologyUnit f ((bc f).map l ≫ m ≫ e.inv) a z) =
      cohomologyUnit f m a ((DerivedCategory.homologyFunctor _ a).map l z) := by
  let adj : bc f ⊣ (ModuleCat.restrictScalars f).mapDerivedCategory :=
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) a
  let U := ModuleCat.restrictScalars.{0} f
  let d := (U.mapDerivedCategoryHomologyIso a).hom
  have eq : H.map (adj.homEquiv K J ((bc f).map l ≫ m ≫ e.inv)) ≫ d.app J ≫
      U.map ((DerivedCategory.homologyFunctor _ a).map e.hom) =
      H.map l ≫ H.map (adj.homEquiv K' J' m) ≫ d.app J' := by
    rw [← Functor.comp_map, ← d.naturality, Functor.comp_map, ← Category.assoc,
      ← Functor.map_comp, ← adj.homEquiv_naturality_right, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, adj.homEquiv_naturality_left, Functor.map_comp, Category.assoc]
  erw [cohomologyUnit_apply, cohomologyUnit_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z

private theorem geometric_extension_eq (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (a : ℤ) (ha : a = (i : ℤ) - 1 ∨ a = i) :
    let T := P.period X h x
    linearizeCoh (T.extend G a) =
      (wittScalar_bijective G x T.A KX i (structure_boundedBelow G X h) hf a ha).choose.toLinearMap := by
  intro T
  let f := T.A.inc.comp T.A.u
  let l := LinearEquiv.ofBijective (localScalarMap (g := g) x KX a)
    (localScalar_bijective (g := g) x KX i (structure_boundedBelow G X h) hf a ha)
  let w := wittScalar_bijective G x T.A KX i (structure_boundedBelow G X h) hf a ha
  let d := PullbackModule.mapEquiv f l
  -- After local scalar extension it suffices to compare the two maps on global classes.
  suffices eq : (linearizeCoh (T.extend G a)).comp d.toLinearMap =
      w.choose.toLinearMap.comp d.toLinearMap from LinearMap.ext fun y => by
    obtain ⟨z, rfl⟩ := d.surjective y
    exact DFunLike.congr_fun eq z
  apply pullback_ext₂
  intro m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, d, PullbackModule.mapEquiv_tmul,
    l, LinearEquiv.ofBijective_apply]
  refine Eq.trans ?_ (w.choose_spec m).symm
  erw [linearizeCoh_one]
  let E := (DerivedCategory.homologyFunctor _ a).mapIso T.realization.compare
  apply E.toLinearEquiv.injective
  exact (cohomologyUnit_naturality (T.A.inc.comp T.A.u) _ _ T.realization.compare a _).trans
    (T.realization.fromGlobal a m).symm

end GeometricExtension

/-- Paper: Complete (IV.2.5.3.5), p. 426. The natural extension to the
geometric realization is invertible in both required degrees. -/
theorem directImage_geometric (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i)
    (a : ℤ) (ha : a = (i : ℤ) - 1 ∨ a = i) :
    Function.Bijective (linearizeCoh ((P.period X h x).extend G a)) := by
  rw [geometric_extension_eq G P X i x h hf a ha]
  exact LinearEquiv.bijective _

/-- Paper: Complete (IV.2.5.3.5), p. 426. Extension to the actual geometric
realization intertwines the two prescribed actions, in both required degrees. -/
theorem directImage_geometric_equivariant (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i)
    (a : ℤ) (ha : a = (i : ℤ) - 1 ∨ a = i) :
    let T := P.period X h x
    let f := T.A.inc.comp T.A.u
    let e := linearizeCoh (T.extend G a)
    let ψ := cohomologyUnit φ[x] ((P.prism X h x).linear G) a
    ∀ (r : T.A.W) (z : coh (A := D[x]) (localCompletion (g := g) x KX) a),
      T.action a (e (PullbackModule.tmul f r z)) =
        e (PullbackModule.tmul f (T.A.varphi r) (ψ z)) := by
  intro T f e ψ r z
  have eq : e = (wittScalar_bijective G x T.A KX i
      (structure_boundedBelow G X h) hf a ha).choose.toLinearMap :=
    geometric_extension_eq G P X i x h hf a ha
  rw [eq]
  exact wittScalar_equivariant G x T.A KX i (structure_boundedBelow G X h) hf a ha
    (P.prism X h x) (T.action a) ⟨T.realization, T.induced a⟩ r z

/-- Paper: Complete (IV.2.5.3.3), p. 425. Semilinear operator transported
from the local prismatic comparison to D ⊗ Mⁱ. -/
def directImagePsi (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) : Ni →ₛₗ[φ[x]] Ni :=
  let e := LinearEquiv.ofBijective (localScalarMap (g := g) x KX i)
    (directImage_local G X i x h hf)
  let ψ := cohomologyUnit φ[x] ((P.prism X h x).linear G) i
  e.symm.toLinearMap.comp (ψ.comp e.toLinearMap)

section FixedFibreRanks

private theorem finite_pullback {R T M : Type} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (f : R →+* T) :
    Module.Finite T (PullbackModule f M) := by
  let : Algebra R T := f.toAlgebra
  exact inferInstanceAs (Module.Finite T (T ⊗[R] M))

private theorem local_basis {M : Type} [AddCommGroup M] [Module S M] [Module.Finite S M]
    [Module.Projective S M] (w : HeightOneSpectrum (𝓞 H)) :
    Nonempty (Module.Basis (Fin (Module.finrank S M)) (PowerSeries (w.adicCompletionIntegers H))
      (PullbackModule (localDiscMap w) M)) := by
  let T := PowerSeries (w.adicCompletionIntegers H)
  let : Algebra S T := (localDiscMap w).toAlgebra
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).mpr
    (PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 H) (w.adicCompletionIntegers H)))
  have : Module.Free T (T ⊗[S] M) := Module.free_of_flat_of_isLocalRing
  have hj : IsBaseChange T (TensorProduct.mk S T M 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl T _) (fun _ => rfl)
  exact ⟨Module.finBasisOfFinrankEq T (T ⊗[S] M) hj.finrank_eq⟩

private theorem fixedFibre_exact {R : Type} [CommRing R]
    {E J : DerivedCategory (ModuleCat.{0} R)} {u : J ⟶ J} (h : IsFixedFibre E J u)
    (a : ℤ) (hs : Function.Surjective
      ((DerivedCategory.homologyFunctor _ (a-1)).map (u - 𝟙 J)).hom) :
    ∃ l : coh E a →ₗ[R] coh J a, Function.Injective l ∧
      ∀ z, ((DerivedCategory.homologyFunctor _ a).map u).hom z = z ↔ z ∈ LinearMap.range l := by
  obtain ⟨ι, δ, ht⟩ := h
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} R)
  have he : Epi ((H (a-1)).map (u - 𝟙 J)) := (ModuleCat.epi_iff_surjective _).mpr hs
  have hm : Mono ((H a).map ι) :=
    ((H 0).homologySequence_mono_shift_map_mor₁_iff _ ht (a-1) a (by omega)).mpr
      (((H 0).homologySequence_epi_shift_map_mor₂_iff _ ht (a-1) a (by omega)).mp he)
  refine ⟨((H a).map ι).hom, (ModuleCat.mono_iff_injective _).mp hm, fun z => ?_⟩
  have hex : Function.Exact ((H a).map ι).hom ((H a).map (u - 𝟙 J)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((H 0).homologySequence_exact₂ _ ht a)
  rw [Functor.map_sub, CategoryTheory.Functor.map_id] at hex
  exact sub_eq_zero.symm.trans (hex z)

private theorem fixedFibre_surj {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : ModuleCat.{0} A.W} [Module.Finite A.W N] (ψ : N →ₛₗ[A.varphi.toRingHom] N)
    {L : ModuleCat.{0} (v.adicCompletionIntegers F)}
    (e : L ≅ (ModuleCat.restrictScalars A.coeff).obj N) (u : L ⟶ L)
    (hu : ∀ z, (e.inv ≫ u ≫ e.hom).hom z = ψ z) :
    Function.Surjective (u - 𝟙 L).hom := by
  have eq (z : L) : e.hom.hom (u.hom z) = ψ (e.hom.hom z) := by
    rw [← hu]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg (fun y => e.hom.hom (u.hom y)) (Iso.hom_inv_id_apply e z).symm
  intro z
  obtain ⟨m, hm⟩ := one_sub_surjective A ψ (e.hom.hom z)
  refine ⟨-e.inv.hom m, e.toLinearEquiv.injective ?_⟩
  change e.hom.hom (u.hom (-e.inv.hom m) - -e.inv.hom m) = e.hom.hom z
  rw [map_sub, eq, map_neg, show e.hom.hom (e.inv.hom m) = m from Iso.inv_hom_id_apply e m]
  exact (congrArg (· - -m) (map_neg ψ m)).trans ((neg_sub_neg (ψ m) m).trans hm)

private theorem fixedFibre_equiv {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : ModuleCat.{0} A.W} (ψ : N →ₛₗ[A.varphi.toRingHom] N)
    {L T : ModuleCat.{0} (v.adicCompletionIntegers F)}
    (e : L ≅ (ModuleCat.restrictScalars A.coeff).obj N) (u : L ⟶ L)
    (hu : ∀ z, (e.inv ≫ u ≫ e.hom).hom z = ψ z)
    (l : T →ₗ[v.adicCompletionIntegers F] L) (hl : Function.Injective l)
    (hex : ∀ z, u.hom z = z ↔ z ∈ LinearMap.range l) :
    letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
    Nonempty (T ≃ₗ[v.adicCompletionIntegers F] fixedVectors A ψ) := by
  let : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  have hr : LinearMap.range (e.hom.hom.comp l) = fixedVectors A ψ := by
    ext z
    change (∃ y, e.hom.hom (l y) = z) ↔ ψ z = z
    rw [← hu]
    change _ ↔ e.hom.hom (u.hom (e.inv.hom z)) = z
    have he (y : L) : e.hom.hom y = z ↔ y = e.inv.hom z := by
      exact ⟨fun hy => e.toLinearEquiv.injective (hy.trans (Iso.inv_hom_id_apply e z).symm),
        fun hy => hy.symm ▸ Iso.inv_hom_id_apply e z⟩
    simp only [he, hex, LinearMap.mem_range]
  exact ⟨(LinearEquiv.ofInjective (e.hom.hom.comp l)
    (fun _ _ h => hl (e.toLinearEquiv.injective h))).trans
    (LinearEquiv.ofEq _ _ hr)⟩

private theorem geometricBetti_fixed {L : PrismaticComparison G X x KX}
    (B : GeometricComparison G X x KX L)
    [Module.Finite B.A.W (coh (geometricLaurent G x B.A KX) ((i : ℤ) - 1))] :
    geometricBetti B.etale i = fixedRank B.A.toWittDVR (B.action i) := by
  let O := x.v.adicCompletionIntegers F
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O)
  let e (a : ℤ) := ((ModuleCat.restrictScalars B.A.coeff).mapDerivedCategoryHomologyIso a).app
    (geometricLaurent G x B.A KX)
  have hs := fixedFibre_surj B.A.toWittDVR (B.action (i-1)) (e (i-1))
    ((H (i-1)).map B.operator) (B.acts _)
  obtain ⟨l, hl, hex⟩ := fixedFibre_exact B.fixed i (by
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact hs)
  obtain ⟨b⟩ := fixedFibre_equiv B.A.toWittDVR (B.action i) (e i) ((H i).map B.operator)
    (B.acts _) l hl hex
  let d := ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) (i : ℤ)).app B.etale.E)
  exact (PullbackModule.mapEquiv (x.v.adicCompletionIntegers F).subtype
    (d.symm.toLinearEquiv.trans b)).finrank_eq

private def geometricEquiv (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (a : ℤ) (ha : a = (i : ℤ) - 1 ∨ a = i) :
    let B := P.period X h x
    PullbackModule (B.A.inc.comp B.A.u) (PullbackModule (localDiscMap x.w) (coh KX a)) ≃ₗ[B.A.W]
      coh (geometricLaurent G x B.A KX) a :=
  let B := P.period X h x
  let l := LinearEquiv.ofBijective (localScalarMap (g := g) x KX a)
    (localScalar_bijective (g := g) x KX i (structure_boundedBelow G X h) hf a ha)
  (PullbackModule.mapEquiv (B.A.inc.comp B.A.u) l).trans
    (LinearEquiv.ofBijective _ (directImage_geometric G P X i x h hf a ha))

end FixedFibreRanks

/-- Paper: Complete (IV.2.5.3.8), p. 427. Geometric fixed-point calculation
and lower bound on the residual image rank of F_w extended to W. -/
theorem rankLower (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (hp : Module.Projective S Mi) :
    let B := P.period X h x
    let W := B.A.toWittDVR
    geometricBetti B.etale i = fixedRank W (B.action i) ∧
      fixedRank W (B.action i) ≤ reducedRank W (B.action i) ∧
      reducedRank W (B.action i) ≤ Module.finrank S Mi := by
  intro B W
  have := hf i (by omega)
  have := hf ((i : ℤ) - 1) (by omega)
  let f := B.A.inc.comp B.A.u
  have := finite_pullback (M := coh KX ((i : ℤ) - 1)) (localDiscMap x.w)
  have := finite_pullback (M := PullbackModule (localDiscMap x.w) (coh KX ((i : ℤ) - 1))) f
  have := Module.Finite.equiv (geometricEquiv G P X i x h hf _ (Or.inl rfl))
  obtain ⟨b⟩ := local_basis (M := Mi) x.w
  let d := (pullbackBasis f b).map (geometricEquiv G P X i x h hf _ (Or.inr rfl))
  have := Module.Free.of_basis d
  have := Module.Finite.of_basis d
  refine ⟨geometricBetti_fixed G X i x B, fixedRank_le W (B.action i),
    (reducedRank_le W (B.action i)).trans ?_⟩
  exact ((Module.finrank_eq_card_basis d).trans (Fintype.card_fin _)).le

section ResidualBaseChange

private theorem residual_image_rank {D W k N J : Type} [CommRing D] [CommRing W] [Field k]
    [AddCommGroup N] [Module D N] [AddCommGroup J] [Module W J]
    {n : ℕ} (b : Module.Basis (Fin n) D N) (f : D →+* W) (r : W →+* k)
    {φ : D →+* D} {σ : W →+* W} (ψ : N →ₛₗ[φ] N) (Φ : J →ₛₗ[σ] J)
    (e : PullbackModule f N ≃ₗ[W] J)
    (he : ∀ z, Φ (e (PullbackModule.tmul f 1 z)) = e (PullbackModule.tmul f 1 (ψ z))) :
    Module.finrank k (LinearMap.range (PullbackModule.map r (linearizeCoh Φ))) =
      Module.finrank k (LinearMap.range (PullbackModule.map r (PullbackModule.map f (linearizeCoh ψ)))) := by
  let s := pullbackBasis f (pullbackBasis φ b)
  let t := pullbackBasis σ ((pullbackBasis f b).map e)
  let d := s.equiv t (Equiv.refl _)
  have eq : (linearizeCoh Φ).comp d.toLinearMap =
      e.toLinearMap.comp (PullbackModule.map f (linearizeCoh ψ)) := by
    apply s.ext
    intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Equiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    simp only [s, t, pullbackBasis_apply, Module.Basis.map_apply, linearizeCoh_one, he,
      PullbackModule.map_tmul]
  have h := congrArg (PullbackModule.map r) eq
  rw [PullbackModule.map_comp, PullbackModule.map_comp, ← PullbackModule.mapEquiv_toLinearMap,
    ← PullbackModule.mapEquiv_toLinearMap] at h
  rw [← LinearEquiv.range_comp (PullbackModule.mapEquiv r d) (PullbackModule.map r (linearizeCoh Φ)),
    h, LinearMap.range_comp, LinearEquiv.finrank_map_eq]

end ResidualBaseChange

/-- Paper: Complete (IV.2.5.3.8), p. 427. The residual rank in the
fixed-vector bound is that of F_w extended first to W and then to k. -/
theorem rankLower_extension (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (hp : Module.Projective S Mi) :
    let B := P.period X h x
    let f := B.A.inc.comp B.A.u
    let Fw := linearizeCoh (directImagePsi G P X i x h hf)
    let r := IsLocalRing.residue B.A.W
    reducedRank B.A.toWittDVR (B.action i) = Module.finrank (IsLocalRing.ResidueField B.A.W)
      (LinearMap.range (PullbackModule.map r (PullbackModule.map f Fw))) := by
  intro B f Fw r
  have := hf i (by omega)
  obtain ⟨b⟩ := local_basis (M := Mi) x.w
  let l := LinearEquiv.ofBijective (localScalarMap (g := g) x KX i)
    (directImage_local G X i x h hf)
  let w := LinearEquiv.ofBijective _ (directImage_geometric G P X i x h hf i (Or.inr rfl))
  let e := (PullbackModule.mapEquiv f l).trans w
  refine residual_image_rank b f r (directImagePsi G P X i x h hf) (B.action i) e ?_
  intro z
  have hl : l (directImagePsi G P X i x h hf z) =
      cohomologyUnit φ[x] ((P.prism X h x).linear G) i (l z) := l.apply_symm_apply _
  simp only [e, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hl]
  have he := directImage_geometric_equivariant G P X i x h hf i (Or.inr rfl) 1 (l z)
  rw [map_one] at he
  exact he

section PrincipalReduction

open DerivedCategory

private theorem ordinary_unit_exact {R V : Type} [CommRing R] [CommRing V] (f : R →+* V)
    (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (M : ModuleCat.{0} R) :
    Function.Exact (fun z : M => t • z) ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom := by
  let : Algebra R V := f.toAlgebra
  intro z
  change TensorProduct.mk R V M 1 z = 0 ↔ ∃ y : M, t • y = z
  rw [← LinearMap.mem_ker, MilnorPatching.ker_tensorProductMk_of_surjective f hf, ht,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private theorem reduction_shortExact {R V : Type} [CommRing R] [IsDomain R] [CommRing V]
    (f : R →+* V) (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (hne : t ≠ 0) (P : CochainComplex (ModuleCat.{0} R) ℤ) (hp : ∀ j, Module.Flat R (P.X j)) :
    let u := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).unit.app P
    ∃ h : (t • 𝟙 P) ≫ u = 0, (ShortComplex.mk (t • 𝟙 P) u h).ShortExact := by
  intro u
  have eq : (t • 𝟙 P) ≫ u = 0 := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => (ordinary_unit_exact f hf t ht (P.X j)).apply_apply_eq_zero z
  refine ⟨eq, (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j => ?_⟩
  let : Algebra R V := f.toAlgebra
  have := hp j
  exact ModuleCat.shortComplex_shortExact _ (ordinary_unit_exact f hf t ht (P.X j))
    (smul_right_injective (P.X j) hne) (TensorProduct.mk_surjective R (P.X j) V hf)

private theorem reduction_kernel_on_complex {R : Type} [CommRing R]
    {P L : CochainComplex (ModuleCat.{0} R) ℤ} (t : R) (u : P ⟶ L)
    (hz : (t • 𝟙 P) ≫ u = 0) (hs : (ShortComplex.mk (t • 𝟙 P) u hz).ShortExact)
    (i : ℤ) (z : coh (Q.obj P) i)
    (h : (homologyFunctor (ModuleCat.{0} R) i).map (Q.map u) z = 0) :
    ∃ y : coh (Q.obj P) i, t • y = z := by
  let H := homologyFunctor (ModuleCat.{0} R) i
  have : Functor.Linear R (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) i) := by
    refine ⟨fun g r => ?_⟩
    change HomologicalComplex.homologyMap (r • g) i = r • HomologicalComplex.homologyMap g i
    rw [HomologicalComplex.homologyMap, HomologicalComplex.homologyMap,
      show (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map (r • g) =
        r • (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map g by rfl]
    exact ShortComplex.homologyMap_smul _ _
  have : H.Linear R :=
    (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso _ (.up ℤ)) R
      (Q ⋙ H) H).mp (Functor.linear_of_iso R (homologyFunctorFactors _ i).symm)
  have he : Function.Exact (H.map (Q.map (t • 𝟙 P))).hom (H.map (Q.map u)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((homologyFunctor (ModuleCat.{0} R) 0).homologySequence_exact₂ _ (triangleOfSES_distinguished hs) i)
  rw [Functor.map_smul, Functor.map_smul, Q.map_id, H.map_id] at he
  exact (he z).mp h

-- Every map to a restricted complex factors through the derived adjunction unit.
private theorem derived_unit_vanishes {R V : Type} [CommRing R] [CommRing V]
    (f : R →+* V) (K : DerivedCategory (ModuleCat.{0} R)) (i : ℤ) (z : coh K i)
    (hz : cohomologyUnit f (K := K) (𝟙 ((bc f).obj K)) i z = 0)
    {Y : DerivedCategory (ModuleCat.{0} V)}
    (v : K ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj Y) :
    (homologyFunctor (ModuleCat.{0} R) i).map v z = 0 := by
  let U := ModuleCat.restrictScalars.{0} f
  let H := homologyFunctor (ModuleCat.{0} R) i
  let adj : bc f ⊣ U.mapDerivedCategory :=
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let e := (U.mapDerivedCategoryHomologyIso i).app ((bc f).obj K)
  have ha : H.map (adj.homEquiv K _ (𝟙 ((bc f).obj K))) z = 0 := by
    apply e.toLinearEquiv.injective
    rw [map_zero]
    erw [cohomologyUnit_apply] at hz
    exact hz
  have eq : v = adj.homEquiv K _ (𝟙 ((bc f).obj K)) ≫
      U.mapDerivedCategory.map ((adj.homEquiv K Y).symm v) := by
    rw [← adj.homEquiv_naturality_right, Category.id_comp, Equiv.apply_symm_apply]
  rw [eq, Functor.map_comp]
  exact (congrArg (H.map (U.mapDerivedCategory.map ((adj.homEquiv K Y).symm v))).hom ha).trans
    (map_zero _)

private theorem principal_unit_kernel {R V : Type} [CommRing R] [IsDomain R] [CommRing V]
    (f : R →+* V) (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (hne : t ≠ 0) (K : DerivedCategory (ModuleCat.{0} R)) (i : ℤ) (z : coh K i)
    (hz : cohomologyUnit f (K := K) (𝟙 ((bc f).obj K)) i z = 0) :
    ∃ y : coh K i, z = t • y := by
  obtain ⟨P, l, _, hp, hl, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} (Q.objPreimage K)
  have : IsIso (Q.map l) := (isIso_Q_map_iff_quasiIso _ l).mpr hl
  let e := asIso (Q.map l) ≪≫ Q.objObjPreimageIso K
  let B := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P
  let d := (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.app B
  let u := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).unit.app P
  let H := homologyFunctor (ModuleCat.{0} R) i
  let E := H.mapIso e
  have hv : H.map (Q.map u) (E.inv z) = 0 := by
    have hw := derived_unit_vanishes f K i z hz (Y := Q.obj B) (e.inv ≫ Q.map u ≫ d.inv)
    apply (H.mapIso d).symm.toLinearEquiv.injective
    rw [map_zero]
    rw [Functor.map_comp, Functor.map_comp] at hw
    exact hw
  obtain ⟨h₀, hs⟩ := reduction_shortExact f hf t ht hne P hp
  obtain ⟨y, hy⟩ := reduction_kernel_on_complex t u h₀ hs i (E.inv z) hv
  exact ⟨E.hom y, ((Iso.inv_hom_id_apply E z).symm.trans (congrArg E.hom hy.symm)).trans
    (E.hom.hom.map_smul _ _)⟩

private theorem principal_reduction_injective {R V : Type} [CommRing R] [IsDomain R] [CommRing V]
    (f : R →+* V) (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (hne : t ≠ 0) (K : DerivedCategory (ModuleCat.{0} R)) (i : ℤ) :
    Function.Injective (linearizeCoh (cohomologyUnit f (K := K) (𝟙 ((bc f).obj K)) i)) := by
  let : Algebra R V := f.toAlgebra
  have hs : Function.Surjective (fun m : coh K i => PullbackModule.tmul f 1 m) :=
    TensorProduct.mk_surjective R (coh K i) V hf
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨m, rfl⟩ := hs y
  rw [linearizeCoh_one] at hy
  obtain ⟨n, rfl⟩ := principal_unit_kernel f hf t ht hne K i m hy
  have hz : f t = 0 := RingHom.mem_ker.mp (ht.symm ▸ Ideal.subset_span (Set.mem_singleton t))
  dsimp only
  rw [← PullbackModule.toBase_apply, map_smulₛₗ, hz, zero_smul]

end PrincipalReduction

section OriginFibre

private theorem rank_le_residue {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.finrank R M ≤ Module.finrank (IsLocalRing.ResidueField R)
      (PullbackModule (IsLocalRing.residue R) M) := by
  let k := IsLocalRing.ResidueField R
  let e := LinearEquiv.baseChange R k _ M Submodule.topEquiv
  refine le_trans ?_ e.finrank_eq.le
  rw [Module.finrank_eq_spanFinrank_of_free (R := k),
    TensorProduct.spanFinrank_top_eq_of_residueField _ Module.Finite.fg_top]
  exact Cardinal.toNat_le_toNat Submodule.rank_le_spanRank
    (Submodule.spanRank_finite_iff_fg.mpr Module.Finite.fg_top)

private theorem rank_le_field_fibre {R K M : Type} [CommRing R] [IsDomain R] [Field K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (f : R →+* K) :
    Module.finrank R M ≤ Module.finrank K (PullbackModule f M) := by
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  let L := Localization.AtPrime p
  let a := algebraMap R L
  let r := IsLocalRing.residue L
  have hu : p.primeCompl ≤ Submonoid.comap f (IsUnit.submonoid K) :=
    fun _ hz => isUnit_iff_ne_zero.mpr fun h => hz (RingHom.mem_ker.mpr h)
  let b := Ideal.ResidueField.lift p f le_rfl hu
  have he : b.comp (r.comp a) = f :=
    RingHom.ext fun z => Ideal.ResidueField.lift_algebraMap p f le_rfl hu z
  have := finite_pullback (M := M) a
  have rank_eq {A B N : Type} [CommRing A] [CommRing B] [IsDomain B]
      [AddCommGroup N] [Module A N] (u : A →+* B) (hu : Function.Injective u) :
      Module.finrank B (PullbackModule u N) = Module.finrank A N := by
    let : Algebra A B := u.toAlgebra
    have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hu
    exact (TensorProduct.isBaseChange A N B).finrank_eq
  have ha : Function.Injective a := IsLocalization.injective L p.primeCompl_le_nonZeroDivisors
  rw [← (PullbackModule.congr he M).finrank_eq, ← (PullbackModule.compEquiv (r.comp a) b M).finrank_eq,
    rank_eq b b.injective, ← (PullbackModule.compEquiv a r M).finrank_eq,
    ← rank_eq (N := M) a ha]
  exact rank_le_residue

private theorem pullback_field_injective {R K M N : Type} [CommRing R] [IsDomain R]
    [Field K] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : R →+* K) (hp : Function.Injective p) (u : M →ₗ[R] N) (hu : Function.Injective u) :
    Function.Injective (PullbackModule.map p u) := by
  let : Algebra R K := p.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hp
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have : Module.Flat R K := Module.Flat.trans R (FractionRing R) K
  have he : PullbackModule.map p u = u.baseChange K := by
    apply PullbackModule.semilinear_ext
    intro m
    rw [PullbackModule.map_tmul]
    exact (LinearMap.baseChange_tmul u (1 : K) m).symm
  rw [he]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := K) u hu

end OriginFibre

/-- Paper: Complete (IV.2.5.3.9), p. 427. Inject the ordinary origin fibre
into cohomology of the derived origin fibre after inverting π. Its dimension
is at least generic rank, with equality for a projective Mⁱ. -/
theorem rankUpper_injection (hX : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i) :
    let V := x.w.adicCompletionIntegers H
    let E := x.w.adicCompletion H
    let o := PowerSeries.constantCoeff (R := V)
    let U := PullbackModule (x.w.adicCompletionIntegers H).subtype (PullbackModule o Ni)
    let K := localCompletion (g := g) x KX
    let reduction := linearizeCoh (cohomologyUnit o (K := K) (𝟙 ((bc o).obj K)) i)
    let f := PullbackModule.map (x.w.adicCompletionIntegers H).subtype
      (reduction.comp (PullbackModule.map o (localScalarMap (g := g) x KX i)))
    Function.Injective f ∧
      Module.finrank S Mi ≤ Module.finrank E U ∧
      (Module.Projective S Mi → Module.finrank E U = Module.finrank S Mi) := by
  intro V E o U K reduction f
  let p := (x.w.adicCompletionIntegers H).subtype
  let l := LinearEquiv.ofBijective (localScalarMap (g := g) x KX i)
    (directImage_local G X i x hX hf)
  have := hf i (by omega)
  have hr : Module.finrank E U =
      Module.finrank E (PullbackModule ((p.comp o).comp (localDiscMap x.w)) Mi) :=
    (PullbackModule.compEquiv o p Ni).finrank_eq.trans
      (PullbackModule.compEquiv (localDiscMap x.w) (p.comp o) Mi).finrank_eq
  refine ⟨pullback_field_injective p Subtype.val_injective _ ?_, (rank_le_field_fibre _).trans hr.ge, ?_⟩
  · have hinj : Function.Injective reduction := by
      refine principal_reduction_injective o PowerSeries.constantCoeff_surj PowerSeries.X
        ?_ PowerSeries.X_ne_zero K i
      ext z
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hmap := (PullbackModule.mapEquiv o l).injective
    rw [← LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_toLinearMap] at hmap
    exact hinj.comp hmap
  · intro hp
    obtain ⟨b⟩ := local_basis (M := Mi) x.w
    exact (Module.finrank_eq_card_basis (pullbackBasis p (pullbackBasis o b))).trans
      (Fintype.card_fin _)

/-- Paper: Complete IV.2.5.3, p. 427. The completed de Rham comparison after
sheaf décalage and the proper p-adic Hodge comparison give dimension b_i. -/
theorem rankUpper_origin (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) :
    let V := x.w.adicCompletionIntegers H
    let E := x.w.adicCompletion H
    let R := PullbackModule (x.w.adicCompletionIntegers H).subtype
      (coh (A := V) ((bc (PowerSeries.constantCoeff (R := V))).obj
        (localCompletion (g := g) x KX)) i)
    Module.Finite E R ∧ Module.finrank E R = geometricBetti (P.period X h x).etale i := by
  obtain ⟨D⟩ := sheafComparisons_exist G x X inferInstance inferInstance
  obtain ⟨fin, hr⟩ := DirectImage.origin_rank G X i x KX hf (P.prism X h x) D
  let B := (P.period X h x).etale
  exact ⟨fin, hr.trans (DirectImage.Prime.rank_of_growth x.v (geometricFibre X) i _ B.E
    B.finite (fun n => ⟨B.reduction n i⟩) (proper_prime_growth (g := g) X h x i)).symm⟩

/-- Paper: Complete IV.2.5.3, p. 427. Upper bound from the origin. -/
theorem rankUpper (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) :
    Module.finrank S Mi ≤ geometricBetti (P.period X h x).etale i := by
  obtain ⟨inj, lower, _⟩ := rankUpper_injection G X i x h hf
  obtain ⟨fin, dim⟩ := rankUpper_origin G P X i x h hf
  exact lower.trans ((LinearMap.finrank_le_finrank_of_injective inj).trans dim.le)

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. Equality with the geometric
Betti number at every place.
Deviation: Uses the accepted stand-in `GeometricEtale` (`Masullo.PartIV.Shtukas.GeometricEtale`,
Ruling C) for geometric étale cohomology `H^i_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p)` and its
comparison isomorphisms with crystalline/de Rham cohomology rather than constructing étale
cohomology of algebraic varieties natively. -/
theorem directImage_rank (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (hp : Module.Projective S Mi) :
    Module.finrank S Mi = geometricBetti (P.period X h x).etale i := by
  obtain ⟨e, a, b⟩ := rankLower G P X i x h hf hp
  exact le_antisymm (rankUpper G P X i x h hf) (e.le.trans (a.trans b))

section ResidualDeterminant

private theorem det_ne_zero_of_full_rank {R T k M N : Type} [CommRing R] [CommRing T]
    [Field k] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (f : R →+* T) (q : T →+* k) (b : Module.Basis (Fin n) R M)
    (c : Module.Basis (Fin n) R N) (u : M →ₗ[R] N)
    (h : Module.finrank k (LinearMap.range (PullbackModule.map q (PullbackModule.map f u))) = n) :
    q (f (LinearMap.toMatrix b c u).det) ≠ 0 := by
  let b' := pullbackBasis q (pullbackBasis f b)
  let c' := pullbackBasis q (pullbackBasis f c)
  let v := PullbackModule.map q (PullbackModule.map f u)
  have := Module.Finite.of_basis b'
  have := Module.Finite.of_basis c'
  have hb := (Module.finrank_eq_card_basis b').trans (Fintype.card_fin n)
  have hc := (Module.finrank_eq_card_basis c').trans (Fintype.card_fin n)
  have hs : Function.Surjective v :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans hc.symm))
  have hi : Function.Injective v :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hb.trans hc.symm)).mpr hs
  have hu : IsUnit (LinearMap.toMatrix b' c' v).det :=
    (LinearEquiv.ofBijective v ⟨hi, hs⟩).isUnit_det b' c'
  dsimp only [b', c', v] at hu
  rw [pullback_toMatrix, pullback_toMatrix] at hu
  rw [f.map_det, q.map_det]
  exact hu.ne_zero

end ResidualDeterminant

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. The determinant in local
bases is a unit at (ϖ), i.e. is outside this prime of D. -/
theorem directImage_det (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (hp : Module.Projective S Mi) :
    let r := Module.finrank S Mi
    let Fw := linearizeCoh (directImagePsi G P X i x h hf)
    ∃ (b : Module.Basis (Fin r) D[x] (PullbackModule φ[x] Ni))
      (c : Module.Basis (Fin r) D[x] Ni),
      (LinearMap.toMatrix b c Fw).det ∉ Ideal.span {PowerSeries.C π[x]} := by
  intro r Fw
  have := hf i (by omega)
  obtain ⟨c⟩ := local_basis (M := Mi) x.w
  let b := pullbackBasis φ[x] c
  refine ⟨b, c, ?_⟩
  let B := P.period X h x
  let f := B.A.inc.comp B.A.u
  let q := IsLocalRing.residue B.A.W
  have hfull : Module.finrank (IsLocalRing.ResidueField B.A.W)
      (LinearMap.range (PullbackModule.map q (PullbackModule.map f Fw))) = r := by
    obtain ⟨e, a, d⟩ := rankLower G P X i x h hf hp
    exact (rankLower_extension G P X i x h hf hp).symm.trans
      (le_antisymm d ((rankUpper G P X i x h hf).trans (e.le.trans a)))
  intro hd
  have hz := (RingHom.mem_ker.mp (B.A.modPi.symm ▸ hd :
    (LinearMap.toMatrix b c Fw).det ∈ RingHom.ker ((q.comp B.A.inc).comp B.A.u)))
  exact det_ne_zero_of_full_rank f q b c Fw hfull hz

/-- Paper: Complete (IV.2.5.3.3), p. 425. Extension of the actual
linearization F_w is bijective on every positive puncture. -/
theorem directImage_edge (h : IsProper X.obj.hom)
    (hf : finiteThrough (A := S) KX i) (hp : Module.Projective S Mi) (j : ℕ) :
    Function.Bijective (PullbackModule.map (punctureMap G x j)
      (linearizeCoh (directImagePsi G P X i x h hf))) := by
  obtain ⟨b, c, hd⟩ := directImage_det G P X i x h hf hp
  let p := punctureMap G x j
  let Fw := linearizeCoh (directImagePsi G P X i x h hf)
  let : Field (PuncturedDivisionDisc G x.v x.w (𝓞 F) (j + 1)) :=
    puncturedDivisionDiscField G x.liesOver (j + 1)
  have hdet : IsUnit (LinearMap.toMatrix (pullbackBasis p b) (pullbackBasis p c)
      (PullbackModule.map p Fw)).det := by
    rw [pullback_toMatrix]
    have hne : (LinearMap.toMatrix b c Fw).det ≠ 0 :=
      fun hz => hd (hz.symm ▸ Ideal.zero_mem _)
    have hm := (p.map_det (LinearMap.toMatrix b c Fw)).symm
    have hn : p (LinearMap.toMatrix b c Fw).det ≠ 0 := by
      intro hz
      exact hne (punctureMap_injective G x j (hz.trans p.map_zero.symm))
    exact hm ▸ hn.isUnit
  let eq := LinearEquiv.ofIsUnitDet hdet
  exact eq.bijective

end LocalRanks

section ShtukaStructure

/-- Paper: Complete (IV.2.5.3.3), p. 425. Agreement of a shtuka edge
with a local linearization on generators 1 ⊗ (1 ⊗ m). The map b is extension
of e to the target. This also works for the map into a reflexive hull. -/
@[expose] def InducesEdges {M : Type} [AddCommGroup M] [Module S M] {r : ℕ}
    (Y : Shtuka.{0,0,0,0} G (𝓞 F) r)
    (e : M →ₛₗ[GlobalDisc.fromBase F H (𝓞 F)] Y.carrier)
    (ψ : ∀ x : PlaceIndex F H, PullbackModule (localDiscMap x.w) M →ₛₗ[φ[x]]
      PullbackModule (localDiscMap x.w) M) : Prop :=
  ∀ (x : PlaceIndex F H) (j : ℕ),
    let s := canonicalLocalGround g x.liesOver
    let p := globalToPuncturedDisc G x.v x.w (𝓞 F) j
    let p' := globalToPuncturedDisc G x.v x.w (𝓞 F) (j+1)
    let f := puncturedDiscFrob G (𝓞 F) s j
    let t := localDiscMap x.w
    ∃ b : PullbackModule t M →ₛₗ[punctureMap G x j] PullbackModule p' Y.carrier,
      (∀ m, b (PullbackModule.tmul t 1 m) = PullbackModule.tmul p' 1 (e m)) ∧
      ∀ m, Y.edge x.v x.w x.liesOver j
        (PullbackModule.tmul f 1 (PullbackModule.tmul p 1 (e m))) =
          b (ψ x (PullbackModule.tmul t 1 m))

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. An actual shtuka on M,
including the semilinear identification along S ≃ S_A. -/
structure ShtukaOn (M : Type) [AddCommGroup M] [Module S M] (r : ℕ) where
  Y : Shtuka.{0,0,0,0} G (𝓞 F) r
  e : M →ₛₗ[GlobalDisc.fromBase F H (𝓞 F)] Y.carrier
  bij : Function.Bijective e

variable {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
variable (X : (smoothBSchemes H).FullSubcategory) (i : ℕ)
local notation "KX" => structureComplex G C X
local notation "Mi" => coh (A := S) KX (i : ℤ)

section GenericRanks

private theorem pullback_rank_of_injective {R T M : Type} [CommRing R] [CommRing T] [IsDomain T]
    [AddCommGroup M] [Module R M] (f : R →+* T) (hf : Function.Injective f) :
    Module.finrank T (PullbackModule f M) = Module.finrank R M := by
  let : Algebra R T := f.toAlgebra
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hf
  have hb : IsBaseChange T (TensorProduct.mk R T M 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl T _) fun _ => rfl
  exact hb.finrank_eq

private theorem fixedRank_eq_finrank {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : Type} [AddCommGroup N] [Module A.W N] (ψ : N →ₛₗ[A.varphi.toRingHom] N) :
    letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
    fixedRank A ψ = Module.finrank (v.adicCompletionIntegers F) (fixedVectors A ψ) :=
  letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  pullback_rank_of_injective (M := fixedVectors A ψ) (v.adicCompletionIntegers F).subtype
    Subtype.val_injective

private theorem fixedRank_le_rank {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : Type} [AddCommGroup N] [Module A.W N] [Module.Finite A.W N]
    (ψ : N →ₛₗ[A.varphi.toRingHom] N) : fixedRank A ψ ≤ Module.finrank A.W N := by
  let O := v.adicCompletionIntegers F
  let T := Submodule.torsion A.W N
  have stable : T ≤ T.comap ψ := by
    intro z hz
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hz
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨A.varphi r,
      mem_nonZeroDivisors_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ A.varphi.injective
        r.property)⟩, ?_⟩
    change A.varphi.toRingHom (r : A.W) • ψ z = 0
    rw [← map_smulₛₗ, show (r : A.W) • z = 0 from hr, map_zero]
  let φ := T.mapQ T ψ stable
  let : Module O N := Module.compHom N A.coeff
  let : Module O (N ⧸ T) := Module.compHom (N ⧸ T) A.coeff
  let l : fixedVectors A ψ →ₗ[O] fixedVectors A φ :=
    { toFun := fun z => ⟨T.mkQ z, congrArg T.mkQ (show ψ z = z from z.property)⟩
      map_add' := fun z w => Subtype.ext (map_add T.mkQ _ _)
      map_smul' := fun r z => Subtype.ext (map_smul T.mkQ (A.coeff r) _) }
  have hk : LinearMap.ker l ≤ Submodule.torsion O (fixedVectors A ψ) := by
    intro z hz
    have ht : z.val ∈ T := (Submodule.Quotient.mk_eq_zero T).mp
      (congrArg Subtype.val (LinearMap.mem_ker.mp hz))
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp ht
    let π := canonicalLocalUniformizer v
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr A.uniformizer.symm)
    obtain ⟨b, hb⟩ := hn.dvd
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨π ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ (canonicalLocalUniformizer_irreducible v).ne_zero)⟩, Subtype.ext ?_⟩
    change A.coeff (π ^ n) • z.val = 0
    rw [map_pow, hb, mul_comm, mul_smul, show (r : A.W) • z.val = 0 from hr, smul_zero]
  have := fixedVectors_finite A φ
  have h := (fixedRank_le A φ).trans (reducedRank_le A φ)
  rw [fixedRank_eq_finrank, finrank_quotient_eq_of_le_torsion (le_refl T)] at h
  rw [fixedRank_eq_finrank, ← finrank_quotient_eq_of_le_torsion hk, l.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_le _).trans h

private theorem fixedRank_le_image {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : Type} [AddCommGroup N] [Module A.W N] [Module.Finite A.W N]
    (ψ : N →ₛₗ[A.varphi.toRingHom] N) (Q : Submodule A.W N) (hQ : ∀ z, ψ z ∈ Q) :
    fixedRank A ψ ≤ Module.finrank A.W Q := by
  let φ := (ψ.domRestrict Q).codRestrict Q (fun z => hQ z)
  let : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  let : Module (v.adicCompletionIntegers F) Q := Module.compHom Q A.coeff
  have mem (z : fixedVectors A ψ) : z.val ∈ Q := (show ψ z = z from z.property) ▸ hQ z
  let e : fixedVectors A ψ ≃ₗ[v.adicCompletionIntegers F] fixedVectors A φ :=
    { toFun := fun z => ⟨⟨z, mem z⟩, Subtype.ext z.property⟩
      invFun := fun z => ⟨z.val.val, congrArg Subtype.val (show φ z = z from z.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [fixedRank_eq_finrank, e.finrank_eq, ← fixedRank_eq_finrank]
  exact fixedRank_le_rank A φ

end GenericRanks

section ImageRanks

private theorem flat_range_rank {R T M N : Type} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : R →+* T) (hf : f.Flat) (u : M →ₗ[R] N) :
    Module.finrank T (LinearMap.range (PullbackModule.map f u)) = Module.finrank R (LinearMap.range u) := by
  let : Algebra R T := f.toAlgebra
  have : Module.Flat R T := hf
  have he : PullbackModule.map f u = u.baseChange T := by
    apply PullbackModule.semilinear_ext
    intro m
    rw [PullbackModule.map_tmul]
    exact (LinearMap.baseChange_tmul u (1 : T) m).symm
  rw [he]
  change Module.finrank T (LinearMap.range (u.baseChange T)) = _
  rw [LinearMap.range_baseChange, ← (Submodule.toBaseChange.toLinearEquiv T u.range).finrank_eq]
  exact pullback_rank_of_injective (M := u.range) f (FaithfulSMul.algebraMap_injective R T)

private theorem fixedRank_le_linear_image {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {D N J : Type} [CommRing D] [IsDomain D] [AddCommGroup N] [Module D N]
    [AddCommGroup J] [Module A.W J] [Module.Finite A.W J]
    (f : D →+* A.W) (hf : f.Flat) {φ : D →+* D} (ψ : N →ₛₗ[φ] N)
    (Φ : J →ₛₗ[A.varphi.toRingHom] J) (e : PullbackModule f N ≃ₗ[A.W] J)
    (he : ∀ r z, Φ (e (PullbackModule.tmul f r z)) =
      e (PullbackModule.tmul f (A.varphi r) (ψ z)))
    (u : PullbackModule φ N →ₗ[D] N) (hu : ∀ z, u (PullbackModule.tmul φ 1 z) = ψ z) :
    fixedRank A Φ ≤ Module.finrank D u.range := by
  let Q := LinearMap.range (PullbackModule.map f u)
  have him (z : PullbackModule f N) : Φ (e z) ∈ Q.map e.toLinearMap := by
    induction z using PullbackModule.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
    | tmul r m =>
      rw [he, ← hu]
      refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
      exact ⟨_, PullbackModule.map_tmul f u (A.varphi r) (PullbackModule.tmul φ 1 m)⟩
  rw [← flat_range_rank f hf u, ← e.finrank_map_eq Q]
  apply fixedRank_le_image A Φ
  intro z
  obtain ⟨m, rfl⟩ := e.surjective z
  exact him m

private theorem field_pullback_bijective {R K M N : Type} [CommRing R] [IsDomain R] [Field K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (p : R →+* K) (hp : Function.Injective p)
    (u : M →ₗ[R] N) (hd : Module.finrank R M = Module.finrank R N)
    (hu : Module.finrank R N ≤ Module.finrank R u.range) :
    Function.Bijective (PullbackModule.map p u) := by
  let : Algebra R K := p.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hp
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have hflat : p.Flat := Module.Flat.trans R (FractionRing R) K
  have := finite_pullback (M := M) p
  have := finite_pullback (M := N) p
  have hs : Function.Surjective (PullbackModule.map p u) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [flat_range_rank p hflat, pullback_rank_of_injective p hp]
    exact le_antisymm (Submodule.finrank_le _) hu
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs, hs⟩
  rw [pullback_rank_of_injective p hp, pullback_rank_of_injective p hp, hd]

end ImageRanks

section GenericImage

variable (x : PlaceIndex F H)
local notation "Ni" => PullbackModule (localDiscMap x.w) Mi

private theorem local_finrank (M : Type) [AddCommGroup M] [Module S M] :
    Module.finrank D[x] (PullbackModule (localDiscMap x.w) M) = Module.finrank S M :=
  pullback_rank_of_injective (localDiscMap x.w) (PowerSeries.map_injective _
    (FaithfulSMul.algebraMap_injective (𝓞 H) (x.w.adicCompletionIntegers H)))

private theorem geometric_finite (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (a : ℤ) (ha : a = (i : ℤ) - 1 ∨ a = i) :
    let B := P.period X h x
    Module.Finite B.A.W (coh (geometricLaurent G x B.A KX) a) := by
  intro B
  have := hf a (by omega)
  have := finite_pullback (M := coh KX a) (localDiscMap x.w)
  have := finite_pullback (M := PullbackModule (localDiscMap x.w) (coh KX a)) (B.A.inc.comp B.A.u)
  exact Module.Finite.equiv (geometricEquiv G P X i x h hf a ha)

-- The Witt comparison bounds the generic image even when the original cohomology has torsion.
private theorem generic_image_rank (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (u : PullbackModule φ[x] Ni →ₗ[D[x]] Ni)
    (hu : ∀ z, u (PullbackModule.tmul φ[x] 1 z) = directImagePsi G P X i x h hf z) :
    Module.finrank S Mi = geometricBetti (P.period X h x).etale i ∧
      Module.finrank D[x] Ni ≤ Module.finrank D[x] u.range := by
  let B := P.period X h x
  let f := B.A.inc.comp B.A.u
  let l := LinearEquiv.ofBijective (localScalarMap (g := g) x KX i)
    (directImage_local G X i x h hf)
  let w := LinearEquiv.ofBijective _ (directImage_geometric G P X i x h hf i (Or.inr rfl))
  let e := (PullbackModule.mapEquiv f l).trans w
  have := geometric_finite G P X i x h hf _ (Or.inl rfl)
  have := geometric_finite G P X i x h hf _ (Or.inr rfl)
  have := hf i (by omega)
  have := finite_pullback (M := Mi) (localDiscMap x.w)
  have hb : geometricBetti B.etale i ≤ Module.finrank D[x] u.range := by
    rw [geometricBetti_fixed G X i x B]
    refine fixedRank_le_linear_image B.A.toWittDVR f (witt_flat G x B.A)
      (directImagePsi G P X i x h hf) (B.action i) e ?_ u hu
    intro r z
    have hl : l (directImagePsi G P X i x h hf z) =
        cohomologyUnit φ[x] ((P.prism X h x).linear G) i (l z) := l.apply_symm_apply _
    simp only [e, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hl]
    exact directImage_geometric_equivariant G P X i x h hf i (Or.inr rfl) r (l z)
  have hr := local_finrank x Mi
  have ha := rankUpper G P X i x h hf
  exact ⟨le_antisymm ha (hb.trans ((Submodule.finrank_le _).trans hr.le)), hr.le.trans (ha.trans hb)⟩

private theorem generic_edge (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (hd : Module.finrank D[x] (PullbackModule φ[x] Ni) = Module.finrank D[x] Ni) (j : ℕ) :
    Function.Bijective (PullbackModule.map (punctureMap G x j)
      (PullbackModule.liftSemi φ[x] (RingHom.id D[x]) (directImagePsi G P X i x h hf))) := by
  have := hf i (by omega)
  have := finite_pullback (M := Mi) (localDiscMap x.w)
  have := finite_pullback (M := Ni) φ[x]
  let : Field (PuncturedDivisionDisc G x.v x.w (𝓞 F) (j+1)) :=
    puncturedDivisionDiscField G x.liesOver (j+1)
  let u := PullbackModule.liftSemi φ[x] (RingHom.id D[x]) (directImagePsi G P X i x h hf)
  exact field_pullback_bijective _ (punctureMap_injective G x j) u hd
    (generic_image_rank G P X i x h hf u (fun z => by
      rw [PullbackModule.liftSemi_tmul, map_one, one_smul])).2

end GenericImage

section GlobalEdges

private theorem pullback_toBase_injective {A B N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] [Module.Flat A N] (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (PullbackModule.toBase f N) := by
  let l : A →ₗ[A] ScalarTarget f := Algebra.linearMap A (ScalarTarget f)
  have hl : Function.Injective l := hf
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := N) l hl
  intro x y hxy
  apply (TensorProduct.lid A N).symm.injective
  apply ht
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show l 1 = 1 from f.map_one]
  rw [PullbackModule.toBase_apply, PullbackModule.toBase_apply] at hxy
  change (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] x =
    (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] y at hxy
  rw [map_one] at hxy
  exact hxy

private theorem toBase_surjective_of_surjective {R B V : Type*} [CommRing R] [CommRing B]
    [AddCommGroup V] [Module R V] (f : R →+* B) (hf : Function.Surjective f) :
    Function.Surjective (PullbackModule.toBase f V) := by
  intro y
  induction y using PullbackModule.inductionOn with
  | tmul b z =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a • z, by rw [PullbackModule.toBase_apply, PullbackModule.tmul_smul, one_mul]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

private theorem pullback_projective_rank {R T M : Type} [CommRing R] [IsDomain R] [CommRing T]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] (f : R →+* T) :
    Module.Finite T (PullbackModule f M) ∧ Module.Projective T (PullbackModule f M) ∧
    ∀ p : PrimeSpectrum T, Module.rankAtStalk (R := T) (PullbackModule f M) p = Module.finrank R M := by
  let : Algebra R T := f.toAlgebra
  refine ⟨inferInstanceAs (Module.Finite T (T ⊗[R] M)),
    inferInstanceAs (Module.Projective T (T ⊗[R] M)), fun p => ?_⟩
  let K := FractionRing R
  let z : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  have he := Module.rankAtStalk_baseChange (R := R) (M := M) z
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at he
  have hb : IsBaseChange K (TensorProduct.mk R K M 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl K _) fun _ => rfl
  refine (Module.rankAtStalk_baseChange (R := R) (M := M) p).trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat M ?_).symm.trans (he.symm.trans hb.finrank_eq))
  intro a ha
  have hz : algebraMap R K a = 0 := ha
  exact (IsFractionRing.injective R K (hz.trans (map_zero _).symm)).symm ▸ Ideal.zero_mem _

private theorem edge_on_generators
    {R T D L K M U : Type} [CommRing R] [CommRing T] [CommRing D] [CommRing L] [CommRing K]
    [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U] (v : M →ₗ[R] U)
    (σ : R →+* T) (t : R →+* D) (φ : D →+* D)
    (p : T →+* L) (q : L →+* K) (p' : T →+* K) (r : D →+* K)
    (hs : (q.comp p).comp σ = r.comp (φ.comp t)) (ht : p'.comp σ = r.comp t)
    (ψ : PullbackModule t M →ₛₗ[φ] PullbackModule t M)
    (hb : Function.Bijective (PullbackModule.map r (PullbackModule.liftSemi φ (RingHom.id D) ψ)))
    (hv : Function.Bijective (PullbackModule.map ((q.comp p).comp σ) v))
    (hv' : Function.Bijective (PullbackModule.map (p'.comp σ) v)) :
    ∃ (a : PullbackModule q (PullbackModule p (PullbackModule σ U)) ≃ₗ[K]
          PullbackModule p' (PullbackModule σ U))
      (b : PullbackModule t M →ₛₗ[r] PullbackModule p' (PullbackModule σ U)),
      (∀ m, b (PullbackModule.tmul t 1 m) = PullbackModule.tmul p' 1 (PullbackModule.toBase σ U (v m))) ∧
      ∀ m, a (PullbackModule.tmul q 1 (PullbackModule.tmul p 1 (PullbackModule.toBase σ U (v m)))) =
        b (ψ (PullbackModule.tmul t 1 m)) := by
  let d := (PullbackModule.compEquiv p q (PullbackModule σ U)).trans
    ((PullbackModule.compEquiv σ (q.comp p) U).trans ((LinearEquiv.ofBijective _ hv).symm.trans
      ((PullbackModule.congr hs M).trans
      ((PullbackModule.compEquiv (φ.comp t) r M).symm.trans
        (PullbackModule.mapEquiv r (PullbackModule.compEquiv t φ M).symm)))))
  let e := (PullbackModule.compEquiv t r M).trans
    ((PullbackModule.congr ht.symm M).trans
      ((LinearEquiv.ofBijective _ hv').trans (PullbackModule.compEquiv σ p' U).symm))
  let u := LinearEquiv.ofBijective _ hb
  refine ⟨d.trans (u.trans e), e.toLinearMap.comp (PullbackModule.toBase r _), ?_, ?_⟩
  · intro m
    simp only [LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
      e, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, mul_one,
      PullbackModule.congr_tmul, LinearEquiv.ofBijective_apply, PullbackModule.map_tmul,
      PullbackModule.compEquiv_symm_tmul]
  · intro m
    have inv : (LinearEquiv.ofBijective _ hv).symm (PullbackModule.tmul ((q.comp p).comp σ) 1 (v m)) =
        PullbackModule.tmul ((q.comp p).comp σ) 1 m := by
      apply (LinearEquiv.ofBijective _ hv).symm_apply_eq.mpr
      exact (PullbackModule.map_tmul _ _ _ _).symm
    simp only [LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
      inv, d, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, mul_one,
      PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
      u, LinearEquiv.ofBijective_apply, PullbackModule.map_tmul, PullbackModule.liftSemi_tmul,
      one_smul]

private theorem shtuka_on_generic {U : Type} [AddCommGroup U] [Module S U]
    [Module.Finite S U] [Module.Projective S U]
    (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (v : Mi →ₗ[S] U)
    (hv : ∀ {K : Type} [Field K] (f : S →+* K), Function.Injective f →
      Function.Bijective (PullbackModule.map f v))
    (hd : ∀ x : PlaceIndex F H, let N := PullbackModule (localDiscMap x.w) Mi
      Module.finrank D[x] (PullbackModule φ[x] N) = Module.finrank D[x] N) :
    ∃ T : ShtukaOn G U (Module.finrank S U),
      InducesEdges G T.Y (T.e.comp v) (fun x => directImagePsi G P X i x h hf) := by
  let σ := GlobalDisc.fromBase F H (𝓞 F)
  obtain ⟨fin, proj, rk⟩ := pullback_projective_rank (M := U) σ
  have bij := GlobalDisc.fromBase_bijective F H
  have edges (x : PlaceIndex F H) (j : ℕ) :=
    letI : Field (PuncturedDivisionDisc G x.v x.w (𝓞 F) j) := puncturedDivisionDiscField G x.liesOver j
    letI : Field (PuncturedDivisionDisc G x.v x.w (𝓞 F) (j+1)) :=
      puncturedDivisionDiscField G x.liesOver (j+1)
    let q := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g x.liesOver) j
    edge_on_generators v σ (localDiscMap x.w) φ[x]
      (globalToPuncturedDisc G x.v x.w (𝓞 F) j) q
      (globalToPuncturedDisc G x.v x.w (𝓞 F) (j+1)) (punctureMap G x j)
      (groundLegs_eq G ⟨x.v, x.w, x.liesOver, j⟩).1
      (groundLegs_eq G ⟨x.v, x.w, x.liesOver, j⟩).2 (directImagePsi G P X i x h hf)
      (generic_edge G P X i x h hf (hd x) j)
      (hv _ ((q.injective.comp (globalToPuncturedDisc_injective G x.liesOver j)).comp bij.injective))
      (hv _ ((globalToPuncturedDisc_injective G x.liesOver (j+1)).comp bij.injective))
  let Y : Shtuka.{0,0,0,0} G (𝓞 F) (Module.finrank S U) :=
    { carrier := PullbackModule σ U
      rank_eq := rk
      edge := fun v w hw j => (edges ⟨v, w, hw⟩ j).choose }
  exact ⟨⟨Y, PullbackModule.toBase σ U, pullback_toBase_injective σ bij.injective,
    toBase_surjective_of_surjective σ bij.surjective⟩, fun x j => (edges x j).choose_spec⟩

end GlobalEdges

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. Lubin–Tate cohomology gives
a shtuka over A. Only the prismatic maps enter its edges. -/
theorem directImage (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (hp : Module.Projective S Mi) :
    ∃ T : ShtukaOn G Mi (Module.finrank S Mi),
      InducesEdges G T.Y T.e (fun x => directImagePsi G P X i x h hf) := by
  have := hf i (by omega)
  have hd (x : PlaceIndex F H) :
      let N := PullbackModule (localDiscMap x.w) Mi
      Module.finrank D[x] (PullbackModule φ[x] N) = Module.finrank D[x] N := by
    obtain ⟨b⟩ := local_basis (M := Mi) x.w
    exact (Module.finrank_eq_card_basis (pullbackBasis φ[x] b)).trans
      (Module.finrank_eq_card_basis b).symm
  obtain ⟨T, hT⟩ := shtuka_on_generic G P X i h hf (LinearMap.id : Mi →ₗ[S] Mi)
    (fun f _ => by rw [PullbackModule.map_id]; exact Function.bijective_id) hd
  exact ⟨T, hT⟩

section PullbackNaturality

private def ShtukaOn.conjugateLinearMap {M N : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {r s : ℕ} (U : ShtukaOn G M r) (V : ShtukaOn G N s)
    (l : N →ₗ[S] M) : V.Y.carrier →ₗ[GlobalDisc F H (𝓞 F)] U.Y.carrier := by
  let m (z : V.Y.carrier) := U.e (l (Function.invFun V.e z))
  have hm (z) : m (V.e z) = U.e (l z) :=
    congrArg (fun y => U.e (l y)) (Function.leftInverse_invFun V.bij.injective z)
  exact
    { toFun := m
      map_add' := by
        intro a b
        obtain ⟨z, rfl⟩ := V.bij.surjective a
        obtain ⟨w, rfl⟩ := V.bij.surjective b
        simp only [← map_add V.e, hm, map_add l, map_add U.e]
      map_smul' := by
        intro a b
        obtain ⟨s, rfl⟩ := (GlobalDisc.fromBase_bijective F H).surjective a
        obtain ⟨z, rfl⟩ := V.bij.surjective b
        rw [← V.e.map_smulₛₗ, hm, map_smul, U.e.map_smulₛₗ, RingHom.id_apply, hm] }

private theorem ShtukaOn.conjugateLinearMap_apply {M N : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {r s : ℕ} (U : ShtukaOn G M r) (V : ShtukaOn G N s)
    (l : N →ₗ[S] M) (z : N) : U.conjugateLinearMap G V l (V.e z) = U.e (l z) :=
  congrArg (fun y => U.e (l y)) (Function.leftInverse_invFun V.bij.injective z)

private theorem directImagePsi_natural {Y : Sm} (f : X ⟶ Y)
    (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom)
    (hx : finiteThrough (A := S) KX i) (hy : finiteThrough (A := S) (structureComplex G C Y) i)
    (x : PlaceIndex F H) :
    let l := PullbackModule.map (localDiscMap x.w) (structurePullback G C f i)
    ∀ z, directImagePsi G P X i x h hx (l z) = l (directImagePsi G P Y i x k hy z) := by
  intro l z
  obtain ⟨u, hu, hfrob⟩ := P.natural h k f x i
  let eX := LinearEquiv.ofBijective (localScalarMap (g := g) x KX i)
    (directImage_local G X i x h hx)
  let eY := LinearEquiv.ofBijective (localScalarMap (g := g) x (structureComplex G C Y) i)
    (directImage_local G Y i x k hy)
  let ψX := cohomologyUnit φ[x] ((P.prism X h x).linear G) i
  let ψY := cohomologyUnit φ[x] ((P.prism Y k x).linear G) i
  have he (m) : u (eY m) = eX (l m) := DFunLike.congr_fun hu m
  apply eX.injective
  change eX (eX.symm (ψX (eX (l z)))) = eX (l (eY.symm (ψY (eY z))))
  rw [eX.apply_symm_apply, ← he z, ← hfrob, ← he, eY.apply_symm_apply]

end PullbackNaturality

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. The pullback on cohomology
is a morphism of any two presentations of the canonical shtukas. This includes
the identity between two choices of presentation. -/
theorem directImage_pullback {Y : Sm} (f : X ⟶ Y)
    (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom)
    (hx : finiteThrough (A := S) KX i) (hy : finiteThrough (A := S) (structureComplex G C Y) i)
    {r s : ℕ} (U : ShtukaOn G Mi r)
    (V : ShtukaOn G (coh (A := S) (structureComplex G C Y) i) s)
    (hu : InducesEdges G U.Y U.e (fun x => directImagePsi G P X i x h hx))
    (hv : InducesEdges G V.Y V.e (fun x => directImagePsi G P Y i x k hy)) :
    ∃! m : ShtukaHom V.Y U.Y, ∀ z, m.toLinearMap (V.e z) = U.e (structurePullback G C f i z) :=
  by
    let l := structurePullback G C f i
    let m := U.conjugateLinearMap G V l
    have hm (z) : m (V.e z) = U.e (l z) := U.conjugateLinearMap_apply G V l z
    have commute (v w) (hw : w.asIdeal.LiesOver v.asIdeal) j :
        (U.Y.edge v w hw j).toLinearMap.comp
          (PullbackModule.map (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
            (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j) m)) =
          (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) m).comp
            (V.Y.edge v w hw j).toLinearMap := by
      let x : PlaceIndex F H := ⟨v, w, hw⟩
      let p' := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
      let lD := PullbackModule.map (localDiscMap w) l
      obtain ⟨bU, bU_gen, bU_edge⟩ := hu x j
      obtain ⟨bV, bV_gen, bV_edge⟩ := hv x j
      have hb : (PullbackModule.map p' m).comp bV = bU.comp lD := by
        apply PullbackModule.semilinear_ext
        intro z
        simp only [LinearMap.comp_apply, bV_gen, p', lD, x, PullbackModule.map_tmul, hm, bU_gen]
      apply pullback_ext₂
      intro z
      obtain ⟨y, rfl⟩ := V.bij.surjective z
      simp only [LinearMap.comp_apply, PullbackModule.map_tmul, hm, LinearEquiv.coe_toLinearMap]
      rw [bU_edge, bV_edge]
      have eq := DFunLike.congr_fun hb
        (directImagePsi G P Y i x k hy (PullbackModule.tmul (localDiscMap w) 1 y))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at eq
      rw [eq, ← directImagePsi_natural G P X i f h k hx hy x, PullbackModule.map_tmul]
    refine ⟨⟨m, commute⟩, hm, ?_⟩
    rintro ⟨m', hcomm⟩ hm'
    have he : m' = m := by
      ext z
      obtain ⟨y, rfl⟩ := V.bij.surjective z
      exact (hm' y).trans (hm y).symm
    subst m'
    rfl

section DualDimension

private theorem dualGlobalDimension : ringGlobalDimension S ≤ (2 : ℕ) := by
  have h₁ : ringKrullDim (𝓞 H) = 1 := by
    refine le_antisymm ?_ (le_of_not_gt fun h => ?_)
    · exact Ring.krullDimLE_iff.mp (Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
        fun _ hI hp => Ring.DimensionLEOne.maximalOfPrime hI hp)
    · have hlt : ringKrullDim (𝓞 H) < (0 : ℕ) + 1 := by simpa only [Nat.cast_zero, zero_add] using h
      have hdim : Ring.KrullDimLE 0 (𝓞 H) :=
        Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp hlt)
      exact NumberField.RingOfIntegers.not_isField H Ring.KrullDimLE.isField_of_isDomain
  have h₂ : ringKrullDim S = (2 : ℕ) := by
    rw [PowerSeries.ringKrullDim_of_isNoetherianRing, h₁]
    norm_num
  have hreg : IsRegularRing S ∧ ringKrullDim S = (2 : ℕ) := ⟨inferInstance, h₂⟩
  have hglobal : ringGlobalDimension S = (2 : ℕ) :=
    ((Stacks.RegularRing.GlobalDimension.solution (R := S) 2).out 1 2).mpr hreg
  exact hglobal.le

private theorem secondSyzygy_projective {R M N L : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    [Module.Projective R N] [Module.Projective R L] (hd : ringGlobalDimension R ≤ (2 : ℕ))
    (f : M →ₗ[R] N) (g : N →ₗ[R] L) (hf : Function.Injective f) (h : Function.Exact f g) :
    Module.Projective R M := by
  let U := LinearMap.range g
  have hq : Function.Exact U.subtype U.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have hr : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
    exact h
  have sq := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ hq.linearMap_comp_eq_zero)
    hq U.subtype_injective U.mkQ_surjective
  have sr := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ hr.linearMap_comp_eq_zero)
    hr hf (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  have hL := (IsProjective.iff_projective (R := R) L).mp inferInstance
  have hN := (IsProjective.iff_projective (R := R) N).mp inferInstance
  have hdim : HasProjectiveDimensionLE (ModuleCat.of R (L ⧸ U)) 2 :=
    (projectiveDimension_le_iff _ 2).mp ((le_iSup projectiveDimension _).trans hd)
  have hu := sq.hasProjectiveDimensionLT_X₁ 2
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of R L) 1 2 (by decide)) hdim
  exact (IsProjective.iff_projective M).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr
    (sr.hasProjectiveDimensionLT_X₁ 1 (projective_iff_hasProjectiveDimensionLT_one.mp hN) hu))

end DualDimension

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. A finite dual is a second
syzygy over the regular ring of global dimension two. -/
theorem finiteDual_projective {H : Type} [Field H] [NumberField H]
    (M : Type) [AddCommGroup M] [Module (PowerSeries (𝓞 H)) M]
    [Module.Finite (PowerSeries (𝓞 H)) M] :
    Module.Projective (PowerSeries (𝓞 H)) (Module.Dual (PowerSeries (𝓞 H)) M) := by
  let R := PowerSeries (𝓞 H)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R (LinearMap.ker f)
  let d := (LinearMap.ker f).subtype.comp g
  have h : Function.Exact f.dualMap d.dualMap := by
    rw [LinearMap.exact_iff, LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective f hf,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hg, Submodule.map_top, Submodule.range_subtype]
  exact secondSyzygy_projective (dualGlobalDimension (H := H)) f.dualMap d.dualMap
    (LinearMap.dualMap_injective_of_surjective hf) h

section FrobeniusFlatness

private theorem finite_flat_of_basis_mod {R T V : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing T] [IsDomain T] [IsNoetherianRing T] [CommRing V] [Algebra V T]
    (f : R →+* T) (x : R) [IsAdicComplete (Ideal.span {x}) R]
    (hx : f x ≠ 0) (hu : ¬ IsUnit (f x)) (p : R →+* V) (hp : Function.Surjective p)
    (hk : ∀ a, p a = 0 → x ∣ a)
    (hc : ∀ a, Ideal.Quotient.mk (Ideal.span {f x}) (f a) =
      algebraMap V (T ⧸ Ideal.span {f x}) (p a))
    {n : ℕ} (b : Module.Basis (Fin n) V (T ⧸ Ideal.span {f x})) :
    f.Finite ∧ f.Flat := by
  let : Algebra R T := f.toAlgebra
  let I := Ideal.span {x}
  let J := Ideal.span {f x}
  let q := Ideal.Quotient.mk J
  choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
  let l := Fintype.linearCombination R v
  have red (z : Fin n → R) : q (l z) = b.equivFun.symm (fun i => p (z i)) := by
    rw [Fintype.linearCombination_apply, map_sum, Module.Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    change q (f (z i) * v i) = _
    rw [map_mul, show q (f (z i)) = algebraMap V _ (p (z i)) from hc _, hv, Algebra.smul_def]
  have hIJ : I.map (algebraMap R T) = J := by rw [Ideal.map_span, Set.image_singleton]; rfl
  have haus : IsHausdorff (I.map (algebraMap R T)) T :=
    hIJ.symm ▸ IsHausdorff.of_isDomain J (mt Ideal.span_singleton_eq_top.mp hu)
  have := IsHausdorff.map_algebraMap_iff.mp haus
  have hs : Function.Surjective l := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    rw [Ideal.smul_top_eq_map, hIJ]
    intro y
    obtain ⟨z, hz⟩ := b.equivFun.symm.surjective y
    choose a ha using fun i => hp (z i)
    exact ⟨a, (red a).trans ((congrArg b.equivFun.symm (funext ha)).trans hz)⟩
  have hi : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson I _ (IsNoetherian.noetherian _) ?_
      (IsAdicComplete.le_jacobson I)
    intro z hz
    have hz' := LinearMap.mem_ker.mp hz
    have he : (fun i => p (z i)) = 0 :=
      b.equivFun.symm.injective (by rw [← red, hz', map_zero, map_zero])
    choose a ha using fun i => hk (z i) (congrFun he i)
    have hza : z = x • a := funext ha
    rw [hza] at hz' ⊢
    rw [map_smul, Algebra.smul_def] at hz'
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x))
      (LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz').resolve_left hx))
  have := Module.Free.of_equiv (LinearEquiv.ofBijective l ⟨hi, hs⟩)
  exact ⟨RingHom.finite_algebraMap.mpr (Module.Finite.of_surjective l hs),
    RingHom.flat_algebraMap_iff.mpr inferInstance⟩

private theorem finite_flat_series {V : Type} [CommRing V] [IsLocalRing V] [IsDomain V]
    [IsNoetherianRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (f : PowerSeries V →+* PowerSeries V) (τ : V ≃+* V)
    (hc : ∀ a, f (PowerSeries.C a) = PowerSeries.C (τ a))
    (hz : PowerSeries.constantCoeff (f PowerSeries.X) = 0)
    (hne : PowerSeries.map (IsLocalRing.residue V) (f PowerSeries.X) ≠ 0) :
    f.Finite ∧ f.Flat := by
  let J := Ideal.span {f PowerSeries.X}
  let q := Ideal.Quotient.mk J
  let p := τ.toRingHom.comp PowerSeries.constantCoeff
  have hp : Function.Surjective p := τ.surjective.comp
    (Function.RightInverse.surjective (fun a => PowerSeries.constantCoeff_C a))
  have hk (a) (ha : p a = 0) : PowerSeries.X ∣ a :=
    PowerSeries.X_dvd_iff.mpr (τ.injective (ha.trans τ.map_zero.symm))
  have hq (a) : q (f a) = algebraMap V (PowerSeries V ⧸ J) (p a) := by
    have hd : PowerSeries.X ∣ a - PowerSeries.C (PowerSeries.constantCoeff a) :=
      PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
    have hd' := map_dvd f hd
    rw [map_sub, hc] at hd'
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hd')
  obtain ⟨P, U, h⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  have := h.isDistinguishedAt.monic.free_quotient
  have := h.isDistinguishedAt.monic.finite_quotient
  let b := (Module.finBasis V (Polynomial V ⧸ Ideal.span {P})).map h.algEquivQuotient.toLinearEquiv
  exact finite_flat_of_basis_mod f PowerSeries.X
    (fun he => hne (by rw [he, map_zero]))
    (by rw [PowerSeries.isUnit_iff_constantCoeff, hz]; exact not_isUnit_zero) p hp hk hq b

end FrobeniusFlatness

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. Finite flatness used
to commute the Frobenius pullback with duality. -/
theorem localFrobenius_finite_flat (x : PlaceIndex F H) :
    (φ[x]).Finite ∧ (φ[x]).Flat := by
  let s := canonicalLocalGround g x.liesOver
  apply finite_flat_series φ[x] s.tauInt (G.localFrobenius_C s)
  · rw [G.localFrobenius_X s, localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      (G.idealHom (primeIdeal x.v)).zero_constantCoeff, map_zero]
  · have h := G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible x.v) 0
    rw [localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible x.v)] at h
    have he := G.localFrobenius_divisionFactor_zero s
    have hd : G.localDivisionFactor x.v x.w 0 = PowerSeries.X := by
      rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
    rw [hd] at he
    rw [he, map_mul, PowerSeries.map_X]
    exact mul_ne_zero PowerSeries.X_ne_zero (h.symm ▸ pow_ne_zero _ PowerSeries.X_ne_zero)

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. Finiteness of the
dual follows by embedding it into the dual of a finite free module. -/
theorem dual_finite_of_noetherian {A N : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup N] [Module A N] [Module.Finite A N] :
    Module.Finite A (Module.Dual A N) := by
  obtain ⟨n, f, surj⟩ := Module.Finite.exists_fin' A N
  exact Module.Finite.of_injective f.dualMap (LinearMap.dualMap_injective_of_surjective surj)

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. The reflexive hull
is finite projective without projectivity of Mⁱ. -/
theorem hull_projective (hf : finiteThrough (A := S) KX i) :
    let T := Module.Dual S (Module.Dual S Mi)
    Module.Finite S T ∧ Module.Projective S T := by
  have := hf i (by omega)
  have := dual_finite_of_noetherian (A := S) (N := Mi)
  exact ⟨dual_finite_of_noetherian, finiteDual_projective (Module.Dual S Mi)⟩

section GenericHull

private theorem pullback_eval_bijective {A K M : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : A →+* K) (hf : Function.Injective f) :
    Function.Bijective (PullbackModule.map f (Module.Dual.eval A M)) := by
  let : Algebra A K := f.toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hf
  let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have : Module.Flat A K := Module.Flat.trans A (FractionRing A) K
  have := Module.finitePresentation_of_finite A M
  have := dual_finite_of_noetherian (A := A) (N := M)
  have := Module.finitePresentation_of_finite A (Module.Dual A M)
  let j := TensorProduct.mk A K M 1
  have hj : IsBaseChange K j := IsBaseChange.of_equiv (LinearEquiv.refl K _) (fun _ => rfl)
  let d₁ := Stacks.Discriminant.isBaseChange_toDual_of_flat hj
  let d₂ := Stacks.Discriminant.isBaseChange_toDual_of_flat d₁
  let e := (Module.evalEquiv K (K ⊗[A] M)).trans d₂.equiv.symm
  have he : PullbackModule.map f (Module.Dual.eval A M) = e.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro m
    rw [PullbackModule.map_tmul]
    apply d₂.equiv.injective
    change d₂.equiv (1 ⊗ₜ[A] Module.Dual.eval A M m) =
      d₂.equiv (d₂.equiv.symm (Module.Dual.eval K _ (j m)))
    rw [LinearEquiv.apply_symm_apply, d₂.equiv_tmul, one_smul]
    apply d₁.algHom_ext
    intro l
    rw [d₁.toDual_comp_apply]
    exact (hj.toDual_comp_apply l m).symm
  rw [he]
  exact e.bijective

private theorem hull_finrank {A M : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.finrank A (Module.Dual A (Module.Dual A M)) = Module.finrank A M := by
  let f := algebraMap A (FractionRing A)
  have hf := IsFractionRing.injective A (FractionRing A)
  let e := LinearEquiv.ofBijective _ (pullback_eval_bijective (M := M) f hf)
  rw [← pullback_rank_of_injective (M := M) f hf, e.finrank_eq, pullback_rank_of_injective f hf]

private theorem flat_pullback_finrank {R T M : Type} [CommRing R] [IsDomain R]
    [CommRing T] [IsDomain T] [AddCommGroup M] [Module R M] (f : R →+* T) (hf : f.Flat) :
    Module.finrank T (PullbackModule f M) = Module.finrank R M := by
  let : Algebra R T := f.toAlgebra
  have : Module.Flat R T := hf
  exact pullback_rank_of_injective f (FaithfulSMul.algebraMap_injective R T)

private theorem pullback_doubleDual_bijective {A K M N : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] (p : A →+* K) (hp : Function.Injective p)
    (u : M →ₗ[A] N) (hu : Function.Bijective (PullbackModule.map p u)) :
    Function.Bijective (PullbackModule.map p u.dualMap.dualMap) := by
  have eq := congrArg (PullbackModule.map p) (Module.Dual.eval_naturality u)
  rw [PullbackModule.map_comp, PullbackModule.map_comp] at eq
  apply (Function.Bijective.of_comp_iff _ (pullback_eval_bijective (M := M) p hp)).mp
  rw [← LinearMap.coe_comp, eq]
  exact (pullback_eval_bijective (M := N) p hp).comp hu

end GenericHull

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. Double-dualized
linearization on the punctured discs. -/
theorem hull_edge (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i)
    (x : PlaceIndex F H) (j : ℕ) :
    let Fw := linearizeCoh (directImagePsi G P X i x h hf)
    Function.Bijective (PullbackModule.map (punctureMap G x j) Fw.dualMap.dualMap) := by
  intro Fw
  let N := PullbackModule (localDiscMap x.w) Mi
  have := hf i (by omega)
  have := finite_pullback (M := Mi) (localDiscMap x.w)
  have := finite_pullback (M := N) φ[x]
  let : Field (PuncturedDivisionDisc G x.v x.w (𝓞 F) (j+1)) :=
    puncturedDivisionDiscField G x.liesOver (j+1)
  apply pullback_doubleDual_bijective _ (punctureMap_injective G x j)
  have eq : Fw = PullbackModule.liftSemi φ[x] (RingHom.id D[x])
      (directImagePsi G P X i x h hf) := by
    apply PullbackModule.semilinear_ext
    intro z
    rw [PullbackModule.liftSemi_tmul, map_one, one_smul]
    exact linearizeCoh_one _ _
  rw [eq]
  exact generic_edge G P X i x h hf
    (flat_pullback_finrank φ[x] (localFrobenius_finite_flat G x).2) j

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. The edges on the hull
agree with Frobenius through the evaluation map, which determines them
after tensoring with P_j. Their rank is the geometric Betti number.
Deviation: Uses the accepted stand-in `GeometricEtale` (`Masullo.PartIV.Shtukas.GeometricEtale`,
Ruling C) for geometric étale cohomology `H^i_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p)` and its
comparison isomorphisms with crystalline/de Rham cohomology rather than constructing étale
cohomology of algebraic varieties natively. -/
theorem directImage_hull (h : IsProper X.obj.hom) (hf : finiteThrough (A := S) KX i) :
    let U := Module.Dual S (Module.Dual S Mi)
    ∃ (r : ℕ) (T : ShtukaOn G U r),
      InducesEdges G T.Y (T.e.comp (Module.Dual.eval S Mi))
        (fun x => directImagePsi G P X i x h hf) ∧
      ∀ x, r = geometricBetti (P.period X h x).etale i := by
  intro U
  have := hf i (by omega)
  obtain ⟨fin, proj⟩ := hull_projective G X i hf
  obtain ⟨T, ht⟩ := shtuka_on_generic G P X i h hf (Module.Dual.eval S Mi)
    (fun f h => pullback_eval_bijective f h)
    (fun x => flat_pullback_finrank φ[x] (localFrobenius_finite_flat G x).2)
  refine ⟨Module.finrank S U, T, ht, fun x => ?_⟩
  let u := PullbackModule.liftSemi φ[x] (RingHom.id D[x]) (directImagePsi G P X i x h hf)
  exact hull_finrank.trans (generic_image_rank G P X i x h hf u (fun z => by
    rw [PullbackModule.liftSemi_tmul, map_one, one_smul])).1

section HullNaturality

private theorem pullback_eval_surjective {A K M : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : A →+* K) (hf : Function.Injective f) :
    Function.Surjective (PullbackModule.map f (Module.Dual.eval A M)) := by
  let : Algebra A K := f.toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hf
  let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  have : Module.Flat A K := Module.Flat.trans A (FractionRing A) K
  have := Module.finitePresentation_of_finite A M
  have := dual_finite_of_noetherian (A := A) (N := M)
  have := Module.finitePresentation_of_finite A (Module.Dual A M)
  let j : M →ₗ[A] K ⊗[A] M := TensorProduct.mk A K M 1
  have hj : IsBaseChange K j := IsBaseChange.of_equiv (LinearEquiv.refl K _) (fun _ => rfl)
  let d₁ := Stacks.Discriminant.isBaseChange_toDual_of_flat hj
  let d₂ := Stacks.Discriminant.isBaseChange_toDual_of_flat d₁
  have : Module.Finite K (K ⊗[A] M) := inferInstance
  let E := (Module.Dual.eval A M).baseChange K
  have hcomp : d₂.equiv.toLinearMap.comp E = Module.Dual.eval K (K ⊗[A] M) := by
    apply hj.algHom_ext
    intro m
    change d₂.equiv (E (1 ⊗ₜ[A] m)) = Module.Dual.eval K _ (j m)
    apply d₁.algHom_ext
    intro l
    rw [show E (1 ⊗ₜ[A] m) = 1 ⊗ₜ[A] Module.Dual.eval A M m from LinearMap.baseChange_tmul ..]
    change d₂.equiv (1 ⊗ₜ[A] Module.Dual.eval A M m) (hj.toDual l) = hj.toDual l (j m)
    rw [d₂.equiv_tmul, one_smul, d₁.toDual_comp_apply, hj.toDual_comp_apply]
    rfl
  have hs : Function.Surjective (d₂.equiv.toLinearMap.comp E) :=
    hcomp.symm ▸ (Module.evalEquiv K (K ⊗[A] M)).surjective
  have hs' : Function.Surjective (⇑d₂.equiv ∘ ⇑E) := hs
  have he : PullbackModule.map f (Module.Dual.eval A M) = E := by
    apply PullbackModule.semilinear_ext
    intro m
    rw [PullbackModule.map_tmul]
    exact (LinearMap.baseChange_tmul (Module.Dual.eval A M) (1 : K) m).symm
  rw [he]
  exact hs'.of_comp_left d₂.equiv.injective

private theorem pullback_map_surjective {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : A →+* B) {m : M →ₗ[A] N} (hm : Function.Surjective m) :
    Function.Surjective (PullbackModule.map f m) := by
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul b n =>
    obtain ⟨a, rfl⟩ := hm n
    exact ⟨PullbackModule.tmul f b a, PullbackModule.map_tmul f m b a⟩
  | add z w hz hw =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hw
    exact ⟨a + b, map_add _ _ _⟩

private theorem pullback_ext₂_of_surjective {A B C D M H Y N : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [AddCommGroup M] [Module A M] [AddCommGroup H] [Module A H]
    [AddCommGroup Y] [Module B Y] [AddCommGroup N] [Module D N]
    {σ : A →+* B} (p : B →+* C) (q : C →+* D)
    (v : H →ₛₗ[σ] Y) (hv : Function.Surjective v) (u : M →ₗ[A] H)
    (hu : Function.Surjective (PullbackModule.map (q.comp (p.comp σ)) u))
    {l r : PullbackModule q (PullbackModule p Y) →ₗ[D] N}
    (h : ∀ m, l (PullbackModule.tmul q 1 (PullbackModule.tmul p 1 (v (u m)))) =
      r (PullbackModule.tmul q 1 (PullbackModule.tmul p 1 (v (u m))))) : l = r := by
  let k := q.comp (p.comp σ)
  let v₀ := PullbackModule.liftSemi σ (RingHom.id B) v
  have hv₀ : Function.Surjective v₀ := by
    intro y
    obtain ⟨z, rfl⟩ := hv y
    exact ⟨PullbackModule.tmul σ 1 z, by rw [PullbackModule.liftSemi_tmul, map_one, one_smul]⟩
  let e := (PullbackModule.compEquiv (p.comp σ) q H).symm.trans
    (PullbackModule.mapEquiv q (PullbackModule.compEquiv σ p H).symm)
  let a := (PullbackModule.map q (PullbackModule.map p v₀)).comp
    (e.toLinearMap.comp (PullbackModule.map k u))
  have hs : Function.Surjective a :=
    (pullback_map_surjective q (pullback_map_surjective p hv₀)).comp (e.surjective.comp hu)
  have ha : l.comp a = r.comp a := by
    apply PullbackModule.semilinear_ext
    intro m
    simpa only [a, e, k, v₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      PullbackModule.map_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
      PullbackModule.liftSemi_tmul, map_one, one_smul] using h m
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := hs z
  exact DFunLike.congr_fun ha y

end HullNaturality

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. Double duals of
pullbacks intertwine the comparisons on the hulls. -/
theorem hull_pullback {Y : Sm} (f : X ⟶ Y)
    (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom)
    (hx : finiteThrough (A := S) KX i) (hy : finiteThrough (A := S) (structureComplex G C Y) i)
    {r s : ℕ} (U : ShtukaOn G (Module.Dual S (Module.Dual S Mi)) r)
    (V : ShtukaOn G (Module.Dual S (Module.Dual S (coh (structureComplex G C Y) i))) s)
    (hu : InducesEdges G U.Y (U.e.comp (Module.Dual.eval S Mi))
      (fun x => directImagePsi G P X i x h hx))
    (hv : InducesEdges G V.Y (V.e.comp (Module.Dual.eval S (coh (structureComplex G C Y) i)))
      (fun x => directImagePsi G P Y i x k hy)) :
    ∃! m : ShtukaHom V.Y U.Y, ∀ z,
      m.toLinearMap (V.e z) = U.e ((structurePullback G C f i).dualMap.dualMap z) := by
  let l := structurePullback G C f i
  let d := l.dualMap.dualMap
  let m := U.conjugateLinearMap G V d
  have hm (z) : m (V.e z) = U.e (d z) := U.conjugateLinearMap_apply G V d z
  let evalX := Module.Dual.eval S Mi
  let evalY := Module.Dual.eval S (coh (structureComplex G C Y) i)
  have hm_eval (z) : m (V.e (evalY z)) = U.e (evalX (l z)) := by
    rw [hm]
    exact congrArg U.e (DFunLike.congr_fun (Module.Dual.eval_naturality l) z)
  have commute (v w) (hw : w.asIdeal.LiesOver v.asIdeal) j :
      (U.Y.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j) m)) =
        (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) m).comp
          (V.Y.edge v w hw j).toLinearMap := by
    let x : PlaceIndex F H := ⟨v, w, hw⟩
    let p := globalToPuncturedDisc G v w (𝓞 F) j
    let q := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
    let p' := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
    let lD := PullbackModule.map (localDiscMap w) l
    obtain ⟨bU, bU_gen, bU_edge⟩ := hu x j
    obtain ⟨bV, bV_gen, bV_edge⟩ := hv x j
    have hb : (PullbackModule.map p' m).comp bV = bU.comp lD := by
      apply PullbackModule.semilinear_ext
      intro z
      simp only [LinearMap.comp_apply, bV_gen, p', x, lD, PullbackModule.map_tmul,
        LinearMap.comp_apply, hm_eval, bU_gen, evalX, evalY]
    let : Field (PuncturedDivisionDisc G v w (𝓞 F) j) := puncturedDivisionDiscField G hw j
    let : Field (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)) := puncturedDivisionDiscField G hw _
    have := hy i (by omega)
    have hsurj := pullback_eval_surjective (M := coh (structureComplex G C Y) i)
      (q.comp (p.comp (GlobalDisc.fromBase F H (𝓞 F))))
      (q.injective.comp ((globalToPuncturedDisc_injective G hw j).comp
        (GlobalDisc.fromBase_bijective F H).injective))
    apply pullback_ext₂_of_surjective p q V.e V.bij.surjective evalY hsurj
    intro y
    simp only [p, q, LinearMap.comp_apply, PullbackModule.map_tmul, hm_eval,
      LinearEquiv.coe_toLinearMap, evalX, evalY]
    have eU := bU_edge (l y)
    have eV := bV_edge y
    conv at eU => lhs; simp only [LinearMap.comp_apply, x]
    conv at eV => lhs; simp only [LinearMap.comp_apply, x]
    rw [eU, eV]
    have eq := DFunLike.congr_fun hb
      (directImagePsi G P Y i x k hy (PullbackModule.tmul (localDiscMap w) 1 y))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at eq
    rw [eq, ← directImagePsi_natural G P X i f h k hx hy x, PullbackModule.map_tmul]
  refine ⟨⟨m, commute⟩, hm, ?_⟩
  rintro ⟨m', hcomm⟩ hm'
  have he : m' = m := by
    ext z
    obtain ⟨y, rfl⟩ := V.bij.surjective z
    exact (hm' y).trans (hm y).symm
  subst m'
  rfl

/-- Paper: Complete Corollary IV.2.5.3.4, p. 428. Dividing by torsion
preserves the ability to lift fixed vectors. -/
theorem fixed_mod_torsion {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    (N : Type) [AddCommGroup N] [Module A.W N] [Module.Finite A.W N]
    (ψ : N →ₛₗ[A.varphi.toRingHom] N) (m : N)
    (hm : ψ m - m ∈ Submodule.torsion A.W N) :
    ∃ n : N, ψ n = n ∧ n - m ∈ Submodule.torsion A.W N := by
  let T := Submodule.torsion A.W N
  have stable (z : T) : ψ z ∈ T := by
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp z.property
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨A.varphi r,
      mem_nonZeroDivisors_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _ A.varphi.injective
        r.property)⟩, ?_⟩
    change A.varphi.toRingHom (r : A.W) • ψ (z : N) = 0
    rw [← map_smulₛₗ, show (r : A.W) • (z : N) = 0 from hr, map_zero]
  let u := (ψ.domRestrict T).codRestrict T stable
  obtain ⟨z, hz⟩ := one_sub_surjective A u ⟨_, hm⟩
  have eq : (z : N) - ψ z = ψ m - m := congrArg Subtype.val hz
  refine ⟨m + z, ?_, ?_⟩
  · rw [map_add]
    calc
      _ = m + ((ψ m - m) + ψ z) := by abel
      _ = m + z := by rw [← eq, sub_add_cancel]
  · rw [add_sub_cancel_left]
    exact z.property

section PointCohomology

private theorem point_cohomology (C : DeformedDeRhamAlgebraModel G) :
    ∃ (X : Sm) (_ : PlaceIndex F H), IsIso X.obj.hom ∧
      ∀ a, Nonempty (coh (A := S) (structureComplex G C X) a ≅
        coh (A := S) ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of S S)) a) := by
  obtain ⟨X, D, x, _, hi, hs, _, ⟨e⟩, _⟩ := crystal_criterion_witness G
  let L := moduleCatLift S
  have : L.Faithful :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} S ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := S)).toRingHom).Faithful)
  have : L.Full :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} S ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := S)).toRingHom).Full)
  have hd : deformedDeRham G X = crystalCohomology G D.coeff := by
    rw [deformedDeRham_def, deformedDeRhamComplex_def, crystalCohomology, hs]
  let K := (C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S)).obj (op X)
  let j : L.mapDerivedCategory.obj (structureComplex G C X) ≅
      L.mapDerivedCategory.obj D.M :=
    L.mapDerivedCategoryFactors.app K ≪≫ C.underlying X ≪≫ eqToIso hd ≪≫ D.computes.symm
  refine ⟨X, x, hi, fun a => ?_⟩
  let d : L.obj (coh (A := S) (structureComplex G C X) a) ≅ L.obj (coh (A := S) D.M a) :=
    ((L.mapDerivedCategoryHomologyIso a).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ a).mapIso j ≪≫
      (L.mapDerivedCategoryHomologyIso a).app _
  exact ⟨L.preimageIso d ≪≫ (DerivedCategory.homologyFunctor _ a).mapIso e⟩

private theorem single_finite {R : Type} [CommRing R] (K : DerivedCategory (ModuleCat.{0} R))
    (e : ∀ a, Nonempty (coh (A := R) K a ≅
      coh (A := R) ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) a)) :
    finiteThrough (A := R) K 0 ∧ Nonempty (coh (A := R) K 0 ≃ₗ[R] R) := by
  let L := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)
  let d : coh (A := R) K 0 ≃ₗ[R] R := ((e 0).some ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (ModuleCat.of R R)).toLinearEquiv
  refine ⟨fun a _ => ?_, ⟨d⟩⟩
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have : Subsingleton (coh (A := R) K a) := ModuleCat.isZero_iff_subsingleton.mp
      ((DerivedCategory.isZero_of_isGE L 0 a ha).of_iso
        (e a).some)
    infer_instance
  · exact Module.Finite.equiv d.symm
  · have : Subsingleton (coh (A := R) K a) := ModuleCat.isZero_iff_subsingleton.mp
      ((DerivedCategory.isZero_of_isLE L 0 a ha).of_iso
        (e a).some)
    infer_instance

end PointCohomology

/-- Paper: Complete IV.2.5.3, p. 425. Joint nonzero test with X the base,
i=0, and the identity pullback. -/
theorem directImage_witness :
    ∃ (C : DeformedDeRhamAlgebraModel G) (P : StructureComparisons G C) (X : Sm)
      (h : IsProper X.obj.hom) (x : PlaceIndex F H),
      let K := structureComplex G C X
      let M := coh (A := S) K 0
      IsIso X.obj.hom ∧ Nontrivial M ∧ Module.Projective S M ∧
        geometricBetti (P.period X h x).etale 0 = 1 ∧
        ∃ (hf : finiteThrough (A := S) K 0) (T : ShtukaOn G M 1),
          InducesEdges G T.Y T.e (fun w => directImagePsi G P X 0 w h hf) ∧
          (∃ f : ShtukaHom T.Y T.Y,
            ∀ m, f.toLinearMap (T.e m) = T.e (structurePullback G C (𝟙 X) 0 m)) ∧
          Nonempty (ShtukaOn G (Module.Dual S (Module.Dual S M)) 1) := by
  obtain ⟨C, ⟨P⟩⟩ := structureComparisons_exist G
  obtain ⟨X, x, hi, e⟩ := point_cohomology G C
  have h : IsProper X.obj.hom := inferInstance
  obtain ⟨hf, ⟨d⟩⟩ := single_finite _ e
  let M := coh (A := S) (structureComplex G C X) 0
  have hp : Module.Projective S M := Module.Projective.of_equiv d.symm
  have hr : Module.finrank S M = 1 := d.finrank_eq.trans (Module.finrank_self S)
  have hb := (directImage_rank G P X 0 x h hf hp).symm.trans hr
  have ht := directImage G P X 0 h hf hp
  have ht' : ∃ T : ShtukaOn G M (Module.finrank S M),
      InducesEdges G T.Y T.e (fun w => directImagePsi G P X 0 w h hf) := ht
  rw [hr] at ht'
  obtain ⟨T, ht⟩ := ht'
  obtain ⟨r, U, -, hu⟩ := directImage_hull G P X 0 h hf
  have h1 : r = 1 := (hu x).trans hb
  subst r
  exact ⟨C, P, X, h, x, hi, d.symm.injective.nontrivial, hp, hb, hf, T, ht,
    (directImage_pullback G P X 0 (𝟙 X) h h hf hf T T ht ht).exists, ⟨U⟩⟩

end ShtukaStructure
end Masullo.PartIV.Shtukas
