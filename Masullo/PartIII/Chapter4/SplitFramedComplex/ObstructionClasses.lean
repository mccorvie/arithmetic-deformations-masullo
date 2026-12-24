module

public import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionSite
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionResidue
import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionClasses_Imports

/-! The two families of monomial classes in Complete (III.4.6.2.3), p. 359. -/

public section
noncomputable section
namespace Masullo.ADIII.ObstructionTransport

open NumberField IsDedekindDomain CategoryTheory Limits
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Lifting
open scoped Pointwise
variable {O : Type} [CommRing O] {t : O}
variable {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]

-- Cancel one parameter at a time to pass from the residue basis to all powers.
private theorem reflects_pow (f : X →ₗ[O] Y) (ht : IsSMulRegular Y t)
    (hi : Function.Injective (f.reduceModIdeal (Ideal.span {t}))) (n : ℕ) (x : X)
    (hx : ∃ y, f x = t^n • y) : ∃ z, x = t^n • z := by
  induction n generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hx
    have hm : f x ∈ (Ideal.span {t} • ⊤ : Submodule O Y) := by
      rw [hy, pow_succ', mul_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) Submodule.mem_top
    have hx : x ∈ (Ideal.span {t} • ⊤ : Submodule O X) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply hi
      rw [LinearMap.reduceModIdeal_apply, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hm
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨z, _, rfl⟩ := hx
    rw [map_smul, pow_succ', mul_smul] at hy
    obtain ⟨u, hu⟩ := ih z ⟨y, ht hy⟩
    exact ⟨u, by rw [hu, pow_succ', mul_smul]⟩

private theorem lift_bijective (f : X →ₗ[O] Y) (ht : IsSMulRegular Y t)
    (hf : Function.Bijective (f.reduceModIdeal (Ideal.span {t}))) :
    Function.Bijective (AdicCompletion.map (Ideal.span {t}) f) := by
  refine ⟨AdicCompletion.map_injective_of_comap_pow_smul_top_le (k := 0) ?_,
    AdicCompletion.map_surjective_of_mkQ_comp_surjective ?_⟩
  · intro n x hx
    rw [Submodule.mem_comap, Nat.add_zero, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, _, hy⟩ := hx
    obtain ⟨u, hu⟩ := reflects_pow f ht hf.1 n x ⟨y, hy.symm⟩
    rw [Ideal.span_singleton_pow, hu]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  · intro y
    obtain ⟨z, rfl⟩ := hf.2 y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨x, rfl⟩

/-- A complete regular module with a specified basis modulo the parameter
identifies with the completion of the free module on the same generators. -/
theorem lift_generators {ι : Type} (V : ModuleCat.{0} O) (b : ι → V)
    (hc : IsAdicComplete (Ideal.span {t}) V) (ht : IsSMulRegular V t)
    (hb : Function.Bijective ((Finsupp.linearCombination O b).reduceModIdeal (Ideal.span {t}))) :
    ∃ e : V ≅ ModuleCat.of O (AdicCompletion (Ideal.span {t}) (ι →₀ O)),
      ∀ i, e.hom (b i) = AdicCompletion.of (Ideal.span {t}) _ (Finsupp.single i 1) := by
  let m := Ideal.span {t}
  let f := Finsupp.linearCombination O b
  let a : AdicCompletion m (ι →₀ O) ≃ₗ[O] V :=
    (LinearEquiv.ofBijective ((AdicCompletion.map m f).restrictScalars O)
      (lift_bijective f ht hb)).trans (AdicCompletion.ofLinearEquiv m _).symm
  refine ⟨a.symm.toModuleIso, fun i ↦ ?_⟩
  apply a.symm_apply_eq.mpr
  change b i = (AdicCompletion.ofLinearEquiv m _).symm
    (AdicCompletion.map m f (AdicCompletion.of m _ (Finsupp.single i 1)))
  rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  simp only [f, Finsupp.linearCombination_single, one_smul]

end Lifting

-- Naturality of the explicit Milnor unit. The corresponding argument in
-- LubinTateCrystals is private to the crystal comparison.
section CompletionNaturality

open CochainComplex HomComplex

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

private theorem completion_lift_f {K L N : CochainComplex 𝒜 ℤ} (d : K ⟶ L) (i : N ⟶ K)
    (h : δ (-1) 0 (0 : Cochain N L (-1)) + Cochain.ofHom (i ≫ d) = 0) (p : ℤ) :
    (mappingCocone.lift d i 0 h).f p = i.f p ≫ (mappingCocone.inl d).v p p (add_zero p) := by
  rw [← Category.comp_id ((mappingCocone.lift d i 0 h).f p),
    ← mappingCocone.id_X d p (p + -1) rfl, Preadditive.comp_add,
    mappingCocone.lift_f_fst_f_assoc, mappingCocone.lift_f_snd_v_assoc,
    Cochain.zero_v, zero_comp, add_zero]

private theorem completion_inl_map {K L K' L' : CochainComplex 𝒜 ℤ} (d : K ⟶ L) (e : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (h : d ≫ b = a ≫ e) (p : ℤ) :
    (mappingCocone.inl d).v p p (add_zero p) ≫
        ((mappingCone.map d e a b h)⟦(-1 : ℤ)⟧').f p =
      a.f p ≫ (mappingCocone.inl e).v p p (add_zero p) := by
  simp only [Int.reduceNeg, shiftFunctor_obj_X', mappingCocone, mappingCocone.inl,
    Cochain.rightShift_v _ (-1) 0 (zero_add _) p p (add_zero p) (p + -1) rfl,
    shiftFunctor_obj_X, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.comp_id, mappingCone.map, shiftFunctor_map_f', mappingCone.inl_v_desc_f,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

private theorem completion_lift_natural {K L U V : CochainComplex 𝒜 ℤ} (f : K ⟶ L)
    (d : U ⟶ U) (e : V ⟶ V) (a : U ⟶ V) (h : d ≫ a = a ≫ e)
    (i : K ⟶ U) (j : L ⟶ V)
    (hi : δ (-1) 0 (0 : Cochain K U (-1)) + Cochain.ofHom (i ≫ d) = 0)
    (hj : δ (-1) 0 (0 : Cochain L V (-1)) + Cochain.ofHom (j ≫ e) = 0)
    (hf : f ≫ j = i ≫ a) :
    f ≫ mappingCocone.lift e j 0 hj =
      mappingCocone.lift d i 0 hi ≫ (mappingCone.map d e a a h)⟦(-1 : ℤ)⟧' := by
  let m : mappingCocone d ⟶ mappingCocone e := (mappingCone.map d e a a h)⟦(-1 : ℤ)⟧'
  have hm (p : ℤ) : (mappingCocone.inl d).v p p (add_zero p) ≫ m.f p =
      a.f p ≫ (mappingCocone.inl e).v p p (add_zero p) :=
    completion_inl_map d e a a h p
  suffices f ≫ mappingCocone.lift e j 0 hj = mappingCocone.lift d i 0 hi ≫ m from this
  apply HomologicalComplex.hom_ext
  intro p
  have hp := congrArg (fun g ↦ g.f p) hf
  simp only [HomologicalComplex.comp_f] at hp ⊢
  rw [completion_lift_f, completion_lift_f, Category.assoc, hm,
    ← Category.assoc, hp, Category.assoc]

private theorem completion_product_natural {C : Type*} [Category* C] {K L : C}
    {U V : ℕ → C} [HasProduct U] [HasProduct V] (f : K ⟶ L)
    (g : ∀ n, U n ⟶ V n) (i : ∀ n, K ⟶ U n) (j : ∀ n, L ⟶ V n)
    (h : ∀ n, f ≫ j n = i n ≫ g n) :
    f ≫ Pi.lift j = Pi.lift i ≫ Limits.Pi.map g := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, h]

variable {Λ : Type*} [CommRing Λ] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

private theorem completion_map_natural (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    f ≫ derivedElemCompletionMap t L =
      derivedElemCompletionMap t K ≫ derivedElemCompletionMapF t f := by
  obtain ⟨hK, eK⟩ := derivedElemCompletionMap_lift t K
  obtain ⟨hL, eL⟩ := derivedElemCompletionMap_lift t L
  let g : ∀ n, derivedElemStage t K n ⟶ derivedElemStage t L n :=
    fun _ ↦ mappingCone.map _ _ f f (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  rw [eK, eL, derivedElemCompletionMapF_def]
  refine completion_lift_natural f (derivedElemOneMinusShift t K) (derivedElemOneMinusShift t L)
    (Limits.Pi.map g) ?_ _ _ hK hL ?_
  refine completion_product_natural f g
    (fun n ↦ mappingCone.inr (t ^ (n + 1) • 𝟙 K))
    (fun n ↦ mappingCone.inr (t ^ (n + 1) • 𝟙 L)) ?_
  intro n
  have sq : (t ^ (n + 1) • 𝟙 K) ≫ f = f ≫ (t ^ (n + 1) • 𝟙 L) := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  exact (mappingCone.triangleMap _ _ f f sq).comm₂.symm

end CompletionNaturality

section Vertex

open HTPresentation
open scoped TensorProduct Simplicial ChangeOfRings Classical
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "O" => htFibreRing M v w
local notation "S" => PowerSeries (𝓞 H)
local notation "f₀" => toHtFibreRing M v w
local notation "J" => twistedHtFibreRing M v w
private def vertexCoeff : 𝓞 H →+* O := (toHtFibreRing M v w).comp (PowerSeries.C.comp
  (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)
local notation "σ₀" => vertexCoeff M v w

private theorem vertex_map {R T : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ T) (x : R) :
    ((adamsComplexExtFunctor M).map f).f 0 (vertexPower M v R x) =
      vertexPower M v T (f.hom x) := by
  let U : Finset R := {x}
  let V : Finset T := {f.hom x}
  have h : ∀ u ∈ U, f.hom u ∈ V := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact Finset.mem_singleton_self _
  let Y : MvPolynomial (Fin (0+1) × U) S :=
    MvPolynomial.X (0, ⟨x, Finset.mem_singleton_self _⟩)
  have hY := adamsComplexOfSetMap_f_toFactorialCompletion M f.hom h 0 (Y ^ v.asIdeal.absNorm)
  simp only [Y, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at hY
  let E := (adamsComplexFunctor M).obj R
  let i := E.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
  let a := adamsComplexFromSet M R U
  let b := adamsComplexFromSet M T V
  let u := adamsComplexOfSetMap M f.hom h
  have hn : a.f 0 ≫ ((adamsComplexFunctor M).map f).f 0 = u.f 0 ≫ b.f 0 :=
    (congrArg (fun k ↦ k.f 0) (adamsComplexFromSet_naturality_of_mem M f h)).symm
  unfold vertexPower
  change (HomologicalComplex.extendMap ((adamsComplexFunctor M).map f)
    ComplexShape.embeddingUpNat).f _ _ = _
  erw [HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingUpNat_f 0),
    ModuleCat.comp_apply, show ∀ z, i.hom (i.inv z) = z from ConcreteCategory.congr_hom i.inv_hom_id,
    ModuleCat.comp_apply, show ∀ z, ((adamsComplexFunctor M).map f).f 0 (a.f 0 z) =
      b.f 0 (u.f 0 z) from ConcreteCategory.congr_hom hn]
  dsimp only
  congr 2
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (adamsComplexOfSet_X M T V 0))).injective
  conv_rhs => erw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
  exact hY

private def asModule (X : SimplexCategory ⥤ CommAlgCat.{0} S) (n : SimplexCategory) :
    (RelativeAlgebra.underlying O).obj ((reduce f₀ X).obj n) ≅
    (ModuleCat.extendScalars f₀).obj ((RelativeAlgebra.underlying S).obj (X.obj n)) :=
  let : Algebra S O := (f₀).toAlgebra
  let E := (ModuleCat.restrictScalars f₀).obj (ModuleCat.of O O)
  have : IsScalarTower S O E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : E ≃ₗ[O] O := LinearEquiv.refl O O
  let e := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl S (X.obj n))
  e.symm.toModuleIso

private theorem vertex_linear (R : CommAlgCat.{0} (𝓞 H)) :
    let C := (adamsComplexExtFunctor M).obj R
    let U := (ModuleCat.extendRestrictScalarsAdj f₀).unit.app (C.X 0)
    ∃ b : R →ₛₗ[σ₀] (ModuleCat.extendScalars f₀).obj (C.X 0),
      ∀ x, b x = U (vertexPower M v R x) := by
  intro C U
  let : Algebra O (J ⊗[𝓞 H] R) := instAlgebraHtTwistedAlgebra M v w R
  obtain ⟨P, u, hp, hu⟩ := twistedData M R v f₀ (toHtFibreRing_divisionFactor M v w)
    J (twistedHtFibreRingEquiv M v w) (twistedHtFibreRing_algebraMap_B M v w) (fun _ => rfl)
  let X := (adamsCosimplicialFunctor M).obj R
  let e := (ModuleCat.extendScalars f₀).mapIso (htAdamsTermIso M R 0)
  let a := asModule M v w X ⦋0⦌
  let : Module O (J ⊗[𝓞 H] R) := Algebra.toModule
  let r : R →ₛₗ[σ₀] (J ⊗[𝓞 H] R) :=
    { toFun := fun x ↦ (1 : J) ⊗ₜ[𝓞 H] x
      map_add' := fun x y ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun b x ↦ by
        change (1 : J) ⊗ₜ[𝓞 H] (b • x) =
          ((twistedHtFibreRingEquiv M v w).symm ((σ₀) b) ⊗ₜ[𝓞 H] (1 : R)) *
          ((1 : J) ⊗ₜ[𝓞 H] x)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl }
  refine ⟨(e.inv.hom.comp (a.hom.hom.comp u.toLinearMap)).comp r, fun x ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  have he : (htAdamsTermIso M R 0).hom (vertexPower M v R x) = power M R v x :=
    readPower M R v x
  change e.hom (e.inv (a.hom (u ((1 : J) ⊗ₜ[𝓞 H] x)))) =
    (ModuleCat.extendScalars f₀).map (htAdamsTermIso M R 0).hom ((1 : O) ⊗ₜ[S,f₀] vertexPower M v R x)
  erw [show ∀ z, e.hom (e.inv z) = z from ConcreteCategory.congr_hom e.inv_hom_id,
    ← hp x, hu x, ModuleCat.ExtendScalars.map_tmul, he]
  rfl

end Vertex

section ClassTransport

open CochainComplex.DerivedExtensionScalars
variable {S O : Type} [CommRing S] [CommRing O]
  (f : S →+* O) (t : S)

private theorem class_transport (K L : CochainComplex (ModuleCat.{0} S) ℤ) :
    let D := derivedExtensionScalarsGeneral.{0,0,0} f
    let E := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
    let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    ∀ (_ : IsIso (D.comparison.app L)) (a : (E.obj K).cycles 0)
      (y : H₀.obj (D.functor.obj (DerivedCategory.Q.obj K))),
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    let V := DerivedCategory.Q ⋙ (D).functor ⋙ H₀
    ((H₀).map ((D).comparison.app K) ≫ q.hom.app ((E).obj K)) y =
      ((E).obj K).homologyπ 0 a →
    ∃ j : ((E).obj L).cycles 0 ⟶ V.obj (derivedElemCompletion t L),
      ∀ u : K ⟶ L,
        V.map (derivedElemCompletionMapF t u) (V.map (derivedElemCompletionMap t K) y) =
          j (HomologicalComplex.cyclesMap ((E).map u) 0 a) := by
  intro D E H₀ hL a y q V hy
  let e := (H₀).mapIso (asIso ((D).comparison.app L)) ≪≫ q.app ((E).obj L)
  refine ⟨((E).obj L).homologyπ 0 ≫ e.inv ≫ V.map (derivedElemCompletionMap t L), fun u ↦ ?_⟩
  have he : V.map u ≫ e.hom =
      ((H₀).map ((D).comparison.app K) ≫ q.hom.app ((E).obj K)) ≫
        HomologicalComplex.homologyMap ((E).map u) 0 := by
    change (H₀).map ((D).functor.map (DerivedCategory.Q.map u)) ≫
      (H₀).map ((D).comparison.app L) ≫ q.hom.app ((E).obj L) = _
    erw [← Category.assoc, ← Functor.map_comp, (D).comparison.naturality,
      Functor.map_comp, Category.assoc, q.hom.naturality, Category.assoc]
    rfl
  have hz : e.hom (V.map u y) =
      ((E).obj L).homologyπ 0 (HomologicalComplex.cyclesMap ((E).map u) 0 a) := by
    refine (ConcreteCategory.congr_hom he y).trans ?_
    rw [ModuleCat.comp_apply, hy]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ((E).map u) 0) a
  erw [← ModuleCat.comp_apply, ← V.map_comp, ← completion_map_natural, V.map_comp,
    ModuleCat.comp_apply]
  change _ = V.map (derivedElemCompletionMap t L) (e.inv ((E.obj L).homologyπ 0 _))
  rw [← hz]
  exact congrArg (V.map (derivedElemCompletionMap t L))
    (ConcreteCategory.congr_hom e.hom_inv_id (V.map u y)).symm

end ClassTransport

section Source

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "O" => htFibreRing M v w
local notation "t" => toHtFibreRing M v w PowerSeries.X
local notation "m" => Ideal.span {t}
local notation "P" => PolynomialAlg (𝓞 H)
local notation "Poly" d => MvPolynomial (Fin d) (𝓞 H)

/-- The first fibre of the intrinsic completed Adams model on polynomials. -/
@[expose] def adamsH0 : P ⥤ ModuleCat.{0} O :=
  polynomialAdams M ⋙ DerivedCategory.Q ⋙ derivedBaseChangeFunctor (toHtFibreRing M v w) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0

-- Specify the universal class via the uncompleted first vertex and the completion unit.
private def isVertex (x : (adamsH0 M v w).obj ⟨1⟩) : Prop :=
  let R := (polynomialChart H 1).ring.obj
  let C := (adamsComplexExtFunctor M).obj R
  let f := toHtFibreRing M v w
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f
  let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
  let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app (C.X 0)
  ∃ (a : A.cycles 0) (y : H₀.obj (D.functor.obj (DerivedCategory.Q.obj C))),
    A.iCycles 0 a = u (vertexPower M v R (MvPolynomial.X 0)) ∧
    (H₀.map (D.comparison.app C) ≫ q.hom.app A) y = A.homologyπ 0 a ∧
    H₀.map (D.functor.map (DerivedCategory.Q.map (derivedElemCompletionMap PowerSeries.X C))) y = x

private theorem exists_vertex (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ x, isVertex M v w x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  let R := (polynomialChart H 1).ring
  let frame := (polynomialChart H 1).pres
  obtain ⟨_, hD, _, he⟩ := adamsComplex_integralHodgeTate_bockstein M v w hw
    (localGround_nonempty g hw).some π hπ R 1 frame (polyFrameTaylor H 1).etale
  obtain ⟨_, _, _, _, _, _, ⟨a, _, ha, _, _⟩, _⟩ := he 0
  let C := (adamsComplexExtFunctor M).obj R.obj
  let f := toHtFibreRing M v w
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f
  let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
  have hi : IsIso (D.comparison.app C) := hD
  let e := H₀.mapIso (asIso (D.comparison.app C)) ≪≫ q.app A
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective (A.homologyπ 0 a)
  exact ⟨_, a, y, ha, hy, rfl⟩

private def pullVertex (x : (adamsH0 M v w).obj ⟨1⟩) {d : ℕ} (p : Poly d) :
    (adamsH0 M v w).obj ⟨d⟩ :=
  (adamsH0 M v w).map (X := ⟨1⟩) (Y := ⟨d⟩) (MvPolynomial.aeval fun _ ↦ p) x

private def powers (x : (adamsH0 M v w).obj ⟨1⟩) (d : ℕ) (ν : Fin d →₀ ℕ) :
    (adamsH0 M v w).obj ⟨d⟩ :=
  pullVertex M v w x (MvPolynomial.monomial ν 1)

/-- Paper: Complete (III.4.6.2.3), p. 359, first line. In the residue
fibre of the uncompleted Adams model the vertex powers give the degree-zero
basis and negative degree −1 vanishes. Only substitutions by single
monomials into the universal vertex enter this calculation. -/
private theorem vertex_residue_basis (hw : w.asIdeal.LiesOver v.asIdeal) (d : ℕ) :
    let T := (polynomialChart H 1).ring.obj
    let R := (polynomialChart H d).ring.obj
    let C := adamsComplexExtFunctor M
    let f := toHtFibreRing M v w
    let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f
    let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (C.obj T)
    let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app ((C.obj T).X 0)
    let G := C ⋙ DerivedCategory.Q ⋙ D.functor
    ∀ (a : A.cycles 0) (y : H₀.obj (G.obj T)),
      A.iCycles 0 a = u (vertexPower M v T (MvPolynomial.X 0)) →
      (H₀.map (D.comparison.app (C.obj T)) ≫ q.hom.app A) y = A.homologyπ 0 a →
      ResidueBasis t (G.obj R) (fun ν : Fin d →₀ ℕ ↦ H₀.map (G.map (X := T) (Y := R)
        (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 ↦ MvPolynomial.monomial ν 1))) y) := by
  sorry

private theorem completed_vertex_basis (hw : w.asIdeal.LiesOver v.asIdeal)
    (ht : IsSMulRegular O t)
    (x : (adamsH0 M v w).obj ⟨1⟩) (hx : isVertex M v w x) (d : ℕ) :
    let V := (adamsH0 M v w).obj ⟨d⟩
    IsAdicComplete m V ∧ IsSMulRegular V t ∧
      Function.Bijective ((Finsupp.linearCombination O (powers M v w x d)).reduceModIdeal m) := by
  intro V
  let T := (polynomialChart H 1).ring.obj
  let R := (polynomialChart H d).ring
  let C := adamsComplexExtFunctor M
  let f := toHtFibreRing M v w
  let D := derivedBaseChangeFunctor f
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let G := C ⋙ DerivedCategory.Q ⋙ D
  let B := DerivedCategory.Q ⋙ D ⋙ H₀
  let u := derivedElemCompletionMap (PowerSeries.X : PowerSeries (𝓞 H)) (C.obj R.obj)
  let i := D.map (DerivedCategory.Q.map u)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨U, ⟨e⟩⟩ := deformedDeRham_integralHodgeTate_completed M v w hw
    (localGround_nonempty g hw).some π hπ R d (polynomialChart H d).pres (polyFrameTaylor H d).etale
  obtain ⟨a, y, ha, hy, hx'⟩ := hx
  let k := fun ν : Fin d →₀ ℕ ↦ C.map (X := T) (Y := R.obj)
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 ↦ MvPolynomial.monomial ν 1))
  let b := fun ν ↦ B.map (k ν) y
  have hb : ResidueBasis t (G.obj R.obj) b := vertex_residue_basis M v w hw d a y ha hy
  have hp : powers M v w x d = fun ν ↦ H₀.map i (b ν) := by
    funext ν
    change B.map (derivedElemCompletionMapF PowerSeries.X (k ν)) x = B.map u (B.map (k ν) y)
    have h : x = B.map (derivedElemCompletionMap PowerSeries.X (C.obj T)) y := hx'.symm
    rw [h]
    have heq := B.congr_map (completion_map_natural (PowerSeries.X : PowerSeries (𝓞 H)) (k ν))
    rw [B.map_comp, B.map_comp] at heq
    exact ConcreteCategory.congr_hom heq.symm y
  rw [hp]
  exact complete_basis ht (complete_of_model _ _ e) i (completion_mod f _ _) b hb

/-- Paper: Complete (III.4.6.2.3), p. 359, displayed divided relation for Y_f.
One polynomial in the enlarged presentation suffices. Its vertex power class is
the finite sum of the monomial power classes with Frobenius-twisted coefficients. -/
private theorem vertex_relation (hw : w.asIdeal.LiesOver v.asIdeal)
    (x : (adamsH0 M v w).obj ⟨1⟩) (hx : isVertex M v w x) {d : ℕ} (p : Poly d) :
    let σ := (toHtFibreRing M v w).comp (PowerSeries.C.comp
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)
    pullVertex M v w x p = ∑ ν ∈ p.support, σ (p.coeff ν) • powers M v w x d ν := by
  intro σ
  let f := toHtFibreRing M v w
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f
  let E := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let V := DerivedCategory.Q ⋙ D.functor ⋙ H₀
  let R := (polynomialChart H d).ring
  let T := (polynomialChart H 1).ring
  let C := adamsComplexExtFunctor M
  let K := C.obj T.obj
  let L := C.obj R.obj
  let g₀ : (Poly d) → (T.obj ⟶ R.obj) := fun z ↦ CommAlgCat.ofHom
    (MvPolynomial.aeval fun _ : Fin 1 ↦ z)
  let u := fun z ↦ C.map (g₀ z)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨_, hL, _⟩ := adamsComplex_integralHodgeTate_bockstein M v w hw
    (localGround_nonempty g hw).some π hπ R d (polynomialChart H d).pres (polyFrameTaylor H d).etale
  obtain ⟨a, y, ha, hy, hx'⟩ := hx
  obtain ⟨j, hj⟩ := class_transport f PowerSeries.X K L hL a y hy
  let z := fun r ↦ HomologicalComplex.cyclesMap (E.map (u r)) 0 a
  have hz (r : Poly d) : pullVertex M v w x r = j (z r) := by
    change V.map (derivedElemCompletionMapF PowerSeries.X (u r)) x = _
    rw [← hx']
    exact hj (u r)
  obtain ⟨b, hb⟩ := vertex_linear M v w R.obj
  have hi (r : Poly d) : (E.obj L).iCycles 0 (z r) = b r := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (E.map (u r)) 0) a).trans ?_
    rw [ModuleCat.comp_apply, ha]
    refine Eq.trans ?_ (hb r).symm
    let η := (ModuleCat.extendRestrictScalarsAdj f).unit
    refine (ConcreteCategory.congr_hom (η.naturality ((u r).f 0))
      (vertexPower M v T.obj (MvPolynomial.X 0))).symm.trans ?_
    have hr : (g₀ r).hom (MvPolynomial.X 0) = r :=
      MvPolynomial.aeval_X (fun _ : Fin 1 ↦ r) 0
    erw [ModuleCat.comp_apply, vertex_map M v (g₀ r), hr]
  have he : z p = ∑ ν ∈ p.support, σ (p.coeff ν) • z (MvPolynomial.monomial ν 1) := by
    apply (ModuleCat.mono_iff_injective ((E.obj L).iCycles 0)).mp inferInstance
    rw [hi, map_sum]
    conv_lhs => erw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have heq : MvPolynomial.monomial ν (p.coeff ν) =
        p.coeff ν • (MvPolynomial.monomial ν 1 : Poly d) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    erw [heq, map_smulₛₗ, map_smul, hi]
    rfl
  rw [hz, he, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, powers, hz]
    rfl

/-- Paper: Complete (III.4.6.2.3), p. 359. The images of the universal vertex
give integral coordinates and substitution acts on them by polynomial expansion. -/
theorem adams_generators (hw : w.asIdeal.LiesOver v.asIdeal) (ht : IsSMulRegular O t) :
    let V := adamsH0 M v w
    let σ := (toHtFibreRing M v w).comp (PowerSeries.C.comp
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)
    ∃ (b : ∀ d, (Fin d →₀ ℕ) → V.obj ⟨d⟩)
      (e : ∀ d, V.obj ⟨d⟩ ≅ ModuleCat.of O (AdicCompletion m ((Fin d →₀ ℕ) →₀ O))),
      (∀ d ν, (e d).hom (b d ν) = AdicCompletion.of m _ (Finsupp.single ν 1)) ∧
      ∀ {d r : ℕ} (φ : (Poly d) →ₐ[𝓞 H] (Poly r)) (ν : Fin d →₀ ℕ),
        let p := φ (MvPolynomial.monomial ν 1)
        V.map (X := ⟨d⟩) (Y := ⟨r⟩) φ (b d ν) =
          ∑ μ ∈ p.support, σ (p.coeff μ) • b r μ := by
  intro V σ
  obtain ⟨x, hx⟩ := exists_vertex M v w hw
  have hb (d : ℕ) := completed_vertex_basis M v w hw ht x hx d
  choose e he using fun d ↦ lift_generators (V.obj ⟨d⟩) (powers M v w x d)
    (hb d).1 (hb d).2.1 (hb d).2.2
  refine ⟨powers M v w x, e, he, ?_⟩
  intro d r φ ν p
  let a : (⟨1⟩ : P) ⟶ ⟨d⟩ := MvPolynomial.aeval (fun _ ↦ MvPolynomial.monomial ν 1)
  have ha : a ≫ (show (⟨d⟩ : P) ⟶ ⟨r⟩ from φ) =
      (show (⟨1⟩ : P) ⟶ ⟨r⟩ from MvPolynomial.aeval (fun _ ↦ p)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ (MvPolynomial.aeval (fun _ : Fin 1 ↦ MvPolynomial.monomial ν 1)
      (MvPolynomial.X i)) = MvPolynomial.aeval (fun _ : Fin 1 ↦ p) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change (V.map a ≫ V.map (X := ⟨d⟩) (Y := ⟨r⟩) φ) x = _
  rw [← V.map_comp, ha]
  exact vertex_relation M v w hw x hx p

end Source

section Framed

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "O" => htFibreRing M v w
local notation "t" => toHtFibreRing M v w PowerSeries.X
local notation "m" => Ideal.span {t}

/-- Termwise first-fibre base change of the polynomial framed complex. -/
@[expose] def framedTerms (d : ℕ) : CochainComplex (ModuleCat.{0} O) ℤ :=
  ((ModuleCat.extendScalars (toHtFibreRing M v w)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((M.framedComplex (polyFrameTaylor H d)).extend ComplexShape.embeddingUpNat)

/-- The first-fibre degree-zero monomial, before completion. -/
@[expose] def framedPower (d : ℕ) (ν : Fin d →₀ ℕ) : (framedTerms M v w d).X 0 :=
  let C := M.framedComplex (polyFrameTaylor H d)
  let D := C.extend ComplexShape.embeddingUpNat
  let z := (C.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).inv
    (fun _ ↦ PowerSeries.C (MvPolynomial.monomial (residueChar v • ν) 1))
  (ModuleCat.extendRestrictScalarsAdj (toHtFibreRing M v w)).unit.app (D.X 0) z

section Direction

variable {d : ℕ}
local notation "P" => MvPolynomial (Fin d) (𝓞 H)
local notation "τ" => polyFrameTaylor H d

private theorem direction_invariant_factor (i : Fin d) (b : P)
    (hb : (τ).lift i b = PowerSeries.C b) (a : PowerSeries P) :
    M.framedDirection τ i (PowerSeries.C b * a) =
      PowerSeries.C b * M.framedDirection τ i a := by
  apply PowerSeries.ext
  intro k
  simp only [IntegralModel.framedDirection, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    map_mul, hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem direction_one (i : Fin d) : M.framedDirection τ i 1 = 0 := by
  apply PowerSeries.ext
  intro k
  rw [IntegralModel.framedDirection, PowerSeries.coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
  have hr' : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  simp only [PowerSeries.coeff_one]
  split <;> simp [PowerSeries.coeff_one, hr']

private theorem quotient_dvd (p n : ℕ) (h : p ∣ n) :
    M.intQuotient (p : ℤ) ∣ M.intQuotient (n : ℤ) := by
  obtain ⟨a, rfl⟩ := h
  rw [M.intQuotient_natCast_eq_scalarQuotient, M.intQuotient_natCast_eq_scalarQuotient,
    Nat.cast_mul]
  refine ⟨(M.scalarQuotient a).subst (M.action.act p).toPowerSeries, ?_⟩
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec _).1, mul_comm (p : 𝓞 F), M.action.act_mul,
    TauCeti.FormalGroupHom.comp_toPowerSeries, ← (M.scalarQuotient_spec a).1,
    PowerSeries.subst_mul (M.action.act p).hasSubst, PowerSeries.subst_X (M.action.act p).hasSubst,
    ← (M.scalarQuotient_spec p).1, mul_assoc]

private theorem direction_divisible (i : Fin d) (p : ℕ) (μ : Fin d →₀ ℕ) (hp : p ∣ μ i) :
    ∃ y : PowerSeries P, M.framedDirection τ i (PowerSeries.C (MvPolynomial.monomial μ 1)) =
      M.intQuotient (p : ℤ) • y := by
  classical
  let e := μ.erase i
  let b : P := MvPolynomial.monomial e 1
  have hb : (τ).lift i b = PowerSeries.C b := by
    dsimp only [b]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd, map_finsuppProd]
    apply Finset.prod_congr rfl
    intro j hj
    have hij : i ≠ j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (h ▸ (show e i = 0 from Finsupp.erase_same))
    have hfix : (τ).lift i (MvPolynomial.X j) = PowerSeries.C (MvPolynomial.X j) := by
      simpa only [AlgHom.id_apply, ite_eq_right hij, add_zero] using (τ).shift i j
    simp only [map_pow, hfix]
  have hmul : MvPolynomial.monomial μ 1 = b * (MvPolynomial.X i ^ μ i : P) := by
    dsimp only [b, e]
    rw [MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, Finsupp.erase_add_single, mul_one]
  rw [hmul, map_mul, direction_invariant_factor M i b hb]
  cases h : μ i with
  | zero => exact ⟨0, by rw [pow_zero, map_one, direction_one, mul_zero, smul_zero]⟩
  | succ n =>
    rw [h] at hp
    obtain ⟨a, ha⟩ := quotient_dvd M p (n+1) hp
    have hd := M.framedDirection_monomial_intQuotient τ i n
    simp only [AlgHom.id_apply] at hd
    refine ⟨PowerSeries.C b * (PowerSeries.map (algebraMap (𝓞 H) P) a *
      PowerSeries.C (MvPolynomial.X i ^ n)), ?_⟩
    rw [hd, ha, map_mul, Algebra.smul_def, PowerSeries.algebraMap_apply'']
    ring

private theorem differential_divisible (p : ℕ) (ν : Fin d →₀ ℕ) :
    ∃ y : (Fin 1 ↪o Fin d) → PowerSeries P,
      M.framedDifferential τ 0 (fun _ ↦ PowerSeries.C (MvPolynomial.monomial (p • ν) 1)) =
        M.intQuotient (p : ℤ) • y := by
  choose y hy using fun i : Fin d ↦ direction_divisible M i p (p • ν) (dvd_mul_right p (ν i))
  refine ⟨fun I ↦ y (I 0), ?_⟩
  funext I
  simp only [IntegralModel.framedDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    (M.exists_framedLinear τ).choose_spec, hy, Pi.smul_apply]
  rw [Finset.sum_eq_single (0 : Fin (0 + 1))]
  · rw [Fin.val_zero, pow_zero, one_smul]
  · exact fun j _ hj ↦ (hj (by omega)).elim
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end Direction

private theorem p_quotient_zero (hw : w.asIdeal.LiesOver v.asIdeal) :
    toHtFibreRing M v w (M.intQuotient (residueChar v : ℤ)) = 0 := by
  obtain ⟨e, he⟩ := (htFibreRing_equiv_localDiscQuotient M v hw).2.2
  apply e.injective
  rw [map_zero, he, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod hw
  rw [hu]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
    (Finset.mem_Icc.mpr ⟨le_rfl, v.asIdeal.ramificationIdx_pos ℤ⟩)) _

private theorem extend_kills_scalar {R B : Type} [CommRing R] [CommRing B]
    (f : R →+* B) {X Y : ModuleCat.{0} R} (u : X ⟶ Y) (x : X)
    (r : R) (hr : f r = 0) (hu : ∃ y : Y, u x = r • y) :
    (ModuleCat.extendScalars f).map u ((ModuleCat.extendRestrictScalarsAdj f).unit.app X x) = 0 := by
  let η := (ModuleCat.extendRestrictScalarsAdj f).unit
  have e := ConcreteCategory.congr_hom (η.naturality u) x
  obtain ⟨y, hy⟩ := hu
  change η.app Y (u x) = _ at e
  rw [hy, map_smul, ModuleCat.restrictScalars.smul_def, hr, zero_smul] at e
  exact e.symm

/-- Paper: Complete (III.4.6.2.3), p. 359. In the termwise fibre the
framed differential kills each monomial whose exponents are multiples of p. -/
private theorem framedPower_closed (hw : w.asIdeal.LiesOver v.asIdeal) (d : ℕ) (ν : Fin d →₀ ℕ) :
    (framedTerms M v w d).d 0 1 (framedPower M v w d ν) = 0 := by
  let C := M.framedComplex (polyFrameTaylor H d)
  let E := ComplexShape.embeddingUpNat
  let D := C.extend E
  let i := C.extendXIso E (i := 0) (i' := (0 : ℤ)) rfl
  let j := C.extendXIso E (i := 1) (i' := (1 : ℤ)) rfl
  let x : C.X 0 := fun _ ↦ PowerSeries.C (MvPolynomial.monomial (residueChar v • ν) 1)
  refine extend_kills_scalar (toHtFibreRing M v w) (D.d 0 1) (i.inv x) _
    (p_quotient_zero M v w hw) ?_
  obtain ⟨y, hy⟩ := differential_divisible M (residueChar v) ν
  refine ⟨j.inv y, ?_⟩
  have h : i.inv ≫ D.d 0 1 = C.d 0 1 ≫ j.inv := by
    rw [C.extend_d_eq E (i := 0) (j := 1) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl]
    exact i.inv_hom_id_assoc _
  refine (ConcreteCategory.congr_hom h x).trans ?_
  have h' : C.d 0 1 x = M.intQuotient (residueChar v : ℤ) • (show C.X 1 from y) := hy
  change j.inv (C.d 0 1 x) = _
  rw [h', map_smul]

/-- Paper: Complete (III.4.6.2.3), p. 359. Monomial coordinates in the
completed free module, with the cycle representatives fixed. -/
theorem framed_generators (hw : w.asIdeal.LiesOver v.asIdeal) (ht : IsSMulRegular O t) (d : ℕ) :
    let A := framedTerms M v w d
    let L := derivedElemCompletion t A
    ∃ e : L.homology 0 ≅ ModuleCat.of O (AdicCompletion m ((Fin d →₀ ℕ) →₀ O)),
      ∀ ν : Fin d →₀ ℕ, ∃ a : L.cycles 0,
        L.iCycles 0 a = (derivedElemCompletionMap t A).f 0 (framedPower M v w d ν) ∧
        e.hom (L.homologyπ 0 a) = AdicCompletion.of m _ (Finsupp.single ν 1) := by
  intro A L
  let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
  obtain ⟨a, ha, hbasis⟩ : ∃ a : (Fin d →₀ ℕ) → A.cycles 0,
      (∀ ν, A.iCycles 0 (a ν) = framedPower M v w d ν) ∧
      ResidueBasis t (DerivedCategory.Q.obj A) (fun ν ↦ q.inv.app A (A.homologyπ 0 (a ν))) :=
    polynomial_residue_basis M (toHtFibreRing M v w) ht (residueChar v)
      (residueChar_prime v) (p_quotient_zero M v w hw) d (framedPower_closed M v w hw d)
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let u := derivedElemCompletionMap t A
  let b := fun ν ↦ q.inv.app A (A.homologyπ 0 (a ν))
  let k := H₀.map (DerivedCategory.Q.map u)
  obtain ⟨hc, hr, hb⟩ := complete_basis ht (complete_of_model t A (Iso.refl _))
    (DerivedCategory.Q.map u) (completion_unit_mod t A) b hbasis
  obtain ⟨e, he⟩ := lift_generators (H₀.obj (DerivedCategory.Q.obj L)) (fun ν ↦ k (b ν)) hc hr hb
  refine ⟨(q.app L).symm ≪≫ e, fun ν ↦ ⟨HomologicalComplex.cyclesMap u 0 (a ν), ?_, ?_⟩⟩
  · refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i u 0) (a ν)).trans ?_
    rw [ModuleCat.comp_apply, ha]
  · have hn : HomologicalComplex.homologyMap u 0 ≫ q.inv.app L = q.inv.app A ≫ k :=
      q.inv.naturality u
    have h : q.inv.app L (L.homologyπ 0 (HomologicalComplex.cyclesMap u 0 (a ν))) = k (b ν) := by
      have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality u 0) (a ν)
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hπ
      erw [← hπ]
      exact ConcreteCategory.congr_hom hn (A.homologyπ 0 (a ν))
    exact (congrArg e.hom h).trans (he ν)

end Framed

end Masullo.ADIII.ObstructionTransport
