module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmallCharts
public import Masullo.PartI.Chapter2.Globalisation.Hypersheaves
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Models_Imports
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete Proposition I.3.1.4.2, p. 81. The affine diagram and the geometric
comparisons needed for the localized Hodge–Tate spectral sequences. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.ADIV.Interpolation HodgeTateSpectral
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "t[" c "]" => algebraMap (Polynomial ℤ) Habiro c

private def modelTerm (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : Scheme.{0}) (i j : ℕ) :
    ModuleCat.{0} (localCycl p n) :=
  let O := localCycl p n
  let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
  let g := Limits.pullback.snd (specZIsTerminal.from Y) base
  let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
  let forms := (CochainComplex.single₀ _).obj (Ω.X j)
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
    (_root_.Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g forms)
  ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))

/-- The specified completed étale abutment, after base change. -/
private def modelTarget (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Descent.smoothSchemes.FullSubcategory) (d : ℕ) : ModuleCat.{0} (localCycl p n) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
    (localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧))

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section FormsDescent

variable (R : Type) [CommRing R] (Y : Scheme.{0})

local notation "bR" => Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
local notation "fZ" => specZIsTerminal.from Y
local notation "Ybase" => pullback fZ bR
local notation "gR" => pullback.snd fZ bR
local notation "qR" => pullback.fst fZ bR

/-- Preimages of affine opens of the original scheme under base change. -/
private def pulledBackOpens : (↥Y.affineOpens)ᵒᵈ ⥤ (Ybase).Opensᵒᵖ where
  obj U := op (qR ⁻¹ᵁ (OrderDual.ofDual U).val)
  map f := ((TopologicalSpace.Opens.map (qR).base).map
    (homOfLE (show _ ≤ _ from leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem pulledBack_affine (U : (↥Y.affineOpens)ᵒᵈ) :
    IsAffineOpen ((pulledBackOpens R Y).obj U).unop := by
  exact IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback fZ bR)
    (isAffineOpen_top _) (OrderDual.ofDual U).property (fun _ _ => trivial) (isAffineOpen_top _)
    (fun _ _ => trivial) (by simp [pulledBackOpens])

private theorem pulledBack_neighborhood (x : (Ybase).carrier) (U : Y.Opens) (hx : qR x ∈ U) :
    ∃ V : Y.affineOpens, qR x ∈ V.val ∧ V.val ≤ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := qR x) hx U.isOpen
  exact ⟨⟨V, hV⟩, hy, hVU⟩

private theorem pulledBack_filtered (x : (Ybase).carrier) :
    IsFiltered {i : (↥Y.affineOpens)ᵒᵈ // x ∈ ((pulledBackOpens R Y).obj i).unop} where
  nonempty := by
    obtain ⟨V, hV, _⟩ := pulledBack_neighborhood R Y x ⊤ trivial
    exact ⟨⟨OrderDual.toDual V, hV⟩⟩
  cocone_objs A B := by
    obtain ⟨V, hV, hle⟩ := pulledBack_neighborhood R Y x
      ((OrderDual.ofDual A.val).val ⊓ (OrderDual.ofDual B.val).val) ⟨A.property, B.property⟩
    exact ⟨⟨OrderDual.toDual V, hV⟩, homOfLE (hle.trans inf_le_left),
      homOfLE (hle.trans inf_le_right), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

open Stacks.Cohomology.ModuleComparison in
private theorem local_forms_acyclic {T : Type} [CommRing T] {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of T)) (U : X.Opens) (hU : IsAffineOpen U) (j : ℕ) :
    letI : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
      IsGrothendieckAbelian.enoughInjectives
    let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) (op U)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic ((Masullo.ADIV.relativeDeRhamComplex g).X j) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro n hn
  let M := g.relativeDifferentialForms (j : ℤ)
  have : M.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup (formBaseRing g) U n _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen X M U hU n hn).of_iso
    (hgroupRestrictScalarsIso ψ U n M)

/-- The diagram of untwisted forms on the preimages of affine opens. -/
private def affineOpenForms (j : ℕ) : (↥Y.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R :=
  (coverEvaluation (pulledBackOpens R Y) (formBaseRing gR) (globalAction gR)).obj
    ((Masullo.ADIV.relativeDeRhamComplex gR).X j)

private theorem affineOpenForms_descent (j : ℕ) :
    Nonempty (derivedRow (affineOpenForms R Y j) ≅
      resolvedHypercohomology gR ((CochainComplex.single₀ _).obj
        ((Masullo.ADIV.relativeDeRhamComplex gR).X j))) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing gR)) :=
    IsGrothendieckAbelian.enoughInjectives
  let M := (Masullo.ADIV.relativeDeRhamComplex gR).X j
  let h := formResolution gR ((CochainComplex.single₀ _).obj M)
  have := h.choose_spec.2.choose_spec
  exact cover_descent (pulledBackOpens R Y) (formBaseRing gR) (globalAction gR) M h.choose
    (pulledBack_filtered R Y) (fun i => local_forms_acyclic gR _ (pulledBack_affine R Y i) j)
    h.choose_spec.1 h.choose_spec.2.choose

end FormsDescent

section Twists

private theorem twist_trivial (p : Nat.Primes) (n : ℕ) [NeZero n] (j : ℕ) :
    Nonempty ((_root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)) : Type) ≃ₗ[localCycl p n] localCycl p n) := by
  let O := localCycl p n
  cases j with
  | zero => exact ⟨LinearEquiv.refl O O⟩
  | succ j =>
    let b := (conormalLine_basis p n).choose.dualBasis
    let e := b.equivFun.trans (LinearEquiv.funUnique Unit O O)
    exact ⟨(PiTensorProduct.congr (fun _ : Fin (j+1) => e)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (j+1)) O).toLinearEquiv⟩

private theorem affineOpenForms_term (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Scheme.{0}) (i j : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor _ (i : ℤ)).obj
      (derivedRow (affineOpenForms (localCycl p n) Y j)) ≅ modelTerm p n Y i j) := by
  dsimp only [modelTerm]
  let O := localCycl p n
  let g := pullback.snd (specZIsTerminal.from Y) (Spec.map (CommRingCat.ofHom (algebraMap ℤ O)))
  let M := (Masullo.ADIV.relativeDeRhamComplex g).X j
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)
  let W := H.obj (resolvedHypercohomology g ((CochainComplex.single₀ _).obj M))
  obtain ⟨e⟩ := affineOpenForms_descent O Y j
  obtain ⟨l⟩ := twist_trivial p n j
  exact ⟨H.mapIso e ≪≫ ((TensorProduct.congr (LinearEquiv.refl O W) l).trans
    (TensorProduct.rid O W)).toModuleIso.symm⟩

end Twists

section TopologyComparison

open Masullo.Complete.Globalisation CochainComplex.DerivedExtensionScalars
private theorem localFibre_zariski_etale (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {Y : Descent.smoothSchemes.FullSubcategory} (T : ThreeValues Y) :
    Nonempty (localFibre p n T.zar.sections ≅
      localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧)) := by
  let G := (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).functor
  have hc : cycl n ∈ primePowerScalars := by
    have h := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
    rwa [pow_one, ← hn] at h
  have hi : IsIso (G.map T.zariskiToEtale) :=
    TaylorBaseChange.isIso_extend_of_reduction (localPoint p n) t[cycl n]
      (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn ▸ p.property.one_lt, rfl⟩)).left
      ((localPoint_algebraMap p n (cycl n)).trans (evalLocal_cycl p n)) T.zariskiToEtale
      (zariskiToEtale_reduction T hc)
  obtain ⟨e⟩ := T.et_iso_etaleSections
  exact ⟨@asIso _ _ _ _ _ hi ≪≫ G.mapIso e⟩

end TopologyComparison


section AffineModel

open Descent.SmallCharts
open Masullo.Complete.Globalisation

attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

/-- The inclusion of the small category of smooth affine schemes in the finite-type schemes. -/
private def includeCharts : C ⥤ SchFT :=
  ObjectProperty.lift (fun Y : Descent.smoothSchemes.FullSubcategory =>
    QuasiCompact (specZIsTerminal.from Y.obj))
      (Descent.smoothSchemes.lift U smooth_U)
      (fun c => inferInstanceAs (QuasiCompact (specZIsTerminal.from (U.obj c))))

/-- Localize the original alternating Čech–Alexander diagram on smooth affine charts. -/
@[expose] public def chartInput (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (localCycl p n)) ℕ :=
  equiv.functor.leftOp ⋙ Original.ordinary ⋙
    (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)

/-- Ordinary forms over the base-changed affine algebras, with geometric substitutions. -/
private def chartForms (R : Type) [CommRing R] (j : ℕ) : Cᵒᵖ ⥤ ModuleCat.{0} R :=
  equiv.functor.leftOp ⋙ Masullo.ADII.Affine.deRham ⋙
    (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
    HomologicalComplex.eval _ _ j

private def chartRan (R : Type) [CommRing R] :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ (SchFTᵒᵖ ⥤ ModuleCat.{0} R) :=
  includeCharts.op.ran

private instance chartRan_additive (R : Type) [CommRing R] : (chartRan R).Additive := by
  dsimp only [chartRan]
  infer_instance

/-- The bounded-below derived diagram of the localized affine nerve. -/
@[expose] public def chartPlus (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Plus (Cᵒᵖ ⥤ ModuleCat.{0} (localCycl p n)) :=
  diagramPlus (chartInput p n)

private instance chartPlus_connective (p : Nat.Primes) (n : ℕ) [NeZero n] :
    (chartPlus p n).IsGE 0 := by
  rw [← Plus.isGE_ι_obj_iff]
  change (Q.obj ((diagramComplex (chartInput p n)).extend ComplexShape.embeddingUpNat)).IsGE 0
  infer_instance

section ChartHomology

private def evaluationIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    F ⋙ HomologicalComplex.homologyFunctor _ _ j ≅ (diagramComplex F).homology j := by
  let D := (diagramComplex F).sc j
  let ev := evaluation Cᵒᵖ (ModuleCat.{0} R)
  refine NatIso.ofComponents (fun t => D.mapHomologyIso (ev.obj t)) ?_
  intro a b i
  change ShortComplex.homologyMap (D.mapNatTrans (ev.map i)) ≫
      (D.mapHomologyIso (ev.obj b)).hom =
    (D.mapHomologyIso (ev.obj a)).hom ≫ (ev.map i).app D.homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def homologyDiagramIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    (Plus.homologyFunctor _ j).obj (diagramPlus F) ≅
      F ⋙ HomologicalComplex.homologyFunctor _ _ j :=
  (homologyFunctorFactors _ j).app ((diagramComplex F).extend ComplexShape.embeddingUpNat) ≪≫
    (diagramComplex F).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    (evaluationIso F j).symm

end ChartHomology

section LocalComparison

open scoped ChangeOfRings
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.embeddingUpNat
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "G[" p "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars (localPoint p (Subtype.val p))) (ComplexShape.up ℤ))

/-- The cyclotomic point factors through the quotient by the divisor, followed by
localization at the integers prime to p. -/
private theorem local_point_flat (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∃ g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localPoint p n := by
  let I : Ideal S := Ideal.span {cycl n}
  let J : Ideal Habiro := Ideal.span {t[cycl n]}
  have hcoe (f : S) : (evalZetaO n f : CyclotomicField n ℚ) = Polynomial.aeval (zeta n) f :=
    Polynomial.aeval_subalgebra_coe f (Om n) (zetaO n)
  have hsurj : Function.Surjective (evalZetaO n) := by
    rintro ⟨x, hx⟩
    rw [Om, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext ((hcoe f).trans hf)⟩
  have hker : RingHom.ker (evalZetaO n) = I := by
    have hz := zeta_isPrimitiveRoot n
    ext f
    rw [RingHom.mem_ker, Subtype.ext_iff, hcoe, show I = Ideal.span {cycl n} from rfl,
      Ideal.mem_span_singleton, cycl, Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos n)]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos n)) f
  let e : (S ⧸ I) ≃+* Om n :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have he (c : S) : e (Ideal.Quotient.mk I c) = evalZetaO n c :=
    (congrArg (RingHom.quotientKerEquivOfSurjective hsurj)
      (Ideal.quotEquivOfEq_mk hker.symm c)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hsurj c)
  have hb := quotient_bijective (Or.inr ⟨n, hn, rfl⟩ : IsTaylorOrCyclotomic (cycl n))
    (s := 1) le_rfl
  let d₁ : (S ⧸ Ideal.span {cycl n ^ 1}) ≃+* (Habiro ⧸ Ideal.span {t[cycl n ^ 1]}) :=
    RingEquiv.ofBijective _ hb
  have hI : I = Ideal.span {cycl n ^ 1} := by rw [pow_one]
  have hJ : Ideal.span {t[cycl n ^ 1]} = J := by rw [pow_one]
  let d := (Ideal.quotEquivOfEq hI).trans (d₁.trans (Ideal.quotEquivOfEq hJ))
  let g := (algebraMap (Om n) (localCycl p n)).comp (e.toRingHom.comp d.symm.toRingHom)
  refine ⟨g, (RingHom.Flat.of_bijective (d.symm.trans e).bijective).comp
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (localCycl p n) (Algebra.algebraMapSubmonoid (Om n) (pComplement p)))), ?_⟩
  have hkill : J ≤ RingHom.ker (localPoint p n) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr
      ((localPoint_algebraMap p n _).trans (evalLocal_cycl p n))))
  ext x
  obtain ⟨y, hy⟩ := d.surjective (Ideal.Quotient.mk J x)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd : d (Ideal.Quotient.mk I c) = Ideal.Quotient.mk J t[c] := by
    dsimp only [d, RingEquiv.trans_apply]
    rw [Ideal.quotEquivOfEq_mk]
    exact Ideal.quotEquivOfEq_mk hJ _
  have hval : localPoint p n t[c] = localPoint p n x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (hkill (Ideal.Quotient.eq.mp (hd.symm.trans hy)))
  change g (Ideal.Quotient.mk J x) = localPoint p n x
  rw [← hy]
  change algebraMap (Om n) (localCycl p n) (e (d.symm (d _))) = _
  rw [RingEquiv.symm_apply_apply, he, ← hval, localPoint_algebraMap]
  rfl

private theorem chart_forms_regular (O : Type) [CommRing O] (A : SmoothZ)
    (i : ℕ) {r : O} (hr : IsRegular r) :
    IsSMulRegular ((deRhamComplexOver O A).X i) r := by
  let T := O ⊗[ℤ] A.obj
  let Ω := ⋀[T]^i (KaehlerDifferential O T)
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth O T := inferInstanceAs (Algebra.Smooth O (O ⊗[ℤ] A.obj))
  have : Module.Projective T Ω := exteriorPower.instProjective i
  have : Module.Flat T Ω := Module.Flat.of_projective
  have : Module.Flat O Ω := Module.Flat.trans O T Ω
  exact Module.Flat.isSMulRegular_of_isRegular (M := Ω) hr

private theorem local_generic_point (p : Nat.Primes) [NeZero p.val] :
    let T := localCycl p p.val
    let K := CyclotomicField p.val ℚ
    ∃ g : T →+* K, g.comp (localPoint p p.val) = zetaHom p.val ∧
      letI := g.toAlgebra
      IsLocalization.Away (localUnif p p.val) K := by
  intro T K
  let M := Algebra.algebraMapSubmonoid (Om p.val) (pComplement p)
  let i : Om p.val →+* K := (Om p.val).val.toRingHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hM : M ≤ nonZeroDivisors (Om p.val) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    have hz0 : z ≠ 0 := fun h => (mem_pComplement_iff p z).mp hz (h ▸ dvd_zero _)
    simpa using hz0
  have hu : ∀ x : M, IsUnit (i x) := fun x => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero (hM x.property)))
  let g : T →+* K := IsLocalization.lift hu
  have hg : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun _ _ => ⟨fun h => congrArg i (IsLocalization.injective T hM h),
      fun h => congrArg _ (hi h)⟩
  have hz : g (localZeta p p.val) = zeta p.val := IsLocalization.lift_eq hu (zetaO p.val)
  refine ⟨g, ?_, Symbols.away p g hg (localZeta p p.val) hz ?_⟩
  · have h : g.comp (evalLocal p p.val) = evalZeta p.val := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim ..) ?_
      rw [RingHom.comp_apply, evalLocal_X, hz, evalZeta, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
    apply RingHom.ext
    intro x
    unfold localPoint habiroPoint zetaHom
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj p.val x)
    rw [← ha, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun h a
  · intro n hn
    have h : (n : ℤ) ∈ pComplement p :=
      (mem_pComplement_iff p n).mpr (by exact_mod_cast hn)
    have he : IsUnit (algebraMap (Om p.val) T (algebraMap ℤ (Om p.val) (n : ℤ))) :=
      IsLocalization.map_units T (⟨_, ⟨(n : ℤ), h, rfl⟩⟩ : M)
    simpa only [map_natCast] using he

/-- The integral representatives give the comparison on the affine forms
after specialization. Naturality is checked on those representatives. -/
private theorem affine_symbols (p : Nat.Primes) [NeZero p.val] (A : SmoothZ) :
    let W := bockstein t[cycl p.val] E[A]
      (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val))
    ∃ θ : (deRhamComplexOver (localCycl p p.val) A).extend upN ≅ (G[p]).obj W,
      Symbols.Represents p (localPoint p p.val) A θ := by
  obtain ⟨g, hg, hloc⟩ := local_generic_point p
  let := g.toAlgebra
  have : IsLocalization.Away (localUnif p p.val) (CyclotomicField p.val ℚ) := hloc
  have hr : IsRegular (localUnif p p.val) := isRegular_iff_ne_zero.mpr
    (sub_ne_zero.mpr ((localZeta_isPrimitiveRoot p p.val).ne_one p.property.one_lt))
  have hf := local_point_flat p p.val p.property.one_lt
  have hπ : localPoint p p.val t[h] = localUnif p p.val := by
    rw [localPoint_algebraMap, h, map_sub, map_one, evalLocal_X, localUnif_def]
  have hres := Symbols.residue_of_cartier p (localPoint p p.val) A (localUnif p p.val) hf hπ
    (fun m => Symbols.cartier_of_mod_p p A _ _ hf hπ m (Symbols.specialAt_mod_p p A m))
  obtain ⟨β, hβ⟩ := Symbols.rational p A
  exact Symbols.descend p (localPoint p p.val) A (localUnif p p.val)
    (fun m => chart_forms_regular _ A m hr) hres (zetaHom p.val) hg β hβ

private theorem affine_homology_forms (p : Nat.Primes) [NeZero p.val] (j : ℕ) :
    Nonempty ((deRham ⋙ (ModuleCat.extendScalars (algebraMap ℤ (localCycl p p.val))).mapHomologicalComplex
      (.up ℕ) ⋙ HomologicalComplex.eval _ _ j) ≅
      ((Original.ordinary ⋙ (upN).extendFunctor _ ⋙ G[p]) ⋙ homologyFunctor _ _ (j : ℤ))) := by
  let O := localCycl p p.val
  let t := t[cycl p.val]
  obtain ⟨D₀, ω, hD⟩ := NaturalForms.exists_D O
  let D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} O) ℕ :=
    { obj := fun A => deRhamComplexOver O A
      map := fun {A B} f => (ω A).inv ≫ D₀.map f ≫ (ω B).hom
      map_id := fun A => by rw [D₀.map_id, Category.id_comp, Iso.inv_hom_id]
      map_comp := fun f g => by rw [D₀.map_comp]; simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  let e := NaturalForms.baseChangeNatIso O D₀ ω hD
  let eD : D₀ ≅ D := NatIso.ofComponents ω (by
    intro A B f
    change D₀.map f ≫ (ω B).hom = (ω A).hom ≫ ((ω A).inv ≫ D₀.map f ≫ (ω B).hom)
    rw [Iso.hom_inv_id_assoc])
  choose θ hθ using fun A => affine_symbols p A
  choose ρ hρ using fun A => bockstein_flat_specialization t E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) (localPoint p p.val)
    (local_point_flat p p.val p.property.one_lt) (j : ℤ)
  let u (A : SmoothZ) : (D.obj A).X j ≅ ((G[p]).obj E[A]).homology (j : ℤ) :=
    ((D.obj A).extendXIso upN (i := j) (i' := j) rfl).symm ≪≫
      (HomologicalComplex.eval _ _ (j : ℤ)).mapIso (θ A) ≪≫ ρ A
  let v : D ⋙ HomologicalComplex.eval _ _ j ≅
      (Original.ordinary ⋙ (upN).extendFunctor _ ⋙ G[p]) ⋙ homologyFunctor _ _ (j : ℤ) :=
    NatIso.ofComponents u (by
      intro A B f
      exact Symbols.natural p (localPoint p p.val) f (D.map f) (hD f) j hθ hρ)
  exact ⟨Functor.isoWhiskerRight (e ≪≫ eD) (HomologicalComplex.eval _ _ j) ≪≫ v⟩

/-- Extending by zero and taking integer-indexed homology agrees naturally
with nonnegative homology after applying an additive functor degreewise. -/
private def extended_homology_iso {R T : Type} [CommRing R] [CommRing T]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} T) [F.Additive] (j : ℕ) :
    F.mapHomologicalComplex (.up ℕ) ⋙ homologyFunctor _ _ j ≅
      (upN).extendFunctor _ ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor _ _ (j : ℤ) := by
  let H := homologyFunctor (ModuleCat.{0} T) (.up ℤ) (j : ℤ)
  let F₀ := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let F₁ := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let M (K : CochainComplex (ModuleCat.{0} R) ℕ) := mapHomologicalComplexExtendIso F K upN
  let a (K : CochainComplex (ModuleCat.{0} R) ℕ) :=
    (F₀.obj K).extendHomologyIso upN (j := j) (j' := (j : ℤ)) rfl
  refine NatIso.ofComponents (fun K => (a K).symm ≪≫ H.mapIso (M K)) ?_
  intro K L g
  change homologyMap (F₀.map g) j ≫ ((a L).inv ≫ H.map (M L).hom) =
    ((a K).inv ≫ H.map (M K).hom) ≫ H.map (F₁.map (extendMap g upN))
  have h : (M K).hom ≫ F₁.map (extendMap g upN) ≫ (M L).inv =
      extendMap (F₀.map g) upN := by
    rw [mapHomologicalComplexExtendIso_inv_naturality F K g upN, Iso.hom_inv_id_assoc]
  apply (cancel_mono (H.mapIso (M L)).inv).mp
  apply (cancel_epi (a K).hom).mp
  simp only [Functor.mapIso_inv, Category.assoc, Iso.hom_inv_id_assoc,
    ← H.map_comp, Iso.hom_inv_id, H.map_id]
  rw [h, ← Category.assoc (a K).hom]
  have hn : (a K).hom ≫ homologyMap (F₀.map g) j =
      H.map (extendMap (F₀.map g) upN) ≫ (a L).hom :=
    (extendHomologyIso_hom_naturality (F₀.map g) upN (hj' := rfl)).symm
  rw [hn, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]

end LocalComparison

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, equation (I.3.1.4.3). In the basis of the
conormal line given by the class of the cyclotomic divisor, the homology of the specialized
affine nerve identifies with the ordinary form diagram, naturally for ring substitutions.
This is the additive part of the affine Hodge–Tate comparison. -/
private theorem localChart_homology_forms (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) (j : ℕ) :
    Nonempty (chartInput p n ⋙ HomologicalComplex.homologyFunctor _ _ j ≅
      chartForms (localCycl p n) j) := by
  subst n
  obtain ⟨e⟩ := affine_homology_forms p j
  let F := ModuleCat.extendScalars (localPoint p p.val)
  let h := Functor.isoWhiskerLeft Original.ordinary (extended_homology_iso F j)
  exact ⟨Functor.isoWhiskerLeft equiv.functor.leftOp (h ≪≫ e.symm)⟩

section OpenRestriction

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmRing" => smoothRings.FullSubcategory

/-- The affine open poset with arrows in the direction of restriction. -/
@[expose] public def openIndex (Y : SmSch) : (↥Y.obj.affineOpens)ᵒᵈ ⥤ (AffOpens Y)ᵒᵖ where
  obj i := op ⟨(OrderDual.ofDual i).val, (OrderDual.ofDual i).property⟩
  map f := (homOfLE (show _ ≤ _ from leOfHom f)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Rings of affine opens, ordered by restriction. -/
@[expose] public def openRings (Y : SmSch) : (↥Y.obj.affineOpens)ᵒᵈ ⥤ SmRing :=
  openIndex Y ⋙ (openChart Y).op ⋙ Descent.chartRings Y

/-- The corresponding objects in the small chart category. -/
@[expose] public def openCharts (Y : SmSch) : (↥Y.obj.affineOpens)ᵒᵈ ⥤ Cᵒᵖ :=
  openRings Y ⋙ equiv.leftOp.inverse

private def chartOpenMap (Y : SchFT) (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    includeCharts.obj ((openCharts Y.obj).obj i).unop ⟶ Y :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ((specIso ((openRings Y.obj).obj i)).hom ≫
      ((openChart Y.obj).obj ((openIndex Y.obj).obj i).unop).hom))

private theorem chartOpenMap_naturality (Y : SchFT) {i k : (↥Y.obj.obj.affineOpens)ᵒᵈ} (f : i ⟶ k) :
    includeCharts.map ((openCharts Y.obj).map f).unop ≫ chartOpenMap Y i = chartOpenMap Y k := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  let V := (openChart Y.obj).obj ((openIndex Y.obj).obj i).unop
  let W := (openChart Y.obj).obj ((openIndex Y.obj).obj k).unop
  let g := (openRings Y.obj).map f
  change U.map (equiv.inverse.map g.op) ≫ (specIso ((openRings Y.obj).obj i)).hom ≫ V.hom =
    (specIso ((openRings Y.obj).obj k)).hom ≫ W.hom
  have h := specIso_hom_naturality g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg ((specIso ((openRings Y.obj).obj k)).hom ≫ ·)
    ((openChart Y.obj).map ((openIndex Y.obj).map f).unop).w)

/-- Restrict any chart diagram to the actual affine opens of a fixed scheme. -/
private def chartRestriction (R : Type) [CommRing R] (Y : SchFT) :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ((↥Y.obj.obj.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R) :=
  (Functor.whiskeringLeft _ _ _).obj (openCharts Y.obj)

private instance chartRestriction_additive (R : Type) [CommRing R] (Y : SchFT) :
    (chartRestriction R Y).Additive := by
  dsimp only [chartRestriction]
  infer_instance

private instance chartRestriction_limits (R : Type) [CommRing R] (Y : SchFT) :
    PreservesFiniteLimits (chartRestriction R Y) := by
  dsimp only [chartRestriction]
  infer_instance

private instance chartRestriction_colimits (R : Type) [CommRing R] (Y : SchFT) :
    PreservesFiniteColimits (chartRestriction R Y) := by
  dsimp only [chartRestriction]
  infer_instance

private def chartOpenCone (R : Type) [CommRing R] (Y : SchFT) (F : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    Cone ((chartRestriction R Y).obj F) :=
  { pt := ((chartRan R).obj F).obj (op Y)
    π :=
      { app := fun i => ((chartRan R).obj F).map (chartOpenMap Y i).op ≫
          (includeCharts.op.ranCounit.app F).app ((openCharts Y.obj).obj i)
        naturality := by
          intro i k f
          let G := includeCharts.op.ran.obj F
          let c := includeCharts.op.ranCounit.app F
          let u := (openCharts Y.obj).map f
          change 𝟙 _ ≫ G.map (chartOpenMap Y k).op ≫ c.app _ =
            (G.map (chartOpenMap Y i).op ≫ c.app _) ≫ F.map u
          have h : G.map (includeCharts.op.map u) ≫ c.app ((openCharts Y.obj).obj k) =
              c.app ((openCharts Y.obj).obj i) ≫ F.map u := c.naturality u
          rw [Category.id_comp, Category.assoc, ← h, ← Category.assoc, ← G.map_comp]
          have he : (chartOpenMap Y i).op ≫ includeCharts.op.map u = (chartOpenMap Y k).op :=
            congrArg Quiver.Hom.op (chartOpenMap_naturality Y f)
          rw [he] } }

/-- Restriction of cones over all affine maps into a scheme to the affine opens. -/
private def chartOpenComparison (R : Type) [CommRing R] (Y : SchFT) :
    chartRan R ⋙ (evaluation SchFTᵒᵖ (ModuleCat.{0} R)).obj (op Y) ⟶
      chartRestriction R Y ⋙ lim where
  app F := limit.lift _ (chartOpenCone R Y F)
  naturality F G φ := by
    apply limit.hom_ext
    intro i
    let LF := (chartRestriction R Y).obj F
    let LG := (chartRestriction R Y).obj G
    let ψ := (chartRestriction R Y).map φ
    change (includeCharts.op.ran.map φ).app (op Y) ≫
      limit.lift LG (chartOpenCone R Y G) ≫ limit.π LG i =
      limit.lift LF (chartOpenCone R Y F) ≫ limMap ψ ≫ limit.π LG i
    let u := (openCharts Y.obj).obj i
    let a := (chartOpenMap Y i).op
    have hG := limit.lift_π (chartOpenCone R Y G) i
    have hF := limit.lift_π (chartOpenCone R Y F) i
    have hψ := limMap_π ψ i
    have hmid : (includeCharts.op.ran.map φ).app (op Y) ≫
        (chartOpenCone R Y G).π.app i = (chartOpenCone R Y F).π.app i ≫ ψ.app i := by
      change (includeCharts.op.ran.map φ).app (op Y) ≫
        ((includeCharts.op.ran.obj G).map a ≫ (includeCharts.op.ranCounit.app G).app u) =
        ((includeCharts.op.ran.obj F).map a ≫ (includeCharts.op.ranCounit.app F).app u) ≫ φ.app u
      rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, Category.assoc]
      exact congrArg (fun h => (includeCharts.op.ran.obj F).map a ≫ h)
        (NatTrans.congr_app (includeCharts.op.ranCounit.naturality φ) u)
    exact (congrArg ((includeCharts.op.ran.map φ).app (op Y) ≫ ·) hG).trans
      (hmid.trans ((congrArg (· ≫ ψ.app i) hF.symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (limit.lift LF (chartOpenCone R Y F) ≫ ·) hψ.symm))))

private def chartSections (R : Type) [CommRing R] (Y : SchFT) :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R :=
  chartRan R ⋙ (evaluation SchFTᵒᵖ (ModuleCat.{0} R)).obj (op Y)

private instance chartSections_additive (R : Type) [CommRing R] (Y : SchFT) :
    (chartSections R Y).Additive := by
  dsimp only [chartSections]
  infer_instance

private def chartOpenDerivedComparison (R : Type) [CommRing R] (Y : SchFT) :
    (chartSections R Y).rightDerivedFunctorPlus ⟶
      (chartRestriction R Y).rightDerivedFunctorPlus ⋙
        (lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} R)).rightDerivedFunctorPlus :=
  NatTrans.rightDerivedFunctorPlus (chartOpenComparison R Y) ≫
    Functor.rightDerivedFunctorPlusComp (chartRestriction R Y) lim

section DerivedEvaluation

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory D] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Evaluation by an exact functor commutes with taking homology of a right
derived functor. Both computations use the same injective resolution. -/
private theorem derived_evaluation_homology (K : Plus A) (i : ℤ) :
    Nonempty (G.obj ((Plus.homologyFunctor B i).obj (F.rightDerivedFunctorPlus.obj K)) ≅
      (Plus.homologyFunctor D i).obj ((F ⋙ G).rightDerivedFunctorPlus.obj K)) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (Plus.isGE_ι_obj_iff K n).1 hn
  obtain ⟨J, -, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso K n
  let I := (InjectiveObject.ι A).mapCochainComplexPlus.obj J
  let u := asIso (F.rightDerivedFunctorPlusUnit.app I)
  let v := asIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app I)
  let H := Plus.homologyFunctor B i
  let H' := Plus.homologyFunctor D i
  let M := (F.mapCochainComplexPlus.obj I).obj
  let e₁ := H.mapIso (F.rightDerivedFunctorPlus.mapIso e.symm ≪≫ u.symm) ≪≫
    (DerivedCategory.homologyFunctorFactors B i).app M
  let e₂ := H'.mapIso (v ≪≫ (F ⋙ G).rightDerivedFunctorPlus.mapIso e)
  exact ⟨G.mapIso e₁ ≪≫ ((M.sc i).mapHomologyIso G).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors D i).app
      ((F ⋙ G).mapCochainComplexPlus.obj I).obj).symm ≪≫ e₂⟩

end DerivedEvaluation

private theorem chartSections_homology (R : Type) [CommRing R] (Y : SchFT)
    (K : Plus (Cᵒᵖ ⥤ ModuleCat.{0} R)) (i : ℤ) :
    Nonempty (((Plus.homologyFunctor _ i).obj ((chartRan R).rightDerivedFunctorPlus.obj K)).obj (op Y) ≅
      (Plus.homologyFunctor _ i).obj ((chartSections R Y).rightDerivedFunctorPlus.obj K)) :=
  derived_evaluation_homology (chartRan R) ((evaluation _ _).obj (op Y)) K i


section DerivedComparison

open DerivedCategory.Plus CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  {H₁ H₂ : Plus C ⥤ Plus D} [H₁.CommShift ℤ] [H₂.CommShift ℤ]
  [H₁.IsTriangulated] [H₂.IsTriangulated] (η : H₁ ⟶ H₂) [NatTrans.CommShift η ℤ]

/-- The objects of `D⁺(C)` at which `η` is invertible. -/
private def comparisonIsoLocus : ObjectProperty (Plus C) := fun K ↦ IsIso (η.app K)

private instance comparisonIsoLocus_isTriangulated : (comparisonIsoLocus η).IsTriangulated :=
  Stacks.DerivedCategoryComparisons.isIso_app_isTriangulated H₁ H₂ η

private instance comparisonIsoLocus_isClosedUnderIsomorphisms : (comparisonIsoLocus η).IsClosedUnderIsomorphisms :=
  Stacks.DerivedCategoryComparisons.isIso_app_isClosedUnderIsomorphisms η

omit [H₁.CommShift ℤ] [H₂.CommShift ℤ] [H₁.IsTriangulated] [H₂.IsTriangulated]
  [NatTrans.CommShift η ℤ] in
/-- The naturality square of `η` at a morphism `g`, read on cohomology in a fixed degree. -/
private theorem isIso_homologyMap_app_of_isIso {X Y : Plus C} (g : X ⟶ Y) (q : ℤ)
    (h₁ : IsIso ((Plus.homologyFunctor D q).map (H₁.map g)))
    (h₂ : IsIso ((Plus.homologyFunctor D q).map (H₂.map g)))
    (hX : IsIso ((Plus.homologyFunctor D q).map (η.app X))) :
    IsIso ((Plus.homologyFunctor D q).map (η.app Y)) := by
  have : IsIso ((Plus.homologyFunctor D q).map (H₁.map g ≫ η.app Y)) := by
    rw [η.naturality g, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at this
  exact IsIso.of_isIso_comp_left ((Plus.homologyFunctor D q).map (H₁.map g)) _

/-- **Invertibility on `D⁺(C)`, from invertibility on the cohomology objects**, for a
shift-compatible natural transformation `θ : F₁ ⟶ F₂` between triangulated functors
`D⁺(C) ⥤ D⁺(D)` each of which carries `D^{≥m}` into `D^{≥m}`: if `K` is bounded below and `θ` is
invertible at every cohomology object of `K` placed in degree zero, then `θ` is invertible at
`K`. -/
private theorem comparison_iso_of_homology {F₁ F₂ : Plus C ⥤ Plus D} [F₁.CommShift ℤ]
    [F₂.CommShift ℤ] [F₁.IsTriangulated] [F₂.IsTriangulated] (θ : F₁ ⟶ F₂)
    [NatTrans.CommShift θ ℤ]
    (hF₁ : ∀ (L : Plus C) (m : ℤ), L.IsGE m → (F₁.obj L).IsGE m)
    (hF₂ : ∀ (L : Plus C) (m : ℤ), L.IsGE m → (F₂.obj L).IsGE m)
    (K : Plus C) (a : ℤ) (hGE : K.IsGE a)
    (hθ : ∀ q : ℤ, IsIso (θ.app ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)))) :
    IsIso (θ.app K) := by
  have := hGE
  rw [Plus.isIso_iff]
  intro q
  by_cases haq : a ≤ q
  · have heq : a + ((q - a).toNat : ℤ) = q := by omega
    have hT' := Plus.TStructure.t.triangleLEGT_distinguished q K
    have hU : IsIso (θ.app ((Plus.TStructure.t.truncLE q).obj K)) := by
      refine prop_of_isGE_of_isLE (comparisonIsoLocus θ) a (q - a).toNat _ inferInstance ?_
        fun p hp₁ hp₂ ↦ ?_
      · rw [heq]
        infer_instance
      · have hiso : IsIso ((Plus.homologyFunctor C p).map ((Plus.TStructure.t.truncLEι q).app K)) :=
          Plus.isIso_homologyMap_truncLEι_app K p q (by omega)
        exact (comparisonIsoLocus θ).prop_of_iso
          ((Plus.singleFunctor C 0).mapIso (asIso ((Plus.homologyFunctor C p).map
            ((Plus.TStructure.t.truncLEι q).app K)))).symm (hθ p)
    have hV : ((Plus.TStructure.t.truncGT q).obj K).IsGE (q + 1) := inferInstance
    have key : ∀ (F : Plus C ⥤ Plus D) [F.CommShift ℤ] [F.IsTriangulated],
        (∀ (L : Plus C) (m : ℤ), L.IsGE m → (F.obj L).IsGE m) →
        IsIso ((Plus.homologyFunctor D q).map (F.map ((Plus.TStructure.t.truncLEι q).app K))) :=
      fun F _ _ hF ↦ Plus.isIso_homologyMap_mor₁_of_isGE₃ _ (F.map_distinguished _ hT') q (q + 1)
        (hF _ (q + 1) hV) (by omega)
    have := hU
    exact isIso_homologyMap_app_of_isIso θ ((Plus.TStructure.t.truncLEι q).app K) q (key F₁ hF₁)
      (key F₂ hF₂) inferInstance
  · have hz₁ := hF₁ K a hGE
    have hz₂ := hF₂ K a hGE
    exact IsZero.isIso (Plus.isZero_homology_of_isGE' (F₁.obj K) a q (by omega))
      (Plus.isZero_homology_of_isGE' (F₂.obj K) a q (by omega)) _


private theorem derived_composition_shift {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A]
    [HasDerivedCategory B] [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive] :
    NatTrans.CommShift (Functor.rightDerivedFunctorPlusComp F G) ℤ := by
  have h : NatTrans.CommShift (Functor.rightComparisonUnit F G) ℤ := by
    have e : Functor.rightComparisonUnit F G =
        Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv
            DerivedCategory.Plus.Qh ≫ (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
          (Functor.associator _ _ _).hom := by
      ext K
      simp [Functor.rightComparisonUnit]
    rw [e]
    infer_instance
  exact NatTrans.CommShift.of_isRightDerivedFunctor (F ⋙ G).rightDerivedFunctorPlusUnith
    (𝟙 _) (Functor.rightComparisonUnit F G) (HomotopyCategory.Plus.quasiIso A)
    (by rw [Functor.rightDerivedFunctorPlusComp_fac, Category.comp_id])

private theorem derived_comparison_shift {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A]
    [HasDerivedCategory B] [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D) [F.Additive] [G.Additive] [H.Additive]
    (α : H ⟶ F ⋙ G) :
    NatTrans.CommShift (α.rightDerivedFunctorPlus ≫ F.rightDerivedFunctorPlusComp G) ℤ := by
  have := derived_composition_shift F G
  infer_instance

end DerivedComparison


section FormsOnOpens

open Stacks.AlgebraicGeometry.AffineOpenDeRham
open scoped ChangeOfRings

section Pushout
variable {k C R : Type} [CommRing k] [CommRing C] [CommRing R]
    [Algebra k C] [Algebra k R] {S T : CommRingCat.{0}}

private theorem left_change (e : CommRingCat.of C ≅ S)
    (M : Type) [AddCommGroup M] [Module k M] :
    letI := e.hom.hom.toAlgebra
    letI := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
    ∃ E : (C ⊗[k] M) ≃ₗ[C] (S ⊗[k] M), ∀ x, E (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : C ≃ₐ[k] S := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv (fun _ => rfl)
  let b := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl k M)
  have hb (c : C) (x : C ⊗[k] M) : b (c • x) = c • b x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t x =>
      dsimp only [b]
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_mul a c t)
  refine ⟨{ b.toAddEquiv with map_smul' := hb }, fun x => ?_⟩
  change b (1 ⊗ₜ[k] x) = _
  dsimp only [b]
  rw [TensorProduct.congr_tmul]
  exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_one a)

private theorem pushout_forms (e : CommRingCat.of C ≅ S) (η : CommRingCat.of R ⟶ T)
    (g : S ⟶ T)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k C) ≫ e.hom) η g) (j : ℕ) :
    letI := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
    ∃ E : (C ⊗[k] (⋀[R]^j (KaehlerDifferential k R))) ≃ₗ[C]
      (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)),
    ∀ (t : R) (v : Fin j → R),
      E (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) =
        η t • exteriorPower.ιMulti T j (fun i => CommRingCat.KaehlerDifferential.d (η (v i))) := by
  let := (e.hom ≫ g).hom.toAlgebra
  let := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  let := g.hom.toAlgebra
  let := η.hom.toAlgebra
  let := ((CommRingCat.ofHom (algebraMap k C) ≫ e.hom) ≫ g).hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w.symm) x
  have : Algebra.IsPushout k S R T := CommRingCat.isPushout_iff_isPushout.mp h.flip
  let ψ := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k S R T)
  have hh := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := k) (A' := S) (B := R) (B' := T) ψ
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map k S R T))
  obtain ⟨a, ha⟩ := left_change (k := k) e (⋀[R]^j (KaehlerDifferential k R))
  have : IsScalarTower C T (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower C S (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun c x =>
      (IsScalarTower.algebraMap_smul T (algebraMap C S c) x).symm
  refine ⟨a ≪≫ₗ (hh.1 j).equiv.restrictScalars C, fun t v => ?_⟩
  change (hh.1 j).equiv
      (a (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) =
    algebraMap R T t • exteriorPower.ιMulti T j
      (fun i => KaehlerDifferential.D S T (algebraMap R T (v i)))
  rw [ha, IsBaseChange.equiv_tmul, one_smul]
  dsimp only [LinearMap.restrictScalars_apply, ψ]
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D, IsScalarTower.algebraMap_smul]

end Pushout

section Presheaf
variable {C : Type} [CommRing C] {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of C))

private theorem scalar_sections (U : Y.Opens) (j : ℕ) (r : C)
    (x : ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U)) :
    r • x = ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ U (fun _ _ => trivial)) r •
      (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x) := by
  let S := Spec (CommRingCat.of C)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{0} g.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{0} g.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap g).hom
  have h : t ≫ a.app (op ⊤) = g.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf Y.sheaf (inverseImageStructureMap g)).symm.trans
        ((adj.homEquiv S.sheaf Y.sheaf).apply_symm_apply ⟨g.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op U) =
      q ≫ g.appTop ≫ Y.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact congrArg (fun b : Γ(Y,U) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x))
    (ConcreteCategory.congr_hom h' r)

private def openSymbol {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ)
    (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U) :=
  (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).inv
    (t • exteriorPower.ιMulti Γ(Y,U) j (fun i => CommRingCat.KaehlerDifferential.d (v i)))

private theorem sections_equiv {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    let φ := g.appLE ⊤ U (fun _ _ => trivial)
    letI := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
      ((Scheme.ΓSpecIso _).inv ≫ φ).hom
    ∃ E : (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ)) ≃ₗ[C]
      ((sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)).obj (op U),
    ∀ (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)), E (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun i => CommRingCat.KaehlerDifferential.d (v i))) = openSymbol g hU j t v := by
  intro φ
  let := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
    ((Scheme.ΓSpecIso _).inv ≫ φ).hom
  let e := (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).symm.toLinearEquiv
  refine ⟨{ e.toAddEquiv with map_smul' := ?_ }, fun _ _ => rfl⟩
  intro c x
  exact (map_smul e (((Scheme.ΓSpecIso _).inv ≫ φ) c) x).trans
    (scalar_sections g U j c (e x)).symm

private theorem section_restriction {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (j : ℕ) (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    let F := (sectionsPresheaf g).obj ((Masullo.ADIV.relativeDeRhamComplex g).X j)
    let m := Y.presheaf.map (homOfLE h).op
    F.map (homOfLE h).op (openSymbol g hU j t v) =
      openSymbol g hV j (m t) (fun i => m (v i)) := by
  intro F m
  unfold openSymbol
  refine (formsSectionsIso_inv_restrict (f := g) hU hV
    (isAffineOpen_top _) (fun _ _ => trivial) (fun _ _ => trivial) h j
    (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun a => CommRingCat.KaehlerDifferential.d (v a)))).trans ?_
  unfold formsRestriction
  erw [formsMap_smul, formsMap_ιMulti_d]

end Presheaf


variable (R : Type) [CommRing R] (Y : SmSch)
local notation "X" => Y.obj
local notation "fZ" => specZIsTerminal.from X
local notation "bR" => Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
local notation "P" => pullback fZ bR
local notation "qR" => pullback.fst fZ bR
local notation "gR" => pullback.snd fZ bR
local notation "V" i:arg => Subtype.val (OrderDual.ofDual i)
local notation "W" i:arg => Opposite.unop (Functor.obj (pulledBackOpens R X) i)

private theorem open_ring_pushout (i : (↥Y.obj.affineOpens)ᵒᵈ) :
    IsPushout (CommRingCat.ofHom (algebraMap ℤ Γ(X,V i)))
      (CommRingCat.ofHom (algebraMap ℤ R) ≫ (Scheme.ΓSpecIso _).inv)
      ((qR).appLE (V i) (W i) le_rfl) ((gR).appLE ⊤ (W i) (fun _ _ => trivial)) := by
  have h : (W i) = (qR ⁻¹ᵁ V i) ⊓ gR ⁻¹ᵁ ⊤ := by
    change (qR ⁻¹ᵁ V i) = _
    simp
  refine (isPushout_appLE_of_isPullback (IsPullback.of_hasPullback fZ bR)
    (isAffineOpen_top _) (show IsAffineOpen (V i) from (OrderDual.ofDual i).property)
    (fun _ _ => trivial) (isAffineOpen_top _) (fun _ _ => trivial) h).of_iso
    (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
    rfl

private def chartOpenSymbol (i : (↥Y.obj.affineOpens)ᵒᵈ) (j : ℕ)
    (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)) : (affineOpenForms R X j).obj i :=
  openSymbol gR (pulledBack_affine R X i) j
    (((qR).appLE (V i) (W i) le_rfl) t) (fun a => ((qR).appLE (V i) (W i) le_rfl) (v a))

private theorem open_form_iso (i : (↥Y.obj.affineOpens)ᵒᵈ) (j : ℕ) :
    ∃ e : ((openRings Y ⋙ deRham ⋙
        (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
        HomologicalComplex.eval _ _ j).obj i) ≅ (affineOpenForms R X j).obj i,
      ∀ (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)),
        e.hom ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t • exteriorPower.ιMulti Γ(X,V i) j
          (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a)))) = chartOpenSymbol R Y i j t v := by
  obtain ⟨e, he⟩ := pushout_forms (k := ℤ) (C := R) (R := Γ(X,V i))
    (Scheme.ΓSpecIso _).symm ((qR).appLE (V i) (W i) le_rfl)
    ((gR).appLE ⊤ (W i) (fun _ _ => trivial)) (open_ring_pushout R Y i) j
  obtain ⟨d, hd⟩ := sections_equiv gR (pulledBack_affine R X i) j
  let := Module.compHom
    (⋀[Γ(P,W i)]^j ↥(CommRingCat.KaehlerDifferential ((gR).appLE ⊤ (W i) (fun _ _ => trivial))))
    ((Scheme.ΓSpecIso _).inv ≫ (gR).appLE ⊤ (W i) (fun _ _ => trivial)).hom
  let M := (deRham.obj ((openRings Y).obj i)).X j
  let z := PseudoCoherence.extendScalarsAlgebraMapObjIso (S := R) M
  refine ⟨z ≪≫ (e ≪≫ₗ d).toModuleIso, fun t v => ?_⟩
  exact (congrArg d (he t v)).trans (hd _ _)

private theorem open_symbol_restriction {i k : (↥Y.obj.affineOpens)ᵒᵈ} (u : i ⟶ k) (j : ℕ)
    (t : Γ(X,V i)) (v : Fin j → Γ(X,V i)) :
    (affineOpenForms R X j).map u (chartOpenSymbol R Y i j t v) =
      chartOpenSymbol R Y k j (((openRings Y).map u).hom t)
        (fun a => ((openRings Y).map u).hom (v a)) := by
  let h : W k ≤ W i := leOfHom ((pulledBackOpens R X).map u).unop
  let m := (P).presheaf.map (homOfLE h).op
  have e : (qR).appLE (V i) (W i) le_rfl ≫ m =
      (X).presheaf.map (homOfLE (show V k ≤ V i from leOfHom u)).op ≫
        (qR).appLE (V k) (W k) le_rfl := by
    dsimp only [m]
    erw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have eq (x : Γ(X,V i)) : m (((qR).appLE (V i) (W i) le_rfl) x) =
      ((qR).appLE (V k) (W k) le_rfl) (((openRings Y).map u).hom x) :=
    ConcreteCategory.congr_hom e x
  exact (section_restriction gR (pulledBack_affine R X i) (pulledBack_affine R X k)
    h j _ _).trans (congrArg₂ (openSymbol gR (pulledBack_affine R X k) j)
      (eq t) (funext fun a => eq (v a)))

/-- The algebraic form diagram restricted to the affine opens identifies with
the geometric sections of the de Rham sheaf after base change. -/
private theorem open_forms_identification (j : ℕ) :
    Nonempty ((openRings Y ⋙ deRham ⋙
      (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
      HomologicalComplex.eval _ _ j) ≅ affineOpenForms R X j) := by
  choose e he using fun i => open_form_iso R Y i j
  refine ⟨NatIso.ofComponents e ?_⟩
  intro i k u
  let E := ModuleCat.extendScalars (algebraMap ℤ R)
  let a := (openRings Y).map u
  let M := (deRham.obj ((openRings Y).obj i)).X j
  let N := (affineOpenForms R X j).obj k
  change E.map ((deRham.map a).f j) ≫ (e k).hom = (e i).hom ≫ (affineOpenForms R X j).map u
  apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ R)).homEquiv M N).injective
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (KaehlerDifferential.D ℤ Γ(X,V i)) (KaehlerDifferential.span_range_derivation ℤ Γ(X,V i)) j) ?_
  rintro _ ⟨t, rfl⟩
  let v (a : Fin j) := t a.succ
  change (e k).hom (E.map ((deRham.map a).f j)
      ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t 0 • exteriorPower.ιMulti Γ(X,V i) j
        (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a))))) =
    (affineOpenForms R X j).map u ((e i).hom
      ((1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] (t 0 • exteriorPower.ιMulti Γ(X,V i) j
        (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a)))))
  let x : M := t 0 • exteriorPower.ιMulti Γ(X,V i) j
    (fun a => KaehlerDifferential.D ℤ Γ(X,V i) (v a))
  have hx := deRhamMap_smul_ιMulti_D a j (t 0) v
  have hmap := ModuleCat.ExtendScalars.map_tmul (algebraMap ℤ R) ((deRham.map a).f j) 1 x
  refine (congrArg (e k).hom (hmap.trans
    (congrArg (fun z => (1 : R) ⊗ₜ[ℤ, algebraMap ℤ R] z) hx))).trans ?_
  exact (he k (a.hom (t 0)) (fun l => a.hom (v l))).trans
    ((open_symbol_restriction R Y u j (t 0) v).symm.trans
      (congrArg ((affineOpenForms R X j).map u) (he i (t 0) v).symm))

end FormsOnOpens


section ChartSheafResolution


/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. The ordinary forms
after base change are acyclic on smooth affine charts for the étale topology.
Consequently an injective sheaf resolution is also a resolution on the
underlying presheaves. -/
private theorem chartForms_sheaf_resolution (R : Type) [CommRing R] (j : ℕ) :
    ∃ J : CochainComplex.Plus (Sheaf etaleTopology (ModuleCat.{0} R)),
      (∀ n : ℤ, Injective (J.obj.X n)) ∧
      Nonempty (Plus.Q.obj ((sheafToPresheaf etaleTopology (ModuleCat.{0} R)).mapCochainComplexPlus.obj J) ≅
        (Plus.singleFunctor _ 0).obj (chartForms R j)) := by
  exact FormResolution.exists_resolution R j

section OpenCone

variable (Y : SchFT)
local notation "A" => StructuredArrow (op Y) includeCharts.op

private def testArrow (T : C) (f : U.obj T ⟶ Y.obj.obj) : A :=
  StructuredArrow.mk (Y := op T) (ObjectProperty.homMk (ObjectProperty.homMk f)).op

private theorem testArrow_w {T D : C} {f : U.obj T ⟶ Y.obj.obj} {g : U.obj D ⟶ Y.obj.obj}
    (a : D ⟶ T) (h : U.map a ≫ f = g) :
    (testArrow Y T f).hom ≫ includeCharts.op.map a.op = (testArrow Y D g).hom := by
  apply Quiver.Hom.unop_inj
  exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)

private theorem affine_iso_image {W X : Scheme.{0}} {L : X.Opens} (h : IsAffineOpen L)
    (e : W ≅ Spec Γ(X,L)) :
    IsOpenImmersion (e.hom ≫ h.fromSpec) ∧ Set.range (e.hom ≫ h.fromSpec) = L := by
  have := h.isOpenImmersion_fromSpec
  refine ⟨inferInstance, ?_⟩
  change Set.range (h.fromSpec ∘ e.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, h.range_fromSpec]

private theorem openMap_immersion (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    IsOpenImmersion (chartOpenMap Y i).hom.hom := by
  let L := (OrderDual.ofDual i).val
  have hi : IsAffineOpen L := (OrderDual.ofDual i).property
  exact (affine_iso_image hi (specIso ((openRings Y.obj).obj i))).1

private theorem openMap_range (i : (↥Y.obj.obj.affineOpens)ᵒᵈ) :
    Set.range (chartOpenMap Y i).hom.hom = ((OrderDual.ofDual i).val : Set Y.obj.obj) := by
  have hi : IsAffineOpen (OrderDual.ofDual i).val := (OrderDual.ofDual i).property
  exact (affine_iso_image hi (specIso ((openRings Y.obj).obj i))).2

private theorem openMap_comm {i j : (↥Y.obj.obj.affineOpens)ᵒᵈ} (a : i ⟶ j) :
    U.map ((openCharts Y.obj).map a).unop ≫ (chartOpenMap Y i).hom.hom =
      (chartOpenMap Y j).hom.hom :=
  congrArg (fun f => f.hom.hom) (chartOpenMap_naturality Y a)

variable {R : Type} [CommRing R] (I : Sheaf etaleTopology (ModuleCat.{0} R))

private theorem openCone_limit : Nonempty (IsLimit (chartOpenCone R Y I.obj)) := by
  let c := (Functor.RightExtension.mk _ (includeCharts.op.ranCounit.app I.obj)).coneAt (op Y)
  let hc : IsLimit c := includeCharts.op.isPointwiseRightKanExtensionRanCounit I.obj (op Y)
  refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
  obtain ⟨t, ⟨ht, he⟩, hu⟩ := OpenCharts.extend_cone (Y := Y.obj.obj) (openCharts Y.obj)
    (fun i => (chartOpenMap Y i).hom.hom) (openMap_immersion Y) (openMap_range Y)
    (fun a => openMap_comm Y a) I s
  let d : Cone (StructuredArrow.proj (op Y) includeCharts.op ⋙ I.obj) :=
    { pt := s.pt
      π :=
        { app := fun a => t a.right.unop a.hom.unop.hom.hom
          naturality := by
            intro a b u
            erw [Functor.const_obj_map, Category.id_comp]
            exact (ht _ _ _ _ u.right.unop
              (congrArg (fun f => f.unop.hom.hom) (StructuredArrow.w u))).symm } }
  refine ⟨hc.lift d, fun i => (hc.fac d (testArrow Y _ (chartOpenMap Y i).hom.hom)).trans (he i), ?_⟩
  intro l hl
  have e := hu (fun T f => l ≫ c.π.app (testArrow Y T f)) ⟨?_, hl⟩
  · apply hc.hom_ext
    intro a
    rw [hc.fac]
    exact congrFun (congrFun e a.right.unop) a.hom.unop.hom.hom
  · intro T D f g a h
    erw [Category.assoc]
    let u : testArrow Y T f ⟶ testArrow Y D g := StructuredArrow.homMk a.op (testArrow_w Y a h)
    exact congrArg (l ≫ ·) (c.w u)

end OpenCone

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. For an injective étale
sheaf on the category of smooth affine charts,
restriction from all maps into a scheme to its affine opens preserves sections
and gives a limit-acyclic diagram. -/
private theorem chartInjective_openSections (R : Type) [CommRing R] (Y : SchFT)
    (I : Sheaf etaleTopology (ModuleCat.{0} R)) (hI : Injective I) :
    IsIso ((chartOpenComparison R Y).app I.obj) ∧
      (lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} R)).rightAcyclic
        ((chartRestriction R Y).obj I.obj) := by
  have hL := (openCone_limit Y I).some
  have : (sheafToPresheaf etaleTopology (ModuleCat.{0} R)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction etaleTopology (ModuleCat.{0} R))
  have : Injective ((chartRestriction R Y).obj I.obj) :=
    OpenCharts.restrict_injective (Y := Y.obj.obj) (openCharts Y.obj)
      (fun i => (chartOpenMap Y i).hom.hom) (openMap_immersion Y) (openMap_range Y)
      (fun a => openMap_comm Y a) I.obj ((sheafToPresheaf _ _).injective_obj_of_injective hI)
  exact ⟨(limit.isoLimitCone (F := (chartRestriction R Y).obj I.obj) ⟨_, hL⟩).isIso_inv,
    Functor.rightAcyclic_of_injective _ _⟩

/-- The comparison is invertible on a form diagram, computed on an injective
sheaf resolution. -/
private theorem chartForms_openComparison (R : Type) [CommRing R] (Y : SchFT) (j : ℕ) :
    IsIso ((chartOpenDerivedComparison R Y).app ((Plus.singleFunctor _ 0).obj (chartForms R j))) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := chartForms_sheaf_resolution R j
  let L := sheafToPresheaf etaleTopology (ModuleCat.{0} R)
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction etaleTopology (ModuleCat.{0} R))
  let I := L.mapCochainComplexPlus.obj J
  let K := (HomotopyCategory.Plus.quotient (Cᵒᵖ ⥤ ModuleCat.{0} R)).obj I
  let r := chartRestriction R Y
  let l := lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} R)
  let F := chartSections R Y
  let α : F ⟶ r ⋙ l := chartOpenComparison R Y
  have hI (n : ℤ) : Injective (K.obj.as.X n) :=
    L.injective_obj_of_injective (hJ n)
  have hK (G : (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R) [G.Additive] :
      IsIso (G.rightDerivedFunctorPlusUnith.app K) :=
    G.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic K (fun n => by
      have := hI n
      exact G.rightAcyclic_of_injective (K.obj.as.X n))
  have hF := hK F
  have hrl := hK (r ⋙ l)
  have hr : IsIso (r.rightDerivedFunctorPlusUnith.app K) :=
    r.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic K (fun n => by
      have := hI n
      exact r.rightAcyclic_of_injective (K.obj.as.X n))
  have hl : IsIso (l.rightDerivedFunctorPlusUnith.app (r.mapHomotopyCategoryPlus.obj K)) :=
    l.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic _ (fun n =>
      (chartInjective_openSections R Y (J.obj.X n) (hJ n)).2)
  let ψ := α.mapCochainComplexPlus.app I
  have : ∀ n, IsIso (ψ.hom.f n) := fun n =>
    (chartInjective_openSections R Y (J.obj.X n) (hJ n)).1
  have : IsIso ψ.hom := HomologicalComplex.Hom.isIso_of_components ψ.hom
  have : IsIso ((CochainComplex.Plus.ι _).map ψ) :=
    inferInstanceAs (IsIso ψ.hom)
  have : IsIso ψ := isIso_of_reflects_iso ψ (CochainComplex.Plus.ι _)
  have hα : IsIso (α.mapHomotopyCategoryPlus.app K) := by
    change IsIso ((HomotopyCategory.Plus.quotient _).map ψ)
    infer_instance
  have he₁ : IsIso (α.rightDerivedFunctorPlus.app (Plus.Qh.obj K)) := by
    have : IsIso (F.rightDerivedFunctorPlusUnith.app K ≫
        α.rightDerivedFunctorPlus.app (Plus.Qh.obj K)) := by
      rw [NatTrans.rightDerivedFunctorPlus_fach_app α K]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.rightDerivedFunctorPlusUnith.app K) _
  have he₂ : IsIso ((r.rightDerivedFunctorPlusComp l).app (Plus.Qh.obj K)) := by
    have : IsIso ((r ⋙ l).rightDerivedFunctorPlusUnith.app K ≫
        (r.rightDerivedFunctorPlusComp l).app (Plus.Qh.obj K)) := by
      rw [Functor.rightDerivedFunctorPlusComp_fac_app]
      infer_instance
    exact IsIso.of_isIso_comp_left ((r ⋙ l).rightDerivedFunctorPlusUnith.app K) _
  have hcmp : IsIso ((chartOpenDerivedComparison R Y).app (Plus.Q.obj I)) := by
    let ee := (Plus.quotientCompQhIso (Cᵒᵖ ⥤ ModuleCat.{0} R)).app I
    refine (NatTrans.isIso_app_iff_of_iso _ ee).mp ?_
    change IsIso (α.rightDerivedFunctorPlus.app (Plus.Qh.obj K) ≫
      (r.rightDerivedFunctorPlusComp l).app (Plus.Qh.obj K))
    infer_instance
  exact (NatTrans.isIso_app_iff_of_iso (chartOpenDerivedComparison R Y) e).mp hcmp

end ChartSheafResolution

/-- The row of geometric forms is the restriction of the affine chart functor. -/
private theorem chartRestriction_forms (R : Type) [CommRing R] (Y : SchFT) (j : ℕ) :
    Nonempty ((chartRestriction R Y).obj (chartForms R j) ≅ affineOpenForms R Y.obj.obj j) := by
  obtain ⟨e⟩ := open_forms_identification R Y.obj j
  let F := deRham ⋙ (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
    HomologicalComplex.eval _ _ j
  exact ⟨Functor.isoWhiskerLeft (openRings Y.obj)
    (Functor.isoWhiskerRight equiv.leftOp.counitIso F) ≪≫ e⟩

private theorem chartRestriction_input (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : SchFT) :
    Nonempty (openCharts Y.obj ⋙ chartInput p n ≅ openRings Y.obj ⋙ Original.ordinary ⋙
      (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)) :=
  ⟨Functor.isoWhiskerLeft (openRings Y.obj) (Functor.isoWhiskerRight equiv.leftOp.counitIso _)⟩

private theorem chartRestriction_derived_input (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : SchFT) :
    Nonempty ((chartRestriction (localCycl p n) Y).rightDerivedFunctorPlus.obj (chartPlus p n) ≅
      diagramPlus (openRings Y.obj ⋙ Original.ordinary ⋙
        (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ))) := by
  let O := localCycl p n
  let r := chartRestriction O Y
  let J := diagramComplex (chartInput p n)
  let S := diagramComplex (openCharts Y.obj ⋙ chartInput p n)
  let upN := ComplexShape.embeddingUpNat
  let e : (r.mapHomologicalComplex (.up ℕ)).obj J ≅ S := Iso.refl _
  obtain ⟨c⟩ := chartRestriction_input p n Y
  let c' : S ≅ diagramComplex _ := Hom.isoOfComponents
    (fun i => Functor.isoWhiskerRight c (HomologicalComplex.eval _ _ i)) (by
      intro i k h
      apply NatTrans.ext
      funext t
      exact (c.hom.app t).comm i k)
  let v := (mapHomologicalComplexExtendIso r J upN).symm ≪≫
    (upN.extendFunctor _).mapIso (e ≪≫ c')
  exact ⟨(r.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app _ ) ≪≫
    Plus.ι.preimageIso ((r.mapDerivedCategoryFactors.app (J.extend upN)) ≪≫ DerivedCategory.Q.mapIso v)⟩

section OpenReduction

open CochainComplex.DerivedExtensionScalars
local notation "ModH" => (ModuleCat Habiro : Type 1)

variable (Y : SmSch)
local notation "V" => (openIndex Y ⋙ (Functor.op (openChart Y)))

/-- The two conventions for indexing affine opens agree. -/
public theorem index_equivalence : (openIndex Y).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨homOfLE (show _ ≤ _ from leOfHom f.unop), Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun U => ⟨OrderDual.toDual ⟨U.unop.val, U.unop.property⟩, ⟨Iso.refl _⟩⟩⟩

private theorem arrow_unique (T : Y.obj.AffineEtaleᵒᵖ) (i : (↥Y.obj.affineOpens)ᵒᵈ) :
    Subsingleton ((V).obj i ⟶ T) := by
  have hi : IsAffineOpen (OrderDual.ofDual i).val := (OrderDual.ofDual i).property
  have := hi.isOpenImmersion_fromSpec
  constructor
  intro u v
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Scheme.Spec.map_injective
  apply (cancel_mono hi.fromSpec).mp
  exact u.unop.w.trans v.unop.w.symm

private theorem arrow_image (T : Y.obj.AffineEtaleᵒᵖ) (i : (↥Y.obj.affineOpens)ᵒᵈ) :
    Nonempty ((V).obj i ⟶ T) ↔ Set.range T.unop.hom ⊆ ((OrderDual.ofDual i).val : Set Y.obj) := by
  have hi : IsAffineOpen (OrderDual.ofDual i).val := (OrderDual.ofDual i).property
  have := hi.isOpenImmersion_fromSpec
  erw [← hi.range_fromSpec]
  constructor
  · rintro ⟨a⟩
    have he : Scheme.Spec.map a.unop.left ≫ hi.fromSpec = T.unop.hom :=
      a.unop.w.trans (Category.comp_id _)
    erw [← he]
    exact fun _ ⟨x, h⟩ => ⟨Scheme.Spec.map a.unop.left x, h⟩
  · intro h
    let l := IsOpenImmersion.lift hi.fromSpec T.unop.hom h
    let a := Scheme.Spec.preimage (X := T.unop.left) (Y := ((V).obj i).unop.left) l
    have hl := IsOpenImmersion.lift_fac hi.fromSpec T.unop.hom h
    have ha : Scheme.Spec.map a ≫ ((V).obj i).unop.hom = T.unop.hom := by
      rw [show Scheme.Spec.map a = l from Scheme.Spec.map_preimage l]
      exact hl
    let k : T.unop ⟶ ((V).obj i).unop := MorphismProperty.CostructuredArrow.homMk a trivial ha
    exact ⟨k.op⟩

/-- Injective presheaves on the affine étale charts restrict to injective open diagrams. -/
public theorem open_etale_injective (F : Y.obj.AffineEtaleᵒᵖ ⥤ ModH) (h : Injective F) :
    Injective ((V) ⋙ F) :=
  OpenCharts.slice_injective (V) (fun W => Set.range W.unop.hom)
    (arrow_unique Y) (arrow_image Y) F h

private theorem etale_injective (T : ThreeValues Y) (j : ℤ) :
    Injective ((V) ⋙ T.et.val ⋙ HomologicalComplex.eval _ _ j) := by
  have hI : Injective (termPresheaf T.et.val j) :=
    (sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) ModH).map_injective
      ⟨_, T.et.isSheaf j⟩ (T.et.injective j)
  exact open_etale_injective Y _ hI

/-- Affine open neighborhoods form a filtered family under refinement. -/
public theorem open_filtered (x : Y.obj) :
    IsFiltered {i : (↥Y.obj.affineOpens)ᵒᵈ // x ∈ ((openIndex Y).obj i).unop.val} where
  nonempty := by
    obtain ⟨U, h, hx, -⟩ := affine_isOpenBasis Y x ⊤ trivial
    exact ⟨⟨OrderDual.toDual ⟨U,h⟩, hx⟩⟩
  cocone_objs i j := by
    obtain ⟨U, h, hx, le⟩ := affine_isOpenBasis Y x
      (((openIndex Y).obj i.val).unop.val ⊓ ((openIndex Y).obj j.val).unop.val)
      ⟨i.property, j.property⟩
    exact ⟨⟨OrderDual.toDual ⟨U,h⟩, hx⟩, homOfLE (le.trans inf_le_left),
      homOfLE (le.trans inf_le_right), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

variable {P : Type} [Preorder P] (r : P ⥤ (↥Y.obj.affineOpens)ᵒᵈ)

private theorem etale_limit (T : ThreeValues Y)
    (hf : ∀ x : Y.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val}) :
    IsIso (limit.pre ((V) ⋙ T.et.val) r) :=
  ChartCover.pre_complex r _ fun j => ChartCover.pre_sheaf r (openIndex Y)
    (open_filtered Y) hf _ (T.et.isSheaf j)

/-- Compute the localized fibre using the affine étale model. The unit is
invertible after reduction at each affine, hence also on the derived limit. -/
private theorem open_reduced (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (T : ThreeValues Y)
    (hfilt : ∀ x : Y.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val})
    (hi : ∀ M : (↥Y.obj.affineOpens)ᵒᵈ ⥤ ModH, Injective M → Injective (r ⋙ M)) :
    Nonempty (localFibre p n (derivedDiagram (r ⋙ openRings Y ⋙ Original.ordinary)) ≅
      localFibre p n T.zar.sections) := by
  let G := (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).functor
  have hc : cycl n ∈ primePowerScalars := by
    have h := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
    rwa [pow_one, ← hn] at h
  have ht : IsTaylorOrCyclotomic (cycl n) := Or.inr ⟨n, hn ▸ p.property.one_lt, rfl⟩
  have hr := (isRegular_of_isTaylorOrCyclotomic ht).left
  have hz := (localPoint_algebraMap p n (cycl n)).trans (evalLocal_cycl p n)
  let K := openRings Y ⋙ Original.ordinary
  let L := (V) ⋙ T.et.val
  let f : K ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH ⟶ L :=
    Functor.whiskerLeft (openRings Y) habiroCohomologyComplexUnit ≫
      Functor.whiskerLeft (V) T.et.unit
  have hf (i : (↥Y.obj.affineOpens)ᵒᵈ) : IsIso ((derivedReduction t[cycl n]).map (Q.map (f.app i))) := by
    have hu := isIso_habiroCohomologyComplexUnit_reduction ht (s := 1) le_rfl
    rw [pow_one] at hu
    dsimp only [f, NatTrans.comp_app, Functor.whiskerLeft_app]
    erw [Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' ((NatTrans.isIso_iff_isIso_app _).mp hu ((openRings Y).obj i))
      (affine_unit_reduction hc T.et ((V).obj i))
  obtain ⟨u, hu⟩ := Reduction.exists_map (r ⋙ K) (r ⋙ L)
    (T.et.bounded.imp fun _ hb j hj i => hb j hj ((V).obj (r.obj i)))
    (fun j => hi _ (etale_injective Y T j)) (Functor.whiskerLeft r f) _ hr (fun i => hf (r.obj i))
  have := etale_limit Y r T hfilt
  have : (openIndex Y).IsEquivalence := index_equivalence Y
  let e : Q.obj (limit (r ⋙ L)) ≅ T.et.sections :=
    Q.mapIso (asIso (limit.pre L r)).symm ≪≫
    Q.mapIso (Functor.Initial.limitIso (openIndex Y) ((openChart Y).op ⋙ T.et.val)) ≪≫
      (restrictIso T.et).symm
  have h₁ : IsIso (G.map u) :=
    TaylorBaseChange.isIso_extend_of_reduction (localPoint p n) _ hr hz u hu
  have h₂ : IsIso (G.map T.zariskiToEtale) :=
    TaylorBaseChange.isIso_extend_of_reduction (localPoint p n) _ hr hz T.zariskiToEtale
      (zariskiToEtale_reduction T hc)
  exact ⟨@asIso _ _ _ _ _ h₁ ≪≫ G.mapIso e ≪≫ (@asIso _ _ _ _ _ h₂).symm⟩

private theorem diagram_iso {I : Type} [SmallCategory I] {R : Type} [CommRing R]
    {K L : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ} (e : K ≅ L) :
    Nonempty (derivedDiagram K ≅ derivedDiagram L) := by
  let a : diagramComplex K ≅ diagramComplex L := Hom.isoOfComponents
    (fun i => Functor.isoWhiskerRight e (HomologicalComplex.eval _ _ i)) (by
      intro i j h
      apply NatTrans.ext
      funext t
      exact (e.hom.app t).comm i j)
  let b : diagramPlus K ≅ diagramPlus L :=
    Plus.ι.preimageIso (Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso a))
  exact ⟨Plus.ι.mapIso (lim.rightDerivedFunctorPlus.mapIso b)⟩

local notation "q[" n "]" => Ideal.Quotient.mk (Ideal.span ({t[cycl n]} : Set Habiro))
local notation "ext[" g "]" => Functor.mapHomologicalComplex (ModuleCat.extendScalars g) (ComplexShape.up ℕ)

private theorem point_comp (p : Nat.Primes) (n : ℕ) [NeZero n]
    (g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n)
    (h : g.comp q[n] = localPoint p n)
    {I : Type} [SmallCategory I] (K : I ⥤ CochainComplex ModH ℕ) :
    Nonempty (derivedDiagram (K ⋙ ext[localPoint p n]) ≅
      derivedDiagram (K ⋙ ext[q[n]] ⋙ ext[g])) := by
  rw [← h]
  exact diagram_iso (Functor.isoWhiskerLeft K
    (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q[n] g) (.up ℕ)))

private theorem derived_point_comp (p : Nat.Primes) (n : ℕ) [NeZero n]
    (g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n)
    (h : g.comp q[n] = localPoint p n)
    (K : DerivedCategory ModH) :
    Nonempty (derivedBaseChange g (derivedBaseChange q[n] K) ≅ localFibre p n K) := by
  rw [localFibre_def, ← h]
  exact ⟨(totalDerivedExtensionScalarsComp.{0,0} q[n] g).app K⟩

open AlgebraicTopology
open scoped Simplicial

/-- Pass to the quotient by the divisor on the product of the open and
simplex categories, where regularity can be checked term by term. -/
private theorem diagram_quotient {I : Type} [SmallCategory I] (D : I ⥤ SimplexCategory ⥤ ModH)
    (n : ℕ) (hn : 1 < n) (hr : ∀ i a, IsSMulRegular ((D.obj i).obj a) t[cycl n]) :
    Nonempty (derivedBaseChange q[n] (derivedDiagram (D ⋙ alternatingCofaceMapComplex ModH)) ≅
      derivedDiagram (D ⋙ alternatingCofaceMapComplex ModH ⋙ ext[q[n]])) := by
  let G := ModuleCat.extendScalars q[n]
  let D' := D ⋙ (CosimplicialObject.whiskering _ _).obj G
  have : G.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} q[n]).left_adjoint_additive
  let e : Functor.uncurry.obj D ⋙ G ≅ Functor.uncurry.obj D' :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact G.map_comp ((D.map f.1).app X.2) ((D.obj Y.1).map f.2))
  obtain ⟨a⟩ := derivedDiagram_cofaces D
  obtain ⟨b⟩ := derivedRow_cartier _ t[cycl n] rfl
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)) (Functor.uncurry.obj D)
    (fun i => hr i.1 i.2)
  obtain ⟨c⟩ := derivedDiagram_cofaces D'
  obtain ⟨d⟩ := diagram_iso (Functor.isoWhiskerLeft D
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G))
  exact ⟨(totalDerivedExtensionScalars.{0,0,0} q[n]).functor.mapIso a ≪≫ b ≪≫
    derivedRowIso e ≪≫ c.symm ≪≫ d.symm⟩

private theorem open_quotient (n : ℕ) (hn : 1 < n) :
    Nonempty (derivedBaseChange q[n] (derivedDiagram (r ⋙ openRings Y ⋙ Original.ordinary)) ≅
      derivedDiagram (r ⋙ openRings Y ⋙ Original.ordinary ⋙ ext[q[n]])) := by
  let U := forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) ModH
  let D := r ⋙ openRings Y ⋙ commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj U
  refine diagram_quotient D n hn fun i a => ?_
  let A := (openRings Y).obj (r.obj i)
  let L := totalComplex habiroData A
  let e := L.extendXIso ComplexShape.embeddingUpNat (i := a.len) (i' := a.len) rfl
  exact (e.toLinearEquiv.isSMulRegular_congr _).mp
    (habiro_nerve_regular A hn (isCyclOrQInt_cycl n) a.len)

end OpenReduction

section FiniteRestriction

local notation "Sec[" R "," u "]" =>
  (Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 1)) u ⋙ lim)

/-- Restriction on sections along a functor of indexing categories. -/
@[expose] public def restrictSections (R : Type) [CommRing R] {I P : Type}
    [SmallCategory I] [SmallCategory P] (u : I ⥤ Cᵒᵖ) (r : P ⥤ I) :
    Sec[R,u] ⟶ Sec[R,r ⋙ u] where
  app F := limit.pre (u ⋙ F) r
  naturality _ _ f := limit.map_pre (Functor.whiskerLeft u f) r

/-- For a restriction preserving injectives, deriving the composite gives
the derived limit of the restricted diagram. -/
private theorem compute_sections (R : Type) [CommRing R] {I : Type} [SmallCategory I]
    (u : I ⥤ Cᵒᵖ) (hu : ∀ M : Cᵒᵖ ⥤ ModuleCat.{0} R, Injective M → Injective (u ⋙ M))
    (K : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) :
    Nonempty (Plus.ι.obj (Sec[R,u].rightDerivedFunctorPlus.obj (diagramPlus K)) ≅
      derivedDiagram (u ⋙ K)) := by
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{0} R)).obj u
  have : W.PreservesInjectiveObjects := ⟨fun {M} => hu M⟩
  let E := (mapHomologicalComplexExtendIso W (diagramComplex K) ComplexShape.embeddingUpNat).symm
  let a : W.rightDerivedFunctorPlus.obj (diagramPlus K) ≅ diagramPlus (u ⋙ K) :=
    W.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app _ ≪≫
    Plus.ι.preimageIso (W.mapDerivedCategoryFactors.app
      ((diagramComplex K).extend ComplexShape.embeddingUpNat) ≪≫ Q.mapIso E)
  exact ⟨Plus.ι.mapIso (W.rightDerivedFunctorPlusCompObjIso lim (diagramPlus K) ≪≫
    lim.rightDerivedFunctorPlus.mapIso a)⟩

variable (Y : SchFT) {P : Type} [Preorder P] (r : P ⥤ (↥Y.obj.obj.affineOpens)ᵒᵈ)

/-- A pointwise filtered cover computes derived sections of forms by applying
ordinary sheaf gluing to each term of the resolution. -/
private theorem restricted_forms (R : Type) [CommRing R]
    (hf : ∀ x : Y.obj.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val}) (j : ℕ) :
    IsIso ((restrictSections R (openCharts Y.obj) r).rightDerivedFunctorPlus.app
      ((Plus.singleFunctor _ 0).obj (chartForms R j))) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := chartForms_sheaf_resolution R j
  let L := sheafToPresheaf etaleTopology (ModuleCat.{0} R)
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction etaleTopology (ModuleCat.{0} R))
  let I := L.mapCochainComplexPlus.obj J
  let K := (HomotopyCategory.Plus.quotient (Cᵒᵖ ⥤ ModuleCat.{0} R)).obj I
  let F := Sec[R,openCharts Y.obj]
  let G := Sec[R,r ⋙ openCharts Y.obj]
  let α : F ⟶ G := restrictSections R (openCharts Y.obj) r
  have hK (H : (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R) [H.Additive] :
      IsIso (H.rightDerivedFunctorPlusUnith.app K) :=
    H.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic K (fun n => by
      have : Injective (K.obj.as.X n) := L.injective_obj_of_injective (hJ n)
      exact H.rightAcyclic_of_injective (K.obj.as.X n))
  have hF := hK F
  have hG := hK G
  let ψ := α.mapCochainComplexPlus.app I
  have : ∀ n, IsIso (ψ.hom.f n) := fun n =>
    ChartCover.pre_sheaf r (openIndex Y.obj) (open_filtered Y.obj) hf _
      (FormResolution.restrict_sheaf R Y.obj (J.obj.X n))
  have : IsIso ψ.hom := HomologicalComplex.Hom.isIso_of_components ψ.hom
  have : IsIso ((CochainComplex.Plus.ι _).map ψ) := inferInstanceAs (IsIso ψ.hom)
  have : IsIso ψ := isIso_of_reflects_iso ψ (CochainComplex.Plus.ι _)
  have hα : IsIso (α.mapHomotopyCategoryPlus.app K) := by
    change IsIso ((HomotopyCategory.Plus.quotient _).map ψ)
    infer_instance
  have he : IsIso (α.rightDerivedFunctorPlus.app (Plus.Qh.obj K)) := by
    have : IsIso (F.rightDerivedFunctorPlusUnith.app K ≫
        α.rightDerivedFunctorPlus.app (Plus.Qh.obj K)) := by
      rw [NatTrans.rightDerivedFunctorPlus_fach_app α K]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.rightDerivedFunctorPlusUnith.app K) _
  let ee := (Plus.quotientCompQhIso (Cᵒᵖ ⥤ ModuleCat.{0} R)).app I
  exact (NatTrans.isIso_app_iff_of_iso α.rightDerivedFunctorPlus (ee ≪≫ e)).mp he

/-- Restriction to a pointwise filtered cover is invertible on derived sections of the localized nerve. -/
public theorem specialized_chart (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (hf : ∀ x : Y.obj.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val}) :
    IsIso ((restrictSections (localCycl p n) (openCharts Y.obj) r).rightDerivedFunctorPlus.app
      (chartPlus p n)) := by
  let O := localCycl p n
  let K := chartPlus p n
  let F := Sec[O,openCharts Y.obj]
  let G := Sec[O,r ⋙ openCharts Y.obj]
  let θ := (restrictSections O (openCharts Y.obj) r).rightDerivedFunctorPlus
  have : NatTrans.CommShift θ ℤ := by dsimp only [θ]; infer_instance
  refine comparison_iso_of_homology θ (fun L a h => ?_) (fun L a h => ?_) K 0
    (inferInstanceAs ((chartPlus p n).IsGE 0)) ?_
  · have := h
    exact F.isGE_rightDerivedFunctorPlus_obj L a
  · have := h
    exact G.isGE_rightDerivedFunctorPlus_obj L a
  intro j
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨e⟩ := localChart_homology_forms p n hn m
    let z := homologyDiagramIso (chartInput p n) m ≪≫ e
    exact (NatTrans.isIso_app_iff_of_iso θ ((Plus.singleFunctor _ 0).mapIso z)).mpr
      (restricted_forms Y r O hf m)
  · have hZ : IsZero ((Plus.homologyFunctor _ j).obj K) :=
      Plus.isZero_homology_of_isGE' K 0 j (lt_of_not_ge hj)
    exact IsZero.isIso
      (F.rightDerivedFunctorPlus.map_isZero ((Plus.singleFunctor _ 0).map_isZero hZ))
      (G.rightDerivedFunctorPlus.map_isZero ((Plus.singleFunctor _ 0).map_isZero hZ)) _

/-- Injective chart presheaves restrict to injective diagrams on affine opens. -/
public theorem openCharts_injective {R : Type} [CommRing R] (M : Cᵒᵖ ⥤ ModuleCat.{0} R)
    (hM : Injective M) : Injective (openCharts Y.obj ⋙ M) :=
  OpenCharts.restrict_injective (Y := Y.obj.obj) (openCharts Y.obj)
    (fun i => (chartOpenMap Y i).hom.hom) (openMap_immersion Y) (openMap_range Y)
    (fun a => openMap_comm Y a) M hM

/-- Apply the restriction comparison to the specialized affine nerve using
the identification of its homology with differential forms. -/
private theorem specialized_restriction (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (hf : ∀ x : Y.obj.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val})
    (hi : ∀ M : (↥Y.obj.obj.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} (localCycl p n),
      Injective M → Injective (r ⋙ M)) :
    Nonempty (derivedDiagram (openRings Y.obj ⋙ Original.ordinary ⋙
      (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)) ≅
      derivedDiagram (r ⋙ openRings Y.obj ⋙ Original.ordinary ⋙
        (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ))) := by
  let O := localCycl p n
  let u := openCharts Y.obj
  have hu (M : Cᵒᵖ ⥤ ModuleCat.{0} O) (hM : Injective M) : Injective (u ⋙ M) :=
    openCharts_injective Y M hM
  obtain ⟨e⟩ := chartRestriction_input p n Y
  obtain ⟨a⟩ := compute_sections O u hu (chartInput p n)
  obtain ⟨b⟩ := compute_sections O (r ⋙ u) (fun M h => hi _ (hu M h)) (chartInput p n)
  have h := specialized_chart Y r p n hn hf
  exact ⟨(diagram_iso e).some.symm ≪≫ a.symm ≪≫ Plus.ι.mapIso (@asIso _ _ _ _ _ h) ≪≫
    b ≪≫ (diagram_iso (Functor.isoWhiskerLeft r e)).some⟩

end FiniteRestriction

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. Once the indexing
category consists of affine opens, the derived limit of the specialized
original nerve compares with base change of Zariski hypercohomology.
This uses affine derived reduction and commutation with localization on X. -/
private theorem openFibre_zariskiSections (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) {Y : SchFT} (T : ThreeValues Y.obj) :
    Nonempty (derivedDiagram (openRings Y.obj ⋙ Original.ordinary ⋙
      (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)) ≅
      localFibre p n T.zar.sections) := by
  have hn' : 1 < n := hn ▸ p.property.one_lt
  have : Smooth (specZIsTerminal.from Y.obj.obj) := Y.obj.property
  have : QuasiCompact (specZIsTerminal.from Y.obj.obj) := Y.property
  have : AlgebraicGeometry.IsNoetherian Y.obj.obj :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (specZIsTerminal.from Y.obj.obj)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (specZIsTerminal.from Y.obj.obj) }
  -- A finite family suffices for both sheaf computations and lets flat
  -- localization commute with the derived limit.
  obtain ⟨P, hP, r, hf, hi⟩ := OpenCharts.exists_finite (Y := Y.obj.obj)
  let := Fintype.ofFinite P
  obtain ⟨g, hg, he⟩ := local_point_flat p n hn'
  let K := r ⋙ openRings Y.obj ⋙ Original.ordinary
  let q := Ideal.Quotient.mk (Ideal.span ({t[cycl n]} : Set Habiro))
  obtain ⟨cover⟩ := specialized_restriction Y r p n hn hf (hi (localCycl p n))
  obtain ⟨factor⟩ := point_comp p n g he K
  obtain ⟨flat⟩ := FiniteLimits.base_change g hg
    (K ⋙ (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ))
  obtain ⟨quotient⟩ := open_quotient Y.obj r n hn'
  obtain ⟨compose⟩ := derived_point_comp p n g he (derivedDiagram K)
  obtain ⟨comparison⟩ := open_reduced Y.obj r p n hn T hf (hi Habiro)
  exact ⟨cover ≪≫ factor ≪≫ flat.symm ≪≫
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} g).functor.mapIso
      quotient.symm ≪≫ compose ≪≫ comparison⟩

private theorem chartFibre_openComparison (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) (Y : SchFT) :
    IsIso ((chartOpenDerivedComparison (localCycl p n) Y).app (chartPlus p n)) := by
  let O := localCycl p n
  let K := chartPlus p n
  let r := chartRestriction O Y
  let l := lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} O)
  let θ := chartOpenDerivedComparison O Y
  have : NatTrans.CommShift θ ℤ :=
    derived_comparison_shift r l (chartSections O Y) (chartOpenComparison O Y)
  refine comparison_iso_of_homology θ (fun L a h => ?_) (fun L a h => ?_) K 0
    (inferInstanceAs ((chartPlus p n).IsGE 0)) ?_
  · have := h
    exact (chartSections O Y).isGE_rightDerivedFunctorPlus_obj L a
  · have := h
    have := r.isGE_rightDerivedFunctorPlus_obj L a
    exact l.isGE_rightDerivedFunctorPlus_obj (r.rightDerivedFunctorPlus.obj L) a
  intro j
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨e⟩ := localChart_homology_forms p n hn m
    let z := homologyDiagramIso (chartInput p n) m ≪≫ e
    exact (NatTrans.isIso_app_iff_of_iso θ ((Plus.singleFunctor _ 0).mapIso z)).mpr
      (chartForms_openComparison O Y m)
  · have hZ : IsZero ((Plus.homologyFunctor _ j).obj K) :=
      Plus.isZero_homology_of_isGE' K 0 j (lt_of_not_ge hj)
    exact IsZero.isIso
      ((chartSections O Y).rightDerivedFunctorPlus.map_isZero ((Plus.singleFunctor _ 0).map_isZero hZ))
      ((r.rightDerivedFunctorPlus ⋙ l.rightDerivedFunctorPlus).map_isZero ((Plus.singleFunctor _ 0).map_isZero hZ)) _


/-- Paper: Complete Proposition I.3.1.4.2, p. 81. On a termwise injective
representative of the localized nerve the actual restriction from the right
Kan extension to the affine opens is a quasi-isomorphism. The component
formula fixes the map on sections under the affine augmentation. -/
public theorem chartFibre_restrict_resolution (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) (Y : SchFT)
    (J : CochainComplex.Plus (Cᵒᵖ ⥤ ModuleCat.{0} (localCycl p n)))
    (hi : ∀ m, Injective (J.obj.X m)) (e : Plus.Q.obj J ≅ chartPlus p n) :
    let O := localCycl p n
    let u : C ⥤ SchFT := ObjectProperty.lift (fun Y : SmSch =>
      QuasiCompact (specZIsTerminal.from Y.obj)) (Descent.smoothSchemes.lift U smooth_U)
      (fun c => inferInstanceAs (QuasiCompact (specZIsTerminal.from (U.obj c))))
    let F := u.op.ran ⋙ (evaluation SchFTᵒᵖ (ModuleCat.{0} O)).obj (op Y)
    let G := (Functor.whiskeringLeft _ _ (ModuleCat.{0} O)).obj (openCharts Y.obj) ⋙ lim
    ∃ g : F.mapCochainComplexPlus.obj J ⟶ G.mapCochainComplexPlus.obj J,
      QuasiIso g.hom ∧ ∀ m i,
        let a : u.obj ((openCharts Y.obj).obj i).unop ⟶ Y :=
          ObjectProperty.homMk (ObjectProperty.homMk
            ((specIso ((openRings Y.obj).obj i)).hom ≫
              ((openChart Y.obj).obj ((openIndex Y.obj).obj i).unop).hom))
        g.hom.f m ≫ limit.π (openCharts Y.obj ⋙ J.obj.X m) i =
          (u.op.ran.obj (J.obj.X m)).map a.op ≫
            (u.op.ranCounit.app (J.obj.X m)).app ((openCharts Y.obj).obj i) := by
  intro O u F G
  let W := chartRestriction O Y
  let L := lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} O)
  have : W.PreservesInjectiveObjects := ⟨fun {M} => openCharts_injective Y M⟩
  let α := chartOpenComparison O Y
  have hc := (NatTrans.isIso_app_iff_of_iso (chartOpenDerivedComparison O Y) e).mpr
    (chartFibre_openComparison p n hn Y)
  have ha : IsIso (α.rightDerivedFunctorPlus.app (Plus.Q.obj J)) :=
    (isIso_comp_right_iff _ ((W.rightDerivedFunctorPlusComp L).app (Plus.Q.obj J))).mp hc
  refine ⟨α.mapCochainComplexPlus.app J, ?_, fun m i => limit.lift_π (chartOpenCone O Y (J.obj.X m)) i⟩
  obtain ⟨b, hb⟩ := J.property
  let K : CochainComplex (InjectiveObject (Cᵒᵖ ⥤ ModuleCat.{0} O)) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective _) J.obj hi
  have hK : K.IsStrictlyGE b :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff K (InjectiveObject.ι _) b).mp hb
  let I : CochainComplex.Plus (InjectiveObject (Cᵒᵖ ⥤ ModuleCat.{0} O)) := ⟨K, b, hK⟩
  let T := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have hF : IsIso ((chartSections O Y).rightDerivedFunctorPlusUnit.app J) :=
    inferInstanceAs (IsIso ((chartSections O Y).rightDerivedFunctorPlusUnit.app T))
  have hG : IsIso ((W ⋙ L).rightDerivedFunctorPlusUnit.app J) :=
    inferInstanceAs (IsIso ((W ⋙ L).rightDerivedFunctorPlusUnit.app T))
  have h : IsIso (Plus.Q.map (α.mapCochainComplexPlus.app J) ≫
      (W ⋙ L).rightDerivedFunctorPlusUnit.app J) := by
    erw [← NatTrans.rightDerivedFunctorPlus_fac_app α J]
    exact IsIso.comp_isIso' hF ha
  have : IsIso (Plus.Q.map (α.mapCochainComplexPlus.app J)) :=
    IsIso.of_isIso_comp_right _ ((W ⋙ L).rightDerivedFunctorPlusUnit.app J)
  exact (isIso_Q_map_iff_quasiIso _ _).mp
    (Plus.ι.map_isIso (Plus.Q.map (α.mapCochainComplexPlus.app J)))

end OpenRestriction

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. The derived right Kan extension
of the ordinary form diagram along the affine inclusion is computed on each scheme
by the derived limit of its sections on the inverse images of affine opens.
The coefficient ring here is any base change of ℤ. -/
private theorem chartForms_derivedSections (R : Type) [CommRing R] (Y : SchFT) (i j : ℕ) :
    Nonempty (((Plus.homologyFunctor _ i).obj ((chartRan R).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj (chartForms R j)))).obj (op Y) ≅
      (DerivedCategory.homologyFunctor _ (i : ℤ)).obj
        (derivedRow (affineOpenForms R Y.obj.obj j))) := by
  let K := (Plus.singleFunctor _ 0).obj (chartForms R j)
  let r := chartRestriction R Y
  let l := lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} R)
  obtain ⟨e⟩ := chartSections_homology R Y K i
  obtain ⟨h⟩ := chartRestriction_forms R Y j
  let f := @asIso _ _ _ _ _ (chartForms_openComparison R Y j)
  let z := r.rightDerivedFunctorPlusObjSingleIso (chartForms R j) ≪≫
    (Plus.singleFunctor _ 0).mapIso h
  exact ⟨e ≪≫ (Plus.homologyFunctor _ (i : ℤ)).mapIso (f ≪≫ l.rightDerivedFunctorPlus.mapIso z)⟩

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. The cohomology of the derived
right Kan extension of the specialized original affine nerve computes the localized
Zariski hypercohomology of the completed affine rule. This comparison incorporates
the affine derived reduction, Zariski descent, and commutation with localization on
a quasi-compact and quasi-separated scheme. -/
private theorem chartFibre_zariskiSections (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) {Y : SchFT} (T : ThreeValues Y.obj) (d : ℕ) :
    Nonempty (((Plus.homologyFunctor _ d).obj
      ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj (chartPlus p n))).obj (op Y) ≅
      (DerivedCategory.homologyFunctor _ (d : ℤ)).obj (localFibre p n T.zar.sections)) := by
  let O := localCycl p n
  let K := chartPlus p n
  let l := lim (J := (↥Y.obj.obj.affineOpens)ᵒᵈ) (C := ModuleCat.{0} O)
  obtain ⟨e⟩ := chartSections_homology O Y K d
  obtain ⟨z⟩ := chartRestriction_derived_input p n Y
  obtain ⟨h⟩ := openFibre_zariskiSections p n hn T
  let f := @asIso _ _ _ _ _ (chartFibre_openComparison p n hn Y)
  exact ⟨e ≪≫ (Plus.homologyFunctor _ (d : ℤ)).mapIso (f ≪≫ l.rightDerivedFunctorPlus.mapIso z) ≪≫
    (DerivedCategory.homologyFunctor _ (d : ℤ)).mapIso h⟩

private theorem chartRows (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (i j : ℕ) (Y : SchFT) :
    Nonempty (((Plus.homologyFunctor _ i).obj ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj (chartPlus p n))))).obj
        (op Y) ≅ modelTerm p n Y.obj.obj i j) := by
  let R := localCycl p n
  obtain ⟨e⟩ := localChart_homology_forms p n hn j
  let f := homologyDiagramIso (chartInput p n) j ≪≫ e
  let F := Plus.singleFunctor (Cᵒᵖ ⥤ ModuleCat.{0} R) 0 ⋙
    (chartRan R).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ i
  obtain ⟨g⟩ := chartForms_derivedSections R Y i j
  obtain ⟨h⟩ := affineOpenForms_term p n Y.obj.obj i j
  exact ⟨((evaluation _ _).obj (op Y)).mapIso (F.mapIso f) ≪≫ g ≪≫ h⟩

private theorem chartTotal (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (d : ℕ) (Y : SchFT) :
    Nonempty (((Plus.homologyFunctor _ d).obj
      ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj (chartPlus p n))).obj
        (op Y) ≅ modelTarget p n Y.obj d) := by
  obtain ⟨T⟩ := exists_threeValues Y.obj
  obtain ⟨e⟩ := chartFibre_zariskiSections p n hn T d
  obtain ⟨f⟩ := localFibre_zariski_etale p n hn T
  exact ⟨e ≪≫ (DerivedCategory.homologyFunctor _ (d : ℤ)).mapIso f⟩

private theorem objectwise_model (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (Y : SchFT) :
    let O := localCycl p n
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ modelTerm p n Y.obj.obj i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (modelTarget p n Y.obj d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  let ev := (evaluation SchFTᵒᵖ (ModuleCat.{0} (localCycl p n))).obj (op Y)
  obtain ⟨E, h₂, hF⟩ := evaluated_hypercohomology (chartRan _) (chartPlus p n) ev
    (modelTarget p n Y.obj) (fun d => chartTotal p n hn d Y)
  exact ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ (chartRows p n hn i j Y).some⟩, hF⟩


/-- Paper: Complete Proposition I.3.1.4.2, p. 81, equation (I.3.1.4.7). The
objectwise truncation construction with the ordinary twisted form cohomology and the
localized completed étale abutment. -/
public theorem objectwise_from_charts (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (Y : SchFT) :
    let O := localCycl p n
    let P := fun i j : ℕ =>
      let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
      let g := pullback.snd (specZIsTerminal.from Y.obj.obj) base
      let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
      let forms := (CochainComplex.single₀ _).obj (Ω.X j)
      let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
        (resolvedHypercohomology g forms)
      ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))
    let M := fun d : ℕ => (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (d : ℤ)).obj
      (localFibre p n ((Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧))
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (M d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  exact objectwise_model p n hn Y

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The same construction in the
abelian category of contravariant diagrams gives natural comparisons and filtrations. -/
public theorem natural_from_charts (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    let O := localCycl p n
    let P₀ := fun (i j : ℕ) (Y : SchFT) =>
      let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
      let g := pullback.snd (specZIsTerminal.from Y.obj.obj) base
      let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
      let forms := (CochainComplex.single₀ _).obj (Ω.X j)
      let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
        (resolvedHypercohomology g forms)
      ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))
    let T₀ := fun (d : ℕ) (Y : SchFT) =>
      (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (d : ℤ)).obj
        (localFibre p n ((Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧))
    ∃ (P : ℕ → ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O))
      (T : ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O)),
      (∀ (i j : ℕ) (Y : SchFT), Nonempty ((P i j).obj (op Y) ≅ P₀ i j Y)) ∧
      (∀ (d : ℕ) (Y : SchFT), Nonempty ((T d).obj (op Y) ≅ T₀ d Y)) ∧
      ∃ E : E₂CohomologicalSpectralSequenceNat (SchFTᵒᵖ ⥤ ModuleCat.{0} O),
        (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
        ∀ d : ℕ, ∃ (F : ℕ → Subobject (T d)) (hF : Antitone F), F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
          ∀ i j : ℕ, i + j = d →
            Nonempty ((E.page (d+2)).X (i, j) ≅ cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let G := chartRan (localCycl p n)
  let K := chartPlus p n
  obtain ⟨E, h₂, hF⟩ := diagram_hypercohomology G K
  exact ⟨fun i j => (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj K))),
    fun d => (Plus.homologyFunctor _ d).obj (G.rightDerivedFunctorPlus.obj K),
    chartRows p n hn, chartTotal p n hn, E, h₂, hF⟩

end AffineModel

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
