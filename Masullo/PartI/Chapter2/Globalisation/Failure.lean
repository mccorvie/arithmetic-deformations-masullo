module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartI.Chapter2.Globalisation.Failure_Imports
import Masullo.Foundations.ChartSite.Topology
import Masullo.PartI.Chapter2.Globalisation.Topologies
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Smooth.Basic
import StacksFrontier.Homology.ExtendScalars.DerivedHomology

/-! # The difference between the two hypercohomologies (Complete §I.2.3.4, pp. 67–68)

* At a point of `ℋ` where the order of `q` has two distinct prime divisors the affine rule becomes the
  constant diagram (equation (I.2.3.4.1)).
* Proposition I.2.3.4.1: for `X = Spec ℤ[1/2]` the map `C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` is not an isomorphism.
* Corollary I.2.3.4.2: the cohomology sheaves of `𝒞_{ℋ,X}` cannot all be quasi-coherent, also after
  reduction modulo `a_r` for `r ≥ 15`. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap (Polynomial ℤ) Habiro

/-! ### Constant coefficients at a point of mixed order -/

section Constant

variable {k : Type} [Field k] (f : Habiro →+* k)

/-- Paper: Complete §I.2.3.4, p. 67. The affine rule `A ↦ C_ℋ(A) ⊗ᴸ_ℋ k` at a point `f : ℋ ⟶ k`. -/
@[expose] def fibreRule : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} k) :=
  habiroCohomology ⋙
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0} f).functor

open scoped Simplicial in
/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67, equation (I.2.3.4.1). The unit at a point of
mixed order is pinned down: there is a natural transformation `u` from the constant functor with value
`ℋ[0]` to the total complex `totalComplexFunctor habiroData`, given in degree zero by the inclusion
`1 ↦ 1 ∈ (common habiroData A)([0])` (before completion), such that after extension to the
cochain complexes, completion, and derived base change along `f` it is an isomorphism for every
nonzero smooth `A`. The extension of its source `ℋ[0]` is `k[0]`. This excludes the units of the form
`q · (genuine unit)`, which are isomorphisms but send `1` to `q` on the point. -/
theorem fibre_unit {k : Type} [Field k] (f : Habiro →+* k)
    (h1 : 1 < orderOf (f (ι Polynomial.X)))
    (h2 : ¬ IsPrimePow (orderOf (f (ι Polynomial.X)))) :
    let E := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).functor
    let H := (CochainComplex.single₀ (ModuleCat.{0} Habiro)).obj (ModuleCat.of Habiro Habiro)
    ∃ u : (Functor.const SmoothZ).obj H ⟶ totalComplexFunctor habiroData,
      (∀ A, (u.app A).f 0 (1 : Habiro) =
        (1 : (common habiroData A).obj ⦋0⦌)) ∧
      ∀ A : SmoothZ, Nontrivial A.obj → IsIso (E.map
        (DerivedCategory.Q.map (HomologicalComplex.extendMap (u.app A)
          ComplexShape.embeddingUpNat) ≫ habiroCohomologyUnit.app A)) := by
  exact ⟨MixedFibre.augmentation, MixedFibre.augmentation_one,
    fun A _ => MixedFibre.augmentation_fibre f h1 h2 A⟩

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67, equation (I.2.3.4.1), and Theorem I.2.3.2.1
(proof), p. 64. If the order of `q` in `kˣ` has at least two distinct prime divisors, the unit
`k[0] ⟶ C_ℋ(A) ⊗ᴸ_ℋ k` is an equivalence for every nonzero smooth `A`, naturally in `A`. -/
theorem fibreRule_constant (h1 : 1 < orderOf (f (ι Polynomial.X)))
    (h2 : ¬ IsPrimePow (orderOf (f (ι Polynomial.X)))) :
    ∃ η : (Functor.const SmoothZ).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)) ⟶ fibreRule f,
      ∀ A : SmoothZ, Nontrivial A.obj → IsIso (η.app A) := by
  let E := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let H₀ := ModuleCat.of Habiro Habiro
  let H := (CochainComplex.single₀ (ModuleCat.{0} Habiro)).obj H₀
  let F := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro) ⋙ DerivedCategory.Q
  obtain ⟨u, _, hu⟩ := fibre_unit f h1 h2
  let eu : F.obj H ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj H₀ :=
    DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat H₀ 0 0 rfl) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Habiro) 0).symm.app H₀
  let e := E.mapIso eu ≪≫
    CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsRegularIso f
  let v : (Functor.const SmoothZ).obj H ⋙ F ⟶ habiroCohomology :=
    Functor.whiskerRight u F ≫ habiroCohomologyUnit
  let t := (Functor.associator _ F E) ≪≫ Functor.constComp SmoothZ H (F ⋙ E)
  refine ⟨(Functor.const SmoothZ).map e.inv ≫ t.inv ≫ Functor.whiskerRight v E, fun A hA => ?_⟩
  have h : IsIso ((Functor.whiskerRight v E).app A) := hu A hA
  change IsIso (((Functor.const SmoothZ).map e.inv).app A ≫
    t.inv.app A ≫ (Functor.whiskerRight v E).app A)
  infer_instance

end Constant

/-- The projections of `ℤ × ℤ` to its factors, as maps of smooth `ℤ`-algebras. -/
theorem smooth_int : smoothRings (CommRingCat.of ℤ) := by
  show Algebra.Smooth ℤ ℤ
  infer_instance

theorem smooth_int_prod : smoothRings (CommRingCat.of (ℤ × ℤ)) := by
  show Algebra.Smooth ℤ (ℤ × ℤ)
  let f : (Fin 2 → ℤ) →ₐ[ℤ] ℤ × ℤ :=
    AlgHom.prod (Pi.evalAlgHom ℤ (fun _ : Fin 2 => ℤ) 0) (Pi.evalAlgHom ℤ (fun _ : Fin 2 => ℤ) 1)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun p => ⟨![p.1, p.2], ?_⟩⟩
    · funext i
      fin_cases i
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd hxy
    · rfl
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective f hf)

/-! ### The scheme `Spec ℤ[1/2]` -/

theorem smooth_halfLine :
    Descent.smoothSchemes (Spec (CommRingCat.of (Localization.Away (2 : ℤ)))) := by
  have : Algebra.Smooth ℤ (Localization.Away (2 : ℤ)) := Algebra.Smooth.of_isLocalization_Away 2
  have he : specZIsTerminal.from (Spec (CommRingCat.of (Localization.Away (2 : ℤ)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))) :=
    specZIsTerminal.hom_ext _ _
  show Smooth (specZIsTerminal.from _)
  rw [he, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr this

/-- Paper: Complete Proposition I.2.3.4.1, p. 67. The scheme `X = Spec(ℤ[1/2])`. -/
@[expose] def halfLine : SmSch :=
  ⟨Spec (CommRingCat.of (Localization.Away (2 : ℤ))), smooth_halfLine⟩

section HalfLineTop

private def rel343_26_topConnectedOpen : ConnOpens halfLine := by
  have : IsDomain (Localization.Away (2 : ℤ)) := Localization.Away.isDomain (by norm_num)
  have : ConnectedSpace halfLine.obj :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Localization.Away (2 : ℤ))))
  have : IsAffine halfLine.obj := inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (Localization.Away (2 : ℤ)))))
  exact ⟨⊤, isAffineOpen_top _, isConnected_univ⟩

private theorem rel343_26_fifteen_not_primePow : ¬ IsPrimePow (15 : ℕ) := by
  intro h
  obtain ⟨p, _, hp⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  have h₃ := hp 3 ⟨by norm_num, by decide⟩
  have h₅ := hp 5 ⟨by norm_num, by decide⟩
  omega

end HalfLineTop

section EtaleFibre

open CochainComplex.DerivedExtensionScalars
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "H" => (Functor.obj (CochainComplex.single₀ (ModuleCat Habiro)) H₀)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "L" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro))

private def strictAugmentation : (Functor.const SmoothZ).obj ((L).obj H) ⟶ habiroCohomologyComplex :=
  (Functor.constComp SmoothZ H L).inv ≫ Functor.whiskerRight MixedFibre.augmentation L ≫
    habiroCohomologyComplexUnit

private theorem strictAugmentation_app (A : SmoothZ) :
    strictAugmentation.app A = HomologicalComplex.extendMap (MixedFibre.augmentation.app A) upN ≫
      habiroCohomologyComplexUnit.app A := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

private theorem strictAugmentation_isIso {k : Type} [Field k] (f : Habiro →+* k)
    (h1 : 1 < orderOf (f (ι Polynomial.X))) (h2 : ¬ IsPrimePow (orderOf (f (ι Polynomial.X))))
    (A : SmoothZ) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map
      (DerivedCategory.Q.map (strictAugmentation.app A))) := by
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have heA : habiroCohomologyUnit.app A ≫ e.hom.app A =
      DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A) := NatTrans.congr_app he A
  let E := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let t : DerivedCategory.Q.obj ((L).obj H) ⟶ (derivedTotalFunctor habiroData).obj A :=
    DerivedCategory.Q.map (HomologicalComplex.extendMap (MixedFibre.augmentation.app A) upN)
  have ht : DerivedCategory.Q.map (strictAugmentation.app A) =
      (t ≫ habiroCohomologyUnit.app A) ≫ e.hom.app A := by
    rw [strictAugmentation_app]
    change DerivedCategory.Q.map (HomologicalComplex.extendMap (MixedFibre.augmentation.app A) upN ≫
      habiroCohomologyComplexUnit.app A) = _
    rw [DerivedCategory.Q.map_comp, Category.assoc, heA]
    rfl
  have hi : IsIso (E.map (t ≫ habiroCohomologyUnit.app A)) := MixedFibre.augmentation_fibre f h1 h2 A
  rw [ht, E.map_comp]
  infer_instance

private def chartAugmentation (Y : Descent.smoothSchemes.FullSubcategory) :
    (Functor.const (Y.obj.AffineEtale)ᵒᵖ).obj ((L).obj H) ⟶ chartRule Y :=
  Functor.whiskerLeft (Descent.chartRings Y) strictAugmentation

private theorem chartAugmentation_isIso (Y : Descent.smoothSchemes.FullSubcategory)
    {k : Type} [Field k] (f : Habiro →+* k)
    (h1 : 1 < orderOf (f (ι Polynomial.X))) (h2 : ¬ IsPrimePow (orderOf (f (ι Polynomial.X))))
    (U : (Y.obj.AffineEtale)ᵒᵖ) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map
      (DerivedCategory.Q.map ((chartAugmentation Y).app U))) :=
  strictAugmentation_isIso f h1 h2 ((Descent.chartRings Y).obj U)

open StacksDraft.Perfect
open Stacks.Cohomology.TerminalCohomology
open Stacks.Cohomology.DenseSubsiteConstant
open StacksDraft.DerivedCategoryHomology
local notation "R₂" => CommRingCat.of (Localization.Away (2 : ℤ))
local notation "X₀" => halfLine.obj
local notation "C" => Scheme.AffineEtale X₀
local notation "J" => Scheme.AffineEtale.topology X₀
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "G" => forget₂ ModH Ab
local notation "M[" f "," k "]" => (Functor.obj (ModuleCat.restrictScalars f) (ModuleCat.of k k))
local notation "Sgl[" M "]" => (Functor.obj (CochainComplex.singleFunctor ModH 0) M)

attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

private def rel343_26_baseChart : C :=
  Foundations.ChartSite.AffineEtale.whole R₂

private def rel343_26_baseChartIsTerminal : IsTerminal rel343_26_baseChart := by
  let U := rel343_26_baseChart
  have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Spec R₂)))
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
  intro V f
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  apply (cancel_mono U.hom).mp
  exact (Foundations.ChartSite.EtaleChart.affineEtale_w f).trans
    ((Category.comp_id _).trans (Spec.map_preimage _)).symm

private theorem constant_model_first {k : Type} [Field k] (f : Habiro →+* k) (hk : Nat.card k = 16)
    (N : HyperModel J ((Functor.const Cᵒᵖ).obj (Sgl[M[f,k]]))) :
    ¬ IsZero ((DerivedCategory.homologyFunctor ModH 1).obj N.sections) := by
  intro hz
  let W := rel343_26_baseChart
  let e := (limit.isLimit N.val).conePointUniqueUpToIso (limitOfDiagramInitial rel343_26_baseChartIsTerminal.op N.val)
  have hN : IsZero ((DerivedCategory.homologyFunctor ModH 1).obj
      (DerivedCategory.Q.obj (N.val.obj (op W)))) :=
    hz.of_iso ((DerivedCategory.homologyFunctor ModH 1).mapIso (DerivedCategory.Q.mapIso e.symm))
  have h1 : IsZero ((N.val.obj (op W)).homology 1) :=
    hN.of_iso ((DerivedCategory.homologyFunctorFactors ModH 1).symm.app _)
  let M := (ModuleCat.restrictScalars f).obj (ModuleCat.of k k)
  let A := (constantSheaf J Ab).obj ((G).obj M)
  obtain ⟨e₀⟩ := ConstantModel.constant_model_homology J M N W 1
  have hH : IsZero (Sheaf.H'.{0} A 1 W) := ((G).map_isZero h1).of_iso e₀.symm
  have hs : Subsingleton (Sheaf.H.{0,0} A 1) :=
    (subsingleton_H_iff_subsingleton_H' J A 1 W rel343_26_baseChartIsTerminal).mpr
      (AddCommGrpCat.subsingleton_of_isZero hH)
  let F := Scheme.AffineEtale.Spec X₀
  have hT : IsTerminal (F.obj W) := by
    let : MorphismProperty.ContainsIdentities (@Etale.{0}) := ⟨fun _ => inferInstance⟩
    exact MorphismProperty.Over.mkIdTerminal _ _
  have hlim (V : ((X₀).Etale)ᵒᵖ) : HasLimitsOfShape (StructuredArrow V F.op) Ab :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  exact KummerTwo.constant_first_nonzero hk (subsingleton_H_constantSheaf_of_isDenseSubsite'
    J (Scheme.smallEtaleTopology X₀) F rel343_26_baseChartIsTerminal hT (AddCommGrpCat.of k) 1 hs)

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. Perfect coefficient extension commutes with the
associated hypersheaf and its derived sections. A pointwise derived equivalence from constants gives the
constant-coefficient model after taking the derived fibre. -/
private theorem perfect_fibre_sections {k : Type} [Field k] (f : Habiro →+* k)
    (hp : letI := f.toAlgebra; IsPerfectModule (R := Habiro) k)
    {F : Cᵒᵖ ⥤ Cx} (T : HyperModel J F)
    (u : (Functor.const Cᵒᵖ).obj ((L).obj H) ⟶ F)
    (hu : ∀ U, IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map
      (DerivedCategory.Q.map (u.app U))))
    (N : HyperModel J ((Functor.const Cᵒᵖ).obj (Sgl[M[f,k]]))) :
    Nonempty ((ModuleCat.restrictScalars f).mapDerivedCategory.obj
      (derivedBaseChange f T.sections) ≅ N.sections) := by
  let e : (L).obj H ≅ HomologicalComplex.tensorUnit ModH (.up ℤ) :=
    HomologicalComplex.extendSingleIso upN H₀ 0 0 rfl
  let v := (Functor.const Cᵒᵖ).map e.inv ≫ u
  let E := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  have hv (U : Cᵒᵖ) : IsIso (E.map (DerivedCategory.Q.map (v.app U))) := by
    change IsIso (E.map (DerivedCategory.Q.map (e.inv ≫ u.app U)))
    rw [DerivedCategory.Q.map_comp, CategoryTheory.Functor.map_comp]
    have := hu U
    infer_instance
  exact PerfectTensor.perfect_sections rel343_26_baseChart rel343_26_baseChartIsTerminal f hp T v hv N

end EtaleFibre

section Fibres

variable {k : Type} [Field k] (f : Habiro →+* k)

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. The point of `ℋ` used in the proof exists: the
field with sixteen elements, where `q` is a generator of the multiplicative group, of order `15`. -/
theorem exists_point_sixteen : ∃ (k : Type) (_ : Field k) (f : Habiro →+* k),
    Nat.card k = 16 ∧ orderOf (f (ι Polynomial.X)) = 15 := by
  have hcard : Nat.card (GaloisField 2 4) = 16 := by
    rw [GaloisField.card 2 4 (by norm_num)]; norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 4)ˣ)
  have hunits : Nat.card (GaloisField 2 4)ˣ = 15 := by
    rw [Nat.card_units, hcard]
  have hord : orderOf (g : GaloisField 2 4) = 15 := by
    rw [orderOf_units, hg, hunits]
  let f₀ : S →+* GaloisField 2 4 := Polynomial.eval₂RingHom (Int.castRingHom _) (g : GaloisField 2 4)
  have hX : f₀ Polynomial.X = (g : GaloisField 2 4) := by
    exact Polynomial.eval₂_X (Int.castRingHom (GaloisField 2 4)) (g : GaloisField 2 4)
  have ha : f₀ (a 15) = 0 := by
    rw [a_succ 14 |> fun h => (show a 15 = a (14 + 1) from rfl).trans h, map_mul]
    have : f₀ (1 - Polynomial.X ^ (14 + 1)) = 0 := by
      rw [map_sub, map_one, map_pow, hX, sub_eq_zero]
      exact (hord ▸ pow_orderOf_eq_one (g : GaloisField 2 4)).symm
    rw [this, mul_zero]
  refine ⟨GaloisField 2 4, inferInstance, habiroPoint f₀ 15 ha, hcard, ?_⟩
  rw [habiroPoint_algebraMap, hX, hord]


/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67, equation (I.2.3.4.2). Let `k` have sixteen
elements and let `q` have order `15` in `kˣ`. The fibre of the Zariski hypercohomology of `Spec ℤ[1/2]`
has no first cohomology; it is `H¹(X_Zar, k) = 0`. -/
theorem halfLine_zariski_first (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15)
    (T : ThreeValues halfLine) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) 1).obj
      (derivedBaseChange f T.zar.sections)) := by
  clear hk
  let U := rel343_26_topConnectedOpen
  let V := op U
  have ht : IsTerminal U :=
    IsTerminal.ofUniqueHom (fun W => homOfLE (show W.1 ≤ U.1 from le_top))
      (fun _ _ => Subsingleton.elim _ _)
  let A := (Descent.chartRings halfLine).obj
    ((openChart halfLine).op.obj ((connIncl halfLine).op.obj V))
  have hA : Nontrivial A.obj := by
    have : IsDomain (Localization.Away (2 : ℤ)) := Localization.Away.isDomain (by norm_num)
    exact (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (2 : ℤ)))).hom.hom.domain_nontrivial
  obtain ⟨R, _, _⟩ := exists_connected_comparison T.zar
  obtain ⟨eZ⟩ := zariski_sections_iso T.zar R
  have hR : QuasiIso (R.unit.app V) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let J : GrothendieckTopology (ConnOpens halfLine) := ⊥
    let G := sheafBotEquivalence (C := ConnOpens halfLine) (ModuleCat.{0} Habiro)
    let φ := Functor.whiskerRight R.unit
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} Habiro) (.up ℤ) n)
    have hφ : IsIso (G.inverse.map φ) :=
      (J.W_sheafToPresheaf_map_iff_isIso (G.inverse.map φ)).mp (R.isLocal n)
    have hφ' : IsIso φ := isIso_of_reflects_iso φ G.inverse
    change IsIso (φ.app V)
    infer_instance
  let eR := (limit.isLimit R.val).conePointUniqueUpToIso (limitOfDiagramInitial ht.op R.val)
  obtain ⟨eC, _⟩ := habiroCohomologyComplex_comparison.exists
  let e : T.zar.sections ≅ habiroCohomology.obj A :=
    eZ ≪≫ DerivedCategory.Q.mapIso eR ≪≫ (asIso (DerivedCategory.Q.map (R.unit.app V))).symm ≪≫
      eC.symm.app A
  obtain ⟨η, hη⟩ := fibreRule_constant f (by rw [hq]; decide)
    (hq ▸ rel343_26_fifteen_not_primePow)
  have := hη A hA
  let E := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let K := (DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)
  let e' : derivedBaseChange f T.zar.sections ≅ K :=
    E.mapIso e ≪≫ (asIso (η.app A)).symm
  have hK : K.IsLE 0 := inferInstance
  exact (K.isZero_of_isLE 0 1 (by decide)).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) 1).mapIso e')

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67, equation (I.2.3.4.2). Under the same
assumptions the fibre of the étale hypercohomology has nonzero first cohomology; it is
`H¹(X_ét, k) ≠ 0`, with the class of the double cover `Spec ℤ[1/2, i]`. -/
theorem halfLine_etale_first (hk : Nat.card k = 16) (hq : orderOf (f (ι Polynomial.X)) = 15)
    (T : ThreeValues halfLine) :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) 1).obj
      (derivedBaseChange f T.et.sections)) := by
  have h1 : 1 < orderOf (f (ι Polynomial.X)) := by rw [hq]; decide
  have h2 : ¬ IsPrimePow (orderOf (f (ι Polynomial.X))) := hq ▸ rel343_26_fifteen_not_primePow
  have hp := PerfectPoint.point_perfect f hk hq
  let M := (ModuleCat.restrictScalars f).obj (ModuleCat.of k k)
  let F := (Functor.const halfLine.obj.AffineEtaleᵒᵖ).obj
    ((CochainComplex.singleFunctor (ModuleCat Habiro) 0).obj M)
  obtain ⟨N⟩ := exists_hyperModel (Scheme.AffineEtale.topology halfLine.obj) F ⟨0, fun n hn U =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
  obtain ⟨e⟩ := perfect_fibre_sections f hp T.et (chartAugmentation halfLine)
    (chartAugmentation_isIso halfLine f h1 h2) N
  intro h
  apply constant_model_first f hk N
  let R := ModuleCat.restrictScalars f
  let K := derivedBaseChange f T.et.sections
  exact (R.map_isZero h).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat Habiro) 1).mapIso e.symm ≪≫
      (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso R 1).app K)

end Fibres

/-- Paper: Complete §I.2.3.1, p. 63. The affine rule does not satisfy the sheaf condition for the covering
of `Spec(ℤ × ℤ)` by its two components: the restriction map
`C_ℋ(ℤ × ℤ) ⟶ C_ℋ(ℤ) ⨯ C_ℋ(ℤ)` is not an isomorphism. -/
theorem disjoint_cover_fails :
    let A : SmoothZ := ⟨CommRingCat.of (ℤ × ℤ), smooth_int_prod⟩
    let B : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
    let p₁ : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.fst ℤ ℤ))
    let p₂ : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.snd ℤ ℤ))
    ¬ IsIso (prod.lift (habiroCohomology.map p₁) (habiroCohomology.map p₂)) := by
  dsimp only
  intro hi
  obtain ⟨k, _, f, _, hq⟩ := exists_point_sixteen
  let E := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let A : SmoothZ := ⟨CommRingCat.of (ℤ × ℤ), smooth_int_prod⟩
  let B : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
  let p₁ : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.fst ℤ ℤ))
  let p₂ : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.snd ℤ ℤ))
  let K := habiroCohomology.obj B
  let L := prod.lift (habiroCohomology.map p₁) (habiroCohomology.map p₂)
  have hp : ¬ IsPrimePow (orderOf (f (ι Polynomial.X))) := by
    rw [hq]
    exact rel343_26_fifteen_not_primePow
  obtain ⟨η, hη⟩ := fibreRule_constant f (hq ▸ (by decide : 1 < 15)) hp
  have hA : IsIso (η.app A) := hη A (inferInstanceAs (Nontrivial (ℤ × ℤ)))
  have hB : IsIso (η.app B) := hη B (inferInstanceAs (Nontrivial ℤ))
  have h (p : A ⟶ B) : η.app A ≫ E.map (habiroCohomology.map p) = η.app B := by
    exact (η.naturality p).symm.trans (Category.id_comp (η.app B))
  have he := (cancel_epi (η.app A)).mp ((h p₁).trans (h p₂).symm)
  have hL : IsIso L := hi
  have : IsIso (E.map L) := E.map_isIso L
  have hproj : E.map (prod.fst : K ⨯ K ⟶ K) = E.map (prod.snd : K ⨯ K ⟶ K) := by
    apply (cancel_epi (E.map L)).mp
    rw [← E.map_comp, ← E.map_comp, prod.lift_fst, prod.lift_snd]
    exact he
  have hz : IsZero (E.obj K) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    have hc := congrArg (E.map (prod.lift (𝟙 K) (0 : K ⟶ K)) ≫ ·) hproj
    rw [← E.map_comp, ← E.map_comp, prod.lift_fst, prod.lift_snd, E.map_id, Functor.map_zero] at hc
    exact hc
  have hB₀ : IsZero ((fibreRule f).obj B) := hz
  have h0 : IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)) :=
    hB₀.of_iso (asIso (η.app B))
  have hk := (DerivedCategory.homologyFunctor (ModuleCat.{0} k) 0).map_isZero h0
  have hk₀ := hk.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} k)
    0).symm.app (ModuleCat.of k k))
  have hsub : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp hk₀
  exact one_ne_zero (hsub.elim (1 : k) 0)


/-- Paper: Complete Proposition I.2.3.4.1, p. 67. For `X = Spec(ℤ[1/2])` the comparison
`C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` of (I.2.3.1.3) is not an isomorphism. -/
theorem halfLine_not_isIso (T : ThreeValues halfLine) : ¬ IsIso T.zariskiToEtale := by
  intro hT
  obtain ⟨k, _, f, hk, hq⟩ := exists_point_sixteen
  refine halfLine_etale_first f hk hq T ((halfLine_zariski_first f hk hq T).of_iso ?_)
  exact ((CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0} f).functor ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{0} k) 1).mapIso (asIso T.zariskiToEtale).symm

/-! ### Failure of quasi-coherence -/

section Quasicoherence

variable (Y : SmSch)

/-- The structure presheaf of rings on the affine étale charts of `X`. -/
@[expose] def structureRings : (Y.obj.AffineEtale)ᵒᵖ ⥤ CommRingCat.{0} :=
  Descent.chartRings Y ⋙ smoothRings.ι

/-- Paper: Complete Corollary I.2.3.4.2, p. 67. The cohomology sheaf in degree `n` of the étale
hypersheaf associated to a diagram of complexes: the sheaf associated to the presheaf of
cohomology. -/
@[expose] def cohomologySheaf (F : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx) (n : ℤ) :
    Sheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} Habiro) :=
  (presheafToSheaf _ _).obj (homologyPresheaf F n)

/-- The cohomology sheaf of the diagram `F` is the cohomology sheaf of any model of its étale
hypersheafification. -/
theorem cohomologySheaf_iso {F : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx}
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) F) (n : ℤ) :
    Nonempty (cohomologySheaf Y F n ≅ cohomologySheaf Y M.val n) := by
  have h := ((Scheme.AffineEtale.topology Y.obj).W_iff (A := ModuleCat.{0} Habiro) _).mp
    (M.isLocal n)
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- A sheaf of `ℋ`-modules on the affine étale charts of `X` is the underlying sheaf of abelian groups
of an `𝒪_X`-module. -/
@[expose] def AdmitsModule
    (G : Sheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} Habiro)) : Prop :=
  ∃ M : PresheafOfModulesOfCommRing.{0} (structureRings Y),
    Nonempty (M.presheaf ≅ G.obj ⋙ forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0})

/-- Paper: Complete Corollary I.2.3.4.2, p. 67. A sheaf of `ℋ`-modules on the affine étale charts of `X`
is the underlying sheaf of abelian groups of a quasi-coherent `𝒪_X`-module. On affine charts
quasi-coherence says that the restriction maps become isomorphisms after base change. -/
@[expose] def AdmitsQuasicoherent
    (G : Sheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} Habiro)) : Prop :=
  ∃ M : PresheafOfModulesOfCommRing.{0} (structureRings Y), Site.Cartesian (structureRings Y) M ∧
    Nonempty (M.presheaf ≅ G.obj ⋙ forget₂ (ModuleCat.{0} Habiro) AddCommGrpCat.{0})

variable {Y} in
theorem AdmitsQuasicoherent.admitsModule
    {G : Sheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} Habiro)}
    (hG : AdmitsQuasicoherent Y G) : AdmitsModule Y G :=
  let ⟨M, _, e⟩ := hG
  ⟨M, e⟩

end Quasicoherence

section ModuleWitness

/-- Elementwise gluing of modules also applies to the large category of affine étale charts. -/
private theorem rel343_26_module_sheaf_of_elements
    {C : Type*} [Category* C] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ ModuleCat.{0} Habiro)
    (h : Presieve.IsSheaf J (P ⋙ forget (ModuleCat.{0} Habiro))) : Presheaf.IsSheaf J P := by
  intro E X R hR s hs
  have H := h R hR
  let x (e : E) : Presieve.FamilyOfElements (P ⋙ forget (ModuleCat.{0} Habiro)) R.arrows :=
    fun _ f hf => ModuleCat.Hom.hom (s f hf) e
  have hx (e : E) : (x e).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro U V f g hf
    exact ConcreteCategory.congr_hom (hs.to_sieveCompatible f g hf) e
  let a (e : E) : P.obj (op X) := H.amalgamate (x e) (hx e)
  have ha {U : C} (f : U ⟶ X) (hf : R f) (e : E) :
      (P.map f.op).hom (a e) = (s f hf : E ⟶ P.obj _).hom e :=
    H.valid_glue (hx e) f hf
  let l : E →ₗ[Habiro] P.obj (op X) :=
    { toFun := a
      map_add' := fun y z => H.isSeparatedFor.ext fun _ f hf => by
        change (P.map f.op).hom (a (y + z)) = (P.map f.op).hom (a y + a z)
        simp only [map_add, ha f hf]
      map_smul' := fun r y => H.isSeparatedFor.ext fun _ f hf => by
        change (P.map f.op).hom (a (r • y)) = (P.map f.op).hom (r • a y)
        simp only [map_smul, ha f hf] }
  refine ⟨ModuleCat.ofHom l, fun _ f hf => ModuleCat.hom_ext (LinearMap.ext (ha f hf)), ?_⟩
  intro b hb
  exact ModuleCat.hom_ext (LinearMap.ext fun e => H.isSeparatedFor.ext fun _ f hf =>
    (ConcreteCategory.congr_hom (hb f hf) e).trans (ha f hf e).symm)

end ModuleWitness

/-- Paper: Complete Corollary I.2.3.4.2, p. 67. Non-vacuity of `AdmitsQuasicoherent`: on `Spec ℤ[1/2]`
there is a nonzero sheaf of `ℋ`-modules which is the underlying sheaf of a quasi-coherent
`𝒪_X`-module (for example the structure sheaf, with `ℋ` acting through `q = 1`). -/
theorem module_witness :
    ∃ G : Sheaf (Scheme.AffineEtale.topology halfLine.obj) (ModuleCat.{0} Habiro),
      AdmitsQuasicoherent halfLine G ∧ ¬ IsZero G := by
  let J := Scheme.AffineEtale.topology halfLine.obj
  let A := structureRings halfLine
  let M := PresheafOfModulesOfCommRing.unit A
  let F := forget₂ (ModuleCat ℤ) AddCommGrpCat.{0}
  let U := forget₂ (ModuleCat Habiro) AddCommGrpCat.{0}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have he : ev (a 1) = 0 := by
    rw [show a 1 = a 0 * (1 - Polynomial.X ^ (0 + 1)) from a_succ 0, map_mul, map_sub,
      map_one, map_pow, pow_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self, mul_zero]
  let P := M.presheaf ⋙ F.asEquivalence.inverse ⋙ ModuleCat.restrictScalars (habiroPoint ev 1 he)
  let e : P ⋙ U ≅ M.presheaf := Functor.isoWhiskerLeft M.presheaf F.asEquivalence.counitIso
  have hM : Presieve.IsSheaf J (M.presheaf ⋙ forget AddCommGrpCat) :=
    Foundations.ChartSite.affineEtaleRings_isSheaf halfLine.obj
  have hP : Presheaf.IsSheaf J P :=
    rel343_26_module_sheaf_of_elements J P
      (Presieve.isSheaf_iso J (Functor.isoWhiskerRight e.symm (forget AddCommGrpCat)) hM)
  let G : Sheaf J (ModuleCat Habiro) := ⟨P, hP⟩
  refine ⟨G, ⟨M, (Site.unit_cartesian A).1, ⟨e.symm⟩⟩, ?_⟩
  intro hG
  let W : halfLine.obj.AffineEtale :=
    Foundations.ChartSite.AffineEtale.whole (CommRingCat.of (Localization.Away (2 : ℤ)))
  let E := sheafToPresheaf J (ModuleCat Habiro) ⋙
    (evaluation _ (ModuleCat Habiro)).obj (op W) ⋙ U
  have hz := (E.map_isZero hG).of_iso (e.app (op W)).symm
  have h₁ : (1 : Localization.Away (2 : ℤ)) = 0 :=
    ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).mp hz) (1 : Localization.Away (2 : ℤ))
  have : IsDomain (Localization.Away (2 : ℤ)) := Localization.Away.isDomain (by norm_num)
  exact one_ne_zero h₁

section AffineBound

/-- Completion of the nonnegative alternating complex is supported in degrees at least `-1`. -/
private theorem rel343_26_habiro_bounded (A : SmoothZ) :
    (habiroCohomologyComplex.obj A).IsStrictlyGE (-1 : ℤ) :=
  cyclotomicCompletionComplex_isStrictlyGE
    ((totalComplex habiroData A).extend ComplexShape.embeddingUpNat) 0

end AffineBound

/-- Paper: Complete Theorem I.2.3.2.1 and Proposition I.2.3.4.1, pp. 64, 67. Non-vacuity of the
connected-open descent data: the whole half-line `Spec ℤ[1/2]` is a nonempty connected affine open
(`U = ⊤`), and carries a `ThreeValues` structure and a model of the Zariski hypersheafification on
the connected opens. -/
theorem connected_witness :
    ∃ (U : ConnOpens halfLine) (_ : ThreeValues halfLine)
      (_ : HyperModel (connZariski halfLine) (connRule halfLine)), U.1 = ⊤ := by
  let U := rel343_26_topConnectedOpen
  obtain ⟨T⟩ := exists_threeValues halfLine
  obtain ⟨M⟩ := exists_hyperModel (connZariski halfLine) (connRule halfLine) ⟨-1, fun n hn V => by
    let A := (Descent.chartRings halfLine).obj
      ((openChart halfLine).op.obj ((connIncl halfLine).op.obj V))
    have := rel343_26_habiro_bounded A
    exact CochainComplex.isZero_of_isStrictlyGE (habiroCohomologyComplex.obj A) (-1) n hn⟩
  exact ⟨U, T, M, rfl⟩

section HalfLineModules

open HomologicalComplex CochainComplex.DerivedExtensionScalars CategoryTheory.Pretriangulated

local notation "R₂" => CommRingCat.of (Localization.Away (2 : ℤ))
local notation "Charts" => halfLine.obj.AffineEtale
local notation "J" => Scheme.AffineEtale.topology halfLine.obj
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Sh" => Sheaf J ModH
local notation "upZ" => ComplexShape.up ℤ

private theorem rel343_26_two_unit (U : Chartsᵒᵖ) :
    IsUnit (2 : (structureRings halfLine).obj U) := by
  have h : IsUnit ((2 : ℤ) : R₂) := by
    simpa only [map_ofNat, Int.cast_ofNat] using
      (IsLocalization.Away.algebraMap_isUnit (2 : ℤ) :
        IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2))
  let g := (Spec.preimage U.unop.hom : R₂ ⟶ U.unop.left.unop).hom
  change IsUnit (2 : U.unop.left.unop)
  simpa only [Int.cast_ofNat, map_ofNat] using h.map g

private theorem rel343_26_two_congr {A : Type*} [Category* A] [Preadditive A]
    {X Y : A} (e : X ≅ Y) (h : IsIso ((2 : ℕ) • 𝟙 X)) : IsIso ((2 : ℕ) • 𝟙 Y) := by
  rw [← isIso_comp_left_iff e.hom, Preadditive.comp_nsmul, Category.comp_id,
    ← Category.id_comp e.hom, ← Preadditive.nsmul_comp, isIso_comp_right_iff]
  exact h

private theorem rel343_26_two_of_admits (G : Sh) (hG : AdmitsModule halfLine G) :
    IsIso ((2 : ℕ) • 𝟙 G) := by
  obtain ⟨M, ⟨e⟩⟩ := hG
  let U := sheafToPresheaf J ModH
  have hU : IsIso (U.map ((2 : ℕ) • 𝟙 G)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, NatTrans.isIso_iff_isIso_app]
    intro V
    rw [NatTrans.app_nsmul, NatTrans.id_app]
    let F := forget₂ ModH AddCommGrpCat
    have hF : IsIso (F.map ((2 : ℕ) • 𝟙 ((U.obj G).obj V))) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      apply rel343_26_two_congr (e.app V)
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective (fun x : M.obj V => (2 : ℕ) • x)
      convert (rel343_26_two_unit V).smul_bijective (β := M.obj V) using 1
      ext x
      exact (Nat.cast_smul_eq_nsmul _ 2 x).symm
    exact isIso_of_reflects_iso _ F
  exact isIso_of_reflects_iso _ U

private def rel343_26_sheafComplex {F : Chartsᵒᵖ ⥤ Cx} (M : HyperModel J F) :
    CochainComplex Sh ℤ where
  X n := ⟨termPresheaf M.val n, M.isSheaf n⟩
  d i j := ⟨Functor.whiskerLeft M.val (dNatTrans _ _ i j)⟩
  shape i j hij := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (M.val.obj U).shape i j hij
  d_comp_d' i j k _ _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (M.val.obj U).d_comp_d i j k

/-- Exact sheafification computes the homology of the complex of sheaves. -/
private def rel343_26_homologyIso {F : Chartsᵒᵖ ⥤ Cx}
    (M : HyperModel J F) (n : ℤ) :
    (rel343_26_sheafComplex M).homology n ≅ cohomologySheaf halfLine M.val n := by
  let K := rel343_26_sheafComplex M
  let U := sheafToPresheaf J ModH
  let A := presheafToSheaf J ModH
  let L := (U.mapHomologicalComplex upZ).obj K
  have e₀ : L.homology n ≅ homologyPresheaf M.val n :=
    NatIso.ofComponents (fun V => ((L.sc n).mapHomologyIso ((evaluation _ ModH).obj V)).symm)
      (fun {V W} f => by
        have h := NatTrans.app_homology ((evaluation _ ModH).map f) (L.sc n)
        refine (congrArg (· ≫ _) h).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  let e₁ : (A.mapHomologicalComplex upZ).obj L ≅ K :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ A)) upZ).symm.app K ≪≫
      (NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction J ModH).counit) upZ).app K ≪≫
      (Functor.mapHomologicalComplexIdIso Sh upZ).app K
  exact (homologyFunctor _ upZ n).mapIso e₁.symm ≪≫ (L.sc n).mapHomologyIso A ≪≫ A.mapIso e₀

/-- A quasi-isomorphism on the bounded-below injective model remains one on sections. -/
private theorem rel343_26_two_on_sections {F : Chartsᵒᵖ ⥤ Cx}
    (M : HyperModel J F) (h : ∀ n, AdmitsModule halfLine (cohomologySheaf halfLine F n)) :
    IsIso ((2 : ℕ) • 𝟙 M.sections) := by
  let K := rel343_26_sheafComplex M
  obtain ⟨b, hb⟩ := M.bounded
  have : K.IsStrictlyGE b := by
    apply (CochainComplex.isStrictlyGE_iff K b).mpr
    intro n hn
    have hz : IsZero ((sheafToPresheaf J ModH).obj (K.X n)) :=
      Functor.isZero _ (fun U => hb n hn U)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (sheafToPresheaf J ModH).map_injective
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hz
  have (n : ℤ) : Injective (K.X n) := M.injective n
  have := CochainComplex.isKInjective_of_injective K b
  let s : K ⟶ K := (2 : ℕ) • 𝟙 K
  have hs : QuasiIso s := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso ((homologyFunctor _ upZ n).map s)
    rw [show s = (2 : ℕ) • 𝟙 K by rfl, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    obtain ⟨e⟩ := cohomologySheaf_iso halfLine M n
    exact rel343_26_two_congr (e ≪≫ (rel343_26_homologyIso M n).symm)
      (rel343_26_two_of_admits _ (h n))
  let W := op rel343_26_baseChart
  let E := sheafToPresheaf J ModH ⋙ (evaluation _ ModH).obj W
  have he := E.homotopyEquivalences_mapHomologicalComplex_map s
    ((CochainComplex.IsKInjective.quasiIso_iff s).mp hs)
  have hv : QuasiIso ((2 : ℕ) • 𝟙 (M.val.obj W)) := by
    obtain ⟨e, he⟩ := he
    have hq := e.quasiIso_hom
    rw [he] at hq
    rw [show s = (2 : ℕ) • 𝟙 K by rfl, Functor.map_nsmul, CategoryTheory.Functor.map_id] at hq
    exact hq
  have him : IsIso ((2 : ℕ) • 𝟙 (DerivedCategory.Q.obj (M.val.obj W))) := by
    rw [← DerivedCategory.Q.map_id, ← Functor.map_nsmul, DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact hv
  let e := (limit.isLimit M.val).conePointUniqueUpToIso (limitOfDiagramInitial rel343_26_baseChartIsTerminal.op M.val)
  exact rel343_26_two_congr (DerivedCategory.Q.mapIso e.symm) him

private theorem rel343_26_char_two {k : Type} [Field k] (hk : Nat.card k = 16) :
    (2 : k) = 0 := by
  have : Finite k := (Nat.card_pos_iff.mp (hk ▸ (by decide : 0 < 16))).2
  let := Fintype.ofFinite k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra h
  have hu : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr h
  exact (not_isUnit_prime_of_dvd_card (R := k) (p := 2)
    (by rw [← Nat.card_eq_fintype_card, hk]; decide)) hu

private theorem rel343_26_baseChange_zero {k : Type} [Field k] (f : Habiro →+* k)
    (hk : (2 : k) = 0) {K : D} (h : IsIso ((2 : ℕ) • 𝟙 K)) :
    IsZero (derivedBaseChange f K) := by
  let E := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  have hi : IsIso (E.map ((2 : ℕ) • 𝟙 K)) := E.map_isIso _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat,
    hk, zero_smul] at hi
  exact (IsZero.iff_id_eq_zero _).mpr (isIsoZeroSelfEquiv _ hi)

end HalfLineModules

/-- Paper: Complete Corollary I.2.3.4.2 (proof), p. 68. For `X = Spec(ℤ[1/2])` the cohomology sheaves of
`𝒞_{ℋ,X}` cannot all carry a structure of `𝒪_X`-module, since multiplication by `2` is
invertible on every `𝒪_X`-module. -/
theorem halfLine_not_modules :
    ¬ ∀ n : ℤ, AdmitsModule halfLine (cohomologySheaf halfLine (chartRule halfLine) n) := by
  intro h
  obtain ⟨T⟩ := exists_threeValues halfLine
  obtain ⟨k, _, f, hk, hq⟩ := exists_point_sixteen
  exact halfLine_etale_first f hk hq T ((DerivedCategory.homologyFunctor _ 1).map_isZero
    (rel343_26_baseChange_zero f (rel343_26_char_two hk) (rel343_26_two_on_sections T.et h)))

section HalfLineReduction

open HomologicalComplex CochainComplex.DerivedExtensionScalars CategoryTheory.Pretriangulated
open scoped ChangeOfRings TensorProduct

private theorem rel343_26_point_a_eq_zero {k : Type} [Field k] (f : Habiro →+* k)
    (hq : orderOf (f (ι Polynomial.X)) = 15) {r : ℕ} (hr : 15 ≤ r) :
    f (ι (a r)) = 0 := by
  let g := f.comp (algebraMap S Habiro)
  have hq₀ : g Polynomial.X ^ (14 + 1) = 1 := by
    have hp := pow_orderOf_eq_one (f (ι Polynomial.X))
    rw [hq] at hp
    exact hp
  change g (a r) = 0
  rw [a, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by rw [map_sub, map_one, map_pow, hq₀, sub_self])

private theorem rel343_26_reduced_chart_bounded (c : Habiro) :
    ∃ m : ℤ, ∀ n < m, ∀ U, IsZero
      (((chartRule halfLine ⋙ scalarConeFunctor c).obj U).X n) := by
  refine ⟨-2, fun n hn U => ?_⟩
  let A := (Descent.chartRings halfLine).obj U
  let K := (chartRule halfLine).obj U
  have hK : K.IsStrictlyGE (-1 : ℤ) := rel343_26_habiro_bounded A
  exact ((biprod_isZero_iff _ _).mpr
    ⟨K.isZero_of_isStrictlyGE (-1) (n + 1) (by omega),
     K.isZero_of_isStrictlyGE (-1) n (by omega)⟩).of_iso
    (homotopyCofiber.XIsoBiprod (c • 𝟙 K) n (n + 1) rfl)

private theorem rel343_26_extend_smul_zero {k : Type} [Field k] (f : Habiro →+* k)
    {c : Habiro} (hc : f c = 0) (M : ModuleCat.{0} Habiro) :
    (ModuleCat.extendScalars f).map (c • 𝟙 M) = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let _ : Module Habiro k := Module.compHom k f
  change (ModuleCat.extendScalars f).map (c • 𝟙 M) ((1 : k) ⊗ₜ[Habiro,f] x) = 0
  calc
    _ = ((1 : k) ⊗ₜ[Habiro,f] (c • x) : (ModuleCat.extendScalars f).obj M) :=
      ModuleCat.ExtendScalars.map_tmul f (c • 𝟙 M) 1 x
    _ = 0 := by
      change (1 : k) ⊗ₜ[Habiro] (c • x) = 0
      rw [← TensorProduct.smul_tmul]
      have h : c • (1 : k) = 0 := by
        change f c * 1 = 0
        rw [hc, zero_mul]
      rw [h, TensorProduct.zero_tmul]

private theorem rel343_26_derived_smul_zero {k : Type} [Field k] (f : Habiro →+* k)
    {c : Habiro} (hc : f c = 0) (K : Cx) :
    (derivedExtensionScalarsGeneral.{0,0,0} f).functor.map
      (DerivedCategory.Q.map (c • 𝟙 K)) = 0 := by
  let E := derivedExtensionScalarsGeneral.{0,0,0} f
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  have hi := E.comparison_isIso_of_kFlat P hP
  have hz : (extensionOfScalarsComplexGeneral.{0,0,0} f).map (c • 𝟙 P) = 0 := by
    have h : ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (c • 𝟙 P) = 0 := by
      ext n : 1
      exact rel343_26_extend_smul_zero f hc (P.X n)
    change DerivedCategory.Q.map (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (c • 𝟙 P)) = 0
    rw [h, Functor.map_zero]
  have hP₀ : E.functor.map (DerivedCategory.Q.map (c • 𝟙 P)) = 0 := by
    apply (cancel_mono (E.comparison.app P)).mp
    have hn := E.comparison.naturality (c • 𝟙 P)
    rw [Functor.comp_map, hz, comp_zero] at hn
    simpa only [zero_comp] using hn
  apply (cancel_epi (E.functor.map (DerivedCategory.Q.map p))).mp
  rw [← E.functor.map_comp, ← DerivedCategory.Q.map_comp, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp p, ← Linear.smul_comp, DerivedCategory.Q.map_comp, E.functor.map_comp,
    hP₀, zero_comp, comp_zero]

/-- After base change kills the scalar, vanishing of its cone forces vanishing of the complex. -/
private theorem rel343_26_baseChange_zero_of_cone {k : Type} [Field k] (f : Habiro →+* k)
    {c : Habiro} (hc : f c = 0) (K : Cx)
    (h : IsZero (derivedBaseChange f (DerivedCategory.Q.obj (scalarCone c K)))) :
    IsZero (derivedBaseChange f (DerivedCategory.Q.obj K)) := by
  let E := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let T := E.mapTriangle.obj (DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle (c • 𝟙 K)))
  have hT : T ∈ distinguishedTriangles :=
    E.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)
  exact (T.isZero₂_iff hT).mpr
    ⟨rel343_26_derived_smul_zero f hc K, h.eq_of_tgt _ _⟩

end HalfLineReduction

/-- Paper: Complete Corollary I.2.3.4.2 (proof), p. 68. The same after derived reduction modulo `a_r`,
for every `r ≥ 15`. -/
theorem halfLine_reduction_not_modules (r : ℕ) (hr : 15 ≤ r) :
    ¬ ∀ n : ℤ, AdmitsModule halfLine (cohomologySheaf halfLine
      (chartRule halfLine ⋙ scalarConeFunctor (ι (a r))) n) := by
  intro h
  obtain ⟨T⟩ := exists_threeValues halfLine
  obtain ⟨k, _, f, hk, hq⟩ := exists_point_sixteen
  let c := ι (a r)
  obtain ⟨N⟩ := exists_hyperModel (Scheme.AffineEtale.topology halfLine.obj)
    (chartRule halfLine ⋙ scalarConeFunctor c) (rel343_26_reduced_chart_bounded c)
  obtain ⟨e⟩ := sections_cones [c] T.et N
  have hz := rel343_26_baseChange_zero f (rel343_26_char_two hk) (rel343_26_two_on_sections N h)
  let E := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).functor
  have hc := rel343_26_point_a_eq_zero f hq hr
  have hT := rel343_26_baseChange_zero_of_cone f hc (limit T.et.val)
    (hz.of_iso (E.mapIso e.symm))
  exact halfLine_etale_first f hk hq T ((DerivedCategory.homologyFunctor _ 1).map_isZero hT)

/-- Paper: Complete Corollary I.2.3.4.2, p. 67. For `X = Spec(ℤ[1/2])` the cohomology sheaves of
`𝒞_{ℋ,X}` on the small étale site cannot all be quasi-coherent `𝒪_X`-modules. -/
theorem halfLine_not_quasicoherent :
    ¬ ∀ n : ℤ, AdmitsQuasicoherent halfLine (cohomologySheaf halfLine (chartRule halfLine) n) :=
  fun H => halfLine_not_modules fun n => (H n).admitsModule

/-- Paper: Complete Corollary I.2.3.4.2, p. 68, equation (I.2.3.4.3). For `X = Spec(ℤ[1/2])` and every
`r ≥ 15` the cohomology sheaves of `𝒞_{ℋ,X} ⊗ᴸ_ℋ ℋ/(a_r)` cannot all be quasi-coherent
`𝒪_X`-modules. The derived reduction is represented by the cone of multiplication by the regular
element `a_r`, see `scalarCone_iso_derivedReduction`. -/
theorem halfLine_reduction_not_quasicoherent (r : ℕ) (hr : 15 ≤ r) :
    ¬ ∀ n : ℤ, AdmitsQuasicoherent halfLine (cohomologySheaf halfLine
      (chartRule halfLine ⋙ scalarConeFunctor (ι (a r))) n) :=
  fun H => halfLine_reduction_not_modules r hr fun n => (H n).admitsModule

end Masullo.Complete.Globalisation
