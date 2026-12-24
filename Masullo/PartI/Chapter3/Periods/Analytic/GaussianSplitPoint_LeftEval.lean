module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HabiroChainEval
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HorizontalCocycle
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Imports

/-!
# Degree zero of the Gaussian comparison through the singleton cover

Paper: Complete Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–104.

Represent constants by maps from the Habiro unit. Under completed scalar
extension their classes come from integral W-cohomology. On the singleton
cover, derived evaluation is an equivalence. Naturality therefore compares
the Roos base change to projecting before base change by one scalar on all
these representatives.

`gaussian_left_eval_singletonChain_of_affine` collects the calculations.
Its remaining inputs are the formula for `qIso`, the normalization at W[0],
and the two affine evaluations with a common scalar.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu CoherentChange PeriodLabels
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Der(" R ")" => (DerivedCategory (ModuleCat R) : Type 1)
local notation "H₀(" R ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 1) 0
local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "D₂" => PowerSeries B₂
local notation "L₂" => LaurentSeries B₂
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "site" => DerivedCategory.Plus.ι.obj
  (completedSiteCohomology (smoothScheme gaussian.hom gs))

section Generation

/-- The standard class of one in the degree-zero cohomology of the unit. -/
@[expose] def singleUnitGenerator (A : Type) [CommRing A] :
    (H₀(A)).obj (unitSingle A) :=
  ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} A) 0).inv.app
    (ModuleCat.of A A)).hom (1 : A)

private theorem leftEval_generate (A : Type) [CommRing A] (K : Der(A)) :
    Function.Bijective (fun φ : unitSingle A ⟶ K =>
      ((H₀(A)).map φ).hom (singleUnitGenerator A)) := by
  let e := DerivedCategory.homologyFromSingleAddEquiv (ModuleCat.of A A) K 0
  constructor
  · intro f g h
    apply e.injective
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring h
  · intro y
    obtain ⟨φ, hφ⟩ := e.surjective (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ y))
    exact ⟨φ, (ConcreteCategory.congr_hom hφ (1 : A)).trans (one_smul A y)⟩

end Generation

local notation "habiroGenerator" => singleUnitGenerator Habiro

section Representatives

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The representing map of a Gaussian
constant, before extension of scalars or localization. -/
def gaussianConstantMap (x : GaussA) : unitSingle Habiro ⟶ site :=
  (leftEval_generate Habiro site).surjective (gaussianSections.symm (PowerSeries.C x)) |>.choose

/-- The representing map gives the actual section used to define the localized class. -/
theorem gaussianConstantMap_apply (x : GaussA) :
    ((H₀(Habiro)).map (gaussianConstantMap x)).hom habiroGenerator =
      gaussianSections.symm (PowerSeries.C x) :=
  ((leftEval_generate Habiro site).surjective (gaussianSections.symm (PowerSeries.C x))).choose_spec

end Representatives

section ExactFunctor

open Stacks.DerivedCategoryComparisons

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    (F G : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem leftEval_homology :
    F.mapDerivedCategoryHomologyIso 0 = Stacks.DerivedFunctor.derivedHomologyIso F 0 := by
  refine Iso.ext (Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun P => ?_)
  rw [Functor.mapDerivedCategoryHomologyIso_hom_app_Q,
    Stacks.DerivedFunctor.derivedHomologyIso_hom_app_Q,
    Stacks.DerivedFunctor.complexHomologyIso_hom_app]
  rfl

private theorem leftEval_compareH (e : F ≅ G) :
    Functor.whiskerRight (mapDerivedCategoryIsoOfNatIso F G e).hom
        (DerivedCategory.homologyFunctor C₂ 0) ≫ (G.mapDerivedCategoryHomologyIso 0).hom =
      (F.mapDerivedCategoryHomologyIso 0).hom ≫
        Functor.whiskerLeft (DerivedCategory.homologyFunctor C₁ 0) e.hom := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
  intro P
  let l := (NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P
  let H := DerivedCategory.homologyFunctor C₂ 0
  let u := DerivedCategory.homologyFunctorFactors C₂ 0
  have hu : H.map (DerivedCategory.Q.map l) ≫ u.hom.app _ =
      u.hom.app _ ≫ HomologicalComplex.homologyMap l 0 := u.hom.naturality l
  have he : HomologicalComplex.homologyMap l 0 ≫
      (G.mapHomologicalComplexHomologyIso (.up ℤ) 0).hom.app P =
      (F.mapHomologicalComplexHomologyIso (.up ℤ) 0).hom.app P ≫
        e.hom.app (P.homology 0) := by
    have h : HomologicalComplex.homologyMap l 0 =
        ((P.sc 0).mapHomologyIso F).hom ≫ e.hom.app (P.homology 0) ≫
          ((P.sc 0).mapHomologyIso G).inv :=
      ShortComplex.homologyMap_mapNatTrans (P.sc 0) e.hom
    rw [h]
    change (_ ≫ _ ≫ ((P.sc 0).mapHomologyIso G).inv) ≫
      ((P.sc 0).mapHomologyIso G).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [mapDerivedCategoryIsoOfNatIso_hom_app_Q, Functor.mapDerivedCategoryHomologyIso_hom_app_Q,
    Functor.mapDerivedCategoryHomologyIso_hom_app_Q]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (H.map (G.mapDerivedCategoryFactors.inv.app P)), ← H.map_comp,
    Iso.inv_hom_id_app, H.map_id, Category.id_comp, reassoc_of% hu, reassoc_of% he]
  erw [← e.hom.naturality ((DerivedCategory.homologyFunctorFactors C₁ 0).inv.app P)]
  rfl

end ExactFunctor

section ExtensionUnits

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
local notation "R(" f ")" => ModuleCat.restrictScalars f
local notation "E(" f ")" => totalDerivedExtensionScalars f

/-- The cohomology class of the derived scalar extension unit. -/
@[expose] def extensionUnitClass (f : A →+* B) :
    H₀(A) ⟶ (E(f)).functor ⋙ H₀(B) ⋙ R(f) :=
  Functor.whiskerRight (E(f)).adjunction.unit (H₀(A)) ≫
    Functor.whiskerLeft (E(f)).functor ((R(f)).mapDerivedCategoryHomologyIso 0).hom

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

private theorem leftEval_restriction (f : A →+* B) (g : B →+* C) :
    (derivedRestrictScalarsCompIso.{0,0} f g).hom =
      (Functor.mapDerivedCategoryCompIsoOfCompIso
        (ModuleCat.restrictScalarsComp.{0,0,0,0} f g).symm).hom := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{0} C) (ComplexShape.up ℤ))
  intro K
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q]
  simp only [derivedRestrictScalarsCompIso, Iso.trans_hom, NatTrans.comp_app,
    Localization.liftNatIso_hom, Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

private theorem leftEval_restrictionH (f : A →+* B) (g : B →+* C) (K : Der(C)) :
    (H₀(A)).map ((derivedRestrictScalarsCompIso f g).hom.app K) ≫
        ((R(g.comp f)).mapDerivedCategoryHomologyIso 0).hom.app K =
      ((R(f)).mapDerivedCategoryHomologyIso 0).hom.app ((R(g)).mapDerivedCategory.obj K) ≫
        (R(f)).map (((R(g)).mapDerivedCategoryHomologyIso 0).hom.app K) ≫
        (ModuleCat.restrictScalarsComp f g).inv.app ((H₀(C)).obj K) := by
  let F := R(g)
  let G := R(f)
  let H := R(g.comp f)
  let e : F ⋙ G ≅ H := (ModuleCat.restrictScalarsComp f g).symm
  rw [leftEval_restriction]
  let s := (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).inv
  let t := (Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso (F ⋙ G) H e).hom
  have hs : s = (Stacks.DerivedFunctor.mapDerivedCategoryCompIso F G).hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} C) (.up ℤ))
    intro P
    unfold s
    rw [Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
      Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Q]
  have hcomp := (Stacks.DerivedFunctor.derivedHomologyIso_comp_hom_app F G 0 K).symm
  rw [← hs, ← leftEval_homology, ← leftEval_homology, ← leftEval_homology] at hcomp
  have ht := NatTrans.congr_app (leftEval_compareH (F ⋙ G) H e) K
  refine (congrArg (· ≫ (H.mapDerivedCategoryHomologyIso 0).hom.app K)
    ((H₀(A)).map_comp (s.app K) (t.app K))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg ((H₀(A)).map (s.app K) ≫ ·) ht).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app ((H₀(C)).obj K)) hcomp).trans
      (Category.assoc _ _ _))))

private theorem leftEval_extension (f : A →+* B) (g : B →+* C) (K : Der(A)) :
    (E(g.comp f)).adjunction.unit.app K ≫ (R(g.comp f)).mapDerivedCategory.map
      (((E(f)).compIso (E(g)) (E(g.comp f))).inv.app K) =
    (E(f)).adjunction.unit.app K ≫ (R(f)).mapDerivedCategory.map
      ((E(g)).adjunction.unit.app ((E(f)).functor.obj K)) ≫
    (derivedRestrictScalarsCompIso f g).hom.app ((E(g)).functor.obj ((E(f)).functor.obj K)) := by
  let M := (E(f)).functor.obj K
  let N := (E(g)).functor.obj M
  have h := (E(f)).compIso_homEquiv_symm (E(g)) (E(g.comp f))
    (K := K) (M := M) (N := N) ((E(f)).adjunction.unit.app K) ((E(g)).adjunction.unit.app M)
  rw [(E(f)).adjunction.homEquiv_symm_unit K, (E(g)).adjunction.homEquiv_symm_unit M, (E(g)).functor.map_id,
    Category.comp_id] at h
  exact ((E(g.comp f)).adjunction.homEquiv K N).eq_symm_apply.mp
    (h.trans (Category.comp_id _)).symm

private theorem leftEval_extensionH (f : A →+* B) (g : B →+* C)
    (K : Der(A)) (y : (H₀(A)).obj K) :
    ((H₀(C)).map (((E(f)).compIso (E(g)) (E(g.comp f))).inv.app K)).hom
        (((extensionUnitClass (g.comp f)).app K).hom y) =
      ((extensionUnitClass g).app ((E(f)).functor.obj K)).hom
        (((extensionUnitClass f).app K).hom y) := by
  let M := (E(f)).functor.obj K
  let N := (E(g)).functor.obj M
  let m := ((E(f)).compIso (E(g)) (E(g.comp f))).inv.app K
  let a := (E(f)).adjunction.unit.app K
  let b := (E(g)).adjunction.unit.app M
  let c := (E(g.comp f)).adjunction.unit.app K
  let u := (R(g.comp f)).mapDerivedCategoryHomologyIso 0
  let v := (R(f)).mapDerivedCategoryHomologyIso 0
  let w := (R(g)).mapDerivedCategoryHomologyIso 0
  let r := (ModuleCat.restrictScalarsComp f g).inv.app ((H₀(C)).obj N)
  have eq : (H₀(A)).map c ≫ u.hom.app _ ≫ (R(g.comp f)).map ((H₀(C)).map m) =
      (H₀(A)).map a ≫ v.hom.app M ≫ (R(f)).map ((H₀(B)).map b) ≫
        (R(f)).map (w.hom.app N) ≫ r := by
    have hu := u.hom.naturality m
    have hv := v.hom.naturality b
    dsimp only [Functor.comp_map] at hu hv
    rw [← hu, ← Category.assoc, ← Functor.map_comp, leftEval_extension,
      Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    erw [leftEval_restrictionH f g N, reassoc_of% hv]
  exact ConcreteCategory.congr_hom eq y

end ExtensionUnits

section Coefficients

local notation "R(" f ")" => ModuleCat.restrictScalars f
local notation "E(" f ")" => totalDerivedExtensionScalars f

/-- Apply the same completed coefficient unit as in the definition of the site over D. -/
@[expose] def habiroToDClass :
    H₀(Habiro) ⟶ extendCompleteD 2 ⋙ H₀(D₂) ⋙ R(habiroToD 2) :=
  Functor.whiskerRight (extendCompleteDUnit 2) (H₀(Habiro)) ≫
    Functor.whiskerLeft (extendCompleteD 2)
      (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso (R(habiroToD 2)) 0).hom

variable {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData 2 p)

local notation "T₃" => Localization.Away d.μ
local notation "loc" => algebraMap d.W T₃
local notation "u" => RingHom.comp loc d.dw

/-- The map on integral classes induced by the composite scalar unit, expressed
in the iterated extension of scalars. -/
@[expose] def periodScalarClass :
    H₀(D₂) ⟶ (extendDWFunctor d ⋙ d.invertMu) ⋙ H₀(T₃) ⋙ R(u) :=
  Functor.whiskerRight (E(u)).adjunction.unit (H₀(D₂)) ≫
    Functor.whiskerLeft (E(u)).functor ((R(u)).mapDerivedCategoryHomologyIso 0).hom ≫
    Functor.whiskerRight ((E(d.dw)).compIso (E(loc)) (E(u))).inv (H₀(T₃) ⋙ R(u))

/-- Integral class after scalar extension, completion, localization and change
of module universe. The source can be any Habiro complex. -/
@[expose] def periodLiftClass (K : Der(Habiro)) (y : (H₀(Habiro)).obj K) :
    (ProperBetaMaster.localized d 0).obj ((periodChangeD d).obj K) :=
  let M := (extendCompleteD 2).obj K
  let a := ((habiroToDClass).app K).hom y
  let b := ((periodScalarClass d).app M).hom a
  let c := ((H₀(T₃)).map (d.invertMu.map (completionUnit d (extendDW d M)))).hom b
  ((ProperBetaMaster.localizationH d 0).hom.app (completedDW d M)).hom (ULift.up c)

/-- The two completed extensions and the lift to large modules preserve
the description by a representing map. -/
theorem periodLiftClass_natural {K L : Der(Habiro)} (φ : K ⟶ L) (y : (H₀(Habiro)).obj K) :
    periodLiftClass d L (((H₀(Habiro)).map φ).hom y) =
      ((ProperBetaMaster.localized d 0).map ((periodChangeD d).map φ)).hom
        (periodLiftClass d K y) := by
  let F := d.invertMu ⋙ H₀(T₃)
  let m := (extendCompleteD 2).map φ
  let v := (extendDWFunctor d).map m
  let a := (habiroToDClass.app K).hom y
  let b := ((periodScalarClass d).app ((extendCompleteD 2).obj K)).hom a
  let z := (F.map (completionUnit d (extendDW d ((extendCompleteD 2).obj K)))).hom b
  let lift := (ProperBetaMaster.localizationH d 0).hom
  have ha := ConcreteCategory.congr_hom (habiroToDClass.naturality φ) y
  have hb := ConcreteCategory.congr_hom ((periodScalarClass d).naturality m) a
  have hc := ConcreteCategory.congr_hom
    (((F.map_comp v (completionUnit d _)).symm.trans
      (congrArg F.map (completionUnit_naturality d v))).trans (F.map_comp _ _)) b
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (lift.naturality ((completeW d).map v))
    (ULift.up z))
  refine congrArg (fun x => (lift.app _).hom (ULift.up x)) ?_
  refine Eq.trans ?_ hc
  refine congrArg (F.map (completionUnit d _)).hom ?_
  exact (congrArg ((periodScalarClass d).app _).hom ha).trans hb

local instance leftEvalLaurent : Algebra L₂ T₃ := d.toTp.toAlgebra

/-- The specified localization on a pure tensor, with the completion isomorphism
taken to be the identity as in the definition of the proper endpoint. -/
theorem completedLocalizedH_gaussian (y : cohomologyD gaussian.hom gs 0) :
    ((ProperBetaMaster.localizationH d 0).hom.app (completedDW d (siteD gaussian.hom gs))).hom
      (ULift.up ((completedLocalizedHOfIso d gaussian.hom gs gp 0 (Iso.refl _)).hom.hom
        ((1 : T₃) ⊗ₜ[L₂] toQY gaussian.hom gs 0 y))) =
      periodLiftClass d site y := by
  let := d.toCoefficients.toTp.toAlgebra
  let M := siteD gaussian.hom gs
  let L := d.invertMu ⋙ H₀(T₃)
  let lift := (ProperBetaMaster.localizationH d 0).hom.app (completedDW d M)
  have h := localizedH_one_tmul d.toCoefficients gaussian.hom gs 0 y
  have hunit : (siteDCompletionIso d gaussian.hom gs gp ≪≫ Iso.refl _).hom =
      completionUnit d (extendDW d M) := Category.comp_id _
  refine congrArg (fun x => lift.hom (ULift.up x)) ?_
  refine (congrArg (fun f => (L.map f).hom
    ((Masullo.Complete.BettiLattices.localizedH d.toCoefficients gaussian.hom gs 0).hom.hom
      ((1 : T₃) ⊗ₜ[L₂] toQY gaussian.hom gs 0 y))) hunit).trans ?_
  exact congrArg (L.map (completionUnit d (extendDW d M))).hom
    (h.trans (congrArg ((periodScalarClass d).app M).hom (siteDH_inv_apply gaussian.hom gs 0 y)))

end Coefficients

section Pasting

private theorem leftEval_push {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B C₁ : C} {X Y : D} (u : X ⟶ F.obj A)
    (f : A ⟶ B) (g : B ⟶ C₁) (r : F.obj C₁ ⟶ Y) :
    u ≫ F.map f ≫ F.map g ≫ r = u ≫ F.map (f ≫ g) ≫ r := by
  rw [F.map_comp, Category.assoc]

private theorem leftEval_paste {C : Type*} [Category* C]
    {X Y Z T V : C} (u : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ T)
    (ab : Y ⟶ T) (r : T ⟶ V) (h : a ≫ b = ab) :
    u ≫ a ≫ b ≫ r = u ≫ ab ≫ r := by
  rw [← Category.assoc a, h]

private theorem leftEval_restrict {C : Type*} [Category* C]
    {X Y Z : C} (f : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ Y)
    (g : X ⟶ Z) (h : f ≫ a = g) (hi : a ≫ b = 𝟙 Y) : g ≫ b = f := by
  rw [← h, Category.assoc, hi, Category.comp_id]

private theorem leftEval_post {C : Type*} [Category* C] {A B D E H I J : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ H) (e : H ⟶ I) (f : I ⟶ J) :
    a ≫ b ≫ c ≫ d ≫ e ≫ f = a ≫ (b ≫ c ≫ d ≫ e) ≫ f := by
  simp only [Category.assoc]

end Pasting

section Singleton

open Hab.TaylorNatural FiniteAffines Masullo.Foundations.ChartSite

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "A₀" => Gaussian.algebra
local notation "S₀" => smoothSpec.obj (op A₀)
local notation "U₀" => spectrumCover A₀
local notation "i₀" => spectrumTop A₀
local notation "A₁" => Functor.obj (FiniteAffines.rings S₀ U₀) i₀
local notation "ρ" => periodRestriction A₀ U₀ i₀

local instance leftEvalThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

local instance leftEvalPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)
local instance leftEvalW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "F" => periodChange (cyclo d)
local notation "T" => taylorOverPeriod (cyclo d)
local notation "Kg" => completedDW d (siteD gaussian.hom gs)
local notation "G" => ProperBetaMaster.localized d 0
local notation "Y₀" => Functor.obj (liftW d) (unitSingle d.W)
local notation "Hlim" => CoverDiagram.homotopyLimit (coverHabiro coverModel S₀ U₀)

/-- Localize a class of a small W-complex and lift it to the large universe. -/
@[expose] def localizedWClass (K : Der(d.W)) (y : (H₀(d.W)).obj K) :
    (G).obj ((liftW d).obj K) :=
  ((ProperBetaMaster.localizationH d 0).hom.app K).hom
    (ULift.up (((extensionUnitClass (algebraMap d.W T₃)).app K).hom y))

private theorem leftEval_localizedW {K L : Der(d.W)} (f : K ⟶ L) (y : (H₀(d.W)).obj K) :
    localizedWClass d L (((H₀(d.W)).map f).hom y) =
      ((G).map ((liftW d).map f)).hom (localizedWClass d K y) := by
  let u := extensionUnitClass (algebraMap d.W T₃)
  let l := (ProperBetaMaster.localizationH d 0).hom
  exact (congrArg (fun x => (l.app L).hom (ULift.up x))
    (ConcreteCategory.congr_hom (u.naturality f) y)).trans
      (ConcreteCategory.congr_hom (l.naturality f) (ULift.up ((u.app K).hom y)))

private theorem leftEval_integral (K : Der(Habiro)) (y : (H₀(Habiro)).obj K) :
    ∃ z : (H₀(d.W)).obj (completedDW d ((extendCompleteD 2).obj K)),
      periodLiftClass d K y = localizedWClass d _ z := by
  let M := (extendCompleteD 2).obj K
  let N := extendDW d M
  let h := completionUnit d N
  let r := (habiroToDClass.app K).hom y
  let s := ((extensionUnitClass d.dw).app M).hom r
  let loc := algebraMap d.W T₃
  let u := extensionUnitClass loc
  let l := (ProperBetaMaster.localizationH d 0).hom.app (completedDW d M)
  refine ⟨((H₀(d.W)).map h).hom s, congrArg (fun x => l.hom (ULift.up x)) ?_⟩
  exact (congrArg ((H₀(T₃)).map (d.invertMu.map h)).hom
    (leftEval_extensionH d.dw loc M r)).trans
      (ConcreteCategory.congr_hom (u.naturality h) s).symm

private theorem leftEval_factor {C : Type*} [Category* C] {X Y : C}
    (f : X ⟶ Y) (e : X ≅ Y) (u : X ⟶ X) (h : f ≫ e.inv = u) :
    f = u ≫ e.hom := by
  rw [← h, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The integral scalar on the Habiro unit follows from the compatibility of
localization with the single standard generator over W. -/
theorem periodLiftClass_generator
    (h : localizedWClass d (unitSingle d.W) (singleUnitGenerator d.W) =
      degZeroUnitClass d (𝟙 Y₀)) :
    ∃ a : d.W, periodLiftClass d (unitSingle Habiro) habiroGenerator =
      algebraMap d.W T₃ a • degZeroUnitClass d (periodUnitD d) := by
  let K := completedDW d ((extendCompleteD 2).obj (unitSingle Habiro))
  obtain ⟨z, hz⟩ := leftEval_integral d (unitSingle Habiro) habiroGenerator
  obtain ⟨φ, hφ⟩ := (leftEval_generate d.W K).surjective z
  let f := (liftW d).map φ
  obtain ⟨a, ha⟩ := liftW_endo_eq_smul d (f ≫ (periodUnitDIso d).inv)
  refine ⟨a, hz.trans ?_⟩
  refine (congrArg (localizedWClass d K) hφ.symm).trans ?_
  refine (leftEval_localizedW d φ (singleUnitGenerator d.W)).trans ?_
  refine (congrArg ((G).map f).hom h).trans ?_
  refine (degZeroUnitClass_comp d (𝟙 _) f).symm.trans ?_
  exact (congrArg (degZeroUnitClass d) ((Category.id_comp f).trans
    (leftEval_factor f (periodUnitDIso d) _ ha))).trans
      (degZeroUnitClass_smul d a (periodUnitD d))

/-- The map into the Habiro homotopy limit obtained from the constant section. -/
@[expose] def gaussianCoverMap (x : GaussA) : unitSingle Habiro ⟶ Hlim :=
  (gaussianConstantMap x ≫ DerivedCategory.Plus.ι.map
    (PairedSite.completedPullback gaussianSchemeIso.inv)) ≫
      (habiroDescent coverComparison coverModel S₀ U₀).hom

/-- Evaluation of the coherent comparison at the unique intersection of the
Gaussian singleton cover, before restriction back to the original algebra. -/
@[expose] def gaussianCoverEval : (F).obj Hlim ⟶ (T).obj A₁ :=
  (periodCover_iso_rlim_periodDiagramCoherent (cyclo d) S₀ U₀).hom ≫
    (coverDerivedLimitUniqueIso (cyclo d) A₀).hom.app (periodDiagramCoherent (cyclo d) S₀ U₀) ≫
    ((evaluation (U₀).intersections (ModuleCat.{1} d.W)).obj i₀).mapDerivedCategory.map
      (coherentHabiroToTaylorIso_taylorDiagram (cyclo d) S₀ U₀).hom ≫
    (taylorDiagramAt (cyclo d) (FiniteAffines.rings S₀ U₀) i₀).hom

/-- The whole comparison up to evaluation at the top intersection, on a constant. -/
@[expose] def gaussianTopMap (x : GaussA) : Y₀ ⟶ (T).obj A₁ :=
  periodUnitP d ≫ (F).map (gaussianCoverMap x) ≫ gaussianCoverEval d

section Roos

open RoosLimit DerivedCompletion Masullo.ADII.Scholze
open scoped NormedField Valued
open Masullo.Complete.CrystallineSite.TaylorGlobal

private theorem leftEval_evalEquiv (I : Type) [PartialOrder I] [Unique I] :
    ((evaluation I (ModuleCat.{0} Habiro)).obj default).mapDerivedCategory.IsEquivalence := by
  let E := (evaluation I (ModuleCat.{0} Habiro)).obj default
  let C : ModuleCat.{0} Habiro ⥤ (I ⥤ ModuleCat.{0} Habiro) := Functor.const I
  let η : 𝟭 (I ⥤ ModuleCat.{0} Habiro) ≅ E ⋙ C :=
    NatIso.ofComponents (fun K =>
      NatIso.ofComponents (fun i => K.mapIso (eqToIso (Subsingleton.elim i default))) (by
        intro i j f
        change K.map f ≫ K.map _ = K.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← K.map_comp]
        exact congrArg K.map (Subsingleton.elim _ _))) (by
          intro K L f
          ext i : 2
          exact (f.naturality (eqToHom (Subsingleton.elim i default))).symm)
  let e := CategoryTheory.Equivalence.mk E C η (Iso.refl _)
  have : E.IsEquivalence := e.isEquivalence_functor
  have : C.IsEquivalence := e.isEquivalence_inverse
  have : C.Additive := ⟨rfl⟩
  exact StacksDraft.DerivedRingIso.isEquivalence_mapDerivedCategory E C
    e.unitIso e.counitIso

private theorem leftEval_ratio {C D V : Type*} [Category* C] [Category* D] [Category* V]
    (R E : C ⥤ D) [E.IsEquivalence] (L : D ⥤ V) (e : R ≅ E) (β : R ⋙ L ≅ E ⋙ L)
    (A : D) :
    ∃ v : L.obj A ⟶ L.obj A, ∀ (K : C) (f : A ⟶ R.obj K),
      L.map f ≫ β.hom.app K = v ≫ L.map (f ≫ e.hom.app K) := by
  let τ : E ⋙ L ⟶ E ⋙ L := Functor.whiskerRight e.inv L ≫ β.hom
  let B := E.objPreimage A
  let i := E.objObjPreimageIso A
  refine ⟨L.map i.inv ≫ τ.app B ≫ L.map i.hom, fun K f => ?_⟩
  let g := f ≫ e.hom.app K
  have h : L.map (i.hom ≫ g) ≫ τ.app K = τ.app B ≫ L.map (i.hom ≫ g) := by
    obtain ⟨u, hu⟩ := E.map_surjective (i.hom ≫ g)
    rw [← hu]
    exact τ.naturality u
  have h' := congrArg (L.map i.inv ≫ ·) h
  rw [← Category.assoc, ← L.map_comp, Iso.inv_hom_id_assoc, L.map_comp i.hom] at h'
  refine Eq.trans ?_ (h'.trans (by simp only [Category.assoc, g]))
  change L.map f ≫ β.hom.app K = L.map (f ≫ e.hom.app K) ≫ L.map (e.inv.app K) ≫ β.hom.app K
  rw [← Category.assoc, ← L.map_comp, Category.assoc, e.hom_inv_id_app, Category.comp_id]

local notation "Idx" => FiniteAffines.intersections U₀
local notation "MH" => (ModuleCat Habiro : Type 1)
local notation "MW" => (ModuleCat d.W : Type 2)
local notation "evH" => Functor.mapDerivedCategory (Functor.obj (evaluation Idx MH) i₀)
local notation "evW" => Functor.mapDerivedCategory (Functor.obj (evaluation Idx MW) i₀)
local notation "RH" => (roosDerivedLimit (A := Habiro) Idx :
  DerivedCategory (Idx ⥤ MH) ⥤ DerivedCategory MH)
local notation "RW" => (roosDerivedLimit (A := d.W) Idx :
  DerivedCategory (Idx ⥤ MW) ⥤ DerivedCategory MW)
local notation "PB" => periodBase (Subtype.val three) ℂ_[Subtype.val three] d.ε d.hε
local notation "PJ" => ![(Nat.cast (Subtype.val three) : d.W), d.ξ]
local notation "DE" => extendDiagram Idx (RingHom.comp PB taylor)
local notation "DC" => completeDiagram Idx d.W PJ
local notation "DU" => valuewise (I := Idx) (ModuleCat.uliftFunctor d.W : (ModuleCat d.W : Type 1) ⥤ MW)
local notation "J" => (DE ⋙ DC ⋙ DU)
local notation "KM" => resolution (zariskiOmega coverModel S₀) U₀
local notation "K₀" => DerivedCategory.Q.obj (ObjectProperty.FullSubcategory.obj KM)

private def leftEval_roosIso : RH ⋙ F ≅ J ⋙ RW :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (extendDiagram_rlim_iso ((PB).comp taylor) Idx)
        (derivedCompletionFunctor d.W PJ) ≪≫
      Functor.isoWhiskerLeft DE (completeDiagram_rlim_iso d.W Idx PJ)) (liftW d) ≪≫
    Functor.isoWhiskerLeft (DE ⋙ DC)
      (valuewise_rlim_iso (ModuleCat.uliftFunctor.{1,0} d.W) Idx)

/-- Evaluating the explicit valuewise extension, completion and lift
at the singleton intersection. -/
@[expose] def gaussianPeriodEvaluation : J ⋙ evW ≅ evH ⋙ F :=
  let e : J ≅ periodChangeDiagram (cyclo d) Idx :=
    eqToIso (periodChangeDiagram_def (cyclo d) Idx).symm
  Functor.isoWhiskerRight e evW ≪≫ evalAt (periodChangeDiagramEval (cyclo d) Idx) i₀

private def leftEval_periodTop : RW ≅ evW :=
  (coverDerivedLimitRoosIso Idx (Ainf (cyclo d))).symm ≪≫
    coverDerivedLimitUniqueIso (cyclo d) A₀

@[instance_reducible] private def leftEval_unique : Unique Idx where
  default := i₀
  uniq i := by
    apply Subtype.ext
    ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨y, hy⟩ := i.property
      have : x = y := Subsingleton.elim (α := Unit) x y
      exact this ▸ hy

local notation "PD" => periodDiagramCoherent (cyclo d) S₀ U₀
local notation "pr" => homotopyLimitRoosIso Idx KM
local notation "pp" => (roosDerivedLimitProj (A := Habiro) i₀ : RH ⟶ evH)

/-- Projection of the original Habiro representative to the unique intersection. -/
@[expose] def gaussianRoosProjection (x : GaussA) : unitSingle Habiro ⟶ (evH).obj K₀ :=
  (gaussianCoverMap x ≫ (pr).hom) ≫ (pp).app K₀

/-- After evaluation at the intersection the remaining comparison only acts on
the affine diagrams. -/
@[expose] def gaussianAffineEval : (F).obj ((evH).obj K₀) ⟶ (T).obj A₁ :=
  (gaussianPeriodEvaluation d).inv.app K₀ ≫
    (evW).map (eqToHom (periodDiagramCoherent_eq_resolution (cyclo d) S₀ U₀).symm) ≫
    (evW).map (coherentHabiroToTaylorIso_taylorDiagram (cyclo d) S₀ U₀).hom ≫
    (taylorDiagramAt (cyclo d) (FiniteAffines.rings S₀ U₀) i₀).hom

private theorem leftEval_cast {C D : Type*} [Category* C] [Category* D] {R E : C ⥤ D}
    (t : R ≅ E) {X Y : C} (h : X = Y) :
    eqToHom (congrArg R.obj h) ≫ t.hom.app Y = t.hom.app X ≫ E.map (eqToHom h) := by
  subst Y
  simp only [eqToHom_refl, Category.id_comp, E.map_id, Category.comp_id]

private def leftEval_β : RH ⋙ F ≅ evH ⋙ F :=
  leftEval_roosIso d ≪≫ Functor.isoWhiskerLeft J (leftEval_periodTop d) ≪≫ gaussianPeriodEvaluation d

private theorem leftEval_slide {C : Type*} [Category* C] {X Y Z A B D E H I : C}
    (a : X ⟶ Y) (b₁ : Y ⟶ I) (b₂ : I ⟶ Z) (c : Z ⟶ A) (d : A ⟶ B) (e : B ⟶ D) (t : D ⟶ E)
    (p : Z ⟶ H) (q : H ⟶ D) {W : C} (v : H ≅ W) (h : c ≫ d ≫ e = p ≫ q) :
    ((a ≫ b₁ ≫ b₂ ≫ c) ≫ d) ≫ e ≫ t = a ≫ ((b₁ ≫ b₂) ≫ p ≫ v.hom) ≫ v.inv ≫ q ≫ t := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]

private theorem leftEval_unroll :
    gaussianCoverEval d = (F).map (pr).hom ≫ (leftEval_β d).hom.app K₀ ≫ gaussianAffineEval d := by
  let u := leftEval_periodTop d
  let v := gaussianPeriodEvaluation d
  let h := (periodDiagramCoherent_eq_resolution (cyclo d) S₀ U₀).symm
  let t := (evW).map (coherentHabiroToTaylorIso_taylorDiagram (cyclo d) S₀ U₀).hom ≫
    (taylorDiagramAt (cyclo d) (FiniteAffines.rings S₀ U₀) i₀).hom
  unfold gaussianCoverEval
  rw [periodCover_iso_rlim_periodDiagramCoherent_hom (cyclo d) S₀ U₀]
  exact leftEval_slide ((F).map (pr).hom) _ _ (eqToHom (congrArg (RW).obj h))
    ((coverDerivedLimitRoosIso Idx (Ainf (cyclo d))).inv.app PD)
    ((coverDerivedLimitUniqueIso (cyclo d) A₀).hom.app PD) t
    (u.hom.app ((J).obj K₀)) ((evW).map (eqToHom h)) (v.app K₀) (leftEval_cast u h)

private theorem leftEval_action {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {A B X Y : C} {Z V : D} (m : Z ⟶ L.obj A)
    (f : A ⟶ B) (g : B ⟶ X) (p : X ⟶ Y) (r : L.obj Y ⟶ V)
    (β : L.obj X ⟶ L.obj Y) (a : Z ⟶ Z) (w : L.obj A ⟶ L.obj A)
    (hw : L.map (f ≫ g) ≫ β = w ≫ L.map ((f ≫ g) ≫ p))
    (ha : m ≫ w = a ≫ m) :
    m ≫ L.map f ≫ (L.map g ≫ β ≫ r) = a ≫ m ≫ L.map ((f ≫ g) ≫ p) ≫ r := by
  rw [← Category.assoc (L.map f), ← L.map_comp, reassoc_of% hw, reassoc_of% ha, Category.assoc]

/-- The Roos base change and derived limit evaluation on the singleton differ
from projecting first by a scalar independent of the original class. -/
theorem gaussianTopMap_projection :
    ∃ w : d.W, ∀ x : GaussA, degZeroUnitClass d (gaussianTopMap d x) =
      algebraMap d.W T₃ w • degZeroUnitClass d
        (periodUnitP d ≫ (F).map (gaussianRoosProjection x) ≫ gaussianAffineEval d) := by
  let := leftEval_unique
  have : (evH).IsEquivalence := leftEval_evalEquiv Idx
  let e := roosDerivedLimitSingletonIso.{0} (A := Habiro) Idx
  obtain ⟨v,hv⟩ := leftEval_ratio (RH) (evH) (F) e (leftEval_β d) (unitSingle Habiro)
  obtain ⟨w, hw⟩ := liftW_endo_eq_smul d (periodUnitP d ≫ v ≫ (periodUnitPIso d).inv)
  have ha := leftEval_factor (periodUnitP d ≫ v) (periodUnitPIso d) _
    ((Category.assoc _ _ _).trans hw)
  refine ⟨w, fun x => ?_⟩
  have h := hv K₀ (gaussianCoverMap x ≫ (pr).hom)
  rw [show e.hom = (pp) from roosDerivedLimitSingletonIso_hom Idx] at h
  refine Eq.trans ?_ (degZeroUnitClass_smul d w _)
  refine congrArg (degZeroUnitClass d) ?_
  refine (congrArg (fun k => periodUnitP d ≫ (F).map (gaussianCoverMap x) ≫ k)
    (leftEval_unroll d)).trans ?_
  exact leftEval_action (F) _ _ _ _ _ _ _ _ h ha

end Roos

/-- The restriction of a horizontal Taylor class to the unique intersection. -/
@[expose] def gaussianTaylorTop (ζ : taylorZeroCocycles A₀) : Y₀ ⟶ (T).obj A₁ :=
  (liftW d).map (taylorDegZeroMorph (cyclo d) A₁ (taylorZeroCocyclesMap ρ ζ))

private theorem leftEval_taylor (ζ : taylorZeroCocycles A₀) :
    have := spectrumTop_restriction_iso A₀
    gaussianTaylorTop d ζ ≫ (T).map (inv ρ) =
      (liftW d).map (taylorDegZeroMorph (cyclo d) A₀ ζ) := by
  intro _
  exact leftEval_restrict _ ((T).map ρ) _ _ (lift_taylorDegZeroMorph_natural (cyclo d) ρ ζ)
    (((T).map_comp _ _).symm.trans
      ((congrArg (T).map (IsIso.hom_inv_id ρ)).trans ((T).map_id _)))

private theorem leftEval_leg :
    have := spectrumTop_restriction_iso A₀
    (singletonHabiroLeg (cyclo d) A₀).hom =
      (F).map (habiroDescent coverComparison coverModel S₀ U₀).hom ≫
        gaussianCoverEval d ≫ (T).map (inv ρ) := by
  intro _
  refine (singletonHabiroLeg_hom (cyclo d) A₀).trans ?_
  refine (leftEval_post _ _ _ _ _ _).trans ?_
  exact congrArg (fun a => a ≫ gaussianCoverEval d ≫ (T).map (inv ρ))
    (periodDescent_hom (cyclo d) (Y := S₀) (U := U₀))

private theorem leftEval_top (x : GaussA) :
    have := spectrumTop_restriction_iso A₀
    periodUnitP d ≫ (F).map (gaussianConstantMap x) ≫ (gaussianPeriodGlobalIso d).inv ≫
      (singletonHabiroLeg (cyclo d) A₀).hom =
        gaussianTopMap d x ≫ (T).map (inv ρ) := by
  intro _
  let φ := gaussianConstantMap x ≫ DerivedCategory.Plus.ι.map
    (PairedSite.completedPullback gaussianSchemeIso.inv)
  let r := (T).map (inv ρ)
  refine (leftEval_paste _ _ _ _ _
    (periodChange_map_comp_gaussianPeriodGlobalIso_inv d (gaussianConstantMap x))).trans ?_
  refine (congrArg (fun a => periodUnitP d ≫ (F).map φ ≫ a) (leftEval_leg d)).trans ?_
  refine (leftEval_push (F) (periodUnitP d) φ _ _).trans ?_
  exact (congrArg (periodUnitP d ≫ ·)
    (Category.assoc ((F).map (gaussianCoverMap x)) (gaussianCoverEval d) r).symm).trans
      (Category.assoc _ _ _).symm

/-- The forward chain uses the inverse comparison through D, then the pullback
along the inverse Gaussian scheme isomorphism and the singleton map. -/
theorem gaussianSingletonChain_hom :
    (gaussianSingletonChain d).hom = (periodChangeViaD d).inv.app site ≫
      (gaussianPeriodGlobalIso d).inv ≫ (singletonHabiroLeg (cyclo d) A₀).hom :=
  congrArg (fun a => a ≫ (gaussianPeriodGlobalIso d).inv ≫
    (singletonHabiroLeg (cyclo d) A₀).hom) (completedDWPeriod_hom d gaussian.hom gs)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. On all constant representatives,
the two coefficient maps contribute a single scalar before evaluation at the
top intersection. This scalar is independent of the Gaussian constant. -/
theorem gaussianSingletonChain_constants :
    have := spectrumTop_restriction_iso A₀
    ∃ w : d.W, ∀ x : GaussA,
      (G).map (gaussianSingletonChain d).hom
          (degZeroUnitClass d (periodUnitD d ≫ (periodChangeD d).map (gaussianConstantMap x))) =
        algebraMap d.W T₃ w • degZeroUnitClass d (gaussianTopMap d x ≫ (T).map (inv ρ)) := by
  intro _
  obtain ⟨w, hw⟩ := exists_smul_degZeroUnitClass_periodChangeViaD_inv d
  refine ⟨w, fun x => ?_⟩
  let a := (periodChangeD d).map (gaussianConstantMap x)
  let r := (gaussianPeriodGlobalIso d).inv ≫ (singletonHabiroLeg (cyclo d) A₀).hom
  refine (degZeroUnitClass_comp d (periodUnitD d ≫ a) (gaussianSingletonChain d).hom).symm.trans ?_
  refine (congrArg (degZeroUnitClass d) ((Category.assoc _ _ _).trans
    (congrArg (fun k => periodUnitD d ≫ a ≫ k) (gaussianSingletonChain_hom d)))).trans ?_
  exact (hw site (gaussianConstantMap x) r).trans
    (congrArg (fun k => algebraMap d.W T₃ w • degZeroUnitClass d k) (leftEval_top d x))

local instance leftEvalLaurentThree : Algebra L₂ T₃ := d.toTp.toAlgebra

/-- The scalar on the source need only be checked on the free Habiro module. -/
theorem gaussianConstant_class_of_generator (w : d.W)
    (h : periodLiftClass d (unitSingle Habiro) habiroGenerator =
      algebraMap d.W T₃ w • degZeroUnitClass d (periodUnitD d)) (x : GaussA) :
    periodLiftClass d site (gaussianSections.symm (PowerSeries.C x)) =
      algebraMap d.W T₃ w • degZeroUnitClass d
        (periodUnitD d ≫ (periodChangeD d).map (gaussianConstantMap x)) := by
  let φ := gaussianConstantMap x
  let f := (periodChangeD d).map φ
  let a := algebraMap d.W T₃ w
  refine (congrArg (periodLiftClass d site) (gaussianConstantMap_apply x).symm).trans ?_
  refine (periodLiftClass_natural d φ habiroGenerator).trans ?_
  exact (congrArg ((G).map f).hom h).trans ((map_smul ((G).map f).hom a _).trans
    (congrArg (a • ·) (degZeroUnitClass_comp d (periodUnitD d) f).symm))

private theorem leftEval_at_top (x : GaussA) (ζ : taylorZeroCocycles A₀) (w : d.W)
    (h : degZeroUnitClass d (gaussianTopMap d x) =
      algebraMap d.W T₃ w • degZeroUnitClass d (gaussianTaylorTop d ζ)) :
    have := spectrumTop_restriction_iso A₀
    degZeroUnitClass d (gaussianTopMap d x ≫ (T).map (inv ρ)) =
      algebraMap d.W T₃ w • taylorDegZeroClass d ζ := by
  intro _
  let r := (T).map (inv ρ)
  let a := algebraMap d.W T₃ w
  refine (degZeroUnitClass_comp d _ r).trans ?_
  refine (congrArg ((G).map r).hom h).trans ((map_smul ((G).map r).hom a _).trans ?_)
  exact congrArg (a • ·) ((degZeroUnitClass_comp d (gaussianTaylorTop d ζ) r).symm.trans
    ((congrArg (degZeroUnitClass d) (leftEval_taylor d ζ)).trans
      (taylorDegZeroClass_eq_degZeroUnitClass d ζ).symm))

private theorem leftEval_scalars {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] (a b c : R) (x : M) :
    algebraMap R S a • (algebraMap R S b • (algebraMap R S c • x)) =
      algebraMap R S (a * b * c) • x := by
  rw [map_mul, map_mul, mul_smul, mul_smul]

local notation "ζ₁" => (Subtype.mk (taylorZeroOne A₀) (taylorZeroOne_mem A₀) : taylorZeroCocycles A₀)
local notation "Q₀" => QY gaussian.hom gs 0

/-- The value of the affine comparison on the projection of a Gaussian constant. -/
@[expose] def gaussianAffineClass (x : GaussA) : (G).obj ((T).obj A₁) :=
  degZeroUnitClass d (periodUnitP d ≫ (F).map (gaussianRoosProjection x) ≫ gaussianAffineEval d)

private theorem leftEval_mul {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] (a b : R) (x : M) :
    algebraMap R S a • (algebraMap R S b • x) = algebraMap R S (a * b) • x := by
  rw [map_mul, mul_smul]

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Reduction to the normalization
of the free generator and the two classes at the unique intersection. The same
product of integral scalars works for one and the root. -/
theorem gaussian_left_eval_singletonChain_of_affine
    (hq : qIso d gaussian.hom gs gp 0 =
      completedLocalizedHOfIso d gaussian.hom gs gp 0 (Iso.refl _))
    (hunit : localizedWClass d (unitSingle d.W) (singleUnitGenerator d.W) =
      degZeroUnitClass d (𝟙 Y₀))
    (k : d.W)
    (hone : gaussianAffineClass d 1 =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d ζ₁))
    (hz : gaussianAffineClass d gaussZ =
      algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d gaussianZeroZ)) :
    ∃ w₁ : d.W,
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d ζ₁ ∧
      ((G).map (gaussianSingletonChain d).hom).hom
        (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ)))) =
        algebraMap d.W T₃ w₁ • taylorDegZeroClass d gaussianZeroZ := by
  have := spectrumTop_restriction_iso A₀
  obtain ⟨a, ha⟩ := periodLiftClass_generator d hunit
  obtain ⟨b, hb⟩ := gaussianSingletonChain_constants d
  obtain ⟨u, hu⟩ := gaussianTopMap_projection d
  let c := u * k
  let f := ((G).map (gaussianSingletonChain d).hom).hom
  let l := ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
  have h (x : GaussA) (q : Q₀)
      (hx : q = toQY gaussian.hom gs 0 (gaussianSections.symm (PowerSeries.C x)))
      (ζ : taylorZeroCocycles A₀)
      (ht : gaussianAffineClass d x =
        algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d ζ)) :
      f (l (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ q)))) =
        algebraMap d.W T₃ (a * b * c) • taylorDegZeroClass d ζ := by
    have htop := (hu x).trans ((congrArg (algebraMap d.W T₃ u • ·) ht).trans
      (leftEval_mul u k (degZeroUnitClass d (gaussianTaylorTop d ζ))))
    subst q
    rw [hq]
    refine (congrArg f ((completedLocalizedH_gaussian d _).trans
      (gaussianConstant_class_of_generator d a ha x))).trans ?_
    refine (map_smul f (algebraMap d.W T₃ a) _).trans ?_
    refine Eq.trans ?_ (leftEval_scalars a b c (taylorDegZeroClass d ζ))
    exact congrArg (algebraMap d.W T₃ a • ·) ((hb x).trans
      (congrArg (algebraMap d.W T₃ b • ·) (leftEval_at_top d x ζ c htop)))
  exact ⟨a * b * c, h 1 gaussianQOne (by rw [map_one]; rfl) ζ₁ hone,
    h gaussZ gaussianZ rfl gaussianZeroZ hz⟩

end Singleton

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
