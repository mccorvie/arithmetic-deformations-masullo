module

import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Taylor_Imports
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.PrimeComparison.CompletedPrimeComplex

/-!
# Taylor expansion under multiplication of envelopes

We specify the F comparison on representatives of each generating set,
then take alternating cochains and impose the two completion units.
The coefficient map here is the existing Taylor expansion on the common
coefficients, with the input identified by multiplication on each block.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits AlgebraicTopology CochainComplex.DerivedExtensionScalars
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine
open Masullo.ADII.Hab.TaylorNatural Masullo.ADII.Hab.TaylorBaseChange
open PrimePower
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "CF" => envelopeCohomology dataF
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "Qℕ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro) ⋙ DerivedCategory.Q
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)

section Nerve

local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) Taylor.underlying
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) Taylor.restricted
local notation "NF" => Hab.commonFunctor dataF ⋙ W₀

private theorem nerve_ext (A : Sm)
    (f g : habiroNerve.obj A ⟶ restrictedNerve.obj A)
    (w : ∀ V, (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ f =
      (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ g) : f = g := by
  let := generatingSets_filtered A
  let c := (W₀).mapCocone (colimit.cocone (Hab.stages habiroData A))
  have hc : IsColimit c := by
    refine evaluationJointlyReflectsColimits _ fun a =>
      isColimitOfReflects (forget (ModuleCat.{0} Habiro)) ?_
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a)
        (colimit.isColimit (Hab.stages habiroData A)))
  exact hc.hom_ext w

private theorem finite_change_iff (u : NF ⟶ restrictedNerve) :
    (∀ (A : Sm) (V : generatingSets A.obj),
      (W₀).map (cechChange (stage A V)) ≫ (W₀).map (colimit.ι (Hab.stages dataF A) V) ≫
        u.app A = finiteTaylor (stage A V) ≫ (W₁).map (colimit.ι (Affine.stages A) V)) ↔
      Functor.whiskerRight commonChange (W₀) ≫ u = nerveComparison := by
  have w (A : Sm) (V : generatingSets A.obj) :
      (W₀).map (cechChange (stage A V)) ≫ (W₀).map (colimit.ι (Hab.stages dataF A) V) ≫
          u.app A =
        (W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫
          (Functor.whiskerRight commonChange (W₀) ≫ u).app A :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.app A)
      (((W₀).map_comp _ _).symm.trans ((congrArg (W₀).map (ι_commonChange A V).symm).trans
        ((W₀).map_comp _ _)))).trans (Category.assoc _ _ _))
  constructor
  · intro hu
    exact NatTrans.ext (funext fun A => nerve_ext A _ _ fun V =>
      ((w A V).symm.trans (hu A V)).trans (ι_taylorNerve A V).symm)
  · intro hu A V
    exact (w A V).trans ((congrArg ((W₀).map (colimit.ι (Hab.stages habiroData A) V) ≫ ·)
      (NatTrans.congr_app hu A)).trans (ι_taylorNerve A V))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The Taylor map on
the F nerve is uniquely specified by Taylor expansion of representatives
on every finite presentation, before alternating cochains. -/
theorem existsUnique_nerveTaylorF :
    ∃! u : NF ⟶ restrictedNerve, ∀ (A : Sm) (V : generatingSets A.obj),
      (W₀).map (cechChange (stage A V)) ≫ (W₀).map (colimit.ι (Hab.stages dataF A) V) ≫
        u.app A = finiteTaylor (stage A V) ≫ (W₁).map (colimit.ι (Affine.stages A) V) := by
  let i := Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_commonChange) W₀
  exact ⟨i.inv ≫ nerveComparison, (finite_change_iff _).mpr (i.hom_inv_id_assoc _),
    fun u hu => (Iso.eq_inv_comp i).mpr ((finite_change_iff u).mp hu)⟩

/-- The map obtained with the finite presentation normalization. -/
def nerveTaylorF : NF ⟶ restrictedNerve := existsUnique_nerveTaylorF.exists.choose

theorem nerveTaylorF_change (A : Sm) :
    (W₀).map (commonChange.app A) ≫ nerveTaylorF.app A = taylorNerve A := by
  exact NatTrans.congr_app
    ((finite_change_iff nerveTaylorF).mp existsUnique_nerveTaylorF.exists.choose_spec) A

/-- The resulting F comparison on normalized cochains. -/
@[expose] def normalizedTaylorF : derivedTotalFunctor dataF ⟶ restrictedCochains :=
  Functor.whiskerRight (Functor.whiskerRight nerveTaylorF (Alt)) (Qℕ) ≫ normalizationIso.hom

theorem normalizedTaylorF_change (A : Sm) :
    derivedTotalChange.app A ≫ normalizedTaylorF.app A = TaylorNatural.comparison.app A := by
  change (Qℕ).map ((Alt).map ((W₀).map (commonChange.app A))) ≫
      (Qℕ).map ((Alt).map (nerveTaylorF.app A)) ≫ normalizationIso.hom.app A = _
  erw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, nerveTaylorF_change]
  rfl

end Nerve

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The two F completion
units and the normalized F map determine the comparison uniquely. -/
theorem existsUnique_affineTaylorF :
    ∃! i : CF ⋙ taylorCompletionFunctor ≅ restrictedCochains, ∀ A : Sm,
      cohomologyUnitF.app A ≫ taylorCompletionUnit.app ((CF).obj A) ≫ i.hom.app A =
        normalizedTaylorF.app A := by
  refine ⟨taylorF, fun A => ?_, fun j hj => ?_⟩
  · have : IsIso derivedTotalChange := by
      have := isIso_totalChange
      exact inferInstanceAs (IsIso (Functor.whiskerRight totalChange (Qℕ)))
    rw [← cancel_epi (derivedTotalChange.app A), normalizedTaylorF_change,
      taylorF_fac]
  · have he : omegaChange ≪≫ j = completedComparison := by
      refine existsUnique_completedComparison.unique ?_ completedComparison_fac
      apply NatTrans.ext; funext A
      have w := normalizedTaylorF_change A
      rw [← hj, ← Category.assoc, cohomologyUnitF_change, Category.assoc, ← Category.assoc
        (cohomologyChange.app A), (change_completion A).2, Category.assoc] at w
      exact (Category.assoc _ _ _).trans w
    exact (Iso.ext (by rw [taylorF, ← he, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]))

/-- The comparison specified under both F units. -/
def affineTaylorF : CF ⋙ taylorCompletionFunctor ≅ restrictedCochains :=
  existsUnique_affineTaylorF.exists.choose

theorem affineTaylorF_change (A : Sm) :
    taylorCompletionFunctor.map (cohomologyChange.app A) ≫ affineTaylorF.hom.app A =
      completedComparison.hom.app A := by
  have w := normalizedTaylorF_change A
  rw [← show cohomologyUnitF.app A ≫ taylorCompletionUnit.app ((CF).obj A) ≫
      affineTaylorF.hom.app A = normalizedTaylorF.app A from
        existsUnique_affineTaylorF.exists.choose_spec A,
    ← Category.assoc, cohomologyUnitF_change, Category.assoc, ← Category.assoc
        (cohomologyChange.app A), (change_completion A).2, Category.assoc] at w
  apply (completedUnit_bijective A _ (restrictedCochains_complete A)).1
  exact ((Category.assoc _ _ _).trans w).trans (NatTrans.congr_app completedComparison_fac A).symm

/-- The Taylor unit of the F complex followed by normalized comparison. -/
@[expose] def toTaylorF : CF ⟶ restrictedCochains :=
  Functor.whiskerLeft (CF) taylorCompletionUnit ≫ affineTaylorF.hom

theorem toTaylorF_change (A : Sm) :
    cohomologyChange.app A ≫ toTaylorF.app A = toTaylor.app A := by
  dsimp only [toTaylorF, toTaylor, NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [← Category.assoc, (change_completion A).2, Category.assoc, affineTaylorF_change]


/-- The adjoint over the Taylor base of the F comparison. -/
@[expose] def transposeF : CF ⋙ (totalDerivedExtensionScalars.{0,0,0} (taylor)).functor ⟶ taylorCochains where
  app A := ((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _).symm
    (toTaylorF.app A ≫ restrictionIso.inv.app A)
  naturality A A' u := by
    let a := (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction
    dsimp only [Functor.comp_map]
    erw [← a.homEquiv_naturality_left_symm, ← a.homEquiv_naturality_right_symm,
      ← Category.assoc, toTaylorF.naturality, Category.assoc, restrictionIso.inv.naturality u]
    rw [Category.assoc (toTaylorF.app A) (restrictionIso.inv.app A), Functor.comp_map]

theorem transposeF_change (A : Sm) :
    (totalDerivedExtensionScalars.{0,0,0} (taylor)).functor.map (cohomologyChange.app A) ≫ transposeF.app A = TaylorBaseChange.transpose.app A := by
  let a := (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction
  dsimp only [transposeF, TaylorBaseChange.transpose]
  erw [← a.homEquiv_naturality_left_symm, ← Category.assoc, toTaylorF_change]

section Base
variable {B : Type} [CommRing B]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Apply scalar extension
to the F adjoint, using the composition isomorphism of left adjoints. -/
@[expose] def baseChangeMapF (g : Sh →+* B) :
    CF ⋙ (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor ⟶ taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} (g)).functor :=
  Functor.whiskerLeft (CF) (totalDerivedExtensionScalarsComp.{0,0} taylor g).inv ≫
    Functor.whiskerRight transposeF (totalDerivedExtensionScalars.{0,0,0} (g)).functor

theorem baseChangeMapF_change (g : Sh →+* B) :
    Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor ≫ baseChangeMapF g =
      baseChangeMap g := by
  apply NatTrans.ext; funext A
  dsimp only [baseChangeMapF, baseChangeMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  erw [← Category.assoc, (totalDerivedExtensionScalarsComp.{0,0} taylor g).inv.naturality,
    Functor.comp_map, Category.assoc, ← Functor.map_comp, transposeF_change]

/-- All nilpotent Taylor fibres, including ordinary specialization. -/
theorem baseChangeMapF_iso (g : Sh →+* B) (hg : IsNilpotent (g (algebraMap S Sh h))) :
    IsIso (baseChangeMapF g) := by
  have := isIso_cohomologyChange
  apply (isIso_comp_left_iff (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) _).mp
  rw [baseChangeMapF_change, ← baseChangeIso_hom g hg]
  infer_instance
end Base

section Period
open Scholze DerivedCompletion
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (tilt(p, C))
/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The arithmetic base change
square on each simultaneous quotient, with independent exponents. -/
theorem periodReductionF
    (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
    [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p, C)) (hε : IsRootSystem p C ε) (k m : ℕ) :
    let g := periodBase p C ε hε
    let T := (totalDerivedExtensionScalars.{0,0,0} (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Ainf(p, C)) ^ k, xi p C ε hε ^ m}))).functor
    let f := Functor.whiskerRight (baseChangeMapF g) T
    IsIso f ∧ Functor.whiskerRight (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) T ≫
      f = Functor.whiskerRight (baseChangeMap g) T := by
  intro g T f
  have := isIso_cohomologyChange
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro w
    apply (isIso_comp_left_iff
      (Functor.whiskerRight (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) T) _).mp
    rw [w]
    exact period_reduction p C ε hε k m
  · exact (Functor.whiskerRight_comp _ _ T).symm.trans
      (congrArg (Functor.whiskerRight · T) (baseChangeMapF_change g))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, first arrow. The completed
arithmetic comparison is the completion of the F adjoint square. -/
theorem periodComparisonF
    (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
    [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    let g := periodBase p C ε hε
    let T := derivedCompletionFunctor (Ainf(p, C)) ![(p : Ainf(p, C)), xi p C ε hε]
    let f := Functor.whiskerRight (baseChangeMapF g) T
    IsIso f ∧ Functor.whiskerRight (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) T ≫
      f = (periodComparison p C ε hε).hom := by
  intro g T f
  have := isIso_cohomologyChange
  have w : Functor.whiskerRight (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) T ≫
      f = (periodComparison p C ε hε).hom := by
    rw [periodComparison_hom]
    exact (Functor.whiskerRight_comp _ _ T).symm.trans
      (congrArg (Functor.whiskerRight · T) (baseChangeMapF_change g))
  refine ⟨?_, w⟩
  apply (isIso_comp_left_iff
    (Functor.whiskerRight (Functor.whiskerRight cohomologyChange (totalDerivedExtensionScalars.{0,0,0} (g.comp taylor)).functor) T) _).mp
  rw [w]
  infer_instance

end Period

section Frames
open Scholze
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "H" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Qz" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℤ) ⋙ DerivedCategory.Q

variable {d e : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The F comparison
through normalized cochains to the completed Jackson complex. -/
@[expose] def frameTaylorF (E : EtaleFrame d R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    (CF ⋙ taylorCompletionFunctor).obj A ≅ (resD).obj ((Qh).obj ((H).obj E.L)) :=
  affineTaylorF.app A ≪≫ restrictionIso.symm.app A ≪≫ (resD).mapIso (frameEquiv E A φ).symm

theorem frameTaylorF_change (E : EtaleFrame d R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    taylorCompletionFunctor.map (cohomologyChange.app A) ≫ (frameTaylorF E A φ).hom =
      (habiroFrameEquiv E A φ).hom := by
  rw [habiroFrameEquiv_hom, frameTaylorF, Iso.trans_hom, Iso.app_hom,
    ← Category.assoc, affineTaylorF_change]
  rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The transition for
two F presentations is the specified transition over Ŝ after restriction.
The very same Ŝ map reduces to the identity through the chosen reductions. -/
theorem frameTaylorF_transition (E : EtaleFrame d R) (E' : EtaleFrame e R') (A : Sm)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) :
    let t := (frameTransition E E' A φ φ').hom
    (frameTaylorF E A φ).inv ≫ (frameTaylorF E' A φ').hom = (resD).map t ∧
    derivedAtOne.map t ≫ derivedFibre.app ((H).obj E'.L) ≫ (Qz).map (frameReduction E' A φ') =
      derivedFibre.app ((H).obj E.L) ≫ (Qz).map (frameReduction E A φ) := by
  refine ⟨?_, frameTransition_reduction E E' A φ φ'⟩
  apply (Iso.inv_comp_eq _).mpr
  apply (cancel_epi (omegaChange.hom.app A)).mp
  erw [frameTaylorF_change E' A φ', ← Category.assoc, frameTaylorF_change E A φ,
    ← habiroFrameEquiv_transition E E' A φ φ', Iso.hom_inv_id_assoc]

/-- Paper: Complete Theorem I.3.2.4.1, p. 88. For every framed
presentation the four quasi-isomorphisms over Ŝ compute the F comparison.
The arrow out of the total is fixed by its composite with the incoming
arrow from the normalized Čech complex. -/
theorem frameTaylorF_presentation {k : ℕ} (W : FramedPresentation d k R)
    (A : Sm) (φ : red(R) ≃+* A.obj) :
    QuasiIso ((H).map W.comparison) ∧ QuasiIso ((H).map W.presentation.eta) ∧
    QuasiIso ((H).map W.presentation.iota) ∧ QuasiIso (lastArrow W.presentation A φ) ∧
    ∃ m : (Qh).obj ((H).obj W.presentation.affineTotal) ⟶ (Qh).obj (cochains.obj A),
      (Qh).map ((H).map W.presentation.iota) ≫ m = (Qh).map (lastArrow W.presentation A φ) ∧
      (frameTaylorF W.toEtaleFrame A φ).hom ≫
        (resD).map ((Qh).map ((H).map W.comparison) ≫ (Qh).map ((H).map W.presentation.eta) ≫ m) =
          affineTaylorF.hom.app A ≫ restrictionIso.inv.app A := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := affine_zigzag W A φ
  obtain ⟨m, hm, he⟩ := framedEquiv_spec W A φ
  refine ⟨h₁, h₂, h₃, h₄, m, hm, ?_⟩
  rw [← he, frameEquiv_presentation]
  let j := (resD).mapIso (frameEquiv W.toEtaleFrame A φ)
  change (affineTaylorF.hom.app A ≫ restrictionIso.inv.app A ≫ j.inv) ≫ j.hom = _
  erw [Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id]
  rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The two F transitions
through an intermediate lift give the specified direct transition. -/
theorem frameTaylorF_cocycle {l : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (E : EtaleFrame d R) (E' : EtaleFrame e R') (E'' : EtaleFrame l T) (A : Sm)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) (φ'' : red(T) ≃+* A.obj) :
    ((frameTaylorF E A φ).inv ≫ (frameTaylorF E' A φ').hom) ≫
      ((frameTaylorF E' A φ').inv ≫ (frameTaylorF E'' A φ'').hom) =
        (resD).map (frameTransition E E'' A φ φ'').hom := by
  rw [(frameTaylorF_transition E E' A φ φ').1, (frameTaylorF_transition E' E'' A φ' φ'').1,
    ← Functor.map_comp, ← Iso.trans_hom, frameTransition_comp]

private theorem completion_change (I : Ideal Habiro)
    {A : Sm} {Z : DerivedCategory (ModuleCat.{0} Habiro)}
    {u : habiroCohomology.obj A ⟶ Z} {v : (CF).obj A ⟶ Z}
    (w : cohomologyChange.app A ≫ v = u) (hu : IsDerivedCompletionMap I u) :
    IsDerivedCompletionMap I v := by
  let i := (@asIso _ _ _ _ _ isIso_cohomologyChange).app A
  have he : v = i.inv ≫ u := (i.eq_inv_comp).mpr w
  rw [he]
  refine ⟨hu.1, fun T hT => ?_⟩
  simp only [Category.assoc]
  exact i.homFromEquiv.bijective.comp (hu.2 T hT)

variable (p : Nat.Primes) (U : ToricPresentation e R') (E : EtaleFrame d R)
  (A : Sm) (φ' : red(R') ≃+* A.obj) (φ : red(R) ≃+* A.obj)

/-- The F arrow to the prime Čech–Alexander complex. -/
@[expose] def primeCechF : (CF).obj A ⟶ (resD).obj ((Qh).obj (U.primeCechAlexander p)) :=
  toTaylorF.app A ≫ restrictionIso.inv.app A ≫ (resD).map (commonToPrimeCech p U A φ')

/-- The F arrow to the completed Aomoto–Jackson complex. -/
@[expose] def primeFrameF : (CF).obj A ⟶ (resD).obj ((Qh).obj (primeJackson p E)) :=
  toTaylorF.app A ≫ restrictionIso.inv.app A ≫ (resD).map (commonToPrimeFrame p E A φ)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Both F arrows
exhibit derived joint completion and the comparison of the targets is
the prescribed one, also for unrelated lifts of the same algebra. -/
theorem jointCompletion_change :
    cohomologyChange.app A ≫ primeCechF p U A φ' = toPrimeCech p U A φ' ∧
    cohomologyChange.app A ≫ primeFrameF p E A φ = toPrimeFrame p E A φ ∧
    IsDerivedCompletionMap (habiroPrimeIdeal p) (primeCechF p U A φ') ∧
    IsDerivedCompletionMap (habiroPrimeIdeal p) (primeFrameF p E A φ) ∧
    primeCechF p U A φ' ≫ (resD).map (primeCechFrameIso p U E A φ' φ).hom =
      primeFrameF p E A φ := by
  have hc : cohomologyChange.app A ≫ primeCechF p U A φ' = toPrimeCech p U A φ' := by
    rw [primeCechF, ← Category.assoc, toTaylorF_change, toPrimeCech_def]
  have hf : cohomologyChange.app A ≫ primeFrameF p E A φ = toPrimeFrame p E A φ := by
    rw [primeFrameF, ← Category.assoc, toTaylorF_change, toPrimeFrame_def]
  refine ⟨hc, hf, completion_change _ hc (toPrimeCech_isDerivedCompletion p U A φ'),
    completion_change _ hf (toPrimeFrame_isDerivedCompletion p E A φ), ?_⟩
  have := isIso_cohomologyChange
  rw [← cancel_epi (cohomologyChange.app A), ← Category.assoc, hc, hf, toPrimeCech_frame]

end Frames

end Masullo.Complete.Globalisation
