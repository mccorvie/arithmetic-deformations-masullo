module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Taylor
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Framed
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech

/-! # The two framed operations on the common normalized Taylor complex

Use the simultaneous operations on the common cosimplicial rings. The
comparison is checked with the actual semilinear cochain maps, including
their degree-zero normalization. Both paths end in the twisted Taylor
complex. Neither operation is asserted to be linear before the twist.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation
open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.ADII.Scholze Masullo.ADII.Hab.TaylorBaseChange
open Masullo.ADII.Hab.TaylorNatural
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section
variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

/-- The operation on the framed object induces the same arrow from
each Taylor completion as the operation on the common cochains. -/
@[expose] def framedActionSquare {Y : DerivedCategory (ModuleCat.{0} Sh)}
    (u : (Qh).obj ((Hh).obj P.L) ⟶ Y) (v : taylorCochains.obj A ⟶ Y) : Prop :=
  let f := (frameTaylorF P.toEtaleFrame A φ).hom ≫ (resD).map u
  let b := (habiroFrameEquiv P.toEtaleFrame A φ).hom ≫ (resD).map u
  f = affineTaylorF.hom.app A ≫ restrictionIso.inv.app A ≫ (resD).map v ∧
    b = completedComparison.hom.app A ≫ restrictionIso.inv.app A ≫ (resD).map v ∧
    taylorCompletionFunctor.map (cohomologyChange.app A) ≫ f = b

private theorem framed_square {Y : DerivedCategory (ModuleCat.{0} Sh)}
    {u : (Qh).obj ((Hh).obj P.L) ⟶ Y} {v : taylorCochains.obj A ⟶ Y}
    (h : u = (framedEquiv P A φ).hom ≫ v) : framedActionSquare P A φ u v := by
  have w : (frameTaylorF P.toEtaleFrame A φ).hom ≫ (resD).map u =
      affineTaylorF.hom.app A ≫ restrictionIso.inv.app A ≫ (resD).map v := by
    let j := (resD).mapIso (frameEquiv P.toEtaleFrame A φ)
    erw [h, frameEquiv_presentation, Functor.map_comp]
    change (affineTaylorF.hom.app A ≫ restrictionIso.inv.app A ≫ j.inv) ≫ j.hom ≫ _ = _
    erw [Category.assoc, Category.assoc, j.inv_hom_id_assoc]
    rfl
  have hb : taylorCompletionFunctor.map (cohomologyChange.app A) ≫
      (frameTaylorF P.toEtaleFrame A φ).hom ≫ (resD).map u =
      (habiroFrameEquiv P.toEtaleFrame A φ).hom ≫ (resD).map u :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (resD).map u) (frameTaylorF_change _ _ _))
  refine ⟨w, ?_, hb⟩
  rw [← hb, w, ← Category.assoc, affineTaylorF_change]

end

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. The parameter
substitution on the common nerve and the constant action on the frame
give compatible maps for B and F. -/
theorem parameterAction_change (b : ℤ) (hb₀ : b ≠ 0) :
    ∃ F : QPowerAction b,
      ∀ (A : SmoothZ) (hb : IsUnit (b : A.obj)) {d k : ℕ}
        (P : FramedPresentation d k (S ⊗[ℤ] A.obj))
        (_ : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
        let extL := ((Hh).obj P.L).extend ComplexShape.embeddingUpNat
        let extC := (cochains.obj A).extend ComplexShape.embeddingUpNat
        ∃ (qCoh : extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC)
          (ψ : extL ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extL),
          (∀ (n : ℕ) (x : (cochains.obj A).X n),
            (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (qCoh.f (n : ℤ)
                (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.s A hb ⦋n⦌ x.val) ∧
          (∀ x : hat(S ⊗[ℤ] A.obj),
            (((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => x)))) =
              AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => constantAction A b hb x)) ∧
          framedActionSquare P A (fiberEquiv A)
            (DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extL ≫
              Rσ.mapDerivedCategory.map (framedEquiv P A (fiberEquiv A)).hom)
            (DerivedCategory.Q.map qCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extC) := by
  obtain ⟨F, hF⟩ := exists_qPowerAction_framed b hb₀
  refine ⟨F, ?_⟩
  intro A hb d k P hc
  obtain ⟨q, ψ, hq, hψ, hw⟩ := hF A hb P hc
  exact ⟨q, ψ, hq, hψ, framed_square P A (fiberEquiv A) hw⟩

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. The Frobenius on
the completed common algebra agrees in the two models after the prime
completion maps on the framed and normalized complexes. -/
theorem frobeniusAction_change (p : Nat.Primes) :
    ∃ F : Frobenius p,
      ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
        (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
        let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
        let Cp := normalize (completedCommon p A)
        let extLp := Lp.extend ComplexShape.embeddingUpNat
        let extCp := Cp.extend ComplexShape.embeddingUpNat
        let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
          (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
        let uC : (Qh).obj (cochains.obj A) ⟶ (Qh).obj Cp :=
          (Qh).map (normalizeMap (toCompletedCommon p A))
        ∃ (eP : (Qh).obj Lp ≅ (Qh).obj Cp)
          (frobCoh : extCp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extCp)
          (ψ : extLp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extLp),
          uL ≫ eP.hom = (framedEquiv P A φ).hom ≫ uC ∧
          (∀ (n : ℕ) (x : Cp.X n),
            ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (frobCoh.f (n : ℤ)
                ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.phi A ⦋n⦌ x.val) ∧
          (∀ x : AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R),
            (Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (framedDeg0ToCompleted p P.toEtaleFrame x))) =
              framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x)) ∧
          framedActionSquare P A φ
            (uL ≫ DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extLp ≫
              Rσ.mapDerivedCategory.map eP.hom)
            (uC ≫ DerivedCategory.Q.map frobCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extCp) := by
  obtain ⟨F, hF⟩ := exists_frobenius_framed p
  refine ⟨F, ?_⟩
  intro d k R _ _ P A φ
  obtain ⟨e, q, ψ, he, hq, hψ, hw⟩ := hF P A φ
  refine ⟨e, q, ψ, he, hq, hψ, framed_square P A φ ?_⟩
  erw [hw, ← Category.assoc, he, Category.assoc]
  rfl

end Masullo.Complete.Globalisation
