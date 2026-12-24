module

public import Masullo.PartI.Chapter3.CompletedCrystals.FixedListNerve
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageHomotopy
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Prism

/-! # The two PD presentations and reduction of actual maps

Complete I.3.4.2.1, pp. 95–97. For the polynomial presentation we use
the block variables of the ordinary special envelope, and for the identity
presentation the tensor powers of the algebra itself.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Site.Lifting Masullo.ADII.Affine
open ClassicalCech
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ

/-- Reduction modulo a power of the distinguished parameter. At order one
use precisely the reduction functor of the descent lifting lemma. -/
@[expose] def redFunctor : ℕ → CommAlgCat.{0} S ⥤ CommRingCat.{0}
  | 1 => reduction
  | s => {
      obj B := CommRingCat.of (B ⧸ Ideal.span {algebraMap S B h ^ s})
      map := fun {B C} f => CommRingCat.ofHom (Ideal.quotientMap _ f.hom.toRingHom (by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
        exact (congrArg (· ^ s) (f.hom.commutes h)).symm ▸ Ideal.mem_span_singleton_self _))
      map_id := fun _ => by ext x; rfl
      map_comp := fun _ _ => by ext x; rfl }

/-- Degreewise reduction modulo h to the indicated power. -/
@[expose] def redObj (X : Δ ⥤ CommAlgCat.{0} S) (s : ℕ) := X ⋙ redFunctor s

/-- The actual reduced natural transformation. -/
@[expose] def red {X Y : Δ ⥤ CommAlgCat.{0} S} (u : X ⟶ Y) (s : ℕ) :
    redObj X s ⟶ redObj Y s := Functor.whiskerRight u (redFunctor s)

/-- A representative in the chosen reduction of the lifting lemma. -/
def modOne (B : CommAlgCat.{0} S) : B →+* reduction.obj B :=
  (reduction_spec.choose B).inv.hom.comp (Ideal.Quotient.mk _)

theorem modOne_surjective (B : CommAlgCat.{0} S) : Function.Surjective (modOne B) := by
  intro x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((reduction_spec.choose B).hom x)
  exact ⟨z, (congrArg (reduction_spec.choose B).inv hz).trans
    (CategoryTheory.congr_fun (reduction_spec.choose B).hom_inv_id x)⟩

theorem modOne_map {B C : CommAlgCat.{0} S} (f : B ⟶ C) (x : B) :
    reduction.map f (modOne B x) = modOne C (f x) := by
  let e := reduction_spec.choose C
  exact (CategoryTheory.congr_fun e.hom_inv_id _).symm.trans
    (congrArg e.inv (reduction_spec.choose_spec f x))

/-- Use a quotient isomorphism on the actual reduction object. -/
def modOneEquiv (B : CommAlgCat.{0} S) {D : Type} [CommRing D]
    (e : (B ⧸ Ideal.span {algebraMap S B h}) ≃+* D) : reduction.obj B ≃+* D :=
  (reduction_spec.choose B).commRingCatIsoToRingEquiv.trans e

theorem modOneEquiv_mk (B : CommAlgCat.{0} S) {D : Type} [CommRing D]
    (e : (B ⧸ Ideal.span {algebraMap S B h}) ≃+* D) (x : B) :
    modOneEquiv B e (modOne B x) = e (Ideal.Quotient.mk _ x) :=
  congrArg e (CategoryTheory.congr_fun (reduction_spec.choose B).inv_hom_id _)

/-- The two types of presenting algebra in I.3.4.2. A finite list specifies
the free integral polynomial algebra with its given evaluation. -/
inductive PDPresenter where
  | diagonal (R : Sm)
  | polynomial {R : CommRingCat.{0}} (V : generatingSets R)

/-- The identity presentation is denoted by the smooth ring itself. -/
instance pdPresenterSelf : Coe Sm PDPresenter := ⟨PDPresenter.diagonal⟩

/-- The integral polynomial presentation on the elements of the list. -/
@[expose] def poly {R : CommRingCat.{0}} (V : generatingSets R) : PDPresenter :=
  .polynomial V

namespace PDPresenter

/-- The ring being presented. -/
@[expose] def target : PDPresenter → CommRingCat.{0}
  | .diagonal R => R.obj
  | .polynomial (R := R) _ => R

/-- The presenting algebra over the integers. -/
@[expose] def algebra : PDPresenter → CommRingCat.{0}
  | .diagonal R => R.obj
  | .polynomial V => CommRingCat.of (MvPolynomial (Fin V.val.card) ℤ)

/-- Augmentation of the presenting algebra. -/
@[expose] def augmentation : (P : PDPresenter) → P.algebra →+* P.target
  | .diagonal R => RingHom.id R.obj
  | .polynomial V => (MvPolynomial.aeval (R := ℤ)
      (fun i => (V.val.equivFin.symm i).val)).toRingHom

/-- Labels for the block model of the polynomial tensor powers. -/
@[expose] def generators : (P : PDPresenter) → Option (generatingSets P.target)
  | .diagonal _ => none
  | .polynomial V => some V

end PDPresenter

/-- The ordinary PD comparison on every block restricts to the augmentation. -/
theorem poly_augmentation (U : Sm) (V : generatingSets U.obj) {n : ℕ}
    (j : Fin (n+1)) (i : Fin V.val.card) :
    stagePD U V n (stageVariable U V j i) =
      vertex U j ((poly V).augmentation (MvPolynomial.X i : MvPolynomial (Fin V.val.card) ℤ)) :=
  (stagePD_variable U V j i).trans
    (congrArg (vertex U j) (MvPolynomial.aeval_X (R := ℤ) (fun l =>
      (V.val.equivFin.symm l).val) i).symm)

/-- Underlying rings of factorial completions of ordinary PD envelopes. -/
@[expose] def pdRings : DividedPowerRing.{0} ⥤ CommRingCat.{0} where
  obj D := CommRingCat.of (pdCompletion D)
  map f := CommRingCat.ofHom (pdCompletionFunctor.map f).toRingHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (pdCompletionFunctor.map_id _) x
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (pdCompletionFunctor.map_comp f g) x

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. In degree a, complete the
ordinary PD envelope of the a+1 copies over ℤ augmented to R, using the
levels n! J^[n]. The two models use the same completion functor. -/
@[expose] def PDnerve (P : PDPresenter) (R : Sm) (h : P.target = R.obj := by rfl) :
    Δ ⥤ CommRingCat.{0} :=
  (match (h ▸ P.generators : Option (generatingSets R.obj)) with
    | none => nerveEnvelopes R
    | some V => stageEnvelopes R V) ⋙ pdRings

theorem PDnerve_poly (U : Sm) (V : generatingSets U.obj) :
    PDnerve (poly V) U = stageEnvelopes U V ⋙ pdRings := rfl

theorem PDnerve_self (U : Sm) :
    PDnerve U U = nerveEnvelopes U ⋙ pdRings := rfl

end Masullo.Complete.Crystals
