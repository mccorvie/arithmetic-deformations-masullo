module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Period
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Completion

/-! Complete I.3.5.3.1, p. 102. A natural comparison from completed
extension of the prime factors to the period q-PD envelopes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat TauCeti
open PeriodEnvelope hiding complete
open scoped TensorProduct

/-- Underlying modules with the action of the given base. -/
@[expose] def modules (A : Type) [CommRing A] : CommAlgCat.{0} A ⥤ ModuleCat.{0} A where
  obj D := ModuleCat.of A D
  map f := ModuleCat.ofHom f.hom.toLinearMap

private theorem dense {A : Type} [CommRing A] {I : Ideal A} (hI : I.FG)
    {M N T : ModuleCat.{0} A} (e : (complete I).obj N ≅ T)
    (f g : (complete I).obj M ⟶ T)
    (h : ∀ x : M, f (AdicCompletion.of I M x) = g (AdicCompletion.of I M x)) :
    f = g := by
  rw [← cancel_mono e.inv]
  exact complete_ext I hI (fun x => congrArg e.inv (h x))

private theorem dense_tmul {R A : Type} [CommRing R] [CommRing A] (b : R →+* A)
    {I : Ideal A} (hI : I.FG) (M : ModuleCat.{0} R) {N T : ModuleCat.{0} A}
    (e : (complete I).obj N ≅ T)
    (f g : (complete I).obj ((extendScalars b).obj M) ⟶ T)
    (h : letI := b.toAlgebra
         ∀ (x : A) (y : M), f (AdicCompletion.of I (A ⊗[R] M) (x ⊗ₜ[R] y)) =
           g (AdicCompletion.of I (A ⊗[R] M) (x ⊗ₜ[R] y))) :
    f = g := by
  let := b.toAlgebra
  apply dense hI e
  intro (z : A ⊗[R] M)
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add _ _ ha hb => erw [map_add, map_add, map_add, ha, hb]

private theorem complete_map_tmul {R A : Type} [CommRing R] [CommRing A] (b : R →+* A)
    (I : Ideal A) {M N : ModuleCat.{0} R} (f : M ⟶ N) (x : A) (y : M) :
    letI := b.toAlgebra
    ((complete I).map ((extendScalars b).map f)) (AdicCompletion.of I (A ⊗[R] M) (x ⊗ₜ[R] y)) =
      AdicCompletion.of I (A ⊗[R] N) (x ⊗ₜ[R] f y) := by
  let := b.toAlgebra
  exact AdicCompletion.map_of I ((extendScalars b).map f).hom _

local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
variable (p : Nat.Primes)
local instance factComparison : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "j(" D ")" => factorBase p (Chart.setup D)
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "uε" => WittVector.teichmuller p.val ε
local notation "μ" => mu p.val C ε
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "δβ(" e ")" => periodPadicBase_isDeltaMap p.val C ε e

local notation "D₁(" e "," D ")" =>
  AdicCompletion (tensorIdeal Dp p.val ξ(e) F(D)) (Ainf ⊗[Dp] F(D))
local notation "l(" e "," D ")" => PeriodEnvelope.left Dp p.val ξ(e) F(D)
local notation "r(" e "," D ")" => PeriodEnvelope.right Dp p.val ξ(e) F(D)
local notation "I(" e ")" => Ideal.span {(p.val : Ainf), ξ(e)}
local notation "U(" D ")" => (Ainf ⊗[Dp] F(D))

/-- Scalar extension followed by completion in modules. -/
@[expose] def completedPrime (hε : IsRootSystem p.val C ε) : Chart ⥤ ModuleCat.{0} Ainf :=
  prime p ⋙ modules Dp ⋙ extendScalars β(hε) ⋙ complete I(hε)

/-- The completed module in each degree is precisely the underlying
module of the complete period envelope. -/
@[expose] def component (hε : IsRootSystem p.val C ε) (D : Chart) :
    (completedPrime p C ε hε).obj D ≅ ((period p C ε hε) ⋙ modules Ainf).obj D := by
  let := (β(hε)).toAlgebra
  let := (j(D)).toAlgebra
  have he : (I(hε)).map (algebraMap Ainf U(D)) = tensorIdeal Dp p.val ξ(hε) F(D) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
    rfl
  exact (extended I(hε) U(D) _ he).toModuleIso

/-- The comparison on a pure tensor is the canonical map from the
ordinary tensor product to the complete period envelope. -/
theorem component_tmul (hε : IsRootSystem p.val C ε) (D : Chart) (x : Ainf) (y : F(D)) :
    letI := (β(hε)).toAlgebra
    letI := (j(D)).toAlgebra
    (component p C ε hε D).hom (AdicCompletion.of I(hε) U(D) (x ⊗ₜ[Dp] y)) =
      algebraMap U(D) D₁(hε,D) (x ⊗ₜ[Dp] y) := by
  let := (β(hε)).toAlgebra
  let := (j(D)).toAlgebra
  exact extended_of I(hε) U(D) (tensorIdeal Dp p.val ξ(hε) F(D)) (by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
    rfl) _

/-- Complete I.3.5.3.1, p. 102. The comparison commutes with every
substitution of regular presentations before normalization. -/
def comparison (hε : IsRootSystem p.val C ε) :
    completedPrime p C ε hε ≅ period p C ε hε ⋙ modules Ainf :=
  NatIso.ofComponents (component p C ε hε) (by
    intro D E f
    let := (β(hε)).toAlgebra
    let := (j(D)).toAlgebra
    let := (j(E)).toAlgebra
    have hI : (I(hε)).FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
    refine dense_tmul β(hε) hI ((prime p ⋙ modules Dp).obj D)
      (N := (extendScalars β(hε)).obj ((prime p ⋙ modules Dp).obj E))
      (component p C ε hε E) _ _ ?_
    intro x y
    exact (congrArg (component p C ε hε E).hom
      (complete_map_tmul β(hε) I(hε) ((prime p ⋙ modules Dp).map f) x y)).trans
      ((component_tmul p C ε hε E x (primeMap p f y)).trans
        ((period_tmul p C ε hε f x y).symm.trans
          (congrArg ((period p C ε hε).map f).hom (component_tmul p C ε hε D x y).symm))))

/-- The components of `comparison` are `component`. -/
theorem comparison_hom_app (hε : IsRootSystem p.val C ε) (D : Chart) :
    (comparison p C ε hε).hom.app D = (component p C ε hε D).hom := by
  rfl

end Masullo.ADII.Scholze.ToricNerve
