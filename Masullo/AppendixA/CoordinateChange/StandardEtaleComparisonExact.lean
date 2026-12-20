module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Masullo.AppendixA.Envelopes.StandardEtale
import Mathlib.RingTheory.Etale.StandardEtale

/-! The special-fibre comparison for the augmented standard étale presentation. -/

public section
noncomputable section
namespace Masullo.ADI

open CategoryTheory CochainComplex
open scoped Classical
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton ADII.h)
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hat" => Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion
  (ComplexShape.up ℕ)
local notation "E" => ModuleCat.extendScalars ADII.completedBaseAug
local notation "red" => Functor.mapHomologicalComplex E (ComplexShape.up ℕ)
local notation "Lred" => DerivedExtensionScalars.totalDerivedExtensionScalars
  ADII.completedBaseAug
local notation "emb" => ComplexShape.embeddingUpNat

namespace PolynomialPresentation

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "R₀" => R ⧸ hIdeal R
local notation "Ω₀" => KaehlerDifferential.deRhamComplex ℤ R₀
local notation "f₀" => RingHom.comp (Ideal.Quotient.mk (hIdeal R)) T.data.ε.toRingHom

section Completion

private theorem sw330_74_completion_pi_bijective {ι M : Type} [Fintype ι]
    [AddCommGroup M] [Module S M] (hM : IsAdicComplete Ih M) :
    Function.Bijective (AdicCompletion.of Ih (ι → M)) := by
  let e := AdicCompletion.piEquivOfFintype Ih (fun _ : ι ↦ M)
  have he (x : ι → M) (i : ι) : e (AdicCompletion.of Ih (ι → M) x) i =
      AdicCompletion.of Ih M (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of Ih (LinearMap.proj i : (ι → M) →ₗ[S] M) x
  have h := (AdicCompletion.of_bijective_iff).2 hM
  constructor
  · intro x y hxy
    funext i
    apply h.injective
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦ h.surjective (e y i)
    exact ⟨x, e.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private theorem sw330_74_envelope_completion_bijective
    (hT : T.data.RegularEquations ∨ ∀ n : ℕ, T.data.level (n+1) (n+1) = ⊤) (r : ℕ) :
    Function.Bijective (AdicCompletion.of Ih (T.complex.X r)) := by
  let M := T.data.completedModule
  have hM : IsAdicComplete Ih M := by
    rcases hT with hreg | hzero
    · have hI : Ideal.map (algebraMap S P[T.vars]) Ih = hIdeal P[T.vars] := by
        rw [hIdeal, Ideal.map_span]
        exact congrArg Ideal.span Set.image_singleton
      exact (IsAdicComplete.map_algebraMap_iff Ih M).1
        (hI ▸ T.data.completed_complete hreg)
    · have : Subsingleton M := ⟨fun x y ↦ Subtype.ext (funext fun n ↦ by
        have := Submodule.Quotient.subsingleton_iff.mpr (hzero n)
        exact Subsingleton.elim (x.val n) (y.val n))⟩
      infer_instance
  classical
  change Function.Bijective (AdicCompletion.of Ih ((Fin r ↪o Fin T.vars) → M))
  exact sw330_74_completion_pi_bijective hM

/-- The completion unit identifies the printed envelope complex with the underlying
`S`-complex of its representative over the completed base. -/
theorem envelope_completion_iso
    (hT : T.data.RegularEquations ∨ ∀ n : ℕ, T.data.level (n+1) (n+1) = ⊤) :
    let K := T.complex
    let res := Functor.mapHomologicalComplex
      (ModuleCat.restrictScalars (algebraMap S (AdicCompletion Ih S))) (ComplexShape.up ℕ)
    ∃ e : K ≅ res.obj ((hat).obj K),
      ∀ (r : ℕ) (z : K.X r), e.hom.f r z = AdicCompletion.of Ih (K.X r) z := by
  intro K res
  let u : K ⟶ res.obj ((hat).obj K) :=
    { f := fun r ↦ ModuleCat.ofHom (X := K.X r) (Y := (res.obj ((hat).obj K)).X r)
        { toFun := AdicCompletion.of Ih (K.X r)
          map_add' := map_add _
          map_smul' := fun a z ↦ by
            change AdicCompletion.of Ih (K.X r) (a • z) =
              (algebraMap S (AdicCompletion Ih S) a) • AdicCompletion.of Ih (K.X r) z
            rw [IsScalarTower.algebraMap_smul (AdicCompletion Ih S), map_smul] }
      comm' := fun i j _ ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
        AdicCompletion.map_of Ih (K.d i j).hom z) }
  have (r : ℕ) : IsIso (u.f r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective (AdicCompletion.of Ih (K.X r))
    exact sw330_74_envelope_completion_bijective T hT r
  let := HomologicalComplex.Hom.isIso_of_components u
  exact ⟨asIso u, fun _ _ ↦ rfl⟩

end Completion

/-- Paper: Complete Proposition A.3.3.15, p. 477. Restriction of completed forms is the
evaluation at precision `(1,1)`, the first component of the compatible family. Every class of a
completed form admits polynomial representatives at that precision, and every such choice gives
the same value by applying the reduced augmentation to coefficients and differentials. -/
theorem existsUnique_specialFibreRestriction (hT : T.data.RegularEquations ∨ Subsingleton R) :
    let K := T.complex
    let u := fun r (z : K.X r) ↦
      (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app
        (ADII.ToricPresentation.hCompletion.obj (K.X r))
        (AdicCompletion.of Ih (K.X r) z)
    ∃! ρ : (red).obj ((hat).obj K) ⟶ Ω₀,
      (∀ r (x : ((red).obj ((hat).obj K)).X r),
        ∃ (z : K.X r) (b : (Fin r ↪o Fin T.vars) → P[T.vars]),
          x = u r z ∧ ∀ J, (z J).val 0 = (T.coeff (b J)).val 0) ∧
      ∀ r (z : K.X r) (b : (Fin r ↪o Fin T.vars) → P[T.vars]),
        (∀ J, (z J).val 0 = (T.coeff (b J)).val 0) →
        ρ.f r (u r z) = ∑ J, f₀ (b J) • exteriorPower.ιMulti R₀ r
          (fun j ↦ KaehlerDifferential.D ℤ R₀ (f₀ (MvPolynomial.X (J j)))) := by sorry

/-- Paper: Complete Proposition A.3.3.15, p. 477. The cochain map induced by restriction to
the closed subscheme on the special fibre of the completed envelope. -/
def specialFibreRestriction (hT : T.data.RegularEquations ∨ Subsingleton R) :
    (red).obj ((hat).obj T.complex) ⟶ Ω₀ :=
  (T.existsUnique_specialFibreRestriction hT).exists.choose

/-- The map is the unique finite-level evaluation on completed forms. -/
theorem specialFibreRestriction_def (hT : T.data.RegularEquations ∨ Subsingleton R) :
    T.specialFibreRestriction hT = (T.existsUnique_specialFibreRestriction hT).exists.choose :=
  by rfl

/-- Paper: Complete Proposition A.3.3.15, p. 477. The value of restriction on an arbitrary
special-fibre class is the pullback of its polynomial representatives at precision `(1,1)`
along the reduced augmentation. -/
theorem specialFibreRestriction_apply (hT : T.data.RegularEquations ∨ Subsingleton R)
    (r : ℕ) (z : T.complex.X r) (b : (Fin r ↪o Fin T.vars) → P[T.vars])
    (hb : ∀ J, (z J).val 0 = (T.coeff (b J)).val 0) :
    (T.specialFibreRestriction hT).f r
      ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app
        (ADII.ToricPresentation.hCompletion.obj (T.complex.X r))
        (AdicCompletion.of Ih (T.complex.X r) z)) =
      ∑ J, f₀ (b J) • exteriorPower.ιMulti R₀ r
        (fun j ↦ KaehlerDifferential.D ℤ R₀ (f₀ (MvPolynomial.X (J j)))) := by
  exact (T.existsUnique_specialFibreRestriction hT).exists.choose_spec.2 r z b hb

end PolynomialPresentation

namespace StandardEtale

variable {d : ℕ} (p α : Polynomial P[d])
local notation "B" => P[d]
local notation "A" => P[d+2]
local notation "a₀" => AdjoinRoot.mk p α
local notation "R" => Localization.Away a₀

/-- Paper: Complete Proposition A.3.3.15, p. 477. On the special fibre the derived inverse
of the comparison section for the augmented standard étale presentation is the map obtained
by restriction along the reduced augmentation. This includes the zero localization. -/
theorem comparison_specialFibre (hp : p.Monic)
    (hunit : IsUnit (algebraMap (AdjoinRoot p) R (AdjoinRoot.mk p p.derivative)))
    (g : Chart S R d) (hg : g.map = IsScalarTower.toAlgHom S B R) :
    ∃ (V : Presentation A R) (t : ∀ i : Fin (d+2), V.lambda.IsLine (MvPolynomial.X i)),
      let T : PolynomialPresentation R := ⟨d+2, V, t⟩
      let X : AffineChart := ⟨CommAlgCat.of S R, d, g⟩
      List.ofFn V.equation = equations p α ∧
      V.ε = MvPolynomial.aeval (Fin.addCases (fun i : Fin d ↦ algebraMap B R (MvPolynomial.X i))
        ![algebraMap (AdjoinRoot p) R (AdjoinRoot.root p), IsLocalization.Away.invSelf a₀]) ∧
      V.ε.comp (Graph.left d 2) = g.map ∧
      (T.data.RegularEquations ∨ ∀ n : ℕ, T.data.level (n+1) (n+1) = ⊤) ∧
      ∃ (hT : T.data.RegularEquations ∨ Subsingleton R) (j : g.complex ⟶ T.complex),
        ((∃ (F : FramedPresentation g) (e : F.toPolynomialPresentation = T),
          (∀ i, (F.coord i).val = i.val) ∧
          j = F.j ≫ eqToHom (congrArg PolynomialPresentation.complex e)) ∨
          (Subsingleton R ∧ j = 0)) ∧
        QuasiIso j ∧
        ∃ hj : IsIso (overHat.map j),
          letI := hj
          let K := (hat).obj T.complex
          let D := Lred
          IsIso (D.comparison.app (K.extend emb)) ∧
          D.functor.map (inv (overHat.map j)) ≫ X.specialFibre =
            D.comparison.app (K.extend emb) ≫
              DerivedCategory.Q.map
                ((HomologicalComplex.mapHomologicalComplexExtendIso E K emb).inv ≫
                  HomologicalComplex.extendMap (T.specialFibreRestriction hT) emb) := by sorry

section WitnessHelpers

variable {Q : Type} [CommRing Q] [Algebra S Q] {n : ℕ} {g : Chart S Q n}

/-- Transport the framed equations and augmentation along the equality of polynomial presentations. -/
private theorem sw2059_frame_transport (F : FramedPresentation g)
    (T : PolynomialPresentation Q) (hT : F.toPolynomialPresentation = T) :
    let e := congrArg PolynomialPresentation.vars hT
    List.ofFn (fun i ↦ MvPolynomial.rename (Fin.cast e) (F.data.equation i)) =
      List.ofFn T.data.equation ∧
    ∀ i : Fin T.vars,
      F.data.ε (MvPolynomial.X (Fin.cast e.symm i)) = T.data.ε (MvPolynomial.X i) := by
  subst T
  exact ⟨by simp only [Fin.cast_refl, MvPolynomial.rename_id_apply], fun _ ↦ rfl⟩

/-- Restrict the degree-one basis form with coefficient one. -/
private theorem sw2059_single_restriction (T : PolynomialPresentation Q)
    (hT : T.data.RegularEquations ∨ Subsingleton Q) (i : Fin T.vars) :
    let u := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app
      (ADII.ToricPresentation.hCompletion.obj (T.complex.X 1))
      (AdicCompletion.of Ih (T.complex.X 1)
        (fun J ↦ if J 0 = i then T.coeff 1 else 0))
    (T.specialFibreRestriction hT).f 1 u =
      exteriorPower.ιMulti (Q ⧸ hIdeal Q) 1 (fun _ ↦
        KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk (hIdeal Q) (T.data.ε (MvPolynomial.X i)))) := by
  intro u
  let z : T.complex.X 1 := fun J ↦ if J 0 = i then T.coeff 1 else 0
  let b : (Fin 1 ↪o Fin T.vars) → P[T.vars] := fun J ↦ if J 0 = i then 1 else 0
  have hb (J : Fin 1 ↪o Fin T.vars) : (z J).val 0 = (T.coeff (b J)).val 0 := by
    by_cases h : J 0 = i
    · simp only [z, b, h, ite_true]
    · simp only [z, b, h, ite_false, PolynomialPresentation.coeff, zero_smul, map_zero]
  let I : Fin 1 ↪o Fin T.vars := OrderEmbedding.ofStrictMono (fun _ ↦ i)
    (fun j k hjk ↦ False.elim (by omega))
  have hI : I 0 = i := rfl
  refine (T.specialFibreRestriction_apply hT 1 z b hb).trans ?_
  rw [Finset.sum_eq_single I]
  · have h' (j : Fin 1) : I j = i := by rw [Fin.eq_zero j, hI]
    simp only [b, hI, ite_true, map_one, one_smul, h']
    rfl
  · intro J _ hJ
    have hne : J 0 ≠ i := by
      intro h
      apply hJ
      ext j
      rw [Fin.eq_zero j, h, hI]
    simp only [b, hne, ite_false, map_zero, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ I)).elim

/-- The map to the polynomial line detects the first differential, and the
differential of a coordinate specializing to one vanishes. -/
private theorem sw2059_witness_values (T : PolynomialPresentation Q)
    (hT : T.data.RegularEquations ∨ Subsingleton Q) (i j : Fin T.vars)
    (θ : (Q ⧸ hIdeal Q) →+* MvPolynomial (Fin 1) ℤ)
    (hi : θ (Ideal.Quotient.mk (hIdeal Q) (T.data.ε (MvPolynomial.X i))) = MvPolynomial.X 0)
    (hj : T.data.ε (MvPolynomial.X j) = 1) :
    let u := fun k : Fin T.vars ↦ (ModuleCat.extendRestrictScalarsAdj.{0,0,0}
      ADII.completedBaseAug).unit.app
      (ADII.ToricPresentation.hCompletion.obj (T.complex.X 1))
      (AdicCompletion.of Ih (T.complex.X 1)
        (fun J ↦ if J 0 = k then T.coeff 1 else 0))
    (T.specialFibreRestriction hT).f 1 (u i) ≠ 0 ∧
      (T.specialFibreRestriction hT).f 1 (u j) = 0 := by
  intro u
  constructor
  · intro h
    have hw : exteriorPower.ιMulti (Q ⧸ hIdeal Q) 1 (fun _ ↦
        KaehlerDifferential.D ℤ (Q ⧸ hIdeal Q)
          (Ideal.Quotient.mk (hIdeal Q) (T.data.ε (MvPolynomial.X i)))) =
        (0 : ⋀[Q ⧸ hIdeal Q]^1 (Ω[Q ⧸ hIdeal Q⁄ℤ])) :=
      (sw2059_single_restriction T hT i).symm.trans h
    have hd := congrArg (exteriorPower.oneEquiv (Q ⧸ hIdeal Q)
      (Ω[Q ⧸ hIdeal Q⁄ℤ])) hw
    rw [exteriorPower.oneEquiv_ιMulti, map_zero] at hd
    let Q₀ := Q ⧸ hIdeal Q
    let Z := MvPolynomial (Fin 1) ℤ
    let : Algebra Q₀ Z := θ.toAlgebra
    let : IsScalarTower ℤ Q₀ Z := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
    let x : Q₀ := Ideal.Quotient.mk (hIdeal Q) (T.data.ε (MvPolynomial.X i))
    have hd' : KaehlerDifferential.D ℤ Q₀ x = 0 := hd
    have h' := congrArg (KaehlerDifferential.map ℤ ℤ Q₀ Z) hd'
    rw [KaehlerDifferential.map_D, map_zero] at h'
    change KaehlerDifferential.D ℤ Z (θ x) = 0 at h'
    rw [hi] at h'
    let δ : Derivation ℤ Z Z := MvPolynomial.pderiv 0
    have h'' := congrArg δ.liftKaehlerDifferential h'
    rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at h''
    exact one_ne_zero ((MvPolynomial.pderiv_X_self (0 : Fin 1)).symm.trans h'')
  · refine (sw2059_single_restriction T hT j).trans ?_
    change exteriorPower.ιMulti (Q ⧸ hIdeal Q) 1 (fun _ ↦
      KaehlerDifferential.D ℤ (Q ⧸ hIdeal Q)
        (Ideal.Quotient.mk (hIdeal Q) (T.data.ε (MvPolynomial.X j)))) =
      (0 : ⋀[Q ⧸ hIdeal Q]^1 (Ω[Q ⧸ hIdeal Q⁄ℤ]))
    rw [hj, map_one, Derivation.map_one_eq_zero]
    exact (exteriorPower.ιMulti (Q ⧸ hIdeal Q) 1).map_coord_zero 0 rfl

/-- Evaluation at q = 1 and Z = x gives a map from the special fibre of
the localized polynomial line to the ordinary polynomial line. -/
private theorem sw2059_line_reduction :
    let p := Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1) : P[1])
    let α := (1 : Polynomial P[1])
    let Rline := Localization.Away (AdjoinRoot.mk p α)
    ∃ θ : (Rline ⧸ hIdeal Rline) →+* MvPolynomial (Fin 1) ℤ,
      θ (Ideal.Quotient.mk (hIdeal Rline)
        (algebraMap (AdjoinRoot p) Rline (AdjoinRoot.root p))) = MvPolynomial.X 0 := by
  intro p α Rline
  let B₁ := P[1]
  let Z₁ := MvPolynomial (Fin 1) ℤ
  have ha : AdjoinRoot.mk p α = 1 := map_one _
  let ev : B₁ →+* Z₁ := MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))
  have heX : ev (MvPolynomial.X 0) = MvPolynomial.X 0 :=
    MvPolynomial.map_X (Polynomial.evalRingHom (1 : ℤ)) 0
  have hroot : p.eval₂ ev (MvPolynomial.X 0) = 0 := by
    rw [show p = Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1)) from rfl,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, heX, sub_self]
  let σ : AdjoinRoot p →+* Z₁ := AdjoinRoot.lift ev (MvPolynomial.X 0) hroot
  have hσ : IsUnit (σ (AdjoinRoot.mk p α)) := by rw [ha, map_one]; exact isUnit_one
  let τ : Rline →+* Z₁ := IsLocalization.Away.lift (AdjoinRoot.mk p α) hσ
  have hτ (b : AdjoinRoot p) : τ (algebraMap (AdjoinRoot p) Rline b) = σ b :=
    IsLocalization.Away.lift_eq _ _ b
  have hτh : τ (algebraMap S Rline ADII.h) = 0 := by
    rw [IsScalarTower.algebraMap_apply S (AdjoinRoot p) Rline, hτ,
      IsScalarTower.algebraMap_apply S B₁ (AdjoinRoot p), AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of, MvPolynomial.algebraMap_eq]
    have heC : ev (MvPolynomial.C ADII.h) =
        MvPolynomial.C ((Polynomial.evalRingHom (1 : ℤ)) ADII.h) :=
      MvPolynomial.map_C _ _
    rw [heC]
    simp only [Polynomial.coe_evalRingHom, ADII.h, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, map_zero]
  have hker : hIdeal Rline ≤ RingHom.ker τ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hτh
  let π := Ideal.Quotient.mk (hIdeal Rline)
  let θ : (Rline ⧸ hIdeal Rline) →+* Z₁ := Ideal.Quotient.lift (hIdeal Rline) τ
    (fun x hx ↦ RingHom.mem_ker.mp (hker hx))
  have hθ : θ (π (algebraMap (AdjoinRoot p) Rline (AdjoinRoot.root p))) = MvPolynomial.X 0 := by
    rw [Ideal.Quotient.lift_mk, hτ, AdjoinRoot.lift_root]
  exact ⟨θ, hθ⟩

end WitnessHelpers

/-- For `P(Z) = Z − x₁` and `α = 1` over the polynomial line, the augmented equations
are proper and regular. The same restriction sends `dZ` to a nonzero form and kills `dU`. -/
theorem comparison_specialFibre_witness :
    let p := Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1) : P[1])
    let α := (1 : Polynomial P[1])
    let Rline := Localization.Away (AdjoinRoot.mk p α)
    Nontrivial (Rline ⧸ hIdeal Rline) ∧ p.Monic ∧
    IsUnit (algebraMap (AdjoinRoot p) Rline (AdjoinRoot.mk p p.derivative)) ∧
    ∃ (g : Chart S Rline 1) (F : FramedPresentation g),
      g.map = IsScalarTower.toAlgHom S P[1] Rline ∧
      ∃ e : F.vars = 3,
        List.ofFn (fun i ↦ MvPolynomial.rename (Fin.cast e) (F.data.equation i)) = equations p α ∧
        F.data.ε (MvPolynomial.X (Fin.cast e.symm 1)) =
          algebraMap (AdjoinRoot p) Rline (AdjoinRoot.root p) ∧
        F.data.ε (MvPolynomial.X (Fin.cast e.symm 2)) = 1 ∧
        QuasiIso F.j ∧
        let T := F.toPolynomialPresentation
        let ρ := T.specialFibreRestriction (Or.inl F.regular)
        let u := fun i : Fin 3 ↦
          (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app
            (ADII.ToricPresentation.hCompletion.obj (T.complex.X 1))
            (AdicCompletion.of Ih (T.complex.X 1)
              (fun J ↦ if J 0 = Fin.cast e.symm i then T.coeff 1 else 0))
        ρ.f 1 (u 1) ≠ 0 ∧ ρ.f 1 (u 2) = 0 := by
  intro p α Rline
  let B₁ := P[1]
  have hp : p.Monic := Polynomial.monic_X_sub_C _
  have hd : p.derivative = 1 := by
    simp only [p, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
  have ha : AdjoinRoot.mk p α = 1 := map_one _
  have hunit : IsUnit (algebraMap (AdjoinRoot p) Rline (AdjoinRoot.mk p p.derivative)) := by
    have h1 : AdjoinRoot.mk p p.derivative = 1 := by rw [hd, map_one]
    exact (h1.symm ▸ (isUnit_one : IsUnit (1 : AdjoinRoot p))).map (algebraMap (AdjoinRoot p) Rline)
  let π := Ideal.Quotient.mk (hIdeal Rline)
  obtain ⟨θ, hθ⟩ := sw2059_line_reduction
  have hR₀ : Nontrivial (Rline ⧸ hIdeal Rline) := ⟨⟨0, 1, fun h ↦ zero_ne_one
    ((map_zero θ).symm.trans ((congrArg θ h).trans (map_one θ)))⟩⟩
  let : Nontrivial Rline := (Ideal.Quotient.mk_surjective (I := hIdeal Rline)).nontrivial
  let pair : StandardEtalePair B₁ := ⟨p, hp, α, 1, 0, 0, by rw [hd, one_mul, mul_zero, add_zero, pow_zero]⟩
  have hEt : Algebra.Etale B₁ Rline := Algebra.Etale.of_equiv pair.equivAwayAdjoinRoot
  have hSm : Algebra.Smooth S Rline := Algebra.Smooth.comp S B₁ Rline
  let g : Chart S Rline 1 := ⟨inferInstance, inferInstance, hSm,
    IsScalarTower.toAlgHom S B₁ Rline, RingHom.etale_algebraMap.mpr hEt⟩
  have hg : g.map = IsScalarTower.toAlgHom S B₁ Rline := rfl
  obtain ⟨V, t, F, heq, hz, hu, -, hF, -, hq⟩ :=
    comparison p α hp hunit g (fun _ ↦ rfl)
  let T : PolynomialPresentation Rline := ⟨3, V, t⟩
  let e := congrArg PolynomialPresentation.vars hF
  have htrans := sw2059_frame_transport F T hF
  have heq' : List.ofFn (fun i ↦ MvPolynomial.rename (Fin.cast e) (F.data.equation i)) =
      equations p α := htrans.1.trans heq
  have hz' : F.data.ε (MvPolynomial.X (Fin.cast e.symm 1)) =
      algebraMap (AdjoinRoot p) Rline (AdjoinRoot.root p) := (htrans.2 1).trans hz
  have hu' : F.data.ε (MvPolynomial.X (Fin.cast e.symm 2)) = 1 := by
    refine (htrans.2 2).trans ?_
    have hA : algebraMap (AdjoinRoot p) Rline (AdjoinRoot.mk p α) = 1 :=
      (congrArg (algebraMap (AdjoinRoot p) Rline) ha).trans (map_one _)
    rw [hA, mul_one] at hu
    exact hu
  refine ⟨hR₀, hp, hunit, g, F, hg, e, heq', hz', hu', hq, ?_⟩
  exact sw2059_witness_values F.toPolynomialPresentation (Or.inl F.regular)
    (Fin.cast e.symm 1) (Fin.cast e.symm 2) θ
    ((congrArg (fun x : Rline ↦ θ (π x)) hz').trans hθ) hu'

end StandardEtale
end Masullo.ADI
