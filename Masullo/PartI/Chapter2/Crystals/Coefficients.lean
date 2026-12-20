module

public import Masullo.PartI.Chapter2.Crystals.Newton
public import Masullo.PartI.Chapter2.Crystals.Stratifications
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Envelope
import Masullo.PartI.Chapter2.Crystals.Coefficients_Imports

/-! The coefficient algebra `A = lim_r A_r`, the limit `M = lim_r M_r` of a system of modules,
and the `q`-connections on `M` (Complete §I.2.2.2, equation (I.2.2.2.4) and Definition I.2.2.3.1, pp. 59–60). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve Hab

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- The polynomial presentation of the first position of a label `(U, V)`. -/
@[expose] def labelPresentation (ℓ : Label R) :=
  stage (R.obj ℓ.chart) ℓ.generators

/-- Paper: Complete §I.2.2.2, p. 59. The completed algebra `A = lim_r A_r` with
`A_r = B^0_{U,V,r}`, as the `h`-factorial envelope of `B^0_V` (`OrderRing.GHEquiv`, Complete
Theorem I.1.4.2.1). -/
@[expose] def coeffA (ℓ : Label R) : CommAlgCat.{0} Habiro :=
  ToricPresentation.habiroEnvelope ((labelPresentation ℓ).blocks 0)

/-- The `i`-th variable `X_i ∈ B^0_V` of the label, in its image in `A`. -/
@[expose] def coeffX (ℓ : Label R) (i : Fin ℓ.generators.val.card) : coeffA ℓ :=
  ToricPresentation.toHabiroEnvelope ((labelPresentation ℓ).blocks 0)
    (varB (labelPresentation ℓ) 0 0 i)

/-- Paper: Complete §I.2.2.2, p. 59. The module `M_r` of the system at the chart `(U, V, r)`. -/
@[expose] def systemModule (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)
    (r : ℕ+) : ModuleCat.{0} ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) :=
  M.obj (Opposite.op ⟨ℓ, r⟩)

/-- Paper: Complete §I.2.2.2, p. 59. The projection `A → A_r = B^0_{U,V,r}`, through the
identification of the completion with the limit of the quotients by the `G_r`
(`OrderRing.GHEquiv`). -/
@[expose] def coeffProj (ℓ : Label R) (r : ℕ+) :
    coeffA ℓ →+* ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) :=
  (Pi.evalRingHom _ r.val).comp ((Subring.subtype _).comp
    ((labelPresentation ℓ).blocks 0).fractional.GHEquiv.symm.toRingHom)

variable (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)

/-- The arrow `(U, V, r) → (U, V, s)` of charts for `r ≤ s`. -/
@[expose] def precisionHom {r s : ℕ+} (h : r ≤ s) : (⟨ℓ, r⟩ : Chart R) ⟶ ⟨ℓ, s⟩ :=
  ⟨(𝟙 ℓ : ℓ ⟶ ℓ), h⟩

/-- The base change map `M_s → M_r` of the system, as a function (the restriction of the
presheaf of modules along the reduction of precision `G_s ⊆ G_r`). -/
@[expose] def systemTrans {r s : ℕ+} (h : r ≤ s) (x : systemModule M ℓ s) : systemModule M ℓ r :=
  (M.map (precisionHom ℓ h).op).hom x

/-- Paper: Complete §I.2.2.2, p. 59. The standing hypotheses of the fixed presentation `(U, V)` of
Lemma I.2.2.2.2: "a system of finite projective `A_r`-modules `M_r` with the base change
isomorphisms in `r`" (no common generation bound is assumed). The field `fp` asks each `M_r` to
be finite projective over `A_r`; the field `bc` asks the base change map
`A_r ⊗_{A_s} M_s → M_r` of every reduction `r ≤ s` of precision to be an isomorphism.

This is a **local** hypothesis at one label `ℓ`: the printed lemma and Definition I.2.2.3.1 fix
`(U, V)`, so Cartesian transport along changes of presentation (part of the global
`finiteCartesian` condition) is not needed. Without it the lemma fails (cyclotomic torsion
`M_r = A_r/(q+1)` is a degree zero module presheaf on which `t_2` kills the compatible class of
`1`). Global systems supply it by `TowerAt.of_finiteCartesian`. -/
structure TowerAt : Prop where
  fp : ∀ r : ℕ+, Module.Finite ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) (systemModule M ℓ r) ∧
    Module.Projective ((chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)) (systemModule M ℓ r)
  bc : ∀ {r s : ℕ+} (h : r ≤ s),
    IsIso (((ModuleCat.extendRestrictScalarsAdj
      ((chartRings0 R).map (precisionHom ℓ h).op).hom).homEquiv
        (systemModule M ℓ s) (systemModule M ℓ r)).symm
          (M.map (precisionHom ℓ h).op))

/-- A finite locally free Cartesian module on the chart diagram gives the local tower
hypothesis at every label (the converse is false: transport along changes of label is extra). -/
theorem TowerAt.of_finiteCartesian {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (hM : finiteCartesian (chartRings0 R) M) (ℓ : Label R) : TowerAt M ℓ :=
  ⟨fun r => hM.2 (Opposite.op ⟨ℓ, r⟩), fun h => hM.1 (precisionHom ℓ h).op⟩

/-- Non-vacuity of `TowerAt`: the structure sheaf (tensor unit) satisfies the local tower
hypothesis at every label. -/
theorem TowerAt.unit (ℓ : Label R) :
    TowerAt (PresheafOfModulesOfCommRing.unit (chartRings0 R)) ℓ :=
  TowerAt.of_finiteCartesian (unit_cartesian (chartRings0 R)) ℓ

/-- The product `∏_r M_r`, a module over `A` through the projections `A → A_r`. -/
@[expose] def SystemProd : Type := ∀ r : ℕ+, systemModule M ℓ r

instance instAddCommGroupSystemProd : AddCommGroup (SystemProd M ℓ) :=
  inferInstanceAs (AddCommGroup (∀ r : ℕ+, systemModule M ℓ r))

instance instModuleSystemProd : Module (coeffA ℓ) (SystemProd M ℓ) :=
  Module.compHom (∀ r : ℕ+, systemModule M ℓ r)
    (RingHom.pi fun r : ℕ+ => coeffProj ℓ r)

/-- Paper: Complete §I.2.2.2, equation (I.2.2.2.4), p. 59. The compatible families
`(v_r)_r` with `v_r = (image of v_s)` for `r ≤ s`. -/
@[expose] def systemCompat (v : SystemProd M ℓ) : Prop :=
  ∀ {r s : ℕ+} (h : r ≤ s), v r = systemTrans M ℓ h (v s)

theorem systemCompat_add {v w : SystemProd M ℓ} (hv : systemCompat M ℓ v)
    (hw : systemCompat M ℓ w) : systemCompat M ℓ (v + w) := by
  intro r s h
  calc
    (v + w) r = systemTrans M ℓ h (v s) + systemTrans M ℓ h (w s) :=
      congrArg₂ (· + ·) (hv h) (hw h)
    _ = systemTrans M ℓ h ((v + w) s) :=
      ((M.map (precisionHom ℓ h).op).hom.map_add (v s) (w s)).symm

theorem systemCompat_zero : systemCompat M ℓ (0 : SystemProd M ℓ) := by
  intro r s h
  exact (M.map (precisionHom ℓ h).op).hom.map_zero.symm

section

open scoped Simplicial

private theorem cc329_coeffProj_precision {r s : ℕ+} (h : r ≤ s) (a : coeffA ℓ) :
    ((chartRings0 R).map (precisionHom ℓ h).op).hom (coeffProj ℓ s a) = coeffProj ℓ r a := by
  let U := (labelPresentation ℓ).blocks 0
  let z : U.fractional.GSystem.limit := U.fractional.GHEquiv.symm a
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val s.val)
  have hr := U.fractional.GSystem.compat z ((PNat.coe_le_coe _ _).mpr h)
  rw [← hx, Ideal.Quotient.factor_mk] at hr
  have hs_res : (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R).res x = coeffProj ℓ s a := hx
  have hr_res : (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R).res x = coeffProj ℓ r a := hr
  rw [← hs_res, ← hr_res]
  exact Index.ringMap_precision ℓ ⦋0⦌ h x

end

/-- The transition maps are linear over the reductions of `A`: `A → A_s → A_r`. -/
theorem systemCompat_smul (a : coeffA ℓ) {v : SystemProd M ℓ} (hv : systemCompat M ℓ v) :
    systemCompat M ℓ (a • v) := by
  intro r s h
  have hsmul :
      systemTrans M ℓ h (coeffProj ℓ s a • v s) =
        ((chartRings0 R).map (precisionHom ℓ h).op).hom (coeffProj ℓ s a) •
          systemTrans M ℓ h (v s) :=
    M.map_smul (precisionHom ℓ h).op (coeffProj ℓ s a) (v s)
  rw [cc329_coeffProj_precision ℓ h a, ← hv h] at hsmul
  exact hsmul.symm

/-- Paper: Complete §I.2.2.2, equation (I.2.2.2.4), p. 59. The limit
`M = lim_r M_r` of a system of finite projective `A_r`-modules with base change isomorphisms,
as a module over `A = lim_r A_r`. -/
@[expose] def Mlim : Submodule (coeffA ℓ) (SystemProd M ℓ) where
  carrier := {v | systemCompat M ℓ v}
  add_mem' hv hw := systemCompat_add M ℓ hv hw
  zero_mem' := systemCompat_zero M ℓ
  smul_mem' a _ hv := systemCompat_smul M ℓ a hv

theorem mem_Mlim_iff (v : SystemProd M ℓ) : v ∈ Mlim M ℓ ↔ systemCompat M ℓ v := Iff.rfl

/-! ### `q`-connections -/

/-- The image in `A` of a scalar `s ∈ S = ℤ[q]` (through `ℋ`). -/
@[expose] def coeffScalar (s : S) : coeffA ℓ := algebraMap Habiro (coeffA ℓ) (algebraMap S Habiro s)

/-- Paper: Complete §I.2.2.3, p. 59. The Jackson operator `∂_{q,i}` on `A`. -/
@[expose] def coeffPartial (i : Fin ℓ.generators.val.card) : coeffA ℓ →ₗ[Habiro] coeffA ℓ :=
  envelopePartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin (0 + 1)), i))

/-- The element `h X_i ∈ A`. -/
@[expose] def coeffHX (i : Fin ℓ.generators.val.card) : coeffA ℓ :=
  ToricPresentation.toHabiroEnvelope ((labelPresentation ℓ).blocks 0)
    (algebraMap P[(0 + 1) * ℓ.generators.val.card] _
      (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin (0 + 1)), i))))

/-- Paper: Complete §I.2.2.3, p. 59. The substitution `σ_i : X_i ↦ q X_i` on `A`, written as
`σ_i(f) = f + h X_i ∂_{q,i} f` (the Jackson operator is `∂_{q,i} f = (σ_i f − f)/((q−1)X_i)`).

Deviation: the paper defines `σ_i` as the substitution; it is realized here by the equivalent
formula, which is the form in which the twisted Leibniz rule of
`Masullo.ADII.Scholze.RelativeNerve.envelopePartial_mul` is available. -/
@[expose] def coeffSigma (i : Fin ℓ.generators.val.card) (f : coeffA ℓ) : coeffA ℓ :=
  f + coeffHX ℓ i * coeffPartial ℓ i f

theorem coeffSigma_def (i : Fin ℓ.generators.val.card) (f : coeffA ℓ) :
    coeffSigma ℓ i f = f + coeffHX ℓ i * coeffPartial ℓ i f := rfl

/-- Paper: Complete Definition I.2.2.3.1, p. 60. A flat `q`-connection on the limit
`M = lim_r M_r`: commuting continuous `ℋ`-linear operators `D_i : M → M`, `i ∈ V`, satisfying the
twisted Leibniz rule `D_i(f v) = ∂_{q,i}(f) v + σ_i(f) D_i(v)`. Continuity is with respect to the
topology defined by the projections `M → M_r`: each `M → M_r` of `D_i v` depends only on a
projection `M → M_s`. -/
structure QConnection where
  D : Fin ℓ.generators.val.card → (Mlim M ℓ →+ Mlim M ℓ)
  habiro_linear : ∀ i (c : Habiro) (v : Mlim M ℓ),
    D i (algebraMap Habiro (coeffA ℓ) c • v) = algebraMap Habiro (coeffA ℓ) c • D i v
  continuous : ∀ i (r : ℕ+), ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.1 s = 0 → (D i v).1 r = 0
  commute : ∀ i j v, D i (D j v) = D j (D i v)
  leibniz : ∀ i (f : coeffA ℓ) (v : Mlim M ℓ),
    D i (f • v) = coeffPartial ℓ i f • v + coeffSigma ℓ i f • D i v

variable {M ℓ}

/-- The operator `D_i` as an element of the monoid of additive endomorphisms. -/
@[expose] def QConnection.op (nab : QConnection M ℓ) (i : Fin ℓ.generators.val.card) :
    AddMonoid.End (Mlim M ℓ) := nab.D i

/-- The iterate `D^ν = ∏_i D_i^{ν_i}` of the operators of a connection. -/
@[expose] def QConnection.pow (nab : QConnection M ℓ) (ν : Exps ℓ.generators.val.card) :
    AddMonoid.End (Mlim M ℓ) :=
  (List.ofFn fun i : Fin ℓ.generators.val.card => nab.op i ^ (ν i)).prod

theorem QConnection.pow_def (nab : QConnection M ℓ) (ν : Exps ℓ.generators.val.card) :
    nab.pow ν = (List.ofFn fun i : Fin ℓ.generators.val.card =>
      nab.op i ^ (ν i)).prod := rfl

/-- Paper: Complete Definition I.2.2.3.1, p. 60. A `q`-connection is `h`-factorially
quasi-nilpotent if (i) `D^ν M ⊆ b_ν M` for every multi-index `ν`, and (ii) for `v ∈ M` and
`r ≥ 1` the image of `D^ν(v)/b_ν` in `M_r/d_r M_r` vanishes for all sufficiently large `|ν|`.
Division by `b_ν` is unique, since each cyclotomic factor of `b_ν` acts injectively on `M`
(Lemma I.2.2.2.2); the quotient is quantified as every `w` with `b_ν w = D^ν(v)`. -/
structure QConnection.IsFactorialQN (nab : QConnection M ℓ) : Prop where
  divisible : ∀ (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ),
    ∃ w : Mlim M ℓ, coeffScalar ℓ ν.b • w = nab.pow ν v
  eventually_zero : ∀ (v : Mlim M ℓ) (r : ℕ+), ∃ N : ℕ,
    ∀ (ν : Exps ℓ.generators.val.card), N ≤ ν.deg → ∀ w : Mlim M ℓ,
      coeffScalar ℓ ν.b • w = nab.pow ν v →
        ∃ y : systemModule M ℓ r,
          w.1 r = coeffProj ℓ r (coeffScalar ℓ (dScalar r.val)) • y

end Masullo.Complete.Crystals
