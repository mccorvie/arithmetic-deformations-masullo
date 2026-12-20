module

public import Masullo.PartIV.Chapter1.LocalGlobalDescent
public import Masullo.PartIV.Chapter1.LocalGlobalCoordinates
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Masullo.PartIV.Chapter1.LocalGlobalMaps_Imports

/-! Complete §IV.1.7 (2026-12-13), scalar monodromy and Proposition IV.1.7.1.1, pp. 394–395. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Gab" => Field.absoluteGaloisGroupAbelianization E
local notation "Ehat" => ScalarGlobalCFT.Hat Eˣ
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

open ScalarGlobalCFT

section Monodromy

local notation "Index" => { N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex }

/-- Paper: Complete IV.1.7.1, p. 394. A scalar torsor at a continuous
finite quotient. In the product algebra the pullback along a is evaluation
at a·r, encoding the left diagonal action ([a]x, ar). -/
structure ScalarCover (M : IntegralModel c) (N : Index) where
  Y : Cover M (Z D)
  split : ∀ U : X M (integral D),
    (Y.alg U).obj ≃ₐ[U.test.carrier] (Eˣ ⧸ N.val.toSubgroup → U.test.carrier)
  diagonal : ∀ {U W : X M (integral D)} (f : LocalCompletion.Arrow (Z D) U W)
    (t : (Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup),
    split W (Y.pull f t) r = f.φ.toRingHom (split U t (QuotientGroup.mk f.a * r))

section

@[reducible] private def splitFamily (M : IntegralModel c) (N : Index) : Family M (Z D) where
  alg U :=
    let := N.property
    CommAlgCat.FiniteEtale.of U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)
  pull {_U _W} f :=
    RingHom.pi fun r ↦ f.φ.toRingHom.comp (Pi.evalRingHom _ (QuotientGroup.mk f.a * r))

private theorem splitFamily_pull (N : Index) {U W : X M (integral D)}
    (f : LocalCompletion.Arrow (Z D) U W)
    (t : (Eˣ ⧸ N.val.toSubgroup) → U.test.carrier) (r : Eˣ ⧸ N.val.toSubgroup) :
    (splitFamily M N).pull f t r = f.φ.toRingHom (t (QuotientGroup.mk f.a * r)) := rfl

private theorem splitFamily_cartesian (N : Index) {U W : X M (integral D)}
    (f : LocalCompletion.Arrow (Z D) U W) :
    Cartesian (R := (splitFamily M N).alg U) (S := (splitFamily M N).alg W)
      f ((splitFamily M N).pull f) := by
  classical
  let : N.val.toSubgroup.FiniteIndex := N.property
  let := Fintype.ofFinite (Eˣ ⧸ N.val.toSubgroup)
  let := f.φ.toRingHom.toAlgebra
  let shift : (Eˣ ⧸ N.val.toSubgroup) ≃ (Eˣ ⧸ N.val.toSubgroup) :=
    Equiv.mulLeft (QuotientGroup.mk f.a)
  refine ⟨(Algebra.TensorProduct.piScalarRight U.test.carrier W.test.carrier
    W.test.carrier (Eˣ ⧸ N.val.toSubgroup)).trans (AlgEquiv.piCongrLeft' _ _ shift.symm), ?_⟩
  intro t
  funext r
  change (t (shift r)) • (1 : W.test.carrier) = f.φ.toRingHom (t (shift r))
  exact (Algebra.smul_def (t (shift r)) (1 : W.test.carrier)).trans (mul_one _)

private theorem splitFamily_continuous (N : Index) : (splitFamily M N).ContinuousAction := by
  intro U S t
  let := N.property
  let : DiscreteTopology (Eˣ ⧸ N.val.toSubgroup) :=
    QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  have htop : moduleTopology U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier) =
      (inferInstance : TopologicalSpace ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)) :=
    (eq_moduleTopology U.test.carrier ((Eˣ ⧸ N.val.toSubgroup) → U.test.carrier)).symm
  rw [htop]
  apply continuous_pi
  intro r
  let q : S.group → (Eˣ ⧸ N.val.toSubgroup) := fun a ↦ QuotientGroup.mk a.val.val * r
  have hval : Continuous (fun a : S.group ↦ (a.val.val : Eˣ)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hmk : Continuous (fun a : S.group ↦ (QuotientGroup.mk a.val.val :
      Eˣ ⧸ N.val.toSubgroup)) := QuotientGroup.continuous_mk.comp hval
  have hq : Continuous q := hmk.mul continuous_const
  apply continuous_iff_continuousAt.mpr
  intro a
  refine (S.continuous (t (q a))).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_discrete ({q a} : Set (Eˣ ⧸ N.val.toSubgroup))).preimage hq |>.mem_nhds
    (Set.mem_singleton (q a))] with b hb
  have h : q b = q a := Set.mem_singleton_iff.mp hb
  calc
    _ = (S.act b).φ.toRingHom (t (QuotientGroup.mk (S.act b).a * r)) :=
      splitFamily_pull N (S.act b) t r
    _ = (S.act b).φ.toRingHom (t (q a)) := by
      rw [S.scalar b]
      exact congrArg (fun i ↦ (S.act b).φ.toRingHom (t i)) h

end

/-- Paper: Complete IV.1.7.1, p. 394. Every such finite continuous scalar quotient gives a cover. -/
theorem scalarCover_nonempty (M : IntegralModel c) (N : Index) :
    Nonempty (ScalarCover M N) := by
  refine ⟨{ Y := ⟨splitFamily M N, splitFamily_cartesian N, ?_, ?_, splitFamily_continuous N⟩
            split := fun _ ↦ AlgEquiv.refl
            diagonal := fun f t r ↦ splitFamily_pull N f t r }⟩
  · intro U f ha hφ
    apply RingHom.ext
    intro t
    funext r
    change f.φ.toRingHom (t (QuotientGroup.mk f.a * r)) = t r
    rw [ha, QuotientGroup.mk_one, one_mul, hφ]
    rfl
  · intro U W T f h j ha hφ
    apply RingHom.ext
    intro t
    funext r
    simp only [RingHom.comp_apply, ha, QuotientGroup.mk_mul, mul_assoc, hφ]
    rfl

variable {A : ClosureData D} (p : Points M A)

/-- The integral geometric point underlying the chosen fibre functor. -/
@[expose] def closedPoint : Point M (Z D) := (p.pb.over (barToS D)).over (sToV D)

/-- Paper: Complete IV.1.7.1, p. 394. A sheet labelled r is evaluation
of the split algebra at r, followed by the specified point of the atlas. -/
@[expose] def IsSheet {N : Index} (R : ScalarCover M N) (x : p.integralFiber.obj R.Y)
    (r : Eˣ ⧸ N.val.toSubgroup) : Prop :=
  ∀ t : (R.Y.alg (closedPoint p).x).obj, (closedPoint p).value R.Y x t =
    algebraMap (closedPoint p).x.test.carrier (closedPoint p).Ω (R.split _ t r)

/-- Each sheet has exactly one point over the specified geometric point. -/
theorem sheet_existsUnique {N : Index} (R : ScalarCover M N) (r : Eˣ ⧸ N.val.toSubgroup) :
    ∃! x, IsSheet p R x r := by
  let z := closedPoint p
  let ev : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω :=
    (Algebra.ofId z.x.test.carrier z.Ω).comp
      ((Pi.evalAlgHom z.x.test.carrier (fun _ ↦ z.x.test.carrier) r).comp
        (R.split z.x).toAlgHom)
  refine ⟨ev, ?_, ?_⟩
  · intro t
    rfl
  · intro y hy
    exact AlgHom.ext hy

section

private theorem algHom_pi_exists_eval {ι R L : Type*} [Finite ι] [CommRing R]
    [Field L] [Algebra R L] (f : (ι → R) →ₐ[R] L) :
    ∃ r, ∀ t, f t = algebraMap R L (t r) := by
  let P : PrimeSpectrum (ι → R) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  have hmem : t - algebraMap R (ι → R) (t r) ∈ P.asIdeal := by
    rw [← hQ]
    change (Pi.evalRingHom (fun _ : ι ↦ R) r) (t - algebraMap R (ι → R) (t r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (t r)).symm ▸ Q.asIdeal.zero_mem
  change f (t - algebraMap R (ι → R) (t r)) = 0 at hmem
  rwa [map_sub, f.commutes, sub_eq_zero] at hmem

private theorem sheet_labels_eq {N : Index} {R : ScalarCover M N}
    {x : p.integralFiber.obj R.Y} {r s : Eˣ ⧸ N.val.toSubgroup}
    (hr : IsSheet p R x r) (hs : IsSheet p R x s) : r = s := by
  classical
  by_contra h
  let t := (R.split (closedPoint p).x).symm
    (Pi.single r (1 : (closedPoint p).x.test.carrier))
  have he := (hr t).symm.trans (hs t)
  simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
    map_one, map_zero] at he
  exact one_ne_zero he

private theorem sheet_label_exists {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : ∃ r, IsSheet p R x r := by
  let := N.property
  let z := closedPoint p
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  obtain ⟨r, hr⟩ := algHom_pi_exists_eval (f.comp (R.split z.x).symm.toAlgHom)
  refine ⟨r, fun t ↦ ?_⟩
  calc
    (closedPoint p).value R.Y x t = f t := rfl
    _ = _ := by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
        hr (R.split z.x t)

private def sheetLabel {N : Index} (R : ScalarCover M N) (x : p.integralFiber.obj R.Y) :
    Eˣ ⧸ N.val.toSubgroup := (sheet_label_exists p R x).choose

private theorem sheetLabel_spec {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : IsSheet p R x (sheetLabel p R x) :=
  (sheet_label_exists p R x).choose_spec

private theorem sheet_action_natural {N L : Index} (R : ScalarCover M N) (S : ScalarCover M L)
    (q : (Eˣ ⧸ N.val.toSubgroup) → (Eˣ ⧸ L.val.toSubgroup))
    (hq : ∀ (a : Eˣ) r, q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r)
    (γ : Aut p.integralFiber) {x : p.integralFiber.obj R.Y} {y : p.integralFiber.obj S.Y}
    {r : Eˣ ⧸ N.val.toSubgroup} (hx : IsSheet p R x r) (hy : IsSheet p S y (q r)) :
    sheetLabel p S (γ.asIso.hom.app S.Y y) = q (sheetLabel p R (γ.asIso.hom.app R.Y x)) := by
  let app (U : X M (integral D)) : (S.Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    (R.split U).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (q i)).comp
        (S.split U).toAlgHom)
  have happ (U : X M (integral D)) (t : (S.Y.alg U).obj) (i : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) i = S.split U t (q i) :=
    congrFun ((R.split U).apply_symm_apply _) i
  let f : R.Y ⟶ S.Y := ⟨app, fun {U W} a t ↦ by
    apply (R.split W).injective
    funext i
    calc
      _ = S.split W (S.Y.pull a t) (q i) := happ W _ i
      _ = a.φ.toRingHom (S.split U t (QuotientGroup.mk a.a * q i)) := S.diagonal a t (q i)
      _ = a.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk a.a * i)) :=
        congrArg a.φ.toRingHom ((congrArg (S.split U t) (hq a.a i)).symm.trans (happ U t _).symm)
      _ = _ := (R.diagonal a (app U t) i).symm⟩
  have hmap (v : p.integralFiber.obj R.Y) {i : Eˣ ⧸ N.val.toSubgroup}
      (hi : IsSheet p R v i) : IsSheet p S (p.integralFiber.map f v) (q i) := by
    intro t
    calc
      (closedPoint p).value S.Y (p.integralFiber.map f v) t =
          (closedPoint p).value R.Y v (app (closedPoint p).x t) := rfl
      _ = _ := (hi _).trans (congrArg (algebraMap _ _) (happ _ t i))
  obtain ⟨z, _, hz⟩ := sheet_existsUnique p S (q r)
  have he : p.integralFiber.map f x = y := (hz _ (hmap x hx)).trans (hz _ hy).symm
  have hn := γ.asIso.hom.naturality_apply f x
  change γ.asIso.hom.app S.Y (p.integralFiber.map f x) =
    p.integralFiber.map f (γ.asIso.hom.app R.Y x) at hn
  rw [he] at hn
  apply sheet_labels_eq p (sheetLabel_spec p S _)
  rw [hn]
  exact hmap _ (sheetLabel_spec p R _)

end

/-- Paper: Complete IV.1.7.1, p. 394. All translation permutations together
determine a unique continuous scalar homomorphism. -/
theorem existsUnique_theta :
    ∃! θ : Aut p.integralFiber →ₜ* Ehat,
      ∀ (N : Index) (R : ScalarCover M N) γ x r, IsSheet p R x r →
        IsSheet p R (γ.asIso.hom.app R.Y x) ((θ γ).val N * r) := by
  let R (N : Index) : ScalarCover M N := (scalarCover_nonempty M N).some
  let x (N : Index) : p.integralFiber.obj (R N).Y :=
    (sheet_existsUnique p (R N) 1).exists.choose
  have hx (N : Index) : IsSheet p (R N) (x N) 1 :=
    (sheet_existsUnique p (R N) 1).exists.choose_spec
  let coord (γ : Aut p.integralFiber) (N : Index) :=
    sheetLabel p (R N) (γ.asIso.hom.app (R N).Y (x N))
  have htranslate (γ : Aut p.integralFiber) (N : Index) (S : ScalarCover M N)
      (y : p.integralFiber.obj S.Y) (r : Eˣ ⧸ N.val.toSubgroup) (hy : IsSheet p S y r) :
      IsSheet p S (γ.asIso.hom.app S.Y y) (coord γ N * r) := by
    rw [← sheet_action_natural p (R N) S (fun i ↦ i * r)
      (fun a i ↦ mul_assoc (QuotientGroup.mk a) i r) γ (hx N) (by simpa only [one_mul] using hy)]
    exact sheetLabel_spec p S _
  have hcompat (γ : Aut p.integralFiber) : coord γ ∈ (reductions Eˣ).range.topologicalClosure := by
    apply (mem_hat_iff Eˣ _).mpr
    intro N L h
    let q := QuotientGroup.map N.val.toSubgroup L.val.toSubgroup (MonoidHom.id Eˣ) h
    have hq (a : Eˣ) (r : Eˣ ⧸ N.val.toSubgroup) :
        q (QuotientGroup.mk a * r) = QuotientGroup.mk a * q r := map_mul q _ _
    exact (sheet_action_natural p (R N) (R L) q hq γ (hx N)
      (by simpa only [map_one] using hx L)).symm
  let θ : Aut p.integralFiber →ₜ* Ehat :=
    { toFun := fun γ ↦ ⟨coord γ, hcompat γ⟩
      map_one' := by
        apply Subtype.ext
        funext N
        exact sheet_labels_eq p (sheetLabel_spec p (R N) (x N)) (hx N)
      map_mul' := fun γ τ ↦ by
        apply Subtype.ext
        funext N
        have hy := sheetLabel_spec p (R N) (τ.asIso.hom.app (R N).Y (x N))
        exact sheet_labels_eq p (sheetLabel_spec p (R N) _)
          (htranslate γ N (R N) _ _ hy)
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro N
        have h : Continuous (PreGaloisCategory.autEmbedding p.integralFiber) :=
          continuous_induced_dom
        exact (continuous_of_discreteTopology (f := fun σ : Aut (p.integralFiber.obj (R N).Y) ↦
          sheetLabel p (R N) (σ.asIso.hom (x N)))).comp ((continuous_apply (R N).Y).comp h) }
  refine ⟨θ, fun N S γ y r hy ↦ htranslate γ N S y r hy, ?_⟩
  intro ψ hψ
  apply ContinuousMonoidHom.ext
  intro γ
  apply Subtype.ext
  funext N
  exact (mul_one ((ψ γ).val N)).symm.trans
    (sheet_labels_eq p (hψ N (R N) γ (x N) 1 (hx N)) (sheetLabel_spec p (R N) _))

/-- Paper: Complete IV.1.7.1, p. 394. Monodromy of the scalar torsor. -/
def theta : Aut p.integralFiber →ₜ* Ehat := (existsUnique_theta p).exists.choose

/-- Paper: Complete IV.1.7.1, p. 394. The N-component translates all sheets. -/
theorem theta_apply {N : Index} (R : ScalarCover M N) (γ : Aut p.integralFiber)
    (x : p.integralFiber.obj R.Y) (r : Eˣ ⧸ N.val.toSubgroup) (hx : IsSheet p R x r) :
    IsSheet p R (γ.asIso.hom.app R.Y x) ((theta p γ).val N * r) :=
  (existsUnique_theta p).exists.choose_spec N R γ x r hx

/-- Paper: Complete IV.1.7.2, p. 395. In the quotient ([a]x,r) represents
(x,a⁻¹r). This is the inverse substitution in the split section algebra. -/
theorem diagonal_inverse {N : Index} (R : ScalarCover M N)
    {U W : X M (integral D)} (f : LocalCompletion.Arrow (Z D) U W)
    (t : (R.Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup) :
    R.split W (R.Y.pull f t) ((QuotientGroup.mk f.a : Eˣ ⧸ N.val.toSubgroup)⁻¹ * r) =
      f.φ.toRingHom (R.split U t r) := by
  simpa only [mul_inv_cancel_left] using
    R.diagonal f t ((QuotientGroup.mk f.a : Eˣ ⧸ N.val.toSubgroup)⁻¹ * r)

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. Restrict to the
geometric generic fibre using both actual restriction homomorphisms. -/
@[expose] def thetaC : Aut p.pc.fiber →ₜ* Ehat :=
  (theta p).comp (p.fromη.comp p.fromC)

section

open TauCeti

-- We construct the loops on the special fibre and use the compatible local
-- coordinates to lift them to C. The quotient construction follows the
-- Laurent chart argument in LocalCompletionGerms. Here we also need the
-- constant term in the bounded case to prove geometric connectedness.

section LaurentMonomials

open LocalChart

variable {v : ChartPlace H} {D : CoeffField v} {B : LocalChart.Band}
  {A : LaurentChart D B}

private theorem lgm354_exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem lgm354_monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (m : exponents v.p) (hk : m ≠ j) : A.coeff f m * A.coeff g (i - m) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

end LaurentMonomials

section SpecialFibreLifts

open LocalChart TauCeti.Huber

variable {v : ChartPlace H} {N : ℕ} {hN : 1 < N}
  {A₀ : LaurentChart (baseField v) (.integral N hN)}

/-- Invert a principal unit inside the complete plus ring. -/
private theorem lgm354_principal_inverse (S : UniformTateTest (𝓞 H)) (x : S.carrier)
    (h : IsTopologicallyNilpotent (x - 1)) : ∃ y ∈ S.plus, y * x = 1 := by
  have := S.isUniformAddGroup_plus
  have := S.completeSpace_plus
  have := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  obtain ⟨y, hy⟩ := (S.isTopologicallyNilpotent_plus h).isUnit_one_add.exists_left_inv
  have he : y.val * (1 + (x - 1)) = 1 := congrArg Subtype.val hy
  rw [add_comm 1, sub_add_cancel] at he
  exact ⟨_, y.property, he⟩

-- The coefficient arguments refine the unit lift of LocalChart.specialFibre.
private theorem lgm354_residue_zero_iff_value_lt (b : v.w.adicCompletionIntegers H) :
    IsLocalRing.residue _ b = 0 ↔ Valued.v b.val < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨lt_of_le_of_ne b.property, ne_of_lt⟩

private theorem lgm354_integral_chart_nilpotent_of_positive_support (f : A₀.test.carrier)
    (hf : ∀ i, A₀.coeff f i ≠ 0 → 0 < i.val) : IsTopologicallyNilpotent f := by
  have hw (i : exponents v.p) (hi : A₀.coeff f i ≠ 0) :
      0 < weight (baseField v) N i (A₀.coeff f i) :=
    add_pos_of_pos_of_nonneg (hf i hi) (mul_nonneg (Nat.cast_nonneg N)
      ((integral_iff _ _ hi).mp ((A₀.expands f).1 i)))
  have hmin : ∃ δ : ℚ, 0 < δ ∧ ∀ i, A₀.coeff f i ≠ 0 →
      δ ≤ weight (baseField v) N i (A₀.coeff f i) := by
    let w (i : exponents v.p) := weight (baseField v) N i (A₀.coeff f i)
    let S := {i | A₀.coeff f i ≠ 0 ∧ w i ≤ 1}
    by_cases hs : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image w ((A₀.expands f).2 1) hs
      refine ⟨_, hw j hj.1, fun i hi ↦ ?_⟩
      by_cases h : weight (baseField v) N i (A₀.coeff f i) ≤ 1
      · exact hmin i ⟨hi, h⟩
      · exact hj.2.trans (le_of_not_ge h)
    · exact ⟨1, zero_lt_one, fun i hi ↦ le_of_not_ge
        (fun h ↦ hs ⟨i, hi, h⟩)⟩
  obtain ⟨δ, hδ, hweights⟩ := hmin
  obtain ⟨q, _, hq⟩ := A₀.gauss N rfl
  have hp : 1 < (v.p : ℝ) := by exact_mod_cast v.prime.one_lt
  have hbound : BoundedAt (baseField v) N (-δ) (A₀.coeff f) := by
    rw [BoundedAt, neg_neg]
    exact hweights
  have hqf : q f < 1 := ((hq f (-δ)).mpr hbound).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by exact_mod_cast neg_neg_of_pos hδ))
  intro U hU
  obtain ⟨c, hc⟩ := (A₀.topology U).mp hU
  have hp' : 0 < (v.p : ℝ) ^ (c : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hp) _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg q _) hqf
  apply Filter.mem_map.mpr
  filter_upwards [hlim.eventually_le_const hp'] with n hn
  exact hc _ ((hq _ c).mp (by rwa [map_pow]))

private theorem lgm354_negative_lead_inverse (f : A₀.test.carrier) (j : exponents v.p)
    (hj : j.val < 0) (hv : Valued.v (A₀.coeff f j) = 1)
    (hmin : ∀ i : exponents v.p, i.val < j.val → A₀.coeff f i = 0) :
    ∃ y, IsTopologicallyNilpotent y ∧ y * f = 1 := by
  let d := A₀.coeff f j
  have hd : d ≠ 0 := Valued.v.ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  obtain ⟨g, hg⟩ := lgm354_exists_monomial A₀ (-j) d⁻¹ (fun _ _ _ ↦ by
    dsimp only [d]
    rw [map_inv₀, hv, inv_one])
  have hg' : IsTopologicallyNilpotent g := by
    apply lgm354_integral_chart_nilpotent_of_positive_support
    intro i hi
    have he : i = -j := Classical.byContradiction fun h ↦ hi ((hg i).trans (ite_eq_right h))
    rw [he, AddSubgroup.coe_neg]
    exact neg_pos.mpr hj
  have hmul (i) : A₀.coeff (g * f) i = d⁻¹ * A₀.coeff f (i + j) := by
    rw [lgm354_monomial_mul_coeff hg, sub_neg_eq_add]
  have hnil : IsTopologicallyNilpotent (g * f - 1) := by
    apply lgm354_integral_chart_nilpotent_of_positive_support
    intro i hi
    apply lt_of_not_ge
    intro h
    apply hi
    rw [map_sub, Pi.sub_apply, hmul, A₀.one]
    rcases eq_or_lt_of_le h with he | hlt
    · have hi₀ : i = 0 := Subtype.ext he
      rw [ite_eq_left he, hi₀, zero_add, ← show d = A₀.coeff f j from rfl,
        inv_mul_cancel₀ hd, sub_self]
    · have hij : (i + j).val < j.val := by
        simpa only [AddSubgroup.coe_add, zero_add] using add_lt_add_left hlt j.val
      rw [hmin _ hij, mul_zero, ite_eq_right hlt.ne, sub_zero]
  obtain ⟨u, hu, he⟩ := lgm354_principal_inverse A₀.test _ hnil
  have hu' := mem_powerBoundedSubring.mp (A₀.test.le_powerBounded hu)
  exact ⟨u * g, hu'.isTopologicallyNilpotent_mul hg', (mul_assoc _ _ _).trans he⟩

-- A negative leading exponent gives an infinitesimal inverse. Otherwise
-- the lift differs from its constant coefficient by an infinitesimal.
private theorem lgm354_closed_lift_cases {T : TowerParameter v M} (x : ChartPoint T A₀)
    (q : A₀.test.carrier ⧸ Ideal.span {x.toV v.π}) :
    let π := Ideal.Quotient.mk (Ideal.span {x.toV v.π})
    (∃ f ∈ A₀.test.plus, π f = q ∧ ∃ b, IsTopologicallyNilpotent (f - x.toV b)) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ π y * q = 1 := by
  obtain ⟨_, coeff, hinj, hrange, hcoeff⟩ := specialFibre x
  let a := coeff q
  have ha := (hrange a).mp ⟨q, rfl⟩
  have hl (i : exponents v.p) : ∃ b : v.w.adicCompletionIntegers H,
      IsLocalRing.residue _ b = a i ∧ (b.val = 0 ↔ a i = 0) := by
    by_cases hi : a i = 0
    · exact ⟨0, (map_zero _).trans hi.symm, iff_of_true rfl hi⟩
    · obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (a i)
      refine ⟨b, hb, ⟨fun h ↦ ?_, fun h ↦ (hi h).elim⟩⟩
      exact hb.symm.trans (by rw [show b = 0 from Subtype.ext h, map_zero])
  choose b hb hz using hl
  let d (i : exponents v.p) : (baseField v).L := (b i).val
  have hc : Converges (baseField v) N d := fun c ↦ (ha c).subset fun i hi ↦ by
    have ho := (integral_iff (baseField v) _ hi.1).mp (b i).property
    exact ⟨mt (hz i).mpr hi.1, (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg N) ho)).trans hi.2⟩
  obtain ⟨f, hf, _⟩ := A₀.existsUnique_of_expands d ⟨fun i ↦ (b i).property, hc⟩

  have he : Ideal.Quotient.mk (Ideal.span {x.toV v.π}) f = q :=
    hinj (funext fun i ↦ (hcoeff f i (b i) (congrFun hf i)).trans (hb i))
  by_cases h : ∃ i, a i ≠ 0 ∧ i.val < 0
  · obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ (fun m : exponents v.p ↦ m.val)
      (ha i.val) ⟨i, hi, le_rfl⟩
    have hv : Valued.v (b j).val = 1 := (b j).property.antisymm (le_of_not_gt fun hlt ↦
      hj.1 ((hb j).symm.trans ((lgm354_residue_zero_iff_value_lt _).mpr hlt)))
    obtain ⟨y, hy, hyf⟩ := lgm354_negative_lead_inverse (A₀ := A₀) f j (hj.2.trans_lt hi')
      (by rw [congrFun hf]; exact hv) fun m hk ↦ (congrFun hf m).trans
        ((hz m).mpr (Classical.byContradiction fun hn ↦ hk.not_ge (hmin _ ⟨hn, hk.le.trans hj.2⟩)))
    right
    exact ⟨y, hy, by rw [← he, ← map_mul, hyf, map_one]⟩
  · have hn : IsTopologicallyNilpotent (f - x.toV (b 0)) := by
      apply lgm354_integral_chart_nilpotent_of_positive_support
      intro i hi
      apply lt_of_not_ge
      intro hle
      apply hi
      rw [map_sub, Pi.sub_apply, x.constants, congrFun hf, sub_eq_zero]
      rcases hle.eq_or_lt with heq | hlt
      · rw [ite_eq_left heq, show i = 0 from Subtype.ext heq]
        rfl
      · rw [ite_eq_right hlt.ne]
        exact (hz i).mpr (Classical.byContradiction fun hn ↦ h ⟨i, hn, hlt⟩)
    exact Or.inl ⟨f, sub_add_cancel f (x.toV (b 0)) ▸ A₀.test.plus.add_mem
      (A₀.test.mem_plus_of_isTopologicallyNilpotent hn) (x.plus _), he, b 0, hn⟩

end SpecialFibreLifts

section ClosedQuotient

open TauCeti TauCeti.Huber Topology

private theorem lgm354_inverse_not_bounded {R : Type} [CommRing R] [TopologicalSpace R]
    [T2Space R] [Nontrivial R] {x y : R} (hy : IsTopologicallyNilpotent y)
    (he : y * x = 1) (hx : IsPowerBounded x) : False := by
  have h := hx.isTopologicallyNilpotent_mul hy
  rw [mul_comm, he] at h
  have h' : Filter.Tendsto (fun _ : ℕ ↦ (1 : R)) Filter.atTop (𝓝 0) := by
    simpa only [IsTopologicallyNilpotent, one_pow] using h
  exact zero_ne_one (tendsto_nhds_unique h' tendsto_const_nhds)

private theorem lgm354_quotient_plus (R : UniformTateTest (𝓞 H)) (I : Ideal R.carrier)
    [T2Space (R.carrier ⧸ I)] [Nontrivial (R.carrier ⧸ I)]
    (hl : ∀ q : R.carrier ⧸ I, (∃ f ∈ R.plus, Ideal.Quotient.mk I f = q) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ Ideal.Quotient.mk I y * q = 1) :
    R.plus.map (Ideal.Quotient.mk I) = powerBoundedSubring (R.carrier ⧸ I) ∧
      IsUniform (R.carrier ⧸ I) := by
  have hq := QuotientRing.isOpenQuotientMap_mk I
  have he : R.plus.map (Ideal.Quotient.mk I) = powerBoundedSubring (R.carrier ⧸ I) := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact mem_powerBoundedSubring.mpr
        ((mem_powerBoundedSubring.mp (R.le_powerBounded hf)).quotientMk I)
    · intro x hx
      rcases hl x with h | ⟨y, hy, he⟩
      · exact h
      · exact (lgm354_inverse_not_bounded (hy.map hq.continuous) he
          (mem_powerBoundedSubring.mp hx)).elim
  refine ⟨he, isUniform_iff_isBounded_powerBoundedSubring.mpr ?_⟩
  rw [← he]
  exact IsBounded.image_of_isOpenMap hq.continuous.continuousAt hq.isOpenMap
    (IsUniform.isBounded_powerBoundedSubring.subset R.le_powerBounded)

/-- A field quotient with the lift property represents closed maps of tests. -/
private theorem lgm354_quotient_test (R : UniformTateTest (𝓞 H)) (I : Ideal R.carrier)
    (hf : IsField (R.carrier ⧸ I))
    (hl : ∀ q : R.carrier ⧸ I, (∃ x ∈ R.plus, Ideal.Quotient.mk I x = q) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ Ideal.Quotient.mk I y * q = 1) :
    ∃ (Q : UniformTateTest (𝓞 H)) (p : R ⟶ Q),
      IsField Q.carrier ∧ Function.Surjective p.toRingHom ∧ I ≤ RingHom.ker p.toRingHom ∧
      ∀ (S : UniformTateTest (𝓞 H)) (f : R ⟶ S), I ≤ RingHom.ker f.toRingHom →
        ∃ j : Q ⟶ S, p ≫ j = f := by
  let π := Ideal.Quotient.mk I
  have hπ := QuotientRing.isOpenQuotientMap_mk I
  have := Ideal.Quotient.maximal_of_isField I hf
  have : IsClosed (I.toAddSubgroup : Set R.carrier) :=
    Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open R) I
  have : T2Space (R.carrier ⧸ I) := inferInstanceAs (T2Space (R.carrier ⧸ I.toAddSubgroup))
  have : Nontrivial (R.carrier ⧸ I) := hf.nontrivial
  obtain ⟨hp, hu⟩ := lgm354_quotient_plus R I hl
  let _ := IsTopologicalAddGroup.rightUniformSpace (R.carrier ⧸ I)
  have := isUniformAddGroup_of_addCommGroup (G := R.carrier ⧸ I)
  have := hπ.completeSpace
  let Q : UniformTateTest (𝓞 H) :=
    { carrier := R.carrier ⧸ I
      plus := powerBoundedSubring _
      isOpen_plus := isOpen_powerBoundedSubring _
      le_powerBounded := le_rfl
      isIntegrallyClosed_plus := fun _ hx ↦
        mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral hx)
      algebraMapB := π.comp R.algebraMapB
      map_mem_plus := fun b ↦ mem_powerBoundedSubring.mpr
        ((mem_powerBoundedSubring.mp (R.le_powerBounded (R.map_mem_plus b))).quotientMk I) }
  let p : R ⟶ Q := ⟨π, hπ.continuous, fun _ hx ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp (R.le_powerBounded hx)).quotientMk I), rfl⟩
  refine ⟨Q, p, hf, hπ.surjective,
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx, ?_⟩
  intro S f hI
  let e := Ideal.Quotient.lift I f.toRingHom (fun _ h ↦ hI h)
  have he (x) : e (π x) = f.toRingHom x := rfl
  have hc : Continuous e := hπ.isQuotientMap.continuous_iff.mpr f.continuous_toRingHom
  have hmem (x : R.carrier ⧸ I) (hx : x ∈ powerBoundedSubring _) : e x ∈ S.plus := by
    rw [← hp] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact f.map_mem_plus y hy
  let j : Q ⟶ S := ⟨e, hc, hmem, RingHom.ext fun b ↦
    (he _).trans (RingHom.congr_fun f.commutes b)⟩
  exact ⟨j, UniformTateTest.Hom.ext (RingHom.ext he)⟩

end ClosedQuotient

section

open Huber Algebra.TensorProduct

private theorem lgm354_bounded {K L : Type} [Field K] [Finite K] [Field L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalRing L] {x : L} (hx : IsIntegral K x) :
    IsPowerBounded x := by
  let B := Algebra.adjoin K ({x} : Set L)
  have : Module.Finite K B := .of_fg hx.fg_adjoin_singleton
  have : Finite B := Module.finite_of_finite K
  exact isPowerBounded_iff.mpr (isBounded_finite ((Set.finite_range B.val).subset
    (by rintro _ ⟨n, rfl⟩; exact ⟨⟨_, B.pow_mem (Algebra.subset_adjoin rfl) n⟩, rfl⟩)))

-- Algebraic elements and their nonzero inverses are power bounded. Applying
-- this also to the difference from the constant term forces equality.
private theorem lgm354_chart (M : IntegralModel c) [Finite k] :
    ∃ U : X M (special D), IsField U.test.carrier ∧
      (letI : Algebra k U.test.carrier := U.coeff.toAlgebra
       IsIntegrallyClosedIn k U.test.carrier) ∧
      ∀ (W : X M (special D)) (a : Eˣ), ∃ f : LocalCompletion.Arrow (Zs D) U W, f.a = a := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨L⟩ := LocalChart.laurentChart_nonempty (LocalChart.baseField D.w)
    (.integral 2 (by decide))
  obtain ⟨x⟩ := LocalChart.chartPoint_nonempty T L
  let I := Ideal.span {x.toV D.w.π}
  have hl := lgm354_closed_lift_cases x
  obtain ⟨Q, q, hQ, hs, hi, hj⟩ := lgm354_quotient_test L.test I
    (LocalChart.specialFibre x).1 (fun y ↦ (hl y).imp_left
      (fun ⟨f, hf, he, _⟩ ↦ ⟨f, hf, he⟩))
  let R : IntegralLocalTest M D.w.w :=
    ⟨⟨Q, x.pt.map q⟩, q.toRingHom.comp x.toV, q.continuous_toRingHom.comp x.continuous,
      fun b ↦ q.map_mem_plus _ (x.plus b), (RingHom.comp_assoc _ _ _).symm.trans
        ((congrArg q.toRingHom.comp x.commutes).trans q.commutes)⟩
  obtain ⟨⟨_, l, hc, hb, he⟩, rfl⟩ := (special_iff (D := D) R).mpr
    (hi (Ideal.mem_span_singleton_self _))
  let U : X M (special D) := ⟨R, l, hc, hb, he⟩
  refine ⟨U, hQ, ?_, fun W a ↦ ?_⟩
  · let _ := hQ.toField
    let _ : Algebra k Q.carrier := l.toAlgebra
    refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k Q.carrier).injective, fun {z} hz ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hs z
    let e := Ideal.Quotient.lift I q.toRingHom (fun _ h ↦ hi h)
    rcases hl (Ideal.Quotient.mk I f) with ⟨g, _, hg, b, hg'⟩ | ⟨y, hy, hy'⟩
    · have hgf : q.toRingHom g = q.toRingHom f := congrArg e hg
      have hn := hg'.map q.continuous_toRingHom
      rw [map_sub, hgf, ← show l (IsLocalRing.residue V b) = q.toRingHom (x.toV b) from
        RingHom.congr_fun he b] at hn
      refine ⟨IsLocalRing.residue V b, Eq.symm (sub_eq_zero.mp ?_)⟩
      by_contra h
      exact lgm354_inverse_not_bounded hn (mul_inv_cancel₀ h)
        (lgm354_bounded (hz.sub (isIntegral_algebraMap (R := k) (A := Q.carrier)
          (x := IsLocalRing.residue V b))).inv)
    · exact (lgm354_inverse_not_bounded (hy.map q.continuous_toRingHom)
        ((map_mul e (Ideal.Quotient.mk I y) (Ideal.Quotient.mk I f)).symm.trans
          ((congrArg e hy').trans (map_one e))) (lgm354_bounded hz)).elim
  · have hz : W.toV D.w.π = 0 := (special_iff _).mp ⟨W, rfl⟩
    obtain ⟨m⟩ := (x.factor_iff (translate D a W.toIntegralLocalTest)).mp
      ⟨0, W.test.plus.zero_mem, hz.trans (mul_zero _).symm⟩
    obtain ⟨j, hj⟩ := hj W.test m.hom ((Ideal.span_singleton_le_iff_mem _).mpr
      ((RingHom.congr_fun m.comm_toV D.w.π).trans hz))
    refine ⟨⟨a, Subgroup.mem_top _, j, ?_, ?_⟩, rfl⟩
    · apply RingHom.ext
      intro t
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective t
      exact (congrArg j.toRingHom (RingHom.congr_fun he b)).trans
        ((congrArg (fun r : L.test ⟶ W.test ↦ r.toRingHom (x.toV b)) hj).trans
          ((RingHom.congr_fun m.comm_toV b).trans (RingHom.congr_fun W.comm b).symm))
    · exact (PuncturedTowerPoint.map_comp q j x.pt).symm.trans
        ((congrArg (fun r : L.test ⟶ W.test ↦ x.pt.map r) hj).trans m.map_pt)

private theorem lgm354_amalgam {R L P : Type} [Field R] [Field L] [Field P]
    (f : R →+* L) (g : R →+* P) :
    ∃ (B : Type) (_ : Field B) (i : L →+* B) (j : P →+* B), i.comp f = j.comp g := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[R] P)
  let _ := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  exact ⟨(L ⊗[R] P) ⧸ m, inferInstance, q.comp (includeLeft (R := R)
    (S := R)).toRingHom, q.comp includeRight.toRingHom, RingHom.ext fun r ↦ congrArg q
      (((includeLeft (R := R) (S := R) (A := L) (B := P)).commutes r).trans
        (includeRight.commutes r).symm)⟩

end

section

open Algebra.TensorProduct

-- Amalgamate the two evaluations over the geometric special chart.
private theorem lgm354_join {K R L : Type} [Field K] [PerfectField K] [Field R] [Field L]
    [Algebra K R] (h : IsIntegrallyClosedIn K R) (u : AlgebraicClosure K →+* L)
    (f g : R →+* L) (hf : f.comp (algebraMap K R) = u.comp (algebraMap K _))
    (hg : g.comp (algebraMap K R) = u.comp (algebraMap K _)) :
    ∃ (B : Type) (_ : Field B) (i j : L →+* B), i.comp f = j.comp g ∧ i.comp u = j.comp u := by
  let S := R ⊗[K] AlgebraicClosure K
  have : IsDomain S := isDomain_tensorProduct_of_isIntegrallyClosedIn h _
  have hs : IsField S := isField_of_isIntegral_of_isField' (Field.toIsField R)
  let _ := hs.toField
  let _ := (u.comp (algebraMap K _)).toAlgebra
  let v : AlgebraicClosure K →ₐ[K] L := { toRingHom := u, commutes' := fun _ ↦ rfl }
  let a : R →ₐ[K] L := { toRingHom := f, commutes' := RingHom.congr_fun hf }
  let b : R →ₐ[K] L := { toRingHom := g, commutes' := RingHom.congr_fun hg }
  obtain ⟨B, hB, i, j, he⟩ := lgm354_amalgam (R := S)
    (lift a v (fun _ _ ↦ .all _ _)).toRingHom (lift b v (fun _ _ ↦ .all _ _)).toRingHom
  refine ⟨B, hB, i, j, RingHom.ext fun x ↦ ?_, RingHom.ext fun y ↦ ?_⟩
  · have hh (w : R →ₐ[K] L) :
        lift w v (fun _ _ ↦ .all _ _) (x ⊗ₜ[K] 1) = w x :=
      (lift_tmul w v (fun _ _ ↦ .all _ _) x 1).trans (by rw [map_one, mul_one])
    exact (congrArg i (hh a).symm).trans
      ((RingHom.congr_fun he (x ⊗ₜ[K] 1)).trans (congrArg j (hh b)))
  · have hh (w : R →ₐ[K] L) :
        lift w v (fun _ _ ↦ .all _ _) (1 ⊗ₜ[K] y) = v y :=
      (lift_tmul w v (fun _ _ ↦ .all _ _) 1 y).trans (by rw [map_one, one_mul])
    exact (congrArg i (hh a).symm).trans
      ((RingHom.congr_fun he (1 ⊗ₜ[K] y)).trans (congrArg j (hh b)))

-- A sheet over the enlarged field descends uniquely since Ω is separably closed.
private theorem lgm354_descend {R L B : Type} [CommRing R] [Field L] [IsSepClosed L] [Field B]
    [Algebra R L] (i : L →+* B) (T : CommAlgCat.FiniteEtale.{0} R)
    (f : T.obj →+* B) (hf : f.comp (algebraMap R T.obj) = i.comp (algebraMap R L)) :
    ∃ x : T.obj →ₐ[R] L, ∀ t, i (x t) = f t := by
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L B := .of_algebraMap_eq' rfl
  let g : T.obj →ₐ[R] B := { toRingHom := f, commutes' := RingHom.congr_fun hf }
  let d := AlgHom.liftEquiv R L T.obj B g
  have : IsArtinianRing (L ⊗[R] T.obj) := isArtinian_of_tower L inferInstance
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L (L ⊗[R] T.obj)
  obtain ⟨r, hr⟩ := algHom_pi_exists_eval (d.comp e.symm.toAlgHom)
  let w := (Pi.evalAlgHom L (fun _ ↦ L) r).comp e.toAlgHom
  refine ⟨(liftEquivRight R L T.obj L).symm w, fun t ↦ ?_⟩
  have h := hr (e (1 ⊗ₜ[R] t))
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
  refine h.symm.trans ?_
  exact (AlgHom.liftEquiv_tmul g (1 : L) t).trans (one_smul L _)

variable {Q : Presentation D} {z : Point M Q} {U : X M Q.base} {B : Type} [Field B]

private theorem lgm354_eval (f : LocalCompletion.Arrow Q U z.x) (i : z.Ω →+* B)
    (l : U.test.carrier →+* B)
    (hl : (i.comp (algebraMap z.x.test.carrier z.Ω)).comp f.φ.toRingHom = l) (Y : Cover M Q) :
    letI := l.toAlgebra
    ∃ e : z.fiber.obj Y ≃ ((Y.alg U).obj →ₐ[U.test.carrier] B),
      ∀ x t, e x t = i (z.value Y x (Y.pull f t)) := by
  let _ := f.φ.toRingHom.toAlgebra
  let _ := (i.comp (algebraMap z.x.test.carrier z.Ω)).toAlgebra
  let _ := l.toAlgebra
  have : IsScalarTower U.test.carrier z.x.test.carrier B := .of_algebraMap_eq' hl.symm
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  let a (x : (Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω) :
      (Y.alg z.x).obj →ₐ[z.x.test.carrier] B :=
    { toRingHom := i.comp x.toRingHom, commutes' := fun r ↦ congrArg i (x.commutes r) }
  have ha : Function.Bijective a := by
    refine ⟨fun x y h ↦ AlgHom.ext fun t ↦ i.injective (DFunLike.congr_fun h t), fun b ↦ ?_⟩
    obtain ⟨x, hx⟩ := lgm354_descend i (Y.alg z.x) b.toRingHom b.comp_algebraMap
    exact ⟨x, AlgHom.ext hx⟩
  let b : ((Y.alg z.x).obj →ₐ[z.x.test.carrier] B) ≃
      ((z.x.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) →ₐ[z.x.test.carrier] B) :=
    { toFun := fun x ↦ x.comp e.toAlgHom
      invFun := fun x ↦ x.comp e.symm.toAlgHom
      left_inv := fun x ↦ AlgHom.ext fun t ↦ congrArg x (e.apply_symm_apply t)
      right_inv := fun x ↦ AlgHom.ext fun t ↦ congrArg x (e.symm_apply_apply t) }
  refine ⟨((Equiv.ofBijective a ha).trans b).trans
    (liftEquivRight U.test.carrier z.x.test.carrier (Y.alg U).obj B).symm, fun x t ↦ ?_⟩
  rw [← he]
  rfl

end

section

variable {Q : Presentation D} {z : Point M Q} {U : X M Q.base} {B : Type} [Field B]

-- Compare both fibres in the common field. Naturality follows by pulling
-- sections back along the same two arrows for every cover.
private theorem lgm354_transport (f g' : LocalCompletion.Arrow Q U z.x) (i j : z.Ω →+* B)
    (h : (i.comp (algebraMap z.x.test.carrier z.Ω)).comp f.φ.toRingHom =
      (j.comp (algebraMap z.x.test.carrier z.Ω)).comp g'.φ.toRingHom) :
    ∃ γ : Aut z.fiber, ∀ (Y : Cover M Q) (x : z.fiber.obj Y) (t : (Y.alg U).obj),
      i (z.value Y x (Y.pull f t)) =
        j (z.value Y (γ.asIso.hom.app Y x) (Y.pull g' t)) := by
  let l := (j.comp (algebraMap z.x.test.carrier z.Ω)).comp g'.φ.toRingHom
  let _ := l.toAlgebra
  choose e he using lgm354_eval (z := z) f i l h
  choose d hd using lgm354_eval (z := z) g' j l rfl
  let a (Y : Cover M Q) := (e Y).trans (d Y).symm
  have ha (Y : Cover M Q) (x : z.fiber.obj Y) :
      d Y (a Y x) = e Y x := (d Y).apply_symm_apply _
  have ht (Y : Cover M Q) x t := (he Y x t).symm.trans
    ((DFunLike.congr_fun (ha Y x).symm t).trans (hd Y (a Y x) t))
  refine ⟨Aut.of (NatIso.ofComponents (fun Y ↦ FintypeCat.equivEquivIso (a Y)) ?_), ht⟩
  intro Y Z' m
  apply ConcreteCategory.hom_ext
  intro x
  apply (d Z').injective
  apply AlgHom.ext
  intro t
  refine (DFunLike.congr_fun (ha Z' (z.fiber.map m x)) t).trans
    ((he _ _ _).trans (Eq.trans ?_ (hd Z' (z.fiber.map m (a Y x)) t).symm))
  have hs := ht Y x (m.app U t)
  rw [← m.natural f, ← m.natural g'] at hs
  exact hs

private theorem lgm354_constants {K : Type} [Field K] [PerfectField K]
    (l : K →+* Q.base.R) (u : AlgebraicClosure K →+* z.Ω)
    (r : Aut z.fiber →ₜ* Gal(AlgebraicClosure K / K)) (hr : OnConstants z l u r)
    (f g' : LocalCompletion.Arrow Q U z.x) (i j : z.Ω →+* B) (hu : i.comp u = j.comp u)
    (γ : Aut z.fiber) (ht : ∀ (Y : Cover M Q) (x : z.fiber.obj Y) (t : (Y.alg U).obj),
      i (z.value Y x (Y.pull f t)) =
        j (z.value Y (γ.asIso.hom.app Y x) (Y.pull g' t))) : r γ = 1 := by
  apply AlgEquiv.ext
  intro b
  let J := IntermediateField.adjoin K {b}
  let t : J := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_singleton b)⟩
  have : Algebra.Etale K J := ⟨Algebra.FormallyEtale.of_isSeparable K J,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of K J
  obtain ⟨Y, ⟨s⟩⟩ := constants_exist (Q := Q) M l T
  let : Algebra K z.x.test.carrier := (z.x.coeff.comp l).toAlgebra
  let : Algebra K z.Ω := (u.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K z.x.test.carrier z.Ω := IsScalarTower.of_algebraMap_eq' hr.1
  obtain ⟨e, he⟩ := s.baseChange z.x
  let v : J →ₐ[K] z.Ω :=
    { toRingHom := u.comp J.val.toRingHom
      commutes' := fun _ ↦ rfl }
  let x : z.fiber.obj Y := (AlgHom.liftEquiv K z.x.test.carrier J z.Ω v).comp e.symm.toAlgHom
  have hx : z.value Y x (s.inc z.x t) = u b := by
    have h := e.symm_apply_eq.mpr (he t).symm
    show (AlgHom.liftEquiv K z.x.test.carrier J z.Ω v) (e.symm (s.inc z.x t)) = u b
    rw [h, AlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hs := ht Y x (s.inc U t)
  have hi (a : LocalCompletion.Arrow Q U z.x) : Y.pull a (s.inc U t) = s.inc z.x t :=
    RingHom.congr_fun (s.natural a) t
  rw [hi, hi, hx, hr.2 T Y s γ x t b hx] at hs
  exact u.injective (j.injective (hs.symm.trans (RingHom.congr_fun hu b)))

end

section

local notation "sPt" => (p.pb.over (barToS D))

-- The characteristic function of the sheet labelled by f.a detects the
-- translation. The other arrow carries the identity scalar.
private theorem lgm354_scalar {U : X M (special D)}
    (f g' : LocalCompletion.Arrow (Zs D) U (sPt).x) (hg : g'.a = 1)
    {B : Type} [Field B] (i j : (sPt).Ω →+* B) (γ : Aut p.s)
    (ht : ∀ (Y : Cover M (Zs D)) (x : (sPt).fiber.obj Y) (t : (Y.alg U).obj),
      i ((sPt).value Y x (Y.pull f t)) =
        j ((sPt).value Y (γ.asIso.hom.app Y x) (Y.pull g' t))) :
    theta p (p.fromS γ) = eta Eˣ f.a := by
  classical
  apply Subtype.ext
  funext N
  obtain ⟨R⟩ := scalarCover_nonempty M N
  obtain ⟨x, hx, _⟩ := sheet_existsUnique p R 1
  let δ := p.fromS γ
  have hy := theta_apply p R δ x 1 hx
  rw [mul_one] at hy
  let W := (sToV D).onTest U
  let a : Eˣ ⧸ N.val.toSubgroup := QuotientGroup.mk f.a
  let t := (R.split W).symm (Pi.single a (1 : W.test.carrier))
  let F₁ := (sToV D).onArrow f
  let F₂ := (sToV D).onArrow g'
  have he : i ((closedPoint p).value R.Y x (R.Y.pull F₁ t)) =
      j ((closedPoint p).value R.Y (δ.asIso.hom.app R.Y x) (R.Y.pull F₂ t)) := by
    have hδ := induced_apply (Ψ := p.s) ((sToV D).restrict M) (Iso.refl p.integralFiber) γ
    exact (ht (((sToV D).restrict M).obj R.Y) x t).trans
      (congrArg (fun σ : Aut p.integralFiber ↦
        j ((closedPoint p).value R.Y (σ.asIso.hom.app R.Y x) (R.Y.pull F₂ t))) hδ.symm)
  have hg' : F₂.a = 1 := hg
  have hf' : (QuotientGroup.mk F₁.a : Eˣ ⧸ N.val.toSubgroup) = a := rfl
  have ht' : R.split W t = Pi.single a (1 : W.test.carrier) := (R.split W).apply_symm_apply _
  have h : (theta p δ).val N = a := by
    by_contra hn
    have h₁ := R.diagonal F₁ t 1
    have h₂ := R.diagonal F₂ t ((theta p δ).val N)
    rw [hf', mul_one, ht', Pi.single_eq_same, map_one] at h₁
    rw [hg', QuotientGroup.mk_one, one_mul, ht', Pi.single_eq_of_ne hn, map_zero] at h₂
    let m := algebraMap (closedPoint p).x.test.carrier (closedPoint p).Ω
    have h₁' := (hx (R.Y.pull F₁ t)).trans ((congrArg m h₁).trans (map_one m))
    have h₂' := (hy (R.Y.pull F₂ t)).trans ((congrArg m h₂).trans (map_zero m))
    exact one_ne_zero (((congrArg i h₁').trans (map_one i)).symm.trans
      (he.trans ((congrArg j h₂').trans (map_zero j))))
  exact h

private theorem lgm354_special [Finite k] (a : Eˣ) :
    ∃ γ : Aut p.s, p.specialProjection γ = 1 ∧ theta p (p.fromS γ) = eta Eˣ a := by
  obtain ⟨U, hU, hclosed, h⟩ := lgm354_chart (D := D) M
  obtain ⟨f, hf⟩ := h (sPt).x a
  obtain ⟨g', hg⟩ := h (sPt).x 1
  let _ := hU.toField
  let _ : Algebra k U.test.carrier := U.coeff.toAlgebra
  let m (r : LocalCompletion.Arrow (Zs D) U (sPt).x) :=
    (algebraMap (sPt).x.test.carrier (sPt).Ω).comp r.φ.toRingHom
  have hm (r : LocalCompletion.Arrow (Zs D) U (sPt).x) :
      (m r).comp (algebraMap k U.test.carrier) =
        p.specialEmbedding.comp (algebraMap k (AlgebraicClosure k)) :=
    RingHom.ext fun b ↦ congrArg (algebraMap (sPt).x.test.carrier (sPt).Ω)
      (RingHom.congr_fun r.coeff b)
  obtain ⟨B, hB, i, j, hij, hu⟩ :=
    lgm354_join hclosed p.specialEmbedding (m f) (m g') (hm f) (hm g')
  obtain ⟨γ, ht⟩ := lgm354_transport (z := sPt) f g' i j hij
  refine ⟨γ, lgm354_constants (z := sPt) _ _ _ p.specialProjection_spec f g' i j hu γ ht, ?_⟩
  exact (lgm354_scalar p f g' hg i j γ ht).trans (congrArg (eta Eˣ) hf)

end

end

/-- Paper: Complete proof of Proposition IV.1.7.1.1, p. 395. Geometric
monodromy surjects by connectedness of the regular scalar covers. -/
theorem thetaC_surjective : Function.Surjective (thetaC p) := by
  let _ : Finite k :=
    Finite.of_equiv _ (@HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers
      (𝓞 H) _ _ H _ _ _ D.w.w).toEquiv
  obtain ⟨e⟩ := localComparison p
  intro b
  refine (denseRange_eta Eˣ).induction_on (p := fun z ↦ z ∈ Set.range (thetaC p)) b
    (isCompact_range (thetaC p).continuous).isClosed fun a ↦ ?_
  obtain ⟨γ, hγ, hθ⟩ := lgm354_special p a
  have hs : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  have hq : (e.overV (p.fromS γ)).2 = 1 := by
    rw [e.coefficientsV, ← hs]
    exact (congrArg p.specialProjection (p.specialIso.symm_apply_apply γ)).trans hγ
  obtain ⟨τ, hτ⟩ := e.overC.surjective (e.overV (p.fromS γ)).1
  have he : p.fromη (p.fromC τ) = p.fromS γ := by
    apply e.overV.injective
    rw [e.toIntegral, e.toGeneric, hτ]
    exact Prod.ext rfl ((map_one (res A)).trans hq.symm)
  exact ⟨τ, (congrArg (theta p) he).trans hθ⟩

/-- A nonconstant permutation on a regular cover comes from a geometric loop. -/
theorem scalarSheet_example :
    ∃ (N : Index) (R : ScalarCover M N) (γ : Aut p.pc.fiber) (x : p.integralFiber.obj R.Y),
      IsSheet p R x 1 ∧ (thetaC p γ).val N ≠ 1 ∧
      (p.fromη (p.fromC γ)).asIso.hom.app R.Y x ≠ x := by
  classical
  obtain ⟨π, hπ⟩ := TauCeti.normalizedValuation_surjective (K := E) (.ofAdd 1)
  let parity : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun n ↦ (-1 : ℤˣ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n ↦ by simp only [toAdd_mul, zpow_add] }
  let χ : Eˣ →ₜ* ℤˣ := ⟨parity.comp (TauCeti.normalizedValuation E),
    (continuous_of_discreteTopology (f := parity)).comp (TauCeti.continuous_normalizedValuation E)⟩
  have hχ : χ π = -1 := by
    change (-1 : ℤˣ) ^ (TauCeti.normalizedValuation E π).toAdd = -1
    rw [hπ, toAdd_ofAdd, zpow_one]
  have hη : eta Eˣ π ≠ 1 := by
    intro h
    have he := lift_eta χ π
    rw [h, map_one, hχ] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he.symm
  obtain ⟨N, hN⟩ : ∃ N : Index, (eta Eˣ π).val N ≠ 1 := by
    by_contra! h
    exact hη (Subtype.ext (funext h))
  obtain ⟨R⟩ := scalarCover_nonempty M N
  obtain ⟨γ, hγ⟩ := thetaC_surjective p (eta Eˣ π)
  obtain ⟨x, hx, _⟩ := sheet_existsUnique p R 1
  refine ⟨N, R, γ, x, hx, hγ.symm ▸ hN, ?_⟩
  intro hfix
  have hs := theta_apply p R (p.fromη (p.fromC γ)) x 1 hx
  rw [hfix, mul_one] at hs
  have he : (thetaC p γ).val N = 1 := sheet_labels_eq p hs hx
  exact hN (hγ ▸ he)

end Monodromy

section Coefficients

local notation "Hur" => (maximalUnramifiedExtension H)

/-- Paper: Complete IV.1.7.1, p. 394. Choose a prime of the maximal
unramified extension above w by a reduction to the algebraic closure of k. -/
structure Reduction (D : Place g) where
  red : 𝓞 Hur →+* AlgebraicClosure (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H))
  over : ∀ b : 𝓞 H, red (algebraMap (𝓞 H) (𝓞 Hur) b) =
    algebraMap (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H)) _
      (IsLocalRing.residue _ (algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) b))

/-- A compatible geometric point above w exists. -/
theorem reduction_nonempty (D : Place g) : Nonempty (Reduction D) := by
  let v := D.w.w
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQ, hOver⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Hur) v.asIdeal
  let P := Q.comap (algebraMap (𝓞 H) (𝓞 Hur))
  have hP : P = v.asIdeal := hOver.over.symm
  have : P.IsMaximal := by rw [hP]; exact hmax
  let := Ideal.Quotient.field P
  let e := v.residueFieldEquivAdicCompletionIntegers (K := H)
  have hle : P ≤ v.asIdeal.comap (RingHom.id (𝓞 H)) := by
    rw [hP, Ideal.comap_id]
  let j : (𝓞 H ⧸ P) →+* IsLocalRing.ResidueField (v.adicCompletionIntegers H) :=
    e.toRingHom.comp (Ideal.quotientMap v.asIdeal (RingHom.id _) hle)
  let _ : Algebra (𝓞 H ⧸ P)
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers H))) :=
    ((algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _).comp j).toAlgebra
  let l : (𝓞 Hur ⧸ Q) →ₐ[𝓞 H ⧸ P]
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) := IsAlgClosed.lift
  refine ⟨⟨l.toRingHom.comp (Ideal.Quotient.mk Q), fun b ↦ ?_⟩⟩
  calc
    _ = l (algebraMap (𝓞 H ⧸ P) (𝓞 Hur ⧸ Q) (Ideal.Quotient.mk P b)) := rfl
    _ = algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _
        (e (Ideal.Quotient.mk v.asIdeal b)) :=
      l.commutes (Ideal.Quotient.mk P b)
    _ = _ := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers H)) _)
      (v.residueFieldEquivAdicCompletionIntegers_apply_mk b)

variable (w : Reduction D)

section

open Algebra.FormallyUnramified

-- A geometric point separates maps out of an unramified algebra into a domain.
private theorem unramified_maps_eq {R S B T : Type} [CommRing R] [CommRing S]
    [CommRing B] [IsDomain B] [CommRing T] [Nontrivial T]
    [Algebra R S] [Algebra R B] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    (r : B →+* T) (f g : S →ₐ[R] B) (h : ∀ x, r (f x) = r (g x)) : f = g := by
  let := (r.comp (algebraMap R B)).toAlgebra
  let φ : B →ₐ[R] T := { r with commutes' := fun _ ↦ rfl }
  have he : φ.comp f = φ.comp g := AlgHom.ext h
  apply equalizerIdempotent_eq_one_iff.mp
  refine (isIdempotentElem_equalizerIdempotent f g).eq_zero_or_one.resolve_left fun h0 ↦ ?_
  have hm := map_equalizerIdempotent f g φ
  rw [h0, map_zero, he, equalizerIdempotent_self] at hm
  exact zero_ne_one hm

private theorem reduction_injective (σ τ : ΠB)
    (h : ∀ x : 𝓞 Hur, w.red (σ • x) = w.red (τ • x)) : σ = τ := by
  -- Test equality on each generator of the supremum defining the unramified field.
  let J := σ.toAlgHom.fieldEqualizer τ.toAlgHom
  suffices hJ : Hur ≤ IntermediateField.lift J from
    AlgEquiv.ext fun x ↦ (IntermediateField.mem_lift («E» := J) x).mp (hJ x.property)
  conv_lhs => rw [maximalUnramifiedExtension_def]
  refine iSup₂_le fun L hL ↦ ?_
  have hle : L ≤ Hur := by
    rw [maximalUnramifiedExtension_def]
    exact le_iSup₂_of_le L hL le_rfl
  obtain ⟨hfin, hu⟩ := hL
  let : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  let i := IntermediateField.inclusion hle
  let j := RingOfIntegers.mapAlgHom i
  have he := unramified_maps_eq w.red ((RingOfIntegers.mapAlgHom σ).comp j)
    ((RingOfIntegers.mapAlgHom τ).comp j) (fun x ↦ h (j x))
  have he' (x : 𝓞 L) : σ (i (x : L)) = τ (i (x : L)) :=
    congrArg RingOfIntegers.val (AlgHom.congr_fun he x)
  intro x hx
  let y : L := ⟨x, hx⟩
  apply (IntermediateField.mem_lift («E» := J) (i y)).mpr
  refine (AlgHom.mem_fieldEqualizer _ _ _).mpr ?_
  obtain ⟨a, b, _, hy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  rw [← hy, map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (he' a) (he' b)

private theorem gal_eval_local {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) :
    IsLocallyConstant (fun σ : Gal(L/K) ↦ σ x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := K) x).leftCoset σ).mem_nhds
    ⟨1, (MulAction.stabilizer Gal(L/K) x).one_mem, mul_one σ⟩] with τ hτ
  obtain ⟨u, hu, rfl⟩ := hτ
  exact congrArg σ (MulAction.mem_stabilizer_iff.mp hu)

private theorem reduction_continuous [TopologicalSpace (AlgebraicClosure k)] (x : 𝓞 Hur) :
    Continuous (fun σ : ΠB ↦ w.red (σ • x)) := by
  apply IsLocallyConstant.continuous
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (gal_eval_local (K := H) (x : Hur)) σ] with τ hτ
  exact congrArg w.red (RingOfIntegers.ext hτ)

-- Conjugacy of reductions at a finite Galois level, extended to the ambient field.
private theorem finite_reduction_lift {L T : Type} [Field L] [Algebra H L] [IsGalois H L]
    [Field T] (r t : 𝓞 L →+* T)
    (h : ∀ b : 𝓞 H, r (algebraMap (𝓞 H) (𝓞 L) b) = t (algebraMap (𝓞 H) (𝓞 L) b))
    (s : Finset (𝓞 L)) : ∃ σ : Gal(L/H), ∀ x ∈ s, r (σ • x) = t x := by
  let S := RingOfIntegers.val '' (s : Set (𝓞 L))
  have : Finite S := (Finset.finite_toSet s).image RingOfIntegers.val
  let B := (FiniteGaloisIntermediateField.adjoin H S).toIntermediateField
  let : NumberField B := NumberField.of_module_finite H B
  let j := algebraMap (𝓞 B) (𝓞 L)
  have hj : (r.comp j).comp (algebraMap (𝓞 H) (𝓞 B)) =
      (t.comp j).comp (algebraMap (𝓞 H) (𝓞 B)) := by
    apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply, j, ← IsScalarTower.algebraMap_apply, h]
  obtain ⟨u, hu⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq
    (𝓞 H) Gal(B/H) _ _ hj
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L u
  refine ⟨σ, fun x hx ↦ ?_⟩
  let b : B := ⟨x, FiniteGaloisIntermediateField.subset_adjoin H S ⟨x, hx, rfl⟩⟩
  let a : 𝓞 B := ⟨b, (isIntegral_algebraMap_iff (R := ℤ) (B := L) (x := b)).mp x.property⟩
  have he : j ((AlgEquiv.restrictNormalHom B σ) • a) = σ • x :=
    RingOfIntegers.ext (σ.restrictNormal_commutes B b)
  exact (congrArg r he.symm).trans (RingHom.congr_fun hu a)

private theorem reduction_lift (s : Gk) :
    ∃ σ : ΠB, ∀ x : 𝓞 Hur, w.red (σ • x) = s (w.red x) := by
  let : Normal H Hur := maximalUnramifiedExtension_normal
  let : IsGalois H Hur := ⟨⟩
  let : TopologicalSpace (AlgebraicClosure k) := ⊥
  let : DiscreteTopology (AlgebraicClosure k) := ⟨rfl⟩
  let C (x : 𝓞 Hur) := {σ : ΠB | w.red (σ • x) = s (w.red x)}
  have hc : ∀ x, IsClosed (C x) := fun x ↦
    isClosed_eq (reduction_continuous w x) continuous_const
  have h (b : 𝓞 H) : w.red (algebraMap (𝓞 H) (𝓞 Hur) b) =
      s (w.red (algebraMap (𝓞 H) (𝓞 Hur) b)) := by
    rw [w.over, s.commutes]
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hc (fun t ↦ by
    obtain ⟨σ, hσ⟩ := finite_reduction_lift (H := H) w.red (s.toRingHom.comp w.red) h t
    exact ⟨σ, Set.mem_iInter₂.mpr hσ⟩)
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

end

/-- Paper: Complete IV.1.7.1, p. 394. The map of Spec k into Spec B on
fundamental groups is determined by reduction on all unramified integers. -/
theorem existsUnique_delta :
    ∃! δ : Gk →ₜ* ΠB, ∀ (s : Gk) (x : 𝓞 Hur),
      ∃ y : 𝓞 Hur, (y : Hur) = δ s (x : Hur) ∧ w.red y = s (w.red x) := by
  choose d hd using reduction_lift w
  let : Normal H Hur := maximalUnramifiedExtension_normal
  let : IsGalois H Hur := ⟨⟩
  let : TopologicalSpace (AlgebraicClosure k) := ⊥
  let : DiscreteTopology (AlgebraicClosure k) := ⟨rfl⟩
  -- The reduced evaluations embed the compact Galois group into a product.
  let j : ΠB → 𝓞 Hur → AlgebraicClosure k := fun σ x ↦ w.red (σ • x)
  have hj : Continuous j := continuous_pi (reduction_continuous w)
  have hinj : Function.Injective j := fun σ τ h ↦ reduction_injective w σ τ (congrFun h)
  have hc : Continuous d := by
    apply (hj.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    have he : j ∘ d = fun s x ↦ s (w.red x) := funext fun s ↦ funext (hd s)
    rw [he]
    exact continuous_pi fun x ↦ (gal_eval_local (K := k) (w.red x)).continuous
  let δ : Gk →ₜ* ΠB :=
    { toFun := d
      continuous_toFun := hc
      map_one' := reduction_injective w _ _ fun x ↦ (hd 1 x).trans (by rw [one_smul]; rfl)
      map_mul' := fun s t ↦ reduction_injective w _ _ fun x ↦ by
        rw [hd, mul_smul, hd, hd]
        rfl }
  refine ⟨δ, fun s x ↦ ⟨d s • x, rfl, hd s x⟩, fun ε hε ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro s
  apply reduction_injective w
  intro x
  obtain ⟨y, hy, hr⟩ := hε s x
  exact (congrArg w.red (RingOfIntegers.ext hy.symm)).trans (hr.trans (hd s x).symm)

/-- Paper: Complete IV.1.7.1, p. 394. The coefficient homomorphism δ_w. -/
def delta : Gk →ₜ* ΠB := (existsUnique_delta w).exists.choose

/-- Paper: Complete IV.1.7.1, p. 394. The coefficient action agrees with G_k at the specified reduction. -/
theorem delta_apply (s : Gk) (x : 𝓞 Hur) :
    ∃ y : 𝓞 Hur, (y : Hur) = delta w s (x : Hur) ∧ w.red y = s (w.red x) :=
  (existsUnique_delta w).exists.choose_spec s x

/-- Paper: Complete IV.1.7.1, p. 394. The image of arithmetic Frobenius
is a Frobenius at w, characterized on integers at the chosen prime. -/
theorem delta_frobenius (x : 𝓞 Hur) :
    ∃ y : 𝓞 Hur, (y : Hur) = delta w (frobeniusAt D) (x : Hur) ∧
      w.red y = w.red x ^ Nat.card k := by
  obtain ⟨y, hy, hred⟩ := delta_apply w (frobeniusAt D) x
  exact ⟨y, hy, hred.trans (frobeniusAt_apply D (w.red x))⟩

end Coefficients

/-- Passage to the topological abelianization, by the closed commutator subgroup. -/
@[expose] def ab {L : Type} [Field L] (σ : Gal(AlgebraicClosure L / L)) :
    Field.absoluteGaloisGroupAbelianization L :=
  QuotientGroup.mk (show Field.absoluteGaloisGroup L from σ)

variable {A : ClosureData D} {p : Points M A}

/-- Paper: Complete (IV.1.7.1.4) (iv:lglobal), p. 395. The geometric
comparison in the quotient coordinates. The coefficient projection is
defined on constant covers in §IV.1.6. -/
@[expose] def comparison (w : Reduction D) (p : Points M A) :
    Aut p.integralFiber →ₜ* ΠB × Ehat :=
  ((delta w).comp p.integralProjection).prod (theta p)

section ComparisonPath

open Opposite

local notation "Hb" => AlgebraicClosure H
local notation "Hur" => (maximalUnramifiedExtension H)
local notation "Index" => { N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex }

-- Choose a single path by reducing integral points of finite étale coefficient algebras.
section

-- All geometric fibres of a finite étale algebra over the domain have the same size.
private theorem lgm_card (T : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    (L : Type) [Field L] [IsSepClosed L] [Algebra (𝓞 H) L] :
    Nat.card (T.obj →ₐ[𝓞 H] L) = Module.rankAtStalk T.obj (⟨⊥, Ideal.isPrime_bot⟩ :
      PrimeSpectrum (𝓞 H)) := by
  have : Module.FinitePresentation (𝓞 H) T.obj := .of_finite_of_finitePresentation _ _
  rw [TauCeti.Algebra.Etale.card_algHom_eq_rankAtStalk]
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat T.obj bot_le).symm

private theorem lgm_integral_points (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) :
    Function.Bijective fun f : T.obj →ₐ[𝓞 H] 𝓞 Hb ↦
      (IsScalarTower.toAlgHom (𝓞 H) (𝓞 Hb) Hb).comp f := by
  refine ⟨fun f g h ↦ AlgHom.ext fun x ↦ RingOfIntegers.ext (AlgHom.congr_fun h x), ?_⟩
  intro φ
  have hi (x : T.obj) : IsIntegral ℤ (φ x) :=
    isIntegral_trans (R := ℤ) (A := 𝓞 H) _ ((Algebra.IsIntegral.isIntegral (R := 𝓞 H) x).map φ)
  refine ⟨{ toFun := fun x ↦ ⟨φ x, hi x⟩
            map_zero' := RingOfIntegers.ext (map_zero φ)
            map_one' := RingOfIntegers.ext (map_one φ)
            map_add' := fun x y ↦ RingOfIntegers.ext (map_add φ x y)
            map_mul' := fun x y ↦ RingOfIntegers.ext (map_mul φ x y)
            commutes' := fun b ↦ RingOfIntegers.ext (φ.commutes b) }, AlgHom.ext fun _ ↦ rfl⟩

private theorem lgm_points (T : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    {L : Type} [Field L] [IsSepClosed L] [Algebra (𝓞 H) L] (r : 𝓞 Hb →ₐ[𝓞 H] L) :
    Function.Bijective fun f : T.obj →ₐ[𝓞 H] 𝓞 Hb ↦ r.comp f := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun f g h ↦
    unramified_maps_eq r.toRingHom f g (AlgHom.congr_fun h), ?_⟩
  rw [Nat.card_eq_of_bijective _ (lgm_integral_points T), lgm_card, lgm_card]

-- Compatible isomorphism on the entire category of coefficient algebras.
private theorem lgm_coeff_path {L L' : Type} [Field L] [Field L'] [IsSepClosed L]
    [IsSepClosed L'] [Algebra (𝓞 H) L] [Algebra (𝓞 H) L']
    (j : 𝓞 Hb →ₐ[𝓞 H] L) (r : 𝓞 Hb →ₐ[𝓞 H] L') :
    ∃ e : CommAlgCat.FiniteEtale.fiber.{0} (𝓞 H) L ≅ CommAlgCat.FiniteEtale.fiber (𝓞 H) L',
      ∀ (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) (f : T.obj →ₐ[𝓞 H] 𝓞 Hb),
        e.hom.app (op T) (j.comp f) = r.comp f := by
  let e (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) :=
    (Equiv.ofBijective _ (lgm_points T j)).symm.trans (Equiv.ofBijective _ (lgm_points T r))
  have he (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) (f : T.obj →ₐ[𝓞 H] 𝓞 Hb) :
      e T (j.comp f) = r.comp f :=
    congrArg (fun t ↦ r.comp t) ((Equiv.ofBijective _ (lgm_points T j)).symm_apply_apply f)
  refine ⟨NatIso.ofComponents (fun T ↦ FintypeCat.equivEquivIso (e T.unop)) ?_, he⟩
  intro T S a
  refine FintypeCat.hom_ext _ _ fun x ↦ ?_
  obtain ⟨f, rfl⟩ := (lgm_points T.unop j).surjective x
  exact (he S.unop (f.comp a.unop.hom.hom)).trans
    (congrArg (fun z ↦ z.comp a.unop.hom.hom) (he T.unop f).symm)

end

section

-- Extend the specified prime to the integers in the full algebraic closure.
private theorem lgm_extend (w : Reduction D) :
    ∃ r : 𝓞 Hb →+* AlgebraicClosure k,
      r.comp (algebraMap (𝓞 Hur) (𝓞 Hb)) = w.red := by
  let I := RingHom.ker w.red
  have : I.IsPrime := RingHom.ker_isPrime w.red
  obtain ⟨q, hq, ho⟩ := (inferInstance : Nonempty (I.primesOver (𝓞 Hb))).some
  let := (RingHom.kerLift w.red).toAlgebra
  have : Algebra.IsAlgebraic (𝓞 Hur ⧸ I) (𝓞 Hb ⧸ q) :=
    (Algebra.IsIntegral.tower_top (𝓞 Hur)).isAlgebraic
  have : Module.IsTorsionFree (𝓞 Hur ⧸ I) (AlgebraicClosure k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective w.red)
  have : Module.IsTorsionFree (𝓞 Hur ⧸ I) (𝓞 Hb ⧸ q) :=
    FaithfulSMul.to_isTorsionFree _ _
  let χ : (𝓞 Hb ⧸ q) →ₐ[𝓞 Hur ⧸ I] AlgebraicClosure k := IsAlgClosed.lift
  exact ⟨χ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a ↦
    χ.commutes (Ideal.Quotient.mk I a)⟩

private def lgm_test (U : TestOverX M) (L : Type) [Field L] [Algebra U.test.carrier L] :
    EquivariantFiniteEtaleCover M ⥤ FintypeCat.{0} :=
  let T : EquivariantFiniteEtaleCover M ⥤ (CommAlgCat.FiniteEtale U.test.carrier)ᵒᵖ :=
    { obj := fun Y ↦ op (Y.cover.alg U)
      map := fun f ↦ (CommAlgCat.FiniteEtale.ofHom (f.toCoverHom.app U)).op
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  T ⋙ CommAlgCat.FiniteEtale.fiber U.test.carrier L

private theorem lgm_test_path (U : TestOverX M) (L : Type) [Field L] [Algebra U.test.carrier L] :
    letI := U.test.algebraMapB.toAlgebra
    letI := ((algebraMap U.test.carrier L).comp U.test.algebraMapB).toAlgebra
    ∃ e : pullbackToQuotient M ⋙ lgm_test U L ≅
      Action.forget _ Fˣ ⋙ CommAlgCat.FiniteEtale.fiber (𝓞 H) L,
      ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
        (x : (lgm_test U L).obj ((pullbackToQuotient M).obj P)) (s : P.V.unop.obj),
        let y : P.V.unop.obj →ₐ[𝓞 H] L := e.hom.app P x
        let x' : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[U.test.carrier] L := x
        y s = x' (1 ⊗ₜ[𝓞 H] s) := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := ((algebraMap U.test.carrier L).comp U.test.algebraMapB).toAlgebra
  have : IsScalarTower (𝓞 H) U.test.carrier L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨NatIso.ofComponents (fun P ↦ FintypeCat.equivEquivIso
    (AlgHom.liftEquiv (𝓞 H) U.test.carrier P.V.unop.obj L).symm) ?_, fun _ _ _ ↦ rfl⟩
  intro P Q f
  refine FintypeCat.hom_ext _ _ fun x ↦ AlgHom.ext fun s ↦ ?_
  let a : Q.V.unop.obj →ₐ[𝓞 H] P.V.unop.obj := f.hom.unop.hom.hom
  let y : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[U.test.carrier] L := x
  change y (Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier) a
    (1 ⊗ₜ[𝓞 H] s)) = y (1 ⊗ₜ[𝓞 H] a s)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

private theorem lgm_path_on_tests (U U' : TestOverX M) (L L' : Type) [Field L] [Field L']
    [IsSepClosed L] [IsSepClosed L'] [Algebra U.test.carrier L] [Algebra U'.test.carrier L']
    (j : 𝓞 Hb →+* L) (r : 𝓞 Hb →+* L')
    (hj : ∀ b, j (algebraMap (𝓞 H) (𝓞 Hb) b) = algebraMap U.test.carrier L (U.test.algebraMapB b))
    (hr : ∀ b, r (algebraMap (𝓞 H) (𝓞 Hb) b) = algebraMap U'.test.carrier L' (U'.test.algebraMapB b)) :
    letI := U.test.algebraMapB.toAlgebra
    letI := U'.test.algebraMapB.toAlgebra
    ∃ e : lgm_test U L ≅ lgm_test U' L',
      ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
        (x : (lgm_test U L).obj ((pullbackToQuotient M).obj P)) (f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb),
        let x' : (U.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[U.test.carrier] L := x
        let y' : (U'.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[U'.test.carrier] L' :=
          e.hom.app ((pullbackToQuotient M).obj P) x
        (∀ s, x' (1 ⊗ₜ[𝓞 H] s) = j (f s)) → ∀ s, y' (1 ⊗ₜ[𝓞 H] s) = r (f s) := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := U'.test.algebraMapB.toAlgebra
  let _ := ((algebraMap U.test.carrier L).comp U.test.algebraMapB).toAlgebra
  let _ := ((algebraMap U'.test.carrier L').comp U'.test.algebraMapB).toAlgebra
  let J : 𝓞 Hb →ₐ[𝓞 H] L := { j with commutes' := hj }
  let R : 𝓞 Hb →ₐ[𝓞 H] L' := { r with commutes' := hr }
  obtain ⟨a, ha⟩ := lgm_test_path U L
  obtain ⟨b, hb⟩ := lgm_test_path U' L'
  obtain ⟨d, hd⟩ := lgm_coeff_path J R
  let _ := gluing_integralQuotient_pullback_isEquivalence M
  let W := (Functor.whiskeringLeft _ _ FintypeCat.{0}).obj (pullbackToQuotient M)
  let t : W.obj (lgm_test U L) ≅ W.obj (lgm_test U' L') :=
    a ≪≫ Functor.isoWhiskerLeft (Action.forget _ Fˣ) d ≪≫ b.symm
  let e := W.preimageIso t
  refine ⟨e, ?_⟩
  intro P x f x' y' hx s
  have hx' : a.hom.app P x = J.comp f := AlgHom.ext fun z ↦ (ha P x z).trans (hx z)
  have he : W.map e.hom ≫ b.hom = a.hom ≫ (Functor.isoWhiskerLeft (Action.forget _ Fˣ) d).hom := by
    rw [show W.map e.hom = t.hom from W.map_preimage _]
    simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, b.inv_hom_id, Category.comp_id]
  have hv : b.hom.app P (e.hom.app ((pullbackToQuotient M).obj P) x) =
      d.hom.app P.V (a.hom.app P x) := ConcreteCategory.congr_hom (NatTrans.congr_app he P) x
  rw [hx'] at hv
  exact (hb P (e.hom.app ((pullbackToQuotient M).obj P) x) s).symm.trans
    (AlgHom.congr_fun (hv.trans (hd P.V.unop f)) s)

end

section

private def lgm_dense_point (p : Points M A) : Point M (Zv (integral D)) where
  x := (closedPoint p).x
  rank := p.pb.rank
  Ω := p.pb.Ω
  alg := p.pb.alg

private theorem lgm_horizontal_coeff {K L : Type} [Field K] [Field L] (i : K →+* L) (x : K) :
    algebraMap L (HorizontalField L) (i x) = HorizontalField.map i (algebraMap K (HorizontalField K) x) := by
  apply (HorizontalField.toLaurentSeries L).injective
  change HahnSeries.ofPowerSeries ℤ L (PowerSeries.C (i x)) =
    (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C x)).map i
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
  ext n
  by_cases h : n = 0
  · subst n; simp [HahnSeries.C_apply]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (w : Reduction D) (p : Points M A)

private def lgm_j : 𝓞 Hb →+* Ω :=
  ((algebraMap (HorizontalField Hb) Ω).comp (algebraMap Hb (HorizontalField Hb))).comp
    (algebraMap (𝓞 Hb) Hb)

private theorem lgm_j_base (M : IntegralModel c) (b : 𝓞 H) :
    lgm_j (H := H) Ω (algebraMap (𝓞 H) (𝓞 Hb) b) =
      horizontalRingHomFromGeneric c Ω ((horizontalTestObj M).test.algebraMapB b) := by
  refine congrArg (algebraMap (HorizontalField Hb) Ω) ?_
  exact (lgm_horizontal_coeff (algebraMap H Hb) (algebraMap (𝓞 H) H b)).trans
    (congrArg (HorizontalField.map (algebraMap H Hb))
      ((horizontalLogEquiv c).symm.commutes _).symm)

private theorem lgm_r_base (r : 𝓞 Hb →+* AlgebraicClosure k)
    (hr : r.comp (algebraMap (𝓞 Hur) (𝓞 Hb)) = w.red) (b : 𝓞 H) :
    p.specialEmbedding (r (algebraMap (𝓞 H) (𝓞 Hb) b)) =
      algebraMap p.pb.x.test.carrier p.pb.Ω (p.pb.x.test.algebraMapB b) := by
  rw [IsScalarTower.algebraMap_apply (𝓞 H) (𝓞 Hur) (𝓞 Hb),
    ← RingHom.comp_apply r (algebraMap (𝓞 Hur) (𝓞 Hb)), hr, w.over]
  exact congrArg (algebraMap p.pb.x.test.carrier p.pb.Ω)
    ((RingHom.congr_fun p.pb.x.comm (algebraMap (𝓞 H) V b)).trans
      (RingHom.congr_fun p.pb.x.commutes b))

private theorem lgm_full_path :
    letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    letI := p.pb.x.test.algebraMapB.toAlgebra
    ∃ (r : 𝓞 Hb →+* AlgebraicClosure k)
      (a : globalFiber M Ω ≅ lgm_test p.pb.x.toTestOverX p.pb.Ω),
      r.comp (algebraMap (𝓞 Hur) (𝓞 Hb)) = w.red ∧
      ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
        (x : (globalFiber M Ω).obj ((pullbackToQuotient M).obj P)) (f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb),
        let x' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
        let y' : (p.pb.x.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[p.pb.x.test.carrier] p.pb.Ω :=
          a.hom.app ((pullbackToQuotient M).obj P) x
        (∀ s, x' (1 ⊗ₜ[𝓞 H] s) = lgm_j (H := H) Ω (f s)) →
          ∀ s, y' (1 ⊗ₜ[𝓞 H] s) = p.specialEmbedding (r (f s)) := by
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ := p.pb.x.test.algebraMapB.toAlgebra
  let _ : Algebra (horizontalTestObj M).test.carrier Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  obtain ⟨r, hr⟩ := lgm_extend w
  obtain ⟨a, ha⟩ := lgm_path_on_tests (horizontalTestObj M) p.pb.x.toTestOverX Ω p.pb.Ω
    (lgm_j (H := H) Ω) (p.specialEmbedding.comp r) (lgm_j_base Ω M) (lgm_r_base w p r hr)
  exact ⟨r, a, hr, ha⟩

end

section

private theorem lgm_induced_app {C C' : Type 1} [Category.{1} C] [Category.{1} C']
    {Φ : C ⥤ FintypeCat.{0}} {Ψ : C' ⥤ FintypeCat.{0}}
    (T : C ⥤ C') (path : Φ ≅ T ⋙ Ψ) (y : Aut Ψ) (Y : C) (x : Φ.obj Y) :
    path.hom.app Y ((induced T path y).asIso.hom.app Y x) =
      y.asIso.hom.app (T.obj Y) (path.hom.app Y x) := by
  have he : (induced T path y).asIso.hom ≫ path.hom =
      path.hom ≫ (Functor.isoWhiskerLeft T y.asIso).hom := by
    rw [induced_apply]
    change (path.hom ≫ (Functor.isoWhiskerLeft T y.asIso).hom ≫ path.inv) ≫ path.hom = _
    simp only [Category.assoc, path.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ => f.app Y x) he

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (p : Points M A)

private theorem lgm_lift (path : vFiber M Ω D ≅ extendCovers M D ⋙ p.integralFiber)
    (γ : Aut p.integralFiber) :
    haveI : Normal H Hur := maximalUnramifiedExtension_normal
    ∃ δ : Aut (genericFiberFunctor F H H Ω),
      vCoordinates M Ω D (induced (extendCovers M D) path γ) =
        (AlgEquiv.restrictNormalHom Hur (arithPiToGal F H H Ω δ),
          lambdaV F D.v (genericPiToScalar F H H Ω δ)) ∧
      ∀ (Y : (continuousAtPlace M D).FullSubcategory) (x : (vFiber M Ω D).obj Y),
        path.hom.app Y ((genericToIntegralPi M H Ω δ).asIso.hom.app Y.obj x) =
          γ.asIso.hom.app ((extendCovers M D).obj Y) (path.hom.app Y x) := by
  have : Normal H Hur := maximalUnramifiedExtension_normal
  obtain ⟨β, hβ⟩ := quotient_surjective M Ω D (induced (extendCovers M D) path γ)
  obtain ⟨δ, hδ⟩ := arithToIntegralPi_H_surjective M Ω β
  have ht : quotient M Ω D (genericToIntegralPi M H Ω δ) =
      induced (extendCovers M D) path γ := (congrArg (quotient M Ω D) hδ).trans hβ
  refine ⟨δ, ?_, fun Y x ↦ ?_⟩
  · refine ((congrArg (vCoordinates M Ω D) ht).symm.trans
      (vCoordinates_apply M Ω D (genericToIntegralPi M H Ω δ))).trans ?_
    exact congrArg (Prod.map id (lambdaV F D.v)) ((integralPiToProd_spec M Ω).2.2 δ)
  · have hv := lgm_induced_app (extendCovers M D) path γ Y x
    let B : Aut (globalFiber M Ω) := genericToIntegralPi M H Ω δ
    have he : (quotient M Ω D B).asIso.hom.app Y x = B.asIso.hom.app Y.obj x :=
      lgm_induced_app (Ψ := globalFiber M Ω) (continuousAtPlace M D).ι
        (Iso.refl (vFiber M Ω D)) B Y x
    have h := congrArg (fun t : Aut (vFiber M Ω D) ↦ t.asIso.hom.app Y x) ht
    exact (congrArg (path.hom.app Y) (he.symm.trans h)).trans hv

end

section

private theorem lgm_coeff_test (w : Reduction D) (σ : ΠB) (s : Gal(AlgebraicClosure k / k))
    (h : ∀ (L : IntermediateField H Hb), IsFiniteUnramifiedSubextension H L →
      ∀ (hle : L ≤ Hur) (x : 𝓞 L),
        let j := RingOfIntegers.mapAlgHom (IntermediateField.inclusion hle)
        w.red (σ • j x) = s (w.red (j x))) : σ = delta w s := by
  let τ := delta w s
  -- Test equality on each generator of the supremum defining the unramified field.
  let J := σ.toAlgHom.fieldEqualizer τ.toAlgHom
  suffices hJ : Hur ≤ IntermediateField.lift J from
    AlgEquiv.ext fun x ↦ (IntermediateField.mem_lift («E» := J) x).mp (hJ x.property)
  conv_lhs => rw [maximalUnramifiedExtension_def]
  refine iSup₂_le fun L hL ↦ ?_
  have hle : L ≤ Hur := by
    rw [maximalUnramifiedExtension_def]
    exact le_iSup₂_of_le L hL le_rfl
  have htest := h L hL hle
  obtain ⟨hfin, hu⟩ := hL
  let : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  let i := IntermediateField.inclusion hle
  let j := RingOfIntegers.mapAlgHom i
  have he := unramified_maps_eq w.red ((RingOfIntegers.mapAlgHom σ).comp j)
    ((RingOfIntegers.mapAlgHom τ).comp j) (fun x ↦ by
      obtain ⟨y, hy, hred⟩ := delta_apply w s (j x)
      exact (htest x).trans (hred.symm.trans (congrArg w.red (RingOfIntegers.ext hy))))
  have he' (x : 𝓞 L) : σ (i (x : L)) = τ (i (x : L)) :=
    congrArg RingOfIntegers.val (AlgHom.congr_fun he x)
  intro x hx
  let y : L := ⟨x, hx⟩
  apply (IntermediateField.mem_lift («E» := J) (i y)).mpr
  refine (AlgHom.mem_fieldEqualizer _ _ _).mpr ?_
  obtain ⟨a, b, _, hy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  rw [← hy, map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (he' a) (he' b)

end

section
open TauCeti FintypeCatDiscrete
-- The dense lifts of GeometricGenericFibre, retaining their evaluation on integral tensors.
section GenericLifts
variable (F H)

private def lgm1973_emb {K Kbar Ω : Type} [Field K] [Field Kbar] [Field Ω] [Algebra K Kbar] [Algebra Kbar Ω]
    [Algebra K Ω] [IsScalarTower K Kbar Ω] [IsAlgClosed Kbar]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K Kbar) :
    Gal(L/K) ≃ (HorizontalField K ⊗[K] L →ₐ[HorizontalField K] Ω) :=
  (Normal.algHomEquivAut K Kbar L).symm.trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω Kbar (fun _ ↦ IsAlgClosed.splits _)).trans
      (Algebra.TensorProduct.liftEquivRight _ _ _ _))

private theorem lgm1973_emb_apply {K Kbar Ω : Type} [Field K] [Field Kbar] [Field Ω] [Algebra K Kbar]
    [Algebra Kbar Ω] [Algebra K Ω] [IsScalarTower K Kbar Ω] [IsAlgClosed Kbar]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K Kbar) (σ : Gal(L/K)) (x : L) :
    lgm1973_emb (Ω := Ω) L σ (1 ⊗ₜ[K] x) = algebraMap Kbar Ω (σ x).val := by
  rw [lgm1973_emb, Equiv.trans_apply, Equiv.trans_apply, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem lgm1973_sheet_injective (A B I : Type*) [Field A] [Field B] [Algebra A B] :
    Function.Injective (fun i : I ↦ (Algebra.ofId A B).comp (Pi.evalAlgHom A _ i)) := by
  classical
  intro i j h
  by_contra hij
  have he := DFunLike.congr_fun h (Function.update (0 : I → A) i 1)
  apply one_ne_zero (α := B)
  simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Function.update_self,
    Function.update_of_ne (Ne.symm hij), Pi.zero_apply, map_zero, map_one] using he

/-- Extend a substitution on the base to the algebraic elements of the geometric field.
This also works when the geometric field is transcendental over the base. -/
private theorem lgm1973_extend {B Ω : Type} [Field B] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] (s : B →+* B) :
    ∃ g : algebraicClosure B Ω →+* Ω, ∀ b,
      g (algebraMap B (algebraicClosure B Ω) b) = algebraMap B Ω (s b) := by
  suffices ∀ (L : Type) [Field L] [Algebra B L] [Algebra.IsAlgebraic B L],
      ∃ g : L →+* Ω, ∀ b, g (algebraMap B L b) = algebraMap B Ω (s b) from
    this (algebraicClosure B Ω)
  intro L _ _ _
  let i := (algebraMap B Ω).comp s
  let _ := i.toAlgebra
  let g : L →ₐ[B] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.commutes⟩

variable (K Ω : Type) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure H)]
  [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

local notation "B" => HorizontalField (AlgebraicClosure H)

/-- Compose on the right with the action on the cover, and on the left with a lift of
a substitution that cancels the induced action on the base. -/
private theorem lgm1973_transport (a : Fˣ) (s : B →+* B)
    (hs : ∀ x, s (HorizontalField.map (algebraMap K (AlgebraicClosure H))
      (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) x)) =
        HorizontalField.map (algebraMap K (AlgebraicClosure H)) x) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∃ γ : Aut (genericFiberFunctor F H K Ω),
      ∀ (Y₀ : EquivariantGenericCover F K) (φ : Y₀.alg.obj →ₐ[HorizontalField K] Ω)
        (x : Y₀.alg.obj) (b : B), φ (Y₀.act a x) = algebraMap B Ω b →
        (show Y₀.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app Y₀ φ) x =
          algebraMap B Ω (s b) := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ := (HorizontalField.map (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower (HorizontalField K) B Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure H) B).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap B Ω).injective
  obtain ⟨g, hg⟩ := lgm1973_extend (Ω := Ω) s
  let T := genericFiberFunctor F H K Ω
  let t (Y₀ : EquivariantGenericCover F K) (φ : Y₀.alg.obj →ₐ[HorizontalField K] Ω) :
      Y₀.alg.obj →+* algebraicClosure B Ω :=
    (φ.toRingHom.comp (Y₀.act a).toRingHom).codRestrict _ fun x ↦
      mem_algebraicClosure_iff.mpr
        (((Algebra.IsIntegral.isIntegral (R := HorizontalField K) (Y₀.act a x)).map φ).tower_top
          (A := B)).isAlgebraic
  have ht (Y₀ : EquivariantGenericCover F K) (φ : Y₀.alg.obj →ₐ[HorizontalField K] Ω)
      (x : Y₀.alg.obj) (b : B) (h : φ (Y₀.act a x) = algebraMap B Ω b) :
      g (t Y₀ φ x) = algebraMap B Ω (s b) :=
    (congrArg g (show t Y₀ φ x = algebraMap B _ b from Subtype.ext h)).trans (hg b)
  let u (Y₀ : EquivariantGenericCover F K) (φ : Y₀.alg.obj →ₐ[HorizontalField K] Ω) :
      Y₀.alg.obj →ₐ[HorizontalField K] Ω :=
    { g.comp (t Y₀ φ) with
      commutes' := fun x ↦ (ht Y₀ φ _ _ (by
        rw [Y₀.act_algebraMap, φ.commutes]
        rfl)).trans (congrArg (algebraMap B Ω) (hs x)) }
  have hi (Y₀) : Function.Injective (u Y₀) := by
    intro φ ψ h
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (Y₀.act a).surjective x
    exact congrArg Subtype.val (g.injective (show g (t Y₀ φ y) = g (t Y₀ ψ y) from
      AlgHom.congr_fun h y))
  let e (Y₀) : T.obj Y₀ ≃ T.obj Y₀ :=
    Equiv.ofBijective (u Y₀) ⟨hi Y₀, Finite.surjective_of_injective (hi Y₀)⟩
  refine ⟨Aut.of (NatIso.ofComponents (fun Y₀ ↦ FintypeCat.equivEquivIso (e Y₀)) ?_), ht⟩
  intro Y₀ C f
  refine FintypeCat.hom_ext _ _ fun φ ↦ AlgHom.ext fun x ↦ ?_
  exact congrArg g (Subtype.ext (congrArg (show Y₀.alg.obj →ₐ[HorizontalField K] Ω from φ)
    (f.comm a x).symm))

private theorem lgm1973_scale_map {K L : Type} [Field K] [Field L]
    (i : K →+* L) (a : Kˣ) (f : HorizontalField K) :
    zScaleEquiv (Units.map i.toMonoidHom a) (HorizontalField.map i f) =
      HorizontalField.map i (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries L).injective
  ext n
  rw [zScaleEquiv_coeff]
  change ((Units.map i.toMonoidHom a ^ n : Lˣ) : L) *
      i ((HorizontalField.toLaurentSeries K f).coeff n) =
    i ((HorizontalField.toLaurentSeries K (zScaleEquiv a f)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

open ProfiniteGrp.ProfiniteCompletion

private theorem lgm1973_coeff_act {J : Type} [Field J] [Algebra F J] [Algebra J (AlgebraicClosure H)]
    (L : FiniteGaloisIntermediateField J (AlgebraicClosure H)) (a : Fˣ) (x : HorizontalField J)
    (y : L) :
    (coeffGaloisCover F H J L).act a (x ⊗ₜ[J] y) =
      zScaleEquiv (Units.map (algebraMap F J).toMonoidHom a) x ⊗ₜ[J] y := by
  have : Algebra.Etale J L := (coeffGaloisCover_finiteEtale H J L).2
  exact genericTensorAct_tmul F J ⟨op (CommAlgCat.FiniteEtale.of J L), 1⟩ a x y

-- Evaluating the base change of a point on a pure coefficient recovers the point.
private theorem lgm1973_base_eval (Y₀ : EquivariantGenericCover F H)
    (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H Hb))).toAlgebra
    letI : Algebra (HorizontalField H) (HorizontalField H) :=
      (HorizontalField.map (algebraMap H H)).toAlgebra
    let D := (genericCoverBaseChange F H H).obj Y₀
    ∀ (φ : Y₀.alg.obj →ₐ[HorizontalField H] Ω) (x : Y₀.alg.obj),
      (show D.alg.obj →ₐ[HorizontalField H] Ω from
        (genericFiberBaseChangeIso F H H H Ω).hom.app Y₀ φ)
        (D.act a (1 ⊗ₜ[HorizontalField H] x)) = φ (Y₀.act a x) := by
  let _ : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H Hb))).toAlgebra
  let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
  intro D φ x
  let ψ : D.alg.obj →ₐ[HorizontalField H] Ω :=
    (genericFiberBaseChangeIso F H H H Ω).hom.app Y₀ φ
  change ψ (genericBaseChangeAct F Y₀ a (1 ⊗ₜ[HorizontalField H] x)) = _
  rw [genericBaseChangeAct_tmul, map_one]
  exact AlgHom.congr_fun ((FintypeCat.equivEquivIso.symm
    ((genericFiberBaseChangeIso F H H H Ω).app Y₀)).symm_apply_apply φ) (Y₀.act a x)

private theorem lgm1973_substitution (σ : Gal(Hb/H)) (u : Hˣ) :
    let i := algebraMap H Hb
    ∃ s : B →+* B, (∀ x, s (HorizontalField.map i (zScaleEquiv u x)) = HorizontalField.map i x) ∧
      ∀ x, s (algebraMap Hb B x) = algebraMap Hb B (σ x) := by
  let i := algebraMap H Hb
  let e := zScaleEquiv (Units.map i.toMonoidHom u)
  let s := (HorizontalField.map σ.toRingEquiv.toRingHom).comp e.symm.toRingEquiv.toRingHom
  have hs (x) : s (HorizontalField.map i (zScaleEquiv u x)) = HorizontalField.map i x := by
    change HorizontalField.map σ.toRingEquiv.toRingHom (e.symm (HorizontalField.map i (zScaleEquiv u x))) = _
    rw [e.symm_apply_eq.mpr (lgm1973_scale_map i u x).symm]
    apply (HorizontalField.toLaurentSeries Hb).injective
    ext n
    exact σ.commutes _
  have hc (x : Hb) : s (algebraMap Hb B x) = algebraMap Hb B (σ x) := by
    change HorizontalField.map σ.toRingEquiv.toRingHom (e.symm (algebraMap Hb B x)) = _
    rw [e.symm.commutes]
    exact (lgm_horizontal_coeff σ.toRingEquiv.toRingHom x).symm
  exact ⟨s, hs, hc⟩

-- Retain the action on coefficients when constructing the dense lifts of GenericFibres.
private theorem lgm1973_lift (σ : Gal(Hb/H)) (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H Hb))).toAlgebra
    ∃ γ : Aut (genericFiberFunctor F H H Ω),
      arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
      ∀ (Y₀ : EquivariantGenericCover F H) (φ : Y₀.alg.obj →ₐ[HorizontalField H] Ω)
        (x : Y₀.alg.obj) (b : Hb), φ (Y₀.act a x) = ((algebraMap B Ω).comp (algebraMap Hb B)) b →
        (show Y₀.alg.obj →ₐ[HorizontalField H] Ω from
          (genericPiMap F H H H Ω γ).asIso.hom.app Y₀ φ) x = ((algebraMap B Ω).comp (algebraMap Hb B)) (σ b) := by
  let _ : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H Hb))).toAlgebra
  let _ : Algebra Hb Ω := ((algebraMap B Ω).comp (algebraMap Hb B)).toAlgebra
  let _ : Algebra H Ω := ((algebraMap Hb Ω).comp (algebraMap H Hb)).toAlgebra
  have : IsScalarTower H Hb Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap B Ω) (lgm_horizontal_coeff _ x)
  let i := algebraMap H Hb
  let u := Units.map (algebraMap F H).toMonoidHom a
  obtain ⟨s, hs, hc⟩ := lgm1973_substitution H σ u
  obtain ⟨γ, hγ⟩ := lgm1973_transport F H H Ω a s hs
  refine ⟨γ, Prod.ext ?_ ?_, ?_⟩
  · change arithPiToGal F H H Ω γ = σ
    refine AlgEquiv.ext fun x ↦ ?_
    have : IsGalois H Hb := ⟨⟩
    let L := FiniteGaloisIntermediateField.adjoin H {x}
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
    let Y₀ := coeffGaloisCover F H H L
    let φ : Y₀.alg.obj →ₐ[HorizontalField H] Ω := lgm1973_emb L 1
    apply (algebraMap Hb Ω).injective
    refine (arithPiToGal_spec F H H Ω γ L y).symm.trans ?_
    refine (hγ Y₀ φ (1 ⊗ₜ[H] y) (algebraMap Hb B x) ?_).trans (congrArg (algebraMap B Ω) (hc x))
    refine (congrArg φ (lgm1973_coeff_act F H L a 1 y)).trans ?_
    exact (congrArg (fun t : HorizontalField H ↦ φ (t ⊗ₜ[H] y))
      (map_one (zScaleEquiv u))).trans (lgm1973_emb_apply L 1 y)
  · change genericPiToScalar F H H Ω γ = etaFn (GrpCat.of Fˣ) a
    refine Subtype.ext (funext fun N ↦ ?_)
    let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
    let ev (q : Q) : (Q → HorizontalField H) →ₐ[HorizontalField H] Ω :=
      (Algebra.ofId (HorizontalField H) Ω).comp (Pi.evalAlgHom _ _ q)
    apply lgm1973_sheet_injective (HorizontalField H) Ω Q
    refine (genericPiToScalar_spec F H H Ω γ N).symm.trans (AlgHom.ext fun x ↦ ?_)
    let y := x (QuotientGroup.mk a * (1 : Q))
    refine (hγ (scalarQuotientCover F H N) (ev 1) x
      (HorizontalField.map i (zScaleEquiv u y)) rfl).trans ?_
    refine (congrArg (algebraMap B Ω) (hs y)).trans ?_
    change algebraMap (HorizontalField H) Ω (x (QuotientGroup.mk a * (1 : Q))) =
      algebraMap (HorizontalField H) Ω (x (QuotientGroup.mk a))
    rw [mul_one]
  · intro Y₀ φ x b h
    let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
    let D := (genericCoverBaseChange F H H).obj Y₀
    let ψ : D.alg.obj →ₐ[HorizontalField H] Ω :=
      (genericFiberBaseChangeIso F H H H Ω).hom.app Y₀ φ
    exact (hγ D ψ (1 ⊗ₜ[HorizontalField H] x) (algebraMap Hb B b)
      ((lgm1973_base_eval F H Ω Y₀ a φ x).trans h)).trans (congrArg (algebraMap B Ω) (hc b))

end GenericLifts

section IntegralComparison

private theorem lgm1973_pullback_act (M : IntegralModel c)
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) (a : Fˣ) (r : P.V.unop.obj) :
    let T := horizontalTestObj M
    letI := T.test.algebraMapB.toAlgebra
    ((restrictToHorizontal M).obj ((pullbackToQuotient M).obj P)).act a
        ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] ((P.ρ a).asHom.unop).hom.hom r := by
  let T := horizontalTestObj M
  let := T.test.algebraMapB.toAlgebra
  let D := (pullbackToQuotient M).obj P
  let φ := horizontalActionTestHom M a
  let ψ : T.test.carrier →ₐ[𝓞 H] T.test.carrier :=
    { φ.hom.toRingHom with commutes' := fun b ↦ RingHom.congr_fun φ.hom.commutes b }
  have hp : D.cover.pullbackMap φ ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] r :=
    (Algebra.TensorProduct.map_tmul ψ (AlgHom.id (𝓞 H) P.V.unop.obj) 1 r).trans
      (congrArg₂ (fun b s ↦ b ⊗ₜ[𝓞 H] s) (map_one ψ) (AlgHom.id_apply r))
  exact (restrictToHorizontal_obj_act M D a _).trans ((congrArg (D.act a T) hp).trans rfl)

variable (M : IntegralModel c) (Ω : Type) [Field Ω] [IsSepClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

open ProfiniteGrp.ProfiniteCompletion

local notation "B" => HorizontalField (AlgebraicClosure H)

-- On a pulled-back cover, the logarithmic change of variable leaves 1 ⊗ s unchanged.
private theorem lgm1973_integral_lift (σ : Gal(Hb/H)) (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    let j := (algebraMap B Ω).comp (algebraMap Hb B)
    ∃ γ : Aut (genericFiberFunctor F H H Ω),
      arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
      ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
        (x : (horizontalFiberFunctor M Ω).obj ((pullbackToQuotient M).obj P))
        (s : P.V.unop.obj) (b : Hb),
        let y := (genericToIntegralPi M H Ω γ).asIso.hom.app ((pullbackToQuotient M).obj P) x
        let x' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
        let y' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := y
        x' (1 ⊗ₜ[𝓞 H] ((P.ρ a).asHom.unop).hom.hom s) = j b →
          y' (1 ⊗ₜ[𝓞 H] s) = j (σ b) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  obtain ⟨γ, hγ, hh⟩ := lgm1973_lift F H Ω σ a
  refine ⟨γ, hγ, ?_⟩
  intro P x s b y x' y' h
  let Y := (pullbackToQuotient M).obj P
  let Y₀ := (restrictToHorizontal M).obj Y
  let A := (horizontalToArithmeticGeneric c).obj Y₀
  let w : LogCoordAlg c Y₀ := ⟨(1 : HorizontalField H) ⊗ₜ[𝓞 H] s⟩
  refine hh A ((horizontalToGenericFiberIso M Ω).hom.app Y x) w b ?_
  exact (congrArg x' (lgm1973_pullback_act M P a s)).trans h

end IntegralComparison
end

section
open ProfiniteGrp.ProfiniteCompletion FintypeCatDiscrete

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

-- At a fixed Galois coordinate, a discrete scalar realizes any prescribed finite observation.
private theorem lgm_approx {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (u : Aut (genericFiberFunctor F H H Ω) → X) (hu : Continuous u)
    (δ : Aut (genericFiberFunctor F H H Ω)) :
    ∃ a : Fˣ, ∀ δ', arithPiToProd F H H Ω δ' =
      (arithPiToGal F H H Ω δ, etaFn (GrpCat.of Fˣ) a) → u δ' = u δ := by
  let P := arithPiToProd F H H Ω
  have hp := arithGenericPi_H_isHomeomorph_and_bijective F H Ω
  have ho := hp.2.isOpenMap _ ((isOpen_discrete {u δ}).preimage hu)
  let l := fun d : completion (GrpCat.of Fˣ) ↦ (arithPiToGal F H H Ω δ, d)
  have hl : Continuous l := continuous_const.prodMk continuous_id
  obtain ⟨a, β, hb, he⟩ := (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ)).exists_mem_open
    (ho.preimage hl)
    ⟨(P δ).2, δ, Set.mem_singleton _, rfl⟩
  exact ⟨a, fun δ' h ↦ (congrArg u (hp.1.1 (h.trans he.symm))).trans hb⟩

private theorem lgm_finite_action (M : IntegralModel c) (N : Index)
    (δ : Aut (genericFiberFunctor F H H Ω)) (Y : EquivariantFiniteEtaleCover M) :
    ∃ a : Fˣ, ∀ δ', arithPiToProd F H H Ω δ' =
        (arithPiToGal F H H Ω δ, etaFn (GrpCat.of Fˣ) a) →
      (lambdaV F D.v (genericPiToScalar F H H Ω δ)).val N =
        QuotientGroup.mk (Units.map (algebraMap F E).toMonoidHom a) ∧
      (genericToIntegralPi M H Ω δ').asIso.hom.app Y =
        (genericToIntegralPi M H Ω δ).asIso.hom.app Y := by
  let : DiscreteTopology (Eˣ ⧸ N.val.toSubgroup) :=
    QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  have ht : Continuous (PreGaloisCategory.autEmbedding (globalFiber M Ω)) :=
    continuous_induced_dom
  have hs : Continuous (fun z : Hat Eˣ ↦ z.val N) :=
    (continuous_apply N).comp continuous_subtypeVal
  have h := (hs.comp ((lambdaV F D.v).continuous.comp
    (genericPiToScalar F H H Ω).continuous)).prodMk
      (((continuous_apply Y).comp ht).comp (genericToIntegralPi M H Ω).continuous)
  obtain ⟨a, ha⟩ := lgm_approx Ω _ h δ
  refine ⟨a, fun δ' e ↦ ?_⟩
  have he := ha δ' e
  refine ⟨?_, congrArg (fun b : Aut ((globalFiber M Ω).obj Y) ↦ b.asIso.hom)
    (congrArg Prod.snd he)⟩
  have hd : genericPiToScalar F H H Ω δ' = etaFn (GrpCat.of Fˣ) a := congrArg Prod.snd e
  exact (congrArg Prod.fst he).symm.trans
    (congrArg (fun z : Hat Eˣ ↦ z.val N)
      ((congrArg (lambdaV F D.v) hd).trans (lambdaV_apply F D.v a)))

end

section

-- Extend the loop to the discrete presentation using full faithfulness of precomposition.
private theorem lgm_dense_loop (p : Points M A) (γ : Aut p.integralFiber) :
    ∃ β : Aut (lgm_dense_point p).fiber, ∀ (Y : Cover M (Z D)) (x : p.integralFiber.obj Y),
      β.asIso.hom.app (((denseMap (integral D)).restrict M).obj Y) x =
        γ.asIso.hom.app Y x := by
  let R := (denseMap (integral D)).restrict M
  let _ : R.IsEquivalence := dense M (Or.inl rfl)
  let W := (Functor.whiskeringLeft _ _ FintypeCat.{0}).obj R
  let z := (lgm_dense_point p).fiber
  let e : W.obj z ≅ W.obj z := γ.asIso
  refine ⟨Aut.of (W.preimageIso e), fun Y x ↦ ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (show W.map (W.preimageIso e).hom = e.hom from W.map_preimage _) Y) x

private def lgm_tests (p : Points M A) (β : Aut (lgm_dense_point p).fiber)
    (r : 𝓞 Hb →+* AlgebraicClosure k) (σ : Gal(Hb/H)) (d : Hat Eˣ) : Prop :=
  letI := (lgm_dense_point p).x.test.algebraMapB.toAlgebra
  ∀ (N : Index) (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
    (hP : continuousAtPlace M D ((pullbackToQuotient M).obj P))
    (f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb),
    let Y := (completeCovers M D).obj ⟨_, hP⟩
    ∃ (a : Fˣ) (x : (lgm_dense_point p).fiber.obj Y),
      d.val N = QuotientGroup.mk (Units.map (algebraMap F E).toMonoidHom a) ∧
      (∀ s : P.V.unop.obj, (lgm_dense_point p).value Y x (1 ⊗ₜ[𝓞 H] s) =
        p.specialEmbedding (r (f s))) ∧
      ∀ s : P.V.unop.obj, (lgm_dense_point p).value Y (β.asIso.hom.app Y x) (1 ⊗ₜ[𝓞 H] s) =
        p.specialEmbedding (r (σ • f ((P.ρ a).asHom.unop.hom.hom s)))

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (p : Points M A)

private theorem lgm_global_point (M : IntegralModel c)
    (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ) (f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb) :
    letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    ∃ x : (globalFiber M Ω).obj ((pullbackToQuotient M).obj P),
      let x' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
      ∀ s, x' (1 ⊗ₜ[𝓞 H] s) = lgm_j (H := H) Ω (f s) := by
  let U := horizontalTestObj M
  let _ : Algebra U.test.carrier Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := U.test.algebraMapB.toAlgebra
  let _ := ((algebraMap U.test.carrier Ω).comp U.test.algebraMapB).toAlgebra
  let j : 𝓞 Hb →ₐ[𝓞 H] Ω := { lgm_j (H := H) Ω with commutes' := lgm_j_base Ω M }
  obtain ⟨e, he⟩ := lgm_test_path U Ω
  let x := e.inv.app P (j.comp f)
  exact ⟨x, fun s ↦ (he P x s).symm.trans
    (AlgHom.congr_fun ((FintypeCat.equivEquivIso.symm (e.app P)).apply_symm_apply (j.comp f)) s)⟩

private theorem lgm_all_tests (r : 𝓞 Hb →+* AlgebraicClosure k)
    (a : globalFiber M Ω ≅ lgm_test p.pb.x.toTestOverX p.pb.Ω)
    (ha : letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
          letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
          letI := p.pb.x.test.algebraMapB.toAlgebra
          ∀ (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)
            (x : (globalFiber M Ω).obj ((pullbackToQuotient M).obj P)) (f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb),
            let x' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
            let y' : (p.pb.x.test.carrier ⊗[𝓞 H] P.V.unop.obj) →ₐ[p.pb.x.test.carrier] p.pb.Ω :=
              a.hom.app ((pullbackToQuotient M).obj P) x
            (∀ s, x' (1 ⊗ₜ[𝓞 H] s) = lgm_j (H := H) Ω (f s)) →
              ∀ s, y' (1 ⊗ₜ[𝓞 H] s) = p.specialEmbedding (r (f s)))
    (β : Aut (lgm_dense_point p).fiber) (δ : Aut (genericFiberFunctor F H H Ω))
    (hδ : ∀ (Y : (continuousAtPlace M D).FullSubcategory) (x : (vFiber M Ω D).obj Y),
      a.hom.app Y.obj ((genericToIntegralPi M H Ω δ).asIso.hom.app Y.obj x) =
        β.asIso.hom.app ((completeCovers M D).obj Y) (a.hom.app Y.obj x)) :
    lgm_tests p β r (arithPiToGal F H H Ω δ) (lambdaV F D.v (genericPiToScalar F H H Ω δ)) := by
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ := p.pb.x.test.algebraMapB.toAlgebra
  intro N P hP f Y
  let T := (pullbackToQuotient M).obj P
  obtain ⟨b, hb⟩ := lgm_finite_action Ω M N δ T
  let σ := arithPiToGal F H H Ω δ
  obtain ⟨τ, ht, he⟩ := lgm1973_integral_lift M Ω σ b
  obtain ⟨hd, hy⟩ := hb τ ht
  obtain ⟨x, hx⟩ := lgm_global_point Ω M P f
  refine ⟨b, a.hom.app T x, hd, ha P x f hx, ?_⟩
  let f' := ((RingOfIntegers.mapAlgHom σ).comp f).comp (P.ρ b).asHom.unop.hom.hom
  let y := (genericToIntegralPi M H Ω τ).asIso.hom.app T x
  have hh : a.hom.app T y = β.asIso.hom.app Y (a.hom.app T x) :=
    (congrArg (a.hom.app T) (ConcreteCategory.congr_hom hy x)).trans (hδ ⟨T, hP⟩ x)
  rw [← hh]
  exact ha P y f' (fun s ↦ he P x s (f ((P.ρ b).asHom.unop.hom.hom s)) (hx _))

end

-- The coefficient test uses the constant-cover construction of LocalCompletionCoefficients.
section
open Algebra.TensorProduct
variable {Q : Presentation D}

-- Work over the global integers on each test so that restriction keeps the same tensors.
private theorem lgm_tensor_ext {R B C S : Type*} [CommRing R] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R B] [Algebra R C]
    {f h : B ⊗[R] C →+* S}
    (heq : ∀ b t, f (b ⊗ₜ[R] t) = h (b ⊗ₜ[R] t)) : f = h := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t => exact heq b t
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[reducible] private def lgm_constantFamily
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) : Family M Q where
  alg U :=
    letI := U.test.algebraMapB.toAlgebra
    CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[𝓞 H] T.obj)
  pull {U W} f :=
    letI := U.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    mapRingHom (RingHom.id (𝓞 H)) f.φ.toRingHom (RingHom.id T.obj)
      f.φ.commutes rfl

private theorem lgm_constantFamily_pull_tmul
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) {U W : X M Q.base}
    (f : LocalCompletion.Arrow Q U W) (b : U.test.carrier) (t : T.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    (lgm_constantFamily T).pull f (b ⊗ₜ[𝓞 H] t) = f.φ.toRingHom b ⊗ₜ[𝓞 H] t := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  exact mapRingHom_tmul (RingHom.id (𝓞 H)) f.φ.toRingHom (RingHom.id T.obj)
    f.φ.commutes rfl b t

private theorem lgm_constantFamily_cartesian
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) {U W : X M Q.base} (f : LocalCompletion.Arrow Q U W) :
    Cartesian (R := (lgm_constantFamily T).alg U) (S := (lgm_constantFamily T).alg W)
      f ((lgm_constantFamily T).pull f) := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  let _ := f.φ.toRingHom.toAlgebra
  let _ : IsScalarTower (𝓞 H) U.test.carrier W.test.carrier :=
    IsScalarTower.of_algebraMap_eq'
      f.φ.commutes.symm
  refine ⟨cancelBaseChange (𝓞 H) U.test.carrier W.test.carrier W.test.carrier T.obj, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      rw [cancelBaseChange_tmul, lgm_constantFamily_pull_tmul, Algebra.smul_def, mul_one]
      rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem lgm_constantFamily_continuous
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) :
    (lgm_constantFamily (M := M) (Q := Q) T).ContinuousAction := by
  intro U S z
  let _ := U.test.algebraMapB.toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[𝓞 H] T.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[𝓞 H] T.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[𝓞 H] T.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[𝓞 H] T.obj)
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      have h := (S.continuous b).smul
        (continuous_const (y := (1 : U.test.carrier) ⊗ₜ[𝓞 H] t))
      refine h.congr fun a ↦ ?_
      calc
        _ = (S.act a).φ.toRingHom b ⊗ₜ[𝓞 H] t := by
          exact (TensorProduct.smul_tmul' _ (1 : U.test.carrier) t).trans
            (congrArg (fun s ↦ s ⊗ₜ[𝓞 H] t) (mul_one _))
        _ = _ := (lgm_constantFamily_pull_tmul T (S.act a) b t).symm
  | add x y hx hy =>
      exact (hx.add hy).congr fun a ↦ (map_add ((lgm_constantFamily T).pull (S.act a)) x y).symm

@[reducible] private def lgm_constantCover
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) : Cover M Q where
  toFamily := lgm_constantFamily T
  descent :=
    { cartesian := lgm_constantFamily_cartesian T
      identity := by
        intro U f _ hφ
        let _ := U.test.algebraMapB.toAlgebra
        apply lgm_tensor_ext
        intro b t
        rw [lgm_constantFamily_pull_tmul, hφ]
        rfl
      composition := by
        intro U W Z f h j _ hφ
        let _ := U.test.algebraMapB.toAlgebra
        let _ := W.test.algebraMapB.toAlgebra
        let _ := Z.test.algebraMapB.toAlgebra
        apply lgm_tensor_ext
        intro b t
        rw [RingHom.comp_apply, lgm_constantFamily_pull_tmul, lgm_constantFamily_pull_tmul,
          lgm_constantFamily_pull_tmul, hφ]
        rfl
      continuous := lgm_constantFamily_continuous T }

end

section

variable {B : Base D} {U W : X M B}
  (P : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ)

private theorem lgm_pull (a : LocalCompletion.Arrow (Zv B) U W)
    (h : DiscreteArrow U W) (hh : h.right = (denseMap B).onArrow a)
    (b : U.test.carrier) (z : P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    (completedFamily B ((pullbackToQuotient M).obj P)).pull a (b ⊗ₜ[𝓞 H] z) =
      a.φ.toRingHom b ⊗ₜ[𝓞 H] (P.ρ h.d).asHom.unop.hom.hom z := by
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  have hφ : h.φ = a.φ := congrArg LocalCompletion.Arrow.φ hh
  refine (completedFamily_pull ((pullbackToQuotient M).obj P) a h hh _).trans ?_
  rw [← hφ]
  rfl

end

section

open Algebra.TensorProduct

private theorem lgm_special_constants {Q : Presentation D} {L : Type} [Field L]
    (q : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* q.Ω) (r : Aut q.fiber →ₜ* Gal(AlgebraicClosure L / L))
    (hr : OnConstants q l j r) (i : 𝓞 H →+* L)
    (hi : ∀ (U : X M Q.base) a, U.test.algebraMapB a = U.coeff (l (i a)))
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    (τ : Aut q.fiber) (x : q.fiber.obj (lgm_constantCover T)) (t : T.obj) (b : AlgebraicClosure L) :
    letI := q.x.test.algebraMapB.toAlgebra
    q.value (lgm_constantCover T) x (1 ⊗ₜ[𝓞 H] t) = j b →
      q.value (lgm_constantCover T) (τ.asIso.hom.app _ x) (1 ⊗ₜ[𝓞 H] t) = j (r τ b) := by
  let _ := q.x.test.algebraMapB.toAlgebra
  let _ := i.toAlgebra
  let Y : Cover M Q := lgm_constantCover T
  let S := CommAlgCat.FiniteEtale.of L (L ⊗[𝓞 H] T.obj)
  have tower (U : X M Q.base) :
      letI := (U.coeff.comp l).toAlgebra
      letI := U.test.algebraMapB.toAlgebra
      IsScalarTower (𝓞 H) L U.test.carrier := by
    let _ := (U.coeff.comp l).toAlgebra
    let _ := U.test.algebraMapB.toAlgebra
    exact IsScalarTower.of_algebraMap_eq (hi U)
  let e (U : X M Q.base) :=
    letI := (U.coeff.comp l).toAlgebra
    letI := U.test.algebraMapB.toAlgebra
    letI := tower U
    cancelBaseChange (𝓞 H) L U.test.carrier U.test.carrier T.obj
  let inc (U : X M Q.base) : S.obj →+* (Y.alg U).obj :=
    letI := (U.coeff.comp l).toAlgebra
    (e U).toRingHom.comp includeRight.toRingHom
  have hi (U : X M Q.base) (a : L) (z : T.obj) :
      letI := U.test.algebraMapB.toAlgebra
      inc U (a ⊗ₜ[𝓞 H] z) = U.coeff (l a) ⊗ₜ[𝓞 H] z := by
    let _ := (U.coeff.comp l).toAlgebra
    let _ := U.test.algebraMapB.toAlgebra
    let _ := tower U
    exact (cancelBaseChange_tmul (𝓞 H) L U.test.carrier _ _ 1 a z).trans
      (congrArg (· ⊗ₜ[𝓞 H] z) ((Algebra.smul_def a (1 : U.test.carrier)).trans (mul_one _)))
  have hn {U W : X M Q.base} (f : LocalCompletion.Arrow Q U W) :
      (Y.pull f).comp (inc U) = inc W := by
    let _ := U.test.algebraMapB.toAlgebra
    let _ := W.test.algebraMapB.toAlgebra
    apply lgm_tensor_ext
    intro a z
    rw [RingHom.comp_apply, hi, hi]
    exact (lgm_constantFamily_pull_tmul T f _ z).trans
      (congrArg (· ⊗ₜ[𝓞 H] z) (DFunLike.congr_fun f.coeff (l a)))
  let s : Constants l S Y := ⟨inc, fun U ↦ ⟨e U, fun _ ↦ rfl⟩, hn⟩
  have ht : s.inc q.x (1 ⊗ₜ[𝓞 H] t) = 1 ⊗ₜ[𝓞 H] t :=
    (hi _ 1 t).trans (congrArg (· ⊗ₜ[𝓞 H] t) (map_one (q.x.coeff.comp l)))
  have h := hr.2 S Y s τ x (1 ⊗ₜ[𝓞 H] t) b
  rw [ht] at h
  exact h

private theorem lgm_constant_action (p : Points M A) (T : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    (γ : Aut p.integralFiber) (x : p.integralFiber.obj (lgm_constantCover T))
    (t : T.obj) (b : AlgebraicClosure k) :
    let q := closedPoint p
    letI := q.x.test.algebraMapB.toAlgebra
    q.value (lgm_constantCover T) x (1 ⊗ₜ[𝓞 H] t) = p.specialEmbedding b →
      q.value (lgm_constantCover T) (γ.asIso.hom.app _ x) (1 ⊗ₜ[𝓞 H] t) =
        p.specialEmbedding (p.integralProjection γ b) := by
  let τ := p.specialIso.symm γ
  have hfrom : p.specialIso τ = p.fromS τ :=
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous
      p.fromS_bijective) τ
  let Y : Cover M (Z D) := lgm_constantCover T
  have he : γ.asIso.hom.app Y x = τ.asIso.hom.app (((sToV D).restrict M).obj Y) x :=
    (congrArg (fun u : Aut p.integralFiber ↦ u.asIso.hom.app Y x)
      ((p.specialIso.apply_symm_apply γ).symm.trans hfrom)).trans
        (lgm_induced_app (Ψ := p.s) ((sToV D).restrict M) (Iso.refl p.integralFiber) τ Y x)
  intro q hx
  rw [he]
  exact lgm_special_constants _ _ _ _ p.specialProjection_spec
    ((IsLocalRing.residue V).comp (algebraMap (𝓞 H) V))
    (fun U a ↦ ((RingHom.congr_fun U.comm (algebraMap (𝓞 H) V a)).trans
      (RingHom.congr_fun U.commutes a)).symm) T τ x t b hx

private theorem lgm_trivial_pull (T : CommAlgCat.FiniteEtale.{0} (𝓞 H))
    {U W : X M (integral D)} (f : LocalCompletion.Arrow (Zv (integral D)) U W) :
    (lgm_constantFamily T).pull f = (completedFamily (integral D)
      ((pullbackToQuotient M).obj (Action.trivial Fˣ (op T)))).pull f := by
  obtain ⟨h, hh⟩ := (discreteArrow_unique f).exists
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  apply lgm_tensor_ext
  intro b t
  exact (lgm_constantFamily_pull_tmul T f b t).trans
    (lgm_pull (Action.trivial Fˣ (op T)) f h hh b t).symm

end

section

private theorem lgm_etale_of_unramified (L : IntermediateField H Hb)
    (hL : IsFiniteUnramifiedSubextension H L) :
    Module.Finite (𝓞 H) (𝓞 L) ∧ Algebra.Etale (𝓞 H) (𝓞 L) := by
  obtain ⟨hfin, hu⟩ := hL
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have hf : Module.Finite (𝓞 H) (𝓞 L) := inferInstance
  have hun : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  have hfp : Algebra.FinitePresentation (𝓞 H) (𝓞 L) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨hf, Algebra.Etale.of_formallyUnramified_of_flat⟩

private theorem lgm_coeff_eval (p : Points M A) (γ : Aut p.integralFiber)
    (β : Aut (lgm_dense_point p).fiber)
    (hβ : ∀ (Y : Cover M (Z D)) (x : p.integralFiber.obj Y),
      β.asIso.hom.app (((denseMap (integral D)).restrict M).obj Y) x = γ.asIso.hom.app Y x)
    (r : 𝓞 Hb →+* AlgebraicClosure k) (σ : Gal(Hb/H)) (d : Hat Eˣ)
    (ht : lgm_tests p β r σ d)
    (T : CommAlgCat.FiniteEtale.{0} (𝓞 H)) (f : T.obj →ₐ[𝓞 H] 𝓞 Hb) (t : T.obj) :
    r (σ • f t) = p.integralProjection γ (r (f t)) := by
  let P := Action.trivial Fˣ (op T)
  have hc : continuousAtPlace M D ((pullbackToQuotient M).obj P) := by
    intro U S x
    let _ := moduleTopology U.test.carrier ((lgm_constantFamily (Q := Zv (integral D)) T).alg U).obj
    exact (lgm_constantFamily_continuous (Q := Zv (integral D)) T U S x).congr
      fun a ↦ RingHom.congr_fun (lgm_trivial_pull T (S.act a)) x
  let Y : Cover M (Z D) := lgm_constantCover T
  let W := (completeCovers M D).obj ⟨_, hc⟩
  let m : W ⟶ ((denseMap (integral D)).restrict M).obj Y :=
    ⟨fun _ ↦ AlgHom.id _ _, fun a x ↦ RingHom.congr_fun (lgm_trivial_pull T a) x⟩
  let N : Index := ⟨⊤, inferInstanceAs (Subgroup.FiniteIndex (⊤ : Subgroup Eˣ))⟩
  obtain ⟨a, x, _, hx, hy⟩ := ht N P hc f
  let z := lgm_dense_point p
  have he : γ.asIso.hom.app Y (z.fiber.map m x) = z.fiber.map m (β.asIso.hom.app W x) :=
    (hβ Y _).symm.trans (β.asIso.hom.naturality_apply m x)
  have hv := lgm_constant_action p T γ (z.fiber.map m x) t (r (f t)) (hx t)
  rw [he] at hv
  exact p.specialEmbedding.injective ((hy t).symm.trans hv)

private theorem lgm_first (w : Reduction D) (p : Points M A) (γ : Aut p.integralFiber)
    (β : Aut (lgm_dense_point p).fiber)
    (hβ : ∀ (Y : Cover M (Z D)) (x : p.integralFiber.obj Y),
      β.asIso.hom.app (((denseMap (integral D)).restrict M).obj Y) x = γ.asIso.hom.app Y x)
    (r : 𝓞 Hb →+* AlgebraicClosure k) (hr : r.comp (algebraMap (𝓞 Hur) (𝓞 Hb)) = w.red)
    (σ : Gal(Hb/H)) (d : Hat Eˣ) (ht : lgm_tests p β r σ d) :
    haveI : Normal H Hur := maximalUnramifiedExtension_normal
    AlgEquiv.restrictNormalHom Hur σ = delta w (p.integralProjection γ) := by
  have : Normal H Hur := maximalUnramifiedExtension_normal
  apply lgm_coeff_test
  intro L hL hle x j
  obtain ⟨hf, he⟩ := lgm_etale_of_unramified L hL
  let T := CommAlgCat.FiniteEtale.of (𝓞 H) (𝓞 L)
  let f := (IsScalarTower.toAlgHom (𝓞 H) (𝓞 Hur) (𝓞 Hb)).comp j
  have hv := lgm_coeff_eval p γ β hβ r σ d ht T f x
  rw [← hr]
  refine Eq.trans ?_ hv
  apply congrArg r
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormalHom_apply Hur σ (j x).val

end

-- The scalar test uses the left regular action on each finite quotient.
section

private def lgm_regular {K : Type} [Group K] [Finite K] (q : Fˣ →* K) (H : Type)
    [Field H] [NumberField H] : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ where
  «V» := op (CommAlgCat.FiniteEtale.of (𝓞 H) (K → 𝓞 H))
  ρ :=
    { toFun a := End.of (CommAlgCat.FiniteEtale.ofHom
        (AlgHom.pi fun i ↦ Pi.evalAlgHom (𝓞 H) _ (q a * i))).op
      map_one' := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x i
        change (x (q 1 * i) : H) = (x i : H)
        rw [map_one, one_mul]
      map_mul' a b := by
        apply End.ext
        apply Quiver.Hom.unop_inj
        ext x i
        change (x (q (a * b) * i) : H) = (x (q a * (q b * i)) : H)
        rw [map_mul, mul_assoc] }

private def lgm_q (N : Index) : Fˣ →* (Eˣ ⧸ N.val.toSubgroup) :=
  (QuotientGroup.mk' _).comp (Units.map (algebraMap F E).toMonoidHom)

private theorem lgm_regular_cont (M : IntegralModel c) (N : Index) :
    letI := N.property
    continuousAtPlace M D ((pullbackToQuotient M).obj (lgm_regular (lgm_q N) H)) := by
  let _ := N.property
  let K := Eˣ ⧸ N.val.toSubgroup
  let _ : DiscreteTopology K := QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  let m := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  let _ : TopologicalSpace Fˣ := .induced m inferInstance
  let P := lgm_regular (lgm_q N) H
  let S := baseFiberFunctor H (AlgebraicClosure (HorizontalField H))
  let _ : TopologicalSpace (S.obj P.V) := ⊥
  apply (continuous_iff_sheets M D (AlgebraicClosure (HorizontalField H)) P).mpr
  intro x
  let u (b : K) : P.V ⟶ P.V := (CommAlgCat.FiniteEtale.ofHom
    (AlgHom.pi fun i ↦ Pi.evalAlgHom (𝓞 H) (fun _ ↦ 𝓞 H) (b * i))).op
  have hq : Continuous (lgm_q N) := QuotientGroup.continuous_mk.comp
    (continuous_induced_dom : Continuous m)
  exact (continuous_of_discreteTopology (f := fun b ↦ S.map (u b) x)).comp hq

end

section

private theorem lgm_split_map {N : Index} (R : ScalarCover M N) :
    letI := N.property
    let Y := (completeCovers M D).obj ⟨_, lgm_regular_cont M N⟩
    ∃ m : ((denseMap (integral D)).restrict M).obj R.Y ⟶ Y,
      ∀ (U : X M (integral D)) (t : Eˣ ⧸ N.val.toSubgroup → 𝓞 H) i,
        letI := U.test.algebraMapB.toAlgebra
        R.split U (m.app U (1 ⊗ₜ[𝓞 H] t)) i = U.test.algebraMapB (t i) := by
  classical
  let _ := N.property
  let K := Eˣ ⧸ N.val.toSubgroup
  let _ := Fintype.ofFinite K
  let P := lgm_regular (lgm_q N) H
  let Y := (completeCovers M D).obj ⟨_, lgm_regular_cont M N⟩
  let app (U : X M (integral D)) : (Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    letI := U.test.algebraMapB.toAlgebra
    ((Algebra.TensorProduct.piScalarRight (𝓞 H) U.test.carrier U.test.carrier K).trans
      (R.split U).symm).toAlgHom
  have happ (U : X M (integral D)) (b : U.test.carrier) (t : K → 𝓞 H) (i : K) :
      letI := U.test.algebraMapB.toAlgebra
      R.split U (app U (b ⊗ₜ[𝓞 H] t)) i = U.test.algebraMapB (t i) * b := by
    let _ := U.test.algebraMapB.toAlgebra
    exact (congrFun ((R.split U).apply_symm_apply
      (Algebra.TensorProduct.piScalarRight (𝓞 H) U.test.carrier U.test.carrier K
        (b ⊗ₜ[𝓞 H] t))) i).trans (Algebra.smul_def (t i) b)
  refine ⟨⟨app, ?_⟩, fun U t i ↦ (happ U 1 t i).trans (mul_one _)⟩
  intro U W f z
  let _ := U.test.algebraMapB.toAlgebra
  let _ := W.test.algebraMapB.toAlgebra
  obtain ⟨h, hh⟩ := (discreteArrow_unique f).exists
  have ha : lgm_q N h.d = QuotientGroup.mk f.a :=
    congrArg QuotientGroup.mk (congrArg LocalCompletion.Arrow.a hh)
  suffices he : (app W).toRingHom.comp (Y.pull f) =
      (R.Y.pull ((denseMap (integral D)).onArrow f)).comp (app U).toRingHom from
    RingHom.congr_fun he z
  apply lgm_tensor_ext
  intro b t
  apply (R.split W).injective
  funext i
  refine (congrArg (fun v ↦ R.split W (app W v) i) (lgm_pull P f h hh b t)).trans ?_
  refine (happ W _ (fun j ↦ t (lgm_q N h.d * j)) i).trans ?_
  refine Eq.trans ?_ (R.diagonal ((denseMap (integral D)).onArrow f) _ i).symm
  refine Eq.trans ?_ (congrArg f.φ.toRingHom (happ U b t (QuotientGroup.mk f.a * i))).symm
  rw [map_mul, ha]
  exact congrArg (· * f.φ.toRingHom b) (RingHom.congr_fun f.φ.commutes _).symm

end

section

private theorem lgm_second (w : Reduction D) (p : Points M A) (γ : Aut p.integralFiber)
    (β : Aut (lgm_dense_point p).fiber)
    (hβ : ∀ (Y : Cover M (Z D)) (x : p.integralFiber.obj Y),
      β.asIso.hom.app (((denseMap (integral D)).restrict M).obj Y) x = γ.asIso.hom.app Y x)
    (r : 𝓞 Hb →+* AlgebraicClosure k) (hr : r.comp (algebraMap (𝓞 Hur) (𝓞 Hb)) = w.red)
    (σ : Gal(Hb/H)) (d : Hat Eˣ) (ht : lgm_tests p β r σ d) :
    d = theta p γ := by
  classical
  apply Subtype.ext
  funext N
  let _ := N.property
  let K := Eˣ ⧸ N.val.toSubgroup
  let P := lgm_regular (lgm_q N) H
  let Y := (completeCovers M D).obj ⟨_, lgm_regular_cont M N⟩
  let f : P.V.unop.obj →ₐ[𝓞 H] 𝓞 Hb :=
    (Algebra.ofId (𝓞 H) (𝓞 Hb)).comp (Pi.evalAlgHom (𝓞 H) (fun _ : K ↦ 𝓞 H) 1)
  obtain ⟨b, x, hd, hx, hy⟩ := ht N P (lgm_regular_cont M N) f
  obtain ⟨R⟩ := scalarCover_nonempty M N
  obtain ⟨m, hm⟩ := lgm_split_map R
  obtain ⟨y, h⟩ := (sheet_existsUnique p R 1).exists
  let z := lgm_dense_point p
  let _ := z.x.test.algebraMapB.toAlgebra
  have hv (v : p.integralFiber.obj R.Y) (i : K) (hi : IsSheet p R v i) (t : K → 𝓞 H) :
      z.value Y (z.fiber.map m v) (1 ⊗ₜ[𝓞 H] t) =
        p.specialEmbedding (r (algebraMap (𝓞 H) (𝓞 Hb) (t i))) :=
    (hi (m.app z.x _)).trans ((congrArg (algebraMap z.x.test.carrier z.Ω) (hm _ t i)).trans
      (lgm_r_base w p r hr _).symm)
  have he : z.fiber.map m y = x := by
    refine AlgHom.toRingHom_injective (Algebra.TensorProduct.ringHom_ext ?_
      (RingHom.ext fun t ↦ (hv y 1 h t).trans (hx t).symm))
    exact (z.fiber.map m y).comp_algebraMap.trans x.comp_algebraMap.symm
  have he' : z.fiber.map m (γ.asIso.hom.app R.Y y) = β.asIso.hom.app Y x :=
    (congrArg (z.fiber.map m) (hβ R.Y y).symm).trans
      ((β.asIso.hom.naturality_apply m y).symm.trans (congrArg (β.asIso.hom.app Y) he))
  have hh := theta_apply p R γ y 1 h
  rw [mul_one] at hh
  have ht' (t : K → 𝓞 H) :
      r (algebraMap (𝓞 H) (𝓞 Hb) (t ((theta p γ).val N))) =
        r (algebraMap (𝓞 H) (𝓞 Hb) (t (lgm_q N b))) := by
    have e := hv _ _ hh t
    rw [he'] at e
    refine p.specialEmbedding.injective ((e.symm.trans (hy t)).trans ?_)
    have ec := (RingOfIntegers.mapAlgHom σ).commutes (t (lgm_q N b * 1))
    refine congrArg p.specialEmbedding (congrArg r (ec.trans ?_))
    rw [mul_one]
  refine hd.trans ?_
  change lgm_q N b = _
  by_contra hne
  have eq := ht' (Pi.single ((theta p γ).val N) 1)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, map_one, map_zero] at eq
  exact one_ne_zero eq

end

/-- Paper: Complete Proposition IV.1.7.1.1 (iv:comparison), p. 395.
Completion and continuous extension preserve the fibre. With a compatible
path, the induced map on the actual category is the stated product map. -/
theorem comparison_pullback (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] (w : Reduction D) (p : Points M A) :
    ∃ path : vFiber M Ω D ≅ extendCovers M D ⋙ p.integralFiber,
      ∀ γ, vCoordinates M Ω D (induced (extendCovers M D) path γ) = comparison w p γ := by
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ := p.pb.x.test.algebraMapB.toAlgebra
  have : Normal H Hur := maximalUnramifiedExtension_normal
  obtain ⟨r, a, hr, ha⟩ := lgm_full_path Ω w p
  obtain ⟨ρ⟩ := extendCovers_spec M D
  let z := lgm_dense_point p
  let b : vFiber M Ω D ≅ completeCovers M D ⋙ z.fiber :=
    Functor.isoWhiskerLeft (continuousAtPlace M D).ι a
  let path : vFiber M Ω D ≅ extendCovers M D ⋙ p.integralFiber :=
    b ≪≫ Functor.isoWhiskerRight ρ.symm z.fiber
  refine ⟨path, fun γ ↦ ?_⟩
  obtain ⟨δ, he, hδ⟩ := lgm_lift Ω p path γ
  obtain ⟨β, hβ⟩ := lgm_dense_loop p γ
  have ht := lgm_all_tests Ω p r a ha β δ (by
    intro Y x
    apply (FintypeCat.equivEquivIso.symm (z.fiber.mapIso (ρ.symm.app Y))).injective
    exact (hδ Y x).trans ((hβ _ _).symm.trans
      (β.asIso.hom.naturality_apply (ρ.inv.app Y) (a.hom.app Y.obj x))))
  exact he.trans (Prod.ext (lgm_first w p γ β hβ r hr _ _ ht)
    (lgm_second w p γ β hβ r hr _ _ ht))

end ComparisonPath

/-- Paper: Complete (IV.1.7.1.4), p. 395. Formula in local coordinates. -/
theorem comparison_apply (w : Reduction D) (e : Coordinates p) (γ : Aut p.integralFiber) :
    comparison w p γ = (delta w (e.overV γ).2, theta p γ) :=
  Prod.ext (congrArg (delta w) (e.coefficientsV γ).symm) rfl

section

private theorem geometric_coefficient_one (e : Coordinates p) (γ : Aut p.pc.fiber) :
    p.integralProjection (p.fromη (p.fromC γ)) = 1 := by
  rw [← e.coefficientsV, e.toIntegral, e.toGeneric]
  exact map_one (res A)

end

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The two factors of
the image can be prescribed independently. -/
theorem comparison_range (w : Reduction D) (p : Points M A) :
    Set.range (comparison w p) = Set.range (delta w) ×ˢ (Set.univ : Set Ehat) := by
  obtain ⟨e⟩ := localComparison p
  ext ⟨a, b⟩
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨p.integralProjection γ, congrArg Prod.fst hγ⟩, Set.mem_univ _⟩
  · rintro ⟨⟨s, hs⟩, _⟩
    let γ₀ := e.overV.symm (1, s)
    have h₀ : p.integralProjection γ₀ = s :=
      (e.coefficientsV γ₀).symm.trans (congrArg Prod.snd (e.overV.apply_symm_apply (1, s)))
    obtain ⟨γ, hγ⟩ := thetaC_surjective p ((theta p γ₀)⁻¹ * b)
    refine ⟨γ₀ * p.fromη (p.fromC γ), Prod.ext ?_ ?_⟩
    · change delta w (p.integralProjection (γ₀ * p.fromη (p.fromC γ))) = a
      rw [map_mul, h₀, geometric_coefficient_one e γ, mul_one]
      exact hs
    · change theta p (γ₀ * p.fromη (p.fromC γ)) = b
      rw [map_mul]
      exact (congrArg (theta p γ₀ * ·) hγ).trans (mul_inv_cancel_left _ _)

section

variable {K : Type} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

-- A map into a finite group is determined on the dense image of Kˣ, where
-- it factors through the finite group of power classes of exponent |B|.
private theorem lgm329_finite_hom (B : Type) [Group B] [Finite B] [TopologicalSpace B]
    [T2Space B] : Finite (Hat Kˣ →ₜ* B) := by
  let P := (powMonoidHom (Nat.card B) : Kˣ →* Kˣ).range
  have : P.FiniteIndex := TauCeti.finiteIndex_range_powMonoidHom
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f (χ : Hat Kˣ →ₜ* B) := χ.toMonoidHom.comp (eta Kˣ)
  have h (χ : Hat Kˣ →ₜ* B) : P ≤ (f χ).ker := by
    rintro _ ⟨x, rfl⟩
    exact MonoidHom.mem_ker.mpr ((map_pow (f χ) x (Nat.card B)).trans pow_card_eq_one')
  let q (χ : Hat Kˣ →ₜ* B) : Kˣ ⧸ P → B := QuotientGroup.lift P (f χ) (h χ)
  refine Finite.of_injective q fun χ ψ he ↦ ContinuousMonoidHom.ext ?_
  exact congr_fun ((denseRange_eta Kˣ).equalizer χ.continuous ψ.continuous
    (funext fun x ↦ congrFun he (QuotientGroup.mk x)))

-- Precomposition permutes the finite set of maps to each finite quotient.
-- Thus every coordinate projection factors through the surjection.
private theorem lgm329_injective (f : Hat Kˣ →ₜ* Hat Kˣ) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y hxy
  apply Subtype.ext
  funext N
  let B := Kˣ ⧸ N.val.toSubgroup
  let : N.val.toSubgroup.FiniteIndex := N.property
  let : DiscreteTopology B := QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'
  let : Finite (Hat Kˣ →ₜ* B) := lgm329_finite_hom B
  let q : Hat Kˣ →ₜ* B :=
    { toFun := fun z ↦ z.val N
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_apply N).comp continuous_subtypeVal }
  have hinj : Function.Injective (fun χ : Hat Kˣ →ₜ* B ↦ χ.comp f) := by
    intro χ ψ h
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨w, rfl⟩ := hf z
    exact DFunLike.congr_fun h w
  obtain ⟨χ, hχ⟩ := Finite.surjective_of_injective hinj q
  exact (DFunLike.congr_fun hχ x).symm.trans
    ((congrArg χ hxy).trans (DFunLike.congr_fun hχ y))

end

/-- Paper: Complete (IV.1.7.1.5) (iv:abel), p. 395. Geometric scalar
monodromy induces a topological isomorphism even before choosing a sign. -/
theorem existsUnique_thetaAb (e : Coordinates p) :
    ∃! t : Gab ≃ₜ* Ehat, ∀ γ, t (ab (e.overC γ)) = thetaC p γ := by
  let : CommGroup Ehat := inferInstanceAs (CommGroup ↥(reductions Eˣ).range.topologicalClosure)
  let f : Field.absoluteGaloisGroup E →ₜ* Ehat :=
    (thetaC p).comp e.overC.symm.toContinuousMonoidHom
  let t := TopologicalAbelianization.lift f
  have ht (γ : Aut p.pc.fiber) : t (ab (e.overC γ)) = thetaC p γ :=
    (TopologicalAbelianization.lift_mk f (e.overC γ)).trans
      (congrArg (thetaC p) (e.overC.symm_apply_apply γ))
  have hs : Function.Surjective t := by
    intro z
    obtain ⟨γ, hγ⟩ := thetaC_surjective p z
    exact ⟨ab (e.overC γ), (ht γ).trans hγ⟩
  let r := localReciprocity F D.v
  have hi := lgm329_injective (t.comp r.toContinuousMonoidHom) (hs.comp r.surjective)
  have hb : Function.Bijective t := by
    refine ⟨fun x y h ↦ ?_, hs⟩
    obtain ⟨a, rfl⟩ := r.surjective x
    obtain ⟨b, rfl⟩ := r.surjective y
    exact congrArg r (@hi a b h)
  let T := ContinuousMulEquiv.ofBijectiveOfCompact t t.continuous hb
  have hT (γ : Aut p.pc.fiber) : T (ab (e.overC γ)) = thetaC p γ :=
    (congr_fun (ContinuousMulEquiv.coe_ofBijectiveOfCompact t t.continuous hb) _).trans (ht γ)
  refine ⟨T, hT, fun u hu ↦ ContinuousMulEquiv.ext fun z ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨γ, hγ⟩ := e.overC.surjective σ
  exact (congrArg u (congrArg ab hγ).symm).trans
    ((hu γ).trans ((hT γ).symm.trans (congrArg T (congrArg ab hγ))))

/-- Paper: Complete (IV.1.7.1.5), p. 395. The geometric isomorphism. -/
def thetaAb (e : Coordinates p) : Gab ≃ₜ* Ehat :=
  (existsUnique_thetaAb e).exists.choose

/-- Paper: Complete (IV.1.7.1.5), p. 395. The isomorphism is induced by restriction of the scalar torsor to C. -/
theorem thetaAb_apply (e : Coordinates p) (γ : Aut p.pc.fiber) :
    thetaAb e (ab (e.overC γ)) = thetaC p γ :=
  (existsUnique_thetaAb e).exists.choose_spec γ

/-- Paper: Complete IV.1.7.3, p. 397. On global covers with continuous
descent the geometric group acts through its abelianization. -/
theorem geometric_comparison (w : Reduction D) (e : Coordinates p) (γ : Aut p.pc.fiber) :
    comparison w p (p.fromη (p.fromC γ)) = (1, thetaAb e (ab (e.overC γ))) := by
  apply Prod.ext
  · change delta w (p.integralProjection (p.fromη (p.fromC γ))) = 1
    rw [geometric_coefficient_one e γ, map_one]
  · exact (thetaAb_apply e γ).symm

section Reverse

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete (IV.1.7.1.6) (iv:reverse), p. 395. Project the quotient
by continuity to its second factor and invert the geometric isomorphism. -/
def reverseMap (e : Pinned p) : Aut (globalFiber M Ω) →ₜ* Gab :=
  (thetaAb e.toCoordinates).symm.toContinuousMonoidHom.comp
    ((ContinuousMonoidHom.snd ΠB Ehat).comp
      ((vCoordinates M Ω D).toContinuousMonoidHom.comp (quotient M Ω D)))

/-- Paper: Complete (IV.1.7.1.6), p. 395. Formula on the global group. -/
theorem reverseMap_apply (e : Pinned p) (γ : Aut (globalFiber M Ω)) :
    reverseMap Ω e γ = (thetaAb e.toCoordinates).symm
      (lambdaV F D.v (globalCoordinates M Ω γ).2) :=
  congrArg (thetaAb e.toCoordinates).symm
    (congrArg Prod.snd (vCoordinates_apply M Ω D γ))

/-- Paper: Complete Proposition IV.1.7.1.1, p. 395. The reverse map is onto. -/
theorem reverseMap_surjective (e : Pinned p) : Function.Surjective (reverseMap Ω e) := by
  intro z
  let t := thetaAb e.toCoordinates
  let v := vCoordinates M Ω D
  obtain ⟨γ, hγ⟩ := quotient_surjective M Ω D (v.symm (1, t z))
  have h : v (quotient M Ω D γ) = (1, t z) :=
    (congrArg v hγ).trans (v.apply_symm_apply _)
  exact ⟨γ, (congrArg (fun xy : ΠB × Ehat ↦ t.symm xy.2) h).trans (t.symm_apply_apply z)⟩

/-- Paper: Complete IV.1.7.1, p. 395. Index arbitrary choices of w, points
and coordinate data by the downstairs prime. Equality of places transports
the dependent target along the indicated identification. -/
@[expose] def AtPlace (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (φ : Aut (globalFiber M Ω) →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F)) :
    Prop :=
  ∃ (d : Place g) (a : ClosureData d) (q : Points M a) (e : Pinned q),
    ∃ h : d.v = v, φ = h ▸ reverseMap Ω e

/-- Each finite prime admits these actual local comparison data. -/
theorem atPlace_exists (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ φ, AtPlace Ω M v φ := by
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, hQ, hOver⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  let w : HeightOneSpectrum (𝓞 H) :=
    ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨d, hd, _, _, _⟩ := place_exists g v w hOver π hπ
  obtain ⟨a⟩ := closureData_nonempty d
  obtain ⟨q⟩ := points_nonempty M a
  obtain ⟨e⟩ := pinned_nonempty q
  exact ⟨hd ▸ reverseMap Ω e, d, a, q, e, hd, rfl⟩

/-- Paper: Complete IV.1.7.1, p. 395. Joint surjectivity over all finite
places, with target the full product of local abelianizations. -/
theorem reverseMap_joint (M : IntegralModel c)
    (φ : ∀ v : HeightOneSpectrum (𝓞 F),
      Aut (globalFiber M Ω) →ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F))
    (hφ : ∀ v, AtPlace Ω M v (φ v)) :
    Function.Surjective (fun γ ↦ fun v ↦ φ v γ) := by
  have hcoord (v : HeightOneSpectrum (𝓞 F)) :
      ∃ e : Hat (v.adicCompletion F)ˣ ≃ₜ* Field.absoluteGaloisGroupAbelianization (v.adicCompletion F),
        ∀ γ, φ v γ = e (lambdaV F v (globalCoordinates M Ω γ).2) := by
    obtain ⟨d, a, q, e, h, he⟩ := hφ v
    subst v
    refine ⟨(thetaAb e.toCoordinates).symm, fun γ ↦ ?_⟩
    exact (congrArg (fun f : Aut (globalFiber M Ω) →ₜ*
      Field.absoluteGaloisGroupAbelianization (d.v.adicCompletion F) ↦ f γ) he).trans
        (reverseMap_apply Ω e γ)
  choose e he using hcoord
  intro z
  obtain ⟨d, hd⟩ := lambdaAll_surjective F (fun v ↦ (e v).symm (z v))
  obtain ⟨γ, hγ⟩ := (integralPiToProd_spec M Ω).1.2 (1, d)
  refine ⟨γ, funext fun v ↦ (he v γ).trans ?_⟩
  have hv : lambdaV F v (globalCoordinates M Ω γ).2 = (e v).symm (z v) :=
    (congrArg (lambdaV F v) (congrArg Prod.snd hγ)).trans
      ((lambdaAll_apply F d v).symm.trans (congrFun hd v))
  exact (congrArg (e v) hv).trans ((e v).apply_symm_apply (z v))

end Reverse

end Masullo.PartIV.Chapter1.LocalGlobalComparison
