module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalReciprocity
public import TauCeti.RingTheory.Henselian.Integral
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-! Complete, Part III, Chapter 2, §6.2, p. 274 (TeX label `3:pr:signed-local-symbol`).
The local Artin action on the geometric orbit quotient of the signed division scheme. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section GeometricOrbits

variable {R B G Ω : Type*} [CommRing R] [CommRing B] [CommRing Ω]
  [Algebra R B] [Algebra R Ω] [Group G]

/-- The orbit relation on geometric points induced by an action on the coordinate algebra. -/
def localSignedOrbitRel (α : G →* (B ≃ₐ[R] B)) : Setoid (B →ₐ[R] Ω) where
  r P Q := ∃ e : G, Q = P.comp (α e).toAlgHom
  iseqv := by
    refine ⟨fun P ↦ ⟨1, ?_⟩, ?_, ?_⟩
    · ext b
      rw [map_one]
      rfl
    · rintro P Q ⟨e, rfl⟩
      refine ⟨e⁻¹, ?_⟩
      ext b
      change P b = P (α e (α e⁻¹ b))
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    · rintro P Q T ⟨e, rfl⟩ ⟨f, rfl⟩
      refine ⟨e * f, ?_⟩
      ext b
      change P (α e (α f b)) = P (α (e * f) b)
      rw [map_mul, AlgEquiv.mul_apply]

/-- Orbit equality is given by precomposition by one element of the coordinate action. -/
theorem localSignedOrbitRel_iff (α : G →* (B ≃ₐ[R] B)) (P Q : B →ₐ[R] Ω) :
    (localSignedOrbitRel α).r P Q ↔ ∃ e : G, Q = P.comp (α e).toAlgHom := by
  rfl

/-- An automorphism of the geometric coefficient field acts on orbits by postcomposition. -/
def localSignedOrbitGalois (α : G →* (B ≃ₐ[R] B)) (σ : Ω →ₐ[R] Ω) :
    Quotient (localSignedOrbitRel (Ω := Ω) α) → Quotient (localSignedOrbitRel (Ω := Ω) α) :=
  Quotient.map (sa := localSignedOrbitRel (Ω := Ω) α) (sb := localSignedOrbitRel (Ω := Ω) α)
    (fun P : B →ₐ[R] Ω ↦ σ.comp P) (by
      rintro P Q ⟨e, rfl⟩
      exact ⟨e, rfl⟩)

/-- On a representative, the geometric action is postcomposition. -/
theorem localSignedOrbitGalois_apply (α : G →* (B ≃ₐ[R] B)) (σ : Ω →ₐ[R] Ω)
    (P : B →ₐ[R] Ω) :
    localSignedOrbitGalois α σ (Quotient.mk _ P) = Quotient.mk _ (σ.comp P) := by
  rfl

end GeometricOrbits

section QuotientAction

private theorem sw340_n08_descendAction {G E X : Type*} [CommGroup G] [Group E]
    (i : E →* G) (f : G → X → X) (h₁ : ∀ x, f 1 x = x)
    (hm : ∀ g h x, f (g * h) x = f g (f h x)) (r : Setoid X)
    (hr : ∀ x y, r.r x y ↔ ∃ e, y = f (i e) x) :
    ∃ act : G ⧸ i.range →* Equiv.Perm (Quotient r), ∀ g x,
      act (QuotientGroup.mk g) (Quotient.mk r x) = Quotient.mk r (f g x) := by
  let F (g : G) : Quotient r → Quotient r := Quotient.map (f g) fun x y h ↦ by
    obtain ⟨e, rfl⟩ := (hr x y).mp h
    exact (hr _ _).mpr ⟨e, by rw [← hm, mul_comm g, hm]⟩
  have F₁ (q : Quotient r) : F 1 q = q :=
    Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk r) (h₁ x)
  have Fm (g h : G) (q : Quotient r) : F (g * h) q = F g (F h q) :=
    Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk r) (hm g h x)
  let action : G →* Equiv.Perm (Quotient r) := {
    toFun g := ⟨F g, F g⁻¹,
      fun q ↦ (Fm _ _ q).symm.trans (by rw [inv_mul_cancel, F₁]),
      fun q ↦ (Fm _ _ q).symm.trans (by rw [mul_inv_cancel, F₁])⟩
    map_one' := Equiv.ext F₁
    map_mul' g h := Equiv.ext (Fm g h) }
  have hk : i.range ≤ action.ker := by
    rintro _ ⟨e, rfl⟩
    apply Equiv.ext
    intro q
    refine Quotient.inductionOn q fun x ↦ (Quotient.sound ?_).symm
    exact (hr x (f (i e) x)).mpr ⟨e, rfl⟩
  exact ⟨QuotientGroup.lift i.range action hk, fun g x ↦ by
    rw [QuotientGroup.lift_mk']; rfl⟩

end QuotientAction

section LocalScheme

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable {I J : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Signs" => S → SignTypeˣ

variable {U Ω : Type*} [CommRing U] [Algebra (w.adicCompletionIntegers H) U]
  [Field Ω] [Algebra (w.adicCompletion H) Ω] [IsAlgClosure (w.adicCompletion H) Ω]

local notation "Pt" => ((D ⊗[Rw] U) →ₐ[Rw] Ω)
local notation "UnitAction" => ((𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U)))
local notation "UnramifiedLabel" => ((U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs))
local notation "OrbitSet(" α ")" => Quotient (localSignedOrbitRel (Ω := Ω) α)
local notation "proj" => Ideal.Quotient.mk (M.divisionIdeal s m)

/-- Paper: Complete Definition III.2.6.1.3, p. 273. The quotient of geometric points of
the signed division scheme by global units identifies with the quotient by their diagonal
image at the level. The image action on the algebra is obtained by factoring the given unit action. -/
theorem localSignedOrbit_image
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hZ : IsLocalSignedScheme M s m J S U label β α) :
    ∃ (γ : (MonoidHom.range (signedUnitHom I S)) →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))),
      γ.comp (signedUnitHom I S).rangeRestrict = α ∧
      ∃ e : OrbitSet(α) ≃ OrbitSet(γ), ∀ P : Pt, e (Quotient.mk _ P) = Quotient.mk _ P := by
  let γ := MonoidHom.rangeRestrict (signedUnitHom I S)
  have hfactor := IsLocalSignedScheme.unitAction_eq_one M s m J S hZ I hI
  have hker : MonoidHom.ker γ ≤ MonoidHom.ker α := fun u hu ↦ hfactor u (congrArg Subtype.val hu)
  let e := QuotientGroup.quotientKerEquivOfSurjective γ (MonoidHom.rangeRestrict_surjective _)
  let f := (QuotientGroup.lift γ.ker α hker).comp e.symm.toMonoidHom
  have hf (u : (𝓞 F)ˣ) : f (γ u) = α u := by
    have he : e (QuotientGroup.mk u) = γ u := rfl
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← he, MulEquiv.symm_apply_apply]
    rfl
  refine ⟨f, MonoidHom.ext hf, Quotient.congrRight ?_, fun _ ↦ rfl⟩
  intro P Q
  rw [localSignedOrbitRel_iff, localSignedOrbitRel_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨γ u, by rw [hf]; exact hu⟩
  · rintro ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := MonoidHom.rangeRestrict_surjective (signedUnitHom I S) a
    exact ⟨u, by rwa [hf] at ha⟩

/-- The reduction bijection for the unramified factor. Its values are prescribed by reduction
of integral coordinates after identifying the residue field of the integral closure with k̄. -/
theorem exists_localSignedReduction (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U) :
    ∃ r : (U →ₐ[Rw] Ω) ≃ (U →ₐ[Rw] kbar),
      ∃ e : kbar ≃ₐ[Rw] IsLocalRing.ResidueField (integralClosure Rw Ω),
        ∀ (P : U →ₐ[Rw] Ω) (t : U),
          ∃ a : integralClosure Rw Ω, (a : Ω) = P t ∧
            IsLocalRing.residue _ a = e (r P t) := by
  let A := integralClosure Rw Ω
  let k := IsLocalRing.ResidueField Rw
  let κ := IsLocalRing.ResidueField A
  let liftPoint (P : U →ₐ[Rw] Ω) : U →ₐ[Rw] A :=
    P.codRestrict A fun t ↦ (Algebra.IsIntegral.isIntegral (R := Rw) t).map P
  let generic : (U →ₐ[Rw] Ω) ≃ (U →ₐ[Rw] A) :=
    ⟨liftPoint, A.val.comp, fun _ ↦ AlgHom.ext fun _ ↦ rfl,
      fun _ ↦ AlgHom.ext fun _ ↦ Subtype.ext rfl⟩
  let specialize : (U →ₐ[Rw] A) ≃ (U →ₐ[Rw] κ) := Equiv.ofBijective _
    (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := Rw) (S := A) (A := U))
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed Lw
  have : IsLocalHom (algebraMap Rw A) :=
    (algebraMap_isIntegral_iff.mpr inferInstance).isLocalHom fun a b h ↦
      Subtype.ext ((algebraMap Lw Ω).injective (congrArg A.val h))
  have : Algebra.IsIntegral Rw κ := Algebra.IsIntegral.trans A
  have : Algebra.IsIntegral k κ := Algebra.IsIntegral.tower_top Rw
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let e : kbar ≃ₐ[Rw] κ := (IsAlgClosure.equiv k kbar κ).restrictScalars Rw
  let r := (generic.trans specialize).trans (AlgEquiv.arrowCongr (AlgEquiv.refl : U ≃ₐ[Rw] U) e.symm)
  refine ⟨r, e, fun P t ↦ ⟨liftPoint P t, rfl, ?_⟩⟩
  exact (e.apply_symm_apply (IsLocalRing.residue A (liftPoint P t))).symm

/-- Specialization of points of the finite étale factor to its geometric special fibre. -/
def localSignedReduction (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U) :
    (U →ₐ[Rw] Ω) ≃ (U →ₐ[Rw] kbar) :=
  (exists_localSignedReduction hU hét).choose

/-- Defining equation for the choice of specialization. -/
theorem localSignedReduction_def (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U) :
    localSignedReduction (Ω := Ω) hU hét = (exists_localSignedReduction hU hét).choose := by
  rfl

/-- The chosen specialization is reduction of the integral coordinates. -/
theorem localSignedReduction_apply (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U) :
    ∃ e : kbar ≃ₐ[Rw] IsLocalRing.ResidueField (integralClosure Rw Ω),
      ∀ (P : U →ₐ[Rw] Ω) (t : U),
        ∃ a : integralClosure Rw Ω, (a : Ω) = P t ∧
          IsLocalRing.residue _ a = e (localSignedReduction hU hét P t) := by
  exact (exists_localSignedReduction hU hét).choose_spec

local notation "unramified(" l "," hZ "," P ")" =>
  l (localSignedReduction (hZ).1 (hZ).2.1 (AlgHom.comp P Algebra.TensorProduct.includeRight))

section DivisionSubstitution

private theorem sw340_n08_division_ext {P Q : D →ₐ[Rw] Ω}
    (h : P (proj PowerSeries.X) = Q (proj PowerSeries.X)) : P = Q := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue Rw) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, _, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  let e : (Polynomial Rw ⧸ Ideal.span {W}) ≃ₐ[Rw] D := hW.algEquivQuotient
  let f := e.toAlgHom.comp (Ideal.Quotient.mkₐ Rw (Ideal.span {W}))
  have he : f Polynomial.X = proj PowerSeries.X := by
    suffices hW.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span {M.divisionSeries s m}) PowerSeries.X from this
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
      Ideal.quotientEquivAlgOfEq_mk]
  have hf : P.comp f = Q.comp f := Polynomial.algHom_ext (by
    simpa only [AlgHom.comp_apply, he] using h)
  exact AlgHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact AlgHom.congr_fun hf p

private theorem sw340_n08_divisionSubstitution :
    ∃ d : 𝓞 F → D →ₐ[Rw] D,
      (∀ a f, d a (proj f) = proj (f.subst
        ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)))) ∧
      (∀ a, d a (proj PowerSeries.X) =
        proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw))) ∧
      d 1 = AlgHom.id Rw D ∧ (∀ a b, d (a * b) = (d b).comp (d a)) ∧
      ∀ a b, a - b ∈ v.asIdeal ^ (m : ℕ) →
        proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) =
          proj ((M.action.act b).toPowerSeries.map (algebraMap (𝓞 H) Rw)) := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  let A := algebraMap (𝓞 F) Ov
  have hsub (a : 𝓞 F) := (ρ.act (A a)).hasSubst
  have hle (a : 𝓞 F) : M.divisionIdeal s m ≤ (M.divisionIdeal s m).comap
      (PowerSeries.substAlgHom (hsub a)) := by
    rw [hspan π hπ, Ideal.span_le]
    rintro x (rfl : x = _)
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton,
      PowerSeries.coe_substAlgHom, ← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  let d (a : 𝓞 F) : D →ₐ[Rw] D := Ideal.quotientMapₐ (M.divisionIdeal s m)
    (PowerSeries.substAlgHom (hsub a)) (hle a)
  have hd (a : 𝓞 F) (f : PowerSeries Rw) : d a (proj f) =
      proj (f.subst (ρ.act (A a)).toPowerSeries) := by
    simp only [d, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, PowerSeries.coe_substAlgHom]
  refine ⟨d, fun a f ↦ by rw [hd, hρ], ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hd, PowerSeries.subst_X (hsub a), hρ]
  · refine AlgHom.ext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [hd, A, map_one, ρ.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
      PowerSeries.X_subst, AlgHom.id_apply]
  · refine fun a b ↦ AlgHom.ext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [AlgHom.comp_apply, hd]
    rw [PowerSeries.subst_comp_subst_apply (hsub a) (hsub b), ← ρ.act_mul_toPowerSeries, map_mul]
  · intro a b hab
    have hmem : A (a - b) ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
      rw [← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers (K := F) (v := v)] at hab
      exact hab
    rw [map_sub, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨z, -, hz⟩ := ρ.exists_act_sub_act_eq_mul (A a) (A b)
    rw [← hρ a, ← hρ b, Ideal.Quotient.eq, hspan π hπ, Ideal.mem_span_singleton, hz]
    exact dvd_mul_of_dvd_left (ρ.act_dvd_act_of_dvd hmem) _

end DivisionSubstitution

section SignedPointAction

private theorem sw340_n08_specialization_comp (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U)
    (P : U →ₐ[Rw] Ω) (f : U →ₐ[Rw] U) :
    localSignedReduction hU hét (P.comp f) = (localSignedReduction hU hét P).comp f := by
  obtain ⟨e, he⟩ := localSignedReduction_apply (Ω := Ω) hU hét
  refine AlgHom.ext fun b ↦ e.injective ?_
  obtain ⟨a, ha, hres⟩ := he (P.comp f) b
  obtain ⟨a', ha', hres'⟩ := he P (f b)
  have h : a = a' := Subtype.ext (ha.trans ha'.symm)
  exact hres.symm.trans (h ▸ hres')

local notation "left" => (Algebra.TensorProduct.includeLeft : D →ₐ[Rw] D ⊗[Rw] U)
local notation "right" => (Algebra.TensorProduct.includeRight : U →ₐ[Rw] D ⊗[Rw] U)

private theorem sw340_n08_point_ext {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : UnitAction} (hZ : IsLocalSignedScheme M s m J S U label β α) {P Q : Pt}
    (hL : P.comp left = Q.comp left) (hR : unramified(label, hZ, P) = unramified(label, hZ, Q)) :
    P = Q :=
  Algebra.TensorProduct.ext hL ((localSignedReduction hZ.1 hZ.2.1).injective (label.injective hR))

private theorem sw340_n08_actPoints {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : UnitAction} (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hZ : IsLocalSignedScheme M s m J S U label β α) :
    ∃ f : 𝓞 F → Signs → Pt → Pt,
      (∀ a t P, (f a t P) (proj PowerSeries.X ⊗ₜ[Rw] 1) =
        P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1)) ∧
      (∀ a t P, unramified(label, hZ, f a t P) =
        (Ideal.Quotient.mk J.val a * (unramified(label, hZ, P)).1,
          t * (unramified(label, hZ, P)).2)) ∧
      (∀ a b, Ideal.Quotient.mk I.val a = Ideal.Quotient.mk I.val b → f a = f b) ∧
      (∀ P, f 1 1 P = P) ∧ (∀ a b t z P, f (a * b) (t * z) P = f a t (f b z P)) ∧
      ∀ (e : (𝓞 F)ˣ) P, f (e : 𝓞 F) (signedUnitHom I S e).2 P = P.comp (α e).toAlgHom := by
  obtain ⟨d, hd, hx, hd₁, hdm, hdcongr⟩ := sw340_n08_divisionSubstitution M s m
  let l := (localSignedReduction (Ω := Ω) hZ.1 hZ.2.1).trans label
  let f (a : 𝓞 F) (t : Signs) (P : Pt) := Algebra.TensorProduct.productMap
    ((P.comp left).comp (d a)) (l.symm (Ideal.Quotient.mk J.val a * (l (P.comp right)).1,
      t * (l (P.comp right)).2))
  have hL (a : 𝓞 F) (t : Signs) (P : Pt) : (f a t P).comp left = (P.comp left).comp (d a) :=
    Algebra.TensorProduct.productMap_left _ _
  have hR (a : 𝓞 F) (t : Signs) (P : Pt) : unramified(label, hZ, f a t P) =
      (Ideal.Quotient.mk J.val a * (unramified(label, hZ, P)).1,
        t * (unramified(label, hZ, P)).2) := by
    show l ((f a t P).comp right) = _
    exact (congrArg l (Algebra.TensorProduct.productMap_right _ _)).trans (l.apply_symm_apply _)
  refine ⟨f, fun a t P ↦ by
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, hx] using
      AlgHom.congr_fun (hL a t P) (proj PowerSeries.X), hR, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hmem := Ideal.Quotient.eq.mp hab
    rw [hI] at hmem
    have hmem : a - b ∈ v.asIdeal ^ (m : ℕ) * J.val := hmem
    exact funext fun t ↦ funext fun P ↦ sw340_n08_point_ext M s m hZ (by
      rw [hL, hL]
      exact sw340_n08_division_ext M s m (by
        simp only [AlgHom.comp_apply, hx]
        rw [hdcongr a b (Ideal.mul_le_left hmem)])) (by
      rw [hR, hR, Ideal.Quotient.eq.mpr (Ideal.mul_le_right hmem)])
  · intro P
    apply sw340_n08_point_ext M s m hZ
    · rw [hL, hd₁, AlgHom.comp_id]
    · rw [hR, map_one, one_mul, one_mul, Prod.eta]
  · intro a b t z P
    apply sw340_n08_point_ext M s m hZ
    · rw [hL, hL, hL, hdm]
      exact (AlgHom.comp_assoc _ _ _).symm
    · rw [hR, hR, hR, map_mul, mul_assoc, mul_assoc]
  · intro e P
    have hα := hZ.2.2.2.2 e
    apply sw340_n08_point_ext M s m hZ
    · rw [hL]
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, hd,
        hα, map_one, AlgEquiv.toAlgHom_apply]
    · have he : (P.comp (α e).toAlgHom).comp right = (P.comp right).comp (β e).toAlgHom := by
        refine AlgHom.ext fun u ↦ ?_
        have hh := hα (1 : PowerSeries Rw) u
        dsimp only at hh
        rw [← hd, map_one, map_one] at hh
        exact congrArg P hh
      rw [hR, he, sw340_n08_specialization_comp, hZ.2.2.2.1]
      rfl

end SignedPointAction

/-- Paper: Complete Definition III.2.6.1.3, p. 273, and Proposition III.2.6.2.1, p. 274.
The signed residue group acts on the local geometric orbits. An integral lift of the residue
acts by its formal scalar on the division coordinate and by its residue modulo J on the
complementary label. The sign component translates the sign label. -/
theorem exists_localSignedOrbitClassAction
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hZ : IsLocalSignedScheme M s m J S U label β α) :
    ∃ act : SignedResidueClass I S →* Equiv.Perm (OrbitSet(α)),
      ∀ (b : (𝓞 F ⧸ I.val)ˣ) (t : Signs) (a : 𝓞 F)
        (_ : Ideal.Quotient.mk I.val a = b) (P : Pt),
        ∃ Q : Pt,
          Q (proj PowerSeries.X ⊗ₜ[Rw] 1) =
            P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1) ∧
          unramified(label, hZ, Q) =
            (Ideal.Quotient.mk J.val a * (unramified(label, hZ, P)).1, t * (unramified(label, hZ, P)).2) ∧
          act (QuotientGroup.mk (b, t)) (Quotient.mk _ P) = Quotient.mk _ Q := by
  obtain ⟨f, hX, hlabel, hcongr, h₁, hm, hunit⟩ := sw340_n08_actPoints (Ω := Ω) M s m hI hZ
  choose lift hlift using fun b : (𝓞 F ⧸ I.val)ˣ ↦ Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ I.val)
  let F₀ (g : (𝓞 F ⧸ I.val)ˣ × Signs) := f (lift g.1) g.2
  have hF (b : (𝓞 F ⧸ I.val)ˣ) (t : Signs) (a : 𝓞 F) (ha : Ideal.Quotient.mk I.val a = b) :
      F₀ (b, t) = f a t := congrFun (hcongr _ _ ((hlift b).trans ha.symm)) t
  have hF₁ (P : Pt) : F₀ 1 P = P := by
    exact (congrFun (hF 1 1 1 (map_one _)) P).trans (h₁ P)
  have hFm (b d : (𝓞 F ⧸ I.val)ˣ × Signs) (P : Pt) :
      F₀ (b * d) P = F₀ b (F₀ d P) := by
    have hh : Ideal.Quotient.mk I.val (lift b.1 * lift d.1) = (b * d).1 := by
      rw [map_mul, hlift, hlift]
      rfl
    exact (congrFun (hF _ _ _ hh) P).trans (hm _ _ _ _ _)
  have hr (P Q : Pt) : (localSignedOrbitRel α).r P Q ↔
      ∃ e, Q = F₀ (signedUnitHom I S e) P := by
    rw [localSignedOrbitRel_iff]
    exact exists_congr fun e ↦ by rw [hF _ _ (e : 𝓞 F) rfl, hunit]
  obtain ⟨act, hact⟩ := sw340_n08_descendAction (signedUnitHom I S) F₀ hF₁ hFm _ hr
  refine ⟨act, fun b t a ha P ↦ ⟨f a t P, hX a t P, hlabel a t P, ?_⟩⟩
  exact (hact (b, t) P).trans (congrArg (Quotient.mk _) (congrFun (hF b t a ha) P))

/-- The action of the signed residue group on the geometric orbit quotient. -/
def localSignedOrbitClassAction
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hZ : IsLocalSignedScheme M s m J S U label β α) :
    SignedResidueClass I S →* Equiv.Perm (OrbitSet(α)) :=
  (exists_localSignedOrbitClassAction M s m hI hZ).choose

/-- Defining equation for the signed residue action. -/
theorem localSignedOrbitClassAction_def
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hZ : IsLocalSignedScheme M s m J S U label β α) :
    localSignedOrbitClassAction (Ω := Ω) M s m hI hZ =
      (exists_localSignedOrbitClassAction M s m hI hZ).choose := by
  rfl

/-- The orbit action is determined on point representatives by its three components. -/
theorem localSignedOrbitClassAction_apply
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hZ : IsLocalSignedScheme M s m J S U label β α)
    (b : (𝓞 F ⧸ I.val)ˣ) (t : Signs) (a : 𝓞 F) (ha : Ideal.Quotient.mk I.val a = b) (P : Pt) :
    ∃ Q : Pt,
      Q (proj PowerSeries.X ⊗ₜ[Rw] 1) =
        P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1) ∧
      unramified(label, hZ, Q) =
        (Ideal.Quotient.mk J.val a * (unramified(label, hZ, P)).1, t * (unramified(label, hZ, P)).2) ∧
      localSignedOrbitClassAction M s m hI hZ (QuotientGroup.mk (b, t)) (Quotient.mk _ P) =
        Quotient.mk _ Q := by
  exact (exists_localSignedOrbitClassAction M s m hI hZ).choose_spec b t a ha P

section SymbolCongruences

private theorem sw340_n08_normUnit [Algebra Kv Lw] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (x : Lwˣ) :
    ∃ u : Ovˣ, ((u : Ov) : Kv) =
      Algebra.norm Kv (x : Lw) / algebraMap F Kv (ξF : F) ^ adicOrd w (x : Lw) := by
  let z := Units.map (Algebra.norm Kv : Lw →* Kv) x
  let t := Units.map (algebraMap F Kv).toMonoidHom ξF
  let n := adicOrd w (x : Lw)
  let r : Kv := (z : Kv) / (t : Kv) ^ n
  have hr : r ≠ 0 := div_ne_zero z.ne_zero (zpow_ne_zero _ t.ne_zero)
  have hz := adicOrd_norm s hKL (x : Lw) x.ne_zero
  have ht : adicOrd v (t : Kv) = localDegree v := by
    exact (congrArg (fun y : F ↦ adicOrd v (algebraMap F Kv y)) hξF).trans
      (adicOrd_normParameter (v := v) c ξ hξ)
  have ho : adicOrd v r = 0 := by
    have hlog : adicOrd v r = adicOrd v (z : Kv) - n * adicOrd v (t : Kv) := by
      rw [adicOrd, adicOrd, adicOrd, show r = (z : Kv) / (t : Kv) ^ n from rfl,
        map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).mpr z.ne_zero)
          ((Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ t.ne_zero)),
        map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, neg_sub, mul_neg, sub_neg_eq_add, sub_eq_add_neg]
      ac_rfl
    rw [hlog, ht, show adicOrd v (z : Kv) = localDegree v * n from hz, mul_comm, sub_self]
  have hv : Valued.v r = 1 := by
    rw [adicOrd, neg_eq_zero] at ho
    have hv0 : Valued.v r ≠ 0 := (Valuation.ne_zero_iff _).mpr hr
    rw [← WithZero.exp_log hv0, ho, WithZero.exp_zero]
  let y : Ov := ⟨r, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hv.le⟩
  have hy : IsUnit y := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hv
  exact ⟨hy.unit, congrArg Subtype.val hy.unit_spec⟩

private theorem sw340_n08_crt (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (hJ : ¬ v.asIdeal ∣ J.val) (u : Ovˣ) (d : (𝓞 F ⧸ J.val)ˣ) :
    ∃ (b : (𝓞 F ⧸ I.val)ˣ) (a : 𝓞 F), Ideal.Quotient.mk I.val a = b ∧
      algebraMap (𝓞 F) Ov a * (u : Ov) - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) ∧
      Ideal.Quotient.mk J.val a = d := by
  let p := v.asIdeal ^ (m : ℕ)
  let q := IsLocalRing.maximalIdeal Ov ^ (m : ℕ)
  let localMap := Ideal.quotientMap q (algebraMap (𝓞 F) Ov)
    (v.under_maximalIdeal_pow_adicCompletionIntegers (K := F) (m : ℕ)).ge
  let e := RingEquiv.ofBijective localMap
    (v.quotientMap_maximalIdeal_pow_bijective (K := F) (m : ℕ))
  have hc : IsCoprime v.asIdeal J.val := Ideal.coprime_of_no_prime_ge fun P hp hJP hP ↦
    hJ (Ideal.dvd_iff_le.mpr (v.isMaximal.eq_of_le hP.ne_top hp ▸ hJP))
  have hval : I.val = p * J.val := congrArg Subtype.val hI
  let crt := (Ideal.quotEquivOfEq hval).trans (Ideal.quotientMulEquivQuotientProd p J.val hc.pow_left)
  let c₀ := e.symm (Ideal.Quotient.mk q ((u⁻¹ : Ovˣ) : Ov))
  have hc₀ : IsUnit c₀ := (u⁻¹).isUnit.map (e.symm.toRingHom.comp (Ideal.Quotient.mk q))
  have hb : IsUnit (crt.symm (c₀, (d : 𝓞 F ⧸ J.val))) :=
    (Prod.isUnit_iff.mpr ⟨hc₀, d.isUnit⟩).map crt.symm.toRingHom
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (crt.symm (c₀, (d : 𝓞 F ⧸ J.val)))
  have hcoords : crt (Ideal.Quotient.mk I.val a) = (c₀, (d : 𝓞 F ⧸ J.val)) := by
    rw [ha, RingEquiv.apply_symm_apply]
  have hlocal : Ideal.Quotient.mk p a = c₀ := by
    have hh := congrArg Prod.fst hcoords
    simpa only [crt, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk] using hh
  have haJ : Ideal.Quotient.mk J.val a = d := by
    have hh := congrArg Prod.snd hcoords
    simpa only [crt, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk] using hh
  have hloc : Ideal.Quotient.mk q (algebraMap (𝓞 F) Ov a) = Ideal.Quotient.mk q ↑u⁻¹ :=
    (congrArg e hlocal).trans (e.apply_symm_apply _)
  refine ⟨hb.unit, a, ha.trans hb.unit_spec.symm, ?_, haJ⟩
  apply Ideal.Quotient.eq.mp
  rw [map_mul, hloc, ← map_mul, Units.inv_mul]

end SymbolCongruences

section SymbolFrobenius

private theorem sw340_n08_nonunit_residue_zero (a : integralClosure Rw Ω)
    (ha : IsLocalNonunit w (a : Ω)) : IsLocalRing.residue _ a = 0 := by
  by_contra hn
  obtain ⟨u, rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp hn
  exact ha.2 (↑(u⁻¹ : (integralClosure Rw Ω)ˣ) : integralClosure Rw Ω)
    (congrArg (Subalgebra.val _) u.inv_mul) (u⁻¹ : (integralClosure Rw Ω)ˣ).val.property

private theorem sw340_n08_reductionFrobenius (hU : Module.Finite Rw U) (hét : Algebra.Etale Rw U)
    (σ : Ω ≃ₐ[Lw] Ω) (n : ℤ) (hσ : IsResidueFrobeniusPower w σ n) (P : U →ₐ[Rw] Ω) :
    let Q := (σ.toAlgHom.restrictScalars Rw).comp P
    let r := localSignedReduction hU hét
    if 0 ≤ n then ∀ t, r Q t = r P t ^ (w.asIdeal.absNorm ^ n.toNat)
    else ∀ t, r P t = r Q t ^ (w.asIdeal.absNorm ^ (-n).toNat) := by
  dsimp only
  let Q := (σ.toAlgHom.restrictScalars Rw).comp P
  let res := IsLocalRing.residue (integralClosure Rw Ω)
  obtain ⟨e, he⟩ := localSignedReduction_apply (Ω := Ω) hU hét
  split <;> rename_i hn
  · intro t
    obtain ⟨a, ha, har⟩ := he P t
    obtain ⟨b, hb, hbr⟩ := he Q t
    have hba : (b : Ω) = σ (a : Ω) := hb.trans (congrArg σ ha.symm)
    have hf := hσ (a : Ω) a.property
    rw [ite_eq_left hn, ← hba] at hf
    have hz : res (b - a ^ (w.asIdeal.absNorm ^ n.toNat)) = 0 :=
      sw340_n08_nonunit_residue_zero _ (by simpa only [Subalgebra.coe_sub, Subalgebra.coe_pow])
    have hr₁ : res a = e (localSignedReduction hU hét P t) := har
    have hr₂ : res b = e (localSignedReduction hU hét Q t) := hbr
    apply e.injective
    calc
      _ = res b := hr₂.symm
      _ = res (a ^ (w.asIdeal.absNorm ^ n.toNat)) :=
        sub_eq_zero.mp ((map_sub res b _).symm.trans hz)
      _ = res a ^ (w.asIdeal.absNorm ^ n.toNat) := map_pow res a _
      _ = _ := (congrArg (· ^ (w.asIdeal.absNorm ^ n.toNat)) hr₁).trans (map_pow e _ _).symm
  · intro t
    obtain ⟨a, ha, har⟩ := he P t
    obtain ⟨b, hb, hbr⟩ := he Q t
    have hba : (b : Ω) = σ (a : Ω) := hb.trans (congrArg σ ha.symm)
    have hf := hσ (a : Ω) a.property
    rw [ite_eq_right hn, ← hba] at hf
    have hz : res (a - b ^ (w.asIdeal.absNorm ^ (-n).toNat)) = 0 :=
      sw340_n08_nonunit_residue_zero _ (by simpa only [Subalgebra.coe_sub, Subalgebra.coe_pow])
    have hr₁ : res a = e (localSignedReduction hU hét P t) := har
    have hr₂ : res b = e (localSignedReduction hU hét Q t) := hbr
    apply e.injective
    calc
      _ = res a := hr₁.symm
      _ = res (b ^ (w.asIdeal.absNorm ^ (-n).toNat)) :=
        sub_eq_zero.mp ((map_sub res a _).symm.trans hz)
      _ = res b ^ (w.asIdeal.absNorm ^ (-n).toNat) := map_pow res b _
      _ = _ := (congrArg (· ^ (w.asIdeal.absNorm ^ (-n).toNat)) hr₂).trans (map_pow e _ _).symm

private theorem sw340_n08_labelFrobenius {label : UnramifiedLabel}
    {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hZ : IsLocalSignedScheme M s m J S U label β α)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (ξJ : (𝓞 F ⧸ J.val)ˣ) (hξJ : Ideal.Quotient.mk J.val ξ = ξJ)
    (n : ℤ) (p q : U →ₐ[Rw] kbar)
    (h : if 0 ≤ n then ∀ t, q t = p t ^ (w.asIdeal.absNorm ^ n.toNat)
      else ∀ t, p t = q t ^ (w.asIdeal.absNorm ^ (-n).toNat)) :
    label q = ((↑(ξJ ^ n) : 𝓞 F ⧸ J.val) * (label p).1, modulusSigns S ξF ^ n * (label p).2) := by
  let k := IsLocalRing.ResidueField Rw
  let : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card k = w.asIdeal.absNorm := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply]
    exact (Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := H)).toEquiv).symm
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k kbar
  let power (d : ℕ) (r : U →ₐ[Rw] kbar) := ((φ ^ d).restrictScalars Rw).toAlgHom.comp r
  have hp (d : ℕ) (r : U →ₐ[Rw] kbar) (t : U) : power d r t = r t ^ (w.asIdeal.absNorm ^ d) := by
    change (φ ^ d) (r t) = _
    rw [← hcard, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hlabel (d : ℕ) (r : U →ₐ[Rw] kbar) : label (power d r) =
      ((↑(ξJ ^ d) : 𝓞 F ⧸ J.val) * (label r).1, modulusSigns S ξF ^ d * (label r).2) := by
    induction d with
    | zero => simp only [power, pow_zero, Units.val_one, one_mul, Prod.eta]; rfl
    | succ d ih =>
      have hs : ∀ t, power (d + 1) r t = power d r t ^ w.asIdeal.absNorm := by
        intro t
        rw [hp, hp, ← pow_mul, pow_succ]
      rw [hZ.2.2.1 _ _ hs ξ hξ ξF hξF, ih, hξJ, pow_succ', pow_succ', Units.val_mul,
        mul_assoc, mul_assoc]
  split at h
  next hn =>
    have hh : q = power n.toNat p := AlgHom.ext fun t ↦ (h t).trans (hp _ _ _).symm
    rw [hh, hlabel, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hn]
  next hn =>
    have hh : p = power (-n).toNat q := AlgHom.ext fun t ↦ (h t).trans (hp _ _ _).symm
    have hh' := hlabel (-n).toNat q
    rw [← hh, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -n)] at hh'
    simp only [hh', ← mul_assoc, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_mul, Prod.eta]

end SymbolFrobenius

section SymbolOnPoints

private theorem sw340_n08_symbolOnPoints [Algebra Kv Lw] (hKL : IsCompatibleCompletion v w s)
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hZ : IsLocalSignedScheme M s m J S U label β α)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (ξJ : (𝓞 F ⧸ J.val)ˣ) (hξJ : Ideal.Quotient.mk J.val ξ = ξJ)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL) (x : Lwˣ) (n : ℤ)
    (hn : adicOrd w (x : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n))
    (a : 𝓞 F) (ha : algebraMap (𝓞 F) Ov a * (u : Ov) - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ))
    (P : Pt) :
    let Q := ((recL x).toAlgHom.restrictScalars Rw).comp P
    Q (proj PowerSeries.X ⊗ₜ[Rw] 1) =
      P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1) ∧
    unramified(label, hZ, Q) =
      ((↑(ξJ ^ n) : 𝓞 F ⧸ J.val) * (unramified(label, hZ, P)).1,
        modulusSigns S ξF ^ n * (unramified(label, hZ, P)).2) := by
  let : Algebra Kv Ω := ((algebraMap Lw Ω).comp (algebraMap Kv Lw)).toAlgebra
  have : IsScalarTower Kv Lw Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨hdiv, hfrob⟩ := localSymbol_galois M s m Ω hKL ξ hξ recL hrec x n hn u hu a ha
  let Q := ((recL x).toAlgHom.restrictScalars Rw).comp P
  let lift := AlgHom.liftEquiv Rw Lw D Ω
  let P' := lift (P.comp Algebra.TensorProduct.includeLeft)
  let Q' := (recL x).toAlgHom.comp P'
  have hX := (isScalarDivisionPoint_iff M s m Ω a P' Q').mp (hdiv P' Q' fun _ ↦ rfl)
  refine ⟨?_, sw340_n08_labelFrobenius M s m hZ ξ hξ ξF hξF ξJ hξJ n _ _ ?_⟩
  · simpa only [divisionPointCoord, Q', P', lift, AlgHom.comp_apply, AlgHom.liftEquiv_tmul,
      AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply, one_smul,
      Algebra.TensorProduct.includeLeft_apply] using hX
  · exact sw340_n08_reductionFrobenius hZ.1 hZ.2.1 (recL x) n hfrob
      (P.comp Algebra.TensorProduct.includeRight)

private theorem sw340_n08_symbolOnOrbits {label : UnramifiedLabel}
    {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hZ : IsLocalSignedScheme M s m J S U label β α)
    (σ : Ω →ₐ[Rw] Ω) (b : (𝓞 F ⧸ I.val)ˣ) (t : Signs) (a : 𝓞 F)
    (ha : Ideal.Quotient.mk I.val a = b)
    (hp : ∀ P : Pt, (σ.comp P) (proj PowerSeries.X ⊗ₜ[Rw] 1) =
      P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1) ∧
      unramified(label, hZ, σ.comp P) =
        (Ideal.Quotient.mk J.val a * (unramified(label, hZ, P)).1,
          t * (unramified(label, hZ, P)).2)) (q : OrbitSet(α)) :
    localSignedOrbitGalois α σ q = localSignedOrbitClassAction M s m hI hZ (QuotientGroup.mk (b, t)) q := by
  refine Quotient.inductionOn q fun P ↦ ?_
  obtain ⟨Q, hQ, hlabel, horbit⟩ := localSignedOrbitClassAction_apply M s m hI hZ b t a ha P
  have he := sw340_n08_point_ext M s m hZ (P := σ.comp P) (Q := Q)
    (sw340_n08_division_ext M s m ((hp P).1.trans hQ.symm)) ((hp P).2.trans hlabel.symm)
  rw [localSignedOrbitGalois_apply, he, horbit]

end SymbolOnPoints

/-- Paper: Complete Proposition III.2.6.2.1, p. 274. Clause c1. The local Artin action on the
geometric signed division orbits and the restricted signed global ray character are given by
the same class. The two congruences specify its finite component by the Chinese remainder
identification, with the local congruence written as a product by the norm unit. -/
theorem localSymbol_signedOrbits [Algebra Kv Lw] (hKL : IsCompatibleCompletion v w s)
    {label : UnramifiedLabel} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)} {α : UnitAction}
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (hZ : IsLocalSignedScheme M s m J S U label β α)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL) (x : Lwˣ) :
    let n := adicOrd w (x : Lw)
    ∃ (ξ : 𝓞 F) (ξF : Fˣ) (ξJ : (𝓞 F ⧸ J.val)ˣ) (u : Ovˣ)
      (b : (𝓞 F ⧸ I.val)ˣ) (a : 𝓞 F),
      algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      (ξF : F) = ξ ∧ Ideal.Quotient.mk J.val ξ = ξJ ∧
      ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) / algebraMap F Kv (ξF : F) ^ n ∧
      Ideal.Quotient.mk I.val a = b ∧
      algebraMap (𝓞 F) Ov a * (u : Ov) - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) ∧
      Ideal.Quotient.mk J.val a = ↑(ξJ ^ n) ∧
      let symbol : SignedResidueClass I S := QuotientGroup.mk (b, modulusSigns S ξF ^ n)
      (∀ P : Pt,
        let Q := ((recL x).toAlgHom.restrictScalars Rw).comp P
        Q (proj PowerSeries.X ⊗ₜ[Rw] 1) =
          P (proj ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ⊗ₜ[Rw] 1) ∧
        unramified(label, hZ, Q) =
          ((↑(ξJ ^ n) : 𝓞 F ⧸ J.val) * (unramified(label, hZ, P)).1,
            modulusSigns S ξF ^ n * (unramified(label, hZ, P)).2)) ∧
      (∀ q : OrbitSet(α),
        localSignedOrbitGalois α ((recL x).toAlgHom.restrictScalars Rw) q =
          localSignedOrbitClassAction M s m hI hZ symbol q) ∧
      ∀ {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
        [Algebra H Ω] [IsScalarTower H Lw Ω]
        (j : ΩH →ₐ[H] Ω) (ρ : (ΩH ≃ₐ[H] ΩH) →* SignedResidueClass I S),
        IsSignedRealization I S g ρ →
          ∃ σ : ΩH ≃ₐ[H] ΩH, (∀ y : ΩH, j (σ y) = recL x (j y)) ∧ ρ σ = symbol := by
  let n := adicOrd w (x : Lw)
  obtain ⟨ξ, hξ, hspan⟩ := normParameter_descends c v
  have hξ0 : ξ ≠ 0 := fun h ↦ (pow_ne_zero _ (nonZeroDivisors.ne_zero (primeIdeal v).property))
    (hspan.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  let ξF := Units.mk0 (ξ : F) (RingOfIntegers.coe_injective.ne hξ0)
  have hξJ := (normParameter_residue_signs c v J hJ S ξ hξ 1).1
  let ξJ := hξJ.unit
  obtain ⟨u, hu⟩ := sw340_n08_normUnit s hKL ξ hξ ξF rfl x
  obtain ⟨b, a, hab, hau, haJ⟩ := sw340_n08_crt (v := v) m hI hJ u (ξJ ^ n)
  have hu' : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n) := by
    rw [hu, zpow_neg, div_eq_mul_inv]
    rfl
  have hp := sw340_n08_symbolOnPoints M s m hKL hZ ξ hξ ξF rfl ξJ hξJ.unit_spec.symm
    recL hrec x n rfl u hu' a hau
  refine ⟨ξ, ξF, ξJ, u, b, a, hξ, rfl, hξJ.unit_spec.symm, hu, hab, hau, haJ, hp, ?_, ?_⟩
  · apply sw340_n08_symbolOnOrbits M s m hI hZ _ b _ a hab
    intro P
    rw [haJ]
    exact hp P
  · intro ΩH _ _ _ _ _ j ρ hρ
    let : Algebra ΩH Ω := j.toRingHom.toAlgebra
    have : IsScalarTower H ΩH Ω := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
    let σ := ((recL x).restrictScalars H).restrictNormal ΩH
    have hσ : ∀ y, j (σ y) = recL x (j y) :=
      ((recL x).restrictScalars H).restrictNormal_commutes ΩH
    have hlevel : localLevelIdeal I v = IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
      have hval : I.val = v.asIdeal ^ (m : ℕ) * J.val := congrArg Subtype.val hI
      have hf := FiniteMultiplicity.of_prime_left v.prime (nonZeroDivisors.ne_zero I.property)
      rw [hval] at hf
      rw [localLevelIdeal, hval, multiplicity_mul v.prime hf, multiplicity_pow_self_of_prime v.prime,
        multiplicity_eq_zero_of_not_dvd hJ, add_zero, Ideal.map_pow,
        HeightOneSpectrum.map_asIdeal_adicCompletionIntegers]
    have hbJ : Ideal.Quotient.mk J.val (a * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat) := by
      have hn : n + ((-n).toNat : ℤ) = (n.toNat : ℤ) := by omega
      rw [map_mul, haJ, map_pow, map_pow, hξJ.unit_spec.symm, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast ξJ (-n).toNat,
        ← zpow_add, hn, zpow_natCast]
    let : Algebra Kv Ω := ((algebraMap Lw Ω).comp (algebraMap Kv Lw)).toAlgebra
    have : IsScalarTower Kv Lw Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ⟨σ, hσ, localSymbol_realization s m Ω j hKL hI hJ ξ hξ ξF rfl recL hrec x n rfl u hu'
      b a hab (hlevel.symm ▸ hau) hbJ hρ σ hσ⟩

end LocalScheme

section RationalWitness

local notation "Lp" v => HeightOneSpectrum.adicCompletion ℚ v
local notation "Rp" v => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "Ωp" v => AlgebraicClosure (Lp v)
local notation "AllReal" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

private theorem sw340_n08_rationalThree :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v), v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧ IsCompatibleCompletion v v s ∧
        algebraMap (𝓞 ℚ) (𝓞 ℚ) 3 = normParameter g v ⟨c.pi v, c.generates v⟩ ∧ adicOrd v (3 : Lp v) = 1 := by
  obtain ⟨g, c, hπ, hnorm, -⟩ := rationalExample
  let p : Ideal (𝓞 ℚ) := Ideal.span {3}
  have hp : p.absNorm = 3 := by
    suffices (Ideal.span {((3 : ℕ) : 𝓞 ℚ)}).absNorm = 3 from this
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hpr : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hp]; exact Nat.prime_three)
  have hp₀ : p ≠ ⊥ := fun h ↦ (by decide : (0 : ℕ) ≠ 3) (by rwa [h, Ideal.absNorm_bot] at hp)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨p, hpr, hp₀⟩
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s₀⟩ := localGround_nonempty g hw
  let s : LocalGround g v v := { s₀ with
    intMap := RingHom.id _
    intMap_continuous := continuous_id
    intMap_extends := fun a ↦ congrArg (algebraMap (𝓞 ℚ) (Rp v))
      (RingOfIntegers.coe_injective («K» := ℚ) rfl) }
  have hξ : algebraMap (𝓞 ℚ) (𝓞 ℚ) 3 = normParameter g v ⟨c.pi v, c.generates v⟩ := by
    rw [map_ofNat, hnorm, hπ, show v.asIdeal.absNorm = 3 from hp, Nat.cast_ofNat]
  have hd : localDegree v = 1 := by
    rw [localDegree_eq_orderOf_sigma g v, Subsingleton.elim (g.sigma (primeIdeal v)) 1, orderOf_one]
  have hn := adicOrd_normParameter (v := v) c 3 hξ
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat, hd] at hn
  exact ⟨g, c, v, s, rfl, fun _ ↦ rfl, hξ, hn⟩

private theorem sw340_n08_ratQuotient (J : (Ideal (𝓞 ℚ))⁰) (n : ℕ)
    (hJ : J.val = Ideal.span {(n : 𝓞 ℚ)}) : Nonempty (𝓞 ℚ ⧸ J.val ≃+* ZMod n) :=
  ⟨(Ideal.quotientEquiv J.val (Ideal.span {(n : ℤ)}) Rat.ringOfIntegersEquiv (by
    rw [hJ, Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, map_natCast])).trans
    (Int.quotientSpanNatEquivZMod n)⟩

private theorem sw340_n08_rationalResidues (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)}) :
    ∃ (I J : (Ideal (𝓞 ℚ))⁰) (b : (𝓞 ℚ ⧸ I.val)ˣ) (_ : (𝓞 ℚ ⧸ J.val) ≃+* ZMod 5),
      I = primeIdeal v ^ (1 : ℕ) * J ∧ J.val = Ideal.span {(5 : 𝓞 ℚ)} ∧ ¬ v.asIdeal ∣ J.val ∧
      Ideal.Quotient.mk I.val 7 = b ∧ Ideal.Quotient.mk J.val 7 = 2 ∧
      Ideal.Quotient.mk J.val 7 * Ideal.Quotient.mk J.val 3 = 1 ∧
      algebraMap (𝓞 ℚ) (Rp v) 7 * ((1 : (Rp v)ˣ) : Rp v) - 1 ∈
        IsLocalRing.maximalIdeal (Rp v) ^ (1 : ℕ) := by
  let J : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {5}, mem_nonZeroDivisors_of_ne_zero fun h ↦
    (by decide : (5 : ℤ) ≠ 0) (by
      have hh := congrArg Rat.ringOfIntegersEquiv (Ideal.span_singleton_eq_bot.mp h)
      rwa [map_ofNat, map_zero] at hh)⟩
  have hJ : J.val = Ideal.span {(5 : 𝓞 ℚ)} := rfl
  have hcop : ¬ v.asIdeal ∣ J.val := by
    rw [hv, hJ, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_ofNat, map_ofNat]
    decide
  let I := primeIdeal v ^ (1 : ℕ) * J
  have hI : I.val = Ideal.span {(15 : 𝓞 ℚ)} := by
    suffices v.asIdeal ^ 1 * J.val = Ideal.span {(15 : 𝓞 ℚ)} from this
    rw [pow_one, hv, hJ, Ideal.span_singleton_mul_span_singleton]
    norm_num
  obtain ⟨e5⟩ := sw340_n08_ratQuotient J 5 hJ
  obtain ⟨e15⟩ := sw340_n08_ratQuotient I 15 hI
  have hb : IsUnit (Ideal.Quotient.mk I.val 7) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val 13)
    apply e15.injective
    simpa only [map_mul, map_ofNat, map_one] using (by decide : (7 : ZMod 15) * 13 = 1)
  refine ⟨I, J, hb.unit, e5, rfl, hJ, hcop, hb.unit_spec.symm, ?_, ?_, ?_⟩
  · apply e5.injective
    simpa only [map_ofNat] using (by decide : (7 : ZMod 5) = 2)
  · apply e5.injective
    simpa only [map_mul, map_ofNat, map_one] using (by decide : (7 : ZMod 5) * 3 = 1)
  · rw [Units.val_one, mul_one, ← map_one (algebraMap (𝓞 ℚ) (Rp v)), ← map_sub]
    have hmem : (7 : 𝓞 ℚ) - 1 ∈ v.asIdeal ^ (1 : ℕ) := by
      rw [pow_one, hv, Ideal.mem_span_singleton]
      exact ⟨2, by norm_num⟩
    rw [← v.under_maximalIdeal_pow_adicCompletionIntegers (K := ℚ)] at hmem
    exact hmem

private theorem sw340_n08_rationalUnits (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  rcases Int.units_eq_one_or (Units.map Rat.ringOfIntegersEquiv.toMonoidHom e) with h | h
  · left
    exact Units.ext (Rat.ringOfIntegersEquiv.injective ((congrArg Units.val h).trans
      (map_one Rat.ringOfIntegersEquiv).symm))
  · right
    exact Units.ext (Rat.ringOfIntegersEquiv.injective ((congrArg Units.val h).trans
      (by simp only [Units.val_neg, Units.val_one, map_neg, map_one])))

private theorem sw340_n08_rationalPoint {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 ℚ)} (s : LocalGround g v v) {I J : (Ideal (𝓞 ℚ))⁰}
    {U : Type} [CommRing U] [Algebra (Rp v) U]
    {label : (U →ₐ[Rp v] AlgebraicClosure (IsLocalRing.ResidueField (Rp v))) ≃
      ((𝓞 ℚ ⧸ J.val) × (AllReal → SignTypeˣ))} {β : (𝓞 ℚ)ˣ →* (U ≃ₐ[Rp v] U)}
    {α : (𝓞 ℚ)ˣ →* (((PowerSeries (Rp v) ⧸ M.divisionIdeal s 1) ⊗[Rp v] U) ≃ₐ[Rp v]
      ((PowerSeries (Rp v) ⧸ M.divisionIdeal s 1) ⊗[Rp v] U))}
    (hI : I = primeIdeal v ^ (1 : ℕ) * J) (hZ : IsLocalSignedScheme M s 1 J AllReal U label β α)
    (e5 : (𝓞 ℚ ⧸ J.val) ≃+* ZMod 5) :
    let lab (P : ((PowerSeries (Rp v) ⧸ M.divisionIdeal s 1) ⊗[Rp v] U) →ₐ[Rp v] Ωp v) :=
      label (localSignedReduction hZ.1 hZ.2.1 (P.comp Algebra.TensorProduct.includeRight))
    ∃ P, lab P = (1, 1) ∧ P.comp (α (-1)).toAlgHom ≠ P ∧
      ∀ Q, (lab Q).1 = 2 → (Quotient.mk (localSignedOrbitRel α) P) ≠ Quotient.mk _ Q := by
  let D := PowerSeries (Rp v) ⧸ M.divisionIdeal s 1
  let Pt := (D ⊗[Rp v] U) →ₐ[Rp v] Ωp v
  let l := (localSignedReduction (Ω := Ωp v) hZ.1 hZ.2.1).trans label
  let lab (P : Pt) := l (P.comp Algebra.TensorProduct.includeRight)
  obtain ⟨P₀, -, -⟩ := divisionPoints_freeRankOne M s 1 (Ωp v)
  let P : Pt := Algebra.TensorProduct.productMap
    ((P₀.restrictScalars (Rp v)).comp Algebra.TensorProduct.includeRight) (l.symm (1, 1))
  have hP : lab P = (1, 1) :=
    (congrArg l (Algebra.TensorProduct.productMap_right _ _)).trans (l.apply_symm_apply _)
  obtain ⟨f, -, hf, -, -, -, he⟩ := sw340_n08_actPoints (Ω := Ωp v) M s 1 hI hZ
  have hunit (e : (𝓞 ℚ)ˣ) : (lab (P.comp (α e).toAlgHom)).1 = Ideal.Quotient.mk J.val (e : 𝓞 ℚ) := by
    have hh : lab (P.comp (α e).toAlgHom) =
        (Ideal.Quotient.mk J.val (e : 𝓞 ℚ) * (lab P).1, (signedUnitHom I AllReal e).2 * (lab P).2) :=
      (congrArg lab (he e P)).symm.trans (hf (e : 𝓞 ℚ) (signedUnitHom I AllReal e).2 P)
    rw [hP] at hh
    exact (congrArg Prod.fst hh).trans (mul_one _)
  refine ⟨P, hP, ?_, ?_⟩
  · intro hh
    have hneg := hunit (-1)
    rw [hh, hP] at hneg
    have hz := congrArg e5 hneg
    exact (by decide : (1 : ZMod 5) ≠ -1) (by
      simpa only [Prod.fst, Units.val_neg, Units.val_one, map_neg, map_one] using hz)
  · intro Q hQ hPQ
    obtain ⟨e, rfl⟩ := (localSignedOrbitRel_iff α P Q).mp (Quotient.exact hPQ)
    have hbar := congrArg e5 (hQ.symm.trans (hunit e))
    rcases sw340_n08_rationalUnits e with rfl | rfl
    · exact (by decide : (2 : ZMod 5) ≠ 1) (by simpa only [Units.val_one, map_one, map_ofNat] using hbar)
    · exact (by decide : (2 : ZMod 5) ≠ -1) (by
        simpa only [Units.val_neg, Units.val_one, map_neg, map_one, map_ofNat] using hbar)

/-- Paper: Complete Proposition III.2.6.2.1, p. 274. Joint non-vacuity at v = w = (3) over
the rationals, with I = (15), J = (5), the real place selected, and x = 1/3. The norm
unit is 1, and the complementary multiplier is 3⁻¹ = 2 mod 5, so CRT gives 7 mod 15.
The unit −1 moves a geometric point within its orbit, while the reciprocity class moves
an orbit to a different orbit. -/
theorem localSymbol_signedOrbits_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v) (I J : (Ideal (𝓞 ℚ))⁰),
      let R := v.adicCompletionIntegers ℚ
      let L := v.adicCompletion ℚ
      let Ω := AlgebraicClosure L
      let D := PowerSeries R ⧸ M.divisionIdeal s 1
      let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
      ∃ (U : Type) (_ : CommRing U) (_ : Algebra R U)
        (label : (U →ₐ[R] AlgebraicClosure (IsLocalRing.ResidueField R)) ≃
          ((𝓞 ℚ ⧸ J.val) × (S → SignTypeˣ)))
        (β : (𝓞 ℚ)ˣ →* (U ≃ₐ[R] U))
        (α : (𝓞 ℚ)ˣ →* ((D ⊗[R] U) ≃ₐ[R] (D ⊗[R] U)))
        (hI : I = primeIdeal v ^ (1 : ℕ) * J)
        (hZ : IsLocalSignedScheme M s 1 J S U label β α)
        (recL : Lˣ → (Ω ≃ₐ[L] Ω)) (x : Lˣ) (b : (𝓞 ℚ ⧸ I.val)ˣ)
        (P : (D ⊗[R] U) →ₐ[R] Ω),
        v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧ J.val = Ideal.span {(5 : 𝓞 ℚ)} ∧
        ¬ v.asIdeal ∣ J.val ∧ IsCompatibleCompletion v v s ∧
        algebraMap (𝓞 ℚ) (𝓞 ℚ) 3 = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
        IsLocalArtinMap v recL ∧ (x : L) = (3 : L)⁻¹ ∧ adicOrd v (x : L) = -1 ∧
        Ideal.Quotient.mk I.val (7 : 𝓞 ℚ) = b ∧ P.comp (α (-1)).toAlgHom ≠ P ∧
        let symbol : SignedResidueClass I S := QuotientGroup.mk (b, 1)
        let q := Quotient.mk (localSignedOrbitRel α) P
        symbol ≠ 1 ∧
        localSignedOrbitGalois α ((recL x).toAlgHom.restrictScalars R) q =
          localSignedOrbitClassAction M s 1 hI hZ symbol q ∧
        localSignedOrbitGalois α ((recL x).toAlgHom.restrictScalars R) q ≠ q := by
  obtain ⟨g, c, v, s, hv, hKL, hξ, hn₃⟩ := sw340_n08_rationalThree
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨I, J, b, e5, hI, hJ, hcop, hb, h7, h21, hloc⟩ := sw340_n08_rationalResidues v hv
  let ξF := Units.mk0 (3 : ℚ) (by norm_num)
  have hξF : (ξF : ℚ) = ((3 : 𝓞 ℚ) : ℚ) := by rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]; rfl
  have hunitJ := (normParameter_residue_signs c v J hcop AllReal 3 hξ 1).1
  let ξJ := hunitJ.unit
  have hbJ : Ideal.Quotient.mk J.val 7 = (↑(ξJ ^ (-1 : ℤ)) : 𝓞 ℚ ⧸ J.val) := by
    rw [← hunitJ.unit_spec] at h21
    rw [zpow_neg_one, ← one_mul (↑(ξJ⁻¹) : 𝓞 ℚ ⧸ J.val), ← h21, mul_assoc, Units.mul_inv, mul_one]
  have hsign : modulusSigns AllReal ξF = 1 := by
    funext τ
    apply Units.ext
    change SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property (3 : ℚ)) = 1
    rw [map_ofNat]
    exact sign_pos (by norm_num)
  let x := Units.mk0 ((3 : Lp v)⁻¹) (by norm_num)
  have hn : adicOrd v (x : Lp v) = -1 := by
    have hh : (x : Lp v) = (3 : Lp v)⁻¹ := rfl
    rw [hh, adicOrd, map_inv₀, WithZero.log_inv]
    exact congrArg (fun n : ℤ ↦ -n) hn₃
  let : Algebra ℚ (Lp v) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have hu : (((1 : (Rp v)ˣ) : Rp v) : Lp v) =
      Algebra.norm (Lp v) (x : Lp v) * algebraMap ℚ (Lp v) ((3 : 𝓞 ℚ) : ℚ) ^ (-(-1 : ℤ)) := by
    rw [Algebra.norm_self, MonoidHom.id_apply, RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat,
      neg_neg, zpow_one, show (x : Lp v) = (3 : Lp v)⁻¹ from rfl, inv_mul_cancel₀ (by norm_num)]
    rfl
  obtain ⟨U, _, _, label, β, α, hZ⟩ := exists_isLocalSignedScheme M s 1 J AllReal hcop
  obtain ⟨recL, hrec⟩ := exists_isLocalArtinMap v (Ω := Ωp v)
  obtain ⟨P, hP, hne, hmove⟩ := sw340_n08_rationalPoint M s hI hZ e5
  let σ := (recL x).toAlgHom.restrictScalars (Rp v)
  let act := localSignedOrbitClassAction (Ω := Ωp v) M s 1 hI hZ
  let symbol : SignedResidueClass I AllReal := QuotientGroup.mk (b, 1)
  let q := Quotient.mk (localSignedOrbitRel α) P
  have hp := sw340_n08_symbolOnPoints M s 1 hKL hZ 3 hξ ξF hξF ξJ hunitJ.unit_spec.symm
    recL hrec x (-1) hn 1 hu 7 hloc
  have haction : localSignedOrbitGalois α σ q = act symbol q := by
    apply sw340_n08_symbolOnOrbits M s 1 hI hZ σ b 1 7 hb
    intro P'
    have hs : modulusSigns AllReal ξF ^ (-1 : ℤ) = 1 := by rw [hsign, one_zpow]
    exact ⟨(hp P').1, (hp P').2.trans (Prod.ext
      (congrArg (· * _) hbJ.symm) (congrArg (· * _) hs))⟩
  have hgal : localSignedOrbitGalois α σ q ≠ q := by
    intro h
    have hl := (congrArg Prod.fst (hp P).2).trans
      ((congrArg₂ (· * ·) (hbJ.symm.trans h7) (congrArg Prod.fst hP)).trans (mul_one _))
    exact hmove (σ.comp P) hl (h.symm.trans (localSignedOrbitGalois_apply α σ P))
  refine ⟨g, c, M, v, s, I, J, U, inferInstance, inferInstance, label, β, α, hI, hZ, recL, x, b, P,
    hv, hJ, hcop, hKL, hξ, hrec, rfl, hn, hb, hne, ?_, haction, hgal⟩
  intro h
  have hone := (congrArg act (show symbol = 1 from h)).trans (map_one act)
  exact hgal (haction.trans (congrArg (fun e ↦ e q) hone))

end RationalWitness

end Masullo.ADIII
