module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalReciprocity_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §8.1 (second part) and §§8.2–8.3, pp. 29–30 (TeX lines 2780–2985). The
complementary division labels and the sign torsor (Definition 8.3, (8.1.4)–(8.1.5)), the
unramified factors over the local integers (Lemma 8.4), the local Artin action
(Proposition 8.5, (8.2.1)–(8.2.2)), the norm subgroup at a prime-power level (Lemma 8.6,
(8.3.1)–(8.3.2)), the positive units and the sign image (Definition 8.7, (8.3.3)) and the
decomposition of w in F_{𝔭^m,S} (Lemma 8.8, (8.3.4)). The encoding of local reciprocity is
explained in Sec8a.

Encoding.
* Finite étale schemes over 𝒪_L are finite étale 𝒪_L-algebras U, labelled through their
  geometric special points U → k̄ (k the residue field of 𝒪_L), with arithmetic residue
  Frobenius acting on labels (`IsLabelledFactor`), as in Theorem 4.3(2)
  (`IsCompletedOrbitOrder`). Here k̄ carries Mathlib's algebra structure
  `AlgebraicClosure.instAlgebra`.
* Proposition 8.5 is recorded through three computations: the local Lubin–Tate and residue
  Frobenius action of rec_L(x) (`localSymbol_galois`), the formal idelic action (6.3.3) of
  the norm idèle (`localSymbol_idelic`), whose value is the class (8.2.1), and the value of a
  global realization ρ_{I,S} on the restriction of rec_L(x) (`localSymbol_realization`), the
  comparison with the signed global ray action. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section UnramifiedFactors

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable (w : HeightOneSpectrum (𝓞 H))

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.4), p. 273. A finite étale scheme Spec U over 𝒪_L with
geometric special fibre labelled by a finite set X, on which arithmetic residue Frobenius
acts by φ: if Q = Frob ∘ P, that is Q(b) = P(b)^q with q = #(𝒪_L/w), then
label(Q) = φ(label(P)). -/
@[expose] def IsLabelledFactor {X : Type*} (U : Type*) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ X) (φ : X → X) : Prop :=
  Module.Finite Rw U ∧ Algebra.Etale Rw U ∧
    ∀ P Q : U →ₐ[Rw] kbar, (∀ b, Q b = P b ^ w.asIdeal.absNorm) → label Q = φ (label P)

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.5), p. 273. The fibre product of two labelled factors over
𝒪_L is a labelled factor with the product labels and the product Frobenius action. -/
theorem IsLabelledFactor.tensor {X₁ X₂ : Type*} {U₁ U₂ : Type uH} [CommRing U₁] [Algebra Rw U₁]
    [CommRing U₂] [Algebra Rw U₂] {l₁ : (U₁ →ₐ[Rw] kbar) ≃ X₁} {l₂ : (U₂ →ₐ[Rw] kbar) ≃ X₂}
    {φ₁ : X₁ → X₁} {φ₂ : X₂ → X₂} (h₁ : IsLabelledFactor w U₁ l₁ φ₁)
    (h₂ : IsLabelledFactor w U₂ l₂ φ₂) :
    ∃ l : (U₁ ⊗[Rw] U₂ →ₐ[Rw] kbar) ≃ X₁ × X₂,
      (∀ P, l P = (l₁ (P.comp Algebra.TensorProduct.includeLeft),
        l₂ (P.comp Algebra.TensorProduct.includeRight))) ∧
      IsLabelledFactor w (U₁ ⊗[Rw] U₂) l (Prod.map φ₁ φ₂) := by
  obtain ⟨hf₁, he₁, hF₁⟩ := h₁
  obtain ⟨hf₂, he₂, hF₂⟩ := h₂
  refine ⟨⟨fun P ↦ (l₁ (P.comp Algebra.TensorProduct.includeLeft),
      l₂ (P.comp Algebra.TensorProduct.includeRight)),
    fun x ↦ Algebra.TensorProduct.productMap (l₁.symm x.1) (l₂.symm x.2), fun P ↦ ?_, fun x ↦ ?_⟩,
    fun P ↦ rfl, inferInstance, ?_, fun P Q hPQ ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact Algebra.TensorProduct.ext' fun a b ↦ by
      simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
      Equiv.apply_symm_apply]
  · exact Algebra.Etale.comp Rw U₁ (U₁ ⊗[Rw] U₂)
  · exact Prod.ext (hF₁ _ _ fun a ↦ hPQ (a ⊗ₜ 1)) (hF₂ _ _ fun b ↦ hPQ (1 ⊗ₜ b))

section

open CategoryTheory CommAlgCat

private theorem realizePermutation (k : Type uH) [Field k] [Fintype k] (X : Type)
    [Finite X] (φ : Equiv.Perm X) :
    ∃ (A : Type uH) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Etale k A)
      (_ : Module.Finite k A) (e : X ≃ (A →ₐ[k] AlgebraicClosure k)),
      ∀ x a, e (φ x) a = e x a ^ Fintype.card k := by
  let Ω := AlgebraicClosure k
  let : TopologicalSpace (Equiv.Perm X) := ⊥
  have : DiscreteTopology (Equiv.Perm X) := ⟨rfl⟩
  let χ : Gal(Ω/k) →ₜ* Equiv.Perm X :=
    (TauCeti.zHat.lift φ).comp (TauCeti.FiniteField.galoisGroupEquivZHat k Ω).toContinuousMonoidHom
  let := MulAction.compHom X χ.toMonoidHom
  have hopen (x : X) : IsOpen (MulAction.stabilizer Gal(Ω/k) x : Set Gal(Ω/k)) :=
    (isOpen_discrete {p : Equiv.Perm X | p x = x}).preimage χ.continuous
  obtain ⟨A, hA, hka, he, hf, f, hbij⟩ := TauCeti.exists_mulActionHom_algHom_bijective hopen
  refine ⟨A, hA, hka, he, hf, Equiv.ofBijective f hbij, fun x a ↦ ?_⟩
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k Ω
  have hφ : σ • x = φ x := by
    have h : χ σ = φ := by
      exact (congrArg (TauCeti.zHat.lift φ)
        (TauCeti.FiniteField.galoisGroupEquivZHat_apply_frobenius k Ω)).trans
          (TauCeti.zHat.lift_gen φ)
    exact congrArg (fun p : Equiv.Perm X ↦ p x) h
  rw [← hφ]
  exact AlgHom.congr_fun (map_smul f σ x) a

private theorem liftResidueAlgebra (R : Type uH) [CommRing R] [HenselianLocalRing R]
    (A : Type uH) [CommRing A] [Algebra (IsLocalRing.ResidueField R) A]
    [Module.Finite (IsLocalRing.ResidueField R) A] [Algebra.Etale (IsLocalRing.ResidueField R) A] :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra R U) (_ : Module.Finite R U)
      (_ : Algebra.Etale R U), Nonempty ((IsLocalRing.ResidueField R ⊗[R] U) ≃ₐ[IsLocalRing.ResidueField R] A) := by
  let k := IsLocalRing.ResidueField R
  let G := FiniteEtale.baseChange.{uH, uH, uH} R k
  let B := FiniteEtale.of k A
  let C := G.objPreimage B
  exact ⟨C.obj, inferInstance, inferInstance, C.property.1, C.property.2,
    ⟨CommAlgCat.algEquivOfIso ((finiteEtale k).ι.mapIso (G.objObjPreimageIso B))⟩⟩

private theorem residueCard :
    Nat.card (IsLocalRing.ResidueField Rw) = w.asIdeal.absNorm := by
  rw [Ideal.absNorm_of_ne_bot w.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := H)).toEquiv).symm

private theorem realizeLabels {X : Type*} [Finite X] (φ : Equiv.Perm X) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (l : (U →ₐ[Rw] kbar) ≃ X),
      IsLabelledFactor w U l φ := by
  let k := IsLocalRing.ResidueField Rw
  let : Fintype k := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let d := Fintype.equivFin X
  obtain ⟨A, hA, hka, he, hf, e, hφ⟩ :=
    realizePermutation k _ (d.symm.trans (φ.trans d))
  obtain ⟨U, hU, hru, hfin, het, ⟨i⟩⟩ := liftResidueAlgebra Rw A
  let j := i.symm.arrowCongr (AlgEquiv.refl : kbar ≃ₐ[k] kbar)
  let l := ((d.trans e).trans j).trans (AlgHom.liftEquiv Rw k U kbar).symm
  have hpow (x : X) (b : U) : l (φ x) b = l x b ^ w.asIdeal.absNorm := by
    have h := hφ (d x) (i (1 ⊗ₜ[Rw] b))
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
    rw [← residueCard w, Nat.card_eq_fintype_card (α := k)]
    simp only [l, j, Equiv.trans_apply, AlgHom.liftEquiv_symm_apply, AlgEquiv.arrowCongr_apply,
      AlgHom.comp_apply, AlgEquiv.symm_symm]
    exact h
  refine ⟨U, hU, hru, l.symm, hfin, het, fun P Q h ↦ ?_⟩
  apply l.injective
  rw [Equiv.apply_symm_apply]
  exact AlgHom.ext fun b ↦ by rw [h, hpow, Equiv.apply_symm_apply]

end

section

private theorem equivariant_of_generator {G X Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] [MulAction G Y]
    (hx : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (hy : ∀ y : Y, IsOpen (MulAction.stabilizer G y : Set G))
    (σ : G) (hd : (Subgroup.zpowers σ).topologicalClosure = ⊤)
    (f : X → Y) (hf : ∀ x, f (σ • x) = σ • f x) :
    ∀ τ : G, ∀ x, f (τ • x) = τ • f x := by
  let D : Subgroup G :=
    { carrier := {g | ∀ x, f (g • x) = g • f x}
      one_mem' := fun x ↦ by rw [one_smul, one_smul]
      mul_mem' := fun {g h} hg hh x ↦ by rw [mul_smul, hg, hh, mul_smul]
      inv_mem' := fun {g} hg x ↦ by rw [eq_inv_smul_iff, ← hg, smul_inv_smul] }
  let _ : TopologicalSpace X := ⊥
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have : DiscreteTopology Y := ⟨rfl⟩
  have : ContinuousSMul G X := continuousSMul_iff_stabilizer_isOpen.mpr hx
  have : ContinuousSMul G Y := continuousSMul_iff_stabilizer_isOpen.mpr hy
  have hc : IsClosed (D : Set G) := by
    suffices IsClosed {g : G | ∀ x, f (g • x) = g • f x} from this
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((continuous_of_discreteTopology (f := f)).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)
  have h : (Subgroup.zpowers σ).topologicalClosure ≤ D :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hf) hc
  rw [hd] at h
  exact fun τ ↦ h (Subgroup.mem_top τ)

private theorem specialPoint_ext {R A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B] {f g : A →ₐ[R] B}
    (h : ∀ P : B →ₐ[R] AlgebraicClosure (IsLocalRing.ResidueField R), P.comp f = P.comp g) :
    f = g := by
  let k := IsLocalRing.ResidueField R
  let Ω := AlgebraicClosure k
  refine TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R A _
    ((map_maximalIdeal_le_jacobson R B).trans_eq Ideal.jacobson_bot) (AlgHom.ext fun a ↦ ?_)
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal R)).injective
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  apply Algebra.Etale.pi_id_injective k Ω (k ⊗[R] B)
  exact funext fun P ↦ AlgHom.congr_fun (h ((AlgHom.liftEquiv R k B Ω).symm P)) a

open CategoryTheory CommAlgCat in
private theorem specialPoint_lift {R A B : Type uH} [CommRing R] [HenselianLocalRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : (B →ₐ[R] AlgebraicClosure (IsLocalRing.ResidueField R)) →
      (A →ₐ[R] AlgebraicClosure (IsLocalRing.ResidueField R)))
    (q : ℕ) (hq : Nat.card (IsLocalRing.ResidueField R) = q)
    [Finite (IsLocalRing.ResidueField R)]
    (hf : ∀ P Q, (∀ b, Q b = P b ^ q) → ∀ a, f Q a = f P a ^ q) :
    ∃ u : A →ₐ[R] B, ∀ P, P.comp u = f P := by
  let k := IsLocalRing.ResidueField R
  let Ω := AlgebraicClosure k
  let _ : Fintype k := Fintype.ofFinite _
  let lA := AlgHom.liftEquiv R k A Ω
  let lB := AlgHom.liftEquiv R k B Ω
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k Ω
  let d := fun P ↦ lA (f (lB.symm P))
  have he : ∀ P, d (σ • P) = σ • d P := by
    subst q
    rw [Nat.card_eq_fintype_card (α := k)] at hf
    intro P
    apply lA.symm.injective
    dsimp only [d]
    rw [Equiv.symm_apply_apply]
    refine AlgHom.ext fun a ↦ (hf (lB.symm P) (lB.symm (σ • P)) (fun _ ↦ rfl) a).trans ?_
    exact congrArg (fun x ↦ x ^ Fintype.card k)
      (AlgHom.congr_fun (lA.symm_apply_apply (f (lB.symm P))).symm a)
  let u : ((k ⊗[R] B) →ₐ[k] Ω) →[Gal(Ω/k)] ((k ⊗[R] A) →ₐ[k] Ω) :=
    ⟨d, equivariant_of_generator AlgHom.stabilizer_isOpen AlgHom.stabilizer_isOpen σ
      (TauCeti.FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic k Ω) d he⟩
  let g := (Algebra.Etale.algHomEquivMulActionHom Ω).symm u
  let G := FiniteEtale.baseChange.{uH, uH, uH} R k
  obtain ⟨m, hm⟩ := G.map_surjective (X := FiniteEtale.of R A) (Y := FiniteEtale.of R B)
    (FiniteEtale.ofHom g)
  refine ⟨m.hom.hom, fun P ↦ AlgHom.ext fun a ↦ ?_⟩
  have hm' : Algebra.TensorProduct.map (AlgHom.id k k) m.hom.hom = g :=
    congrArg (fun j ↦ j.hom.hom) hm
  have h : lB P (g (1 ⊗ₜ[R] a)) = d (lB P) (1 ⊗ₜ[R] a) :=
    Algebra.Etale.apply_algHomEquivMulActionHom_symm_apply u (lB P) (1 ⊗ₜ[R] a)
  rw [← hm'] at h
  simpa only [d, lA, lB, Equiv.symm_apply_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.liftEquiv_tmul, one_smul, AlgHom.comp_apply] using h

end

section

private theorem liftLabelMap {A B : Type uH} [CommRing A] [Algebra Rw A] [CommRing B] [Algebra Rw B]
    {X Y : Type*} {l : (A →ₐ[Rw] kbar) ≃ X} {r : (B →ₐ[Rw] kbar) ≃ Y}
    {φ : X → X} {ψ : Y → Y} (ha : IsLabelledFactor w A l φ) (hb : IsLabelledFactor w B r ψ)
    (f : Y → X) (hf : ∀ y, f (ψ y) = φ (f y)) :
    ∃ u : A →ₐ[Rw] B, ∀ P, l (P.comp u) = f (r P) := by
  obtain ⟨hfa, hea, hφ⟩ := ha
  obtain ⟨hfb, heb, hψ⟩ := hb
  let d := fun P ↦ l.symm (f (r P))
  suffices ∃ u : A →ₐ[Rw] B, ∀ P, P.comp u = d P by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, fun P ↦ by rw [hu]; exact l.apply_symm_apply _⟩
  refine specialPoint_lift d _ (residueCard w) ?_
  intro P Q h
  let k := IsLocalRing.ResidueField Rw
  let _ : Fintype k := Fintype.ofFinite _
  let σ := (FiniteField.frobeniusAlgHom k kbar).restrictScalars Rw
  have hσ (a : A) : (σ.comp (d P)) a = d P a ^ w.asIdeal.absNorm := by
    rw [← residueCard w, Nat.card_eq_fintype_card (α := k)]
    rfl
  have he : d Q = σ.comp (d P) := by
    apply l.injective
    rw [hφ _ _ hσ]
    simp only [d, Equiv.apply_symm_apply, hψ P Q h, hf]
  rw [he]
  exact hσ

end

variable {g : Ground F H} (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 F))

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. The prescription y ↦ (ξ mod J) y of (III.2.6.1.4) gives the
unramified factor Y_{J,w}: a finite étale 𝒪_L-scheme with geometric additive group A/J,
together with its addition (a comultiplication Δ) and its A-scalar action. For J = (1) this
is the one-element group. -/
theorem exists_complementaryFactor (hw : w.asIdeal.LiesOver v.asIdeal) (J : (Ideal (𝓞 F))⁰)
    (hJ : ¬ v.asIdeal ∣ J.val) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ (𝓞 F ⧸ J.val)),
      IsLabelledFactor w U label (fun y ↦ Ideal.Quotient.mk J.val ξ * y) ∧
      (∃ Δ : U →ₐ[Rw] U ⊗[Rw] U, ∀ P Q : U →ₐ[Rw] kbar,
        label ((Algebra.TensorProduct.productMap P Q).comp Δ) = label P + label Q) ∧
      ∀ a : 𝓞 F, ∃ μ : U →ₐ[Rw] U, ∀ P : U →ₐ[Rw] kbar,
        label (P.comp μ) = Ideal.Quotient.mk J.val a * label P := by
  have : Finite (𝓞 F ⧸ J.val) := Ring.HasFiniteQuotients.finiteQuotient
    (by rw [Ne, ← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero J.property)
  have hu := (normParameter_residue_signs c v J hJ ∅ ξ hξ 1).1
  obtain ⟨U, hU, hA, l, hl⟩ := realizeLabels w hu.unit.mulLeft
  have h : IsLabelledFactor w U l (fun y ↦ Ideal.Quotient.mk J.val ξ * y) := hl
  refine ⟨U, hU, hA, l, h, ?_, fun a ↦ ?_⟩
  · obtain ⟨r, hr, ht⟩ := IsLabelledFactor.tensor w h h
    obtain ⟨Δ, hΔ⟩ := liftLabelMap w h ht (fun y ↦ y.1 + y.2) (fun y ↦ (mul_add _ _ _).symm)
    refine ⟨Δ, fun P Q ↦ ?_⟩
    rw [hΔ, hr, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
  · exact liftLabelMap w h h (fun y ↦ Ideal.Quotient.mk J.val a * y)
      (fun y ↦ mul_left_comm _ _ _)

variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

section

private theorem liftLabelAction {U : Type uH} [CommRing U] [Algebra Rw U]
    {X G : Type*} [CommGroup G] {l : (U →ₐ[Rw] kbar) ≃ X} {φ : X → X}
    (h : IsLabelledFactor w U l φ) (f : G → X → X)
    (hf : ∀ g x, f g (φ x) = φ (f g x)) (h1 : ∀ x, f 1 x = x)
    (hm : ∀ g g' x, f (g * g') x = f g (f g' x)) :
    ∃ β : G →* (U ≃ₐ[Rw] U), ∀ g (P : U →ₐ[Rw] kbar),
      l (P.comp (β g).toAlgHom) = f g (l P) := by
  choose u hu using fun g ↦ liftLabelMap w h h (f g) (hf g)
  have := h.1
  have := h.2.1
  have hone : u 1 = AlgHom.id Rw U := by
    refine specialPoint_ext fun P ↦ l.injective ?_
    rw [hu, h1, AlgHom.comp_id]
  have hmul (g g' : G) : u (g * g') = (u g).comp (u g') := by
    refine specialPoint_ext fun P ↦ l.injective ?_
    rw [← AlgHom.comp_assoc, hu, hu, hu, mul_comm, hm]
  let e := fun g ↦ AlgEquiv.ofAlgHom (u g) (u g⁻¹)
    (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone])
  exact ⟨⟨⟨e, AlgEquiv.ext (AlgHom.congr_fun hone)⟩,
    fun g g' ↦ AlgEquiv.ext (AlgHom.congr_fun (hmul g g'))⟩, hu⟩

end

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. The prescription s ↦ δ s of (III.2.6.1.4) gives the sign torsor
D_{w,S}: a finite étale 𝒪_L-scheme with geometric set Σ_S on which the constant group Σ_S acts
simply transitively. Stated for every δ ∈ Σ_S, in particular δ_v = sgn_S(ξ_v). -/
theorem exists_signTorsor (δ : Signs) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ Signs),
      IsLabelledFactor w U label (fun t ↦ δ * t) ∧
      ∃ β : Signs →* (U ≃ₐ[Rw] U), ∀ (t : Signs) (P : U →ₐ[Rw] kbar),
        label (P.comp (β t).toAlgHom) = t * label P := by
  obtain ⟨U, hU, hA, l, hl⟩ := realizeLabels w (Equiv.mulLeft δ)
  have h : IsLabelledFactor w U l (fun t ↦ δ * t) := hl
  exact ⟨U, hU, hA, l, h, liftLabelAction w h (fun g x : Signs ↦ g * x)
    (fun _ _ ↦ mul_left_comm _ _ _) one_mul mul_assoc⟩

section

private theorem labelledEquiv {A B : Type uH} [CommRing A] [Algebra Rw A] [CommRing B] [Algebra Rw B]
    {X Y : Type*} {l : (A →ₐ[Rw] kbar) ≃ X} {r : (B →ₐ[Rw] kbar) ≃ Y}
    {φ : X → X} {ψ : Y → Y} (ha : IsLabelledFactor w A l φ) (hb : IsLabelledFactor w B r ψ)
    (e : Y ≃ X) (he : ∀ y, e (ψ y) = φ (e y)) : Nonempty (A ≃ₐ[Rw] B) := by
  obtain ⟨f, hf⟩ := liftLabelMap w ha hb e he
  obtain ⟨g, hg⟩ := liftLabelMap w hb ha e.symm fun x ↦ by
    apply e.injective
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have := ha.1
  have := ha.2.1
  have := hb.1
  have := hb.2.1
  refine ⟨AlgEquiv.ofAlgHom f g (specialPoint_ext fun P ↦ r.injective ?_)
    (specialPoint_ext fun P ↦ l.injective ?_)⟩
  · rw [← AlgHom.comp_assoc, hg, hf, Equiv.symm_apply_apply, AlgHom.comp_id]
  · rw [← AlgHom.comp_assoc, hf, hg, Equiv.apply_symm_apply, AlgHom.comp_id]

private theorem labelledPi {A : Type uH} [CommRing A] [Algebra Rw A]
    {X : Type*} {l : (A →ₐ[Rw] kbar) ≃ X} {φ : X → X} (h : IsLabelledFactor w A l φ)
    (ι : Type) [Finite ι] :
    ∃ r : ((ι → A) →ₐ[Rw] kbar) ≃ ι × X, IsLabelledFactor w (ι → A) r (Prod.map id φ) := by
  obtain ⟨hf, he, hφ⟩ := h
  let e := (AlgHom.sigmaEquivPi (R := Rw) (fun _ : ι ↦ A) kbar).symm.trans
    ((Equiv.sigmaEquivProd ι (A →ₐ[Rw] kbar)).trans (Equiv.prodCongr (Equiv.refl ι) l))
  have heval (i : ι) (P : A →ₐ[Rw] kbar) :
      e (P.comp (Pi.evalAlgHom Rw (fun _ : ι ↦ A) i)) = (i, l P) := by
    rw [← AlgHom.sigmaEquivPi_apply (fun _ : ι ↦ A) kbar i P]
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨e, inferInstance, inferInstance, fun P Q hPQ ↦ ?_⟩
  obtain ⟨i, p, rfl⟩ := P.exists_eq_comp_piEvalAlgHom
  let k := IsLocalRing.ResidueField Rw
  let _ : Fintype k := Fintype.ofFinite _
  let q := ((FiniteField.frobeniusAlgHom k kbar).restrictScalars Rw).comp p
  have hq (a : A) : q a = p a ^ w.asIdeal.absNorm := by
    rw [← residueCard w, Nat.card_eq_fintype_card (α := k)]
    rfl
  have hQ : Q = q.comp (Pi.evalAlgHom Rw (fun _ : ι ↦ A) i) :=
    AlgHom.ext fun a ↦ (hPQ a).trans (hq (a i)).symm
  rw [hQ, heval, heval, hφ _ _ hq]
  rfl

end

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. If δ_v = 1 the sign torsor splits over 𝒪_L: its algebra is the
product of |Σ_S| copies of 𝒪_L. -/
theorem signTorsor_split (U : Type uH) [CommRing U] [Algebra Rw U] (label : (U →ₐ[Rw] kbar) ≃ Signs)
    (h : IsLabelledFactor w U label (fun t ↦ (1 : Signs) * t)) :
    Nonempty (U ≃ₐ[Rw] (Signs → Rw)) := by
  let l : (Rw →ₐ[Rw] kbar) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ Algebra.ofId Rw kbar, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have hl : IsLabelledFactor w Rw l id :=
    ⟨inferInstance, inferInstance, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let _ : Fintype Signs := Fintype.ofFinite _
  let d := Fintype.equivFin Signs
  obtain ⟨r, hr⟩ := labelledPi w hl (Fin (Fintype.card Signs))
  obtain ⟨e⟩ := labelledEquiv w h hr ((Equiv.prodUnique _ _).trans d.symm)
    (fun y ↦ (one_mul _).symm)
  exact ⟨e.trans (AlgEquiv.piCongrLeft Rw (fun _ : Signs ↦ Rw) d.symm)⟩

section

private theorem specialPoint_of_nonunit {R A : Type*} [CommRing R] [IsLocalRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (a : A) (ha : ¬ IsUnit a) :
    ∃ P : A →ₐ[R] AlgebraicClosure (IsLocalRing.ResidueField R), P a = 0 := by
  let k := IsLocalRing.ResidueField R
  let J := (IsLocalRing.maximalIdeal R).map (algebraMap R A)
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    (RingHom.isLocalHom_iff_ker_le_jacobson Ideal.Quotient.mk_surjective).mpr
      (fun x hx ↦ ((map_maximalIdeal_le_jacobson R A).trans_eq Ideal.jacobson_bot)
        (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A (IsLocalRing.maximalIdeal R)
  have h : ¬ IsUnit ((1 : k) ⊗ₜ[R] a) := by
    intro hu
    apply ha
    apply isUnit_of_map_unit (Ideal.Quotient.mk J)
    have he : e (Ideal.Quotient.mk J a) = (1 : k) ⊗ₜ[R] a :=
      Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk _ _ _
    rw [← he] at hu
    exact isUnit_of_map_unit e _ hu
  obtain ⟨P, hP⟩ := TauCeti.exists_algHom_apply_eq_of_sub_mem_nonunits
    (k := k) (AlgebraicClosure k) (fun _ _ ↦ inferInstance)
    (x := (1 : k) ⊗ₜ[R] a) (y := 0) (by rw [sub_zero]; exact h)
  exact ⟨(AlgHom.liftEquiv R k A _).symm P, hP.trans (map_zero P)⟩

private theorem twoPoint_local {A : Type uH} [CommRing A] [Algebra Rw A] {X : Type*}
    {l : (A →ₐ[Rw] kbar) ≃ X} {φ : X → X} (h : IsLabelledFactor w A l φ)
    (hc : Nat.card X = 2) (hne : ∀ x, φ x ≠ x) : IsLocalRing A := by
  have := h.1
  obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.mp hc
  have hall (z : X) : z = x ∨ z = y := by
    have hz : z ∈ ({x, y} : Set X) := hxy.symm ▸ Set.mem_univ z
    exact hz
  have : Nontrivial A := (l.symm x).domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_contra! ha
  obtain ⟨P, hp⟩ := specialPoint_of_nonunit (R := Rw) a ha.1
  obtain ⟨Q, hq⟩ := specialPoint_of_nonunit (R := Rw) (1 - a) ha.2
  rw [map_sub, map_one, sub_eq_zero] at hq
  have hne' : l P ≠ l Q := by
    intro he
    rw [l.injective he, ← hq] at hp
    exact one_ne_zero hp
  let k := IsLocalRing.ResidueField Rw
  let _ : Fintype k := Fintype.ofFinite _
  let P' := ((FiniteField.frobeniusAlgHom k kbar).restrictScalars Rw).comp P
  have hP' (b : A) : P' b = P b ^ w.asIdeal.absNorm := by
    rw [← residueCard w, Nat.card_eq_fintype_card (α := k)]
    rfl
  have he : P' = Q := by
    apply l.injective
    rw [h.2.2 P P' hP']
    have := hne (l P)
    rcases hall (l P) with h₁ | h₁ <;> rcases hall (l Q) with h₂ | h₂ <;>
      rcases hall (φ (l P)) with h₃ | h₃ <;> grind
  have ha' := hP' a
  rw [he, ← hq, hp, zero_pow ((Ideal.absNorm_ne_zero_iff w.asIdeal).mpr inferInstance)] at ha'
  exact one_ne_zero ha'

private theorem pairCosets {G : Type*} [CommGroup G] [Finite G] (δ : G)
    (hc : Nat.card (Subgroup.zpowers δ) = 2) :
    ∃ e : Fin (Nat.card G / 2) × Subgroup.zpowers δ ≃ G,
      ∀ y, e (y.1, (⟨δ, Subgroup.mem_zpowers δ⟩ : Subgroup.zpowers δ) * y.2) = δ * e y := by
  let D := Subgroup.zpowers δ
  have hcard : Nat.card (G ⧸ D) * Nat.card D = Nat.card G := D.index_mul_card
  have hn : Nat.card (G ⧸ D) = Nat.card G / 2 := by
    rw [← hcard, hc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  let d := (Finite.equivFinOfCardEq hn).symm
  let f := fun p : Fin (Nat.card G / 2) × D ↦ (d p.1).out * p.2.val
  have hf (p : Fin (Nat.card G / 2) × D) : (QuotientGroup.mk (f p) : G ⧸ D) = d p.1 :=
    (QuotientGroup.mk_mul_of_mem _ p.2.property).trans (Quotient.out_eq' _)
  have hinj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := d.injective ((hf (i, x)).symm.trans
      ((congrArg QuotientGroup.mk h).trans (hf (j, y))))
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have hb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Nat.card_prod, Nat.card_congr d]; exact hcard⟩
  exact ⟨Equiv.ofBijective f hb, fun y ↦ mul_left_comm (d y.1).out δ y.2.val⟩

end

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. If δ_v ≠ 1 the sign torsor has |Σ_S|/2 components, each the
spectrum of the ring of integers R' of the unramified quadratic extension of L (a local
domain, finite free of rank two and étale over 𝒪_L). This includes residue characteristic
two. -/
theorem signTorsor_nonsplit (δ : Signs) (hδ : δ ≠ 1) (U : Type uH) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ Signs) (h : IsLabelledFactor w U label (fun t ↦ δ * t)) :
    ∃ (R' : Type uH) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra Rw R'),
      IsLocalRing R' ∧ Module.Free Rw R' ∧ Module.finrank Rw R' = 2 ∧ Algebra.Etale Rw R' ∧
        Nonempty (U ≃ₐ[Rw] (Fin (Nat.card Signs / 2) → R')) := by
  let D := Subgroup.zpowers δ
  let d : D := ⟨δ, Subgroup.mem_zpowers δ⟩
  have hc : Nat.card D = 2 := by
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ hδ
    funext τ
    exact (by decide : ∀ x : SignTypeˣ, x ^ 2 = 1) (δ τ)
  obtain ⟨A, hA, hR, l, hl⟩ := realizeLabels w (Equiv.mulLeft d)
  have hD : IsLabelledFactor w A l (fun t ↦ d * t) := hl
  have := hl.1
  have := hl.2.1
  have : IsLocalRing A := twoPoint_local w hD hc (fun x he ↦
    hδ (congrArg Subtype.val (mul_right_cancel (he.trans (one_mul x).symm))))
  have : Module.Free Rw A := Module.free_of_flat_of_isLocalRing
  refine ⟨A, hA, TauCeti.Algebra.Etale.isDomain_of_connectedSpace Rw A, hR,
    inferInstance, inferInstance, ?_, hl.2.1, ?_⟩
  · have hcard := TauCeti.Algebra.Etale.card_algHom_eq_rankAtStalk (R := Rw) (S := A) kbar
    rw [Module.rankAtStalk_eq_finrank_of_free] at hcard
    exact hcard.symm.trans ((Nat.card_congr l).trans hc)
  · obtain ⟨r, hr⟩ := labelledPi w hD (Fin (Nat.card Signs / 2))
    obtain ⟨e, he⟩ := pairCosets δ hc
    exact labelledEquiv w h hr e he

end UnramifiedFactors

section LocalScheme

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.5), p. 273. The local signed division scheme
Z_{I,S,w} = G_w[𝔭^m] ×_{𝒪_L} Y_{J,w} ×_{𝒪_L} D_{w,S} with I = 𝔭^m J, as Spec(D ⊗ U) where
Spec U = Y_{J,w} ×_{𝒪_L} D_{w,S}: U is finite étale with geometric labels (A/J) × Σ_S and
arithmetic residue Frobenius (y, s) ↦ (ξ y, δ_v s), δ_v = sgn_S(ξ) (8.1.4); β is the unit
action (y, s) ↦ (ē y, sgn_S(e) s) on the labels; and α is the action
e(P, y, s) = ([e]P, ē y, sgn_S(e) s) on Z, by the formal scalar [e] on the division factor.
These are the data of Theorem 4.3(2) (`IsCompletedOrbitOrder`). -/
@[expose] def IsLocalSignedScheme (U : Type*) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)) (β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U))
    (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))) : Prop :=
  Module.Finite Rw U ∧ Algebra.Etale Rw U ∧
  (∀ (P Q : U →ₐ[Rw] kbar), (∀ b, Q b = P b ^ w.asIdeal.absNorm) →
    ∀ (ξ : 𝓞 F) (_ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
      (z : Fˣ), (z : F) = ξ →
      label Q = (Ideal.Quotient.mk J.val ξ * (label P).1, modulusSigns S z * (label P).2)) ∧
  (∀ e (P : U →ₐ[Rw] kbar), label (P.comp (β e).toAlgHom) =
    ((signedUnitHom J S e).1.val * (label P).1, (signedUnitHom J S e).2 * (label P).2)) ∧
  ∀ (e : (𝓞 F)ˣ) (f : PowerSeries Rw) (b : U),
    let scalar := (M.action.act (e : 𝓞 F)).toPowerSeries.map (algebraMap (𝓞 H) Rw)
    let proj := Ideal.Quotient.mk (M.divisionIdeal s m)
    α e (proj f ⊗ₜ[Rw] b) = proj (f.subst scalar) ⊗ₜ[Rw] β e b

section

private theorem divisionUnitAction :
    ∃ γ : (𝓞 F)ˣ →* (D ≃ₐ[Rw] D), ∀ (e : (𝓞 F)ˣ) (f : PowerSeries Rw),
      γ e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (f.subst
        ((M.action.act (e : 𝓞 F)).toPowerSeries.map (algebraMap (𝓞 H) Rw))) := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  let a := fun e : (𝓞 F)ˣ ↦ algebraMap (𝓞 F) (v.adicCompletionIntegers F) (e : 𝓞 F)
  have hle (e : (𝓞 F)ˣ) : M.divisionIdeal s m ≤ (M.divisionIdeal s m).comap
      (PowerSeries.substAlgHom (ρ.act (a e)).hasSubst) := by
    rw [hspan π hπ, Ideal.span_le]
    rintro x (rfl : x = _)
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton,
      PowerSeries.coe_substAlgHom, ← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  let u : (𝓞 F)ˣ → D →ₐ[Rw] D := fun e ↦ Ideal.quotientMapₐ (M.divisionIdeal s m)
    (PowerSeries.substAlgHom (ρ.act (a e)).hasSubst) (hle e)
  have hone : u 1 = AlgHom.id Rw D := by
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [u, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      PowerSeries.coe_substAlgHom, a, Units.val_one,
      map_one, ρ.act_one, TauCeti.FormalGroupHom.id_toPowerSeries, PowerSeries.X_subst, AlgHom.id_apply]
  have hmul (e d : (𝓞 F)ˣ) : u (e * d) = (u e).comp (u d) := by
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [u, AlgHom.comp_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      PowerSeries.coe_substAlgHom]
    rw [PowerSeries.subst_comp_subst_apply (ρ.act (a d)).hasSubst (ρ.act (a e)).hasSubst,
      ← ρ.act_mul_toPowerSeries, mul_comm e d]
    simp only [a, Units.val_mul, map_mul]
  let γ := fun e ↦ AlgEquiv.ofAlgHom (u e) (u e⁻¹)
    (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone])
  refine ⟨⟨⟨γ, AlgEquiv.ext (AlgHom.congr_fun hone)⟩,
    fun e d ↦ AlgEquiv.ext (AlgHom.congr_fun (hmul e d))⟩, fun e f ↦ ?_⟩
  have hh : u e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _
      (f.subst (ρ.act (a e)).toPowerSeries) := by
    simp only [u, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, PowerSeries.coe_substAlgHom]
  rw [← hρ]
  exact hh

private theorem tensorUnitAction {R A B G : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Group G] (γ : G →* (A ≃ₐ[R] A)) (β : G →* (B ≃ₐ[R] B)) :
    ∃ α : G →* ((A ⊗[R] B) ≃ₐ[R] (A ⊗[R] B)),
      ∀ e a b, α e (a ⊗ₜ[R] b) = γ e a ⊗ₜ[R] β e b := by
  let u := fun e ↦ Algebra.TensorProduct.map (γ e).toAlgHom (β e).toAlgHom
  have hone : u 1 = AlgHom.id R (A ⊗[R] B) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [u, map_one, Algebra.TensorProduct.map_tmul]
    rfl
  have hmul (e d : G) : u (e * d) = (u e).comp (u d) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [u, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply]
    rfl
  let α := fun e ↦ AlgEquiv.ofAlgHom (u e) (u e⁻¹)
    (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone])
  exact ⟨⟨⟨α, AlgEquiv.ext (AlgHom.congr_fun hone)⟩,
    fun e d ↦ AlgEquiv.ext (AlgHom.congr_fun (hmul e d))⟩,
    fun e a b ↦ Algebra.TensorProduct.map_tmul (γ e).toAlgHom (β e).toAlgHom a b⟩

end

/-- Paper: Complete Definition III.2.6.1.3, p. 273. The local signed division scheme exists:
the product of the factors of Lemma 8.4 with the division algebra, with its unit action. -/
theorem exists_isLocalSignedScheme (hJ : ¬ v.asIdeal ∣ J.val) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U)
      (label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)) (β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U))
      (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))),
      IsLocalSignedScheme M s m J S U label β α := by
  obtain ⟨ξ, hξ, hspan⟩ := normParameter_descends c v
  have hn : ξ ≠ 0 := fun h ↦ (pow_ne_zero _ (nonZeroDivisors.ne_zero (primeIdeal v).property))
    (hspan.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  let z := Units.mk0 (ξ : F) (by exact_mod_cast hn)
  obtain ⟨A, hA, hR, l, hl, -⟩ := exists_complementaryFactor w c v s.liesOver J hJ ξ hξ
  obtain ⟨B, hB, hB', r, hr, -⟩ := exists_signTorsor w S (modulusSigns S z)
  obtain ⟨t, -, ht⟩ := IsLabelledFactor.tensor w hl hr
  obtain ⟨β, hβ⟩ := liftLabelAction w ht
    (fun e y ↦ ((signedUnitHom J S e).1.val * y.1, (signedUnitHom J S e).2 * y.2))
    (fun _ _ ↦ Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _))
    (by intro y; rw [map_one]; exact Prod.ext (one_mul _) (one_mul _))
    (by intro e d y; rw [map_mul]; exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  obtain ⟨γ, hγ⟩ := divisionUnitAction M s m
  obtain ⟨α, hα⟩ := tensorUnitAction γ β
  refine ⟨_, _, _, t, β, α, ht.1, ht.2.1, ?_, hβ, fun e f b ↦ ?_⟩
  · intro P Q hPQ η hη y hy
    have he := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hη.trans hξ.symm)
    subst η
    rw [show y = z from Units.ext hy]
    exact ht.2.2 P Q hPQ
  · dsimp only
    rw [hα, hγ]

section

private theorem divisionAlg_ext (γ : D ≃ₐ[Rw] D)
    (h : γ (Ideal.Quotient.mk _ PowerSeries.X) = Ideal.Quotient.mk _ PowerSeries.X) :
    γ = 1 := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue Rw) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, U, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  let e : (Polynomial Rw ⧸ Ideal.span {W}) ≃ₐ[Rw] D := hW.algEquivQuotient
  let f := e.toAlgHom.comp (Ideal.Quotient.mkₐ Rw (Ideal.span {W}))
  have he : f Polynomial.X = Ideal.Quotient.mk _ PowerSeries.X := by
    suffices hW.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span {M.divisionSeries s m}) PowerSeries.X from this
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
      Ideal.quotientEquivAlgOfEq_mk]
  have hf : γ.toAlgHom.comp f = f := Polynomial.algHom_ext (by rw [AlgHom.comp_apply, he]; exact h)
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact AlgHom.congr_fun hf p

private theorem divisionUnit_trivial (e : (𝓞 F)ˣ)
    (he : (e : 𝓞 F) - 1 ∈ v.asIdeal ^ (m : ℕ)) (f : PowerSeries Rw) :
    Ideal.Quotient.mk (M.divisionIdeal s m) (f.subst
      ((M.action.act (e : 𝓞 F)).toPowerSeries.map (algebraMap (𝓞 H) Rw))) =
      Ideal.Quotient.mk _ f := by
  obtain ⟨γ, hγ⟩ := divisionUnitAction M s m
  rw [← hγ]
  suffices γ e = 1 by rw [this]; rfl
  apply divisionAlg_ext
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  let a := algebraMap (𝓞 F) (v.adicCompletionIntegers F) (e : 𝓞 F)
  have hd : π ^ (m : ℕ) ∣ a - 1 := by
    rw [← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers
      (K := F) (v := v) (m : ℕ)] at he
    have hh : algebraMap (𝓞 F) (v.adicCompletionIntegers F) ((e : 𝓞 F) - 1) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ (m : ℕ) := he
    rw [map_sub, map_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh
    exact hh
  obtain ⟨u, -, hu⟩ := ρ.exists_act_sub_act_eq_mul a 1
  rw [ρ.act_one, TauCeti.FormalGroupHom.id_toPowerSeries] at hu
  rw [hγ, ← hρ, PowerSeries.subst_X (ρ.act a).hasSubst, Ideal.Quotient.eq, hspan π hπ,
    Ideal.mem_span_singleton, hu]
  exact dvd_mul_of_dvd_left (ρ.act_dvd_act_of_dvd hd) _

end

/-- Paper: Complete Definition III.2.6.1.3, p. 273. The action in (III.2.6.1.5) factors through the diagonal unit
image E_{I,S}: a unit e with e ≡ 1 mod I and sgn_S(e) = 1 acts trivially on Z_{I,S,w}. -/
theorem IsLocalSignedScheme.unitAction_eq_one {U : Type*} [CommRing U] [Algebra Rw U]
    {label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))}
    (h : IsLocalSignedScheme M s m J S U label β α) (I : (Ideal (𝓞 F))⁰)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (e : (𝓞 F)ˣ) (he : signedUnitHom I S e = 1) :
    α e = 1 := by
  have heI : (e : 𝓞 F) - 1 ∈ I.val := by
    apply Ideal.Quotient.eq.mp
    rw [map_one]
    exact congrArg (fun p : (𝓞 F ⧸ I.val)ˣ × Signs ↦ p.1.val) he
  rw [hI] at heI
  have heI : (e : 𝓞 F) - 1 ∈ v.asIdeal ^ (m : ℕ) * J.val := heI
  have heJ : (signedUnitHom J S e).1.val = 1 := by
    have hh : Ideal.Quotient.mk J.val (e : 𝓞 F) = Ideal.Quotient.mk J.val 1 :=
      Ideal.Quotient.eq.mpr (Ideal.mul_le_right heI)
    rw [map_one] at hh
    exact hh
  have heS : (signedUnitHom J S e).2 = 1 := by
    rw [signedUnitHom_snd, ← signedUnitHom_snd I S, he]
    rfl
  have := h.1
  have := h.2.1
  have hβ : (β e).toAlgHom = AlgHom.id Rw U := by
    refine specialPoint_ext fun P ↦ label.injective ?_
    rw [h.2.2.2.1, heJ, heS, one_mul, one_mul, AlgHom.comp_id]
  have ha : (α e).toAlgHom = AlgHom.id Rw (D ⊗[Rw] U) := by
    apply Algebra.TensorProduct.ext'
    intro d b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hb : β e b = b := AlgHom.congr_fun hβ b
    have hh := h.2.2.2.2 e f b
    dsimp only at hh
    rw [divisionUnit_trivial M s m e (Ideal.mul_le_left heI), hb] at hh
    exact hh
  exact AlgEquiv.ext (AlgHom.congr_fun ha)

end LocalScheme

section Witnesses

variable {H : Type uH} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)

/-- Paper: Complete Definition III.2.6.1.3 and Lemma III.2.6.1.4, p. 273. Non-vacuity of `IsLabelledFactor`, jointly
with a non-trivial Frobenius: 𝒪_L itself is the one-point factor, and the translation s ↦ −s
on SignType^× (δ_v ≠ 1 with one real place) has a labelled factor (the ring of integers of
the unramified quadratic extension). -/
theorem labelledFactor_witness :
    (∃ label : (Rw →ₐ[Rw] kbar) ≃ Unit, IsLabelledFactor w Rw label id) ∧
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ SignTypeˣ),
      IsLabelledFactor w U label (fun t ↦ -1 * t) := by
  constructor
  · let l : (Rw →ₐ[Rw] kbar) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ Algebra.ofId Rw kbar, fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨l, inferInstance, inferInstance, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · let T : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
    let τ : T := ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
    let e : (T → SignTypeˣ) ≃ SignTypeˣ :=
      ⟨fun f ↦ f τ, fun a _ ↦ a, fun f ↦ funext fun _ ↦ congrArg f (Subsingleton.elim _ _),
        fun _ ↦ rfl⟩
    obtain ⟨U, hU, hA, l, ⟨hf, he, hφ⟩, -⟩ := exists_signTorsor w T (fun _ ↦ -1)
    exact ⟨U, hU, hA, l.trans e, hf, he, fun P Q h ↦ congrArg e (hφ P Q h)⟩

end Witnesses

namespace ArtinComparison

/- TauCeti's reciprocity maps use number fields in Type. We work with a small copy of F,
identify its ray class field with the given signed field and compare the action through
the chosen embedding. The local lift and the ray model below follow the private
constructions of LocalDivisionField and GlobalCharacter, respectively. We need the
identifications with the TauCeti maps as well as the existence of both Artin maps. -/

section

open TauCeti ValuativeRel

private def abelianClass {L : Type} [Field L] (σ : Gal(AlgebraicClosure L / L)) :
    Field.absoluteGaloisGroupAbelianization L :=
  QuotientGroup.mk (σ : Field.absoluteGaloisGroup L)

variable {B : Type} [Field B] [NumberField B] (v : HeightOneSpectrum (𝓞 B))

local notation "Kv" => v.adicCompletion B
local notation "Ov" => v.adicCompletionIntegers B
local notation "GalKv" => Gal(AlgebraicClosure Kv / Kv)

private theorem isLocalIntegral_coe_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (z : L) :
    IsLocalIntegral v (z : AlgebraicClosure Kv) ↔ valuation L z ≤ 1 := by
  let f := (algebraMap Kv L).comp (v.adicCompletionIntegers B).subtype
  let : Algebra Ov L := f.toAlgebra
  let : IsScalarTower Ov Kv L := IsScalarTower.of_algebraMap_eq' rfl
  exact (RingHom.IsIntegralElem.map_iff L.val.injective).trans
    ((v.valuation_integers_adicCompletionIntegers («K» := B)).isIntegral_iff_valuation_le_one z)

-- In a finite layer, the definition using integral inverses is precisely
-- vanishing under the residue map.
private theorem nonunit_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (b : 𝒪[L]) :
    IsLocalNonunit v ((b : L) : AlgebraicClosure Kv) ↔ IsLocalRing.residue 𝒪[L] b = 0 := by
  let j : 𝒪[L] →+* AlgebraicClosure Kv :=
    L.val.toRingHom.comp (valuation L).integer.subtype
  constructor
  · intro hnu
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hmul : (↑u⁻¹ : 𝒪[L]) * b = 1 :=
      (congrArg ((↑u⁻¹ : 𝒪[L]) * ·) hu.symm).trans u.inv_val
    have hj : j (↑u⁻¹ : 𝒪[L]) * j b = 1 := by rw [← map_mul, hmul, map_one]
    exact hnu.2 _ hj
      ((isLocalIntegral_coe_iff v ((↑u⁻¹ : 𝒪[L]) : L)).mpr (↑u⁻¹ : 𝒪[L]).property)
  intro hb
  refine ⟨(isLocalIntegral_coe_iff v (b : L)).mpr b.property, fun z hz hzi ↦ ?_⟩
  have hz' : z = L.val.toRingHom (b : L)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hz
  have hint : IsLocalIntegral v (L.val.toRingHom (b : L)⁻¹) := by
    rw [← hz']
    exact hzi
  let bi : 𝒪[L] := ⟨(b : L)⁻¹, (isLocalIntegral_coe_iff v _).mp hint⟩
  have hbi : j bi = z := hz'.symm
  have hj : Function.Injective j := L.val.injective.comp Subtype.val_injective
  have hmul : bi * b = 1 := by
    apply hj
    rw [map_mul, map_one, hbi]
    exact hz
  have hres := congrArg (IsLocalRing.residue 𝒪[L]) hmul
  simp only [map_mul, map_one, hb, mul_zero, zero_ne_one] at hres

private theorem frob_iff (σ : GalKv) {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [FiniteDimensional Kv L] [Normal Kv L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension Kv L] (t : 𝒪[L]) :
    IsLocalNonunit v (σ ((t : L) : AlgebraicClosure Kv) -
      ((t : L) : AlgebraicClosure Kv) ^ v.asIdeal.absNorm) ↔
    (σ.restrictNormal L) • IsLocalRing.residue 𝒪[L] t =
      IsLocalRing.residue 𝒪[L] t ^ v.asIdeal.absNorm := by
  let b : 𝒪[L] := (σ.restrictNormal L) • t - t ^ v.asIdeal.absNorm
  have hb : ((b : L) : AlgebraicClosure Kv) = σ ((t : L) : AlgebraicClosure Kv) -
      ((t : L) : AlgebraicClosure Kv) ^ v.asIdeal.absNorm := by
    simp only [b, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
  rw [← hb, nonunit_iff v b]
  simp only [b, map_sub, map_pow, IsLocalRing.ResidueField.residue_smul, sub_eq_zero]

private theorem residueFrobeniusPower_of_artinFrobenius (σ : GalKv)
    (hσ : IsArithFrobeniusLift Kv σ) :
    IsResidueFrobeniusPower v σ 1 := by
  intro y hy
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one]
  let P := minpoly Kv y
  let L := IntermediateField.adjoin Kv (P.rootSet (AlgebraicClosure Kv))
  have hL : Polynomial.IsSplittingField Kv L P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional Kv L := Polynomial.IsSplittingField.finiteDimensional L P
  have : Normal Kv L := Normal.of_isSplittingField (hFEp := hL)
  let := finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) L
  let := finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) L
  let yL : L := ⟨y, IntermediateField.subset_adjoin _ _
    ((minpoly.monic (Algebra.IsIntegral.isIntegral y)).mem_rootSet.mpr (minpoly.aeval _ _))⟩
  let t : 𝒪[L] := ⟨yL, (isLocalIntegral_coe_iff v yL).mp hy⟩
  refine (frob_iff v σ t).mpr ?_
  rw [hσ.restrictNormal_smul_residueField_eq_pow L, v.natCard_residueField_adicCompletion_eq_absNorm]

private theorem residueFrobeniusPower_of_uniformizer_artin (x : Kvˣ) (hx : adicOrd v x = 1)
    (σ : GalKv) (hσ : abelianClass σ = ClassFieldTheory.artinMap Kv x) :
    IsResidueFrobeniusPower v σ 1 := by
  apply residueFrobeniusPower_of_artinFrobenius v σ
  apply ClassFieldTheory.isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer Kv _ σ hσ
  apply v.isUniformizer_iff_valued_eq_exp_neg_one.mpr
  rw [adicOrd, neg_eq_iff_eq_neg] at hx
  rw [← hx, WithZero.exp_log ((Valued.v.ne_zero_iff).mpr x.ne_zero)]

end

section

open TauCeti TauCeti.ClassFieldTheory

private theorem abelianClass_apply {K : Type} [Field K] (σ τ : Gal(AlgebraicClosure K/K))
    (he : abelianClass σ = abelianClass τ) (E : IntermediateField K (AlgebraicClosure K))
    [IsAbelianGalois K E] (z : AlgebraicClosure K) (hz : z ∈ E) : σ z = τ z := by
  have h : (σ : TopologicalAbelianization Gal(AlgebraicClosure K/K)) =
      (τ : TopologicalAbelianization Gal(AlgebraicClosure K/K)) := he
  have hr := congrArg E.abelianizationRestrictNormal h
  rw [E.abelianizationRestrictNormal_mk, E.abelianizationRestrictNormal_mk] at hr
  have heval := congrArg (fun f : Gal(E/K) ↦ (f ⟨z, hz⟩ : AlgebraicClosure K)) hr
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply] at heval
  exact heval

private theorem artin_lifts_on_abelian {B : Type} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] (L : IntermediateField B (AlgebraicClosure B))
    [FiniteDimensional B L] [IsAbelianGalois B L] (rec : Bˣ → Gal(AlgebraicClosure B / B))
    (hlift : ∀ y, abelianClass (rec y) = artinMap B y) :
    (∀ (a b : Bˣ), ∀ z ∈ L, rec (a * b) z = rec a (rec b z)) ∧
    ∀ (y : L) (hy : Algebra.norm B y ≠ 0), ∀ z ∈ L, rec (Units.mk0 _ hy) z = z := by
  let ι : L →ₐ[B] SeparableClosure B := IntermediateField.inclusion (le_separableClosure B _ L)
  let ρ : Field.absoluteGaloisGroup B →* Gal(L/B) := ι.restrictNormalHom.comp
    (absoluteGaloisGroupRestrictEquiv B).toMulEquiv.toMonoidHom
  have hρ (σ : Gal(AlgebraicClosure B / B)) (z : L) :
      ((ρ σ z : L) : AlgebraicClosure B) = σ (z : AlgebraicClosure B) := by
    calc
      _ = ((absoluteGaloisGroupRestrictEquiv B σ (ι z) : SeparableClosure B) : AlgebraicClosure B) :=
        congrArg Subtype.val (ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv B σ) z)
      _ = _ := coe_absoluteGaloisGroupRestrictEquiv_apply B σ (ι z)
  constructor
  · intro a b z hz
    have hab : abelianClass (rec a * rec b) = artinMap B (a * b) := by
      have hmul : abelianClass (rec a * rec b) = abelianClass (rec a) * abelianClass (rec b) :=
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup B)).topologicalClosure).map_mul _ _
      rw [hmul, hlift, hlift, map_mul]
    exact abelianClass_apply (rec (a * b)) (rec a * rec b) ((hlift _).trans hab.symm) L z hz
  · intro y hy z hz
    let a := Units.mk0 (Algebra.norm B y) hy
    have ha : a ∈ normGroup B L := by
      refine mem_normGroup_iff_exists_normUnits.mpr ⟨Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy), ?_⟩
      apply Units.ext
      exact Algebra.coe_normUnits (S := L) B (Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy))
    have hres : ρ (rec a) = 1 :=
      (restrictNormalHom_eq_one_iff_mem_normGroup_of_mk_eq_artinMap B L ι a _ (hlift a)).mpr ha
    let zL : L := ⟨z, hz⟩
    exact (hρ (rec a) zL).symm.trans (by rw [hres]; rfl)

private theorem exists_artinLift {B : Type} [Field B] [NumberField B]
    (v : HeightOneSpectrum (𝓞 B)) :
    ∃ rec : (v.adicCompletion B)ˣ → Gal(AlgebraicClosure (v.adicCompletion B) / v.adicCompletion B),
      IsLocalArtinMap v rec ∧ ∀ x, abelianClass (rec x) = artinMap (v.adicCompletion B) x := by
  let K := v.adicCompletion B
  have h (x : Kˣ) : ∃ σ : Gal(AlgebraicClosure K/K), abelianClass σ = artinMap K x :=
    QuotientGroup.mk_surjective (artinMap K x)
  choose rec hrec using h
  refine ⟨rec, ⟨fun x hx ↦ residueFrobeniusPower_of_uniformizer_artin v x hx _ (hrec x),
    ?_⟩, hrec⟩
  intro L hfinite habelian
  exact artin_lifts_on_abelian L rec hrec

end

section

open IsDedekindDomain.HeightOneSpectrum

-- Change the base and ambient fields simultaneously, preserving the norm on each finite layer.
private theorem transportLayer {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω']
    [Algebra K Ω] [Algebra K' Ω'] (e : K ≃+* K') (j : Ω ≃+* Ω')
    (hj : ∀ a, j (algebraMap K Ω a) = algebraMap K' Ω' (e a))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E] :
    ∃ E' : IntermediateField K' Ω', FiniteDimensional K' E' ∧ IsAbelianGalois K' E' ∧
      (∀ z ∈ E, j z ∈ E') ∧ ∀ y : E, ∃ y' : E', e (Algebra.norm K y) = Algebra.norm K' y' := by
  let : Algebra K' E := ((algebraMap K E).comp e.symm.toRingHom).toAlgebra
  let i : E →ₐ[K'] Ω' := {
    j.toRingHom.comp E.val.toRingHom with
    commutes' := fun a ↦ (hj (e.symm a)).trans (congrArg (algebraMap K' Ω') (e.apply_symm_apply a)) }
  let d := i.equivFieldRange.toRingEquiv
  have he : (algebraMap K' i.fieldRange).comp e.toRingHom = d.toRingHom.comp (algebraMap K E) :=
    RingHom.ext fun x ↦ Subtype.ext (hj x).symm
  refine ⟨i.fieldRange, Module.Finite.of_equiv_equiv e d he,
    IsAbelianGalois.of_equiv_equiv e d he, fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun y ↦ ⟨d y, ?_⟩⟩
  exact e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e d he y)

variable {B C : Type*} [Field B] [NumberField B] [Field C] [NumberField C]
variable {v : HeightOneSpectrum (𝓞 B)} {w : HeightOneSpectrum (𝓞 C)}
variable {A A' : Type*} [Field A] [Field A']
  [Algebra (v.adicCompletion B) A] [Algebra (w.adicCompletion C) A']

local notation "K" => v.adicCompletion B
local notation "L" => w.adicCompletion C

private theorem integral_map (e : K ≃+* L) (he : ∀ x, Valued.v (e x) = Valued.v x)
    (j : A ≃+* A') (hj : ∀ a, j (algebraMap K A a) = algebraMap L A' (e a))
    {x : A} (hx : IsLocalIntegral v x) : IsLocalIntegral w (j x) := by
  let f := e.toRingHom.restrict (v.adicCompletionIntegers B) (w.adicCompletionIntegers C)
    (fun a ha ↦ by
      rw [mem_adicCompletionIntegers, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he]
      exact ha)
  have h := RingHom.IsIntegralElem.map hx j.toRingHom
  have hcomp : j.toRingHom.comp ((algebraMap K A).comp (v.adicCompletionIntegers B).subtype) =
      ((algebraMap L A').comp (w.adicCompletionIntegers C).subtype).comp f :=
    RingHom.ext fun a ↦ hj a
  rw [hcomp] at h
  exact h.of_comp

private theorem transportLocalArtin (e : K ≃+* L) (he : ∀ x, Valued.v (e x) = Valued.v x)
    (hq : w.asIdeal.absNorm = v.asIdeal.absNorm) (j : A ≃+* A')
    (hj : ∀ a, j (algebraMap K A a) = algebraMap L A' (e a))
    {r : Lˣ → Gal(A'/L)} (hr : IsLocalArtinMap w r) :
    ∃ s : Kˣ → Gal(A/K), IsLocalArtinMap v s ∧
      ∀ x z, j (s x z) = r (Units.mapEquiv e.toMulEquiv x) (j z) := by
  let u := Units.mapEquiv e.toMulEquiv
  let s : Kˣ → Gal(A/K) := fun x ↦ AlgEquiv.ofCommutes
    ((j.trans (r (u x)).toRingEquiv).trans j.symm) (fun a ↦ by
      simp only [RingEquiv.trans_apply, hj, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
      rw [← hj, j.symm_apply_apply])
  have hs (x z) : j (s x z) = r (u x) (j z) := j.apply_symm_apply _
  refine ⟨s, ⟨?_, ?_⟩, hs⟩
  · intro x hx y hy
    have hu : adicOrd w (e x) = 1 := by rw [adicOrd, he]; exact hx
    have hb := hr.1 (u x) hu (j y) (integral_map e he j hj hy)
    simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, hq, ← hs, ← map_pow,
      ← map_sub] at hb ⊢
    refine ⟨?_, fun t ht ht' ↦ hb.2 (j t) (by rw [← map_mul, ht, map_one])
      (integral_map e he j hj ht')⟩
    have he' (x) : Valued.v (e.symm x) = Valued.v x := by rw [← he, e.apply_symm_apply]
    have hj' (a) : j.symm (algebraMap L A' a) = algebraMap K A (e.symm a) := by
      apply j.injective
      rw [j.apply_symm_apply, hj, e.apply_symm_apply]
    simpa only [j.symm_apply_apply] using integral_map e.symm he' j.symm hj' hb.1
  · intro E hfin hab
    obtain ⟨E', hf, ha, hm, hn⟩ := transportLayer e j hj E
    obtain ⟨hmul, hnorm⟩ := hr.2 E' hf ha
    constructor
    · intro x y z hz
      apply j.injective
      rw [hs, map_mul, hs, hs, hmul _ _ _ (hm _ hz)]
    · intro y hy z hz
      obtain ⟨y', hy'⟩ := hn y
      have hnz : Algebra.norm L y' ≠ 0 := by rw [← hy']; exact (map_ne_zero e).mpr hy
      have hu : u (Units.mk0 _ hy) = Units.mk0 _ hnz := Units.ext hy'
      apply j.injective
      rw [hs, hu, hnorm _ _ _ (hm _ hz)]

end

-- Identify the ray groups by comparing the signed principal ideals on integral representatives.

section
variable {K : Type*} [Field K] [NumberField K]
/-- The primes dividing a nonzero level form a finite set. -/
private theorem finite_dvd (L : (Ideal (𝓞 K))⁰) :
    {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ L.val}.Finite :=
  Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp L.property)
end

section Realization

variable {F : Type*} [Field F] [NumberField F]
variable {Ω : Type*} [Field Ω]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

private theorem rayPrincipal_mk0 (J : (Ideal (𝓞 F))⁰) :
    IsRayPrincipal I S (FractionalIdeal.mk0 F J) ↔
      ∃ a : 𝓞 F, Ideal.span {a} = J.val ∧ a - 1 ∈ I.val ∧
        ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a := by
  constructor
  · rintro ⟨z, hz, hpos, b, d, -, hd, hb, hbd⟩
    have he := congrArg Units.val hz
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] at he
    have hmem := FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (z : F)
    rw [he, FractionalIdeal.mem_coeIdeal] at hmem
    obtain ⟨a, -, ha⟩ := hmem
    refine ⟨a, FractionalIdeal.coeIdeal_injective (K := F) ?_, ?_, ?_⟩
    · dsimp only
      rw [FractionalIdeal.coeIdeal_span_singleton, ha, he]
    · have hab : a * d = b := by
        apply IsFractionRing.injective (𝓞 F) F
        rw [map_mul, ha]
        exact hb.symm
      rw [← Ideal.Quotient.eq]
      apply hd.mul_right_cancel
      rw [← map_mul, hab, map_one, one_mul, Ideal.Quotient.eq]
      exact hbd
    · intro τ hτ
      rw [RingOfIntegers.coe_eq_algebraMap, ha]
      exact hpos τ hτ
  · rintro ⟨a, ha, hcong, hpos⟩
    have ha0 : a ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero J.property
      (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
    let z := Units.mk0 (algebraMap (𝓞 F) F a)
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr ha0)
    refine ⟨z, Units.ext ?_, hpos, a, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, ?_, hcong⟩
    · rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, ← ha,
        FractionalIdeal.coeIdeal_span_singleton]
      rfl
    · rw [RingOfIntegers.coe_eq_algebraMap (1 : 𝓞 F), map_one, mul_one]
      rfl

section RayComparison

-- Pull back the finite level and the selected real places together.

variable {K L E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field E] [NumberField E]

/-- The splitting test, stated independently of an ambient algebraic closure. -/
private def signedGenerator (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ a : 𝓞 K, Ideal.span {a} = p ∧ a - 1 ∈ I.val ∧
    ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a

private theorem comap_ne_bot {R T : Type*} [CommRing R] [CommRing T] (f : R ≃+* T)
    {P : Ideal T} (hP : P ≠ ⊥) : P.comap f ≠ ⊥ := by
  intro h
  apply hP
  rw [← Ideal.map_comap_of_surjective f f.surjective P, h, Ideal.map_bot]

private def pullReal (f : K ≃+* F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    {τ : InfinitePlace K // τ.IsReal} :=
  ⟨τ.val.comap (f : K →+* F), (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩

private theorem signedGenerator_comap (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (p : Ideal (𝓞 F)) :
    signedGenerator ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (pullReal f '' S) (p.comap (RingOfIntegers.mapRingEquiv f)) ↔ signedGenerator I S p := by
  let e := RingOfIntegers.mapRingEquiv f
  have span (a : 𝓞 K) : Ideal.span {a} = p.comap e ↔ Ideal.span {e a} = p := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun he ↦ he.symm ▸ Ideal.map_comap_of_surjective e e.surjective p, fun he ↦
      (Ideal.comap_map_of_bijective e e.bijective).symm.trans (congrArg (Ideal.comap e) he)⟩
  have sign (a : 𝓞 K) (τ : {τ : InfinitePlace F // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (pullReal f τ).property a =
        InfinitePlace.embedding_of_isReal τ.property (e a) := by
    dsimp only [pullReal]
    rw [InfinitePlace.embedding_of_isReal_comap (f : K →+* F) τ.property]
    rfl
  have mem (a : 𝓞 K) : a - 1 ∈ I.val.comap e ↔ e a - 1 ∈ I.val := by
    rw [Ideal.mem_comap, map_sub, map_one]
  constructor
  · rintro ⟨a, ha, hI, hs⟩
    exact ⟨e a, (span a).mp ha, (mem a).mp hI, fun τ hτ ↦
      (sign a τ) ▸ hs _ (Set.mem_image_of_mem _ hτ)⟩
  · rintro ⟨b, hb, hI, hs⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, (span a).mpr hb, (mem a).mpr hI, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [sign]
    exact hs τ hτ

variable [Algebra K L] [Algebra F E]

private theorem comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) :
    (Q.comap (RingOfIntegers.mapRingEquiv g)).LiesOver (p.comap (RingOfIntegers.mapRingEquiv f)) ↔
      Q.LiesOver p := by
  have hu : (Q.comap (RingOfIntegers.mapRingEquiv g)).under (𝓞 K) =
      (Q.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv f) := by
    ext a
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q)
      (RingHom.congr_fun (RingEquiv.algebraMap_comp_mapRingEquiv f g he) a).symm)
  exact ⟨fun h ↦ ⟨Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective
    (h.over.trans hu)⟩, fun h ↦ ⟨(congrArg _ h.over).trans hu.symm⟩⟩

open TauCeti.GlobalNumberFields

variable (f : K ≃+* F) (I S)

private def pullModulus : Modulus K :=
  ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
    comap_ne_bot _ (nonZeroDivisors.ne_zero I.property),
    (pullReal f '' S).toFinite.toFinset⟩

private theorem comap_mem (J : (Ideal (𝓞 F))⁰) (hJ : IsCoprime J.val I.val) :
    J.val.comap (RingOfIntegers.mapRingEquiv f) ∈ integralIdealsPrimeTo (pullModulus I S f) := by
  let e := RingOfIntegers.mapRingEquiv f
  refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
    ⟨comap_ne_bot e (nonZeroDivisors.ne_zero J.property), ?_⟩)
  exact (map_sup e.idealComapOrderIso J.val I.val).symm.trans
    ((congrArg e.idealComapOrderIso hJ.sup_eq).trans (map_top e.idealComapOrderIso))

private theorem map_mem (J : integralIdealsPrimeTo (pullModulus I S f)) :
    J.val.map (RingOfIntegers.mapRingEquiv f) ≠ ⊥ ∧
      IsCoprime (J.val.map (RingOfIntegers.mapRingEquiv f)) I.val := by
  let e := RingOfIntegers.mapRingEquiv f
  obtain ⟨h0, h⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp J.property)
  refine ⟨(Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr h0,
    Ideal.isCoprime_iff_sup_eq.mpr ?_⟩
  have he : J.val ⊔ I.val.comap e = ⊤ := h
  have hm := congrArg (Ideal.map e) he
  rwa [Ideal.map_sup, Ideal.map_comap_of_surjective e e.surjective, Ideal.map_top] at hm

private def pushIdeal (J : integralIdealsPrimeTo (pullModulus I S f)) : (Ideal (𝓞 F))⁰ :=
  ⟨J.val.map (RingOfIntegers.mapRingEquiv f),
    mem_nonZeroDivisors_of_ne_zero (map_mem I S f J).1⟩

private def pushIntegral : integralIdealsPrimeTo (pullModulus I S f) →* idealsPrimeToLevel I where
  toFun J := ⟨FractionalIdeal.mk0 F (pushIdeal I S f J),
    Subgroup.subset_closure ⟨pushIdeal I S f J, (map_mem I S f J).2, rfl⟩⟩
  map_one' := by
    have he : pushIdeal I S f 1 = 1 := Subtype.ext
      (by simp only [pushIdeal, OneMemClass.coe_one, Ideal.one_eq_top, Ideal.map_top])
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 F) he).trans (map_one _))
  map_mul' J J' := by
    have he : pushIdeal I S f (J * J') =
        pushIdeal I S f J * pushIdeal I S f J' :=
      Subtype.ext (Ideal.map_mul (RingOfIntegers.mapRingEquiv f) J.val J'.val)
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 F) he).trans (map_mul _ _ _))

private theorem push_comap (J : (Ideal (𝓞 F))⁰) (hJ : IsCoprime J.val I.val) :
    (pushIntegral I S f ⟨_, comap_mem I S f J hJ⟩).val = FractionalIdeal.mk0 F J :=
  congrArg (FractionalIdeal.mk0 F) (Subtype.ext (Ideal.map_comap_of_surjective
    (RingOfIntegers.mapRingEquiv f) (RingOfIntegers.mapRingEquiv f).surjective J.val))

private theorem push_one (J : integralIdealsPrimeTo (pullModulus I S f)) :
    idealClass (pullModulus I S f) J = 1 ↔ Masullo.ADIII.RayClassGroup.mk I S (pushIntegral I S f J) = 1 := by
  rw [RayClassGroup.mk_eq_one_iff, idealClass_eq_one_iff_exists_generator]
  refine Iff.trans ?_ (rayPrincipal_mk0 (I := I) (S := S) (pushIdeal I S f J)).symm
  refine Iff.trans ?_ (signedGenerator_comap f I S (J.val.map (RingOfIntegers.mapRingEquiv f)))
  rw [Ideal.comap_map_of_bijective _ (RingOfIntegers.mapRingEquiv f).bijective]
  have hmS (w) : w ∈ (pullModulus I S f).infinitePart ↔ w ∈ pullReal f '' S :=
    Set.Finite.mem_toFinset _
  simp only [hmS]
  exact ⟨fun ⟨a, ha, hs, e⟩ ↦ ⟨a, e.symm, ha, hs⟩, fun ⟨a, e, ha, hs⟩ ↦ ⟨a, ha, hs, e.symm⟩⟩

/-- Comparison via integral representatives. Triviality on either side is the same
signed generator condition, including when the finite level is the unit ideal. -/
private theorem rayEquiv :
    ∃ e : TauCeti.GlobalNumberFields.RayClassGroup (pullModulus I S f) ≃* Masullo.ADIII.RayClassGroup I S,
      ∀ J, e (idealClass (pullModulus I S f) J) = Masullo.ADIII.RayClassGroup.mk I S (pushIntegral I S f J) := by
  let p := (Masullo.ADIII.RayClassGroup.mk I S).comp (pushIntegral I S f)
  let q := idealClassLift p (fun J ↦ (push_one I S f J).mp)
  have hq (J) : q (idealClass (pullModulus I S f) J) = Masullo.ADIII.RayClassGroup.mk I S (pushIntegral I S f J) :=
    idealClassLift_idealClass _ _ _
  have hi : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨J, rfl⟩ := idealClass_surjective _ x
    exact (push_one I S f J).mpr ((hq J).symm.trans (MonoidHom.mem_ker.mp hx))
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨⟨b, hb⟩, rfl⟩ := Masullo.ADIII.RayClassGroup.mk_surjective I S x
    suffices Masullo.ADIII.RayClassGroup.mk I S ⟨b, hb⟩ ∈ q.range from this
    induction hb using Subgroup.closure_induction with
    | mem b h =>
      obtain ⟨J, hJ, rfl⟩ := h
      exact ⟨_, (hq ⟨_, comap_mem I S f J hJ⟩).trans
        (congrArg _ (Subtype.ext (push_comap I S f J hJ)))⟩
    | one => exact (map_one (Masullo.ADIII.RayClassGroup.mk I S)) ▸ q.range.one_mem
    | mul b c hb hc ihb ihc =>
      exact (map_mul (Masullo.ADIII.RayClassGroup.mk I S) ⟨b, hb⟩ ⟨c, hc⟩).symm ▸ q.range.mul_mem ihb ihc
    | inv b hb ih =>
      exact (map_inv (Masullo.ADIII.RayClassGroup.mk I S) ⟨b, hb⟩).symm ▸ q.range.inv_mem ih
  exact ⟨MulEquiv.ofBijective q ⟨hi, hs⟩, hq⟩

end RayComparison

section RayModel

open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields (idealClass integralIdealsPrimeTo)

variable (I S)
variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F)
variable {E : Type*} [Field E] [Algebra F E]

/-- Reciprocity with unramifiedness at all primes away from the level. -/
private def Reciprocity (e : RayClassGroup I S ≃* Gal(E/F)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    (Q : Ideal (𝓞 E)) (_hQ : Q.IsPrime), Q.LiesOver v.asIdeal →
    Algebra.IsUnramifiedAt (𝓞 F) Q ∧
      IsArithFrobAt (𝓞 F) (e (RayClassGroup.mk I S (primeToLevel I v hv))) Q

private theorem transport_reciprocity
    (g : rayClassField (pullModulus I S f) ≃+* E)
    (he : ∀ c, g (algebraMap k _ c) = algebraMap F E (f c))
    (e : TauCeti.GlobalNumberFields.RayClassGroup (pullModulus I S f) ≃* RayClassGroup I S)
    (he' : ∀ J, e (idealClass (pullModulus I S f) J) = RayClassGroup.mk I S (pushIntegral I S f J)) :
    Reciprocity I S
      (e.symm.trans ((rayClassArtinEquiv (pullModulus I S f)).trans (RingEquiv.algAutCongr f g he))) := by
  intro v hv Q hQ hQv
  have : NumberField E := NumberField.of_ringEquiv _ _ g
  let m := pullModulus I S f
  let p : integralIdealsPrimeTo m := ⟨_, comap_mem I S f (primeIdeal v)
    (primeIdeal_isCoprime_of_not_dvd v hv)⟩
  let P := Q.comap (RingOfIntegers.mapRingEquiv g)
  have : P.IsPrime := hQ.comap _
  have : P.LiesOver p.val := (comap_over_iff f g he v.asIdeal Q).mpr hQv
  have hm := isAdmissibleModulus_rayClassField m
  refine ⟨(RingEquiv.isUnramifiedAt_iff_of_eq_comap (q := Q) (RingOfIntegers.mapRingEquiv f)
    (RingOfIntegers.mapRingEquiv g) (RingEquiv.algebraMap_comp_mapRingEquiv f g he) rfl).mp
    (hm.isUnramifiedAt_of_integralIdealsPrimeTo p P), ?_⟩
  have heq : e.symm (RayClassGroup.mk I S (primeToLevel I v hv)) = idealClass m p := by
    apply e.symm_apply_eq.mpr
    rw [he' p]
    exact congrArg _ (Subtype.ext (push_comap I S f (primeIdeal v)
      (primeIdeal_isCoprime_of_not_dvd v hv)).symm)
  rw [MulEquiv.trans_apply, heq, MulEquiv.trans_apply, rayClassArtinEquiv_apply]
  have h := RingEquiv.isArithFrobAt_algAutCongr f g he
    (isArithFrobAt_rayClassArtinMap_idealClass hm p P)
  have hPQ : P.comap (RingOfIntegers.mapRingEquiv g).symm = Q := by
    ext x
    simp only [P, Ideal.mem_comap, RingEquiv.apply_symm_apply]
  rw [hPQ] at h
  exact h

private theorem embedField [Algebra F Ω] [IsAlgClosure F Ω] (L : Type) [Field L] [NumberField L]
    [Algebra k L] [IsAbelianGalois k L] :
    ∃ (K : IntermediateField F Ω) (g : L ≃+* K), FiniteDimensional F K ∧ IsAbelianGalois F K ∧
      ∀ c, g (algebraMap k L c) = algebraMap F K (f c) := by
  let : Algebra F L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let i := IsAlgClosed.lift (R := F) (S := L) (M := Ω)
  let g := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ g
  have he (c : k) : g (algebraMap k L c) = algebraMap F i.fieldRange (f c) := by
    rw [← i.equivFieldRange.commutes (f c)]
    exact congrArg i.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply c).symm)
  exact ⟨_, g, inferInstance, IsAbelianGalois.of_equiv_equiv f g
    (RingHom.ext fun c ↦ (he c).symm), he⟩

end RayModel

section RayIdentification

open NumberField.Chebotarev

variable [Algebra F Ω] [IsAlgClosure F Ω]

private theorem ray_spec (K : IntermediateField F Ω) [FiniteDimensional F K]
    [IsAbelianGalois F K] (e : RayClassGroup I S ≃* Gal(K/F)) (he : Reciprocity I S e) :
    IsSignedRayField I S K := by
  have : NumberField K := NumberField.of_module_finite F K
  refine ⟨inferInstance, inferInstance, fun v hv ↦ ?_⟩
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hu : ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) P := fun P hP hPv ↦ (he v hv P hP hPv).1
  let x := RayClassGroup.mk I S (primeToLevel I v hv)
  have hm : v ∈ frobeniusPrimeSet F K (ConjClasses.mk (e x)) :=
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt hu Q (he v hv Q hQ.isPrime hQv).2
  have hr : x = 1 ↔ _ := (RayClassGroup.mk_eq_one_iff I S (primeToLevel I v hv)).trans
    (rayPrincipal_mk0 (I := I) (S := S) (primeIdeal v))
  refine mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.symm.trans
    (Iff.trans ?_ hr)
  constructor
  · intro hs
    have heq : ConjClasses.mk (1 : Gal(K/F)) = ConjClasses.mk (e x) := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hs hm
    exact (map_eq_one_iff e e.injective).mp
      (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq))
  · intro hx
    rw [hx, map_one] at hm
    exact hm

end RayIdentification

section RayReciprocity

variable [Algebra F Ω] [IsAlgClosure F Ω]

private theorem ray_unique {K K' : IntermediateField F Ω}
    (hK : IsSignedRayField I S K) (hK' : IsSignedRayField I S K') : K = K' := by
  obtain ⟨hf, ha, hs⟩ := hK
  obtain ⟨hf', ha', hs'⟩ := hK'
  apply eq_of_splitsCompletely_iff K K' (finite_dvd I).toFinset
  intro v hv
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  exact (hs v hv).trans (hs' v hv).symm

end RayReciprocity

section RayField

open TauCeti.ClassFieldTheory

variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F)

private theorem rayFieldIso [Algebra F Ω] [IsAlgClosure F Ω]
    (L : IntermediateField F Ω) (hL : IsSignedRayField I S L) :
    ∃ g : rayClassField (pullModulus I S f) ≃+* L,
      ∀ c, g (algebraMap k _ c) = algebraMap F L (f c) := by
  obtain ⟨K, g, hfin, hab, he⟩ := embedField (Ω := Ω) f (rayClassField (pullModulus I S f))
  obtain ⟨e, he'⟩ := rayEquiv I S f
  have hK := ray_spec K _ (transport_reciprocity I S f g he e he')
  rw [ray_unique hL hK]
  exact ⟨g, he⟩

end RayField

/-- `adicOrd` is additive on nonzero elements. -/
private theorem adicOrd_mul (v : HeightOneSpectrum (𝓞 F)) {x y : v.adicCompletion F}
    (hx : x ≠ 0) (hy : y ≠ 0) : adicOrd v (x * y) = adicOrd v x + adicOrd v y := by
  rw [adicOrd, adicOrd, adicOrd, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy), neg_add]

/-- `adicOrd` changes sign under inversion. -/
private theorem adicOrd_inv (v : HeightOneSpectrum (𝓞 F)) {x : v.adicCompletion F}
    (hx : x ≠ 0) : adicOrd v x⁻¹ = -adicOrd v x := by
  have h := adicOrd_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, adicOrd, map_one, WithZero.log_one, neg_zero] at h
  omega

private theorem localLevelIdeal_eq (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    localLevelIdeal I v =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ multiplicity v.asIdeal I.val :=
  (Ideal.map_pow _ _ _).trans (by rw [HeightOneSpectrum.map_asIdeal_adicCompletionIntegers])

private theorem levelBound (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F))
    {y : v.adicCompletion F} (h : IsLevelPrincipalUnit I v y) :
    Valued.v (y - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ)) := by
  obtain ⟨z, rfl, hz⟩ := h
  rw [localLevelIdeal_eq, HeightOneSpectrum.mem_maximalIdeal_pow_iff] at hz
  exact hz

private theorem one_le_multiplicity (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal ∣ I.val) : 1 ≤ multiplicity v.asIdeal I.val :=
  (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (nonZeroDivisors.ne_zero I.property)).le_multiplicity_of_pow_dvd (by rwa [pow_one])

private theorem valued_eq_one_of_level (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal ∣ I.val) {y : v.adicCompletion F} (h : IsLevelPrincipalUnit I v y) :
    Valued.v y = 1 := by
  have hbound := levelBound I v h
  have hlt : Valued.v (y - 1) < Valued.v (1 : v.adicCompletion F) := by
    rw [map_one]
    refine hbound.trans_lt ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := one_le_multiplicity I v hv
    omega
  rw [← sub_add_cancel y 1, Valuation.map_add_eq_of_lt_right _ hlt, map_one]

end Realization

section
open TauCeti TauCeti.ClassFieldTheory
open scoped IsMulCommutative

-- The image of a global abelian extension lies in a finite abelian local extension.
private theorem localLayer {F K L B : Type*} [Field F] [Field K] [Field L] [Field B]
    [Algebra F K] [Algebra F L] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
    [IsGalois K B] [FiniteDimensional F L] [IsAbelianGalois F L] (j : L →ₐ[F] B) :
    ∃ E : IntermediateField K B, FiniteDimensional K E ∧ IsAbelianGalois K E ∧
      ∀ y, j y ∈ E := by
  let r : Gal(B/K) →* Gal(L/F) := j.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom F)
  have ho : IsOpen (r.ker : Set Gal(B/K)) := j.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom
  have hc := Subgroup.isClosed_of_isOpen _ ho
  let D : ClosedSubgroup Gal(B/K) := ⟨r.ker, hc⟩
  have hf : (IntermediateField.fixedField r.ker).fixingSubgroup = r.ker :=
    InfiniteGalois.fixingSubgroup_fixedField D
  refine ⟨_, (InfiniteGalois.isOpen_iff_finite _).mp ?_,
    IntermediateField.isAbelianGalois_fixedField_ker r hc, fun y ⟨τ, hτ⟩ ↦ ?_⟩
  · rw [hf]
    exact ho
  · have he : r τ = 1 := MonoidHom.mem_ker.mp hτ
    have ht : j (r τ y) = τ (j y) := j.restrictNormalHom_commutes _ y
    rw [he] at ht
    exact ht.symm

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [FiniteDimensional k L] [IsAbelianGalois k L]
open TauCeti.GlobalNumberFields

-- Apply global–local compatibility through the specified embedding into the local closure.
private theorem smallAction (p : HeightOneSpectrum (𝓞 k)) (m : Modulus k)
    (hm : IsAdmissibleModulus k L m) (x : (p.adicCompletion k)ˣ)
    (τ : Gal(AlgebraicClosure (p.adicCompletion k)/p.adicCompletion k))
    (hτ : abelianClass τ = artinMap (p.adicCompletion k) x)
    (j : L →ₐ[k] AlgebraicClosure (p.adicCompletion k)) (y : L) :
    j (rayClassArtinMap m hm (rayClassQuotient m
      (IdeleGroup.ofAdicCompletion (𝓞 k) k p x)) y) = τ (j y) := by
  let σ := j.restrictNormalHom (τ.restrictScalars k)
  have hs : ∀ t, j (σ t) = τ (j t) := j.restrictNormalHom_commutes _
  suffices rayClassArtinMap m hm (rayClassQuotient m
      (IdeleGroup.ofAdicCompletion (𝓞 k) k p x)) = σ by rw [this, hs]
  apply Group.Abelianization.of_injective
  rw [of_rayClassArtinMap_rayClassQuotient hm IsSepClosed.lift,
    globalArtinMap_local, toMul_ofMul, localArtinAt_eq_of_mk_eq_artinMap p τ hτ j σ hs]

end

section
open HeightOneSpectrum TauCeti.GlobalNumberFields
variable {F : Type*} [Field F] [NumberField F] {k : Type} [Field k] [NumberField k]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (f : k ≃+* F)
local notation "V" => equivOfRingEquiv (RingOfIntegers.mapRingEquiv f)
local notation "D" p:arg => adicCompletionCongr p (V p) f (f.valuation_equivOfRingEquiv p)

private theorem mapMult (p : HeightOneSpectrum (𝓞 k)) (J : Ideal (𝓞 k)) :
    multiplicity (V p).asIdeal (J.map (RingOfIntegers.mapRingEquiv f)) =
      multiplicity p.asIdeal J := by
  let d := RingOfIntegers.mapRingEquiv f
  let e : Ideal (𝓞 k) ≃* Ideal (𝓞 F) :=
    { d.idealComapOrderIso.symm.toEquiv with map_mul' := Ideal.map_mul d }
  rw [asIdeal_equivOfRingEquiv]
  exact multiplicity_map_eq e

open TauCeti.NumberFieldArithmetic

private theorem countQuotient {L : Type*} [Field L] [NumberField L]
    {H : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ} (p : HeightOneSpectrum (𝓞 L)) (A B : H) :
    FractionalIdeal.count L p (A / B).val.val =
      FractionalIdeal.count L p A.val.val - FractionalIdeal.count L p B.val.val := by
  rw [Subgroup.coe_div, Units.val_div_eq_div_val, FractionalIdeal.count_div L p
    A.val.ne_zero B.val.ne_zero]

private theorem countPush (p : HeightOneSpectrum (𝓞 k))
    (A : integralIdealsPrimeTo (pullModulus I S f)) :
    FractionalIdeal.count k p (integralIdealsAwayHom k (pullModulus I S f).support A).val.val =
      FractionalIdeal.count F (V p) (pushIntegral I S f A).val.val := by
  have hA := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp A.property)).1
  have hpush : (pushIntegral I S f A).val = FractionalIdeal.mk0 F (pushIdeal I S f A) := rfl
  rw [coe_integralIdealsAwayHom, hpush, FractionalIdeal.coe_mk0,
    FractionalIdeal.count_coeIdeal k p hA,
    FractionalIdeal.count_coeIdeal F _ (nonZeroDivisors.ne_zero (pushIdeal I S f A).property),
    Ideal.count_associates_factors_eq_multiplicity, Ideal.count_associates_factors_eq_multiplicity]
  exact congrArg (Nat.cast : ℕ → ℤ) (mapMult f p A.val).symm

-- Compare the corrected ideals before passing to the ray quotient. On the small field
-- every fractional ideal away from the modulus is a quotient of two integral ones.
private theorem classByCount
    (e : TauCeti.GlobalNumberFields.RayClassGroup (pullModulus I S f) ≃* Masullo.ADIII.RayClassGroup I S)
    (he : ∀ J, e (idealClass (pullModulus I S f) J) =
      Masullo.ADIII.RayClassGroup.mk I S (pushIntegral I S f J))
    (Y : idealsPrimeTo (pullModulus I S f)) (X : idealsPrimeToLevel I)
    (hc : ∀ p, FractionalIdeal.count k p Y.val.val = FractionalIdeal.count F (V p) X.val.val) :
    e (rayClassMk _ Y) = Masullo.ADIII.RayClassGroup.mk I S X := by
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div (pullModulus I S f).support Y
  have hX : X = pushIntegral I S f A / pushIntegral I S f B := by
    apply Subtype.ext
    apply FractionalIdeal.units_ext_count
    intro q
    obtain ⟨p, rfl⟩ := (V).surjective q
    rw [← hc, countQuotient, countQuotient, countPush, countPush]
  rw [hX, map_div, map_div, map_div, ← idealClass_apply, ← idealClass_apply, he, he]

local notation "atP" p:arg x:arg => IdeleGroup.ofAdicCompletion (𝓞 k) k p x

private theorem coordTransport (p : HeightOneSpectrum (𝓞 k)) (x : (p.adicCompletion k)ˣ)
    (a : kˣ) (q : HeightOneSpectrum (𝓞 k)) :
    (D q) ((q.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 k) k a⁻¹ * atP p x) :
      q.adicCompletion k)) =
    (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x)).val.2 (V q) *
      algebraMap F ((V q).adicCompletion F) (f (a : k))⁻¹ := by
  rw [map_mul (q.ideleFiniteCoord (K := k)), ideleFiniteCoord_unitEmbedding, Units.val_mul, Units.coe_map]
  simp only [MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
  rw [Units.val_inv_eq_inv_val, map_mul, adicCompletionCongr_algebraMap, map_inv₀, mul_comm,
    ← coe_ideleFiniteCoord]
  by_cases h : q = p
  · subst q
    rw [ideleFiniteCoord_ofAdicCompletion_self, ideleFiniteCoord_ofAdicCompletion_self]
    rfl
  rw [ideleFiniteCoord_ofAdicCompletion_of_ne _ h,
    ideleFiniteCoord_ofAdicCompletion_of_ne _ ((V).injective.ne h), Units.val_one, map_one, Units.val_one]

-- Pull an admissible principal correction back to the small field, including the real signs.
private theorem correction_mem (p : HeightOneSpectrum (𝓞 k)) (x : (p.adicCompletion k)ˣ)
    (a : kˣ)
    (ha : IsIdelicAdmissible I S
      (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x))
      (Units.mapEquiv f.toMulEquiv a)) :
    IdeleGroup.unitEmbedding (𝓞 k) k a⁻¹ * atP p x ∈ ideleCongrOneSubgroup (pullModulus I S f) := by
  let X := IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x)
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun q hq ↦ ?_, fun w hw ↦ ?_⟩
  · let d := RingOfIntegers.mapRingEquiv f
    have hI : (pullModulus I S f).finitePart.map d = I.val :=
      Ideal.map_comap_of_surjective d d.surjective _
    have hv : (V q).asIdeal ∣ I.val := by
      rw [asIdeal_equivOfRingEquiv, ← hI]
      exact Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.le_of_dvd hq))
    have hm := mapMult f q (pullModulus I S f).finitePart
    rw [hI] at hm
    rw [Modulus.exponent_eq_multiplicity, ← hm, ← valued_adicCompletionCongr
      (f.valuation_equivOfRingEquiv q), map_sub, map_one, coordTransport]
    exact levelBound I _ (ha.1 _ hv)
  · have hw' : w ∈ pullReal f '' S := (Set.Finite.mem_toFinset _).mp hw
    obtain ⟨τ, hτ, rfl⟩ := hw'
    have ht := ha.2 τ hτ
    have hX : idelicRealPart τ X = 1 := by
      rw [idelicRealPart, ← InfinitePlace.coe_ideleInfiniteCoord,
        InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one, map_one]
    rw [hX, one_div] at ht
    rw [map_mul, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, mul_one,
      InfinitePlace.ideleInfiniteCoord_unitEmbedding, Units.coe_map]
    simp only [MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
    rw [InfinitePlace.Completion.algebraMap_apply_eq_coe,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    suffices 0 < InfinitePlace.embedding_of_isReal (pullReal f τ).property ((a⁻¹ : kˣ) : k) from this
    dsimp only [pullReal]
    rw [InfinitePlace.embedding_of_isReal_comap (f : k →+* F) τ.property, RingHom.comp_apply,
      Units.val_inv_eq_inv_val, map_inv₀, map_inv₀]
    exact ht

-- The corrected idèle has zero order at the level. Away from the level its order
-- is the difference of the orders of the original idèle and the principal correction.
private theorem classTransport (p : HeightOneSpectrum (𝓞 k)) (x : (p.adicCompletion k)ˣ)
    (a : kˣ)
    (e : TauCeti.GlobalNumberFields.RayClassGroup (pullModulus I S f) ≃* Masullo.ADIII.RayClassGroup I S)
    (he : ∀ J, e (idealClass (pullModulus I S f) J) =
      Masullo.ADIII.RayClassGroup.mk I S (pushIntegral I S f J))
    (ha : IsIdelicAdmissible I S
      (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x))
      (Units.mapEquiv f.toMulEquiv a)) :
    e (rayClassQuotient _ (atP p x)) = Masullo.ADIII.RayClassGroup.mk I S
      (idelicIdealPrimeTo I
        (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x))
        (Units.mapEquiv f.toMulEquiv a)) := by
  let X := IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x)
  let b := Units.mapEquiv f.toMulEquiv a
  let Z := IdeleGroup.unitEmbedding (𝓞 k) k a⁻¹ * atP p x
  have hZ : Z ∈ ideleCongrOneSubgroup (pullModulus I S f) := correction_mem f p x a ha
  have hc : (atP p x : IdeleClassGroup (𝓞 k) k) = (Z : IdeleClassGroup (𝓞 k) k) := by
    dsimp only [Z]
    rw [mul_comm, QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.mpr ⟨a⁻¹, rfl⟩)]
  rw [hc, rayClassQuotient_mk_of_mem hZ]
  refine classByCount f e he _ (idelicIdealPrimeTo I X b) (fun q ↦ ?_)
  dsimp only
  rw [FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_def,
    IdeleGroup.coe_toFiniteIdele, ← coe_ideleFiniteCoord]
  suffices adicOrd (V q) (X.val.2 (V q) * algebraMap F ((V q).adicCompletion F) (b : F)⁻¹) =
      FractionalIdeal.count F (V q) (idelicIdeal I X b).val by
    rw [adicOrd] at this
    rw [← show Valued.v ((q.ideleFiniteCoord Z : q.adicCompletion k)) =
        Valued.v (X.val.2 (V q) * algebraMap F ((V q).adicCompletion F) (b : F)⁻¹) from
        (valued_adicCompletionCongr (f.valuation_equivOfRingEquiv q) _).symm.trans
          (congrArg Valued.v (coordTransport f p x a q))] at this
    exact this
  by_cases h : (V q).asIdeal ∣ I.val
  · rw [(idelicIdeal_count I X b).1 _ h, adicOrd, valued_eq_one_of_level I _ h (ha.1 _ h),
      WithZero.log_one, neg_zero]
  have hx : X.val.2 (V q) ≠ 0 := by
    rw [← coe_ideleFiniteCoord]
    exact ((V q).ideleFiniteCoord X).ne_zero
  have hb : algebraMap F ((V q).adicCompletion F) (b : F) ≠ 0 := (map_ne_zero _).mpr b.ne_zero
  rw [(idelicIdeal_count I X b).2 _ h, map_inv₀, adicOrd_mul _ hx (inv_ne_zero hb),
    adicOrd_inv _ hb, sub_eq_add_neg]

end

section
open HeightOneSpectrum TauCeti.ClassFieldTheory
variable {F : Type*} [Field F] [NumberField F] {k : Type} [Field k] [NumberField k]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (f : k ≃+* F)
local notation "V" => equivOfRingEquiv (RingOfIntegers.mapRingEquiv f)
local notation "D" p:arg => adicCompletionCongr p (V p) f (f.valuation_equivOfRingEquiv p)

private theorem artFromReciprocity {A : Type*} [Field A] [Algebra F A]
    {K : IntermediateField F A} (R : RayClassGroup I S ≃* Gal(K/F)) (hR : Reciprocity I S R) :
    IsRayArtinMap I K (R.toMonoidHom.comp (RayClassGroup.mk I S)) :=
  fun v hv Q hQ hQv ↦ (hR v hv Q hQ hQv).2

-- Conjugate both actions by compatible isomorphisms of the global and local fields.
private theorem finiteAction {A : Type*} [Field A] [Algebra F A] [IsAlgClosure F A]
    (K : IntermediateField F A) (hK : IsSignedRayField I S K)
    (p : HeightOneSpectrum (𝓞 k)) (x : (p.adicCompletion k)ˣ) (a : kˣ)
    (ha : IsIdelicAdmissible I S
      (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x))
      (Units.mapEquiv f.toMulEquiv a))
    {B : Type*} [Field B] [Algebra ((V p).adicCompletion F) B]
    [IsAlgClosure ((V p).adicCompletion F) B]
    [Algebra F B] [IsScalarTower F ((V p).adicCompletion F) B] (j : K →ₐ[F] B) :
    ∃ (art : idealsPrimeToLevel I →* Gal(K/F))
      (r : ((V p).adicCompletion F)ˣ → Gal(B/(V p).adicCompletion F)),
      IsRayArtinMap I K art ∧ IsLocalArtinMap (V p) r ∧
      ∀ y, j (art (idelicIdealPrimeTo I
        (IdeleGroup.ofAdicCompletion (𝓞 F) F (V p) (Units.mapEquiv (D p).toMulEquiv x))
        (Units.mapEquiv f.toMulEquiv a)) y) = r (Units.mapEquiv (D p).toMulEquiv x) (j y) := by
  let m := pullModulus I S f
  obtain ⟨g, hg⟩ := rayFieldIso f K hK
  obtain ⟨e, he⟩ := rayEquiv I S f
  let R := e.symm.trans ((rayClassArtinEquiv m).trans (RingEquiv.algAutCongr f g hg))
  have hR : Reciprocity I S R := transport_reciprocity I S f g hg e he
  let C := AlgebraicClosure (p.adicCompletion k)
  let d := D p
  let i := IsAlgClosure.equivOfEquiv B C d.symm
  have hi := IsAlgClosure.equivOfEquiv_algebraMap B C d.symm
  have hv (z) : Valued.v (d.symm z) = Valued.v z := by
    rw [← valued_adicCompletionCongr (f.valuation_equivOfRingEquiv p) (d.symm z)]
    exact congrArg Valued.v (d.apply_symm_apply z)
  have hq : p.asIdeal.absNorm = (V p).asIdeal.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv f)
      (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv f) p)).toEquiv
  obtain ⟨r, hr, ht⟩ := exists_artinLift p
  obtain ⟨s, hs, hsr⟩ := transportLocalArtin d.symm hv hq i hi hr
  refine ⟨R.toMonoidHom.comp (RayClassGroup.mk I S), s,
    artFromReciprocity R hR, hs, fun y ↦ ?_⟩
  let l : rayClassField m →ₐ[k] C := {
    i.toRingHom.comp (j.toRingHom.comp g.toRingHom) with
    commutes' := fun c ↦ by
      suffices i (j (g (algebraMap k (rayClassField m) c))) = algebraMap k C c from this
      rw [hg, j.commutes]
      rw [IsScalarTower.algebraMap_apply F ((V p).adicCompletion F) B, hi,
        ← adicCompletionCongr_algebraMap (f.valuation_equivOfRingEquiv p), RingEquiv.symm_apply_apply,
        ← IsScalarTower.algebraMap_apply] }
  apply i.injective
  have hx : Units.mapEquiv d.symm.toMulEquiv (Units.mapEquiv d.toMulEquiv x) = x :=
    Units.ext (d.symm_apply_apply _)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, R]
  rw [hsr, hx,
    ← classTransport f p x a e he ha, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply, RingEquiv.algAutCongr_apply, rayClassArtinEquiv_apply]
  have h := smallAction p m (isAdmissibleModulus_rayClassField m) x (r x) (ht x) l (g.symm y)
  exact h.trans (congrArg (fun t ↦ r x (i (j t))) (g.apply_symm_apply y))

end

section
open HeightOneSpectrum
variable {F : Type*} [Field F] [NumberField F]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

-- Descend the comparison to the given field, place, local unit and global correction.
private theorem actionAtPlace {A : Type*} [Field A] [Algebra F A] [IsAlgClosure F A]
    (K : IntermediateField F A) (hK : IsSignedRayField I S K)
    (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) (a : Fˣ)
    (ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a)
    {B : Type*} [Field B] [Algebra (v.adicCompletion F) B] [IsAlgClosure (v.adicCompletion F) B]
    [Algebra F B] [IsScalarTower F (v.adicCompletion F) B] (j : K →ₐ[F] B) :
    ∃ (art : idealsPrimeToLevel I →* Gal(K/F))
      (r : (v.adicCompletion F)ˣ → Gal(B/v.adicCompletion F)),
      IsRayArtinMap I K art ∧ IsLocalArtinMap v r ∧
      ∀ y, j (art (idelicIdealPrimeTo I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a) y) =
        r z (j y) := by
  have : Small.{0} F := Module.Finite.small ℚ F
  let k := Shrink.{0} F
  let f : k ≃+* F := Shrink.ringEquiv F
  have : NumberField k := NumberField.of_ringEquiv F _ f.symm
  obtain ⟨p, rfl⟩ := (equivOfRingEquiv (RingOfIntegers.mapRingEquiv f)).surjective v
  let d := adicCompletionCongr _ _ f (f.valuation_equivOfRingEquiv p)
  obtain ⟨x, rfl⟩ := (Units.mapEquiv d.toMulEquiv).surjective z
  obtain ⟨b, rfl⟩ := (Units.mapEquiv f.toMulEquiv).surjective a
  exact finiteAction f K hK p x b ha j

end

end ArtinComparison

section LocalSymbol

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

section

open HeightOneSpectrum
open scoped AdicCompletionExtension

private theorem compatible_algebra_eq [w.asIdeal.LiesOver v.asIdeal] [A : Algebra Kv Lw]
    (hKL : IsCompatibleCompletion v w s) : A = adicCompletionExtensionAlgebra F H v w := by
  have hmap : algebraMap Kv Lw = adicCompletionExtension F H v w := by
    apply IsLocalization.ringHom_ext Ov⁰
    refine RingHom.ext fun a ↦ ?_
    have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
    have hc := (continuous_adicCompletionExtension F H v w).comp
      (continuous_subtypeVal (p := fun t : Kv ↦ t ∈ Ov))
    refine (hKL a).trans (congrFun (hd.equalizer
      (continuous_subtypeVal.comp s.intMap_continuous) hc ?_) a)
    funext b
    simp only [Function.comp_apply, s.intMap_extends]
    exact (adicCompletionExtension_algebraMap F H v w b).symm
  exact Algebra.algebra_ext _ _ (RingHom.congr_fun
    (hmap.trans (algebraMap_adicCompletionExtensionAlgebra F H v w).symm))

include s in
private theorem canonical_adicOrd_norm [w.asIdeal.LiesOver v.asIdeal] (x : Lw) :
    adicOrd v (Algebra.norm Kv x) = localDegree v * adicOrd w x := by
  have := g.unramified w
  have h := TauCeti.normalizedValuationWithZero_norm (K := Kv) x
  rw [normalizedValuationWithZero_adicCompletion, normalizedValuationWithZero_adicCompletion,
    TauCeti.IsUnramified.inertiaDegree_eq_finrank, inv_pow, inv_inj] at h
  have hd : Module.finrank Kv Lw = localDegree v := by
    have hA : adicCompletionExtensionAlgebra F H v w =
        (adicCompletionExtension F H v w).toAlgebra :=
      Algebra.algebra_ext _ _ (RingHom.congr_fun (algebraMap_adicCompletionExtensionAlgebra F H v w))
    rw [hA]
    exact localDegree_eq_finrank s (adicCompletionExtension F H v w)
      (continuous_adicCompletionExtension F H v w) (adicCompletionExtension_coe F H v w)
  rw [adicOrd, adicOrd, h, WithZero.log_pow, hd, nsmul_eq_mul, mul_neg]

end

/-- Paper: Complete Proposition III.2.6.2.1, proof, (III.2.6.2.2), p. 274. For x ∈ L^× the valuation of its norm is
the residue degree times its valuation: v_K(N_{L/K} x) = f v_L(x). -/
theorem adicOrd_norm [Algebra Kv Lw] (hKL : IsCompatibleCompletion v w s) (x : Lw) (hx : x ≠ 0) :
    adicOrd v (Algebra.norm Kv x) = localDegree v * adicOrd w x := by
  have := s.liesOver
  rw [compatible_algebra_eq s hKL]
  exact canonical_adicOrd_norm s (Units.mk0 x hx)

section

open IsLocalRing

-- Lift in the finite algebra generated by the chosen representative.
private theorem residue_torsion_lift (R : Type*) [CommRing R] [HenselianLocalRing R]
    [Finite (ResidueField R)] {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A))
    (y : ResidueField A) (hy : y ≠ 0) :
    ∃ z : A, residue A z = y ∧ IsOfFinOrder z := by
  obtain ⟨a, rfl⟩ := residue_surjective y
  let B := Algebra.adjoin R ({a} : Set A)
  have : Module.Finite R B :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  have : HenselianLocalRing B := TauCeti.HenselianLocalRing.of_isDomain_of_isIntegral R B
  have : IsLocalHom (algebraMap R B) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral R B)).isLocalHom
      fun _ _ h ↦ hi (congrArg B.val h)
  have : Finite (ResidueField B) := Module.finite_of_finite (ResidueField R)
  have : Algebra.IsIntegral B A := Algebra.IsIntegral.tower_top R
  have : IsLocalHom (algebraMap B A) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral B A)).isLocalHom
      (fun _ _ h ↦ Subtype.ext h)
  let b : B := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  have hb : residue B b ≠ 0 := fun h ↦ hy (by
    rw [← show algebraMap B A b = a from rfl, ← ResidueField.algebraMap_residue, h, map_zero])
  let u := Units.mk0 _ hb
  refine ⟨algebraMap B A (TauCeti.teichmuller B u : B), ?_, ?_⟩
  · rw [← ResidueField.algebraMap_residue, TauCeti.residue_teichmuller]
    exact ResidueField.algebraMap_residue b
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.pos_of_ne_zero
      (TauCeti.card_residueField_sub_one_ne_zero B), ?_⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, TauCeti.teichmuller_pow_card_sub_one,
      Units.val_one, map_one]

private theorem residue_iterate {k : Type*} (φ : Lwˣ → k ≃ k)
    (hm : ∀ x y a, φ (x * y) a = φ x (φ y a)) (q : k → k)
    (hq : ∀ x : Lwˣ, adicOrd w (x : Lw) = 1 → ∀ a, φ x a = q a)
    (x : Lwˣ) (n : ℕ) (hn : adicOrd w (x : Lw) = n) (a : k) :
    φ x a = q^[n] a := by
  obtain ⟨p, hp⟩ := w.valuation_exists_uniformizer H
  have hv : Valued.v (algebraMap H Lw p) = WithZero.exp (-1 : ℤ) :=
    (w.valuedAdicCompletion_eq_valuation' p).trans hp
  let π := Units.mk0 (algebraMap H Lw p) ((Valuation.ne_zero_iff Valued.v).mp
    (by rw [hv]; exact WithZero.exp_ne_zero))
  have hπ : adicOrd w (π : Lw) = 1 := by
    rw [adicOrd, Units.val_mk0, hv, WithZero.log_exp, neg_neg]
  have mul (y z : Lwˣ) : adicOrd w ((y * z : Lwˣ) : Lw) =
      adicOrd w (y : Lw) + adicOrd w (z : Lw) := by
    rw [Units.val_mul, adicOrd, adicOrd, adicOrd, map_mul, WithZero.log_mul
      ((Valuation.ne_zero_iff _).mpr y.ne_zero) ((Valuation.ne_zero_iff _).mpr z.ne_zero), neg_add]
  induction n generalizing x with
  | zero =>
    apply (φ π).injective
    rw [← hm, hq _ (by rw [mul, hπ, hn, Nat.cast_zero, add_zero]), hq π hπ]
    rfl
  | succ n ih =>
    have he : π * (x / π) = x := mul_div_cancel _ _
    have h := mul π (x / π)
    rw [he, hn, hπ] at h
    rw [← he, hm, hq π hπ, ih _ (by omega), Function.iterate_succ_apply']

private theorem residue_action_mul {Ω : Type*} [Field Ω] [Algebra Lw Ω]
    [Algebra Rw Ω] [IsScalarTower Rw Lw Ω]
    (recL : Lwˣ → Gal(Ω/Lw)) (hr : IsLocalArtinMap w recL)
    (hi : Function.Injective (algebraMap Rw (integralClosure Rw Ω)))
    (φ : Lwˣ → Equiv.Perm (ResidueField (integralClosure Rw Ω)))
    (act : ∀ (u : Lwˣ) (a : integralClosure Rw Ω),
      φ u (residue _ a) = residue _ (recL u • a))
    (u t : Lwˣ) (a : ResidueField (integralClosure Rw Ω)) :
    φ (u * t) a = φ u (φ t a) := by
  let A := integralClosure Rw Ω
  by_cases ha : a = 0
  · subst a
    have hz (x : Lwˣ) : φ x 0 = 0 := by
      rw [← map_zero (residue A), act, smul_zero]
    rw [hz, hz, hz]
  obtain ⟨z, rfl, hz⟩ := residue_torsion_lift Rw hi a ha
  have hz' : IsOfFinOrder (z : Ω) := by
    obtain ⟨d, hd, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, congrArg (Subalgebra.val A) he⟩
  have : NeZero (orderOf (z : Ω)) := ⟨(orderOf_pos_iff.mpr hz').ne'⟩
  have := (IsPrimitiveRoot.orderOf (z : Ω)).intermediateField_adjoin_isCyclotomicExtension Lw
  let E := IntermediateField.adjoin Lw ({(z : Ω)} : Set Ω)
  rw [act, act, act]
  exact congrArg (residue A) (Subtype.ext ((hr.2 E
    (IsCyclotomicExtension.finite {orderOf (z : Ω)} Lw E)
    (IsCyclotomicExtension.isAbelianGalois {orderOf (z : Ω)} Lw E)).1 u t _
      (IntermediateField.mem_adjoin_simple_self _ _)))

private theorem localArtin_residue {Ω : Type*} [Field Ω] [Algebra Lw Ω]
    (recL : Lwˣ → Gal(Ω/Lw)) (hr : IsLocalArtinMap w recL)
    (x : Lwˣ) (n : ℤ) (hn : adicOrd w (x : Lw) = n) :
    IsResidueFrobeniusPower w (recL x) n := by
  let : Algebra Rw Ω := ((algebraMap Lw Ω).comp (Rw).subtype).toAlgebra
  have : IsScalarTower Rw Lw Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let A := integralClosure Rw Ω
  let e := MulSemiringAction.toRingEquiv Gal(Ω/Lw) A
  let φ := fun u ↦ (ResidueField.mapEquiv (e (recL u))).toEquiv
  have act (u : Lwˣ) (a : A) : φ u (residue A a) = residue A (recL u • a) :=
    ResidueField.map_residue _ _
  have hi : Function.Injective (algebraMap Rw A) := fun _ _ h ↦
    Subtype.ext ((algebraMap Lw Ω).injective (congrArg (Subalgebra.val A) h))
  have mul := residue_action_mul recL hr hi φ act
  have nonunit (a : A) : IsLocalNonunit w (a : Ω) ↔ residue A a = 0 := by
    constructor
    · intro h
      by_contra hnz
      obtain ⟨u, rfl⟩ := (residue_ne_zero_iff_isUnit a).mp hnz
      exact h.2 (↑(u⁻¹ : Aˣ) : A) (congrArg (Subalgebra.val A) u.inv_mul) (u⁻¹ : Aˣ).val.property
    · intro h
      exact ⟨a.property, fun t ht ht' ↦ (residue_ne_zero_iff_isUnit a).mpr
        (IsUnit.of_mul_eq_one_right (⟨t, ht'⟩ : A) (Subtype.ext ht)) h⟩
  have frob (u : Lwˣ) (hu : adicOrd w (u : Lw) = 1) (a : ResidueField A) :
      φ u a = a ^ w.asIdeal.absNorm := by
    obtain ⟨b, rfl⟩ := residue_surjective a
    have h := hr.1 u hu b b.property
    simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one] at h
    rw [act, ← map_pow, ← sub_eq_zero, ← map_sub]
    exact (nonunit _).mp h
  have pos (u : Lwˣ) (d : ℕ) (hd : adicOrd w (u : Lw) = d) (a : ResidueField A) :
      φ u a = a ^ (w.asIdeal.absNorm ^ d) := by
    rw [residue_iterate φ mul _ frob u d hd, pow_iterate]
  intro y hy
  let a : A := ⟨y, hy⟩
  split
  next h =>
    apply (nonunit (recL x • a - a ^ (w.asIdeal.absNorm ^ n.toNat))).mpr
    rw [map_sub, map_pow, ← act, pos x n.toNat (by omega), sub_self]
  next h =>
    have hinv : adicOrd w ((x⁻¹ : Lwˣ) : Lw) = ((-n).toNat : ℤ) := by
      rw [Units.val_inv_eq_inv_val, adicOrd, map_inv₀, WithZero.log_inv]
      rw [adicOrd] at hn
      omega
    have hone (b : ResidueField A) : φ 1 b = b :=
      (φ 1).injective (by rw [← mul, one_mul])
    apply (nonunit (a - (recL x • a) ^ (w.asIdeal.absNorm ^ (-n).toNat))).mpr
    rw [map_sub, map_pow, ← act, ← pos _ _ hinv, ← mul, inv_mul_cancel, hone, sub_self]

end

section

private theorem divisionPoint_mem {Ω : Type*} [Field Ω] [Algebra Lw Ω]
    (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (t : Lw ⊗[Rw] D) :
    P t ∈ localDivisionField M s m Ω := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue Rw) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, U, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  let e : (Polynomial Rw ⧸ Ideal.span {W}) ≃ₐ[Rw] D := hW.algEquivQuotient
  have he : e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (M.divisionIdeal s m) PowerSeries.X := by
    change hW.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {M.divisionSeries s m}) PowerSeries.X
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
      Ideal.quotientEquivAlgOfEq_mk]
  let T := localDivisionField M s m Ω
  let f := (P.toRingHom.comp (Algebra.TensorProduct.includeRight : D →ₐ[Rw] Lw ⊗[Rw] D).toRingHom).comp
    (e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {W})))
  have hx : f Polynomial.X ∈ T := by
    suffices P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X)) ∈ T from this
    rw [he]
    exact IntermediateField.subset_adjoin _ _ ⟨P, rfl⟩
  have key (p : Polynomial Rw) : f p ∈ T := by
    induction p using Polynomial.induction_on with
    | C a =>
      have h1 : (1 : Lw) ⊗ₜ[Rw] (algebraMap Rw D a) = algebraMap Lw (Lw ⊗[Rw] D) (a : Lw) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      have hc : e (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C a)) = algebraMap Rw D a :=
        e.commutes a
      suffices P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C a))) ∈ T from this
      rw [hc, h1, AlgHom.commutes]
      exact T.algebraMap_mem _
    | add p r hp hr => rw [map_add]; exact T.add_mem hp hr
    | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact T.mul_mem h hx
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
  | tmul l d =>
    obtain ⟨x, rfl⟩ := e.surjective d
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs (b : D) : l ⊗ₜ[Rw] b = l • ((1 : Lw) ⊗ₜ[Rw] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs, map_smul, Algebra.smul_def]
    exact T.mul_mem (T.algebraMap_mem l) (key p)

end

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, local Lubin–Tate side. For x ∈ L^×, n = v_L(x)
and u = N_{L/K}(x)/ξ^n ∈ 𝒪_K^×: rec_L(x) acts on G_w[𝔭^m](L̄) as the scalar u⁻¹ mod 𝔭^m (any
a ∈ A with a u ≡ 1 mod 𝔭^m), and on the residue field, hence on the unramified factors
Y_{J,w} and D_{w,S}, as the n-th power of arithmetic Frobenius (multiplication by ξ^n and
translation by δ_v^n, by (8.1.4)).
Deviation: the action on the geometric E_{I,S}-orbits of Z_{I,S,w} is recorded through its
two components; their combination in C_{I,S} is the class of `localSymbol_idelic`, and its
agreement with the global realization is `localSymbol_realization`. -/
theorem localSymbol_galois (Ω : Type*) [Field Ω] [Algebra Lw Ω] [Algebra Kv Lw] [Algebra Kv Ω]
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL) (x : Lwˣ) (n : ℤ)
    (hn : adicOrd w (x : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n))
    (a : 𝓞 F) (ha : algebraMap (𝓞 F) Ov a * u - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ)) :
    (∀ P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, (∀ t, Q t = recL x (P t)) →
      IsScalarDivisionPoint M s m Ω a P Q) ∧
    IsResidueFrobeniusPower w (recL x) n := by
  refine ⟨fun P Q hQ ↦ ?_, localArtin_residue recL hrec x n hn⟩
  have := s.liesOver
  have : FiniteDimensional Kv Lw := by
    rw [compatible_algebra_eq s hKL]
    exact HeightOneSpectrum.adicCompletion_moduleFinite F H v w
  have : IsAlgClosure Kv Ω := ⟨IsAlgClosure.isAlgClosed Lw, Algebra.IsAlgebraic.trans Kv Lw Ω⟩
  obtain ⟨recK, hK⟩ := exists_isLocalArtinMap v (Ω := Ω)
  obtain ⟨hf, hab⟩ := localDivisionField_isAbelianGalois M s m Ω hKL
  let E := (localDivisionField M s m Ω).restrictScalars Kv
  let z := Units.map (Algebra.norm Kv : Lw →* Kv) x
  let b := Units.map (algebraMap Ov Kv).toMonoidHom u
  have hk : ∀ y ∈ localDivisionField M s m Ω, recK (z⁻¹ * b) y = y := by
    apply (localDivisionField_artin_ker M s m Ω hKL ξ hξ recK hK _).mpr
    refine ⟨-n, 1, ?_, by rw [sub_self]; exact Ideal.zero_mem _⟩
    have hb : (b : Kv) = (z : Kv) * algebraMap F Kv (ξ : F) ^ (-n) := hu
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hb, inv_mul_cancel_left₀ z.ne_zero,
      OneMemClass.coe_one, mul_one]
  apply localArtin_unit_divisionPoint M s m Ω hKL recK hK u a ha P Q
  intro t
  have ht := divisionPoint_mem M s m P t
  have hO : ∀ a : Ov, algebraMap Kv Lw (a : Kv) ∈ Rw := fun a ↦ by
    rw [hKL a]
    exact (s.intMap a).property
  rw [hQ, IsLocalArtinMap.norm_functorial hO hK hrec E x _ ht]
  exact ((congrArg (recK z) (hk _ ht)).symm.trans
    (((hK.2 E hf hab).1 z (z⁻¹ * b) _ ht).symm.trans
      (by rw [mul_inv_cancel_left])))

variable {I J : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

section

private theorem localIdele_val (z : Kvˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val =
      (1, FiniteAdeleRing.ofAdicCompletion F v z) := by
  rw [← AdeleRing.ofAdicCompletion_apply]
  rfl

private theorem localIdele_same (z : Kvˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 v = z := by
  classical
  rw [localIdele_val]
  exact Pi.mulSingle_eq_same _ _

private theorem localIdele_real (z : Kvˣ) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  rw [idelicRealPart, localIdele_val]
  exact map_one _

private theorem localIdele_positive (z : Kvˣ) (a : Fˣ) (ha : modulusSigns S a = 1)
    (τ : {τ : InfinitePlace F // τ.IsReal}) (hτ : τ ∈ S) :
    0 < idelicRealPart τ (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) /
      InfinitePlace.embedding_of_isReal τ.property (a : F) := by
  rw [localIdele_real, one_div, inv_pos, ← sign_eq_one_iff]
  exact congrArg (fun t : Signs ↦ (t ⟨τ, hτ⟩ : SignType)) ha

private theorem localLevel_mul {x y : Kv} (hx : IsLevelPrincipalUnit I v x)
    (hy : IsLevelPrincipalUnit I v y) : IsLevelPrincipalUnit I v (x * y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  refine ⟨a * b, rfl, ?_⟩
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact add_mem (Ideal.mul_mem_left _ _ hb) ha

private theorem localNorm_principal (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (n : ℤ) :
    FractionalIdeal.mk0 F (primeIdeal v) ^ ((localDegree v : ℤ) * n) =
      toPrincipalIdeal (𝓞 F) F (ξF ^ n) := by
  obtain ⟨η, hη, hspan⟩ := normParameter_descends c v
  have heq := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hξ.trans hη.symm)
  rw [zpow_mul, zpow_natCast, ← map_pow, map_zpow]
  congr 1
  apply Units.ext
  rw [FractionalIdeal.coe_mk0, SubmonoidClass.coe_pow, localDegree_eq_orderOf_sigma g v,
    coe_toPrincipalIdeal, hξF, heq, RingOfIntegers.coe_eq_algebraMap,
    ← FractionalIdeal.coeIdeal_span_singleton, hspan]
  rfl

private theorem localSymbol_at_level (hv : v.asIdeal ∣ I.val)
    (t : Fˣ) (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (r : Signs) (ht : HasSignedResidue I S t b r) (u : Ovˣ)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v) :
    IsLevelPrincipalUnit I v (((u : Ov) : Kv) * algebraMap F Kv (t : F)) := by
  obtain ⟨⟨x, d, hd, hdu, hx, hxb⟩, -⟩ := ht
  have hb0 : b' ≠ 0 := by
    intro h
    have hm : IsUnit (Ideal.Quotient.mk v.asIdeal b') := by
      rw [← Ideal.Quotient.factor_mk (Ideal.le_of_dvd hv), hb']
      exact b.isUnit.map _
    rw [h, map_zero] at hm
    exact not_isUnit_zero hm
  have hb0F : (b' : F) ≠ 0 := by exact_mod_cast hb0
  let B := Units.mk0 (b' : F) hb0F
  have hq : IsLevelPrincipalUnit I v (algebraMap F Kv ((t / B : Fˣ) : F)) := by
    refine (rayCongruence_iff_local I (t / B)).mp
      ⟨x, b' * d, mul_ne_zero hb0 hd, ?_, ?_, ?_⟩ ⟨v, hv⟩
    · rw [map_mul, hb']
      exact b.isUnit.mul hdu
    · rw [hx, Units.val_div_eq_div_val, Units.val_mk0,
        show ((b' * d : 𝓞 F) : F) = (b' : F) * d from rfl, ← mul_assoc,
        div_mul_cancel₀ _ hb0F]
    · rw [← Ideal.Quotient.eq, hxb, map_mul, hb']
  have hu : IsLevelPrincipalUnit I v (algebraMap F Kv (b' : F) * ((u : Ov) : Kv)) :=
    ⟨algebraMap (𝓞 F) Ov b' * u, rfl, hbv⟩
  have h := localLevel_mul hu hq
  rw [Units.val_div_eq_div_val, Units.val_mk0, map_div₀, mul_comm (algebraMap F Kv (b' : F)),
    mul_assoc, mul_div_cancel₀ _ ((map_ne_zero _).mpr hb0F)] at h
  exact h

private theorem localSymbol_away (hI : I = primeIdeal v ^ (m : ℕ) * J)
    (ξ : 𝓞 F) (hξu : IsUnit (Ideal.Quotient.mk J.val ξ))
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (n : ℤ)
    (t : Fˣ) (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (r : Signs) (ht : HasSignedResidue I S t b r)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat))
    (p : HeightOneSpectrum (𝓞 F)) (hp : p.asIdeal ∣ I.val) (hne : p ≠ v) :
    IsLevelPrincipalUnit I p (algebraMap F (p.adicCompletion F) ((t / ξF ^ n : Fˣ) : F)) := by
  have hval : I.val = v.asIdeal ^ (m : ℕ) * J.val := by rw [hI]; rfl
  have hn : ¬ p.asIdeal ∣ v.asIdeal ^ (m : ℕ) := fun h ↦ hne
    (HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.isPrime.ne_top
      (Ideal.le_of_dvd (p.prime.dvd_of_dvd_pow h))).symm)
  have hpJ := (p.prime.dvd_mul.mp (hval ▸ hp)).resolve_left hn
  have hle : I.val ≤ J.val := by rw [hval]; exact Ideal.mul_le_right
  have he : localLevelIdeal I p = localLevelIdeal J p := by
    have hf := FiniteMultiplicity.of_prime_left p.prime (nonZeroDivisors.ne_zero I.property)
    rw [hval] at hf
    rw [localLevelIdeal, localLevelIdeal, hval, multiplicity_mul p.prime hf,
      multiplicity_eq_zero_of_not_dvd hn, zero_add]
  obtain ⟨⟨x, d, hd, hdu, hx, hxb⟩, -⟩ := ht
  have hξ0 : ξ ≠ 0 := fun h ↦ ξF.ne_zero (by rw [hξF, h]; rfl)
  rw [IsLevelPrincipalUnit, he]
  refine (rayCongruence_iff_local J (t / ξF ^ n)).mp
    ⟨x * ξ ^ (-n).toNat, d * ξ ^ n.toNat, mul_ne_zero hd (pow_ne_zero _ hξ0), ?_, ?_, ?_⟩ ⟨p, hpJ⟩
  · rw [map_mul, map_pow, ← Ideal.Quotient.factor_mk hle d]
    exact (hdu.map _).mul (hξu.pow _)
  · have hk : (ξF : F) ^ n * (ξ : F) ^ (-n).toNat = (ξ : F) ^ n.toNat := by
      rw [← hξF, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ξF.ne_zero,
        show n + ↑(-n).toNat = (n.toNat : ℤ) by omega]
    simp only [map_mul, map_pow, hx, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
    rw [← hk]
    field_simp [ξF.ne_zero]
  · have hxd := congrArg (Ideal.Quotient.factor hle) (hxb.trans
      (congrArg (· * Ideal.Quotient.mk I.val d) hb'.symm))
    rw [Ideal.Quotient.factor_mk, map_mul, Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk] at hxd
    rw [← Ideal.Quotient.eq, map_mul, map_mul, hxd, ← hbJ, map_mul]
    ac_rfl

end

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, and its proof, p. 30, formal idelic side. Let
I = 𝔭^m J with (𝔭, J) = 1 and let z ∈ K^× with v_K(z) = f n (for instance z = N_{L/K} x with
n = v_L(x), by (8.2.2)), u = z/ξ^n ∈ 𝒪_K^×. The formal idelic action (6.3.3) of the idèle
supported at v with component z is the class
[(u⁻¹ mod 𝔭^m, ξ^n mod J, δ_v^n)] ∈ C_{I,S}, δ_v = sgn_S(ξ): here b ∈ (A/I)^× is the Chinese
remainder residue with lift b' ≡ u⁻¹ mod 𝔭^m and b' ξ^{-n} ≡ 1 mod J. -/
theorem localSymbol_idelic (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (z : Kvˣ) (n : ℤ) (hn : adicOrd v (z : Kv) = localDegree v * n)
    (u : Ovˣ) (hu : ((u : Ov) : Kv) = (z : Kv) * algebraMap F Kv (ξ : F) ^ (-n))
    (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat)) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) =
      residueOrbitAction M places (QuotientGroup.mk (b, modulusSigns S ξF ^ n)) := by
  classical
  have hv : v.asIdeal ∣ I.val := by
    rw [hI]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ m.ne_zero) _
  obtain ⟨t, ht⟩ := exists_hasSignedResidue I S b (modulusSigns S ξF ^ n)
  let a := (t / ξF ^ n)⁻¹
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a := by
    refine ⟨fun p hp ↦ ?_, localIdele_positive z a ?_⟩
    · rw [show (a : F)⁻¹ = ((t / ξF ^ n : Fˣ) : F) by
        rw [← Units.val_inv_eq_inv_val]; exact congrArg Units.val (inv_inv _)]
      by_cases he : p = v
      · subst p
        have h := localSymbol_at_level hv t b b' hb' _ ht u hbv
        rw [localIdele_same, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
          map_div₀, map_zpow₀, div_eq_mul_inv, mul_comm (algebraMap F Kv (t : F)),
          ← mul_assoc, hξF, ← zpow_neg, ← hu]
        exact h
      · have hp1 : (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 p = 1 := by
          rw [localIdele_val]
          exact Pi.mulSingle_eq_of_ne he _
        rw [hp1, one_mul]
        exact localSymbol_away m hI ξ (normParameter_residue_signs c v J hJ S ξ hξ 1).1
          ξF hξF n t b b' hb' _ ht hbJ p hp he
    · dsimp only [a]
      rw [map_inv, map_div, map_zpow, ht.2, div_self', inv_one]
  have hval : idelicIdealPrimeTo I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a =
      ⟨_, ht.mem_idealsPrimeToLevel⟩ := by
    apply Subtype.ext
    dsimp only [idelicIdealPrimeTo, a]
    rw [idelicIdeal_level v hv z _ ha, hn, localNorm_principal ξ hξ ξF hξF,
      map_inv, inv_inv, map_div, mul_comm, div_mul_cancel]
  rw [idelicAction_apply M places _ a ha, hval, formalIdealAction_principal M places t b _ ht]

section

-- For the norm idèle, the principal correction used in localSymbol_idelic produces
-- the principal ideal of a lift with precisely the desired residues and signs.
private theorem symbolCorrection
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    (z : Kvˣ) (n : ℤ) (hnorm : adicOrd v (z : Kv) = localDegree v * n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = (z : Kv) * algebraMap F Kv (ξ : F) ^ (-n))
    (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat))
    (t : Fˣ) (ht : HasSignedResidue I S t b (modulusSigns S ξF ^ n)) :
    ∃ a : Fˣ, IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a ∧
      idelicIdealPrimeTo I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a =
        ⟨_, ht.mem_idealsPrimeToLevel⟩ := by
  classical
  have hv : v.asIdeal ∣ I.val := by
    rw [hI]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ m.ne_zero) _
  let a := (t / ξF ^ n)⁻¹
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a := by
    refine ⟨fun p hp ↦ ?_, localIdele_positive z a ?_⟩
    · rw [show (a : F)⁻¹ = ((t / ξF ^ n : Fˣ) : F) by
        rw [← Units.val_inv_eq_inv_val]; exact congrArg Units.val (inv_inv _)]
      by_cases he : p = v
      · subst p
        have h := localSymbol_at_level hv t b b' hb' _ ht u hbv
        rw [localIdele_same, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
          map_div₀, map_zpow₀, div_eq_mul_inv, mul_comm (algebraMap F Kv (t : F)),
          ← mul_assoc, hξF, ← zpow_neg, ← hu]
        exact h
      · have hp1 : (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 p = 1 := by
          rw [localIdele_val]
          exact Pi.mulSingle_eq_of_ne he _
        rw [hp1, one_mul]
        exact localSymbol_away m hI ξ (normParameter_residue_signs c v J hJ S ξ hξ 1).1
          ξF hξF n t b b' hb' _ ht hbJ p hp he
    · dsimp only [a]
      rw [map_inv, map_div, map_zpow, ht.2, div_self', inv_one]
  refine ⟨a, ha, Subtype.ext ?_⟩
  dsimp only [idelicIdealPrimeTo, a]
  rw [idelicIdeal_level v hv z _ ha, hnorm, localNorm_principal ξ hξ ξF hξF,
    map_inv, inv_inv, map_div, mul_comm, div_mul_cancel]

end

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, global Galois realization side. The action of
rec_L(x) agrees with the restriction to L of the signed global ray action: for a realization
ρ_{I,S} : Gal(Ω_H/H) → C_{I,S} (Section 7) and an H-embedding j : Ω_H ↪ Ω of an algebraic
closure of H into one of L = H_w, if σ ∈ Gal(Ω_H/H) is the restriction of rec_L(x) along j,
then ρ_{I,S}(σ) = [(u⁻¹ mod 𝔭^m, ξ^n mod J, δ_v^n)] ∈ C_{I,S}, with n = v_L(x),
u = N_{L/K}(x)/ξ^n and b ∈ (A/I)^× the Chinese remainder residue of `localSymbol_idelic`.
(The proof uses global–local Artin compatibility, [10, Ch. VI].) -/
theorem localSymbol_realization {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
    (Ω : Type*) [Field Ω] [Algebra Lw Ω] [Algebra Kv Lw] [Algebra Kv Ω]
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] [Algebra H Ω] [IsScalarTower H Lw Ω]
    (j : ΩH →ₐ[H] Ω) (hKL : IsCompatibleCompletion v w s)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL)
    (x : Lwˣ) (n : ℤ) (hn : adicOrd w (x : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n))
    (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat))
    {ρ : Gal(ΩH/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (σ : Gal(ΩH/H)) (hσ : ∀ y : ΩH, j (σ y) = recL x (j y)) :
    ρ σ = QuotientGroup.mk (b, modulusSigns S ξF ^ n) := by
  let z := Units.map (Algebra.norm Kv : Lw →* Kv) x
  have hnorm : adicOrd v (z : Kv) = localDegree v * n := by
    rw [show (z : Kv) = Algebra.norm Kv (x : Lw) from rfl, adicOrd_norm s hKL _ x.ne_zero, hn]
  obtain ⟨t, ht⟩ := exists_hasSignedResidue I S b (modulusSigns S ξF ^ n)
  obtain ⟨a, ha, hval⟩ := symbolCorrection m hI hJ ξ hξ ξF hξF z n hnorm u hu b b' hb' hbv hbJ t ht
  let : Algebra F ΩH := Algebra.compHom ΩH (algebraMap F H)
  have : IsScalarTower F H ΩH := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure F ΩH := IsAlgClosure.ofAlgebraic F H ΩH
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F H)
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have := s.liesOver
  have : FiniteDimensional Kv Lw := by
    rw [compatible_algebra_eq s hKL]
    exact HeightOneSpectrum.adicCompletion_moduleFinite F H v w
  have : IsAlgClosure Kv Ω := IsAlgClosure.ofAlgebraic Kv Lw Ω
  have : IsScalarTower F Kv Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro y
    rw [IsScalarTower.algebraMap_apply F H Ω, IsScalarTower.algebraMap_apply H Lw Ω,
      IsScalarTower.algebraMap_apply Kv Lw Ω]
    congr 1
    rw [compatible_algebra_eq s hKL, HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact (HeightOneSpectrum.adicCompletionExtension_coe F H v w y).symm
  let L := realizationField ρ
  let K := L.restrictScalars F
  have hK : IsSignedRayField I S K := hρ.isSignedRayField
  have : FiniteDimensional F K := hK.1
  have : IsAbelianGalois F K := hK.2.1
  obtain ⟨e, he, he'⟩ := hρ.exists_artinEquiv
  let i : K →ₐ[F] Ω := (j.restrictScalars F).comp K.val
  obtain ⟨art, r, hart, hr, hact⟩ := ArtinComparison.actionAtPlace K hK v z a ha i
  obtain ⟨E, hf, hab, hE⟩ := ArtinComparison.localLayer (K := Kv) i
  have hO : ∀ t : Ov, algebraMap Kv Lw (t : Kv) ∈ Rw := fun t ↦ by
    rw [hKL t]
    exact (s.intMap t).property
  rw [hval] at hact
  apply e.injective
  ext y
  rw [he σ y, he' art hart t b _ ht y]
  apply j.injective
  let t' : K := ⟨y.val, y.property⟩
  exact (hσ y).trans ((IsLocalArtinMap.norm_functorial hO hr hrec E x _ (hE t')).trans
    (hact t').symm)

end LocalSymbol

section LocalSymbolWitness

local notation "Kp" v => HeightOneSpectrum.adicCompletion ℚ v
local notation "Zp" v => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

section

private theorem completionValuation {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    Valued.v (algebraMap K (v.adicCompletion K) (a : K)) = v.intValuation a := by
  change Valued.v (↑((a : 𝓞 K) : K) : v.adicCompletion K) = _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]

private theorem rationalThreeData :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v), v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
        IsCompatibleCompletion v v s ∧
        algebraMap (𝓞 ℚ) (𝓞 ℚ) 3 = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
        adicOrd v (3 : Kp v) = 1 := by
  obtain ⟨g, c, hc, -⟩ := rationalExample
  let p : Ideal (𝓞 ℚ) := Ideal.span {3}
  have hp : p.absNorm = 3 := by
    suffices (Ideal.span {((3 : ℕ) : 𝓞 ℚ)}).absNorm = 3 from this
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hpr : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hp]; exact Nat.prime_three)
  have hne : p ≠ ⊥ := fun h ↦ (by decide : (0 : ℕ) ≠ 3) (by rwa [h, Ideal.absNorm_bot] at hp)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨p, hpr, hne⟩
  have hv : v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := rfl
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s⟩ := localGround_nonempty g hw
  refine ⟨g, c, v, s, hv, ?_, ?_, ?_⟩
  · intro a
    have h : s.intMap a = a := by
      refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := ℚ)).equalizer
        s.intMap_continuous continuous_id ?_) a
      funext b
      have he (f : 𝓞 ℚ →+* 𝓞 ℚ) : f b = b := by
        obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective b
        have hn : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := by
          apply Rat.ringOfIntegersEquiv.injective
          rw [RingEquiv.apply_symm_apply, map_intCast, Int.cast_id]
        rw [hn, map_intCast]
      rw [Function.comp_apply, s.intMap_extends, he]
      rfl
    rw [h, Algebra.algebraMap_self_apply]
  · have hσ : g.sigma (primeIdeal v) = 1 := Subsingleton.elim _ _
    have hπ : c.pi v = 3 := by rw [hc, show v.asIdeal.absNorm = 3 from hp, Nat.cast_ofNat]
    simp only [normParameter, hσ, orderOf_one,
      Finset.range_one, Finset.prod_singleton, hπ, map_ofNat]
  · have hval := completionValuation v 3
    rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v
        (show (3 : 𝓞 ℚ) ≠ 0 from fun h ↦ v.ne_bot (by rw [hv, h, Ideal.span_singleton_zero])),
      ← hv, multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot),
      Nat.cast_one] at hval
    rw [adicOrd, hval, WithZero.log_exp, neg_neg]

private theorem thirteenClass (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(15 : 𝓞 ℚ)}) :
    ∃ b : (𝓞 ℚ ⧸ I.val)ˣ, Ideal.Quotient.mk I.val 13 = b ∧
      ∀ t : AllReal → SignTypeˣ, (QuotientGroup.mk (b, t) : SignedResidueClass I AllReal) ≠ 1 := by
  have hu : IsUnit (Ideal.Quotient.mk I.val 13) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val 7)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, hI,
      Ideal.mem_span_singleton]
    exact ⟨6, by norm_num⟩
  refine ⟨hu.unit, hu.unit_spec.symm, fun t h ↦ ?_⟩
  obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff (N := (signedUnitHom I AllReal).range) _).mp h
  have he' : Ideal.Quotient.mk I.val (e : 𝓞 ℚ) = Ideal.Quotient.mk I.val 13 :=
    (congrArg (fun p : (𝓞 ℚ ⧸ I.val)ˣ × (AllReal → SignTypeˣ) ↦ p.1.val) he).trans hu.unit_spec
  rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv,
    map_sub, map_ofNat, map_ofNat] at he'
  rcases Int.units_eq_one_or (Units.map Rat.ringOfIntegersEquiv.toMonoidHom e) with h | h
  · rw [show Rat.ringOfIntegersEquiv e = 1 from congrArg Units.val h] at he'
    norm_num at he'
  · rw [show Rat.ringOfIntegersEquiv e = -1 from congrArg Units.val h] at he'
    norm_num at he'

private theorem thirteenLocal (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)})
    (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(15 : 𝓞 ℚ)}) :
    algebraMap (𝓞 ℚ) (Zp v) 13 * ((1 : (Zp v)ˣ) : Zp v) - 1 ∈ localLevelIdeal I v := by
  have hm : multiplicity v.asIdeal I.val ≤ 1 := by
    refine Nat.lt_succ_iff.mp (((FiniteMultiplicity.of_prime_left v.prime
      (nonZeroDivisors.ne_zero I.property)).multiplicity_lt_iff_not_dvd).mpr ?_)
    rw [hv, hI, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_pow, map_ofNat, map_ofNat]
    norm_num
  rw [Units.val_one, mul_one, ← map_one (algebraMap (𝓞 ℚ) (Zp v)), ← map_sub]
  apply Ideal.mem_map_of_mem
  apply Ideal.pow_le_pow_right hm
  rw [pow_one, hv, Ideal.mem_span_singleton]
  exact ⟨4, by norm_num⟩

end

/-- Paper: Complete Proposition III.2.6.2.1, p. 274. Joint non-vacuity of the hypotheses of
`localSymbol_realization`, with a non-trivial value: over F = H = ℚ with v = w = (3),
J = (5), I = (15) = (3)(5), S = {∞}, ξ = 3, x = 3 ∈ ℚ_3^× (n = 1, u = 1), b' = 13 and ρ the
cyclotomic character mod 15, the class ρ(σ) = [(13 mod 15, +1)] is non-trivial in
C_{15,{∞}}, since E_{15,{∞}} = {(1, +1), (14, −1)}. -/
theorem localSymbol_realization_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v) (I J : (Ideal (𝓞 ℚ))⁰)
      (_ : Algebra ℚ (AlgebraicClosure (Kp v)))
      (_ : IsScalarTower ℚ (Kp v) (AlgebraicClosure (Kp v)))
      (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Kp v))
      (ξ : 𝓞 ℚ) (ξF : ℚˣ)
      (recL : (Kp v)ˣ → (AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v)))
      (x : (Kp v)ˣ) (u : (Zp v)ˣ) (b : (𝓞 ℚ ⧸ I.val)ˣ) (b' : 𝓞 ℚ)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass I AllReal)
      (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      J.val = Ideal.span {(5 : 𝓞 ℚ)} ∧
      I = primeIdeal v ^ (1 : ℕ+).val * J ∧ ¬ v.asIdeal ∣ J.val ∧
      IsCompatibleCompletion v v s ∧
      algebraMap (𝓞 ℚ) (𝓞 ℚ) ξ = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      (ξF : ℚ) = ξ ∧
      IsLocalArtinMap v recL ∧
      adicOrd v (x : Kp v) = 1 ∧
      ((u : Zp v) : Kp v) = Algebra.norm (Kp v) (x : Kp v) * algebraMap ℚ (Kp v) (ξ : ℚ) ^ (-1 : ℤ) ∧
      Ideal.Quotient.mk I.val b' = b ∧
      algebraMap (𝓞 ℚ) (Zp v) b' * u - 1 ∈ localLevelIdeal I v ∧
      Ideal.Quotient.mk J.val (b' * ξ ^ (-1 : ℤ).toNat) = Ideal.Quotient.mk J.val (ξ ^ (1 : ℤ).toNat) ∧
      IsSignedRealization I AllReal g ρ ∧
      (∀ y : AlgebraicClosure ℚ, j (σ y) = recL x (j y)) ∧
      ρ σ ≠ 1 := by
  obtain ⟨g, c, v, s, hv, hKL, hξ, hn⟩ := rationalThreeData
  let J : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {5}, mem_nonZeroDivisors_of_ne_zero
    (fun h ↦ (by decide : (5 : ℤ) ≠ 0) (by
      have hh := congrArg Rat.ringOfIntegersEquiv (Ideal.span_singleton_eq_bot.mp h)
      rwa [map_ofNat, map_zero] at hh))⟩
  have hJ : J.val = Ideal.span {(5 : 𝓞 ℚ)} := rfl
  have hcop : ¬ v.asIdeal ∣ J.val := by
    rw [hv, hJ, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_ofNat, map_ofNat]
    norm_num
  let I := primeIdeal v ^ (1 : ℕ+).val * J
  have hI : I.val = Ideal.span {(15 : 𝓞 ℚ)} := by
    suffices v.asIdeal ^ 1 * J.val = Ideal.span {(15 : 𝓞 ℚ)} from this
    rw [pow_one, hv, hJ, Ideal.span_singleton_mul_span_singleton]
    norm_num
  obtain ⟨b, hb, hne⟩ := thirteenClass I hI
  have hbJ : Ideal.Quotient.mk J.val (13 * 3 ^ (-1 : ℤ).toNat) =
      Ideal.Quotient.mk J.val (3 ^ (1 : ℤ).toNat) := by
    rw [Ideal.Quotient.eq, hJ, Ideal.mem_span_singleton]
    exact ⟨2, by norm_num⟩
  let ξF := Units.mk0 (3 : ℚ) (by norm_num)
  have hξF : (ξF : ℚ) = ((3 : 𝓞 ℚ) : ℚ) := by rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]; rfl
  let : Algebra ℚ (Kp v) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let x := Units.mk0 (3 : Kp v) (by norm_num)
  have hu : (((1 : (Zp v)ˣ) : Zp v) : Kp v) =
      Algebra.norm (Kp v) (x : Kp v) * algebraMap ℚ (Kp v) ((3 : 𝓞 ℚ) : ℚ) ^ (-1 : ℤ) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat, Algebra.norm_self,
      MonoidHom.id_apply, zpow_neg_one, show (x : Kp v) = 3 from rfl,
      mul_inv_cancel₀ (by norm_num : (3 : Kp v) ≠ 0)]
    rfl
  let Ω := AlgebraicClosure (Kp v)
  have hTower : IsScalarTower ℚ (Kp v) Ω := IsScalarTower.of_algebraMap_eq fun r ↦
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ Ω)
      ((algebraMap (Kp v) Ω).comp (algebraMap ℚ (Kp v)))) r
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization I AllReal (Ω := AlgebraicClosure ℚ) g
  obtain ⟨recL, hrec⟩ := exists_isLocalArtinMap v (Ω := Ω)
  let j : AlgebraicClosure ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) Ω :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  let σ := ((recL x).restrictScalars ℚ).restrictNormal (AlgebraicClosure ℚ)
  have hσ : ∀ y, j (σ y) = recL x (j y) :=
    ((recL x).restrictScalars ℚ).restrictNormal_commutes (AlgebraicClosure ℚ)
  have hloc := thirteenLocal v hv I hI
  refine ⟨g, c, v, s, I, J, inferInstanceAs (Algebra ℚ Ω), hTower, j, 3, ξF, recL, x, 1, b, 13, ρ, σ, hv, hJ, rfl, hcop,
    hKL, hξ, hξF, hrec, hn, hu, hb, hloc, hbJ, hρ, hσ, ?_⟩
  rw [localSymbol_realization (c := c) (I := I) (J := J) s 1 Ω j hKL rfl hcop 3 hξ ξF hξF
    recL hrec x 1 hn 1 hu b 13 hb hloc hbJ hρ σ hσ]
  exact hne _

end LocalSymbolWitness

section PrimePower

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The positive units E^+_S = {e ∈ A^× : sgn_S(e) = 1}. -/
@[expose] def positiveUnits : Subgroup (𝓞 F)ˣ :=
  (unitSignHom S).ker

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. Membership in E^+_S. -/
theorem mem_positiveUnits_iff (e : (𝓞 F)ˣ) : e ∈ positiveUnits S ↔ unitSignHom S e = 1 :=
  MonoidHom.mem_ker

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The sign image Γ_S = sgn_S(A^×) ⊆ Σ_S. -/
@[expose] def unitSignImage : Subgroup Signs :=
  (unitSignHom S).range

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. Membership in Γ_S. -/
theorem mem_unitSignImage_iff (t : Signs) : t ∈ unitSignImage S ↔ ∃ e : (𝓞 F)ˣ, unitSignHom S e = t :=
  MonoidHom.mem_range

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The image of E^+_S in U = (A/𝔭^m)^× is the
subgroup `positiveUnitResidues` of (7.2.5). -/
theorem positiveUnits_map_eq (I : (Ideal (𝓞 F))⁰) :
    (positiveUnits S).map (Units.map (Ideal.Quotient.mk I.val).toMonoidHom) =
      positiveUnitResidues I S :=
  rfl

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} (m : ℕ+) {I : (Ideal (𝓞 F))⁰}
variable (places : DivisionPlaces H I S)

local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

section

private theorem localIdele_generator (hv : v.asIdeal ∣ I.val) (z : Kvˣ)
    (hz : idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1) :
    ∃ a : Fˣ, toPrincipalIdeal (𝓞 F) F a =
        FractionalIdeal.mk0 F (primeIdeal v) ^ adicOrd v (z : Kv) ∧
      modulusSigns S a = 1 ∧ IsLevelPrincipalUnit I v ((z : Kv) * algebraMap F Kv (a : F)⁻¹) := by
  obtain ⟨a, ha⟩ := exists_isIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z)
  rw [idelicAction_apply M places _ a ha, ← MonoidHom.mem_ker, formalIdealAction_ker,
    mem_rayPrincipalSubgroup_iff] at hz
  obtain ⟨y, hy, hpos, hcong⟩ := isRayPrincipal_inv I S hz
  refine ⟨a / y, ?_, ?_, ?_⟩
  · dsimp only [idelicIdealPrimeTo] at hy
    rw [map_div, hy, idelicIdeal_level v hv z a ha, div_eq_mul_inv, inv_inv, mul_comm,
      mul_assoc, inv_mul_cancel, mul_one]
  · have has : modulusSigns S a = 1 := by
      funext τ
      apply Units.ext
      have h := ha.2 τ.val τ.property
      rw [localIdele_real, one_div, inv_pos] at h
      exact sign_pos h
    have hys : modulusSigns S y = 1 := by
      funext τ
      exact Units.ext (sign_pos (hpos τ.val τ.property))
    rw [map_div, has, hys, div_one]
  · have hv' := ha.1 v hv
    rw [localIdele_same] at hv'
    have hy' : IsLevelPrincipalUnit I v (algebraMap F Kv (y : F)) :=
      (rayCongruence_iff_local I y).mp hcong ⟨v, hv⟩
    rw [Units.val_div_eq_div_val, inv_div, div_eq_mul_inv, mul_comm (y : F), map_mul, ← mul_assoc]
    exact localLevel_mul hv' hy'

private theorem localIdele_trivial_of_generator (hv : v.asIdeal ∣ I.val) (z : Kvˣ)
    (a : Fˣ) (ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a)
    (k : ℤ) (hk : toPrincipalIdeal (𝓞 F) F a = FractionalIdeal.mk0 F (primeIdeal v) ^ k) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  have he := idelicIdeal_level v hv z a ha
  rw [hk, ← zpow_sub] at he
  have hc := (idelicIdeal_count I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a).1 v hv
  rw [he, Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
    show (primeIdeal v).val = v.asIdeal from rfl, FractionalIdeal.count_self, mul_one] at hc
  rw [hc, zpow_zero] at he
  have h1 : idelicIdealPrimeTo I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a = 1 :=
    Subtype.ext he
  rw [idelicAction_apply M places _ a ha, h1, map_one]

private theorem localIdele_generator_form (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (a : Fˣ) (n : ℤ)
    (ha : toPrincipalIdeal (𝓞 F) F a = FractionalIdeal.mk0 F (primeIdeal v) ^ n) :
    ∃ (k : ℤ) (e : (𝓞 F)ˣ), ξF ^ k * Units.map (algebraMap (𝓞 F) F).toMonoidHom e = a := by
  have hclass : ClassGroup.mk F (toPrincipalIdeal (𝓞 F) F a) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨⟨_, rfl⟩⟩
  rw [ha, map_zpow, ClassGroup.mk_mk0] at hclass
  obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hclass
  have hk' : n = (localDegree v : ℤ) * k := hk
  rw [hk', localNorm_principal ξ hξ ξF hξF] at ha
  symm at ha
  rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
    FractionalIdeal.spanSingleton_eq_spanSingleton] at ha
  obtain ⟨e, he⟩ := ha
  refine ⟨k, e, ?_⟩
  rw [mul_comm]
  apply Units.ext
  rw [← he, Units.val_mul, Units.smul_def, Algebra.smul_def, Units.coe_map]
  rfl

private theorem localIdele_unit_principal (e : (𝓞 F)ˣ) :
    toPrincipalIdeal (𝓞 F) F (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) = 1 := by
  rw [← map_one (toPrincipalIdeal (𝓞 F) F), toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
    FractionalIdeal.spanSingleton_eq_spanSingleton]
  refine ⟨e⁻¹, ?_⟩
  rw [Units.smul_def, Algebra.smul_def, Units.coe_map, Units.val_one]
  exact (map_mul (algebraMap (𝓞 F) F) _ _).symm.trans (by rw [Units.inv_mul, map_one])

end

/-- Paper: Complete Lemma III.2.6.3.1, (III.2.6.3.1)–(III.2.6.3.2), pp. 274, 275. For I = 𝔭^m the kernel of the signed ray
character on idèles supported at v: the idèle with component z ∈ K^× at v acts trivially
under (6.3.3) exactly when z = ξ^k e h with k ∈ ℤ, e ∈ A^×, h ∈ 1 + 𝔭^m 𝒪_K and
δ_v^k sgn_S(e) = 1, where δ_v = sgn_S(ξ). -/
theorem idelicAction_primePower_ker (hI : I = primeIdeal v ^ (m : ℕ)) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (z : Kvˣ) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 ↔
      ∃ (k : ℤ) (e : (𝓞 F)ˣ) (h : Ov), (z : Kv) =
          algebraMap F Kv (ξ : F) ^ k * algebraMap F Kv ((e : 𝓞 F) : F) * (h : Kv) ∧
        h - 1 ∈ localLevelIdeal I v ∧ modulusSigns S ξF ^ k * unitSignHom S e = 1 := by
  have hv : v.asIdeal ∣ I.val := by
    rw [hI]
    exact dvd_pow_self _ m.ne_zero
  let E := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  have heval (k : ℤ) (e : (𝓞 F)ˣ) :
      algebraMap F Kv ((ξF ^ k * E e : Fˣ) : F) =
        algebraMap F Kv (ξ : F) ^ k * algebraMap F Kv ((e : 𝓞 F) : F) := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hξF]
    rfl
  have hsign (k : ℤ) (e : (𝓞 F)ˣ) :
      modulusSigns S (ξF ^ k * E e) = modulusSigns S ξF ^ k * unitSignHom S e := by
    rw [map_mul, map_zpow]
    rfl
  constructor
  · intro hz
    obtain ⟨a, ha, hs, h, hh, hh1⟩ := localIdele_generator S M places hv z hz
    obtain ⟨k, e, heq⟩ := localIdele_generator_form ξ hξ ξF hξF a _ ha
    refine ⟨k, e, h, ?_, hh1, by rw [← hsign, heq, hs]⟩
    rw [← heval, heq, hh, map_inv₀, mul_comm (algebraMap F Kv (a : F)), mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero _).mpr a.ne_zero), mul_one]
  · rintro ⟨k, e, h, hz, hh, hs⟩
    refine localIdele_trivial_of_generator S M places hv z (ξF ^ k * E e) ?_
      (localDegree v * k) ?_
    · refine ⟨fun p hp ↦ ?_, localIdele_positive z _ ((hsign k e).trans hs)⟩
      rw [hI] at hp
      have heq : p = v := HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.isPrime.ne_top
        (Ideal.le_of_dvd (p.prime.dvd_of_dvd_pow hp))).symm
      subst p
      refine ⟨h, ?_, hh⟩
      rw [localIdele_same, hz, ← heval, map_inv₀, mul_comm _ (h : Kv), mul_assoc,
        mul_inv_cancel₀ ((map_ne_zero _).mpr (ξF ^ k * E e).ne_zero), mul_one]
    · rw [map_mul, localNorm_principal ξ hξ ξF hξF, localIdele_unit_principal, mul_one]

end PrimePower

-- TauCeti works over small number fields. Transport the splitting test as in
-- PointField.KroneckerWeber, here just for a modulus supported at real places.
section

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {B Ω : Type*} [Field B] [NumberField B] [Field Ω] [Algebra B Ω] [IsAlgClosure B Ω]
variable {k : Type} [Field k] [NumberField k] (f : k ≃+* B)
variable (T : Set {τ : InfinitePlace B // τ.IsReal})

private def signModulus : Modulus k :=
  ⟨⊤, top_ne_bot,
    ((fun τ : {τ : InfinitePlace B // τ.IsReal} ↦
      (⟨τ.val.comap f.toRingHom, τ.property.comap _⟩ : {τ : InfinitePlace k // τ.IsReal})) ''
        T).toFinite.toFinset⟩

private theorem signField_split (v : HeightOneSpectrum (𝓞 B)) :
    let L := rayClassField (signModulus f T)
    let p := v.asIdeal.comap (RingOfIntegers.mapRingEquiv f)
    (p.primesOver (𝓞 L)).ncard = Module.finrank k L ↔
      ∃ a : 𝓞 B, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ (unitLevel B).val ∧
        ∀ τ ∈ T, 0 < InfinitePlace.embedding_of_isReal τ.property a := by
  let m := signModulus f T
  let e := RingOfIntegers.mapRingEquiv f
  let w := (HeightOneSpectrum.equivOfRingEquiv e).symm v
  let p : integralIdealsPrimeTo m := ⟨w.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨w.ne_bot, sup_top_eq _⟩)⟩
  have : p.val.IsMaximal := w.isMaximal
  refine (ncard_primesOver_rayClassField_eq_finrank_iff m p).trans ?_
  have span (b : 𝓞 k) : p.val = Ideal.span {b} ↔ Ideal.span {e b} = v.asIdeal := by
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact ⟨fun h ↦ (congrArg (Ideal.map e) h.symm).trans
      (Ideal.map_comap_of_surjective e e.surjective _), fun h ↦
      (congrArg (Ideal.comap e) h.symm).trans (Ideal.comap_map_of_bijective e e.bijective)⟩
  have sign (b : 𝓞 k) (τ : {τ : InfinitePlace B // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (τ.property.comap f.toRingHom) b =
        InfinitePlace.embedding_of_isReal τ.property (e b) :=
    DFunLike.congr_fun (InfinitePlace.embedding_of_isReal_comap f.toRingHom τ.property) (b : k)
  constructor
  · rintro ⟨b, -, hs, he⟩
    exact ⟨e b, (span b).mp he, by rw [unitLevel_val]; exact Submodule.mem_top, fun τ hτ ↦
      lt_of_lt_of_eq (hs _ ((Set.Finite.mem_toFinset _).mpr ⟨τ, hτ, rfl⟩)) (sign b τ)⟩
  · rintro ⟨a, he, -, hs⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    refine ⟨b, Submodule.mem_top, fun t ht ↦ ?_, (span b).mpr he⟩
    obtain ⟨τ, hτ, rfl⟩ := (Set.Finite.mem_toFinset _).mp ht
    exact lt_of_lt_of_eq (hs τ hτ) (sign b τ).symm

-- The scalar structures from k and B agree along f. Thus the same prime of L
-- can be counted over either base by contracting the base prime along f.
private theorem embedSignField (L : Type) [Field L] [NumberField L] [Algebra k L]
    [IsAbelianGalois k L]
    (hu : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hs : ∀ v : HeightOneSpectrum (𝓞 B),
      ((v.asIdeal.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard =
          Module.finrank k L ↔
        ∃ a : 𝓞 B, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ (unitLevel B).val ∧
          ∀ τ ∈ T, 0 < InfinitePlace.embedding_of_isReal τ.property a) :
    ∃ E : IntermediateField B Ω, IsSignedRayField (unitLevel B) T E ∧
      ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 B) w.asIdeal := by
  let : Algebra B L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have hc (x : k) : algebraMap k L x = algebraMap B L (f x) :=
    congrArg (algebraMap k L) (f.symm_apply_apply x).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed B
  let i := IsAlgClosed.lift (R := B) (S := L) (M := Ω)
  let d := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ d
  have he : (algebraMap B i.fieldRange).comp f.toRingHom = d.toRingHom.comp (algebraMap k L) :=
    RingHom.ext fun x ↦ ((congrArg d (hc x)).trans (i.equivFieldRange.commutes _)).symm
  refine ⟨i.fieldRange, ⟨inferInstance, IsAbelianGalois.of_equiv_equiv f d he, fun v _ ↦ ?_⟩,
    (RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff f d he).mp hu⟩
  let e := RingOfIntegers.mapRingEquiv f
  have hbase : (algebraMap (𝓞 B) (𝓞 L)).comp e.toRingHom = algebraMap (𝓞 k) (𝓞 L) :=
    RingHom.ext fun x ↦ RingOfIntegers.coe_injective (K := L) (hc x).symm
  have hp : v.asIdeal.primesOver (𝓞 L) = (v.asIdeal.comap e).primesOver (𝓞 L) := by
    ext q
    refine and_congr_right fun _ ↦ ?_
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff, Ideal.under, Ideal.under,
      ← (Ideal.comap_injective_of_surjective e.toRingHom e.surjective).eq_iff (a := v.asIdeal),
      Ideal.comap_comap, hbase]
    rfl
  rw [Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv i.equivFieldRange),
    hp, ← Algebra.finrank_eq_of_equiv_equiv f d he]
  exact hs v

private theorem existsUnramifiedSignField :
    ∃ E : IntermediateField B Ω, IsSignedRayField (unitLevel B) T E ∧
      ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 B) w.asIdeal := by
  have : Small.{0} B := Module.Finite.small ℚ B
  let k := Shrink.{0} B
  let f : k ≃+* B := Shrink.ringEquiv B
  have : NumberField k := NumberField.of_ringEquiv B _ f.symm
  let m := signModulus f T
  refine embedSignField f T (rayClassField m) (fun w ↦ ?_) (signField_split f T)
  refine (isAdmissibleModulus_rayClassField m).isUnramifiedAt_of_notMem_support
    (v := w.under (𝓞 k)) ?_ w
  rw [Modulus.mem_support_iff, Ideal.dvd_iff_le]
  exact fun h ↦ (w.under (𝓞 k)).isPrime.ne_top (top_unique h)

end

section Decomposition

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
variable {g : Ground F H} (c : CoherentGenerators g)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (m : ℕ+)
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

section

private theorem realizationGalois {G : Type*} [Group G] (ρ : Gal(Ω/H) →* G) :
    IsGalois H (realizationField ρ) := by
  rw [realizationField_def]
  infer_instance

private theorem unitLevel_unramified [Algebra F Ω] [IsScalarTower F H Ω]
    {ρ : Gal(Ω/H) →* SignedResidueClass (unitLevel F) S}
    (hρ : IsSignedRealization (unitLevel F) S g ρ)
    (P : Ideal (𝓞 (realizationField ρ))) [hp : P.IsPrime] [ho : P.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 H) P := by
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  obtain ⟨K, hK, hu⟩ := existsUnramifiedSignField (Ω := Ω) S
  have h : ∀ w : HeightOneSpectrum (𝓞 ((realizationField ρ).restrictScalars F)),
      Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    rw [hρ.restrictScalars_eq K hK]
    exact hu
  have : Algebra.IsUnramifiedAt (𝓞 F) P :=
    h ⟨P, hp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 F) P

-- Restrict an inertia automorphism to the unramified sign field.
private theorem inertia_reduces (hw : w.asIdeal.LiesOver v.asIdeal)
    {I : (Ideal (𝓞 F))⁰} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) [FiniteDimensional H (realizationField ρ)]
    (e : SignedResidueClass I S ≃* Gal(realizationField ρ/H))
    (he : ∀ σ : Gal(Ω/H), ∀ x : realizationField ρ, (e (ρ σ) x : Ω) = σ x)
    (Q : Ideal (𝓞 (realizationField ρ))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
    (a : SignedResidueClass I S) (ha : e a ∈ Q.inertia Gal(realizationField ρ/H)) :
    a ∈ (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker := by
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F H)
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  let r := signedResidueReduction S I (unitLevel F) (le_unitLevel I)
  let L := realizationField ρ
  let E := realizationField (r.comp ρ)
  have h₁ := hρ.reduction (le_unitLevel I)
  have hle : E ≤ L := IntermediateField.fixedField_le (fun σ hσ ↦
    (congrArg r (MonoidHom.mem_ker.mp hσ)).trans (map_one r))
  let := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower H E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField L := NumberField.of_module_finite H L
  have : FiniteDimensional H E := Module.Finite.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  have : NumberField E := NumberField.of_module_finite H E
  have : IsGalois H E := realizationGalois (r.comp ρ)
  have : IsGalois H L := realizationGalois ρ
  let P := Q.under (𝓞 E)
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q w.asIdeal v.asIdeal
  have : P.LiesOver v.asIdeal :=
    ⟨(Ideal.over_def Q v.asIdeal).trans (Ideal.under_under (A := 𝓞 F) (B := 𝓞 E) Q).symm⟩
  have hP := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := H) P).mp
    (unitLevel_unramified v S h₁ P)
  have hr : AlgEquiv.restrictNormalHom E (e a) ∈ P.inertia Gal(E/H) := by
    exact (NumberField.map_inertia_restrictNormalHom (K := H) (M := E) Q) ▸
      (show AlgEquiv.restrictNormalHom E (e a) ∈
        (Q.inertia Gal(L/H)).map (AlgEquiv.restrictNormalHom E) from ⟨_, ha, rfl⟩)
  rw [hP, Subgroup.mem_bot] at hr
  obtain ⟨d, hd, -⟩ := h₁.exists_artinEquiv
  obtain ⟨σ, rfl⟩ := hρ.surjective a
  apply MonoidHom.mem_ker.mpr
  apply d.injective
  rw [map_one]
  refine AlgEquiv.ext fun x ↦ Subtype.ext ((hd σ x).trans ?_)
  have ht := AlgEquiv.restrictNormal_commutes (e (ρ σ)) E x
  have hr' : (e (ρ σ)).restrictNormal E = 1 := hr
  rw [hr'] at ht
  exact (he σ (algebraMap E L x)).symm.trans (congrArg (fun z : L ↦ (z : Ω)) ht.symm)

end

section

open HeightOneSpectrum
open scoped AdicCompletionExtension

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

-- Solve the local norm equation at the prescribed valuation.
private theorem symbolNorm (s : LocalGround g v w) [w.asIdeal.LiesOver v.asIdeal]
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (u : Ovˣ) (n : ℕ) :
    ∃ x : Lwˣ, adicOrd w (x : Lw) = n ∧
      ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-(n : ℤ)) := by
  have := g.unramified w
  let a := Units.map (algebraMap F Kv).toMonoidHom ξF
  let z := Units.map (algebraMap Ov Kv).toMonoidHom u * a ^ n
  have ha : (a : Kv) = algebraMap F Kv (ξ : F) := congrArg (algebraMap F Kv) hξF
  have hz : (z : Kv) = ((u : Ov) : Kv) * (a : Kv) ^ n := by
    rw [← Units.val_pow_eq_pow_val]; rfl
  have ho : adicOrd v (z : Kv) = localDegree v * (n : ℤ) := by
    have he := adicOrd_normParameter c ξ hξ
    rw [← ha, adicOrd] at he
    rw [hz, adicOrd, map_mul, adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit,
      one_mul, map_pow, WithZero.log_pow, nsmul_eq_mul,
      mul_comm, ← neg_mul, he]
  have hd : TauCeti.inertiaDegree Kv Lw = localDegree v := by
    rw [TauCeti.IsUnramified.inertiaDegree_eq_finrank]
    have hA : adicCompletionExtensionAlgebra F H v w =
        (adicCompletionExtension F H v w).toAlgebra :=
      Algebra.algebra_ext _ _ (RingHom.congr_fun (algebraMap_adicCompletionExtensionAlgebra F H v w))
    rw [hA]
    exact localDegree_eq_finrank s (adicCompletionExtension F H v w)
      (continuous_adicCompletionExtension F H v w) (adicCompletionExtension_coe F H v w)
  have hm : z ∈ TauCeti.normGroup Kv Lw := by
    rw [TauCeti.mem_normGroup_iff_dvd_normalizedValuation, hd]
    refine ⟨n, ?_⟩
    rw [← ho, adicOrd, ← WithZero.log_inv, ← v.normalizedValuationWithZero_adicCompletion,
      TauCeti.normalizedValuationWithZero_coe]
    rfl
  obtain ⟨x, hx⟩ := TauCeti.mem_normGroup_iff.mp hm
  refine ⟨x, ?_, ?_⟩
  · rw [← hx, canonical_adicOrd_norm s] at ho
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (orderOf_pos _).ne') ho
  · rw [hx, hz, ← ha, zpow_neg, zpow_natCast, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ a.ne_zero), mul_one]

-- Pull the maximal ideal in the local algebraic closure back to the point field.
private theorem symbolPrime {L : Type*} [Field L] [NumberField L] [Algebra H L]
    {B : Type*} [Field B] [Algebra Lw B] [Algebra H B] [IsScalarTower H Lw B]
    (i : L →ₐ[H] B) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver w.asIdeal ∧
      (∀ y : 𝓞 L, IsLocalIntegral w (i y)) ∧
      ∀ y : 𝓞 L, IsLocalNonunit w (i y) → y ∈ P := by
  let : Algebra Rw B := ((algebraMap Lw B).comp (Rw).subtype).toAlgebra
  have : IsScalarTower Rw Lw B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let A := integralClosure Rw B
  let f : 𝓞 L →+* A := (i.toRingHom.comp (algebraMap (𝓞 L) L)).codRestrict A fun y ↦
    ((RingOfIntegers.isIntegral_coe y).map (i.restrictScalars ℤ)).tower_top
  have : IsLocalHom (algebraMap Rw A) :=
    RingHom.IsIntegral.isLocalHom (fun a ↦ Algebra.IsIntegral.isIntegral a)
      (fun _ _ h ↦ Subtype.ext ((algebraMap Lw B).injective (congrArg (Subalgebra.val A) h)))
  let P := (IsLocalRing.maximalIdeal A).comap f
  refine ⟨P, inferInstance, ?_, fun y ↦ (f y).property, fun y h ↦ ?_⟩
  · have h (a : 𝓞 H) : f (algebraMap (𝓞 H) (𝓞 L) a) =
        algebraMap Rw A (algebraMap (𝓞 H) Rw a) := by
      apply Subtype.ext
      exact (i.commutes (a : H)).trans (by
        rw [IsScalarTower.algebraMap_apply H Lw B, RingOfIntegers.coe_eq_algebraMap,
          w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        rfl)
    apply (Ideal.liesOver_iff _ _).mpr
    ext a
    rw [Ideal.mem_under, Ideal.mem_comap, h, ← Ideal.mem_under,
      ← Ideal.over_def (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal Rw), ← Ideal.mem_under, under_maximalIdeal_adicCompletionIntegers]
  · rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    rintro ⟨u, hu⟩
    exact h.2 (↑(u⁻¹ : Aˣ) : A) (congrArg (Subalgebra.val A) (show ↑u⁻¹ * f y = 1 by rw [← hu, Units.inv_mul]))
      (u⁻¹ : Aˣ).val.property

end

section

open HeightOneSpectrum
open scoped AdicCompletionExtension

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Iₘ" => primeIdeal v ^ (m : ℕ)

private theorem inverseResidueLift (b : (𝓞 F ⧸ (Iₘ).val)ˣ) :
    ∃ (a : 𝓞 F) (u : Ovˣ), Ideal.Quotient.mk (Iₘ).val a = b ∧
      algebraMap (𝓞 F) Ov a * u - 1 ∈ localLevelIdeal Iₘ v := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ (Iₘ).val)
  have h : IsUnit (algebraMap (𝓞 F) Ov a) := by
    rw [isUnit_algebraMap_adicCompletionIntegers_iff]
    intro hmem
    have hu : IsUnit (Ideal.Quotient.mk (Iₘ).val a) := ha.symm ▸ b.isUnit
    have hle : (Iₘ).val ≤ v.asIdeal := Ideal.le_of_dvd (dvd_pow_self _ m.ne_zero)
    have hzero := hu.map (Ideal.Quotient.factor hle)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at hzero
    exact hzero.ne_zero rfl
  exact ⟨a, h.unit⁻¹, ha, by rw [h.mul_val_inv, sub_self]; exact Ideal.zero_mem _⟩

private theorem symbolAtPrimePower (hw : w.asIdeal.LiesOver v.asIdeal)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass Iₘ S} (hρ : IsSignedRealization Iₘ S g ρ)
    {B : Type*} [Field B] [Algebra Lw B] [IsAlgClosure Lw B] [Algebra H B]
    [IsScalarTower H Lw B] (j : Ω →ₐ[H] B) (b : (𝓞 F ⧸ (Iₘ).val)ˣ) (n : ℕ) :
    ∃ σ : Gal(Ω/H), ρ σ = QuotientGroup.mk (b, modulusSigns S ξF ^ (n : ℤ)) ∧
      ∀ y : Ω, IsLocalIntegral w (j y) →
        IsLocalNonunit w (j (σ y) - j y ^ (w.asIdeal.absNorm ^ n)) := by
  obtain ⟨s⟩ := localGround_nonempty g hw
  have hc : IsCompatibleCompletion v w s := by
    obtain ⟨ι, hι⟩ := exists_isCompatibleCompletion s
    let A := ι.toAlgebra
    rw [← compatible_algebra_eq (A := A) s hι]
    exact hι
  let : Algebra Kv B := Algebra.compHom B (algebraMap Kv Lw)
  have : IsScalarTower Kv Lw B := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨a, u, ha, hu⟩ := inverseResidueLift v m b
  obtain ⟨x, hx, hn⟩ := symbolNorm c v w s ξ hξ ξF hξF u n
  obtain ⟨recL, hr⟩ := exists_isLocalArtinMap w (Ω := B)
  let σ := j.restrictNormalHom ((recL x).restrictScalars H)
  have hσ : ∀ y, j (σ y) = recL x (j y) := j.restrictNormalHom_commutes _
  have : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
    Ideal.Quotient.subsingleton_iff.mpr (unitLevel_val (F := F))
  have hv : ¬ v.asIdeal ∣ (unitLevel F).val := by
    rw [unitLevel_val, Ideal.dvd_iff_le]
    exact fun h ↦ v.isPrime.ne_top (top_unique h)
  refine ⟨σ, localSymbol_realization (c := c) (J := unitLevel F) s m B j hc (mul_one _).symm hv ξ hξ ξF hξF
    recL hr x _ hx u hn b a ha hu (Subsingleton.elim _ _) hρ σ hσ, fun y hy ↦ ?_⟩
  rw [hσ]
  simpa only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using
    localArtin_residue recL hr x n hx _ hy

-- One prime and one embedding work for all symbols, including a uniformizer.
private theorem primePowerAction (hw : w.asIdeal.LiesOver v.asIdeal)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass Iₘ S} (hρ : IsSignedRealization Iₘ S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (e : SignedResidueClass Iₘ S ≃* Gal(realizationField ρ/H))
    (he : ∀ σ : Gal(Ω/H), ∀ x : realizationField ρ, (e (ρ σ) x : Ω) = σ x) :
    ∃ P : Ideal (𝓞 (realizationField ρ)), P.IsPrime ∧ P.LiesOver w.asIdeal ∧
      ∀ (b : (𝓞 F ⧸ (Iₘ).val)ˣ) (n : ℕ) (y : 𝓞 (realizationField ρ)),
        e (QuotientGroup.mk (b, modulusSigns S ξF ^ (n : ℤ))) • y -
          y ^ (w.asIdeal.absNorm ^ n) ∈ P := by
  let B := AlgebraicClosure Lw
  let L := realizationField ρ
  have : NumberField L := NumberField.of_module_finite H _
  let j : Ω →ₐ[H] B := IsAlgClosed.lift
  obtain ⟨P, hp, ho, hint, hn⟩ := symbolPrime w (j.comp L.val)
  refine ⟨P, hp, ho, fun b n y ↦ ?_⟩
  obtain ⟨σ, hσ, h⟩ := symbolAtPrimePower c v w m S hw ξ hξ ξF hξF hρ j b n
  rw [← hσ]
  apply hn
  have hact : (j.comp L.val) (algebraMap (𝓞 L) L (e (ρ σ) • y)) =
      j (σ ((y : L) : Ω)) := congrArg j (he σ y)
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_sub, map_pow, hact]
  exact h _ (hint y)

end

section

private theorem inertiaKernel {I : (Ideal (𝓞 F))⁰} (hw : w.asIdeal.LiesOver v.asIdeal)
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (e : SignedResidueClass I S ≃* Gal(realizationField ρ/H))
    (he : ∀ σ : Gal(Ω/H), ∀ x : realizationField ρ, (e (ρ σ) x : Ω) = σ x)
    (P : Ideal (𝓞 (realizationField ρ))) [P.IsPrime] [P.LiesOver w.asIdeal]
    (hu : ∀ b : (𝓞 F ⧸ I.val)ˣ, e (QuotientGroup.mk (b, 1)) ∈ P.inertia Gal(realizationField ρ/H)) :
    (P.inertia Gal(realizationField ρ/H)).map e.symm =
      (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker := by
  let r := signedResidueReduction S I (unitLevel F) (le_unitLevel I)
  obtain ⟨d, hd⟩ := signedResidueReduction_unitLevel_ker_equiv I S
  rw [Subgroup.map_equiv_eq_comap_symm, MulEquiv.symm_symm]
  refine le_antisymm (fun a ha ↦ inertia_reduces v w S hw hρ e he P a ha) ?_
  intro a ha
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (d ⟨a, ha⟩)
  have hmem : (QuotientGroup.mk (b, 1) : SignedResidueClass I S) ∈ r.ker := by
    have : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
      Ideal.Quotient.subsingleton_iff.mpr (unitLevel_val (F := F))
    refine (signedResidueReduction_mk S I (unitLevel F) (le_unitLevel I) (b, 1)).trans ?_
    exact (QuotientGroup.eq_one_iff (N := (signedUnitHom (unitLevel F) S).range) _).mpr
      ⟨1, Prod.ext (Subsingleton.elim _ _) (map_one _)⟩
  have heq : (QuotientGroup.mk (b, 1) : SignedResidueClass I S) = a :=
    congrArg Subtype.val (d.injective ((hd b hmem).trans hb))
  rw [← heq]
  exact hu b

local notation "Iₘ" => primeIdeal v ^ (m : ℕ)

private theorem primePowerDecomposition (hw : w.asIdeal.LiesOver v.asIdeal)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass Iₘ S} (hρ : IsSignedRealization Iₘ S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (e : SignedResidueClass Iₘ S ≃* Gal(realizationField ρ/H))
    (he : ∀ σ : Gal(Ω/H), ∀ x : realizationField ρ, (e (ρ σ) x : Ω) = σ x) :
    ∃ P : Ideal (𝓞 (realizationField ρ)), P.IsPrime ∧ P.LiesOver w.asIdeal ∧
      (P.inertia Gal(realizationField ρ/H)).map e.symm =
        (signedResidueReduction S Iₘ (unitLevel F) (le_unitLevel Iₘ)).ker ∧
      IsArithFrobAt (𝓞 H) (e (QuotientGroup.mk (1, modulusSigns S ξF))) P := by
  obtain ⟨P, hp, ho, h⟩ := primePowerAction c v w m S hw ξ hξ ξF hξF hρ e he
  have hk := inertiaKernel v w S hw hρ e he P (fun b y ↦ by
    have hy := h b 0 y
    rw [Nat.cast_zero, zpow_zero, pow_zero, pow_one] at hy
    exact hy)
  refine ⟨P, hp, ho, hk, fun y ↦ ?_⟩
  have hy := h 1 1 y
  rw [Nat.cast_one, zpow_one, pow_one, Ideal.absNorm_eq_natCard, ho.over] at hy
  exact hy

end

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. At the prime-power level I = 𝔭^m, the inertia subgroup over H_w
at any prime Q of F_{𝔭^m,S} lying over w is isomorphic to U/im(E^+_S). -/
theorem inertia_primePower_equiv (hw : w.asIdeal.LiesOver v.asIdeal)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (Q : Ideal (𝓞 (realizationField ρ))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Nonempty (Q.inertia (realizationField ρ ≃ₐ[H] realizationField ρ) ≃*
      ((𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ ⧸ positiveUnitResidues (primeIdeal v ^ (m : ℕ)) S)) := by
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F H)
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  let L := realizationField ρ
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois H L := realizationGalois ρ
  have : IsGaloisGroup Gal(L/H) (𝓞 H) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ H L
  obtain ⟨e, he, -⟩ := hρ.exists_artinEquiv
  obtain ⟨d, -⟩ := signedResidueReduction_unitLevel_ker_equiv (primeIdeal v ^ (m : ℕ)) S
  obtain ⟨c⟩ := coherentGenerators_nonempty g
  obtain ⟨ξ, hξ, hs⟩ := normParameter_descends c v
  have hn : (ξ : F) ≠ 0 := by
    intro h
    have h0 : ξ = 0 := RingOfIntegers.coe_injective h
    rw [h0, Ideal.span_singleton_zero] at hs
    exact pow_ne_zero _ v.ne_bot hs.symm
  obtain ⟨P, _, _, hk, -⟩ := primePowerDecomposition c v w m S hw ξ hξ (Units.mk0 _ hn) rfl hρ e he
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal P Q Gal(L/H)
  rw [← hτ, Ideal.inertia_smul]
  refine ⟨((MulAut.conj τ).subgroupMap _).symm.trans ((e.symm.subgroupMap _).trans ?_)⟩
  rw [hk]
  exact d

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. At the prime-power level I = 𝔭^m, the inertia over H_w in the
point field F_{𝔭^m,S} of a realization (Lemma 7.5) is U/im(E^+_S): the ramification index of
w equals |U/im(E^+_S)|. (The group-level statement is `inertia_primePower_equiv`.) -/
theorem ramificationIdxIn_primePower (hw : w.asIdeal.LiesOver v.asIdeal)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    w.asIdeal.ramificationIdxIn (𝓞 (realizationField ρ)) =
      Nat.card ((𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ ⧸ positiveUnitResidues (primeIdeal v ^ (m : ℕ)) S) := by
  have : NumberField (realizationField ρ) := NumberField.of_module_finite H _
  have : IsGalois H (realizationField ρ) := by
    rw [realizationField_def]
    infer_instance
  have : IsGaloisGroup Gal(realizationField ρ/H) (𝓞 H) (𝓞 (realizationField ρ)) :=
    IsGaloisGroup.of_isFractionRing _ _ _ H (realizationField ρ)
  have : Finite w.asIdeal.ResidueField :=
    Finite.of_surjective _ w.asIdeal.bijective_algebraMap_quotient_residueField.2
  obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (realizationField ρ)) w.asIdeal
  obtain ⟨e⟩ := inertia_primePower_equiv v w m S hw hρ Q
  rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(realizationField ρ/H)) w.asIdeal Q]
  exact Nat.card_congr e.toEquiv

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. The residue degree of w in F_{𝔭^m,S} is the order of δ_v Γ_S in
Σ_S/Γ_S, where δ_v = sgn_S(ξ_v). -/
theorem inertiaDegIn_primePower (hw : w.asIdeal.LiesOver v.asIdeal) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    w.asIdeal.inertiaDegIn (𝓞 (realizationField ρ)) =
      orderOf (QuotientGroup.mk (modulusSigns S ξF) : Signs ⧸ unitSignImage S) := by
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F H)
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  let L := realizationField ρ
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois H L := realizationGalois ρ
  have : IsGaloisGroup Gal(L/H) (𝓞 H) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ H L
  obtain ⟨e, he, -⟩ := hρ.exists_artinEquiv
  have : IsMulCommutative Gal(L/H) := e.isMulCommutative.mp inferInstance
  obtain ⟨P, hp, ho, hk, hf⟩ := primePowerDecomposition c v w m S hw ξ hξ ξF hξF hρ e he
  let I := primeIdeal v ^ (m : ℕ)
  obtain ⟨d, hd⟩ := signedResidueClass_unitLevel_equiv (F := F) S
  let f := (QuotientGroup.quotientKerEquivOfSurjective _
    (signedResidueReduction_surjective S I (unitLevel F) (le_unitLevel I))).trans d
  rw [Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal P Gal(L/H),
    ← Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt P hf,
    ← (QuotientGroup.congr _ _ e.symm hk).orderOf_eq, QuotientGroup.congr_mk']
  let a : SignedResidueClass I S := QuotientGroup.mk (1, modulusSigns S ξF)
  let q := QuotientGroup.mk' (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker
  refine (congrArg (fun z ↦ orderOf (q z)) (e.symm_apply_apply a)).trans
    ((f.orderOf_eq (q a)).symm.trans ?_)
  exact congrArg orderOf (hd (Units.map (Ideal.Quotient.factor (le_unitLevel I)).toMonoidHom 1)
    (modulusSigns S ξF))

section

private theorem signIndex_mul_order {G : Type*} [CommGroup G] (N : Subgroup G) (t : G) :
    (N ⊔ Subgroup.zpowers t).index * orderOf (QuotientGroup.mk t : G ⧸ N) =
      Nat.card (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  have h := (Subgroup.zpowers (q t)).index_mul_card
  rw [Nat.card_zpowers, ← Subgroup.index_comap_of_surjective _
    (QuotientGroup.mk'_surjective N), ← MonoidHom.map_zpowers q,
    Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm] at h
  exact h

private theorem card_signedResidueClass {K : Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) (T : Set {τ : InfinitePlace K // τ.IsReal}) :
    Nat.card (SignedResidueClass I T) =
      Nat.card ((𝓞 K ⧸ I.val)ˣ ⧸ positiveUnitResidues I T) *
        Nat.card ((T → SignTypeˣ) ⧸ unitSignImage T) := by
  obtain ⟨e, -⟩ := signedResidueReduction_unitLevel_ker_equiv I T
  obtain ⟨e₁, -⟩ := signedResidueClass_unitLevel_equiv (F := K) T
  let q := signedResidueReduction T I (unitLevel K) (le_unitLevel I)
  let f := (QuotientGroup.quotientKerEquivOfSurjective q
    (signedResidueReduction_surjective T I (unitLevel K) (le_unitLevel I))).trans e₁
  exact q.ker.card_mul_index.symm.trans
    (congrArg₂ (· * ·) (Nat.card_congr e.toEquiv) (Nat.card_congr f.toEquiv))

end

/-- Paper: Complete Lemma III.2.6.3.3, (III.2.6.3.4), p. 275. The number of primes of F_{𝔭^m,S} over w is the index
[Σ_S : Γ_S⟨δ_v⟩]. -/
theorem primesOver_ncard_primePower (hw : w.asIdeal.LiesOver v.asIdeal) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    (w.asIdeal.primesOver (𝓞 (realizationField ρ))).ncard =
      (unitSignImage S ⊔ Subgroup.zpowers (modulusSigns S ξF)).index := by
  have : NumberField (realizationField ρ) := NumberField.of_module_finite H _
  have : IsGalois H (realizationField ρ) := by
    rw [realizationField_def]
    infer_instance
  have : IsGaloisGroup Gal(realizationField ρ/H) (𝓞 H) (𝓞 (realizationField ρ)) :=
    IsGaloisGroup.of_isFractionRing _ _ _ H (realizationField ρ)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    w.asIdeal (𝓞 (realizationField ρ)) Gal(realizationField ρ/H)
  have hpos := (Nat.card_pos (α := Gal(realizationField ρ/H))).ne'
  rw [← h] at hpos
  apply mul_right_cancel₀ (right_ne_zero_of_mul hpos)
  rw [h, IsGalois.card_aut_eq_finrank, hρ.finrank_eq, card_signedResidueClass,
    ramificationIdxIn_primePower v w m S hw hρ,
    inertiaDegIn_primePower c v w m S hw ξ hξ ξF hξF hρ, mul_left_comm,
    signIndex_mul_order]

/-- Paper: Complete Lemma III.2.6.3.3, proof, p. 275. Group-theoretic part: in C_{𝔭^m,S}, the quotient by the
image of U × {1} (the inertia group) is Σ_S/Γ_S, by projection to the signs. -/
theorem signedResidueClass_quotient_inertia :
    ∃ e : SignedResidueClass (primeIdeal v ^ (m : ℕ)) S ⧸
        (signedResidueReduction S (primeIdeal v ^ (m : ℕ)) (unitLevel F)
          (le_unitLevel _)).ker ≃* (Signs ⧸ unitSignImage S),
      ∀ (b : (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ) (t : Signs), e (QuotientGroup.mk (QuotientGroup.mk (b, t))) = QuotientGroup.mk t := by
  obtain ⟨e₁, he₁⟩ := signedResidueClass_unitLevel_equiv (F := F) S
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective _
    (signedResidueReduction_surjective S (primeIdeal v ^ (m : ℕ)) (unitLevel F)
      (le_unitLevel _))).trans e₁, fun b t ↦ ?_⟩
  exact he₁ _ t

end Decomposition

end Masullo.ADIII
