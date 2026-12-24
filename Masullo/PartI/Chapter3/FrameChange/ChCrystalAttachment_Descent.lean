module

public import Masullo.PartI.Chapter3.FrameChange.ChCrystalAttachment_Taylor

import Masullo.PartI.Chapter3.FrameChange.ChCrystalAttachment_Descent_Imports

/-! # Descent of the Taylor module to all Chatzistamatiou tests

Complete I.3.5.6.2, pp. 110–111, Ch Theorem 1.3.3. Use coefficient
projections on the iterated relative envelope. They give invariant
vectors, which generate by reduction modulo the joint ideal. This allows
the completed coaction to be constructed on invariant generators.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets TaylorCrystal
open scoped TensorProduct

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
local instance instPrimeChDescent (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R} {a : Lift p F}

open ChRetraction TauCeti

section Coaction

open TensorProduct
variable {A E N ι : Type} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup N] [Module E N] [Module A N] [IsScalarTower A E N]
  {I : Ideal A}

private theorem invariant_frame [Module.Finite E N] [Module.Projective E N]
    (L : Submodule A N) (hs : Submodule.span E (L : Set N) = ⊤) :
    ∃ (s : Finset N) (v : s → N) (w : s → Module.Dual E N),
      (∀ j, v j ∈ L) ∧ ∀ y, ∑ j, w j y • v j = y := by
  classical
  have fg : (Submodule.span E (L : Set N)).FG := by rw [hs]; exact Module.Finite.fg_top
  obtain ⟨s, hx, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  let u : s → N := Subtype.val
  have hr : LinearMap.range (Fintype.linearCombination E u) = ⊤ := by
    rw [Fintype.range_linearCombination, show Set.range u = (s : Set N) from
      Subtype.range_coe, ← he, hs]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  exact ⟨s, u, fun j => (LinearMap.proj j).comp g, fun j => hx j.property,
    fun y => DFunLike.congr_fun hg y⟩

-- Apply every coefficient projection to the same relation. This lifts an
-- arbitrary A-linear functional to an E-linear one on the invariant frame.
private theorem extend_dual {σ : Type} [Fintype σ] (L : Submodule A N)
    (c : ι → E →ₗ[A] A) (sep : ∀ x y, (∀ i, c i x = c i y) → x = y)
    (π : ι → N →ₗ[A] N) (hc : ∀ i b x, x ∈ L → π i (b • x) = c i b • x)
    (v : σ → N) (w : σ → Module.Dual E N) (hv : ∀ j, v j ∈ L)
    (hw : ∀ y, ∑ j, w j y • v j = y) (z : N →ₗ[A] A) :
    ∃ u : Module.Dual E N, ∀ x ∈ L, u x = algebraMap A E (z x) := by
  let u := ∑ j, algebraMap A E (z (v j)) • w j
  refine ⟨u, fun x hx => sep _ _ fun i => ?_⟩
  have he := congrArg (π i) (hw x)
  rw [map_sum] at he
  have h₁ := hc i 1 x hx
  rw [one_smul] at h₁
  rw [h₁] at he
  have hf := congrArg z he
  rw [map_sum, map_smul, smul_eq_mul] at hf
  dsimp only [u]
  rw [LinearMap.sum_apply, map_sum,
    ← mul_one (algebraMap A E (z x)), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, ← hf]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc i _ _ (hv j), map_smul, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem coaction_map [Module.Finite E N] [Module.Projective E N]
    (L : Submodule A N) (hs : Submodule.span E (L : Set N) = ⊤)
    (c : ι → E →ₗ[A] A) (sep : ∀ x y, (∀ i, c i x = c i y) → x = y)
    (π : ι → N →ₗ[A] N) (hc : ∀ i b x, x ∈ L → π i (b • x) = c i b • x)
    (o : ι) (ho : c o 1 = 1) (I : Ideal A) :
    ∃ δ : N →ₗ[A] AdicCompletion I (E ⊗[A] N), ∀ b : E, ∀ x ∈ L, δ (b • x) = AdicCompletion.of I _ (b ⊗ₜ[A] x) := by
  classical
  obtain ⟨s,v,w,hv,hw⟩ := invariant_frame L hs
  let z := fun j => (c o).comp ((w j).restrictScalars A)
  choose u hu using fun j => extend_dual L c sep π hc v w hv hw (z j)
  let t : N →ₗ[A] E ⊗[A] N := ∑ j, (TensorProduct.mk A E N).flip (v j) ∘ₗ (u j).restrictScalars A
  refine ⟨AdicCompletion.of I _ ∘ₗ t, fun b x hx => congrArg (AdicCompletion.of I _) ?_⟩
  have h := congrArg (π o) (hw x)
  have h₁ := hc o 1 x hx
  rw [one_smul, ho, one_smul] at h₁
  rw [map_sum, h₁] at h
  dsimp only [t]
  rw [LinearMap.sum_apply]
  conv_rhs => rw [← h, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change u j (b • x) ⊗ₜ[A] v j = _
  rw [map_smul, hu j x hx, hc o _ _ (hv j), TensorProduct.tmul_smul, smul_eq_mul,
    mul_comm, ← Algebra.smul_def]
  rfl

private theorem span_induct (L : Submodule A N) (hs : Submodule.span E (L : Set N) = ⊤)
    (P : N → Prop) (ha : ∀ x y, P x → P y → P (x + y))
    (hb : ∀ (b : E) (x : N), x ∈ L → P (b • x)) (x : N) : P x := by
  have hx : x ∈ Submodule.span E (L : Set N) := hs.symm ▸ Submodule.mem_top
  suffices hh : ∀ b : E, P (b • x) by simpa only [one_smul] using hh 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact fun b => hb b x hx
  | zero => exact fun b => hb b 0 L.zero_mem
  | add x y _ _ hx hy => intro b; rw [smul_add]; exact ha _ _ (hx b) (hy b)
  | smul a x _ hx => intro b; rw [← mul_smul]; exact hx _

/-- Descend an invariant submodule whose generators admit simultaneous
coefficient projections. On an invariant generator the coaction is 1 ⊗ x.
The triple equation then holds on the full module by linearity. -/
private theorem effective_of_coefficients [Module.Finite E N] [Module.Projective E N]
    [IsAdicComplete I N] [IsAdicComplete (I.map (algebraMap A E)) E]
    (fg : I.FG) (L : Submodule A N) (hs : Submodule.span E (L : Set N) = ⊤)
    (c : ι → E →ₗ[A] A) (sep : ∀ x y, (∀ i, c i x = c i y) → x = y)
    (π : ι → N →ₗ[A] N) (hc : ∀ i b x, x ∈ L → π i (b • x) = c i b • x)
    (o : ι) (ho : c o 1 = 1) (hπ : ∀ x, π o x ∈ L) :
    Module.Finite A L ∧ Module.Projective A L ∧ IsBaseChange E L.subtype := by
  obtain ⟨δ,hδ⟩ := coaction_map L hs c sep π hc o ho I
  have hi (x) (hx : x ∈ L) : δ x = insertOne I E N x := by
    simpa only [one_smul, insertOne_apply] using hδ 1 x hx
  let D : CompletedDatum I E N :=
    { coact := δ
      scalar := by
        intro a
        apply span_induct L hs
        · intro x y hx hy
          rw [smul_add, map_add, hx, hy, map_add, map_add]
        intro b x hx
        rw [← mul_smul, hδ _ x hx, hδ _ x hx, AdicCompletion.map_of,
          LinearMap.rTensor_tmul]
        rfl
      counit := by
        apply span_induct L hs
        · intro x y hx hy
          rw [map_add, map_add, hx, hy]
        intro b x hx
        rw [hδ _ x hx, ChRetraction.extend_of]
        rfl
      cocycle := by
        apply span_induct L hs
        · intro x y hx hy
          rw [map_add, map_add, map_add, hx, hy]
        intro b x hx
        rw [hδ _ x hx, AdicCompletion.map_of, AdicCompletion.map_of,
          LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hi x hx] }
  have hproj : ∀ y, ChRetraction.extend I (contract (c o) N) (δ y) = π o y := by
    apply span_induct L hs
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
    intro b x hx
    rw [hδ _ x hx, ChRetraction.extend_of, contract_tmul, hc o b x hx]
  have he : D.fixed = L := by
    ext x
    rw [D.mem_fixed]
    refine ⟨fun h => ?_, hi x⟩
    have hx := hproj x
    change δ x = _ at h
    rw [h, insertOne_apply, ChRetraction.extend_of, contract_tmul, ho, one_smul] at hx
    exact hx.symm ▸ hπ x
  rw [← he]
  exact D.effective (c o) fg ho

end Coaction

section Digits
variable {T U : Test p R}
local notation "qT(" Y ")" => qElt p B(Y)
private theorem map_digit (u : T ⟶ U) (n : ℕ) {x : B(T)} (hx : x ∈ T.pair.ideal) :
    letI := T.pair.delta
    letI := U.pair.delta
    ρ(u) (digitPower p.val (qT(T)) n x) = digitPower p.val (qT(U)) n (ρ(u) x) := by
  let := T.pair.delta
  let := U.pair.delta
  have hd : DeltaRing.IsDeltaMap p.val ρ(u) := ⟨u.hom.map_delta⟩
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, digitPower_zero, digitPower_zero, map_one]
    obtain ⟨_,hx',hg⟩ := (QCrys.mem_gammaIdeal T.pair.regular).mp (T.pair.gamma_mem hx)
    have hγ : QCrys.gamma p.val (qT(U)) (ρ(u) x) = ρ(u) (QCrys.gamma p.val (qT(T)) x) := by
      apply QCrys.gamma_eq_of_mul_eq U.pair.regular
      have h := congrArg ρ(u) (QCrys.pAnalog_mul_gamma hx')
      rw [map_mul, QCrys.map_qInteger, pqc_q, map_add, hd.map_delta, hd.map_frobenius] at h
      exact h
    conv_rhs => rw [digitPower, dite_eq_right hn]
    rw [digitPower, dite_eq_right hn,
      map_mul, map_pow, hγ, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.property.one_lt) hg]

private theorem map_products (W : GeneralEnvelopeWitness T F)
    (V : GeneralEnvelopeWitness U F) (u : W.U ⟶ V.U)
    (he : ∀ i, ρ(u) (W.epsilon i) = V.epsilon i) (α : Fin d →₀ ℕ) :
    ρ(u) (W.gamma α) = V.gamma α := by
  let := W.U.pair.delta
  let := V.U.pair.delta
  rw [GeneralEnvelopeWitness.gamma, GeneralEnvelopeWitness.gamma, gammaProduct, gammaProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_digit u _ (show W.epsilon i ∈ W.U.pair.ideal from W.series_X i), he]

end Digits

namespace Cover

variable {T U V : ChTest p R}
local notation "αs" => Fin d →₀ ℕ

/-- Extract any coefficient for the completed digit basis. -/
private def coeff (K : Cover a T) (i : αs) :
    letI := χ(K.base).toAlgebra
    B(K.top.obj) →ₗ[B(T.obj)] B(T.obj) :=
  letI := χ(K.base).toAlgebra
  letI := joint_complete T.obj
  ChRetraction.extend (joint T.obj) (Finsupp.lapply i) ∘ₗ K.W.gammaEquiv.symm.toLinearMap

/-- A coefficient functional on a basis element. -/
private theorem coeff_gamma (K : Cover a T) (i j : αs) :
    K.coeff i (K.W.gamma j) = if j = i then 1 else 0 := by
  let := χ(K.base).toAlgebra
  have := joint_complete T.obj
  have h := K.W.gammaEquiv_single j 1
  rw [map_one, one_mul] at h
  rw [← h, coeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ChRetraction.extend_of, Finsupp.lapply_apply, Finsupp.single_apply]

/-- The constant coefficient of the unit. -/
private theorem coeff_one (K : Cover a T) : K.coeff 0 1 = 1 := by
  have h := K.coeff_gamma 0 0
  rwa [K.W.gamma_zero, ite_eq_left rfl] at h

/-- All completed coefficients together detect equality. -/
private theorem coeff_ext (K : Cover a T) (x y : B(K.top.obj))
    (h : ∀ i, K.coeff i x = K.coeff i y) : x = y := by
  let := χ(K.base).toAlgebra
  have := joint_complete T.obj
  apply K.W.gammaEquiv.symm.injective
  apply sub_eq_zero.mp
  apply completion_zero (joint_fg T.obj)
  intro i
  rw [map_sub]
  exact sub_eq_zero.mpr (h i)

/-- Use coordinates pulled back from the original test on each overlap. -/
private def over (K : Cover a T) (v : T ⟶ U) : Cover a U :=
  let b : ChToric.Coordinates U.obj F :=
    ⟨fun i => χ(v) (K.W.presentation.coord i),
      fun i => (v.hom.point _ _ (K.W.presentation.residue i)).symm⟩
  (ofWitness a U ((ChEnvelope.hasChEnvelopes p F) U b).choose).choose

/-- The lifted coordinates on the overlap are pulled back from the base. -/
private theorem over_coord (K : Cover a T) (v : T ⟶ U) (i : Fin d) :
    (K.over v).W.presentation.coord i = χ(v) (K.W.presentation.coord i) := by
  let b : ChToric.Coordinates U.obj F :=
    ⟨fun j => χ(v) (K.W.presentation.coord j),
      fun j => (v.hom.point _ _ (K.W.presentation.residue j)).symm⟩
  let W := ((ChEnvelope.hasChEnvelopes p F) U b).choose
  rw [over, (ofWitness a U W).choose_spec]
  exact congrFun (((ChEnvelope.hasChEnvelopes p F) U b).choose_spec) i

/-- The new leg, keeping the original coordinates on the overlap. -/
private def other (K : Cover a T) (v : T ⟶ U) : K.top ⟶ (K.over v).top :=
  (K.universal (v ≫ (K.over v).base) (K.over v).face).choose

/-- The overlap square commutes on coefficients. -/
private theorem other_base (K : Cover a T) (v : T ⟶ U) :
    K.base ≫ K.other v = v ≫ (K.over v).base :=
  (K.universal (v ≫ (K.over v).base) (K.over v).face).choose_spec.1.1

/-- The other leg preserves the chosen toric chart. -/
private theorem other_face (K : Cover a T) (v : T ⟶ U) :
    K.face ≫ K.other v = (K.over v).face :=
  (K.universal (v ≫ (K.over v).base) (K.over v).face).choose_spec.1.2

/-- Digit products commute with maps preserving the difference coordinates. -/
private theorem change_gamma (K : Cover a T) (L : Cover a U) (v : T ⟶ U) (u : K.top ⟶ L.top)
    (hb' : K.base ≫ u = v ≫ L.base) (hl : K.face ≫ u = L.face)
    (hc : ∀ i, L.W.presentation.coord i = χ(v) (K.W.presentation.coord i)) (i : αs) :
    χ(u) (K.W.gamma i) = L.W.gamma i := by
  apply map_products K.W L.W u.hom
  intro j
  have hh := congrArg (fun g => χ(g) (ChToric.parameter a j)) hl
  have hb := congrArg (fun g => χ(g) (K.W.presentation.coord j)) hb'
  change χ(u) (ρ(K.l) _) = ρ(L.l) _ at hh
  change χ(u) (ρ(K.W.base) _) = ρ(L.W.base) (χ(v) _) at hb
  erw [K.coord, L.coord, map_add, hb, hc, add_left_inj] at hh
  exact hh

/-- Coefficient extraction commutes with maps preserving the difference coordinates. -/
private theorem change_coeff (K : Cover a T) (L : Cover a U) (v : T ⟶ U) (u : K.top ⟶ L.top)
    (hb' : K.base ≫ u = v ≫ L.base) (hl : K.face ≫ u = L.face)
    (hc : ∀ i, L.W.presentation.coord i = χ(v) (K.W.presentation.coord i)) (i : αs) (x : B(K.top.obj)) :
    L.coeff i (χ(u) x) = χ(v) (K.coeff i x) := by
  let := χ(K.base).toAlgebra
  let := χ(v).toAlgebra
  let := χ(L.base).toAlgebra
  have := joint_complete_over v.hom
  let f : B(K.top.obj) →ₗ[B(T.obj)] B(U.obj) :=
    { toFun y := L.coeff i (χ(u) y)
      map_add' y z := by rw [map_add, map_add]
      map_smul' b y := by
        have hb : χ(u) (χ(K.base) b) = χ(L.base) (χ(v) b) :=
          congrArg (fun u => χ(u) b) hb'
        change L.coeff i (χ(u) (χ(K.base) b * y)) = _
        rw [map_mul, hb]
        exact map_smul (L.coeff i) (χ(v) b) _ }
  let g := Algebra.linearMap B(T.obj) B(U.obj) ∘ₗ K.coeff i
  have h : f ∘ₗ K.W.gammaEquiv.toLinearMap = g ∘ₗ K.W.gammaEquiv.toLinearMap := by
    apply completion_ext (joint_fg T.obj)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | single j b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, K.W.gammaEquiv_single]
      change f (b • K.W.gamma j) = g (b • K.W.gamma j)
      rw [map_smul, map_smul]
      congr 1
      change L.coeff i (χ(u) (K.W.gamma j)) = χ(v) (K.coeff i (K.W.gamma j))
      rw [change_gamma K L v u hb' hl hc, coeff_gamma, coeff_gamma]
      split <;> simp only [map_one, map_zero]
  obtain ⟨y, rfl⟩ := K.W.gammaEquiv.surjective x
  exact DFunLike.congr_fun h y

end Cover

namespace Attachment

variable {T U V : ChTest p R} (X : QObj F) (P : ChMixed a a)
local notation "M(" l ")" => fibre X l
local notation "αs" => Fin d →₀ ℕ

/-- Descent along the relative envelope. An element is invariant when
all restrictions over the original test agree. -/
@[expose] def fixed (K : Cover a T) :
    Submodule B(T.obj) ((restrictScalars χ(K.base)).obj M(K.face)) where
  carrier := {x | ∀ ⦃U : ChTest p R⦄ (r : a.chTest ⟶ U) (f g : K.top ⟶ U),
    K.base ≫ f = K.base ≫ g → go X P K.face r f x = go X P K.face r g x}
  zero_mem' := by intro U r f g _; exact (map_zero _).trans (map_zero _).symm
  add_mem' := by
    intro x y hx hy U r f g h
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (hx r f g h) (hy r f g h)).trans
      (map_add _ _ _).symm)
  smul_mem' := by
    intro b x hx U r f g h
    have he : χ(f) (χ(K.base) b) = χ(g) (χ(K.base) b) :=
      congrArg (fun u => χ(u) b) h
    exact (go_smul X P K.face r f (χ(K.base) b) x).trans
      ((congrArg₂ (· • ·) he (hx r f g h)).trans (go_smul X P K.face r g _ x).symm)

private theorem extract_exists (l : a.chTest ⟶ T) (K : Cover a T) (i : αs) :
    ∃ t : M(K.face) →+ M(l), ∀ (b : B(K.top.obj)) (x : M(l)),
      t (b • go X P l K.face K.base x) = K.coeff i b • x := by
  let := χ(K.base).toAlgebra
  let z := extension χ(K.base) (M := M(l)) (N := M(K.face)) (move X P l K.face K.base)
  have : IsIso z := cart X P l K.face K.base
  let e := asIso z
  let t := (contract (K.coeff i) M(l)).toAddMonoidHom.comp e.inv.hom.toAddMonoidHom
  refine ⟨t, fun b x => ?_⟩
  have hv : e.hom (gen χ(K.base) M(l) x) = go X P l K.face K.base x :=
    extension_gen χ(K.base) (M := M(l)) (N := M(K.face)) (move X P l K.face K.base) x
  change contract (K.coeff i) M(l) (e.inv (b • go X P l K.face K.base x)) = _
  rw [map_smul, ← hv, Iso.hom_inv_id_apply]
  exact (congrArg (contract (K.coeff i) M(l))
    (TensorProduct.tmul_eq_smul_one_tmul (R := B(T.obj)) b x).symm).trans (contract_tmul _ b x)

private def extract (l : a.chTest ⟶ T) (K : Cover a T) (i : αs) : M(K.face) →+ M(l) :=
  (extract_exists X P l K i).choose

private theorem extract_eval (l : a.chTest ⟶ T) (K : Cover a T) (i : αs)
    (b : B(K.top.obj)) (x : M(l)) :
    extract X P l K i (b • go X P l K.face K.base x) = K.coeff i b • x :=
  (extract_exists X P l K i).choose_spec b x

private theorem extract_smul (l : a.chTest ⟶ T) (K : Cover a T) (i : αs)
    (b : B(T.obj)) (z : M(K.face)) :
    extract X P l K i (χ(K.base) b • z) = b • extract X P l K i z := by
  let := χ(K.base).toAlgebra
  refine induct X P l K.face K.base (fun y =>
    extract X P l K i (χ(K.base) b • y) = b • extract X P l K i y) ?_ ?_ z
  · intro x y hx hy
    rw [smul_add, map_add, map_add, smul_add, hx, hy]
  intro c x
  have hc : K.coeff i (χ(K.base) b * c) = b * K.coeff i c := map_smul (K.coeff i) b c
  rw [← mul_smul, extract_eval, extract_eval, hc, mul_smul]

private theorem extract_change (l : a.chTest ⟶ T) (r : a.chTest ⟶ U)
    (K : Cover a T) (L : Cover a U) (v : T ⟶ U) (u : K.top ⟶ L.top)
    (hb : K.base ≫ u = v ≫ L.base) (hl : K.face ≫ u = L.face)
    (hc : ∀ i, L.W.presentation.coord i = χ(v) (K.W.presentation.coord i))
    (i : αs) (z : M(K.face)) :
    go X P l r v (extract X P l K i z) =
      extract X P r L i (go X P K.face L.face u z) := by
  refine induct X P l K.face K.base (fun y =>
    go X P l r v (extract X P l K i y) =
      extract X P r L i (go X P K.face L.face u y)) ?_ ?_ z
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  intro b x
  rw [extract_eval, go_smul, go_smul, go_comp, hb, ← go_comp X P l r L.face v L.base,
    extract_eval, K.change_coeff L v u hb hl hc]

private def projection (K : Cover a T) (i : αs) :
    letI := Module.compHom M(K.face) χ(K.base)
    M(K.face) →ₗ[B(T.obj)] M(K.face) :=
  let W := K.over K.base
  letI := Module.compHom M(K.face) χ(K.base)
  { toFun x := extract X P K.face W i (go X P K.face W.face (K.other K.base) x)
    map_add' x y := by rw [map_add, map_add]
    map_smul' b x := by
      have hb : χ(K.other K.base) (χ(K.base) b) = χ(W.base) (χ(K.base) b) :=
        congrArg (fun u => χ(u) b) (K.other_base K.base)
      change extract X P K.face W i
        (go X P K.face W.face (K.other K.base) (χ(K.base) b • x)) = χ(K.base) b • _
      rw [go_smul, hb, extract_smul] }

private theorem projection_change (K : Cover a T) (r : a.chTest ⟶ U)
    (v : K.top ⟶ U) (w : T ⟶ U) (hw : K.base ≫ v = w) (i : αs) (x : M(K.face)) :
    go X P K.face r v (projection X P K i x) =
      extract X P r (K.over w) i (go X P K.face (K.over w).face (K.other w) x) := by
  subst w
  let W := K.over K.base
  let L := K.over (K.base ≫ v)
  obtain ⟨u,⟨hb,hl⟩,_⟩ := W.universal (v ≫ L.base) L.face
  have hc (j) : L.W.presentation.coord j = χ(v) (W.W.presentation.coord j) := by
    dsimp only [W, L]
    rw [Cover.over_coord, Cover.over_coord]
    rfl
  have hu : K.other K.base ≫ u = K.other (K.base ≫ v) := by
    apply (K.universal ((K.base ≫ v) ≫ L.base) L.face).unique
    · constructor
      · rw [← Category.assoc, Cover.other_base, Category.assoc, hb, Category.assoc]
      · rw [← Category.assoc, Cover.other_face, hl]
    exact ⟨K.other_base _, K.other_face _⟩
  refine (extract_change X P K.face r W L v u hb hl hc i
    (go X P K.face W.face (K.other K.base) x)).trans ?_
  rw [go_comp, hu]

private theorem projection_mem (K : Cover a T) (i : αs) (x : M(K.face)) :
    projection X P K i x ∈ fixed X P K := by
  intro U r f g h
  exact (projection_change X P K r f _ h i x).trans
    (projection_change X P K r g _ rfl i x).symm

private theorem projection_eval (K : Cover a T) (i : αs) (b : B(K.top.obj)) (x : M(K.face))
    (hx : x ∈ fixed X P K) :
    projection X P K i (b • x) = χ(K.base) (K.coeff i b) • x := by
  let W := K.over K.base
  change extract X P K.face W i (go X P K.face W.face (K.other K.base) (b • x)) = _
  rw [go_smul, hx W.face _ W.base (K.other_base K.base), extract_eval,
    K.change_coeff W K.base _ (K.other_base _) (K.other_face _) (K.over_coord _)]

private theorem span_approx (K : Cover a T) (L : Submodule B(K.top.obj) M(K.face))
    (hL : (show Set M(K.face) from (fixed X P K).carrier) ⊆ (L : Set M(K.face)))
    (hJ : joint K.top.obj • (⊤ : Submodule B(K.top.obj) M(K.face)) ≤ L)
    (x : M(K.face)) (b : B((K.over K.base).top.obj)) :
    let W := K.over K.base
    extract X P K.face W 0 (b • go X P K.face W.face (K.other K.base) x) ∈ L := by
  let W := K.over K.base
  let := χ(W.base).toAlgebra
  let I := joint K.top.obj
  let z := go X P K.face W.face (K.other K.base) x
  let t : B(W.top.obj) →ₗ[B(K.top.obj)] M(K.face) :=
    { toFun c := extract X P K.face W 0 (c • z)
      map_add' c e := by rw [add_smul, map_add]
      map_smul' r c := by
        change extract X P K.face W 0 ((χ(W.base) r * c) • z) = _
        rw [mul_smul, extract_smul]
        rfl }
  have ht (i) : t (W.W.gamma i) ∈ L := by
    have he : χ(K.other K.base) (K.W.gamma i) = W.W.gamma i :=
      K.change_gamma W K.base _ (K.other_base _) (K.other_face _) (K.over_coord _) i
    change extract X P K.face W 0 (W.W.gamma i • go X P K.face W.face (K.other K.base) x) ∈ L
    rw [← he, ← go_smul]
    exact hL (projection_mem X P K 0 _)
  change t b ∈ L
  obtain ⟨y, rfl⟩ := W.W.gammaEquiv.surjective b
  obtain ⟨s, hs⟩ := approximate (joint_fg K.top.obj) y 1
  rw [pow_one] at hs
  have hm := Submodule.smul_top_le_comap_smul_top I (t ∘ₗ W.W.gammaEquiv.toLinearMap) hs
  rw [Submodule.mem_comap, map_sub, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at hm
  apply (Submodule.sub_mem_iff_left L _).mp (hJ hm)
  clear hm hs
  induction s using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]; exact L.zero_mem
  | add s t h g => rw [map_add, map_add, map_add]; exact L.add_mem h g
  | single i c =>
    rw [W.W.gammaEquiv_single]
    change t (c • W.W.gamma i) ∈ L
    rw [map_smul]
    exact L.smul_mem _ (ht i)

private theorem fixed_span (K : Cover a T) :
    Submodule.span B(K.top.obj) (show Set M(K.face) from (fixed X P K).carrier) = ⊤ := by
  have := (ch_extended_projective X (chLeg K.face)).1
  have := joint_complete K.top.obj
  let W := K.over K.base
  let I := joint K.top.obj
  let L := Submodule.span B(K.top.obj) (show Set M(K.face) from (fixed X P K).carrier)
  let J := I • (⊤ : Submodule B(K.top.obj) M(K.face))
  have he (z : M(W.face)) : extract X P K.face W 0 z ∈ L ⊔ J := by
    refine induct X P K.face W.face (K.other K.base)
      (fun y => extract X P K.face W 0 y ∈ L ⊔ J) ?_ ?_ z
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
    intro b x
    exact span_approx X P K (L ⊔ J) (fun _ hx =>
      (show L ≤ L ⊔ J from le_sup_left) (Submodule.subset_span hx)) le_sup_right x b
  apply span_top_of_mod I (IsAdicComplete.le_jacobson I)
  intro x
  have h := he ((1 : B(W.top.obj)) • go X P K.face W.face W.base x : M(W.face))
  rw [extract_eval, W.coeff_one, one_smul] at h
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp h
  exact ⟨y, hy, by rw [← h, add_sub_cancel_left]; exact hz⟩

/-- The finite module downstairs, as an actual submodule of the evaluation
on the relative envelope. -/
@[expose] def down (K : Cover a T) : ModuleCat.{0} B(T.obj) :=
  ModuleCat.of B(T.obj) (fixed X P K)

/-- Inclusion into the module on the cover. -/
@[expose] def inc (K : Cover a T) : down X P K ⟶ (restrictScalars χ(K.base)).obj M(K.face) :=
  ModuleCat.ofHom (X := ↥(fixed X P K)) (Y := (restrictScalars χ(K.base)).obj M(K.face))
    (fixed X P K).subtype

/-- Paper: Complete Lemma I.3.5.6.2, p. 111 and Ch Theorem 1.3.3.
The invariant module is finite projective, and the inclusion recovers
the Taylor module after scalar extension along the base of the cover. -/
theorem effective (K : Cover a T) :
    Module.Finite B(T.obj) (down X P K) ∧ Module.Projective B(T.obj) (down X P K) ∧
    IsIso (extension χ(K.base) (M := down X P K) (N := M(K.face)) (inc X P K)) := by
  let := χ(K.base).toAlgebra
  let := Module.compHom M(K.face) χ(K.base)
  have := IsScalarTower.of_compHom B(T.obj) B(K.top.obj) M(K.face)
  have hf : Module.Finite B(K.top.obj) M(K.face) := (ch_extended_projective X (chLeg K.face)).1
  have hp : Module.Projective B(K.top.obj) M(K.face) := (ch_extended_projective X (chLeg K.face)).2
  have := K.W.module_complete M(K.face)
  have := (IsAdicComplete.map_algebraMap_iff (S := B(K.top.obj)) (joint T.obj) B(K.top.obj)).mpr
    (joint_complete_over K.base.hom)
  let L : Submodule B(T.obj) M(K.face) := fixed X P K
  obtain ⟨h₁, h₂, h₃⟩ := effective_of_coefficients (joint_fg T.obj) L (fixed_span X P K)
    K.coeff K.coeff_ext (projection X P K) (projection_eval X P K) 0 K.coeff_one
    (projection_mem X P K 0)
  exact ⟨h₁, h₂, (baseChange_iff χ(K.base) (M := down X P K) (N := M(K.face)) (inc X P K)).mp h₃⟩

private def square (K : Cover a T) (L : Cover a U) (f : T ⟶ U) : K.top ⟶ L.top :=
  (K.universal (f ≫ L.base) L.face).choose

private theorem square_base (K : Cover a T) (L : Cover a U) (f : T ⟶ U) :
    K.base ≫ square K L f = f ≫ L.base :=
  (K.universal (f ≫ L.base) L.face).choose_spec.1.1

private theorem square_mem (K : Cover a T) (L : Cover a U) (f : T ⟶ U)
    (x : fixed X P K) : go X P K.face L.face (square K L f) x.val ∈ fixed X P L := by
  intro V r g h he
  erw [go_comp, go_comp]
  apply x.property
  rw [← Category.assoc, ← Category.assoc, square_base, Category.assoc, he, Category.assoc]

private def descend (K : Cover a T) (L : Cover a U) (f : T ⟶ U) :
    down X P K ⟶ (restrictScalars χ(f)).obj (down X P L) :=
  ModuleCat.ofHom (X := ↥(fixed X P K)) (Y := (restrictScalars χ(f)).obj (down X P L))
    { toFun x := ⟨_, square_mem X P K L f x⟩
      map_add' x y := Subtype.ext (map_add _ x.val y.val)
      map_smul' b x := by
        have he : χ(square K L f) (χ(K.base) b) = χ(L.base) (χ(f) b) :=
          congrArg (fun v => χ(v) b) (square_base K L f)
        apply Subtype.ext
        exact (go_smul X P K.face L.face (square K L f) (χ(K.base) b) x.val).trans
          (congrArg (fun c : B(L.top.obj) => c • go X P K.face L.face (square K L f) x.val) he) }

private theorem descend_id (K : Cover a T) :
    descend X P K K (𝟙 T) = 𝟙 (down X P K) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (↥(fixed X P K)) at x
  exact Subtype.ext ((x.property K.face (square K K (𝟙 T)) (𝟙 K.top)
    (by rw [square_base, Category.id_comp, Category.comp_id])).trans (go_id X P K.face x.val))

private theorem descend_comp (K : Cover a T) (L : Cover a U) (H : Cover a V)
    (f : T ⟶ U) (g : U ⟶ V) :
    descend X P K H (f ≫ g) =
      descend X P K L f ≫ (restrictScalars χ(f)).map (descend X P L H g) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (↥(fixed X P K)) at x
  exact Subtype.ext ((x.property H.face (square K H (f ≫ g)) (square K L f ≫ square L H g)
    (by rw [square_base, ← Category.assoc, square_base, Category.assoc f L.base, square_base,
      Category.assoc])).trans (go_comp X P K.face L.face H.face _ _ x.val).symm)

private theorem descend_cartesian (K : Cover a T) (L : Cover a U) (f : T ⟶ U) :
    IsIso (extension χ(f) (M := down X P K) (N := down X P L) (descend X P K L f)) := by
  let w : down X P K ⟶ (restrictScalars (χ(L.base).comp χ(f))).obj M(L.face) :=
    descend X P K L f ≫ (restrictScalars χ(f)).map (inc X P L) ≫
      (restrictScalarsComp χ(f) χ(L.base)).inv.app M(L.face)
  have he (x : down X P K) : w x = inc X P L (descend X P K L f x) := rfl
  refine cartesian_cancel χ(f) χ(L.base) (M := down X P K) (N := down X P L) (P := M(L.face))
    (descend X P K L f) (inc X P L) rfl w he (effective X P L).2.2 ?_
    ⟨L.W.retract, L.W.retract_one⟩
  have hb : χ(square K L f).comp χ(K.base) = χ(L.base).comp χ(f) :=
    congrArg (fun u => χ(u)) (square_base K L f)
  exact cartesian_comp χ(K.base) χ(square K L f) (M := down X P K) (N := M(K.face)) (P := M(L.face))
    (inc X P K) (move X P K.face L.face (square K L f)) hb w (fun _ => rfl)
    (effective X P K).2.2 (cart X P K.face L.face _)

private def presheaf : PresheafOfModulesOfCommRing.{0} (chRings p R) where
  obj T := down X P (Cover.choose a T.unop.unop)
  map f := descend X P (Cover.choose a _) (Cover.choose a _) f.unop.unop
  map_id T := descend_id X P (Cover.choose a T.unop.unop)
  map_comp f g := descend_comp X P (Cover.choose a _) (Cover.choose a _) (Cover.choose a _)
    f.unop.unop g.unop.unop

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. The Taylor crystal on
all pointed tests with bijective point, by effective relative descent. -/
def crystal : ChCrystal p R :=
  ⟨presheaf X P, fun _ _ f => descend_cartesian X P (Cover.choose a _) (Cover.choose a _)
    f.unop.unop, fun T => (effective X P (Cover.choose a T.unop.unop)).imp_right And.left⟩

/-- The value on each test consists of the invariant sections on its relative envelope. -/
theorem crystal_value (T : ChTest p R) :
    chValue (crystal X P) T = down X P (Cover.choose a T) := by rfl

private def toFixed (l : a.chTest ⟶ T) (K : Cover a T) : M(l) ⟶ down X P K :=
  ModuleCat.ofHom (X := M(l)) (Y := ↥(fixed X P K))
    { toFun x := ⟨go X P l K.face K.base x, by
        intro V r f g h
        rw [go_comp, go_comp, h]⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' b x := Subtype.ext (go_smul X P l K.face K.base b x) }

private theorem toFixed_bijective (l : a.chTest ⟶ T) (K : Cover a T) :
    Function.Bijective (toFixed X P l K) := by
  obtain ⟨v, ⟨hv, _⟩, _⟩ := K.universal (𝟙 T) l
  have hi (x : M(l)) : go X P K.face l v (go X P l K.face K.base x) = x := by
    rw [go_comp, hv, go_id]
  refine ⟨fun x y h => (hi x).symm.trans ((congrArg (go X P K.face l v)
    (congrArg Subtype.val h)).trans (hi y)), ?_⟩
  intro x
  change (↥(fixed X P K)) at x
  refine ⟨go X P K.face l v x.val, Subtype.ext ?_⟩
  exact (go_comp X P K.face l K.face v K.base x.val).trans
    ((x.property K.face _ (𝟙 _) (by rw [← Category.assoc, hv, Category.id_comp, Category.comp_id])).trans
      (go_id X P K.face x.val))

/-- Evaluation at any specified toric leg recovers the Taylor module there. -/
def iso (l : a.chTest ⟶ T) : M(l) ≅ chValue (crystal X P) T :=
  let K := Cover.choose a T
  letI : IsIso (toFixed X P l K) := (ConcreteCategory.isIso_iff_bijective (toFixed X P l K)).mpr
    (toFixed_bijective X P l K)
  show M(l) ≅ down X P K from asIso (toFixed X P l K)

/-- Compatibility of the recovered module with restrictions on all legs. -/
theorem iso_natural (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) (x : M(l)) :
    ((crystal X P).obj.map f.op.op ((iso X P l).hom x) : chValue (crystal X P) U) =
      (iso X P r).hom (go X P l r f x) := by
  let K := Cover.choose a T
  let L := Cover.choose a U
  apply Subtype.ext (p := fun x => x ∈ fixed X P L)
  change go X P K.face L.face (square K L f) (go X P l K.face K.base x) =
    go X P r L.face L.base (go X P l r f x)
  rw [go_comp, go_comp, square_base]

end Attachment

end Masullo.ADII.Scholze.PComplete.Ch
