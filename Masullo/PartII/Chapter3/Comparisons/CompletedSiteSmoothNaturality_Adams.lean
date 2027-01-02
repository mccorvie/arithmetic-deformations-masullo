module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Flat
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Delta
import Masullo.PartII.Chapter3.PrimewiseComparison.ResPrime
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.QuotSMulTop
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# The completed Adams envelopes of all smooth presentations

Paper: Complete Theorem II.3.7.1.2, p. 202, and Theorem II.3.7.1.4, p. 205. The bounded prisms
`LΛ_(p,I) F^a_V` only depend on the presentation `(R, V)` of a smooth `A₀`-algebra, and the
substitutions extend for every map of presentations. So they form a diagram on all presentations,
and not only on the affine étale charts of a fixed scheme. The proofs are those of
`PrimewiseComparisonStructure_Charts`, where the charts of `X` are replaced by presentations.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory TauCeti
open Masullo.PartII.Chapter2
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted

universe u

section Marked

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Presentation (A ⧸ G.I)
local notation "Δ" => SimplexCategory
local notation "vars(" i ")" =>
  Presentation.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Presentation.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local instance pcs_prime : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variables `T_{j,v}` and their evaluations
`T_{j,v} ↦ v` present the smooth algebra `R`. The kernel is `Presentation.kernel`. -/
@[expose] def toOrders (C : Presentation (A ⧸ G.I)) (a : ℕ) :
    AllOrders.Presentation G C.R.ring (C.Variables a) where
  finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
  gen t := t.2.val
  adjoin := by
    refine (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I)
      (fun t : C.Variables a => (t.2.val : C.R.ring))).trans ((AlgHom.range_eq_top _).mpr ?_)
    intro z
    obtain ⟨x, hx⟩ := C.generates z
    let d : C.V → C.Variables a := fun v => (0, v)
    exact ⟨MvPolynomial.rename d x, (MvPolynomial.eval₂Hom_rename
      (algebraMap (A ⧸ G.I) C.R.ring) d (fun t => t.2.val) x).trans hx⟩
  smooth := C.R.property

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (proof). The bounded prisms `LΛ_(p,I) F^a_V`, for all
presentations `(R, V)` of smooth `A₀`-algebras and all degrees `a`, as a diagram of `δ`-algebras over
`B`. On the charts of a smooth scheme it is the diagram underlying `markedCharts`. -/
structure AdamsPresentations where
  D : ℭ × Δ ⥤ CommAlgCat.{u} B
  δ (i : ℭ × Δ) : DeltaRing p.val (D.obj i)
  Q (i : ℭ × Δ) : @TauCeti.Prism p.val _ (D.obj i) _ (δ i)
  bounded (i : ℭ × Δ) : (Q i).IsBounded
  ideal_eq (i : ℭ × Δ) : (Q i).ideal = cartierIdeal J.prism p (D.obj i)
  base_delta (i : ℭ × Δ) (b : B) : (δ i).delta (algebraMap B (D.obj i) b) =
    algebraMap B (D.obj i) ((completedBaseEquiv J.prism p).symm
      ((J.prism.completedDeltaRing p (J.normalization.bounded p)).delta
        (completedBaseEquiv J.prism p b)))
  map_delta {i j : ℭ × Δ} (g : i ⟶ j) (x : D.obj i) :
    (D.map g).hom ((δ i).delta x) = (δ j).delta ((D.map g).hom x)
  ring (i : ℭ × Δ) : AdicCompletion H(i) F(i) ≃+* D.obj i
  poly (i : ℭ × Δ) : P(i) →+* D.obj i
  poly_eq (i : ℭ × Δ) (x : P(i)) :
    poly i x = ring i (algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap P(i) F(i) x))
  base (i : ℭ × Δ) (a : A) :
    poly i (algebraMap A P(i) a) = algebraMap B (D.obj i)
      (toCompletedBase J.prism p (algebraMap A (AdicCompletion G.I A) a))
  substitution {i j : ℭ × Δ} (g : i ⟶ j) (x : P(i)) :
    (D.map g).hom (poly i x) =
      poly j (MvPolynomial.rename (Presentation.substitute g.1 g.2) x)
  frobenius (i : ℭ × Δ) (x : P(i)) :
    poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x) =
      (poly i x) ^ p.val + p.val * (δ i).delta (poly i x)

end Marked

section
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
local notation "B(" p ")" => CompletedBase G p
local notation "baseIdeal" p => Ideal.span {((p : ℕ) : A)} ⊔ G.I
variable (p : Nat.Primes)
local notation "Bₚ" => CompletedBase G p
local instance pcs_p (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
private theorem normalization_ideal_flat (N : Normalization G) : Module.Flat A G.I := by
  rcases N.principal with h | ⟨h, hh, he⟩
  · rw [h]
    infer_instance
  · let f := LinearMap.toSpanSingleton A A h
    have hf : Function.Injective f := fun a b hab => (isLeftRegular_iff_isRegular.mp hh).right hab
    let e := LinearEquiv.ofInjective f hf ≪≫ₗ
      LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton h).trans he.symm)
    exact Module.Flat.of_linearEquiv e.symm

private theorem completedBase_hom_ext {T : Type*} [CommRing T]
    {J : Ideal T} [IsHausdorff J T] (p : Nat.Primes)
    {b₁ b₂ : B(p) →+* T} {f : A →+* T}
    (hf : (baseIdeal p).map f ≤ J)
    (h₁ : b₁.comp (algebraMap A B(p)) = f) (h₂ : b₂.comp (algebraMap A B(p)) = f) :
    b₁ = b₂ := by
  let H := (baseIdeal p)
  let e : B(p) ≃ₐ[A] AdicCompletion H A := completedBaseEquiv G p
  let alg := algebraMap A (AdicCompletion H A)
  have hfg : H.FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  have hcoe (b : B(p) →+* T) (hb : b.comp (algebraMap A B(p)) = f) :
      (b.comp e.symm.toRingHom).comp alg = f :=
    RingHom.ext fun x => (congrArg b (e.symm.commutes x)).trans (RingHom.congr_fun hb x)
  let _ := f.toAlgebra
  let lift (b : B(p) →+* T) (hb : b.comp (algebraMap A B(p)) = f) :
      AdicCompletion H A →ₐ[A] T :=
    { b.comp e.symm.toRingHom with commutes' := RingHom.congr_fun (hcoe b hb) }
  have he := AdicCompletion.algHom_ext_of_isHausdorff H hfg J (lift b₁ h₁) (lift b₂ h₂)
    (RingHom.congr_fun ((hcoe b₁ h₁).trans (hcoe b₂ h₂).symm))
    (fun x hx => (RingHom.congr_fun (hcoe b₁ h₁) x).symm ▸ hf (Ideal.mem_map_of_mem f hx))
  apply RingHom.ext
  intro x
  have hx := AlgHom.congr_fun he (e x)
  exact (congrArg b₁ (e.symm_apply_apply x).symm).trans
    (hx.trans (congrArg b₂ (e.symm_apply_apply x)))
include N in
private theorem resolution_phi_le :
    (baseIdeal p).map (G.phi p) ≤ baseIdeal p := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  exact sup_le_sup_left (N.adams_I _ p.property.ne_zero) _

private theorem resolution_base_delta {T : Type u} [CommRing T] [DeltaRing p.val T]
    (c : A →+* T) (b : Bₚ →+* T) (hb : b.comp (algebraMap A Bₚ) = c)
    (hc : IsAdicComplete ((baseIdeal p).map c) T) (hp : IsRegular (p.val : T))
    (hφ : c.comp (G.phi p) = (DeltaRing.frobenius p.val T).comp c) (x : Bₚ) :
    DeltaRing.delta p.val (b x) = b ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p x))) := by
  let := (completedBase_delta N p).choose
  have hB (a : A) : DeltaRing.frobenius p.val Bₚ (algebraMap A Bₚ a) =
      algebraMap A Bₚ (G.phi p a) := by
    have hd : DeltaRing.delta p.val (algebraMap A Bₚ a) =
        algebraMap A Bₚ (canonicalDelta G.lambda p a) := by
      rw [show DeltaRing.delta p.val (algebraMap A Bₚ a) = _ from
        (completedBase_delta N p).choose_spec _, (completedBaseEquiv G p).commutes,
        G.completedDeltaRing_apply, (completedBaseEquiv G p).symm.commutes]
    rw [DeltaRing.frobenius_apply, hd, GlobalPrism.phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special p, map_add, map_mul, map_natCast, map_pow]
  have hδ : DeltaRing.IsDeltaMap p.val b := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius hp b).mpr
    apply completedBase_hom_ext p (J := (baseIdeal p).map c) (f := c.comp (G.phi p))
    · rw [← Ideal.map_map]
      exact Ideal.map_mono (resolution_phi_le N p)
    · exact RingHom.ext fun a => (congrArg b (hB a)).trans (RingHom.congr_fun hb _)
    · rw [RingHom.comp_assoc, hb, hφ]
  exact (hδ.map_delta x).symm.trans (congrArg b ((completedBase_delta N p).choose_spec x))


private theorem pcs_base {T : Type u} [CommRing T] (c : A →+* T)
    (hc : IsAdicComplete ((baseIdeal p).map c) T) :
    ∃ b : B(p) →+* T, b.comp (algebraMap A B(p)) = c := by
  let e := completedBaseEquiv G p
  have h : (baseIdeal p).map c ≤ (baseIdeal p).map c := le_rfl
  let l := AdicCompletion.liftOfComplete c h
  exact ⟨l.comp e.toRingHom, RingHom.ext fun x =>
    (congrArg l (e.commutes x)).trans (AdicCompletion.liftOfComplete_algebraMap _ h x)⟩

end

section
open scoped nonZeroDivisors
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
local notation "Â" => AdicCompletion G.I A
local notation "H" => (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "H'" => (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "ι" => algebraMap A Â

include J in
private theorem pcs_regs {T : Type u} [CommRing T] (c : Â →+* T) (hc : c.Flat)
    (ψ : A →+* A) (hψ : G.I.map ψ ≤ G.I) :
    ∀ d ∈ N.denoms, IsLeftRegular (c (ι (ψ d))) := by
  let := c.toAlgebra
  have : Module.Flat Â T := hc
  have : IsAdicComplete J.prism.I Â := J.normalization.complete
  have : Module.Flat Â J.prism.I := normalization_ideal_flat J.normalization
  have : IsAddTorsionFree (Â ⧸ J.prism.I) := J.normalization.torsionFree
  let f := (Ideal.Quotient.mk J.prism.I).comp ((ι).comp ψ)
  have hreg : N.denoms ≤ (nonZeroDivisors (Â ⧸ J.prism.I)).comap f.toMonoidHom := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      change f (z : A) ∈ nonZeroDivisors _
      rw [map_intCast, ← isRegular_iff_mem_nonZeroDivisors, ← isLeftRegular_iff_isRegular,
        isLeftRegular_iff_right_eq_zero_of_mul]
      intro y hy
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hz).mp (by simpa only [zsmul_eq_mul] using hy)
    · rintro _ ⟨n, hn, rfl⟩
      have ha : ∃ z : ℤ, z ≠ 0 ∧ N.d n - (z : A) ∈ G.I := by
        by_cases h : IsPrimePow n
        · obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff n).mp h
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
          refine ⟨q, Int.natCast_ne_zero.mpr hq.ne_zero, Ideal.Quotient.eq.mp ?_⟩
          rw [Int.cast_natCast, map_natCast]
          exact N.residue_primePow ⟨q, hq⟩ j
        exact ⟨1, one_ne_zero, Ideal.Quotient.eq.mp
          (by rw [Int.cast_one, map_one]; exact N.residue_mixed n ⟨hn, h⟩)⟩
      obtain ⟨z, hz, h⟩ := ha
      have he : f (N.d n) = f (z : A) := Ideal.Quotient.eq.mpr (by
        rw [← map_sub, J.ideal_eq]
        exact Ideal.mem_map_of_mem _ (hψ (Ideal.mem_map_of_mem ψ h)))
      change f (N.d n) ∈ nonZeroDivisors _
      rw [he, map_intCast, ← isRegular_iff_mem_nonZeroDivisors, ← isLeftRegular_iff_isRegular,
        isLeftRegular_iff_right_eq_zero_of_mul]
      exact fun y hy => (IsAddTorsionFree.zsmul_eq_zero_iff_right hz).mp (by simpa only [zsmul_eq_mul] using hy)
  intro d hd
  have h : IsLeftRegular (ι (ψ d)) :=
    (TauCeti.IsDerivedComplete.of_isAdicComplete (I := J.prism.I) (M := Â)).isLeftRegular_of_quotient
      J.prism.locallyPrincipal.fg (isRegular_iff_mem_nonZeroDivisors.mpr (hreg hd)).left
  exact ((isLeftRegular_iff_isRegular.mp h).isSMulRegular.of_flat (S := T)).isLeftRegular

variable {σ : Type u} (K : Ideal (MvPolynomial σ A))
local notation "P" => MvPolynomial σ A
local notation "F" => AllOrders.adams N σ k K
local notation "L" => Ideal.map (algebraMap A F) H
local notation "W" => AdicCompletion L F
local notation "j" => algebraMap F W
local notation "y" => RingHom.comp j (algebraMap P F)
local notation "a₀" => RingHom.comp j (algebraMap A F)

private theorem pcs_self {S : Type u} [CommRing S] (M : Ideal S) (hm : M.FG) :
    IsAdicComplete (M.map (algebraMap S (AdicCompletion M S))) (AdicCompletion M S) :=
  (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hm)

private theorem pcs_complete : IsAdicComplete ((H).map a₀) W := by
  have := N.noetherian
  rw [← Ideal.map_map]
  exact pcs_self L (Ideal.FG.map (H).fg_of_isNoetherianRing _)

private theorem pcs_extend : ∃ c : Â →+* W, c.comp ι = a₀ := by
  have := pcs_complete N k p K
  have h : G.I.map a₀ ≤ (H).map a₀ := Ideal.map_mono le_sup_right
  exact ⟨AdicCompletion.liftOfComplete a₀ h, RingHom.ext fun x =>
    AdicCompletion.liftOfComplete_algebraMap _ h x⟩

private theorem pcs_ideal {T : Type u} [CommRing T] (c : Â →+* T) :
    (H').map c = (H).map (c.comp ι) := by
  rw [J.ideal_eq, Ideal.map_sup, Ideal.map_map, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, map_natCast, map_natCast]

private theorem pcs_cont {T : Type u} [CommRing T] {U : Ideal T} [IsHausdorff U T]
    (c : A →+* T) (hc : (H).map c ≤ U) {r s : W →+* T}
    (hr : r.comp a₀ = c) (hs : s.comp a₀ = c) (he : r.comp j = s.comp j) : r = s := by
  have := N.noetherian
  refine AdicCompletion.ringHom_ext (J := U) (Ideal.FG.map (H).fg_of_isNoetherianRing _) ?_ ?_ he
  · apply Ideal.map_le_iff_le_comap.mp
    simp only [Ideal.map_map, hr]
    exact hc
  · apply Ideal.map_le_iff_le_comap.mp
    simp only [Ideal.map_map, hs]
    exact hc

private theorem pcs_adams_ext {T : Type u} [CommRing T] {U : Ideal T} [IsHausdorff U T]
    (c : A →+* T) (hc : (H).map c ≤ U) (hd : ∀ d ∈ N.denoms, IsLeftRegular (c d))
    {r s : W →+* T} (hs : s.comp a₀ = c) (he : r.comp y = s.comp y) : r = s := by
  have h (x : P) : r (y x) = s (y x) := RingHom.congr_fun he x
  refine pcs_cont N k p K c hc ((RingHom.ext fun x => h (algebraMap A P x)).trans hs) hs ?_
  refine RingHom.ext fun z => ?_
  obtain ⟨⟨x, d⟩, hx⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid P N.denoms) z.val
  have hx' : z * algebraMap P F d.val = algebraMap P F x := Subtype.ext hx
  obtain ⟨d, hd', hval⟩ := d.property
  rw [← hval] at hx'
  have hm : s (y (algebraMap A P d)) = c d := RingHom.congr_fun hs d
  apply (isLeftRegular_iff_isRegular.mp (hd d hd')).right
  have h1 : r (j z) * c d = r (y x) := by
    rw [← hm, ← h]
    exact ((map_mul r _ _).symm.trans (congrArg r ((map_mul j _ _).symm.trans (congrArg j hx'))))
  have h2 : s (j z) * c d = s (y x) := by
    rw [← hm]
    exact ((map_mul s _ _).symm.trans (congrArg s ((map_mul j _ _).symm.trans (congrArg j hx'))))
  exact h1.trans ((h x).trans h2.symm)

end
section Single

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Presentation (A ⧸ G.I)
local notation "Δ" => SimplexCategory
local notation "vars(" i ")" =>
  Presentation.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Presentation.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

local instance pcs_p2 : Fact p.val.Prime := ⟨p.property⟩
local notation "Â" => AdicCompletion G.I A
local notation "ι" => algebraMap A Â
local notation "H₀" => (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "H₁" => (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "K(" i ")" =>
  Presentation.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "W(" i ")" => AdicCompletion H(i) F(i)
local notation "j(" i ")" => algebraMap F(i) W(i)
local notation "y(" i ")" => RingHom.comp j(i) (algebraMap P(i) F(i))
local notation "a₀(" i ")" => RingHom.comp j(i) (algebraMap A F(i))
local notation "c(" i ")" => Exists.choose (pcs_extend N k p K(i))
local notation "ψ" => G.psi p.val p.property.ne_zero

private theorem pcs_joint (i : ℭ × Δ) :
    IsAdicComplete ((H₁).map c(i)) W(i) := by
  rw [pcs_ideal N p J, (pcs_extend N k p K(i)).choose_spec]
  exact pcs_complete N k p K(i)

private theorem pcs_baseMap (i : ℭ × Δ) :
    ∃ b : B →+* W(i), b.comp (algebraMap Â B) = c(i) :=
  pcs_base p c(i) (pcs_joint N k p J i)

local notation "b(" i ")" => Exists.choose (pcs_baseMap N k p J i)
private def pcs_ringObj (i : ℭ × Δ) : CommAlgCat.{u} B :=
  letI := (b(i)).toAlgebra
  CommAlgCat.of B W(i)
local notation "obj(" i ")" => pcs_ringObj N k p J i
local notation "sub(" g ")" => Presentation.substitute (Prod.fst g) (Prod.snd g)

private theorem pcs_base_eq (i : ℭ × Δ) (x : A) :
    y(i) (algebraMap A P(i) x) = b(i) (algebraMap Â B (ι x)) :=
  ((RingHom.congr_fun (pcs_baseMap N k p J i).choose_spec (ι x)).trans
    (RingHom.congr_fun (pcs_extend N k p K(i)).choose_spec x)).symm

private theorem pcs_respects {i l : ℭ × Δ} (s : W(i) →+* W(l))
    (hs : s.comp a₀(i) = a₀(l)) : s.comp c(i) = c(l) := by
  have := pcs_complete N k p K(l)
  have := N.noetherian
  have he : (s.comp c(i)).comp ι = a₀(l) := by
    rw [RingHom.comp_assoc, (pcs_extend N k p K(i)).choose_spec, hs]
  have hc := (pcs_extend N k p K(l)).choose_spec
  refine AdicCompletion.ringHom_ext (J := (H₀).map a₀(l)) G.I.fg_of_isNoetherianRing ?_ ?_
    (he.trans hc.symm)
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
      ((congrArg (Ideal.map · G.I) he).trans_le (Ideal.map_mono le_sup_right)))
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
      ((congrArg (Ideal.map · G.I) hc).trans_le (Ideal.map_mono le_sup_right)))

private theorem pcs_raw_substitute {i l : ℭ × Δ} (g : i ⟶ l) :
    ∃ s : W(i) →+* W(l), s.comp a₀(i) = a₀(l) ∧ ∀ x : P(i),
      s (y(i) x) = y(l) (MvPolynomial.rename sub(g) x) := by
  let a := N.adamsMap k sub(g) (Presentation.kernel_substitute g.1 g.2)
  let t := (j(l)).comp a.toRingHom
  have ha : t.comp (algebraMap A F(i)) = a₀(l) := RingHom.ext fun x => congrArg j(l) (a.commutes x)
  have ht : (H(i)).map t ≤ (H₀).map a₀(l) :=
    (Ideal.map_map _ _).trans_le (congrArg (H₀).map ha).le
  have := pcs_complete N k p K(l)
  let s := AdicCompletion.liftOfComplete t ht
  have hs : s.comp a₀(i) = a₀(l) := RingHom.ext fun x =>
    (AdicCompletion.liftOfComplete_algebraMap t ht _).trans (RingHom.congr_fun ha x)
  refine ⟨s, hs, fun x => ?_⟩
  exact (AdicCompletion.liftOfComplete_algebraMap t ht _).trans
    (congrArg j(l) (show a (algebraMap P(i) F(i) x) =
      algebraMap P(l) F(l) (MvPolynomial.rename sub(g) x) from
      Subtype.ext (N.renameLocalization_algebraMap sub(g) x)))

private theorem pcs_substitute {i l : ℭ × Δ} (g : i ⟶ l) :
    ∃ s : obj(i) ⟶ obj(l), ∀ x : P(i),
      s.hom (y(i) x) = y(l) (MvPolynomial.rename sub(g) x) := by
  obtain ⟨s,hs,hpoly⟩ := pcs_raw_substitute N k p g
  have hc := pcs_respects N k p (i := i) (l := l) s hs
  have := pcs_joint N k p J l
  have hb : s.comp b(i) = b(l) := by
    apply completedBase_hom_ext (G := J.prism) p (J := (H₁).map c(l)) (f := c(l)) le_rfl
    · rw [RingHom.comp_assoc, (pcs_baseMap N k p J i).choose_spec, hc]
    · exact (pcs_baseMap N k p J l).choose_spec
  let u : obj(i) →ₐ[B] obj(l) := { toRingHom := s, commutes' := RingHom.congr_fun hb }
  exact ⟨CommAlgCat.ofHom (X := obj(i)) (Y := obj(l)) u, hpoly⟩

private structure PcsPoint (i : ℭ × Δ) where
  flat : (c(i)).Flat
  δ : DeltaRing p.val W(i)
  phi (x : P(i)) : y(i) (AllOrders.polyPsi G _ p.val p.property.ne_zero x) =
    y(i) x ^ p.val + p.val * δ.delta (y(i) x)

local notation "D(" i ")" => PcsPoint N k p i

include J in
private theorem pcs_preg {i : ℭ × Δ} (E : D(i)) : IsRegular (p.val : W(i)) := by
  have hp : (p.val : A) ∈ N.denoms := Submonoid.subset_closure
    (Or.inl ⟨p.val, Int.natCast_ne_zero.mpr p.property.ne_zero, (Int.cast_natCast _).symm⟩)
  have hr := pcs_regs N J c(i) E.flat (RingHom.id _) (by rw [Ideal.map_id]) _ hp
  simpa only [RingHom.id_apply, map_natCast] using isLeftRegular_iff_isRegular.mp hr

local notation "φ(" E "," i ")" => @DeltaRing.frobenius p.val W(i) _ _ (PcsPoint.δ E)

private theorem pcs_frob {i : ℭ × Δ} (E : D(i)) :
    (φ(E,i)).comp a₀(i) = (a₀(i)).comp ψ := by
  let := E.δ
  refine RingHom.ext fun x => ?_
  exact (DeltaRing.frobenius_apply (p := p.val) (y(i) (algebraMap A P(i) x))).trans
    ((E.phi _).symm.trans (congrArg y(i) (AllOrders.polyPsi_C _ _ _ _ _)))

private theorem pcs_frob_ext {i : ℭ × Δ} (E : D(i)) :
    (c(i)).comp (J.prism.phi p) = (φ(E,i)).comp c(i) := by
  have := N.noetherian
  have := pcs_complete N k p K(i)
  have hc := (pcs_extend N k p K(i)).choose_spec
  have hr : ((φ(E,i)).comp c(i)).comp ι = (a₀(i)).comp ψ := by
    rw [RingHom.comp_assoc, hc, pcs_frob]
  have hl : ((c(i)).comp (J.prism.phi p)).comp ι = (a₀(i)).comp ψ := by
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, GlobalPrism.phi, J.prism.special.coe_adamsRingHom,
      J.adams _ p.property.ne_zero, AllOrders.Prism.psi_apply]
    exact RingHom.congr_fun hc _
  have h : G.I.map ((a₀(i)).comp ψ) ≤ (H₀).map a₀(i) := by
    rw [← Ideal.map_map]
    exact Ideal.map_mono ((N.psi_I _ _).trans le_sup_right)
  refine AdicCompletion.ringHom_ext (J := (H₀).map a₀(i)) G.I.fg_of_isNoetherianRing ?_ ?_
    (hl.trans hr.symm)
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
      ((congrArg (Ideal.map · G.I) hl).trans_le h))
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
      ((congrArg (Ideal.map · G.I) hr).trans_le h))

private theorem pcs_ext {i l : ℭ × Δ} (E : D(l)) {r s : obj(i) ⟶ obj(l)}
    (h : ∀ x : P(i), r.hom (y(i) x) = s.hom (y(i) x)) : r = s := by
  have := pcs_complete N k p K(l)
  have hs : s.hom.toRingHom.comp a₀(i) = a₀(l) := by
    refine RingHom.ext fun x => ?_
    exact (congrArg s.hom (pcs_base_eq N k p J i x)).trans
      ((s.hom.commutes _).trans (pcs_base_eq N k p J l x).symm)
  have hd (d) (hd : d ∈ N.denoms) : IsLeftRegular (a₀(l) d) := by
    rw [← (pcs_extend N k p K(l)).choose_spec]
    exact pcs_regs N J c(l) E.flat (RingHom.id _) (by rw [Ideal.map_id]) d hd
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun (pcs_adams_ext N k p K(i)
    (U := (H₀).map a₀(l)) a₀(l) le_rfl hd (r := r.hom.toRingHom) hs (RingHom.ext h))))

private theorem pcs_delta {i l : ℭ × Δ} (g : i ⟶ l) (E : D(i)) (E' : D(l))
    (r : obj(i) ⟶ obj(l)) (h : ∀ x : P(i),
      r.hom (y(i) x) = y(l) (MvPolynomial.rename sub(g) x)) (z : W(i)) :
    r.hom (E.δ.delta z) = E'.δ.delta (r.hom z) := by
  let := E.δ
  let := E'.δ
  have := pcs_complete N k p K(l)
  have hr : r.hom.toRingHom.comp a₀(i) = a₀(l) := RingHom.ext fun x =>
    (h _).trans (congrArg y(l) ((MvPolynomial.rename sub(g)).commutes x))
  let r₀ : W(i) →+* W(l) := r.hom.toRingHom
  refine DeltaRing.IsDeltaMap.map_delta (f := r₀)
    ((DeltaRing.isDeltaMap_iff_comp_frobenius (pcs_preg N k p J E') r₀).mpr ?_) z
  apply pcs_adams_ext N k p K(i) (U := (H₀).map a₀(l)) ((a₀(l)).comp ψ)
  · rw [← Ideal.map_map]
    apply Ideal.map_mono
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    exact sup_le_sup_left (N.psi_I _ _) _
  · rw [← (pcs_extend N k p K(l)).choose_spec]
    exact pcs_regs N J c(l) E'.flat ψ (N.psi_I _ _)
  · exact (RingHom.comp_assoc _ _ _).trans
      ((congrArg (φ(E',l)).comp hr).trans (pcs_frob N k p E'))
  · refine RingHom.ext fun x => ?_
    have h₁ : φ(E,i) (y(i) x) = y(i) (AllOrders.polyPsi G _ p.val p.property.ne_zero x) :=
      (DeltaRing.frobenius_apply _).trans (E.phi x).symm
    have h₂ : φ(E',l) (y(l) (MvPolynomial.rename sub(g) x)) =
        y(l) (AllOrders.polyPsi G _ p.val p.property.ne_zero (MvPolynomial.rename sub(g) x)) :=
      (DeltaRing.frobenius_apply _).trans (E'.phi _).symm
    exact (congrArg r.hom h₁).trans ((h _).trans
      ((congrArg y(l) (AllOrders.rename_polyPsi (G := G) sub(g) _ _ _)).trans
        (h₂.symm.trans (congrArg (φ(E',l)) (h x).symm))))


private theorem pcs_point (i : ℭ × Δ) : Nonempty D(i) := by
  obtain ⟨δ, hδ⟩ := AllOrders.jointAdams_delta N vars(i) K(i) p k
  exact ⟨⟨(toOrders i.1 i.2.len).jointAdams_flat N k H₀ le_sup_right c(i)
    (pcs_extend N k p K(i)).choose_spec, δ, hδ⟩⟩

private theorem pcs_reduce (E : ∀ i, D(i)) : Nonempty (AdamsPresentations N k p J) := by
  let s {i l : ℭ × Δ} (g : i ⟶ l) := (pcs_substitute N k p J g).choose
  have hs {i l : ℭ × Δ} (g : i ⟶ l) := (pcs_substitute N k p J g).choose_spec
  let U : ℭ × Δ ⥤ CommAlgCat.{u} B :=
    { obj := fun i => obj(i)
      map := s
      map_id := fun i => pcs_ext N k p J (E i) (fun x => (hs (𝟙 i) x).trans
        (congrArg y(i) (MvPolynomial.rename_id_apply x)))
      map_comp := fun {i l m} g h => pcs_ext N k p J (E m) fun x =>
        (hs (g ≫ h) x).trans ((congrArg y(m) (MvPolynomial.rename_rename sub(g) sub(h) x).symm).trans
          ((hs h _).symm.trans (congrArg (s h).hom (hs g x).symm))) }
  have hq (i : ℭ × Δ) :
      letI := (E i).δ; ∃ Q : TauCeti.Prism p.val W(i), Q.IsBounded ∧ Q.ideal = cartierIdeal J.prism p obj(i) := by
    let := (E i).δ
    obtain ⟨Q, hQ, hI⟩ := resolution_prism_of_flat_complete J.normalization p c(i) (E i).flat
      (pcs_joint N k p J i) (pcs_frob_ext N k p J (E i))
    exact ⟨Q, hQ, hI.trans ((congrArg (J.prism.J p).map
      (pcs_baseMap N k p J i).choose_spec.symm).trans (Ideal.map_map _ _).symm)⟩
  choose Q hQ hI using hq
  refine ⟨⟨U, fun i => (E i).δ, Q, hQ, hI, ?_, fun g => pcs_delta N k p J g (E _) (E _) (s g) (hs g),
      fun _ => RingEquiv.refl _, fun i => y(i), fun _ _ => rfl, pcs_base_eq N k p J,
      fun g => hs g, fun i => (E i).phi⟩⟩
  intro i
  let := (E i).δ
  exact resolution_base_delta J.normalization p c(i) b(i) (pcs_baseMap N k p J i).choose_spec
    (pcs_joint N k p J i) (pcs_preg N k p J (E i)) (pcs_frob_ext N k p J (E i))


/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The joint completions on all presentations of smooth
`A₀`-algebras form a diagram of bounded prisms with toric polynomial Frobenius. -/
theorem adamsPresentations_nonempty : Nonempty (AdamsPresentations N k p J) :=
  pcs_reduce N k p J (fun i => Classical.choice (pcs_point N k p i))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The chosen diagram of completed Adams envelopes,
simultaneously for all presentations of smooth `A₀`-algebras and all degrees. -/
def adamsPresentations : AdamsPresentations N k p J :=
  Classical.choice (adamsPresentations_nonempty N k p J)

section Rigidity

variable {σ : Type u} (K₀ : Ideal (MvPolynomial σ A))
local notation "P₀" => MvPolynomial σ A
local notation "F₀" => AllOrders.adams N σ k K₀
local notation "W₀" => AdicCompletion (Ideal.map (algebraMap A F₀) H₀) F₀
local notation "v₀" => RingHom.comp (algebraMap F₀ W₀) (algebraMap P₀ F₀)

include J in
/-- Two maps of completed envelopes over a scalar substitution agree as
soon as they agree on the polynomial variables. The scalar substitution
may be Frobenius. -/
theorem presentationAdams_hom_ext (i : ℭ × Δ) (τ : A →+* A) (ht : G.I.map τ ≤ G.I)
    {r s : W₀ →+* W(i)} (hs : ∀ x : A, s (v₀ (algebraMap A P₀ x)) = a₀(i) (τ x))
    (he : ∀ x : P₀, r (v₀ x) = s (v₀ x)) : r = s := by
  have := pcs_complete N k p K(i)
  obtain ⟨E⟩ := pcs_point N k p i
  apply pcs_adams_ext N k p K₀ (U := (H₀).map a₀(i)) ((a₀(i)).comp τ)
  · rw [← Ideal.map_map]
    apply Ideal.map_mono
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    exact sup_le_sup_left ht _
  · rw [← (pcs_extend N k p K(i)).choose_spec]
    exact pcs_regs N J c(i) E.flat τ ht
  · exact RingHom.ext hs
  · exact RingHom.ext he

private theorem pcs_flat_regular {S : Type u} [CommRing S] (f : A →+* S)
    (hf : f.Flat) (x : A) (hx : IsLeftRegular x) : IsLeftRegular (f x) := by
  let := f.toAlgebra
  have : Module.Flat A S := hf
  exact ((isLeftRegular_iff_isRegular.mp hx).isSMulRegular.of_flat (S := S)).isLeftRegular

open scoped Pointwise

include N in
private theorem pcs_flat_pair {S : Type u} [CommRing S] (f : A →+* S) (hf : f.Flat)
    (x : A) (hx : IsLeftRegular x) (hI : G.I = Ideal.span {x})
    (y z : S) (h : (p.val : S) * y = f x * z) : ∃ w, y = f x * w := by
  let := f.toAlgebra
  have : Module.Flat A S := hf
  have hr : IsSMulRegular (A ⧸ Ideal.span {x}) (p.val : A) := by
    rw [← hI]
    have := N.flat
    have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro a ha
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using ha)
  have hs : RingTheory.Sequence.IsWeaklyRegular A [x, (p.val : A)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨(isLeftRegular_iff_isRegular.mp hx).isSMulRegular,
      ((QuotSMulTop.equivQuotSpanSingleton x).isSMulRegular_congr _).mpr hr⟩
  have hs' := hs.of_flat (S := S)
  simp only [List.map_cons, List.map_nil, map_natCast] at hs'
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hs'
  have hmem : (p.val : S) • y ∈ f x • (⊤ : Submodule S S) :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, Submodule.mem_top, h.symm⟩
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (mem_of_isSMulRegular_quotient_of_smul_mem hs'.2 hmem)
  exact ⟨w, hw.symm⟩

private theorem pcs_flat_base (i : ℭ × Δ) : (a₀(i)).Flat := by
  have := N.noetherian
  obtain ⟨E⟩ := pcs_point N k p i
  rw [← (pcs_extend N k p K(i)).choose_spec]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A Â)).comp E.flat

/-- Regular elements from the original base remain regular on every
completed smooth chart, by flatness of the two coefficient maps. -/
theorem presentationAdams_regular_base (i : ℭ × Δ) (x : A) (hx : IsLeftRegular x) :
    IsLeftRegular (a₀(i) x) := by
  exact pcs_flat_regular _ (pcs_flat_base N k p i) x hx

/-- On a smooth chart, p is regular modulo a regular generator of I. -/
theorem presentationAdams_pair (i : ℭ × Δ) (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (y z : W(i)) (h : (p.val : W(i)) * y = a₀(i) x * z) :
    ∃ w, y = a₀(i) x * w :=
  pcs_flat_pair N p _ (pcs_flat_base N k p i) x hx hI y z h

include J in
/-- The prime is regular on every smooth completed chart. -/
theorem presentationAdams_regular (i : ℭ × Δ) : IsRegular (p.val : W(i)) :=
  pcs_preg N k p J (Classical.choice (pcs_point N k p i))

/-- There is only one coefficient map to a completed chart extending
the map from A, by continuity for each of the two completions. -/
theorem presentationAdams_base_ext (i : ℭ × Δ) {r s : B →+* W(i)}
    (hr : ∀ a : A, r (toCompletedBase J.prism p (ι a)) = a₀(i) a)
    (hs : ∀ a : A, s (toCompletedBase J.prism p (ι a)) = a₀(i) a) : r = s := by
  have := N.noetherian
  have := pcs_complete N k p K(i)
  have := pcs_joint N k p J i
  have h (t : B →+* W(i)) (ht : ∀ a : A, t (toCompletedBase J.prism p (ι a)) = a₀(i) a) :
      t.comp (algebraMap Â B) = c(i) := by
    have he : (t.comp (algebraMap Â B)).comp ι = a₀(i) := RingHom.ext ht
    have hc := (pcs_extend N k p K(i)).choose_spec
    refine AdicCompletion.ringHom_ext (J := (H₀).map a₀(i)) G.I.fg_of_isNoetherianRing ?_ ?_
      (he.trans hc.symm)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
      exact Ideal.map_mono le_sup_right
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hc]
      exact Ideal.map_mono le_sup_right
  exact completedBase_hom_ext (G := J.prism) p (J := (H₁).map c(i)) le_rfl (h r hr) (h s hs)

end Rigidity

end Single

end Masullo.ADIV.CompletedEtaleComparison
