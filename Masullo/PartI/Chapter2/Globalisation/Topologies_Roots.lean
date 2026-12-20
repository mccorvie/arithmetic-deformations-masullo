module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Integral
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
import Masullo.PartI.Chapter2.Globalisation.Topologies_Roots_Imports

/-! # The denominators in the normal bundle calculation

We test their images in residue fields, including those of positive characteristic.
This gives a criterion valid both for the integral coefficient ring and its fibres. -/

namespace Masullo.Complete.Globalisation
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Hab.PowerDescent.NormalCone
local notation "S" => Polynomial ℤ

section Roots
variable {k : Type} [CommRing k] (ρ : S →+* k)

private theorem rootOfCycl {n : ℕ} (ht : ρ (cycl n) = 0) :
    (Polynomial.cyclotomic n k).IsRoot (ρ Polynomial.X) := by
  have e : Polynomial.eval₂RingHom (ρ.comp Polynomial.C) (ρ Polynomial.X) = ρ := by
    apply Polynomial.ringHom_ext
    · intro i
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic _ (ρ.comp Polynomial.C),
    Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, e]
  exact ht

private theorem regularAtOne [IsDomain k] {n : ℕ} (hn : 1 < n)
    (ht : ρ (cycl n) = 0) (hc : (n : k) ≠ 0) : ρ h ≠ 0 := by
  have : NeZero (n : k) := ⟨hc⟩
  rw [h, map_sub, map_one, sub_ne_zero]
  exact (Polynomial.isRoot_cyclotomic_iff.mp (rootOfCycl ρ ht)).ne_one hn

private theorem exactOrder [IsDomain k] {p a : ℕ} (hp : p.Prime)
    (ht : ρ (cycl (p ^ a)) = 0) (hπ : IsUnit (ρ h)) :
    (p : k) ≠ 0 ∧ IsPrimitiveRoot (ρ Polynomial.X) (p ^ a) := by
  have hr := rootOfCycl ρ ht
  have hn : (p : k) ≠ 0 := by
    intro hz
    have : Fact p.Prime := ⟨hp⟩
    have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    have : NeZero ((1 : ℕ) : k) := ⟨by rw [Nat.cast_one]; exact one_ne_zero⟩
    rw [← mul_one (p ^ a), Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hr
    have he := hr.pow_eq_one
    rw [pow_one] at he
    rw [h, map_sub, he, map_one, sub_self] at hπ
    exact hπ.ne_zero rfl
  have : NeZero ((p ^ a : ℕ) : k) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hn⟩
  exact ⟨hn, Polynomial.isRoot_cyclotomic_iff.mp hr⟩

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. When Φₚᵃ(q) vanishes but
q − 1 is invertible, the prime p and all the other prime-power cyclotomics
are units. This is precisely the multiplicative set for the integral normal
bundle computation of Theorem I.1.6.3.1. -/
private theorem normalDenominators {p a : ℕ} (hp : p.Prime)
    (ht : ρ (cycl (p ^ a)) = 0) (hπ : IsUnit (ρ h)) :
    ∀ s : completeDenominators p (p ^ a), IsUnit (ρ s.val) := by
  have he : completeDenominators p (p ^ a) ≤ (IsUnit.submonoid k).comap ρ.toMonoidHom := by
    rw [completeDenominators, Submonoid.closure_le]
    intro x hx
    change IsUnit (ρ x)
    by_contra hn
    obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits (a := ρ x) hn
    let f := (Ideal.Quotient.mk I).comp ρ
    have hπ' : IsUnit (f h) := hπ.map (Ideal.Quotient.mk I)
    have h0 : f (cycl (p ^ a)) = 0 := by rw [RingHom.comp_apply, ht, map_zero]
    have hx0 : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxI
    obtain ⟨h1, h2⟩ := exactOrder f hp h0 hπ'
    rcases hx with rfl | ⟨j, hj, hne, rfl⟩
    · rw [map_natCast] at hx0
      exact h1 hx0
    · obtain ⟨l, b, hl, _, rfl⟩ := (isPrimePow_nat_iff j).mp hj
      exact hne ((exactOrder f hl hx0 hπ').2.unique h2)
  exact fun s => he s.property

/-- At the characteristic-two point of Φ₃, q − 1 is already a unit. -/
private theorem unit_at_three (h2 : (2 : k) = 0) (ht : ρ (cycl 3) = 0) :
    IsUnit (ρ h) := by
  rw [cycl, Polynomial.cyclotomic_three, map_add, map_add, map_pow, map_one] at ht
  rw [h, map_sub, map_one]
  refine (isUnit_iff_exists_inv).mpr ⟨ρ Polynomial.X, ?_⟩
  linear_combination ht - (ρ Polynomial.X + 1) * h2

end Roots

noncomputable section
section NormalBase

variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "J" => (Ideal.span {algebraMap S U (cycl n)})
local notation "L" => (U ⧸ J)
local notation "π" => (Ideal.Quotient.mk J)
local notation "ιL" => (RingHom.comp π (algebraMap S U))

private theorem unit_normal (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) : IsUnit (ιL h) := by
  have := completeBase_localization p n
  have hp : IsUnit (ιL (p : S)) := by
    have hm : (p : S) ∈ completeDenominators p n := Submonoid.subset_closure (Or.inl rfl)
    exact (IsLocalization.map_units U (⟨_, hm⟩ : completeDenominators p n)).map π
  by_contra hc
  obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits (a := ιL h) hc
  let f := (Ideal.Quotient.mk I).comp ιL
  have h0 : f (cycl n) = 0 := by
    change Ideal.Quotient.mk I (π (algebraMap S U (cycl n))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hp' : IsUnit (f (p : S)) := hp.map (Ideal.Quotient.mk I)
  rw [map_natCast] at hp'
  have hnc : (n : L ⧸ I) ≠ 0 := by
    obtain ⟨a, ha⟩ := hpn
    rw [congrArg (Nat.cast : ℕ → (L ⧸ I)) ha.symm, Nat.cast_pow]
    exact pow_ne_zero _ hp'.ne_zero
  exact regularAtOne f hn h0 hnc (Ideal.Quotient.eq_zero_iff_mem.mpr hxI)

/-- A point where Φₙ vanishes and q − 1 is invertible factors through the
coefficient ring S'/(Φₙ) of the integral normal bundle calculation. -/
private theorem normalLift (hpn : ∃ a : ℕ, p ^ a = n)
    {k : Type} [CommRing k] (ρ : S →+* k) (ht : ρ (cycl n) = 0) (hh : IsUnit (ρ h)) :
    ∃ g : L →+* k, ∀ x : S, g (ιL x) = ρ x := by
  have := completeBase_localization p n
  have hd : ∀ s : completeDenominators p n, IsUnit (ρ s.val) := by
    obtain ⟨a, ha⟩ := hpn
    rw [← ha] at ht ⊢
    exact normalDenominators ρ Fact.out ht hh
  let f : U →+* k := IsLocalization.lift hd
  have he (x : S) : f (algebraMap S U x) = ρ x := IsLocalization.lift_eq hd x
  have hz : J ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, he, ht]
  exact ⟨Ideal.Quotient.lift J f (fun x hx => hz hx), fun x =>
    (Ideal.Quotient.lift_mk _ _ _).trans (he x)⟩

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] (f : S →+* O)
local notation "W" => (Localization (Submonoid.powers (f h)))
local notation "w" => (algebraMap O W)

private theorem normalIso (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {cycl n}) :
    ∃ e : L ≃+* W, ∀ s : S, e (ιL s) = w (f s) := by
  have := completeBase_localization p n
  have ht : f (cycl n) = 0 := RingHom.mem_ker.mp (hk ▸ Ideal.subset_span (Set.mem_singleton _))
  have hu : IsUnit (w (f h)) := IsLocalization.Away.algebraMap_isUnit (f h)
  obtain ⟨g, hg⟩ := normalLift p n hpn (RingHom.comp w f)
    (by rw [RingHom.comp_apply, ht, map_zero]) hu
  have hker : RingHom.ker (g.comp π) = J := by
    have hi : Function.Injective w :=
      IsLocalization.injective W (M := Submonoid.powers (f h))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (regularAtOne f hn ht (Nat.cast_ne_zero.mpr (by omega))))
    have hc : (RingHom.ker (g.comp π)).under S = Ideal.span {cycl n} := by
      rw [← hk]
      ext s
      change g (ιL s) = 0 ↔ f s = 0
      rw [hg, RingHom.comp_apply, map_eq_zero_iff _ hi]
    rw [← IsLocalization.map_under (completeDenominators p n) U (RingHom.ker (g.comp π)),
      hc, Ideal.map_span, Set.image_singleton]
  have hgi : Function.Injective g := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hx
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨⟨a, _, j, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (f h)) x
    obtain ⟨s, rfl⟩ := hf a
    change x * w (f h ^ j) = w (f s) at ha
    rw [map_pow] at ha
    obtain ⟨v, hv⟩ := (isUnit_iff_exists_inv).mp ((unit_normal p n hn hpn).pow j)
    refine ⟨ιL s * v, ?_⟩
    have hv' : w (f h) ^ j * g v = 1 := by
      have he : g (ιL h ^ j) = w (f h) ^ j := by rw [map_pow, hg]; rfl
      rw [← he, ← map_mul, hv, map_one]
    rw [map_mul, hg, RingHom.comp_apply, ← ha, mul_assoc, hv', mul_one]
  exact ⟨RingEquiv.ofBijective g ⟨hgi, hgs⟩, hg⟩

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The integral normal bundle
calculation is over S'/(Φₙ). This ring is exactly the localization of
the primitive quotient at the image of q − 1. -/
private theorem normalLocalization (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n)
    (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {cycl n}) :
    ∃ u : O →+* L, (∀ s : S, u (f s) = ιL s) ∧
      (letI := u.toAlgebra; IsLocalization (Submonoid.powers (f h)) L) := by
  obtain ⟨e, he⟩ := normalIso p n f hn hpn hf hk
  let u := e.symm.toRingHom.comp w
  refine ⟨u, fun s => e.symm_apply_eq.mpr (he s).symm, ?_⟩
  let := u.toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (f h))
    (show W ≃ₐ[O] L from AlgEquiv.ofCommutes e.symm (fun _ => rfl))

end NormalBase

section Localization

open CategoryTheory ModuleCat

variable {R B : Type} [CommRing R] [CommRing B]
local notation "loc(" a ")" => Localization (Submonoid.powers a)
local notation "η(" g ")" => Adjunction.unit (extendRestrictScalarsAdj g)

private theorem local_unit (t : R) (D : Type) [CommRing D] [Algebra R D]
    [IsLocalization (Submonoid.powers t) D] (M : ModuleCat.{0} R) :
    IsLocalizedModule (Submonoid.powers t) ((η(algebraMap R D)).app M).hom := by
  let a := algebraMap R D
  let Y := (restrictScalars a).obj (ModuleCat.of D D)
  have : IsScalarTower R D Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : D ≃ₗ[D] Y := LinearEquiv.refl _ _
  let Z := (extendScalars a ⋙ restrictScalars a).obj M
  let v : TensorProduct R D M ≃ₗ[R] Z :=
    (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl R M)).restrictScalars R
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers t)
    (TensorProduct.mk R D M (1 : D)) v

variable (φ : R →+* B) (t : R)
local notation "λR" => algebraMap R loc(t)
variable (D : Type) [CommRing D] [Algebra B D]
local notation "λB" => algebraMap B D

private theorem restrict_unit [IsLocalization (Submonoid.powers (φ t)) D] (M : ModuleCat.{0} B) :
    IsLocalizedModule (Submonoid.powers t)
      ((restrictScalars φ).map ((η(λB)).app M)).hom := by
  let := φ.toAlgebra
  let N := (extendScalars λB ⋙ restrictScalars λB).obj M
  let : Module R M := Module.compHom _ φ
  let : Module R N := Module.compHom _ φ
  have : IsScalarTower R B M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower R B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g : M →ₗ[B] N := ((η(λB)).app M).hom
  have : IsLocalizedModule (Submonoid.powers (algebraMap R B t)) g := local_unit (φ t) D M
  exact IsLocalizedModule.restrictScalars_powers t g

private def isoOfUnits {C : Type*} [Category* C] {P F G : C ⥤ ModuleCat.{0} R}
    (a : P ⟶ F) (b : P ⟶ G)
    (ha : ∀ M, IsLocalizedModule (Submonoid.powers t) (a.app M).hom)
    (hb : ∀ M, IsLocalizedModule (Submonoid.powers t) (b.app M).hom) : F ≅ G := by
  let d (M) : F.obj M ≅ G.obj M :=
    have := ha M
    have := hb M
    (IsLocalizedModule.linearEquiv (Submonoid.powers t) (a.app M).hom (b.app M).hom).toModuleIso
  have h (M) : a.app M ≫ (d M).hom = b.app M := by
    have := ha M
    have := hb M
    ext x
    exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers t) (a.app M).hom (b.app M).hom x
  refine NatIso.ofComponents d (fun {M N} f => ?_)
  have := ha M
  have := hb N
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers t) (a.app M).hom (b.app N).hom
  change (a.app M ≫ F.map f ≫ (d N).hom).hom = (a.app M ≫ (d M).hom ≫ G.map f).hom
  rw [← Category.assoc, ← a.naturality, Category.assoc, h, ← Category.assoc, h, b.naturality]

/-- Extending to B, then inverting t on the restricted modules, is naturally
extension to B[1/φ(t)] followed by restriction. -/
private def localCoefficientIso [IsLocalization (Submonoid.powers (φ t)) D] :
    extendScalars φ ⋙ restrictScalars φ ⋙ extendScalars λR ⋙ restrictScalars λR ≅
      extendScalars ((λB).comp φ) ⋙ restrictScalars ((λB).comp φ) := by
  let a := Functor.whiskerLeft (restrictScalars φ) (η(λR))
  let b := Functor.whiskerRight (η(λB)) (restrictScalars φ)
  let d := isoOfUnits t a b (fun M => local_unit t loc(t) ((restrictScalars φ).obj M))
    (restrict_unit φ t D)
  exact Functor.isoWhiskerLeft (extendScalars φ) d ≪≫
    Functor.isoWhiskerRight (extendScalarsComp φ λB).symm (restrictScalars λB ⋙ restrictScalars φ) ≪≫
    Functor.isoWhiskerLeft (extendScalars ((λB).comp φ)) (restrictScalarsComp φ λB).symm

end Localization

section Points

open CategoryTheory ModuleCat
variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "J" => (Ideal.span {algebraMap S U (cycl n)})
local notation "L" => (U ⧸ J)
local notation "ιL" => (RingHom.comp (Ideal.Quotient.mk J) (algebraMap S U))
local notation "ι" => algebraMap S Habiro
local notation "λh" => algebraMap Habiro (Localization (Submonoid.powers (ι h)))

private theorem primitive_eval : Function.Surjective (evalZetaO n) ∧
    RingHom.ker (evalZetaO n) = Ideal.span {cycl n} := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Om, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext ((Polynomial.aeval_subalgebra_coe f (Om n) (zetaO n)).trans hf)⟩
  · have hz := zeta_isPrimitiveRoot n
    ext s
    rw [RingHom.mem_ker, Subtype.ext_iff, Ideal.mem_span_singleton, cycl,
      Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos n)]
    change (Polynomial.aeval (zetaO n) s : CyclotomicField n ℚ) = 0 ↔ _
    rw [Polynomial.aeval_subalgebra_coe]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos n)) s

private theorem point_zero : ιL (cycl n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem point_factor : ιL (a n) = 0 := by
  have hd : cycl n ∣ a n := by
    rw [← Ideal.mem_span_singleton, ← (primitive_eval n).2, RingHom.mem_ker]
    exact evalZetaO_a n
  exact zero_dvd_iff.mp ((point_zero p n) ▸ (map_dvd ιL hd) : (0 : L) ∣ ιL (a n))

/-- The Habiro point with values in the coefficient ring S'/(Φₙ) of
the integral normal bundle computation (Complete I.1.6.3.1, p. 44). -/
public def normalPoint : Habiro →+* L := habiroPoint ιL n (point_factor p n)

/-- The normal bundle point sends q to its tautological class. -/
public theorem normalPoint_polynomial (s : S) : normalPoint p n (ι s) = ιL s :=
  habiroPoint_algebraMap ιL n (point_factor p n) s

private theorem point_ext (hn : 1 < n) {B : Type} [CommRing B] (g g' : Habiro →+* B)
    (hz : g (ι (cycl n)) = 0) (hz' : g' (ι (cycl n)) = 0)
    (he : ∀ s, g (ι s) = g' (ι s)) : g = g' := by
  have ht : IsTaylorOrCyclotomic (cycl n) := Or.inr ⟨n, hn, rfl⟩
  have hs := (quotient_bijective ht (s := 1) le_rfl).surjective
  ext x
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz₀⟩ := hy
  rw [← sub_sub_cancel (ι s) x, hz₀, map_sub, map_mul, hz, zero_mul, sub_zero, he, map_sub,
    map_mul, hz', zero_mul, sub_zero]

/-- The kernel and image of evaluation at a primitive root, before localization. -/
public theorem primitive_quotient (m : ℕ) [NeZero m] (hm : 1 < m) :
    Function.Surjective (zetaOHom m) ∧ RingHom.ker (zetaOHom m) = Ideal.span {ι (cycl m)} := by
  have e (x : Habiro) : (zetaOHom m x : CyclotomicField m ℚ) = zetaHom m x := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj m x)
    rw [zetaOHom, habiroPoint, zetaHom, RingHom.comp_apply, RingHom.comp_apply, ← hf,
      Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact Polynomial.aeval_subalgebra_coe f (Om m) (zetaO m)
  constructor
  · intro x
    obtain ⟨s, rfl⟩ := (primitive_eval m).1 x
    exact ⟨ι s, habiroPoint_algebraMap _ _ _ _⟩
  · rw [← zetaHom_ker hm]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, Subtype.ext_iff, e]
    rfl

private theorem normalFactor (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) :
    ∃ u : (Om n) →+* L, u.comp (zetaOHom n) = normalPoint p n ∧
      (letI := u.toAlgebra; IsLocalization (Submonoid.powers (zetaOHom n (ι h))) L) := by
  obtain ⟨hf, hk⟩ := primitive_eval n
  obtain ⟨u, hu, hum⟩ := normalLocalization p n (evalZetaO n) hn hpn hf hk
  let := u.toAlgebra
  have e (s : S) : u (zetaOHom n (ι s)) = ιL s := by
    rw [zetaOHom, habiroPoint_algebraMap, hu]
  have hh : IsLocalization (Submonoid.powers (zetaOHom n (ι h))) L := by
    rw [zetaOHom, habiroPoint_algebraMap]
    exact hum
  have he : (algebraMap (Om n) L).comp (zetaOHom n) = normalPoint p n := by
    apply point_ext n hn
    · exact (e (cycl n)).trans (point_zero p n)
    · rw [normalPoint_polynomial, point_zero]
    · exact fun s => (e s).trans (normalPoint_polynomial p n s).symm
  exact ⟨u, he, hh⟩

/-- The normal bundle point is flat over the primitive Habiro quotient. -/
public theorem normalPoint_flat_factor (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) :
    ∃ g : (Habiro ⧸ Ideal.span {ι (cycl n)}) →+* L,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = normalPoint p n := by
  obtain ⟨u, hu, hum⟩ := normalFactor p n hn hpn
  let := u.toAlgebra
  have hu' : u.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Submonoid.powers (zetaOHom n (ι h))))
  obtain ⟨hs, he⟩ := primitive_quotient n hn
  rw [← he]
  let f := (zetaOHom n).kerLift
  have hf : Function.Bijective f := by
    refine ⟨RingHom.kerLift_injective _, fun x => ?_⟩
    obtain ⟨b, rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  exact ⟨u.comp f, (RingHom.Flat.of_bijective hf).comp hu', hu⟩

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. Extending to ℤ[ζₙ] and
inverting ζₙ − 1 amounts to extending to S'/(Φₙ), naturally in the module. -/
public theorem normalCoefficientIso (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) :
    Nonempty (extendScalars.{0, 0, 0} (zetaOHom n) ⋙ restrictScalars (zetaOHom n) ⋙
      extendScalars λh ⋙ restrictScalars λh ≅
        extendScalars (normalPoint p n) ⋙ restrictScalars (normalPoint p n)) := by
  obtain ⟨u, he, hu⟩ := normalFactor p n hn hpn
  let := u.toAlgebra
  have : IsLocalization (Submonoid.powers (zetaOHom n (ι h))) L := hu
  rw [← he]
  exact ⟨localCoefficientIso (zetaOHom n) (ι h) L⟩

/-- Paper: Complete Proposition I.2.3.3.2, p. 66. The characteristic-two
point of the third cyclotomic divisor factors through the integral chart. -/
public theorem point_of_three {k : Type} [CommRing k]
    (ρ : Habiro →+* k) (h2 : (2 : k) = 0) (ht : ρ (ι (cycl 3)) = 0) :
    ∃ g : ((completeBase 3 3) ⧸ Ideal.span {algebraMap S (completeBase 3 3) (cycl 3)}) →+* k,
      g.comp (normalPoint 3 3) = ρ := by
  obtain ⟨g, hg⟩ := normalLift 3 3 ⟨1, pow_one _⟩ (ρ.comp ι) ht (unit_at_three _ h2 ht)
  refine ⟨g, point_ext 3 (by decide) _ _ ?_ ht ?_⟩
  · rw [RingHom.comp_apply, normalPoint_polynomial, point_zero, map_zero]
  · intro s
    rw [RingHom.comp_apply, normalPoint_polynomial, hg]
    rfl

/-- Paper: Complete I.2.3.3.1, p. 65. The alternating nerve over the
coefficient ring of the integral normal bundle calculation. The extension
of scalars here is ordinary in each cochain degree. -/
@[expose] public def normalNerve :
    Masullo.ADII.Affine.smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} L) ℤ :=
  totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro) ⋙
    (extendScalars (normalPoint p n)).mapHomologicalComplex (.up ℤ)

end Points
end
end Masullo.Complete.Globalisation
