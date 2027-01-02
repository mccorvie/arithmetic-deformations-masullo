module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Reduction
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.QuotSMulTop

/-!
# The joint map on all smooth tests

Paper: Complete Lemma II.3.7.1.1, pp. 201–202, and Theorem II.3.7.1.4, p. 205. On every diagram of
presentations of smooth `A₀`-algebras we construct the map from the factorial limits
`lim_r B^a_{V,r}` to the completed envelopes `LΛ_(p,I) F^a_V`. It is determined by its reductions
modulo the powers of `(p, I)`, so it is natural for all maps of smooth tests and commutes with every
change of the diagram. It is an isomorphism after derived reduction modulo `p` and a generator of `I`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted

universe u v

section
variable {F : Type u} [CommRing F] (S : Masullo.System F)

private theorem jm_cancel (c a : F)
    (hc : Function.Bijective (AllOrders.quotientLimitMap S c))
    (ha : ∀ x : F, c ∣ a * x → c ∣ x)
    (x : S.limit) (hx : S.of c ∣ S.of a * x) : S.of c ∣ x := by
  let q := Ideal.Quotient.mk (Ideal.span {S.of c})
  obtain ⟨w, hw⟩ := hc.2 (q x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hz : q (S.of z) = q x := hw
  have he : c ∣ a * z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hc.1
    rw [map_zero, AllOrders.quotientLimitMap_mk, map_mul]
    suffices q (S.of a * S.of z) = 0 from this
    rw [map_mul, hz, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (map_dvd S.of (ha z he))))

private theorem jm_swap {a c : F} (hr : IsLeftRegular a)
    (hc : ∀ x : F, a ∣ c * x → a ∣ x) (x : F) (hx : c ∣ a * x) : c ∣ x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, rfl⟩ := hc y ⟨x, hy.symm⟩
  exact ⟨z, hr (hy.trans (mul_left_comm _ _ _))⟩

end

section
open AllOrders
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
  (U : AllOrders.Presentation G R σ) (N : Normalized G) (k : Choice) (p : Nat.Primes)

local notation "F" => adams N σ k U.K
local notation "S" => U.system N k
local notation "b" => UncompletedSiteCompletion.generator N

private theorem jm_fractions {h : A} (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    ∀ x : F, algebraMap A F (N.d p.val) ∣ algebraMap A F h * x →
      algebraMap A F (N.d p.val) ∣ x := by
  apply jm_swap
  · let L := Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
    have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
    have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
    intro x y hxy
    apply hf
    simpa only [Algebra.smul_def] using hxy
  obtain ⟨ρ⟩ := AllOrders.exists_reduction_proved U N k
  have hk : RingHom.ker ρ.hom = Ideal.span {algebraMap A F h} := by
    rw [ρ.ker, hI, Ideal.map_span, Set.image_singleton]
  have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : A ⧸ G.I) := by
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  let g := Ideal.Quotient.lift G.I (ρ.hom.comp (algebraMap A F)) fun a ha =>
    RingHom.mem_ker.mp (ρ.ker.ge (Ideal.mem_map_of_mem _ ha))
  have hr : IsLeftRegular (g (Ideal.Quotient.mk G.I (N.d p.val))) := by
    rw [hd, map_natCast]
    have : Module.Flat ℤ U.pdEnvelope.object := (AllOrders.PrimeReduction.presentation_flat U N).1
    have ht := Module.Flat.isSMulRegular_of_isRegular (M := U.pdEnvelope.object)
      (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero))
    exact isLeftRegular_natCast.mpr fun _ _ e => ht (by simpa only [natCast_zsmul] using e)
  intro x hx
  rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_mul] at hx
  rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp hr _ hx

private theorem jm_regular :
    let c := (S).of.comp (algebraMap A F)
    (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y : (S).limit, c b ∣ c (p.val : A) * y → c b ∣ y := by
  intro c
  have hd := U.cartier_regular N k p.val 1 p.property.one_lt (by decide)
  have he := U.cartier_bijective N k p.val 1 p.property.one_lt (by decide)
  rw [pow_one] at hd he
  have hd' : IsLeftRegular (c (N.d p.val)) := hd
  obtain ⟨hi, hb⟩ := UncompletedSiteCompletion.generator_spec N
  have hp : b ∣ N.d p.val - (p.val : A) := by
    rw [← Ideal.mem_span_singleton, ← hi, ← Ideal.Quotient.eq, map_natCast]
    simpa only [zero_add, pow_one] using N.residue_primePow p 0
  refine ⟨hb.imp_right fun h => U.fac_regular_h N k b h hi, fun y hy => ?_⟩
  have h : c b ∣ c (N.d p.val) * y := by
    apply (dvd_sub_left hy).mp
    rw [← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (map_dvd c hp) _
  rcases hb with h0 | hr
  · rw [h0, map_zero, zero_dvd_iff] at h ⊢
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp hd' _ h
  · exact jm_swap hd' (jm_cancel (S) _ _ he (jm_fractions U N k p hr hi)) y h

end

section
variable {A F : Type u} [CommRing A] [CommRing F] [Algebra A F]

-- The categorical limit has the expected coordinates in the concrete
-- ring of compatible residues. We will use the same coordinates for the
-- reduction square and for transporting regularity.
private theorem jm_limit (S : Masullo.System F) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (F ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : F), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    letI := FactorialLimit.limitAlgebra S A
    ∃ t : S.limit ≃ₗ[A] ↥(limit D : ModuleCat.{u} A), ∀ x n,
      limit.π D (OrderDual.toDual (Nat.succPNat n)) (t x) = e n (x.val n) := by
  let := FactorialLimit.limitAlgebra S A
  let M := ModuleCat.of A S.limit
  let p (n : ℕ) : M ⟶ D.obj (OrderDual.toDual n.succPNat) :=
    ModuleCat.ofHom ((e n).toLinearMap.comp
      ({ toFun := fun x : S.limit => x.val n
         map_add' := fun _ _ => rfl
         map_smul' := by
           intro a x
           rw [Algebra.smul_def, Algebra.smul_def]
           rfl } : S.limit →ₗ[A] F ⧸ S.level n))
  let π (r : ℕ+ᵒᵈ) : M ⟶ D.obj r := by
    rcases r with ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact p n
  let c : Cone D := ⟨M, {
    app := π
    naturality := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g <;> try exact False.elim (Nat.lt_irrefl _ (by assumption))
      erw [Category.id_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : S.limit) => ?_)
      change e n (x.val n) = D.map g (e m (x.val m))
      have h : n ≤ m := Nat.le_of_succ_le_succ (leOfHom g)
      rw [← S.compat x h]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val m)
      rw [← hy, Ideal.Quotient.factor_mk]
      exact (he m n g y).symm }⟩
  have hl : Nonempty (IsLimit ((forget (ModuleCat.{u} A)).mapCone c)) := by
    apply (Types.isLimit_iff _).mpr
    intro y hy
    let z (n : ℕ) := (e n).symm (y (OrderDual.toDual n.succPNat))
    have hz (n : ℕ) : e n (z n) = y (OrderDual.toDual n.succPNat) :=
      (e n).apply_symm_apply _
    have h (n : ℕ) : S.step n (z (n + 1)) = z n := by
      let g : OrderDual.toDual (n+1).succPNat ⟶ OrderDual.toDual n.succPNat :=
        homOfLE (show OrderDual.toDual (n+1).succPNat ≤ OrderDual.toDual n.succPNat from Nat.le_succ (n+1))
      apply (e n).injective
      rw [hz, ← hy g, ← hz (n+1)]
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z (n+1))
      rw [← hx]
      exact (he _ _ g x).symm
    let x : S.limit := ⟨z, TauCeti.mem_ringTowerLimit.mpr h⟩
    refine ⟨x, ?_, ?_⟩
    · rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact hz n
    · intro x' hx'
      exact Subtype.ext (funext fun n => (e n).injective
        ((hx' (OrderDual.toDual n.succPNat)).trans (hz n).symm))
  let l := isLimitOfReflects (forget (ModuleCat.{u} A)) hl.some
  refine ⟨(l.conePointUniqueUpToIso (limit.isLimit D)).toLinearEquiv, fun x n => ?_⟩
  exact ConcreteCategory.congr_hom (limit.lift_π c (OrderDual.toDual n.succPNat)) x

end

section
variable {A : Type u} [CommRing A] {S D : Type u} [CommRing S] [CommRing D] {X Y : ModuleCat.{v} A}

private theorem jm_reg_transfer (b p : A) (c : A →+* S) (e : S ≃ X)
    (he : ∀ a x, e (c a * x) = a • e x)
    (h : (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y : S, c b ∣ c p * y → c b ∣ y) :
    JointRegular b p X := by
  constructor
  · refine h.1.imp_right fun hb x y hxy => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact congrArg e (hb (e.injective ((he _ _).trans (hxy.trans (he _ _).symm))))
  · intro y z hy
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨w, hw⟩ := h.2 y ⟨z, e.injective ((he _ _).trans (hy.trans (he _ _).symm))⟩
    exact ⟨e w, (congrArg e hw).trans (he _ _)⟩

private theorem jm_mem (b p : A) (c : A →+* S) (e : S ≃ X)
    (he : ∀ a x, e (c a * x) = a • e x) (ha : ∀ x y, e (x + y) = e x + e y)
    (x : S) :
    x ∈ (Ideal.span {p} ⊔ Ideal.span {b}).map c ↔ ∃ y z, e x = p • y + b • z := by
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hr
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hs
    exact ⟨e y, e z, by rw [ha, he, he]⟩
  · rintro ⟨y, z, h⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ y),
      _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ z), e.injective (by rw [ha, he, he, h])⟩

private theorem jm_transfer (b p : A) (g : X ⟶ Y) (c : A →+* S) (d : A →+* D)
    (e : S ≃ X) (i : D ≃ Y)
    (he : ∀ a x, e (c a * x) = a • e x) (ha : ∀ x y, e (x + y) = e x + e y)
    (hi : ∀ a x, i (d a * x) = a • i x) (hd : ∀ x y, i (x - y) = i x - i y)
    (hr : (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y : S, c b ∣ c p * y → c b ∣ y)
    (hs : (b = 0 ∨ IsLeftRegular (d b)) ∧ ∀ y : D, d b ∣ d p * y → d b ∣ y)
    (t : S →+* D) (ht : ∀ x, g.hom (e x) = i (t x))
    {H : Ideal S} {K : Ideal D} (hH : H = (Ideal.span {p} ⊔ Ideal.span {b}).map c)
    (hK : K = (Ideal.span {p} ⊔ Ideal.span {b}).map d)
    {hle : H ≤ K.comap t} (h : Function.Bijective (Ideal.quotientMap K t hle)) :
    JointFibre b p g := by
  have ha' (x y : D) : i (x + y) = i x + i y :=
    sub_eq_iff_eq_add.mp ((hd (x+y) y).symm.trans (congrArg i (add_sub_cancel_right x y)))
  have hK' (x : D) : x ∈ K ↔ ∃ y z, i x = p • y + b • z := by
    rw [hK]
    exact jm_mem b p d i hi ha' _
  refine ⟨jm_reg_transfer b p c e he hr, jm_reg_transfer b p d i hi hs, ?_, ?_⟩
  · intro x y z hxyz
    obtain ⟨x, rfl⟩ := e.surjective x
    apply (jm_mem b p c e he ha x).mp
    rw [← hH, ← Ideal.Quotient.eq_zero_iff_mem]
    apply h.1
    rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (hK' _).mpr ⟨y, z, (ht x).symm.trans hxyz⟩
  · intro y
    obtain ⟨y, rfl⟩ := i.surjective y
    obtain ⟨x, hx⟩ := h.2 (Ideal.Quotient.mk K y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨e x, ?_⟩
    rw [ht, ← hd]
    exact (hK' _).mp (Ideal.Quotient.eq.mp hx.symm)

end

section Diagrams

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {C : Type (u + 1)} [Category.{u} C] (F₀ : C ⥤ Presentation (A ⧸ G.I))
  (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (E : AdamsPresentations N k p J)

local notation "L" => C × SimplexCategory
local notation "pr(" i ")" => Prod.mk (Functor.obj F₀ (Prod.fst i)) (Prod.snd i)
local notation "vars(" i ")" =>
  Presentation.Variables (Functor.obj F₀ (Prod.fst i)) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Presentation.kernel (Functor.obj F₀ (Prod.fst i)) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k (Presentation.ideal_le_kernel
  (Functor.obj F₀ (Prod.fst i)) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "D" => Functor.curry.obj (ChartSite.levelModules (testLevels F₀ N k))
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The completed envelopes `LΛ_(p,I) F^a_V` of a
diagram of smooth tests, as modules over the original base. -/
@[expose] def testEnvelopes : L ⥤ ModuleCat.{u+1} A :=
  F₀.prod (𝟭 SimplexCategory) ⋙ envelopeModules N k p J E ⋙
    ModuleCat.restrictScalars (toCompletedBase J.prism p) ⋙ ModuleCat.restrictScalars (algebraMap A Â)

local notation "O" => testLimits F₀ N k
local notation "Z" => testEnvelopes F₀ N k p J E
local notation "π(" i "," r ")" => CategoryTheory.Functor.map W (limit.π (Functor.obj D i) (OrderDual.toDual r))
local notation "dE(" i "," m ")" => envelopeReduce N k p J E pr(i) m
local notation "qE(" i "," m ")" => levelReduce N k p pr(i) m

private theorem jm_identity {V : Presentation (A ⧸ G.I)} {g : V ⟶ V} (h : g = 𝟙 V)
    (a : SimplexCategory) (x : AllOrders.adams N (V.Variables a.len) k (V.kernel a.len)) :
    N.adamsMap k (Presentation.substitute g (𝟙 a)) (Presentation.kernel_substitute g (𝟙 a)) x = x := by
  subst h
  exact Subtype.ext (RingHom.congr_fun (N.renameLocalization_id (σ := V.Variables a.len)) x.val)

private theorem jm_coordinates (i : L) (T : T(i)) :
    letI := FactorialLimit.limitAlgebra T.S A
    ∃ t : T.S.limit ≃ₗ[A] ↥(limit ((D).obj i) : ModuleCat.{u} A), ∀ x r,
      limit.π ((D).obj i) (OrderDual.toDual r) (t x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred) := by
  let := FactorialLimit.limitAlgebra T.S A
  let e (n : ℕ) := (Ideal.quotientEquivAlgOfEq A (T.level n.succPNat)).toLinearEquiv
  obtain ⟨t, ht⟩ := jm_limit T.S ((D).obj i) e (by
    intro m n g x
    have eq := jm_identity N k (F₀.map_id i.1) i.2 x
    exact congrArg (Ideal.Quotient.mk _) eq)
  refine ⟨t, ?_⟩
  rintro x ⟨_ | n, hn⟩
  · exact False.elim (Nat.lt_irrefl _ hn)
  · exact ht x n

/-- Two maps to a completed envelope agree if their reductions modulo all powers of `(p, I)` agree. -/
theorem testEnvelopes_hom_ext (i : L) {X' : ModuleCat.{u+1} A} {g h : X' ⟶ (Z).obj i}
    (he : ∀ m, g ≫ dE(i,m) = h ≫ dE(i,m)) : g = h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply ULift.ext
  apply (E.ring pr(i)).symm.injective
  apply AdicCompletion.ext_evalₐ
  intro m
  exact ULift.up_injective ((envelopeReduce_apply N k p J E pr(i) m (g.hom x).down).symm.trans
    ((ConcreteCategory.congr_hom (he m) x).trans (envelopeReduce_apply N k p J E pr(i) m (h.hom x).down)))

private theorem jm_factor (i : L) (T : T(i)) (m : ℕ) (x : T.S.limit) :
    (qE(i,m)).hom (ULift.up (Ideal.Quotient.factor (T.level (chartOrder p m)).le
      (x.val (chartOrder p m).natPred))) =
      ULift.up (AdicCompletion.evalₐ H(i) m (T.t x)) := by
  refine (levelReduce_apply N k p pr(i) m _).trans (congrArg ULift.up (Eq.trans ?_ (T.eval m x).symm))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (chartOrder p m).natPred)
  rw [← hy]
  rfl

private theorem jm_at (i : L) (T : T(i)) :
    ∃ t : (O).obj i ⟶ (Z).obj i,
      ∀ m, t ≫ dE(i,m) = π(i,chartOrder p m) ≫ qE(i,m) := by
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, he⟩ := jm_coordinates F₀ N k p i T
  let r := (E.ring pr(i)).toRingHom.comp T.t
  have hr (a : A) : r (algebraMap A T.S.limit a) =
      algebraMap B (E.D.obj pr(i)) (toCompletedBase J.prism p (algebraMap A Â a)) := by
    rw [← E.base pr(i) a, E.poly_eq]
    exact congrArg (E.ring pr(i)) (T.of (algebraMap A F(i) a))
  have hs (a : A) (x : T.S.limit) : r (a • x) =
      toCompletedBase J.prism p (algebraMap A Â a) • r x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hr]
  let t : (O).obj i ⟶ (Z).obj i := ModuleCat.ofHom (X := (O).obj i) (Y := (Z).obj i)
    { toFun := fun x => ULift.up (r (e.symm x.down))
      map_add' := fun x y => congrArg ULift.up
        ((congrArg r (map_add e.symm x.down y.down)).trans (r.map_add _ _))
      map_smul' := fun a x => congrArg ULift.up ((congrArg r (map_smul e.symm a x.down)).trans (hs _ _)) }
  refine ⟨t, fun m => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨x⟩ := x
  obtain ⟨x, rfl⟩ := e.surjective x
  have h₁ : (qE(i,m)).hom (ULift.up (limit.π ((D).obj i) (OrderDual.toDual (chartOrder p m)) (e x))) =
      ULift.up (AdicCompletion.evalₐ H(i) m (T.t x)) :=
    (congrArg (fun z => (qE(i,m)).hom (ULift.up z)) (he x (chartOrder p m))).trans
      (jm_factor F₀ N k p i T m x)
  refine (envelopeReduce_apply N k p J E pr(i) m (r (e.symm (e x)))).trans (Eq.trans ?_ h₁.symm)
  apply congrArg ULift.up
  rw [e.symm_apply_apply]
  exact congrArg (AdicCompletion.evalₐ H(i) m) ((E.ring pr(i)).symm_apply_apply (T.t x))

private theorem jm_glue {V : Type*} [Category* V] {X X' Y Y' Q Q' M M' : V} {a : X ⟶ X'} {t : X ⟶ Y}
    {s : X' ⟶ Y'} {b : Y ⟶ Y'} {d : Y ⟶ Q} {d' : Y' ⟶ Q'} {w : Q ⟶ Q'} {x : X ⟶ M} {x' : X' ⟶ M'}
    {q : M ⟶ Q} {q' : M' ⟶ Q'} {c : M ⟶ M'} (h₁ : a ≫ x' = x ≫ c) (h₂ : c ≫ q' = q ≫ w)
    (h₃ : b ≫ d' = d ≫ w) (ht : t ≫ d = x ≫ q) (hs : s ≫ d' = x' ≫ q') :
    (a ≫ s) ≫ d' = (t ≫ b) ≫ d' := by
  rw [Category.assoc, hs, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc, h₃,
    ← Category.assoc, ← Category.assoc, ht]

-- The transition map at a fixed factorial order.
private def jm_step {i j : L} (g : i ⟶ j) (r : ℕ+) :
    (W).obj (((D).obj i).obj (OrderDual.toDual r)) ⟶ (W).obj (((D).obj j).obj (OrderDual.toDual r)) :=
  (W).map ((ChartSite.levelModules (testLevels F₀ N k)).map (g, 𝟙 (OrderDual.toDual r)))

private theorem jm_project {i j : L} (g : i ⟶ j) (r : ℕ+) :
    (O).map g ≫ π(j,r) = π(i,r) ≫ jm_step F₀ N k g r :=
  ((W).map_comp _ _).symm.trans ((congrArg (W).map
    (limMap_π ((D).map g) (OrderDual.toDual r))).trans ((W).map_comp _ _))

private theorem jm_finite {i j : L} (g : i ⟶ j) (m : ℕ) :
    ∃ w : (W).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)) ⟶ (W).obj (ModuleCat.of A (F(j) ⧸ H(j) ^ m)),
      (Z).map g ≫ dE(j,m) = dE(i,m) ≫ w ∧
      jm_step F₀ N k g (chartOrder p m) ≫ qE(j,m) = qE(i,m) ≫ w := by
  obtain ⟨w, h, h'⟩ := reduce_naturality N k p J E ((F₀.prod (𝟭 SimplexCategory)).map g) m
  exact ⟨w, h, h'⟩

private theorem jm_natural {i j : L} (g : i ⟶ j)
    {t : (O).obj i ⟶ (Z).obj i} {s : (O).obj j ⟶ (Z).obj j}
    (ht : ∀ m, t ≫ dE(i,m) = π(i,chartOrder p m) ≫ qE(i,m))
    (hs : ∀ m, s ≫ dE(j,m) = π(j,chartOrder p m) ≫ qE(j,m)) :
    (O).map g ≫ s = t ≫ (Z).map g := by
  apply testEnvelopes_hom_ext F₀ N k p J E j
  intro m
  obtain ⟨w, hd, hq⟩ := jm_finite F₀ N k p J E g m
  exact jm_glue (jm_project F₀ N k g (chartOrder p m)) hq hd (ht m) (hs m)

/-- Paper: Complete Lemma II.3.7.1.1, p. 201, and Theorem II.3.7.1.4, p. 205. The map
`lim_r B^a_{V,r} → LΛ_(p,I) F^a_V` on a diagram of smooth tests, natural in all tests and degrees. -/
def presentationJoint : O ⟶ Z where
  app i := (jm_at F₀ N k p J E i (Classical.choice (presentationFactorial_nonempty N k p pr(i)))).choose
  naturality i j g := jm_natural F₀ N k p J E g
    (jm_at F₀ N k p J E i (Classical.choice (presentationFactorial_nonempty N k p pr(i)))).choose_spec
    (jm_at F₀ N k p J E j (Classical.choice (presentationFactorial_nonempty N k p pr(j)))).choose_spec

/-- The map to each joint quotient factors through one factorial stage. -/
theorem presentationJoint_eval (i : L) (m : ℕ) :
    (presentationJoint F₀ N k p J E).app i ≫ dE(i,m) = π(i,chartOrder p m) ≫ qE(i,m) :=
  (jm_at F₀ N k p J E i (Classical.choice (presentationFactorial_nonempty N k p pr(i)))).choose_spec m

/-- A compatible family with every coordinate equal to one is taken
to the unit of the marked ring. -/
theorem presentationJoint_one (i : L) (x : (O).obj i)
    (hx : ∀ r : ℕ+, (limit.π ((D).obj i) (OrderDual.toDual r)).hom x.down =
      (1 : (F₀.obj i.1).Level N k i.2.len r)) :
    ((presentationJoint F₀ N k p J E).app i).hom x = ULift.up (1 : E.D.obj pr(i)) := by
  apply ULift.ext
  apply (E.ring pr(i)).symm.injective
  apply AdicCompletion.ext_evalₐ
  intro m
  let n := chartOrder p m
  let z := ((presentationJoint F₀ N k p J E).app i).hom x
  have he := ConcreteCategory.congr_hom (presentationJoint_eval F₀ N k p J E i m) x
  refine ULift.up_injective ((envelopeReduce_apply N k p J E pr(i) m z.down).symm.trans (he.trans
    ((congrArg (qE(i,m)).hom (congrArg ULift.up (hx n))).trans
      ((levelReduce_apply N k p pr(i) m _).trans ?_))))
  exact congrArg ULift.up ((map_one _).trans (by rw [map_one, map_one]))

/-- Paper: Complete II.3.7.1.1–2, pp. 201–203. A single identification
of the factorial limit gives both the projection formulas for all
factorial orders and the map to the completed marked chart. -/
theorem presentationJoint_coordinates (i : L) (T : T(i)) :
    letI := FactorialLimit.limitAlgebra T.S A
    ∃ t : T.S.limit ≃ₗ[A] ↥(limit ((D).obj i) : ModuleCat.{u} A),
      (∀ x r, limit.π ((D).obj i) (OrderDual.toDual r) (t x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred)) ∧ ∀ x,
      ((presentationJoint F₀ N k p J E).app i).hom (ULift.up (t x)) = ULift.up (E.ring pr(i) (T.t x)) := by
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, he⟩ := jm_coordinates F₀ N k p i T
  refine ⟨e, he, fun x => ?_⟩
  apply ULift.ext
  apply (E.ring pr(i)).symm.injective
  refine Eq.trans ?_ ((E.ring pr(i)).symm_apply_apply (T.t x)).symm
  apply AdicCompletion.ext_evalₐ
  intro m
  have h₁ : (qE(i,m)).hom (ULift.up (limit.π ((D).obj i) (OrderDual.toDual (chartOrder p m)) (e x))) =
      ULift.up (AdicCompletion.evalₐ H(i) m (T.t x)) :=
    (congrArg (fun z => (qE(i,m)).hom (ULift.up z)) (he x (chartOrder p m))).trans
      (jm_factor F₀ N k p i T m x)
  have h₂ := ConcreteCategory.congr_hom (presentationJoint_eval F₀ N k p J E i m) (ULift.up (e x))
  exact ULift.up_injective ((envelopeReduce_apply N k p J E pr(i) m _).symm.trans (h₂.trans h₁))

local notation "b" => UncompletedSiteCompletion.generator N

private theorem jm_source (i : L) (T : T(i)) :
    let c := T.S.of.comp (algebraMap A F(i))
    (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y : T.S.limit, c b ∣ c (p.val : A) * y → c b ∣ y := by
  let U := toOrders (F₀.obj i.1) i.2.len
  have hl : T.S = U.system N k := by
    suffices T.S.level = (U.system N k).level by
      exact (show ∀ S S' : Masullo.System F(i), S.level = S'.level → S = S' from by
        rintro ⟨l, _⟩ ⟨r, _⟩ (e : l = r); subst r; rfl) _ _ this
    funext n
    exact (T.level n.succPNat).trans (U.weighted_eq_factorialLevel N k n.succPNat).symm
  rw [hl]
  exact jm_regular U N k p

local notation "cpl(" i ")" => AdicCompletion H(i) F(i)
local notation "d(" i ")" => RingHom.comp (algebraMap F(i) cpl(i)) (algebraMap A F(i))

include J in
private theorem jm_target (i : L) :
    (b = 0 ∨ IsLeftRegular (d(i) b)) ∧
    ∀ y : cpl(i), d(i) b ∣ d(i) (p.val : A) * y → d(i) b ∣ y := by
  obtain ⟨hi, hb⟩ := UncompletedSiteCompletion.generator_spec N
  refine ⟨hb.imp_right (presentationAdams_regular_base N k p pr(i) b), ?_⟩
  rintro y ⟨z, hz⟩
  rw [map_natCast] at hz
  rcases hb with h | h
  · rw [h, map_zero, zero_dvd_iff]
    rw [h, map_zero, zero_mul] at hz
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp (presentationAdams_regular N k p J pr(i)).left y hz
  · exact presentationAdams_pair N k p pr(i) b h hi y z hz

/-- Paper: Complete Lemma II.3.7.1.1, pp. 201–202. The closed fibre test on
a chart, including the regularity needed for the derived comparison. -/
theorem presentationJoint_residue (i : L) :
    JointFibre b (p.val : A) ((presentationJoint F₀ N k p J E).app i) := by
  let T := Classical.choice (presentationFactorial_nonempty N k p pr(i))
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, -, he⟩ := presentationJoint_coordinates F₀ N k p J E i T
  let s : T.S.limit ≃ (O).obj i := e.toEquiv.trans Equiv.ulift.symm
  let t : cpl(i) ≃ (Z).obj i := (E.ring pr(i)).toEquiv.trans Equiv.ulift.symm
  refine jm_transfer b (p.val : A) _ (T.S.of.comp (algebraMap A F(i))) d(i) s t
    (fun a x => congrArg ULift.up (e.toLinearMap.map_smul a x))
    (fun x y => congrArg ULift.up (map_add e x y)) ?_
    (fun x y => congrArg ULift.up ((E.ring pr(i)).map_sub x y))
    (jm_source F₀ N k p i T) (jm_target F₀ N k p J i) T.t he ?_ ?_
    (presentation_residue_bijective N k p pr(i) T)
  · intro a x
    have hc : E.ring pr(i) (d(i) a) = algebraMap B (E.D.obj pr(i))
        (toCompletedBase J.prism p (algebraMap A Â a)) :=
      (E.poly_eq pr(i) _).symm.trans (E.base pr(i) a)
    apply congrArg ULift.up
    exact ((E.ring pr(i)).map_mul _ _).trans ((congrArg (· * E.ring pr(i) x) hc).trans
      (Algebra.smul_def _ _).symm)
  · rw [Ideal.map_map]
    exact congrArg (Ideal.map _) (congrArg (Ideal.span {(p.val : A)} ⊔ ·)
      (UncompletedSiteCompletion.generator_spec N).1)
  · rw [Ideal.map_map]
    exact congrArg (Ideal.map _) (congrArg (Ideal.span {(p.val : A)} ⊔ ·)
      (UncompletedSiteCompletion.generator_spec N).1)

end Diagrams

end Masullo.ADIV.CompletedEtaleComparison
