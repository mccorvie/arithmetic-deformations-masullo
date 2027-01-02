module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Projections
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Factorial
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap_Imports

/-!
# Comparison of the factorial and marked diagrams

Complete Lemma II.3.7.1.1 and Theorem II.3.7.1.2, pp. 201–203. Work over
the original base, then extend the cochains to the completed base.
The factorial limit and the joint completion have the
same residue. To use this for derived reduction we also check regularity
of the two scalars, passing through the Cartier fibre of the Adams algebra.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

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
variable {A : Type u} [CommRing A]

/-- Regularity of the nonzero equation and of the prime modulo it. -/
structure JointRegular (b p : A) (X : ModuleCat.{v} A) : Prop where
  first : b = 0 ∨ IsSMulRegular X b
  second (y z : X) : p • y = b • z → ∃ w, y = b • w

/-- A map of modules for which ordinary and derived joint reduction agree,
and which becomes an isomorphism under this reduction. -/
structure JointFibre (b p : A) {X Y : ModuleCat.{v} A} (g : X ⟶ Y) : Prop where
  source : JointRegular b p X
  target : JointRegular b p Y
  injective (x : X) (y z : Y) : g.hom x = p • y + b • z → ∃ u v, x = p • u + b • v
  surjective (y : Y) : ∃ x u v, y - g.hom x = p • u + b • v

variable {S D : Type u} [CommRing S] [CommRing D] {X Y : ModuleCat.{v} A}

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

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "D" => Functor.curry.obj (levelModules f N k)
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A

/-- The factorial limits in the universe of the test modules. -/
@[expose] def origDiagram : L ⥤ ModuleCat.{u+1} A :=
  D ⋙ lim ⋙ W

/-- Restrict the marked rings to the original base. -/
@[expose] def markedModules : L ⥤ ModuleCat.{u+1} A :=
  M.test ⋙ structureModules (J.structureMap f) J.normalization p ⋙
    ModuleCat.restrictScalars (toCompletedBase J.prism p) ⋙ ModuleCat.restrictScalars (algebraMap A Â)

local notation "O" => origDiagram f N k
local notation "Z" => markedModules f N k p J M
local notation "π(" i "," r ")" => CategoryTheory.Functor.map W (limit.π (Functor.obj D i) (OrderDual.toDual r))
local notation "a(" i "," m ")" => chartReduction f N k p J M i m

private theorem jm_coordinates (i : L) (T : T(i)) :
    letI := FactorialLimit.limitAlgebra T.S A
    ∃ t : T.S.limit ≃ₗ[A] ↥(limit ((D).obj i) : ModuleCat.{u} A), ∀ x r,
      limit.π ((D).obj i) (OrderDual.toDual r) (t x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred) := by
  let := FactorialLimit.limitAlgebra T.S A
  let e (n : ℕ) := (Ideal.quotientEquivAlgOfEq A (T.level n.succPNat)).toLinearEquiv
  obtain ⟨t, ht⟩ := jm_limit T.S ((D).obj i) e (by
    intro m n g x
    have eq : N.adamsMap k (Masullo.PartII.Chapter2.Chart.substitute (𝟙 i.1) (𝟙 i.2))
        (Masullo.PartII.Chapter2.Chart.kernel_substitute (𝟙 i.1) (𝟙 i.2)) x = x := by
      apply Subtype.ext
      exact RingHom.congr_fun (N.renameLocalization_id (σ := vars(i))) x.val
    exact congrArg (Ideal.Quotient.mk _) eq)
  refine ⟨t, ?_⟩
  rintro x ⟨_ | n, hn⟩
  · exact False.elim (Nat.lt_irrefl _ hn)
  · exact ht x n

private theorem jm_ext (i : L) {X' : ModuleCat.{u+1} A} {g h : X' ⟶ (Z).obj i}
    (he : ∀ m, g ≫ (a(i,m)).d = h ≫ (a(i,m)).d) : g = h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply ULift.ext
  apply (M.ring i).symm.injective
  apply AdicCompletion.ext_evalₐ
  intro m
  exact ULift.up_injective (((a(i,m)).hd (g.hom x).down).symm.trans
    ((ConcreteCategory.congr_hom (he m) x).trans ((a(i,m)).hd (h.hom x).down)))

private theorem jm_at (i : L) (T : T(i)) :
    ∃ t : (O).obj i ⟶ (Z).obj i,
      ∀ m, t ≫ (a(i,m)).d = π(i,chartOrder p m) ≫ (a(i,m)).q := by
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, he⟩ := jm_coordinates f N k p i T
  let r := (M.ring i).toRingHom.comp T.t
  have hr (a : A) : r (algebraMap A T.S.limit a) =
      algebraMap B (M.test.obj i).ring (toCompletedBase J.prism p (algebraMap A Â a)) := by
    rw [← M.base i a, M.poly_eq]
    exact congrArg (M.ring i) (T.of (algebraMap A F(i) a))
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
  let n := chartOrder p m
  let z := limit.π ((D).obj i) (OrderDual.toDual n) (e x)
  refine ((a(i,m)).hd (r (e.symm (e x)))).trans (Eq.trans ?_ ((a(i,m)).hq z).symm)
  apply congrArg ULift.up
  rw [e.symm_apply_apply, show (M.ring i).symm (r x) = T.t x from
    (M.ring i).symm_apply_apply _, T.eval, show z = _ from he x n]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n.natPred)
  rw [← hy]
  rfl

private theorem jm_natural [Smooth f] {i j : L} (g : i ⟶ j)
    {t : (O).obj i ⟶ (Z).obj i} {s : (O).obj j ⟶ (Z).obj j}
    (ht : ∀ m, t ≫ (a(i,m)).d = π(i,chartOrder p m) ≫ (a(i,m)).q)
    (hs : ∀ m, s ≫ (a(j,m)).d = π(j,chartOrder p m) ≫ (a(j,m)).q) :
    (O).map g ≫ s = t ≫ (Z).map g := by
  apply jm_ext f N k p J M j
  intro m
  let a := a(i,m)
  let a' := a(j,m)
  let r := chartOrder p m
  obtain ⟨v, hd, hq⟩ := marked_reduction_naturality f N k p J M g m r
    a.bound a'.bound a.d a'.d a.q a'.q a.hd a'.hd a.hq a'.hq
  have hw : (O).map g ≫ π(j,r) =
      π(i,r) ≫ (W).map ((levelModules f N k).map (g, 𝟙 (OrderDual.toDual r))) := by
    exact ((W).map_comp _ _).symm.trans ((congrArg (W).map
      (limMap_π ((D).map g) (OrderDual.toDual r))).trans ((W).map_comp _ _))
  have hv : (Z).map g ≫ a'.d = a.d ≫ v := hd
  erw [Category.assoc, hs, ← Category.assoc, hw, Category.assoc, hq,
    Category.assoc, hv, ← Category.assoc t, ht, Category.assoc]
  rfl

/-- The comparison on the original diagrams over A. -/
def jointMap [Smooth f] : O ⟶ Z where
  app i := (jm_at f N k p J M i (Classical.choice (factorialChartMap_nonempty f N k p J M i))).choose
  naturality i j g := jm_natural f N k p J M g
    (jm_at f N k p J M i (Classical.choice (factorialChartMap_nonempty f N k p J M i))).choose_spec
    (jm_at f N k p J M j (Classical.choice (factorialChartMap_nonempty f N k p J M j))).choose_spec

/-- The map to each joint quotient factors through one factorial stage. -/
theorem jointMap_eval [Smooth f] (i : L) (m : ℕ) :
    (jointMap f N k p J M).app i ≫ (a(i,m)).d = π(i,chartOrder p m) ≫ (a(i,m)).q :=
  (jm_at f N k p J M i (Classical.choice (factorialChartMap_nonempty f N k p J M i))).choose_spec m

/-- A compatible family with every coordinate equal to one is taken
to the unit of the marked ring. -/
theorem jointMap_one [Smooth f] (i : L) (x : (O).obj i)
    (hx : ∀ r : ℕ+, (limit.π ((D).obj i) (OrderDual.toDual r)).hom x.down =
      (1 : i.1.Level N k i.2.len r)) :
    ((jointMap f N k p J M).app i).hom x = ULift.up (1 : (M.test.obj i).ring) := by
  apply ULift.ext
  apply (M.ring i).symm.injective
  apply AdicCompletion.ext_evalₐ
  intro m
  let a := a(i,m)
  let n := chartOrder p m
  let z := ((jointMap f N k p J M).app i).hom x
  have he := ConcreteCategory.congr_hom (jointMap_eval f N k p J M i m) x
  refine ULift.up_injective ((a.hd z.down).symm.trans (he.trans
    ((congrArg a.q.hom (congrArg ULift.up (hx n))).trans ((a.hq _).trans ?_))))
  exact congrArg ULift.up ((map_one _).trans (by rw [map_one, map_one]))

/-- Paper: Complete II.3.7.1.1–2, pp. 201–203. A single identification
of the factorial limit gives both the projection formulas for all
factorial orders and the map to the completed marked chart. -/
theorem jointMap_coordinates [Smooth f] (i : L) (T : T(i)) :
    letI := FactorialLimit.limitAlgebra T.S A
    ∃ t : T.S.limit ≃ₗ[A] ↥(limit ((D).obj i) : ModuleCat.{u} A),
      (∀ x r, limit.π ((D).obj i) (OrderDual.toDual r) (t x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred)) ∧ ∀ x,
      ((jointMap f N k p J M).app i).hom (ULift.up (t x)) = ULift.up (M.ring i (T.t x)) := by
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, he⟩ := jm_coordinates f N k p i T
  refine ⟨e, he, fun x => ?_⟩
  apply ULift.ext
  apply (M.ring i).symm.injective
  refine Eq.trans ?_ ((M.ring i).symm_apply_apply (T.t x)).symm
  apply AdicCompletion.ext_evalₐ
  intro m
  let n := chartOrder p m
  let z := limit.π ((D).obj i) (OrderDual.toDual n) (e x)
  let y := ((jointMap f N k p J M).app i).hom (ULift.up (e x))
  exact ULift.up_injective (((a(i,m)).hd y.down).symm.trans ((ConcreteCategory.congr_hom
    (jointMap_eval f N k p J M i m) (ULift.up (e x))).trans (((a(i,m)).hq z).trans (by
    rw [T.eval, show z = _ from he x n]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n.natPred)
    rw [← hy]
    rfl))))

local notation "b" => UncompletedSiteCompletion.generator N

private theorem jm_source [Smooth f] (i : L) (T : T(i)) :
    let c := T.S.of.comp (algebraMap A F(i))
    (b = 0 ∨ IsLeftRegular (c b)) ∧ ∀ y : T.S.limit, c b ∣ c (p.val : A) * y → c b ∣ y := by
  let := (chartScalars f i.1.U).toAlgebra
  let U : AllOrders.Presentation G (etaleAlgebra f i.1.U) vars(i) :=
    { finite := inferInstanceAs (Finite (Fin (i.2.len+1) × i.1.V))
      gen := fun t => t.2.val
      adjoin := by
        refine (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I)
          (fun t : vars(i) => (t.2.val : etaleAlgebra f i.1.U))).trans
            ((AlgHom.range_eq_top _).mpr ?_)
        intro z
        obtain ⟨x, hx⟩ := i.1.generates z
        let d : i.1.V → vars(i) := fun v => (0,v)
        exact ⟨MvPolynomial.rename d x, (MvPolynomial.eval₂Hom_rename
          (chartScalars f i.1.U) d (fun t => t.2.val) x).trans hx⟩
      smooth := etaleAlgebra_smooth f i.1.U }
  have hl : T.S = U.system N k := by
    suffices T.S.level = (U.system N k).level by
      exact (show ∀ S S' : Masullo.System F(i), S.level = S'.level → S = S' from by
        rintro ⟨l, _⟩ ⟨r, _⟩ (e : l = r); subst r; rfl) _ _ this
    funext n
    exact (T.level n.succPNat).trans (U.weighted_eq_factorialLevel N k n.succPNat).symm
  rw [hl]
  exact jm_regular U N k p

local notation "C(" i ")" => AdicCompletion H(i) F(i)
local notation "d(" i ")" => RingHom.comp (algebraMap F(i) C(i)) (algebraMap A F(i))

include J in
private theorem jm_target [Smooth f] (i : L) :
    (b = 0 ∨ IsLeftRegular (d(i) b)) ∧
    ∀ y : C(i), d(i) b ∣ d(i) (p.val : A) * y → d(i) b ∣ y := by
  obtain ⟨hi, hb⟩ := UncompletedSiteCompletion.generator_spec N
  refine ⟨hb.imp_right (jointAdams_regular_base f N k p i b), ?_⟩
  rintro y ⟨z, hz⟩
  rw [map_natCast] at hz
  rcases hb with h | h
  · rw [h, map_zero, zero_dvd_iff]
    rw [h, map_zero, zero_mul] at hz
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp (jointAdams_regular f N k p J i).left y hz
  · exact jointAdams_pair f N k p i b h hi y z hz

/-- Paper: Complete Lemma II.3.7.1.1, pp. 201–202. The closed fibre test on
a chart, including the regularity needed for the derived comparison. -/
theorem jointMap_residue [Smooth f] (i : L) :
    JointFibre b (p.val : A) ((jointMap f N k p J M).app i) := by
  let T := Classical.choice (factorialChartMap_nonempty f N k p J M i)
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨e, -, he⟩ := jointMap_coordinates f N k p J M i T
  let s : T.S.limit ≃ (O).obj i := e.toEquiv.trans Equiv.ulift.symm
  let t : C(i) ≃ (Z).obj i := (M.ring i).toEquiv.trans Equiv.ulift.symm
  refine jm_transfer b (p.val : A) _ (T.S.of.comp (algebraMap A F(i))) d(i) s t
    (fun a x => congrArg ULift.up (map_smul e a x))
    (fun x y => congrArg ULift.up (map_add e x y)) ?_
    (fun x y => congrArg ULift.up ((M.ring i).map_sub x y))
    (jm_source f N k p i T) (jm_target f N k p J i) T.t he ?_ ?_
    (joint_residue_bijective f N k p i T)
  · intro a x
    have hc : M.ring i (d(i) a) = algebraMap B (M.test.obj i).ring
        (toCompletedBase J.prism p (algebraMap A Â a)) :=
      (M.poly_eq i _).symm.trans (M.base i a)
    apply congrArg ULift.up
    exact ((M.ring i).map_mul _ _).trans ((congrArg (· * M.ring i x) hc).trans
      (Algebra.smul_def _ _).symm)
  · rw [Ideal.map_map]
    exact congrArg (Ideal.map _) (congrArg (Ideal.span {(p.val : A)} ⊔ ·)
      (UncompletedSiteCompletion.generator_spec N).1)
  · rw [Ideal.map_map]
    exact congrArg (Ideal.map _) (congrArg (Ideal.span {(p.val : A)} ⊔ ·)
      (UncompletedSiteCompletion.generator_spec N).1)

/-- The canonical finite quotient map satisfies the formula on compatible families. -/
theorem jointMap_factor (i : L) (T : T(i)) (m : ℕ) (x : T.S.limit) :
    (a(i,m)).q.hom (ULift.up (Ideal.Quotient.factor (T.level (chartOrder p m)).le
      (x.val (chartOrder p m).natPred))) =
      ULift.up (AdicCompletion.evalₐ H(i) m (T.t x)) := by
  refine ((a(i,m)).hq _).trans (congrArg ULift.up (Eq.trans ?_ (T.eval m x).symm))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (chartOrder p m).natPred)
  rw [← hy]
  rfl

end

section
open DerivedCategory Pretriangulated CochainComplex HomologicalComplex
open scoped Pointwise
variable {A : Type u} [CommRing A] (b p : A)

private def jm_mod : ModuleCat.{u+1} A ⥤ ModuleCat.{u+1} A where
  obj M := ModuleCat.of A (QuotSMulTop b M)
  map f := ModuleCat.ofHom (QuotSMulTop.map b f.hom)
  map_id M := ModuleCat.hom_ext (QuotSMulTop.map_id b M)
  map_comp f g := ModuleCat.hom_ext (QuotSMulTop.map_comp b g.hom f.hom)

private instance jm_mod_additive : (jm_mod b).Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (map_add (QuotSMulTop.map b) f.hom g.hom)

private def jm_q (X : ModuleCat.{u+1} A) : X →ₗ[A] (jm_mod b).obj X :=
  (b • (⊤ : Submodule A X)).mkQ

private theorem jm_q_zero (X : ModuleCat.{u+1} A) (x : X) :
    jm_q b X x = 0 ↔ ∃ y : X, x = b • y := by
  change (Submodule.Quotient.mk x : QuotSMulTop b X) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

private theorem jm_q_surj (X : ModuleCat.{u+1} A) : Function.Surjective (jm_q b X) :=
  (b • (⊤ : Submodule A X)).mkQ_surjective

private theorem jm_second {X : ModuleCat.{u+1} A} (h : JointRegular b p X) :
    IsSMulRegular ((jm_mod b).obj X) p := by
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro x hx
  obtain ⟨x, rfl⟩ := jm_q_surj b X x
  rw [← map_smul, jm_q_zero] at hx
  exact (jm_q_zero _ _ _).mpr (h.second _ _ hx.choose_spec)

private theorem jm_q_kernel (X : ModuleCat.{u+1} A) (x : X) :
    jm_q p _ (jm_q b X x) = 0 ↔ ∃ y z : X, x = p • y + b • z := by
  rw [jm_q_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := jm_q_surj b X y
    rw [← map_smul, ← sub_eq_zero, ← map_sub, jm_q_zero] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨y, z, by rw [add_comm, ← hz, sub_add_cancel]⟩
  · rintro ⟨y, z, rfl⟩
    exact ⟨jm_q b X y, by rw [map_add, (jm_q_zero _ _ _).mpr ⟨z, rfl⟩, add_zero, map_smul]⟩

private theorem jm_iso {X Y : ModuleCat.{u+1} A} {g : X ⟶ Y} (h : JointFibre b p g) :
    IsIso ((jm_mod p).map ((jm_mod b).map g)) := by
  let q (M : ModuleCat.{u+1} A) := (jm_q p _).comp (jm_q b M)
  have hs (M) : Function.Surjective (q M) := (jm_q_surj p _).comp (jm_q_surj b _)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := hs X x
    obtain ⟨y, z, hy⟩ := (jm_q_kernel b p Y (g.hom x)).mp hx
    exact (jm_q_kernel b p X x).mpr (h.injective x y z hy)
  · intro y
    obtain ⟨y, rfl⟩ := hs Y y
    obtain ⟨x, u, v, he⟩ := h.surjective y
    have hh : q Y (y - g.hom x) = 0 := (jm_q_kernel b p Y _).mpr ⟨u,v,he⟩
    rw [map_sub, sub_eq_zero] at hh
    exact ⟨q X x, hh.symm⟩

local notation "F(" r ")" => Functor.mapHomologicalComplex (jm_mod r) (ComplexShape.up ℤ)

private def jm_project (X : CochainComplex (ModuleCat.{u+1} A) ℤ) : X ⟶ (F(b)).obj X where
  f i := ModuleCat.ofHom (jm_q b (X.X i))
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem jm_project_exact (X : CochainComplex (ModuleCat.{u+1} A) ℤ) (h : ∀ i, IsSMulRegular (X.X i) b) :
    ∃ w : (b • 𝟙 X) ≫ jm_project b X = 0,
      (ShortComplex.mk (b • 𝟙 X) (jm_project b X) w).ShortExact := by
  have hex (i : ℤ) : Function.Exact (fun x : X.X i => b • x) ((jm_project b X).f i) := by
    intro x
    change jm_q b _ x = 0 ↔ _
    rw [jm_q_zero]
    simp only [Set.mem_range, eq_comm]
  have w : (b • 𝟙 X) ≫ jm_project b X = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((hex i) _).mpr ⟨x, rfl⟩)
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  exact ModuleCat.shortComplex_shortExact _ (hex i) (h i) (jm_q_surj b _)

private theorem jm_cone_regular {X Y : CochainComplex (ModuleCat.{u+1} A) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) b) (hY : ∀ i, IsSMulRegular (Y.X i) b) (i : ℤ) :
    IsSMulRegular ((mappingCone f).X i) b := by
  let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  apply (a.toLinearEquiv.isSMulRegular_congr b).mpr
  exact fun _ _ h => Prod.ext (hX _ (congrArg Prod.fst h)) (hY _ (congrArg Prod.snd h))

private theorem jm_invert (X : CochainComplex (ModuleCat.{u+1} A) ℤ) (h : ∀ i, IsSMulRegular (X.X i) p)
    (hz : IsZero (Q.obj ((F(p)).obj X))) : IsIso (p • 𝟙 (Q.obj X)) := by
  obtain ⟨w, hw⟩ := jm_project_exact p X h
  rw [← Q.map_id, ← Functor.map_smul]
  exact (Triangle.isZero₃_iff_isIso₁ _ (triangleOfSES_distinguished hw)).mp hz

private theorem jm_iso_zero (X : CochainComplex (ModuleCat.{u+1} A) ℤ) : IsIso (jm_project (0 : A) X) := by
  suffices h : ∀ i, IsIso ((jm_project (0 : A) X).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (jm_q 0 (X.X i))).mpr fun x hx => ?_, jm_q_surj _ _⟩
  obtain ⟨y, hy⟩ := (jm_q_zero _ _ x).mp hx
  exact hy.trans (zero_smul _ _)

private theorem jm_invert_cone (X : CochainComplex (ModuleCat.{u+1} A) ℤ) (h : IsIso (p • 𝟙 (Q.obj X))) :
    IsIso (p • 𝟙 (Q.obj (mappingCone (b • 𝟙 X)))) := by
  let T := Q.mapTriangle.obj (mappingCone.triangle (b • 𝟙 X))
  have hT : T ∈ distTriang _ := mappingCone_triangle_distinguished _
  let φ : T ⟶ T := Triangle.homMk T T (p • 𝟙 _) (p • 𝟙 _) (p • 𝟙 _)
    (by simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
    (by simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
    (by simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.comp_id])
  exact isIso₃_of_isIso₁₂ φ hT hT h h

/-- Degreewise joint reduction tests a map of complexes in the derived
category. The two ordinary quotients of the cone are computed using
short exact sequences. For a zero first scalar the first quotient is
the identity and the prime is invertible already on the original cone. -/
theorem JointFibre.closed {X Y : CochainComplex (ModuleCat.{u+1} A) ℤ} (f : X ⟶ Y) (h : ∀ i, JointFibre b p (f.f i)) :
    ClosedFibreIso b p (Q.map f) := by
  let Z := mappingCone f
  let D := (F(b)).obj Z
  let a := mappingCone.mapHomologicalComplexIso f (jm_mod b)
  have hr (i : ℤ) : IsSMulRegular (D.X i) p :=
    (((HomologicalComplex.eval _ _ i).mapIso a).toLinearEquiv.isSMulRegular_congr p).mpr
      (jm_cone_regular p ((F(b)).map f) (fun j => jm_second b p (h j).source)
        (fun j => jm_second b p (h j).target) i)
  have hz : IsZero (Q.obj ((F(p)).obj D)) := by
    let e := (F(p)).mapIso a ≪≫ mappingCone.mapHomologicalComplexIso ((F(b)).map f) (jm_mod p)
    have hi (i : ℤ) : IsIso (((F(p)).map ((F(b)).map f)).f i) := jm_iso b p (h i)
    have : IsIso ((F(p)).map ((F(b)).map f)) :=
      HomologicalComplex.Hom.isIso_of_components _
    exact (Triangle.isZero₃_of_isIso₁ _
      (mappingCone_triangle_distinguished ((F(p)).map ((F(b)).map f)))
      (by change IsIso (Q.map ((F(p)).map ((F(b)).map f))); infer_instance)).of_iso (Q.mapIso e)
  have hp := jm_invert p D hr hz
  let t := Q.mapTriangle.obj (mappingCone.triangle f)
  refine ⟨Q.obj Z, t.mor₂, t.mor₃, mappingCone_triangle_distinguished f, ?_⟩
  by_cases hb : b = 0
  · subst b
    have : IsIso (jm_project (0 : A) Z) := jm_iso_zero Z
    have hp' : IsIso (p • 𝟙 (Q.obj Z)) := by
      let u := Q.map (jm_project (0 : A) Z)
      rw [← isIso_comp_right_iff _ u, Linear.smul_comp, Category.id_comp,
        ← Category.comp_id u, ← Linear.comp_smul]
      have : IsIso (p • 𝟙 (Q.obj ((F(0)).obj Z))) := hp
      infer_instance
    let t' := Q.mapTriangle.obj (mappingCone.triangle ((0 : A) • 𝟙 Z))
    refine ⟨_, t'.mor₂, t'.mor₃, ?_, jm_invert_cone 0 p Z hp'⟩
    rw [← Q.map_id Z, ← Functor.map_smul]
    exact mappingCone_triangle_distinguished _
  · obtain ⟨w, hw⟩ := jm_project_exact b Z (jm_cone_regular b f
      (fun i => (h i).source.first.resolve_left hb)
      (fun i => (h i).target.first.resolve_left hb))
    refine ⟨Q.obj D, Q.map (jm_project b Z), triangleOfSESδ hw, ?_, hp⟩
    rw [← Q.map_id Z, ← Functor.map_smul]
    exact triangleOfSES_distinguished hw

end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J) (M' : MarkedCharts (π ≫ f) N k p J)

local notation "L" => Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory
local notation "v₀" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "v(" i ")" => Functor.obj v₀ i
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "K(" i ")" => Masullo.PartII.Chapter2.Chart.kernel
  (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k K(i))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "C(" i ")" => AdicCompletion H(i) F(i)
local notation "O(" g ")" => origDiagram g N k
local notation "U" => projectionLift A

/-- Change the scheme under a chart by the given étale map. At each
precision this is the identity on the underlying fractions. -/
@[expose] def origRestriction : v₀ ⋙ O(f) ⟶ O(π ≫ f) :=
  Functor.whiskerRight (Functor.curry.map (levelModulesIso π f N k).inv) (lim ⋙ U)

private theorem jm_restrict_π (i : L) (r : ℕ+) :
    let I := (i, OrderDual.toDual r)
    let D := Functor.curry.obj (levelModules f N k)
    let D' := Functor.curry.obj (levelModules (π ≫ f) N k)
    (origRestriction π f N k).app i ≫ (U).map (limit.π (D'.obj i) I.2) =
      (U).map (limit.π (D.obj v(i)) I.2) ≫ (U).map ((levelModulesIso π f N k).inv.app I) := by
  intro I D D'
  exact ((U).map_comp _ _).symm.trans ((congrArg (U).map
    (limMap_π ((Functor.curry.map (levelModulesIso π f N k).inv).app i) I.2)).trans
    ((U).map_comp _ _))

local notation "Z(" g "," m ")" => markedModules g N k p J m
local notation "ρ" => Exists.choose (marked_restriction_iso π f N k p J M M')

/-- Transport of the marked coefficients along the isomorphism of tests. -/
@[expose] def markedRestriction [Smooth f] : v₀ ⋙ Z(f,M) ⟶ Z(π ≫ f,M') :=
  Functor.whiskerRight (ρ).hom
    (structureModules (J.structureMap f) J.normalization p ⋙
      ModuleCat.restrictScalars (toCompletedBase J.prism p) ⋙
      ModuleCat.restrictScalars (algebraMap A (AdicCompletion G.I A)))

-- Compare the finite quotients without identifying their two types by
-- definitional equality. Polynomial agreement determines the full map.
include J in
private theorem jm_eval_transport [Smooth f] (i : L) (K' : Ideal (MvPolynomial vars(i) A))
    (h : K' = K(i)) :
    let S := AllOrders.adams N vars(i) k K'
    let I := Ideal.map (algebraMap A S) (Ideal.span {(p.val : A)} ⊔ G.I)
    let D := AdicCompletion I S
    ∀ t : D →+* C(i), (∀ x : MvPolynomial vars(i) A,
      t (algebraMap S D (algebraMap _ S x)) = algebraMap F(i) C(i) (algebraMap _ F(i) x)) →
    ∀ (m : ℕ) (z : D) (x : S), AdicCompletion.evalₐ I m z = Ideal.Quotient.mk _ x →
      ∃ y : F(i), x.val = y.val ∧
        AdicCompletion.evalₐ H(i) m (t z) = Ideal.Quotient.mk _ y := by
  subst K'
  intro S I D t ht m z x hx
  have he : t = RingHom.id _ :=
    jointAdams_hom_ext (π ≫ f) N k p J K(i) i (RingHom.id A) (by rw [Ideal.map_id])
      (fun _ => rfl) ht
  exact ⟨x, rfl, by rw [he]; exact hx⟩

private theorem jm_restrict_eval [Smooth f] (i : L) (m : ℕ) (z : (M.test.obj v(i)).ring)
    (x : F(v(i))) (hx : AdicCompletion.evalₐ H(v(i)) m ((M.ring v(i)).symm z) =
      Ideal.Quotient.mk _ x) :
    ∃ y : F(i), x.val = y.val ∧ AdicCompletion.evalₐ H(i) m
      ((M'.ring i).symm ((PrismTest.Hom.ring ((ρ).hom.app i)).hom z)) = Ideal.Quotient.mk _ y := by
  let u := (PrismTest.Hom.ring ((ρ).hom.app i)).hom
  let t := (M'.ring i).symm.toRingHom.comp (u.toRingHom.comp (M.ring v(i)).toRingHom)
  have ht (w : MvPolynomial vars(i) A) :
      t (algebraMap F(v(i)) C(v(i)) (algebraMap (MvPolynomial vars(v(i)) A) F(v(i)) w)) =
      algebraMap F(i) C(i) (algebraMap _ F(i) w) := by
    apply (M'.ring i).injective
    exact ((M'.ring i).apply_symm_apply _).trans ((congrArg u (M.poly_eq v(i) w).symm).trans
      (((marked_restriction_iso π f N k p J M M').choose_spec i w).trans (M'.poly_eq i w)))
  obtain ⟨y, hy, he⟩ := jm_eval_transport π f N k p J i K(v(i))
    (restrictChart_kernel π f i.1 i.2.len) t ht m _ x hx
  exact ⟨y, hy, (congrArg (fun w => AdicCompletion.evalₐ H(i) m ((M'.ring i).symm (u w)))
    ((M.ring v(i)).apply_symm_apply z).symm).trans he⟩

private theorem jm_level [Smooth f] (i : L) (m : ℕ) (x : (O(f)).obj v(i)) (y : F(v(i)))
    (h : (limit.π ((Functor.curry.obj (levelModules f N k)).obj v(i))
      (OrderDual.toDual (chartOrder p m))).hom x.down = Ideal.Quotient.mk _ y) :
    AdicCompletion.evalₐ H(v(i)) m ((M.ring v(i)).symm
      (((jointMap f N k p J M).app v(i)).hom x).down) = Ideal.Quotient.mk _ y := by
  let a := chartReduction f N k p J M v(i) m
  let z := ((jointMap f N k p J M).app v(i)).hom x
  have he := ConcreteCategory.congr_hom (jointMap_eval f N k p J M v(i) m) x
  exact ULift.up_injective ((a.hd z.down).symm.trans (he.trans
    ((congrArg a.q.hom (congrArg ULift.up h)).trans (a.hq (Ideal.Quotient.mk _ y)))))

private theorem jm_sq {C : Type*} [Category* C] {X Y Z P Q W T : C}
    (t : X ⟶ Y) (r : Y ⟶ Z) (d : Z ⟶ T)
    (u : X ⟶ P) (v : P ⟶ Z) (a : P ⟶ Q) (b : X ⟶ W) (e : W ⟶ Q) (q : Q ⟶ T)
    (ha : u ≫ a = b ≫ e) (hv : v ≫ d = a ≫ q)
    (h : (t ≫ r) ≫ d = b ≫ e ≫ q) :
    (t ≫ r) ≫ d = (u ≫ v) ≫ d := by
  rw [Category.assoc u, hv, ← Category.assoc u, ha, Category.assoc b, h]

private theorem jm_finite_etale [Smooth f] (i : L) (m : ℕ) :
    let r := chartOrder p m
    let a := chartReduction (π ≫ f) N k p J M' i m
    let D := Functor.curry.obj (levelModules f N k)
    ((jointMap f N k p J M).app v(i) ≫ (markedRestriction π f N k p J M M').app i) ≫ a.d =
      (U).map (limit.π (D.obj v(i)) (OrderDual.toDual r)) ≫
      (U).map ((levelModulesIso π f N k).inv.app (i, OrderDual.toDual r)) ≫ a.q := by
  intro r a D
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let z := ((jointMap f N k p J M).app v(i)).hom x
  let w := ((markedRestriction π f N k p J M M').app i).hom z
  let s := (limit.π ((Functor.curry.obj (levelModules f N k)).obj v(i))
    (OrderDual.toDual r)).hom x.down
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨y', hyy, hy'⟩ := jm_restrict_eval π f N k p J M M' i m z.down y
    (jm_level π f N k p J M i m x y hy.symm)
  have hs : ((levelModulesIso π f N k).inv.app (i, OrderDual.toDual r)).hom s =
      Ideal.Quotient.mk _ y' := by
    rw [← hy]
    exact levelIso_mk N k π f i.1 i.2.len r y y' hyy
  exact (a.hd w.down).trans ((congrArg ULift.up hy').trans
    (((congrArg a.q.hom (congrArg ULift.up hs)).trans (a.hq (Ideal.Quotient.mk _ y'))).symm))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The chart comparison
commutes with the specified étale identification of marked tests. -/
theorem jointMap_restrict [Smooth f] :
    Functor.whiskerLeft v₀ (jointMap f N k p J M) ≫ markedRestriction π f N k p J M M' =
      origRestriction π f N k ≫ jointMap (π ≫ f) N k p J M' := by
  refine NatTrans.ext (funext fun i => jm_ext (π ≫ f) N k p J M' i ?_)
  intro m
  exact jm_sq _ _ _ _ _ _ _ _ _ (jm_restrict_π π f N k i (chartOrder p m))
    (jointMap_eval (π ≫ f) N k p J M' i m) (jm_finite_etale π f N k p J M M' i m)

end

section
open HomologicalComplex AlgebraicTopology
open scoped Simplicial

variable {A : Type u} [CommRing A] {L L' : Type (u+1)} [Category.{u} L] [Category.{u} L']
  {G D : L ⥤ ModuleCat.{u+1} A} {G' D' : L' ⥤ ModuleCat.{u+1} A}

/-- The module replacement with one copy of the last module per string.
The modules and the set of strings are in the same universe. -/
@[expose] def chartStrings (G : L ⥤ ModuleCat.{u+1} A) :
    CosimplicialObject (ModuleCat.{u+1} A) where
  obj a := ModuleCat.of A (∀ s : Fin (a.len+1) ⥤ L, G.obj (s.obj (Fin.last a.len)))
  map {a b} θ := ModuleCat.ofHom
    { toFun := fun x s => (G.map (s.map (homOfLE
        (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))).hom (x (θ.toOrderHom.toFunctor ⋙ s))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_id a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
    change (G.map (s.map (𝟙 (Fin.last a.len)))).hom (x s) = x s
    rw [s.map_id, G.map_id]
    rfl
  map_comp {a b c} θ η := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
    let i := θ.toOrderHom (Fin.last a.len)
    let j := homOfLE (Fin.le_last (η.toOrderHom (Fin.last b.len)))
    let g := η.toOrderHom.toFunctor.map (homOfLE (Fin.le_last i))
    let y := x ((θ ≫ η).toOrderHom.toFunctor ⋙ s)
    change (G.map (s.map (g ≫ j))).hom y =
      (G.map (s.map j)).hom ((G.map (s.map g)).hom y)
    rw [s.map_comp, G.map_comp]
    rfl

/-- Apply the map of coefficients at the last object after restricting the string. -/
@[expose] def stringPull (v : L' ⥤ L) (a : v ⋙ G ⟶ G') : chartStrings G ⟶ chartStrings G' where
  app _ := ModuleCat.ofHom
    { toFun := fun x s => (a.app _).hom (x (s ⋙ v))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  naturality i j θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom (a.naturality
      (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last i.len))))))
      (x ((θ.toOrderHom.toFunctor ⋙ s) ⋙ v))

/-- Functoriality in the diagram, for a fixed index category. -/
@[expose] def stringMap (t : G ⟶ D) : chartStrings G ⟶ chartStrings D :=
  stringPull (𝟭 L) t

/-- Underlying derived object of a module replacement. -/
@[expose] def stringTotal (A : Type u) [CommRing A] :
    CosimplicialObject (ModuleCat.{u+1} A) ⥤ DerivedCategory (ModuleCat.{u+1} A) :=
  alternatingCofaceMapComplex _ ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- A commuting square at the vertices gives a commuting square on strings. -/
theorem stringMap_pull (v : L' ⥤ L) (a : v ⋙ G ⟶ G') (c : v ⋙ D ⟶ D')
    (t : G ⟶ D) (t' : G' ⟶ D') (h : Functor.whiskerLeft v t ≫ c = a ≫ t') :
    (stringTotal A).map (stringMap t) ≫ (stringTotal A).map (stringPull v c) =
      (stringTotal A).map (stringPull v a) ≫ (stringTotal A).map (stringMap t') := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (NatTrans.ext (funext fun i => ModuleCat.hom_ext
    (LinearMap.ext fun x => funext fun s => ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (s.obj (Fin.last i.len))) (x (s ⋙ v))
variable {b p : A}

private theorem jm_prod_reg {I : Type (u+1)} {X : I → ModuleCat.{u+1} A}
    (h : ∀ i, JointRegular b p (X i)) : JointRegular b p (ModuleCat.of A (∀ i, X i)) := by
  constructor
  · refine or_iff_not_imp_left.mpr fun hb x y he => funext fun i =>
      ((h i).first.resolve_left hb) ?_
    exact congrFun he i
  · intro y z he
    choose w hw using fun i => (h i).second (y i) (z i) (congrFun he i)
    exact ⟨w, funext hw⟩

private theorem jm_prod (t : G ⟶ D) (h : ∀ i, JointFibre b p (t.app i)) (a : SimplexCategory) :
    JointFibre b p ((stringMap t).app a) := by
  let I := Fin (a.len+1) ⥤ L
  let l (s : I) := s.obj (Fin.last a.len)
  refine ⟨jm_prod_reg (X := fun s => G.obj (l s)) (fun s => (h (l s)).source),
    jm_prod_reg (X := fun s => D.obj (l s)) (fun s => (h (l s)).target), ?_, ?_⟩
  · intro x y z e
    choose u v hv using fun s : I => (h (l s)).injective (x s) (y s) (z s) (congrFun e s)
    exact ⟨u,v, funext hv⟩
  · intro y
    choose x u v hv using fun s : I => (h (l s)).surjective (y s)
    exact ⟨x,u,v, funext hv⟩

private theorem jm_reg_iso {X Y : ModuleCat.{u+1} A} (e : X ≅ Y) (h : JointRegular b p Y) :
    JointRegular b p X := by
  refine ⟨h.first.imp_right ((e.toLinearEquiv.isSMulRegular_congr b).mpr), ?_⟩
  intro x y he
  obtain ⟨w, hw⟩ := h.second (e.hom x) (e.hom y) (by rw [← map_smul, he, map_smul])
  exact ⟨e.inv w, by simpa [map_smul] using congrArg e.inv hw⟩

private theorem jm_conjugate {X Y X' Y' : ModuleCat.{u+1} A} {g : X ⟶ Y}
    (e : X' ≅ X) (d : Y' ≅ Y) (h : JointFibre b p g) : JointFibre b p (e.hom ≫ g ≫ d.inv) := by
  refine ⟨jm_reg_iso e h.source, jm_reg_iso d h.target, ?_, ?_⟩
  · intro x y z he
    have hc : g.hom (e.hom x) = p • d.hom y + b • d.hom z := by
      simpa [map_smul] using congrArg d.hom he
    obtain ⟨u,v,hv⟩ := h.injective _ _ _ hc
    exact ⟨e.inv u, e.inv v, by simpa [map_smul] using congrArg e.inv hv⟩
  · intro y
    obtain ⟨x,u,v,hv⟩ := h.surjective (d.hom y)
    exact ⟨e.inv x,d.inv u,d.inv v, by simpa [map_smul] using congrArg d.inv hv⟩

local notation "emb" => ComplexShape.embeddingUpNat

private theorem jm_extend {X Y : CochainComplex (ModuleCat.{u+1} A) ℕ} (t : X ⟶ Y)
    (h : ∀ n, JointFibre b p (t.f n)) (j : ℤ) : JointFibre b p ((extendMap t emb).f j) := by
  by_cases hj : ∃ n, (emb).f n = j
  · obtain ⟨n, hn⟩ := hj
    rw [extendMap_f t emb hn]
    exact jm_conjugate _ _ (h n)
  · have := ModuleCat.isZero_iff_subsingleton.mp (X.isZero_extend_X emb j (fun n hn => hj ⟨n,hn⟩))
    have := ModuleCat.isZero_iff_subsingleton.mp (Y.isZero_extend_X emb j (fun n hn => hj ⟨n,hn⟩))
    exact ⟨⟨Or.inr fun _ _ _ => Subsingleton.elim .., fun _ _ _ => ⟨0, Subsingleton.elim ..⟩⟩,
      ⟨Or.inr fun _ _ _ => Subsingleton.elim .., fun _ _ _ => ⟨0, Subsingleton.elim ..⟩⟩,
      fun _ _ _ _ => ⟨0, 0, Subsingleton.elim ..⟩, fun _ => ⟨0, 0, 0, Subsingleton.elim ..⟩⟩

/-- The finite Koszul test passes through the full products over strings. -/
theorem stringMap_fibre (t : G ⟶ D) (h : ∀ i, JointFibre b p (t.app i)) :
    ClosedFibreIso b p ((stringTotal A).map (stringMap t)) :=
  JointFibre.closed b p _ (jm_extend ((alternatingCofaceMapComplex _).map (stringMap t))
    (fun n => jm_prod t h ⦋n⦌))

/-- Projection to one vertex in degree zero. -/
@[expose] def stringVertex (G : L ⥤ ModuleCat.{u+1} A) (i : L) :
    (stringTotal A).obj (chartStrings G) ⟶ (DerivedCategory.singleFunctor _ 0).obj (G.obj i) :=
  degreeZeroProjection (K := AlternatingCofaceMapComplex.obj (chartStrings G))
    (ModuleCat.ofHom (Y := G.obj i) { toFun := fun x => x ((Functor.const (Fin 1)).obj i)
                                      map_add' := fun _ _ => rfl
                                      map_smul' := fun _ _ => rfl })

private theorem jm_sn {X Y : ModuleCat.{u+1} A} (f : X ⟶ Y) :
    extendMap ((single _ (.up ℕ) 0).map f) emb ≫ (extendSingleIso emb Y 0 0 rfl).hom =
      (extendSingleIso emb X 0 0 rfl).hom ≫ (single _ (.up ℤ) 0).map f := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, extendMap_f _ emb (i := 0) (i' := 0) rfl]
  simp only [extendSingleIso_hom_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

private theorem jm_post {K : CochainComplex (ModuleCat.{u+1} A) ℕ} {M N : ModuleCat.{u+1} A}
    (x : K.X 0 ⟶ M) (g : M ⟶ N) :
    degreeZeroProjection (K := K) x ≫ (DerivedCategory.singleFunctor _ 0).map g =
      degreeZeroProjection (K := K) (x ≫ g) := by
  unfold degreeZeroProjection
  rw [← DerivedCategory.Q_map_single_map, ← Functor.map_comp, Category.assoc, ← jm_sn,
    ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

private theorem jm_pre {C P : CochainComplex (ModuleCat.{u+1} A) ℕ} {M : ModuleCat.{u+1} A}
    (p : C ⟶ P) (r : P.X 0 ⟶ M) :
    DerivedCategory.Q.map (extendMap p ComplexShape.embeddingUpNat) ≫
      degreeZeroProjection (K := P) r = degreeZeroProjection (K := C) (p.f 0 ≫ r) := by
  simp only [degreeZeroProjection, ← Functor.map_comp, ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

/-- Evaluation on a vertex is natural in the coefficients. -/
theorem stringMap_vertex (t : G ⟶ D) (i : L) :
    (stringTotal A).map (stringMap t) ≫ stringVertex D i =
      stringVertex G i ≫ (DerivedCategory.singleFunctor _ 0).map (t.app i) := by
  unfold stringVertex
  erw [jm_post]
  exact jm_pre ((alternatingCofaceMapComplex _).map (stringMap t)) _

end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

/-- Paper: Complete Lemma II.3.7.1.1, pp. 201–202. The full comparison of
the two replacements over A passes both closed fibre tests. -/
theorem jointMap_fibre [Smooth f] :
    ClosedFibreIso (UncompletedSiteCompletion.generator N) (p.val : A)
      ((stringTotal A).map (stringMap (jointMap f N k p J M))) :=
  stringMap_fibre _ (jointMap_residue f N k p J M)

/-- The derived comparison on replacements has the prescribed finite
quotient at every vertex, before extension of scalars. -/
theorem jointMap_vertex [Smooth f]
    (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) (m : ℕ) :
    let a := chartReduction f N k p J M i m
    let π := limit.π ((Functor.curry.obj (levelModules f N k)).obj i)
      (OrderDual.toDual (chartOrder p m))
    let s := DerivedCategory.singleFunctor (ModuleCat.{u+1} A) 0
    (stringTotal A).map (stringMap (jointMap f N k p J M)) ≫
        stringVertex (markedModules f N k p J M) i ≫ s.map a.d =
      stringVertex (origDiagram f N k) i ≫ s.map ((projectionLift A).map π) ≫ s.map a.q := by
  intro a π s
  rw [← Category.assoc, stringMap_vertex, Category.assoc]
  exact congrArg (stringVertex (origDiagram f N k) i ≫ ·) (((s.map_comp _ _).symm.trans
    (congrArg s.map (jointMap_eval f N k p J M i m))).trans (s.map_comp _ _))

end

section
open TensorProduct ModuleCat
open scoped Pointwise

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S]
  {X : ModuleCat.{u+1} A} {Y : ModuleCat.{u+1} S} {b p : A}

private theorem jm_flat (S : Type u) [CommRing S] [Algebra A S] [Module.Flat A S]
    {T : Type (u+1)} [AddCommGroup T] [Module A T] (h : IsSMulRegular T b) :
    IsSMulRegular (S ⊗[A] T) (algebraMap A S b) := by
  have hin := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (DistribSMul.toLinearMap A T b) h
  rw [LinearMap.lTensor_smul_action] at hin
  intro x y hxy
  dsimp only at hxy
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] at hxy
  exact hin hxy

private theorem jm_extend_reg (S : Type u) [CommRing S] [Algebra A S] [Module.Flat A S]
    (h : JointRegular b p X) :
    JointRegular (algebraMap A S b) (algebraMap A S p)
      (ModuleCat.of S (S ⊗[A] X)) := by
  let c := algebraMap A S
  refine ⟨h.first.imp (fun hb => by rw [hb, map_zero]) (fun hr => jm_flat (b := b) (T := X) S hr), ?_⟩
  have hp : IsSMulRegular (QuotSMulTop b X) p := jm_second b p h
  have hr : IsSMulRegular (QuotSMulTop (c b) (S ⊗[A] X)) (c p) :=
    ((QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop b X S).isSMulRegular_congr
      (c p)).mpr (jm_flat S hp)
  intro y z he
  apply (jm_q_zero _ _ _).mp
  refine isSMulRegular_iff_right_eq_zero_of_smul.mp hr _ ?_
  change c p • jm_q (c b) (ModuleCat.of S (S ⊗[A] X)) y = 0
  rw [← map_smul, he, jm_q_zero]
  exact ⟨z, rfl⟩

private theorem jm_tensor_lift
    (h : ∀ a : S, ∃ x u, a = algebraMap A S x + algebraMap A S b * u)
    (z : S ⊗[A] X) : ∃ x : X, ∃ v : S ⊗[A] X, z = (1 : S) ⊗ₜ[A] x + algebraMap A S b • v := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨y,u,rfl⟩ := h a
    refine ⟨y • x, u ⊗ₜ[A] x, ?_⟩
    rw [add_tmul, ← smul_tmul, Algebra.smul_def, mul_one, smul_tmul']
    rfl
  | add _ _ hx hy =>
    obtain ⟨x,u,rfl⟩ := hx
    obtain ⟨y,v,rfl⟩ := hy
    exact ⟨x+y, u+v, by rw [tmul_add, smul_add, add_add_add_comm]⟩

/-- Scalar extension along a flat map surjective modulo the first
equation preserves the joint test on taking the adjoint. -/
theorem JointFibre.adjoint
    (h : ∀ a : S, ∃ x u, a = algebraMap A S x + algebraMap A S b * u)
    (t : X ⟶ (restrictScalars (algebraMap A S)).obj Y) (ht : JointFibre b p t) :
    JointFibre (algebraMap A S b) (algebraMap A S p)
      (((extendRestrictScalarsAdj.{u+1,u,u} (algebraMap A S)).homEquiv X Y).symm t) := by
  let c := algebraMap A S
  have hf : letI := c.toAlgebra; Module.Flat A S := by
    unfold c
    rw [toAlgebra_algebraMap]
    infer_instance
  let := c.toAlgebra
  have : Module.Flat A S := hf
  let e := (extendRestrictScalarsAdj.{u+1,u,u} c).homEquiv X Y
  let g := e.symm t
  let i := (extendRestrictScalarsAdj.{u+1,u,u} c).unit.app X
  let j : X → (extendScalars c).obj X := fun x => i.hom x
  have ha (x y : X) : j (x + y) = j x + j y := map_add i.hom x y
  have hs (a : A) (x : X) : j (a • x) = c a • j x := map_smul i.hom a x
  have hgen (z : (extendScalars c).obj X) :
      ∃ x : X, ∃ u : (extendScalars c).obj X, z = j x + c b • u :=
    jm_tensor_lift (A := A) (S := S) (b := b) (X := X) (by exact h) z
  have he (x : X) : g.hom (j x) = t.hom x :=
    ConcreteCategory.congr_hom (e.apply_symm_apply t) x
  refine ⟨jm_extend_reg S ht.source, ⟨ht.target.first.imp (fun hb => by rw [hb, map_zero])
    (fun hr => hr), ht.target.second⟩, ?_, ?_⟩
  · intro z y w hz
    obtain ⟨x,u,hu⟩ := hgen z
    have hx : t.hom x = c p • y + c b • (w - g.hom u) := by
      change g.hom z = c p • y + c b • w at hz
      rw [hu, map_add, he, map_smul] at hz
      rw [smul_sub, ← add_sub_assoc, ← hz]
      exact (add_sub_cancel_right (t.hom x : Y) (c b • g.hom u)).symm
    obtain ⟨v,r,hv⟩ := ht.injective x y (w - g.hom u) hx
    refine ⟨j v, j r + u, ?_⟩
    change (z : (extendScalars c).obj X) = c p • j v + c b • (j r + u)
    rw [hu, hv, ha, hs, hs, smul_add, ← add_assoc]
  · intro y
    obtain ⟨x,u,v,hx⟩ := ht.surjective y
    refine ⟨j x, u, v, ?_⟩
    change y - g.hom (j x) = _
    rw [he]
    exact hx

private theorem jm_density {I : Ideal A} (hi : I = Ideal.span {b}) :
    ∀ a : AdicCompletion I A, ∃ x u, a = algebraMap A (AdicCompletion I A) x +
      algebraMap A (AdicCompletion I A) b * u := by
  intro a
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I a)
  have hm : a - algebraMap A (AdicCompletion I A) x ∈
      RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hx.symm
  have hfg : I.FG := hi.symm ▸ Submodule.fg_span_singleton b
  rw [AdicCompletion.ker_evalOneₐ_eq_map I hfg,
    congrArg (Ideal.map (algebraMap A (AdicCompletion I A))) hi, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hm
  obtain ⟨u, hu⟩ := hm
  exact ⟨x, u, by rw [← hu, add_sub_cancel]⟩

end

section
open ModuleCat AlgebraicTopology
open scoped Simplicial

variable {A S : Type u} [CommRing A] [CommRing S] (c : A →+* S)
  {L L' : Type (u+1)} [Category.{u} L] [Category.{u} L']
  {D : L ⥤ ModuleCat.{u+1} A} {E : L ⥤ ModuleCat.{u+1} S}
  {D' : L' ⥤ ModuleCat.{u+1} A} {E' : L' ⥤ ModuleCat.{u+1} S}

/-- Take the adjoint *after* taking the product over strings in every
degree. The source tensor product need not commute with this product. -/
@[expose] def adjointStrings (t : D ⟶ E ⋙ restrictScalars c) :
    chartStrings D ⋙ extendScalars c ⟶ chartStrings E where
  app i := ((extendRestrictScalarsAdj.{u+1,u,u} c).homEquiv _ ((chartStrings E).obj i)).symm
    ((stringMap t).app i)
  naturality {_ _} f := (extendRestrictScalarsAdj.{u+1,u,u} c).homEquiv_naturality_right_square
    ((chartStrings D).map f) _ _ ((chartStrings E).map f) ((stringMap t).naturality f)

/-- Étale restriction of the adjoint on strings is computed before
extension by the original square of diagrams. -/
theorem adjointStrings_pull (v : L' ⥤ L) (a : v ⋙ D ⟶ D') (d : v ⋙ E ⟶ E')
    (t : D ⟶ E ⋙ restrictScalars c) (t' : D' ⟶ E' ⋙ restrictScalars c)
    (h : Functor.whiskerLeft v t ≫ Functor.whiskerRight d (restrictScalars c) = a ≫ t') :
    adjointStrings c t ≫ stringPull v d =
      Functor.whiskerRight (stringPull v a) (extendScalars c) ≫ adjointStrings c t' := by
  refine NatTrans.ext (funext fun i => Eq.symm ?_)
  refine (extendRestrictScalarsAdj.{u+1,u,u} c).homEquiv_naturality_right_square
    (Y := (chartStrings E).obj i) (Y' := (chartStrings E').obj i)
    ((stringPull v a).app i) ((stringMap t').app i) ((stringMap t).app i)
    ((stringPull v d).app i) ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (s.obj (Fin.last i.len))) (x (s ⋙ v))).symm

variable [Algebra A S] [Module.Flat A S] {b p : A}

/-- The closed fibre comparison after extending the cochains over A.
Flatness allows ordinary scalar extension here. -/
theorem adjointStrings_fibre
    (hc : ∀ a : S, ∃ x u, a = algebraMap A S x + algebraMap A S b * u)
    (t : D ⟶ E ⋙ restrictScalars (algebraMap A S)) (ht : ∀ i, JointFibre b p (t.app i)) :
    ClosedFibreIso (algebraMap A S b) (algebraMap A S p)
      ((stringTotal S).map (adjointStrings (algebraMap A S) t)) :=
  JointFibre.closed _ _ _ (jm_extend
    ((alternatingCofaceMapComplex _).map (adjointStrings (algebraMap A S) t))
    (fun n => JointFibre.adjoint (Y := (chartStrings E).obj ⦋n⦌) hc _ (jm_prod t ht ⦋n⦌)))

end

section
open ModuleCat
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J) (M' : MarkedCharts (π ≫ f) N k p J)

local notation "Â" => AdicCompletion G.I A
local notation "c" => algebraMap A Â
local notation "b" => UncompletedSiteCompletion.generator N
local notation "v₀" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)

/-- Coefficients of the marked replacement over the completed base. -/
@[expose] def markedAdic :
    Masullo.PartII.Chapter2.Chart f × SimplexCategory ⥤ ModuleCat.{u+1} Â :=
  M.test ⋙ structureModules (J.structureMap f) J.normalization p ⋙
    restrictScalars (toCompletedBase J.prism p)

/-- The adjoint of the joint map on the cosimplicial replacements. -/
@[expose] def jointMapAdic [Smooth f] :
    chartStrings (origDiagram f N k) ⋙ extendScalars c ⟶ chartStrings (markedAdic f N k p J M) :=
  adjointStrings (E := markedAdic f N k p J M) c (jointMap f N k p J M)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The map on the cochains
extended to the completed base passes the closed fibre test. -/
theorem jointMapAdic_fibre [Smooth f] :
    ClosedFibreIso ((c) b) (p.val : Â) ((stringTotal Â).map (jointMapAdic f N k p J M)) := by
  have := N.noetherian
  have h := adjointStrings_fibre (E := markedAdic f N k p J M)
    (jm_density (UncompletedSiteCompletion.generator_spec N).1)
    (jointMap f N k p J M) (jointMap_residue f N k p J M)
  rw [map_natCast] at h
  exact h

/-- The coefficient transport before forgetting to A. -/
@[expose] def markedAdicRestriction [Smooth f] :
    v₀ ⋙ markedAdic f N k p J M ⟶ markedAdic (π ≫ f) N k p J M' :=
  Functor.whiskerRight (marked_restriction_iso π f N k p J M M').choose.hom
    (structureModules (J.structureMap f) J.normalization p ⋙
      restrictScalars (toCompletedBase J.prism p))

/-- Étale naturality of the adjoint on cochains over the completed base. -/
theorem jointMapAdic_restrict [Smooth f] :
    jointMapAdic f N k p J M ≫ stringPull v₀ (markedAdicRestriction π f N k p J M M') =
      Functor.whiskerRight (stringPull v₀ (origRestriction π f N k)) (extendScalars c) ≫
        jointMapAdic (π ≫ f) N k p J M' :=
  adjointStrings_pull c v₀ (origRestriction π f N k) (markedAdicRestriction π f N k p J M M')
    (jointMap f N k p J M) (jointMap (π ≫ f) N k p J M') (jointMap_restrict π f N k p J M M')

end

end Masullo.ADIV.PrimewiseComparisonUncompleted
