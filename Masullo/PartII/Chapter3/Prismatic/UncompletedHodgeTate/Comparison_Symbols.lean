module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Forms
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Cover
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_PD
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Symbols_Imports

/-! Extend the formula on differential expressions to all cohomology representatives.
For the special fibre this uses stability of the reduction kernel under linear maps.
The zero ideal case is included. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory Limits Masullo.ADIV
open scoped TensorProduct ChangeOfRings
variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

section
open PrimeComparison.CrystallineTower.Finite
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
local notation "D" => Coeff n M
local notation "A₀" => A ⧸ G.I
local notation "Ω" => forms n M
/-- The monomial b₀ db₁ ∧ ⋯ ∧ dbᵢ on the Adams base change. -/
@[expose] def formWord (R : SmoothAlg G) {i : ℕ} (x : Fin (i+1) → R.obj) :
    ((Ω).obj R).X i :=
  wedge D (fun j => (1 : D) ⊗ₜ[A₀] x j)

/-- The form monomials determine linear maps. -/
theorem formWord_ext (R : SmoothAlg G) (i : ℕ) {Y : ModuleCat.{0} D}
    (f g : ((Ω).obj R).X i ⟶ Y)
    (he : ∀ x : Fin (i+1) → R.obj, f (formWord n M R x) = g (formWord n M R x)) :
    f = g := by
  let q := adamsResidue n M
  let T := KaehlerDifferential.deRhamComplex A₀ R.obj
  obtain ⟨b, hb⟩ := baseChange (L := R.obj) (M := D ⊗[A₀] R.obj) q AlgEquiv.refl
  let a : (ModuleCat.extendScalars q).obj (T.X i) ≅ ((Ω).obj R).X i :=
    (HomologicalComplex.eval _ _ i).mapIso b
  apply (cancel_epi a.hom).mp
  apply ModuleCat.ExtendScalars.hom_ext
  let η := (ModuleCat.extendRestrictScalarsAdj q).unit.app (T.X i)
  have hc : η ≫ (ModuleCat.restrictScalars q).map (a.hom ≫ f) =
      η ≫ (ModuleCat.restrictScalars q).map (a.hom ≫ g) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := A₀)
      (KaehlerDifferential.D A₀ R.obj) (KaehlerDifferential.span_range_derivation A₀ R.obj) i) ?_
    rintro _ ⟨x, rfl⟩
    have ha : a.hom (η (wedge A₀ x)) = formWord n M R x := hb i x
    exact (congrArg f ha).trans ((he x).trans (congrArg g ha.symm))
  exact ConcreteCategory.congr_hom hc

/-- A monomial of degree zero is a function. -/
theorem formWord_zero (R : SmoothAlg G) (x : Fin 1 → R.obj) :
    formWord n M R x = functionForm n M R (1 ⊗ₜ[A₀] x 0) := by
  let S := D ⊗[A₀] R.obj
  exact congrArg (fun v : Fin 0 → KaehlerDifferential D S =>
    ((1 : D) ⊗ₜ[A₀] x 0) • exteriorPower.ιMulti S 0 v) (Subsingleton.elim _ _)

/-- Construct the next monomial by differentiation and multiplication on the right. -/
theorem formWord_step (R : SmoothAlg G) (i : ℕ) (x : Fin (i+2) → R.obj) :
    IsWedge n M R (((Ω).obj R).d i (i+1) (formWord n M R (fun j => x j.succ)))
      (functionForm n M R (1 ⊗ₜ[A₀] x 0)) (formWord n M R x) := by
  let S := D ⊗[A₀] R.obj
  let y : Fin (i+1) → S := fun j => (1 : D) ⊗ₜ[A₀] x j.succ
  let z := exteriorPower.ιMulti S (i+1) (fun j => KaehlerDifferential.D D S (y j))
  have h : ((Ω).obj R).d i (i+1) (formWord n M R (fun j => x j.succ)) = z :=
    KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := D) i y
  rw [h]
  let c : S := (1 : D) ⊗ₜ[A₀] x 0
  suffices c • z.val = z.val * (c • ExteriorAlgebra.ιMulti S 0
      (Fin.elim0 : Fin 0 → KaehlerDifferential D S)) from this
  rw [ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, mul_one]

/-- To lift a linear map through another it suffices to lift every form monomial. -/
theorem lift_from_words (R : SmoothAlg G) (i : ℕ)
    {Y Z : Type} [AddCommGroup Y] [Module D Y] [AddCommGroup Z] [Module D Z]
    (a : ((Ω).obj R).X i →ₗ[D] Z) (b : Y →ₗ[D] Z)
    (hs : ∀ x : Fin (i+1) → R.obj, ∃ y, a (formWord n M R x) = b y)
    (x : ((Ω).obj R).X i) : ∃ y, a x = b y := by
  let Q := LinearMap.range b
  let f : ((Ω).obj R).X i ⟶ ModuleCat.of D (Z ⧸ Q) := ModuleCat.ofHom (Q.mkQ.comp a)
  have h : f = 0 := by
    apply formWord_ext n M R i
    intro w
    obtain ⟨y, hy⟩ := hs w
    exact (Submodule.Quotient.mk_eq_zero Q).mpr ⟨y, hy.symm⟩
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero Q).mp
    (show Q.mkQ (a x) = 0 from ConcreteCategory.congr_hom h x)
  exact ⟨y, hy.symm⟩

end

section
variable {R : Type} [CommRing R] {Y T Y' T' : ModuleCat.{0} R}

private theorem transfer_linear {X : Type} [AddCommGroup X] [Module R X]
    {X' : Type} [AddCommGroup X'] [Module R X']
    {W : Type} (word : W → X)
    (lift : ∀ (a : X →ₗ[R] T × T') (b : Y →ₗ[R] T × T'),
      (∀ w, ∃ y, a (word w) = b y) → ∀ x, ∃ y, a x = b y)
    (a : X →ₗ[R] T) (b : Y →ₗ[R] T) (a' : X' →ₗ[R] T') (b' : Y' →ₗ[R] T')
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y')
    (hb : ∀ y, b y = 0 → b' (v y) = 0)
    (ht : ∀ w, ∃ y, a (word w) = b y ∧ a' (u (word w)) = b' (v y))
    (x : X) (y : Y) (h : a x = b y) : a' (u x) = b' (v y) := by
  obtain ⟨z, hz⟩ := lift (a.prod (a'.comp u)) (b.prod (b'.comp v))
    (fun w => by
      obtain ⟨y, h₁, h₂⟩ := ht w
      exact ⟨y, Prod.ext h₁ h₂⟩) x
  have hz' : a x = b z := congrArg Prod.fst hz
  have hz'' : a' (u x) = b' (v z) := congrArg Prod.snd hz
  have eq := hb (z-y) (by rw [map_sub, ← h, hz', sub_self])
  rwa [map_sub, map_sub, sub_eq_zero, ← hz''] at eq

private structure ComparisonTest (O H : ℕ → ModuleCat.{0} R) where
  T : ℕ → ModuleCat.{0} R
  a : ∀ i, O i →ₗ[R] T i
  b : ∀ i, H i →ₗ[R] T i
  ker : ∀ i j (v : H i →ₗ[R] H j) y, b i y = 0 → b j (v y) = 0

end

section
open ADII.Hab (decalageCycles)
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
    (N : AllOrders.Normalized G) (k : AllOrders.Choice) (P : Pair G)
local notation "D" => Coeff n M
local notation "A₀" => A ⧸ G.I
local notation "F" => fractionNerve N k P
local notation "X" => Functor.obj (cochains A) (F)
local notation "t" => AllOrders.Normalized.d N (Subtype.val n)
local notation "Z[" i "]" => decalageCycles t (X) (↑(i : ℕ) : ℤ)
local notation "O[" i "]" => HomologicalComplex.X (Functor.obj (forms n M) (Pair.alg P)) i
local notation "H[" i "]" => Functor.obj (cohomology n M i) (F)
local notation "c[" i "]" => cocycleClass n M N (F) i

private theorem divided (i : ℕ) (x : Z[i]) :
    ∃ y : Z[i+1], t • y.val = (X).d i (↑(i+1 : ℕ) : ℤ) x.val := by
  rw [Nat.cast_succ]
  exact ⟨ADII.Hab.decalageD _ _ (fraction_regular n N k P) i x,
    ADII.Hab.smul_decalageDiv _ _ (fraction_regular n N k P) i x⟩

private theorem word_symbol (hk : k = .all ∨ n.val.Prime) (i : ℕ)
    (x : Fin (i+1) → P.alg.obj) :
    ∃ z, Symbol n M N k P i (formWord n M P.alg x) z := by
  have hf (b : P.alg.obj) :
      ∃ z, Symbol n M N k P 0 (functionForm n M P.alg (1 ⊗ₜ[A₀] b)) z := by
    obtain ⟨f, rfl⟩ := (presentation P.alg P.V 0).eval_surjective b
    obtain ⟨z, hz⟩ := function_cycle n N k P hk f
    exact ⟨z, .function f z hz⟩
  induction i with
  | zero =>
    rw [formWord_zero]
    exact hf _
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih (fun j => x j.succ)
    obtain ⟨w, hw⟩ := divided n N k P i z
    obtain ⟨u, hu⟩ := hf (x 0)
    exact ⟨_, .wedge (i := i+1) (j := 0) (.differential hz w hw) hu (formWord_step n M P.alg i x)⟩

-- A relation checked on differential expressions suffices for testing a
-- second linear identity when the kernel on cohomology is scalar.
local notation "Test" => ComparisonTest
  (fun i : ℕ => O[i]) (fun i : ℕ => H[i])

private theorem extend_test (hk : k = .all ∨ n.val.Prime)
    (C : Test) (i j : ℕ) (u : ↥(O[i]) →ₗ[D] ↥(O[j])) (v : ↥(H[i]) →ₗ[D] ↥(H[j]))
    (ht : ∀ (ω : ↥(O[i])) (x : Z[i]), Symbol n M N k P i ω x →
      C.a i ω = C.b i (c[i] x) ∧ C.a j (u ω) = C.b j (v (c[i] x)))
    (ω : ↥(O[i])) (y : ↥(H[i])) (h : C.a i ω = C.b i y) : C.a j (u ω) = C.b j (v y) := by
  refine transfer_linear (formWord n M P.alg (i := i)) (lift_from_words n M P.alg i)
    (C.a i) (C.b i) (C.a j) (C.b j) u v (C.ker i j v) ?_ ω y h
  intro w
  obtain ⟨x, hx⟩ := word_symbol n M N k P hk i w
  exact ⟨_, ht _ x hx⟩

private def wedgeMap (i j : ℕ) :
    ↥(O[i]) →ₗ[D] ↥(O[j]) →ₗ[D] ↥(O[i+j]) :=
  LinearMap.mk₂ D
    (fun x y => ⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

private theorem rules_of_symbols (hk : k = .all ∨ n.val.Prime)
    (C : Test)
    (ht : ∀ (i : ℕ) (ω : ↥(O[i])) (x : Z[i]), Symbol n M N k P i ω x → C.a i ω = C.b i (c[i] x)) :
    ClassRules n M N k P (fun i ω c => C.a i ω = C.b i c) := by
  have reg := fraction_regular n N k P
  constructor
  · intro f
    obtain ⟨z, hz⟩ := function_cycle n N k P hk f
    exact ⟨z, hz, ht 0 _ z (.function f z hz)⟩
  · intro i j x y ω η ζ hx hy hz
    let w := wedgeMap n M P i j
    have hw : ζ = w ω η := Subtype.ext hz
    refine ⟨_, cycleProduct_value (F) t i j x y, ?_⟩
    rw [hw]
    obtain ⟨l, hl⟩ := cup_left n M N (F) reg i j y
    rw [← hl]
    refine extend_test n M N k P hk C _ _ (w.flip η) l ?_ ω _ hx
    intro ξ z he
    refine ⟨ht i ξ z he, ?_⟩
    obtain ⟨r, hr⟩ := cup_right n M N (F) reg i j z
    rw [hl, ← hr, LinearMap.flip_apply]
    refine extend_test n M N k P hk C _ _ (w ξ) r ?_ η _ hy
    intro ξ' z' he'
    rw [hr]
    exact ⟨ht j ξ' z' he', ht _ _ _ (.wedge he he' rfl)⟩
  · intro i x ω hx
    obtain ⟨z, hz⟩ := divided n N k P i x
    refine ⟨z, hz, ?_⟩
    rw [← bockstein_cocycleClass n M N (F) reg i x z hz]
    refine extend_test n M N k P hk C i (i+1)
      (((forms n M).obj P.alg).d i (i+1)).hom (bockstein n M N (F) reg i) ?_ ω _ hx
    intro ξ y he
    obtain ⟨z', hz'⟩ := divided n N k P i y
    rw [bockstein_cocycleClass n M N (F) reg i y z' hz']
    exact ⟨ht i ξ y he, ht _ _ _ (.differential he z' hz')⟩

end

section
open HomologicalComplex
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (h : A) (P : Pair G)
local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M
local notation "t" => toCoeff (primeOrder p) M h
local notation "F" => fractionNerve N k P
local notation "L" => Functor.obj (fibre (primeOrder p) M) (F)

private theorem regular_or_zero (hI : G.I = Ideal.span {h}) (i : ℕ) :
    t = 0 ∨ IsSMulRegular ((L).X i) t := by
  rcases N.principal with hh | ⟨u, hu, he⟩
  · have hz := Ideal.span_singleton_eq_bot.mp (hI.symm.trans hh)
    left
    rw [hz, map_zero]
  right
  obtain ⟨b, hb⟩ : h ∣ u :=
    Ideal.mem_span_singleton.mp (by rw [← hI, he]; exact Ideal.mem_span_singleton_self u)
  have hh : IsLeftRegular h := fun x y e => hu (by beta_reduce at *; rw [hb, mul_comm h, mul_assoc, mul_assoc, e])
  let f := (fibre n M).map (toFixed N k P)
  have : IsIso f := completion_fibre_iso N k P n M
  exact ((asIso (f.f i)).toLinearEquiv.isSMulRegular_congr _).mpr
    (regular_fibre_term N k p M hh hI P i)

private theorem quotient_compatible (hI : G.I = Ideal.span {h}) (i j : ℕ)
    (f : (L).homology i →ₗ[D] (L).homology j) (y : (L).homology i)
    (hy : (homologyMap (reductionMap t (L)) i).hom y = 0) :
    (homologyMap (reductionMap t (L)) j).hom (f y) = 0 := by
  obtain ⟨z, rfl⟩ := reduction_kernel t (L) i (regular_or_zero N k p M h P hI (i+1)) y hy
  rw [map_smul, map_smul]
  let W := ((residue t).mapHomologicalComplex (.up ℤ)).obj (L)
  have kill (x : W.opcycles j) : t • x = 0 := by
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (W.pOpcycles j)).mp inferInstance x
    rw [← map_smul]
    obtain ⟨w, hw⟩ := (quotient_exact t ((L).X j)).2 v
    rw [← hw]
    have hm := (map_smul ((residueUnit t).app ((L).X j)).hom t w).symm
    have he := ((quotient_exact t ((L).X j)).1 (t • w)).mpr ⟨w, rfl⟩
    exact (congrArg (W.pOpcycles j) (hm.trans he)).trans (map_zero _)
  apply (ModuleCat.mono_iff_injective (W.homologyι j)).mp inferInstance
  rw [map_zero, map_smul, kill]

end
section
open HomologicalComplex
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (h : A) (P : Pair G)
local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M
local notation "t" => toCoeff (primeOrder p) M h
local notation "F" => fractionNerve N k P
local notation "L" => Functor.obj (fibre (primeOrder p) M) (F)

/-- The symbol formula on the divided power complex suffices for all classes. -/
theorem special_of_symbols (hI : G.I = Ideal.span {h})
    (e : ∀ i : ℕ, (residue t).obj (((forms n M).obj P.alg).X i) ≅ pdModel N p M h P hI i)
    (he : ∀ (i : ℕ) ω x, Symbol n M N k P i ω x →
      (e i).hom ((residueUnit t).app _ ω) =
      (pdComparison N k p M h P hI i).hom
        (homologyMap (reductionMap t (L)) i (cocycleClass n M N (F) i x))) :
    SpecialComparison N k p M h P := by
  let W := ((residue t).mapHomologicalComplex (.up ℤ)).obj (L)
  let a := fun i => e i ≪≫ (pdComparison N k p M h P hI i).symm
  refine ⟨a, rules_of_symbols n M N k P (Or.inr p.property) ⟨(fun i => W.homology i),
    (fun i => ((residueUnit t).app _ ≫ (a i).hom).hom),
    (fun i => (homologyMap (reductionMap t (L)) i).hom),
    (quotient_compatible N k p M h P hI)⟩ ?_⟩
  intro i ω x hx
  exact (congrArg (pdComparison N k p M h P hI i).inv (he i ω x hx)).trans
    (ModuleCat.inv_hom_apply _ _)

end

section
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (P : Pair G)
local notation "F" => fractionNerve N k P

/-- Pull back the formula on the rational chart and extend it from differential
expressions to every choice of cochain representatives. -/
theorem rational_of_symbols (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m)))
    (e : ∀ i : ℕ, ((forms n M).obj P.alg).X i ≅ rationalModel N n M P i)
    (he : ∀ (i : ℕ) ω x, Symbol n M N k P i ω x →
      (rationalComparison N n M P k hk hp hd i).hom ((e i).hom ω) =
        cocycleClass n M N (F) i x) :
    ∃ e : ∀ i : ℕ, ((forms n M).obj P.alg).X i ≅ (cohomology n M i).obj (F),
      ClassRules n M N k P (fun i ω c => (e i).hom ω = c) := by
  let a := fun i => e i ≪≫ rationalComparison N n M P k hk hp hd i
  refine ⟨a, rules_of_symbols n M N k P hk ⟨(fun i => (cohomology n M i).obj (F)),
    (fun i => (a i).hom.hom), (fun _ => LinearMap.id), ?_⟩ he⟩
  intro i j f y hy
  exact (congrArg f hy).trans (map_zero _)

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
