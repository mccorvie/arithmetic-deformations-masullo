module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
public import Masullo.PartII.Chapter3.PrimewiseComparison
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import StacksFrontier.RingTheory.AdicCompletion.MapOfPowLe
import StacksFrontier.Homology.DerivedComplete.CompleteIdeal
import StacksFrontier.RingTheory.Dualizing.TrivialDuality
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The two completions of the Adams envelope at a prime

Complete (2026-12-13), Lemma II.3.7.1.1, p. 201, TeX 16635–16644.
The source is the Adams envelope over the completed coefficient ring from §II.3.3.2.
The target is the limit of the quotient rings with independent base and factorial precisions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseEnvelopeCompletionsExact

open CategoryTheory CategoryTheory.Limits
open AllOrders (Generators)
open CompletedSupplements (JointCompletion exists_jointCompletion modules)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]

/-- The normalized prism on the I-adic completion of the coefficients, as used in §II.3.3.2. -/
@[expose] def completedBase (N : AllOrders.Normalized G) : JointCompletion N :=
  (exists_jointCompletion N).some

local notation "Â" => AdicCompletion G.I A
local notation "Ĝ(" N ")" => JointCompletion.prism (completedBase N)

/-- The identification of special fibres, in the direction used to transport scalars to a chart. -/
@[expose] def residueEquiv (N : AllOrders.Normalized G) :
    (Â ⧸ Ĝ(N).I) ≃+* (A ⧸ G.I) :=
  (RingEquiv.ofBijective _ (completedBase N).residueMap_bijective).symm

/-- The coefficient action on R obtained from the identification of the special fibres. -/
@[expose, instance_reducible] def completedResidueAlgebra (N : AllOrders.Normalized G) :
    Algebra (Â ⧸ Ĝ(N).I) R :=
  ((algebraMap (A ⧸ G.I) R).comp (residueEquiv N).toRingHom).toAlgebra

attribute [local instance] completedResidueAlgebra

/-- A chart keeps its original evaluation on variables when regarded over the completed
coefficient ring via the identification of the special fibres. -/
theorem completedChart_exists (N : AllOrders.Normalized G) (V : Generators G R) :
    ∃ C : PrimeComparison.Chart Ĝ(N) R, C.generators = V.elems := by
  have hs := RingHom.smooth_algebraMap.mpr V.smooth
  have h := (RingHom.Smooth.of_bijective (f := (residueEquiv N).toRingHom)
    (residueEquiv N).bijective).comp hs
  refine PrimeComparison.chart_exists (completedBase N).normalization h.toAlgebra V.elems ?_
  have hRange : Set.range (algebraMap (Â ⧸ Ĝ(N).I) R) =
      Set.range (algebraMap (A ⧸ G.I) R) :=
    (residueEquiv N).surjective.range_comp _
  apply top_unique
  intro x _
  rw [Algebra.mem_adjoin_iff, hRange, ← Algebra.mem_adjoin_iff, V.adjoin]
  exact Algebra.mem_top

/-- The toric diagonal chart over the completed coefficients with the same finite set of
generators on the original smooth affine chart. -/
@[expose] def completedChart (N : AllOrders.Normalized G) (V : Generators G R) :
    PrimeComparison.Chart Ĝ(N) R :=
  (completedChart_exists N V).choose

/-- The chart over the completed base uses exactly the specified generators. -/
theorem completedChart_generators (N : AllOrders.Normalized G) (V : Generators G R) :
    (completedChart N V).generators = V.elems :=
  (completedChart_exists N V).choose_spec

variable (N : AllOrders.Normalized G) (V : Generators G R)

local notation "P(" a ")" =>
  MvPolynomial (Fin (a + 1) × PrimeComparison.Chart.generators (completedChart N V)) Â
local notation "K(" a ")" => RingHom.ker (PrimeComparison.Chart.augmentation (completedChart N V) a)
local notation "N̂" => JointCompletion.normalization (completedBase N)

section

private theorem sw332_52_polynomial_ker_le {S T σ : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) :
    RingHom.ker (MvPolynomial.map (σ := σ) f) ≤ (RingHom.ker f).map MvPolynomial.C := by
  intro x hx
  have hzero := RingHom.mem_ker.mp hx
  rw [x.as_sum]
  apply Ideal.sum_mem
  intro d _
  have hd : x.coeff d ∈ RingHom.ker f := by
    apply RingHom.mem_ker.mpr
    rw [← MvPolynomial.coeff_map, hzero, AddMonoidAlgebra.coeff_zero]
    rfl
  rw [← mul_one (x.coeff d), ← MvPolynomial.C_mul_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hd)

end

/-- Polynomial base change in §II.3.3.2. The identification of P′ with the polynomial
ring over Â sends a polynomial from P to the same polynomial with extended coefficients. -/
theorem polynomialBaseChange (a : ℕ) :
    let σ := Fin (a + 1) × (completedChart N V).generators
    ∃ e : Â ⊗[A] MvPolynomial σ A ≃ₐ[Â] P(a),
      ∀ x : MvPolynomial σ A, e (1 ⊗ₜ[A] x) = MvPolynomial.map (algebraMap A Â) x := by
  refine ⟨MvPolynomial.algebraTensorAlgEquiv A Â, fun x => ?_⟩
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- The kernel of the completed augmentation is the extension of the original diagonal
kernel along polynomial base change, as in K′ = KP′ in §II.3.3.2. -/
theorem kernelBaseChange (a : ℕ) :
    let σ := Fin (a + 1) × (completedChart N V).generators
    let aug := MvPolynomial.eval₂Hom ((algebraMap (A ⧸ G.I) R).comp (Ideal.Quotient.mk G.I))
      (fun j : σ => j.2.val)
    (RingHom.ker aug).map (MvPolynomial.map (algebraMap A Â)) = K(a) := by
  intro σ aug
  let i := algebraMap A Â
  let q := (residueEquiv N).toRingHom.comp (Ideal.Quotient.mk Ĝ(N).I)
  let red := MvPolynomial.map (σ := σ) q
  let extCoeff := MvPolynomial.map (σ := σ) i
  have hqi : q.comp i = Ideal.Quotient.mk G.I := by
    apply RingHom.ext
    intro x
    change (residueEquiv N) ((completedBase N).residueMap (Ideal.Quotient.mk G.I x)) = _
    rw [residueEquiv, ← RingEquiv.ofBijective_apply _ (completedBase N).residueMap_bijective]
    exact RingEquiv.symm_apply_apply _ _
  have hcomp (x : MvPolynomial σ A) :
      (completedChart N V).augmentation a (extCoeff x) = aug x := by
    change MvPolynomial.eval₂ ((algebraMap (A ⧸ G.I) R).comp q)
      (fun j : σ => j.2.val) (extCoeff x) = _
    rw [MvPolynomial.eval₂_map, RingHom.comp_assoc, hqi]
    rfl
  have hqker : RingHom.ker q = G.I.map i := by
    ext x
    change (residueEquiv N) (Ideal.Quotient.mk Ĝ(N).I x) = 0 ↔ x ∈ G.I.map i
    rw [(residueEquiv N).map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, (completedBase N).ideal_eq]
  have hker : RingHom.ker red ≤ (RingHom.ker aug).map extCoeff := by
    refine (sw332_52_polynomial_ker_le q).trans ?_
    have hc : (MvPolynomial.C (σ := σ)).comp i = extCoeff.comp MvPolynomial.C :=
      RingHom.ext fun x => (MvPolynomial.map_C i x).symm
    rw [hqker, Ideal.map_map, hc, ← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact RingHom.mem_ker.mpr (by
      change MvPolynomial.eval₂Hom ((algebraMap (A ⧸ G.I) R).comp (Ideal.Quotient.mk G.I))
        (fun j : σ => j.2.val) (MvPolynomial.C x) = 0
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        map_zero])
  have haug := Ideal.map_le_iff_le_comap.mpr
    (show RingHom.ker aug ≤ (K(a)).comap extCoeff by
      intro x hx
      exact RingHom.mem_ker.mpr ((hcomp x).trans (RingHom.mem_ker.mp hx)))
  refine le_antisymm haug ?_
  intro y hy
  obtain ⟨x, hx⟩ := MvPolynomial.map_surjective (σ := σ) (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective (red y)
  have hred : red (extCoeff x) = red y := by
    change MvPolynomial.map q (MvPolynomial.map i x) = _
    rw [MvPolynomial.map_map, hqi, hx]
  have hdiff : y - extCoeff x ∈ (RingHom.ker aug).map extCoeff :=
    hker (RingHom.mem_ker.mpr (by rw [map_sub, hred, sub_self]))
  have hxK : x ∈ RingHom.ker aug := by
    apply RingHom.mem_ker.mpr
    have hy' := RingHom.mem_ker.mp hy
    have hsub := RingHom.mem_ker.mp (haug hdiff)
    rw [map_sub, hy', zero_sub, neg_eq_zero, hcomp] at hsub
    exact hsub
  exact sub_add_cancel y (extCoeff x) ▸ add_mem hdiff (Ideal.mem_map_of_mem _ hxK)

/-- Paper: Complete §II.3.3.2, p. 178. The Adams envelope E is the I-adic completion
of the prime-power fraction algebra of the diagonal presentation over Â. -/
@[expose] def envelope (a : ℕ) : CommAlgCat.{u} Â :=
  let E := N̂.envelope ((completedChart N V).toric a) (K(a))
  letI : Algebra Â E := ((algebraMap (P(a)) E).comp (algebraMap Â (P(a)))).toAlgebra
  CommAlgCat.of Â E

/-- The polynomial presentation map into the Adams envelope. -/
@[expose] def polynomialMap (a : ℕ) : P(a) →+* envelope N V a :=
  algebraMap (P(a)) (N̂.envelope ((completedChart N V).toric a) (K(a)))

/-- Paper: Complete Equation (II.3.3.2.1), p. 178. The rational jet at a positive
order r measures order along the diagonal. Here `r.natPred + 1` is exactly r. -/
@[expose] def rationalJet (a : ℕ) (r : ℕ+) :
    envelope N V a →+* (ℚ ⊗[ℤ] (P(a) ⧸ (K(a)) ^ (r.natPred + 1))) :=
  ((completedChart N V).jet_existsUnique N̂ a r.natPred).exists.choose

/-- At base precision m and rational order r the ideal in E is
IᵐE + bᵣ ker(E → (P′/K′ʳ) ⊗ ℚ), with the scalar factorial of the original prism. -/
@[expose] def precisionIdeal (a : ℕ) (m r : ℕ+) : Ideal (envelope N V a) :=
  (G.I ^ m.val).map ((algebraMap Â (envelope N V a)).comp (algebraMap A Â)) ⊔
    (AllOrders.factorialIdeal G r.val).map
      ((algebraMap Â (envelope N V a)).comp (algebraMap A Â)) *
      RingHom.ker (rationalJet N V a r)

/-- Increasing either precision decreases the ideal of the finite quotient. -/
theorem precisionIdeal_le (a : ℕ) {m m' r r' : ℕ+}
    (hm : m' ≤ m) (hr : r' ≤ r) :
    precisionIdeal N V a m r ≤ precisionIdeal N V a m' r' := by
  have h := Nat.succ_le_succ (PNat.natPred_monotone hr)
  let q := Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right (I := K(a)) h)
  let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  have hjet (s : ℕ+) :
      (rationalJet N V a s).comp (polynomialMap N V a) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _) :=
    ((completedChart N V).jet_existsUnique N̂ a s.natPred).exists.choose_spec
  have ht : t.toRingHom.comp (rationalJet N V a r) = rationalJet N V a r' := by
    apply ((completedChart N V).jet_existsUnique N̂ a r'.natPred).unique ?_ (hjet r')
    change (t.toRingHom.comp (rationalJet N V a r)).comp (polynomialMap N V a) = _
    rw [RingHom.comp_assoc, hjet r]
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply, t, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, q, Ideal.Quotient.factorₐ_apply_mk]
  have hk : RingHom.ker (rationalJet N V a r) ≤ RingHom.ker (rationalJet N V a r') := by
    intro x hx
    exact RingHom.mem_ker.mpr (by rw [← ht, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])
  exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hm))
    (mul_le_mul' (Ideal.map_mono (G.factorialIdeal_antitone hr)) hk)

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The finite quotient diagram is
indexed by positive pairs (m,r), with quotient reductions in both precisions. -/
@[expose] def precisionDiagram (a : ℕ) : (ℕ+ᵒᵈ × ℕ+ᵒᵈ) ⥤ CommAlgCat.{u} Â where
  obj i := CommAlgCat.of Â
    (envelope N V a ⧸ precisionIdeal N V a (OrderDual.ofDual i.1) (OrderDual.ofDual i.2))
  map g := CommAlgCat.ofHom (Ideal.Quotient.factorₐ Â
    (precisionIdeal_le N V a (leOfHom g.1) (leOfHom g.2)))
  map_id _ := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp _ _ := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Paper: Complete Equation (II.3.3.2.3), p. 179. The factorial completion ℰ is
the limit of the factorial completions modulo each Iᵐ. -/
@[expose] def factorialCompletion (a : ℕ) : CommAlgCat.{u} Â :=
  limit (precisionDiagram N V a)

/-- The quotient projection from E for one pair of precisions. -/
@[expose] def toPrecision (a : ℕ) (i : ℕ+ᵒᵈ × ℕ+ᵒᵈ) :
    envelope N V a ⟶ (precisionDiagram N V a).obj i :=
  CommAlgCat.ofHom (R := Â) (X := envelope N V a) (Y := (precisionDiagram N V a).obj i)
    (Ideal.Quotient.mkₐ Â (precisionIdeal N V a (OrderDual.ofDual i.1) (OrderDual.ofDual i.2)))

/-- The map E → ℰ induced by the projections E → E/(IᵐE + Gᵣ(E)). -/
@[expose] def toFactorialCompletion (a : ℕ) : envelope N V a ⟶ factorialCompletion N V a :=
  limit.lift (precisionDiagram N V a)
    { pt := envelope N V a
      π :=
        { app := toPrecision N V a
          naturality := fun _ _ _ => by
            ext x
            rfl } }

/-- At every pair of precisions the canonical comparison is the quotient projection. -/
theorem toFactorialCompletion_π (a : ℕ) (i : ℕ+ᵒᵈ × ℕ+ᵒᵈ) :
    toFactorialCompletion N V a ≫ limit.π (precisionDiagram N V a) i = toPrecision N V a i := by
  apply limit.lift_π

section Substitution

variable {N V} {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
  {V' : Generators G R'} {a b : ℕ}

section

private theorem pec338_coeff (a : ℕ) (x : Â) :
    polynomialMap N V a (MvPolynomial.C x) = algebraMap Â (envelope N V a) x := by
  rfl

open scoped nonZeroDivisors in
private theorem pec338_denoms_are_units {B T : Type*} [CommRing B] [CommRing T]
    {Q : GlobalPrism B} (M : Normalization Q) [Algebra ℚ T] (c : B →+* T)
    (hnil : ∀ x ∈ Q.I, IsNilpotent (c x)) :
    M.denoms ≤ (IsUnit.submonoid T).comap c.toMonoidHom := by
  have hint (k : ℤ) (hk : k ≠ 0) : IsUnit (k : T) := by
    rw [← map_intCast (algebraMap ℚ T)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  rw [Normalization.denoms]
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨k, hk, rfl⟩
    change IsUnit (c (k : B))
    rw [map_intCast]
    exact hint k (mem_nonZeroDivisors_iff_ne_zero.mp hk)
  · rintro _ ⟨⟨p, k⟩, rfl⟩
    have hd : M.denom p k - (p.val : B) ∈ Q.I := by
      induction k with
      | zero =>
        apply Ideal.Quotient.eq.mp
        rw [map_natCast]
        exact M.residue p
      | succ k ih =>
        have h := Ideal.map_le_iff_le_comap.mp (M.adams_I p.val p.property.ne_zero) ih
        change (Q.phi p) (M.denom p k - (p.val : B)) ∈ Q.I at h
        rw [map_sub, map_natCast] at h
        simpa only [Normalization.denom, Function.iterate_succ_apply'] using h
    have hu : IsUnit (p.val : T) := by
      simpa only [Int.cast_natCast] using hint (p.val : ℤ) (Int.ofNat_ne_zero.mpr p.property.ne_zero)
    have h := (hnil _ hd).isUnit_add_left_of_commute hu (Commute.all _ _)
    rwa [map_sub, map_natCast, add_sub_cancel] at h

private theorem pec338_jet_ext (a n : ℕ) {T : Type u} [CommRing T] [Algebra ℚ T]
    {f g : envelope N V a →+* T}
    (he : f.comp (polynomialMap N V a) = g.comp (polynomialMap N V a))
    (hn : (Ĝ(N).I ^ n).map (g.comp (algebraMap Â (envelope N V a))) = ⊥) : f = g := by
  let F := N̂.fractions ((completedChart N V).toric a) (K(a))
  let J := N̂.fractionIdeal ((completedChart N V).toric a) (K(a))
  let j : F →+* envelope N V a := algebraMap F (AdicCompletion J F)
  let c := g.comp (algebraMap Â (envelope N V a))
  have hc : f.comp (algebraMap Â (envelope N V a)) = c :=
    RingHom.ext fun x => by
      simpa only [c, RingHom.comp_apply, pec338_coeff] using RingHom.congr_fun he (MvPolynomial.C x)
  have hnil (x : Â) (hx : x ∈ Ĝ(N).I) : IsNilpotent (c x) := by
    refine ⟨n, Ideal.mem_bot.mp (hn ▸ ?_)⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem c (Ideal.pow_mem_pow hx n)
  have hunit := pec338_denoms_are_units N̂ c hnil
  have hfrac : f.comp j = g.comp j := by
    ext x
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj (N̂.allDenoms (P(a))) x.val
    have hxy : x * algebraMap (P(a)) F s.val = algebraMap (P(a)) F y := Subtype.ext hy
    have hpoly (z : P(a)) : f (j (algebraMap (P(a)) F z)) = g (j (algebraMap (P(a)) F z)) :=
      RingHom.congr_fun he z
    obtain ⟨d, hd, hs⟩ := s.property
    have hr : IsLeftRegular (g (j (algebraMap (P(a)) F s.val))) := by
      change IsLeftRegular (g (polynomialMap N V a s.val))
      rw [← hs]
      change IsLeftRegular (g (polynomialMap N V a (MvPolynomial.C d)))
      rw [pec338_coeff]
      exact (show IsUnit (c d) from hunit hd).isRegular.left
    exact hr (by
      change g (j (algebraMap (P(a)) F s.val)) * f (j x) =
        g (j (algebraMap (P(a)) F s.val)) * g (j x)
      rw [← hpoly s.val, mul_comm, ← map_mul, ← map_mul, hxy, hpoly y, hpoly s.val,
        mul_comm, ← map_mul, ← map_mul, hxy])
  have hkill (k : envelope N V a →+* T)
      (hk : k.comp (algebraMap Â (envelope N V a)) = c) :
      (J ^ n).map j ≤ RingHom.ker k := by
    have hJ : J = Ĝ(N).I.map ((algebraMap (P(a)) F).comp (algebraMap Â (P(a)))) := by
      change (Ĝ(N).I.map (algebraMap Â (P(a)))).map (algebraMap (P(a)) F) = _
      exact Ideal.map_map _ _
    have hh : (J ^ n).map j = (Ĝ(N).I ^ n).map (algebraMap Â (envelope N V a)) := by
      rw [hJ, ← Ideal.map_pow, Ideal.map_map]
      rfl
    rw [hh, Ideal.map_le_iff_le_comap, RingHom.comap_ker, RingHom.ker_eq_comap_bot,
      ← Ideal.map_le_iff_le_comap, hk, hn]
  have hfg : J.FG := ((Ĝ(N).locallyPrincipal.fg).map _).map _
  ext x
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_mem_map_pow J hfg n x
  have hf : f (x - j y) = 0 := RingHom.mem_ker.mp (hkill f hc hy)
  have hg : g (x - j y) = 0 := RingHom.mem_ker.mp (hkill g rfl hy)
  rw [map_sub, sub_eq_zero] at hf hg
  change f x = g x
  exact hf.trans ((RingHom.congr_fun hfrac y).trans hg.symm)

private def pec338_index (ρ : R →ₐ[A ⧸ G.I] R') (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems)
    (θ : Fin (a + 1) →o Fin (b + 1)) (i : Fin (a + 1) × (completedChart N V).generators) :
    Fin (b + 1) × (completedChart N V').generators :=
  (θ i.1, ⟨ρ i.2.val, completedChart_generators N V' ▸
    hρ i.2.val (completedChart_generators N V ▸ i.2.property)⟩)

private theorem pec338_polynomial_comp (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1))
    {f : envelope N V a ⟶ envelope N V' b}
    (hf : ∀ j v, f.hom (polynomialMap N V a (MvPolynomial.X (j, v))) =
      polynomialMap N V' b (MvPolynomial.X (pec338_index ρ hρ θ (j, v)))) :
    f.hom.toRingHom.comp (polynomialMap N V a) = (polynomialMap N V' b).comp
      (MvPolynomial.rename (R := Â) (pec338_index ρ hρ θ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_C, pec338_coeff, AlgHom.commutes]
  · rintro ⟨j, v⟩
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X] using hf j v

private theorem pec338_augmentation_kernel (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    K(a) ≤ (RingHom.ker ((completedChart N V').augmentation b)).comap
      (MvPolynomial.rename (R := Â) (pec338_index ρ hρ θ)).toRingHom := by
  let σ := MvPolynomial.rename (R := Â) (pec338_index (N := N) ρ hρ θ)
  let ρ' : R →ₐ[Â ⧸ Ĝ(N).I] R' :=
    { ρ.toRingHom with commutes' := fun x => ρ.commutes (residueEquiv N x) }
  have haug : ((completedChart N V').augmentation b).comp σ.toRingHom =
      ρ'.toRingHom.comp ((completedChart N V).augmentation a) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [σ, PrimeComparison.Chart.augmentation, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C,
        MvPolynomial.eval₂Hom_C, AlgHom.commutes]
    · intro i
      simp only [σ, PrimeComparison.Chart.augmentation, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
        MvPolynomial.eval₂Hom_X', pec338_index]
      rfl
  change K(a) ≤ (RingHom.ker ((completedChart N V').augmentation b)).comap σ.toRingHom
  rw [RingHom.comap_ker, haug]
  exact fun x hx => RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

private theorem pec338_jet_kernel (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1))
    {f : envelope N V a →+* envelope N V' b}
    (hf : f.comp (polynomialMap N V a) = (polynomialMap N V' b).comp
      (MvPolynomial.rename (R := Â) (pec338_index ρ hρ θ)).toRingHom) (r : ℕ+) :
    RingHom.ker (rationalJet N V a r) ≤ RingHom.ker ((rationalJet N V' b r).comp f) := by
  let σ := MvPolynomial.rename (R := Â) (pec338_index (N := N) ρ hρ θ)
  let K' := RingHom.ker ((completedChart N V').augmentation b)
  have hK : K(a) ≤ K'.comap σ.toRingHom := pec338_augmentation_kernel ρ hρ θ
  let n := r.natPred + 1
  let q := Ideal.quotientMapₐ (K' ^ n) (σ.restrictScalars ℤ)
    ((Ideal.pow_right_mono hK n).trans (Ideal.le_comap_pow _ _))
  let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  let τ := rationalJet N V a r
  let υ := rationalJet N V' b r
  have hτ : τ.comp (polynomialMap N V a) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _) :=
    ((completedChart N V).jet_existsUnique N̂ a r.natPred).exists.choose_spec
  have hυ : υ.comp (polynomialMap N V' b) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _) :=
    ((completedChart N V').jet_existsUnique N̂ b r.natPred).exists.choose_spec
  have he : υ.comp f = t.toRingHom.comp τ := by
    apply pec338_jet_ext a n
    · rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc σ.toRingHom, hυ,
        RingHom.comp_assoc (polynomialMap N V a) τ t.toRingHom, hτ]
      exact RingHom.ext fun x => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Algebra.TensorProduct.includeRight_apply, t, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        rfl
    · rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro x hx
      have hIK : Ĝ(N).I.map (algebraMap Â (P(a))) ≤ K(a) := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro y hy
        simp only [Ideal.mem_comap, RingHom.mem_ker, PrimeComparison.Chart.augmentation,
          MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
      have hxK : MvPolynomial.C x ∈ K(a) ^ n :=
        Ideal.pow_right_mono hIK n (Ideal.map_pow (algebraMap Â (P(a))) Ĝ(N).I n ▸
          Ideal.mem_map_of_mem (algebraMap Â (P(a))) hx)
      have hqzero : Ideal.Quotient.mk (K(a) ^ (r.natPred + 1)) (MvPolynomial.C x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hxK
      have hzero : τ (algebraMap Â (envelope N V a) x) = 0 := by
        simpa only [RingHom.comp_apply, pec338_coeff, hqzero, map_zero] using
          (RingHom.congr_fun hτ (MvPolynomial.C x))
      simp only [Ideal.mem_comap, Submodule.mem_bot, RingHom.comp_apply, hzero, map_zero]
  rw [he]
  exact fun x hx => RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

end

section

private theorem pec342_substitution_level (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1))
    {f : envelope N V a ⟶ envelope N V' b}
    (hf : f.hom.toRingHom.comp (polynomialMap N V a) = (polynomialMap N V' b).comp
      (MvPolynomial.rename (R := Â) (pec338_index ρ hρ θ)).toRingHom) (n : ℕ) :
    (completedChart N V).finiteIdeal N̂ a n n ≤
      ((completedChart N V').finiteIdeal N̂ b n n).comap f.hom.toRingHom := by
  let D := N̂.envelope ((completedChart N V).toric a) (K(a))
  let P' := MvPolynomial (Fin (b + 1) × (completedChart N V').generators) Â
  let D' := N̂.envelope ((completedChart N V').toric b)
    (RingHom.ker ((completedChart N V').augmentation b))
  let g : D →+* D' := f.hom.toRingHom
  change _ ≤ Ideal.comap g _
  let r : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hcoeff : f.hom.toRingHom.comp (algebraMap Â (envelope N V a)) =
      algebraMap Â (envelope N V' b) := f.hom.comp_algebraMap
  have h := pec338_jet_kernel ρ hρ θ hf r
  apply Ideal.map_le_iff_le_comap.mp
  rw [PrimeComparison.Chart.finiteIdeal, PrimeComparison.Chart.finiteIdeal,
    Ideal.map_sup, Ideal.map_mul, Ideal.map_map, Ideal.map_map]
  rw [show g.comp ((algebraMap (P(a)) D).comp (algebraMap Â (P(a)))) =
      ((algebraMap P' D').comp (algebraMap Â P')) from hcoeff]
  refine sup_le_sup le_rfl (mul_le_mul' le_rfl ?_)
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  exact h

end

/-- Every morphism of diagonal presentations acts on E by the unique extension of the
substitution T_{j,v} ↦ T_{θ(j),ρ(v)} over the completed coefficients. -/
theorem envelopeMap_existsUnique (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    ∃! f : envelope N V a ⟶ envelope N V' b,
      ∀ (j : Fin (a + 1)) (v : (completedChart N V).generators),
        f.hom (polynomialMap N V a (MvPolynomial.X (j, v))) =
          polynomialMap N V' b (MvPolynomial.X (θ j, ⟨ρ v,
              completedChart_generators N V' ▸ hρ v (completedChart_generators N V ▸ v.property)⟩)) := by
  let ρ' : R →ₐ[Â ⧸ Ĝ(N).I] R' :=
    { ρ.toRingHom with commutes' := fun x => ρ.commutes (residueEquiv N x) }
  have hρ' : ∀ v ∈ (completedChart N V).generators,
      ρ' v ∈ (completedChart N V').generators := fun v hv =>
    completedChart_generators N V' ▸ hρ v (completedChart_generators N V ▸ hv)
  let σ := MvPolynomial.rename (R := Â) (pec338_index (N := N) ρ hρ θ)
  obtain ⟨f, ⟨hf, _⟩, hu⟩ :=
    PrimeComparison.p_factorial_naturality N̂ (completedChart N V) (completedChart N V')
      ρ' hρ' a b θ
  have hf' : f.comp (polynomialMap N V a) = (polynomialMap N V' b).comp σ.toRingHom := hf
  have hscalar (x : Â) : f (algebraMap Â (envelope N V a) x) =
      algebraMap Â (envelope N V' b) x := by
    have hx := RingHom.congr_fun hf' (MvPolynomial.C x)
    change f (polynomialMap N V a (MvPolynomial.C x)) =
      polynomialMap N V' b (σ (MvPolynomial.C x)) at hx
    simpa only [σ, MvPolynomial.rename_C, pec338_coeff] using hx
  let fₐ : envelope N V a →ₐ[Â] envelope N V' b :=
    { toRingHom := f, commutes' := hscalar }
  refine ⟨CommAlgCat.ofHom (X := envelope N V a) (Y := envelope N V' b) fₐ,
    fun j v => ?_, fun g hg => ?_⟩
  · have hx := RingHom.congr_fun hf' (MvPolynomial.X (j, v))
    change f (polynomialMap N V a (MvPolynomial.X (j, v))) =
      polynomialMap N V' b (σ (MvPolynomial.X (j, v))) at hx
    rw [show σ (MvPolynomial.X (j, v)) =
      MvPolynomial.X (pec338_index (N := N) ρ hρ θ (j, v)) from MvPolynomial.rename_X _ _] at hx
    exact hx
  · have hg' := pec338_polynomial_comp ρ hρ θ hg
    let F := (completedChart N V).factorialSystem N̂ a
    let F' := (completedChart N V').factorialSystem N̂ b
    have hgLevel (n : ℕ) : F.level n ≤ (F'.level n).comap g.hom.toRingHom :=
      pec342_substitution_level ρ hρ θ hg' n
    have he := hu g.hom.toRingHom ⟨hg', hgLevel, RingHom.ext
      (F.map_of F' g.hom.toRingHom id monotone_id hgLevel)⟩
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (RingHom.congr_fun he)

/-- The induced map of I-adically completed Adams envelopes. -/
@[expose] def envelopeMap (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    envelope N V a ⟶ envelope N V' b :=
  (envelopeMap_existsUnique ρ hρ θ).exists.choose

/-- On each variable, the envelope map is the substitution of its generator and position. -/
theorem envelopeMap_X (ρ : R →ₐ[A ⧸ G.I] R') (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems)
    (θ : Fin (a + 1) →o Fin (b + 1)) (j : Fin (a + 1)) (v : (completedChart N V).generators) :
    (envelopeMap ρ hρ θ).hom (polynomialMap N V a (MvPolynomial.X (j, v))) =
      polynomialMap N V' b (MvPolynomial.X (θ j, ⟨ρ v,
        completedChart_generators N V' ▸ hρ v (completedChart_generators N V ▸ v.property)⟩)) :=
  (envelopeMap_existsUnique ρ hρ θ).exists.choose_spec j v

/-- A substitution on E preserves both precisions. -/
theorem envelopeMap_precision (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) (m r : ℕ+) :
    precisionIdeal N V a m r ≤
      (precisionIdeal N V' b m r).comap (envelopeMap ρ hρ θ).hom.toRingHom := by
  let f := envelopeMap (N := N) ρ hρ θ
  have hf := pec338_polynomial_comp ρ hρ θ (envelopeMap_X (N := N) ρ hρ θ)
  have hcoeff : f.hom.toRingHom.comp (algebraMap Â (envelope N V a)) =
      algebraMap Â (envelope N V' b) := f.hom.comp_algebraMap
  have hc : (envelopeMap (N := N) ρ hρ θ).hom.toRingHom.comp
      ((algebraMap Â (envelope N V a)).comp (algebraMap A Â)) =
      (algebraMap Â (envelope N V' b)).comp (algebraMap A Â) := by
    rw [← RingHom.comp_assoc]
    exact congrArg (fun k : Â →+* envelope N V' b => k.comp (algebraMap A Â)) hcoeff
  rw [← Ideal.map_le_iff_le_comap, precisionIdeal, precisionIdeal, Ideal.map_sup,
    Ideal.map_mul, Ideal.map_map, Ideal.map_map, hc]
  refine sup_le_sup le_rfl (mul_le_mul' le_rfl ?_)
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  exact pec338_jet_kernel ρ hρ θ hf r

/-- Substitution at each pair of precisions gives the natural map of finite quotient diagrams. -/
@[expose] def precisionDiagramMap (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    precisionDiagram N V a ⟶ precisionDiagram N V' b where
  app i := CommAlgCat.ofHom (Ideal.quotientMapₐ _ (envelopeMap ρ hρ θ).hom
    (envelopeMap_precision ρ hρ θ (OrderDual.ofDual i.1) (OrderDual.ofDual i.2)))
  naturality _ _ _ := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Substitution on ℰ, obtained by applying the limit functor to the maps of finite quotients. -/
@[expose] def factorialCompletionMap (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    factorialCompletion N V a ⟶ factorialCompletion N V' b :=
  limMap (precisionDiagramMap ρ hρ θ)

end Substitution

variable {N V}

/-- The degree-zero module of a coefficient algebra, followed by derived completion at (p)
over the original base A. -/
@[expose] def derivedPrimeCompletion (p : Nat.Primes) :
    CommAlgCat.{u} Â ⥤ DerivedCategory (ModuleCat.{u} A) :=
  modules Â ⋙ ModuleCat.restrictScalars (algebraMap A Â) ⋙
    DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ⋙
    completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)

section

variable {A₁ B₁ : Type u} [CommRing A₁] [CommRing B₁]

private theorem pec_invert_of_precomp (n : ℕ) {M T : DerivedCategory (ModuleCat.{u} A₁)}
    (f : M ⟶ T) (h : ∀ Y, IsDerivedComplete (Ideal.span {(n : A₁)}) Y →
      Function.Bijective (fun g : T ⟶ Y => f ≫ g)) :
    IsIso ((completionFunctor (Ideal.span {(n : A₁)}) (Submodule.fg_span_singleton _)).map f) := by
  let J : Ideal A₁ := Ideal.span {(n : A₁)}
  let hj : J.FG := Submodule.fg_span_singleton _
  let L := completionFunctor J hj
  let η := completionUnit J hj
  have H := DerivedCompletion.derivedCompletion_isReflection A₁ (completionGenerators J hj).val
  rw [(completionGenerators J hj).property] at H
  have test (Y) (hY : IsDerivedComplete J Y) :
      Function.Bijective (fun g : L.obj T ⟶ Y => L.map f ≫ g) := by
    apply (Function.Bijective.of_comp_iff' (H.2 M Y hY) _).mp
    have eq : (fun g : L.obj T ⟶ Y => η.app M ≫ L.map f ≫ g) = fun g => f ≫ η.app T ≫ g :=
      funext fun g => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun g : L.obj T ⟶ Y => η.app M ≫ L.map f ≫ g)
    rw [eq]
    exact (h Y hY).comp (H.2 T Y hY)
  obtain ⟨g, hg⟩ := (test _ (H.1 M)).surjective (𝟙 _)
  refine ⟨g, hg, (test _ (H.1 T)).injective ?_⟩
  change L.map f ≫ g ≫ L.map f = L.map f ≫ 𝟙 _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map f) hg).trans ((Category.id_comp _).trans (Category.comp_id _).symm))


private theorem pec_restrict_completion (i : A₁ →+* B₁) (n : ℕ)
    {X Z : DerivedCategory (ModuleCat.{u} B₁)} (f : X ⟶ Z)
    (hf : IsIso ((completionFunctor (Ideal.span {(n : B₁)}) (Submodule.fg_span_singleton _)).map f)) :
    IsIso ((completionFunctor (Ideal.span {(n : A₁)}) (Submodule.fg_span_singleton _)).map
      ((ModuleCat.restrictScalars i).mapDerivedCategory.map f)) := by
  let F := (ModuleCat.restrictScalars i).mapDerivedCategory
  let U := Dualizing.derivedHom.{u,u,u} i
  obtain ⟨adj⟩ := Dualizing.restrictScalarsDerived_adj_derivedHom.{u,u,u} i
  have : U.IsRightAdjoint := ⟨F, ⟨adj⟩⟩
  have : U.Additive := adj.right_adjoint_additive
  let J : Ideal B₁ := Ideal.span {(n : B₁)}
  let hj : J.FG := Submodule.fg_span_singleton _
  let L := completionFunctor J hj
  let η := completionUnit J hj
  have H := DerivedCompletion.derivedCompletion_isReflection B₁
    (completionGenerators J hj).val
  rw [(completionGenerators J hj).property] at H
  apply pec_invert_of_precomp
  intro Y hY
  have hy := hY _ (Ideal.mem_span_singleton_self _)
  have hU : IsDerivedCompleteAt (U.obj Y) (n : B₁) := by
    have : IsIso (oneSubSmulShift Y (n : A₁)) := hy
    have hi : IsIso (U.map (oneSubSmulShift Y (n : A₁))) := U.map_isIso _
    have he : U.map (oneSubSmulShift Y (n : A₁)) ≫ piComparison U (fun _ : ℕ => Y) =
        piComparison U (fun _ : ℕ => Y) ≫ oneSubSmulShift (U.obj Y) (n : B₁) := by
      apply Pi.hom_ext
      intro k
      simp only [Category.assoc, piComparison_comp_π, ← U.map_comp, oneSubSmulShift_π,
        Nat.cast_smul_eq_nsmul, U.map_sub, U.map_nsmul, Preadditive.comp_sub, Preadditive.comp_nsmul]
    rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff (piComparison U _), ← he]
    infer_instance
  have hUY : IsDerivedComplete J (U.obj Y) := by
    intro x hx
    exact mem_derivedCompleteIdeal_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr
      (mem_derivedCompleteIdeal_iff.mpr hU) hx)
  have hbij : Function.Bijective (fun g : Z ⟶ U.obj Y => f ≫ g) := by
    apply (Function.Bijective.of_comp_iff _ (H.2 Z _ hUY)).mp
    have he : ((fun g : Z ⟶ U.obj Y => f ≫ g) ∘ (fun g : L.obj Z ⟶ U.obj Y => η.app Z ≫ g)) =
        (fun g : L.obj X ⟶ U.obj Y => η.app X ≫ g) ∘
          (fun g : L.obj Z ⟶ U.obj Y => L.map f ≫ g) := by
      funext g
      change f ≫ η.app Z ≫ g = η.app X ≫ L.map f ≫ g
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ g) (η.naturality f)
    change Function.Bijective ((fun g : Z ⟶ U.obj Y => f ≫ g) ∘ (fun g : L.obj Z ⟶ U.obj Y => η.app Z ≫ g))
    rw [he]
    exact (H.2 X _ hUY).comp ⟨fun _ _ h => (cancel_epi _).mp h,
      fun g => ⟨inv (L.map f) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv X Y).bijective _).mp
  have he : ((adj.homEquiv X Y) ∘ (fun g : F.obj Z ⟶ Y => F.map f ≫ g)) =
      (fun g : Z ⟶ U.obj Y => f ≫ g) ∘ (adj.homEquiv Z Y) := by
    funext g
    exact adj.homEquiv_naturality_left f g
  rw [he]
  exact hbij.comp (adj.homEquiv Z Y).bijective

end

section

variable (N V) (a : ℕ)

local notation "E" => envelope N V a
local notation "D" => precisionDiagram N V a
local notation "Ix" => (ℕ+ᵒᵈ × ℕ+ᵒᵈ)
private def pec_diagonal (n : ℕ) : Ix := (OrderDual.toDual n.succPNat, OrderDual.toDual n.succPNat)
private def pec_index (i : Ix) : ℕ := max (OrderDual.ofDual i.1).natPred (OrderDual.ofDual i.2).natPred
private theorem pec_index_diagonal (n : ℕ) : pec_index (pec_diagonal n) = n := by
  simp only [pec_index, pec_diagonal, OrderDual.ofDual_toDual, Nat.natPred_succPNat, max_self]
private theorem pec_index_le (i : Ix) : pec_diagonal (pec_index i) ≤ i := by
  constructor
  · change OrderDual.ofDual i.1 ≤ (pec_index i).succPNat
    exact PNat.natPred_le_natPred.mp (by rw [Nat.natPred_succPNat]; exact le_max_left _ _)
  · change OrderDual.ofDual i.2 ≤ (pec_index i).succPNat
    exact PNat.natPred_le_natPred.mp (by rw [Nat.natPred_succPNat]; exact le_max_right _ _)

private def pec_arrow {i j : Ix} (h : i ≤ j) : (i ⟶ j) :=
  (homOfLE h.1, homOfLE h.2)

private theorem pec_system_ext {B : Type*} [CommRing B] (F F' : System B)
    (h : F.level = F'.level) : F = F' := by
  cases F
  cases F'
  congr

section AbstractLimit

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
variable (J : Ix → Ideal C)
private def pec_quotientDiagram (hJ : Monotone J) : Ix ⥤ CommAlgCat.{u} B where
  obj i := CommAlgCat.of B (C ⧸ J i)
  map f := CommAlgCat.ofHom (Ideal.Quotient.factorₐ B
    (hJ (show _ ≤ _ from ⟨leOfHom f.1, leOfHom f.2⟩)))
  map_id _ := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp _ _ := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

private def pec_diag_tower (hJ : Monotone J) : System C :=
  ⟨fun n => J (pec_diagonal n), fun m n h => hJ (show pec_diagonal n ≤ pec_diagonal m from by
    constructor <;> change m.succPNat ≤ n.succPNat <;>
      exact PNat.natPred_le_natPred.mp (by simpa only [Nat.natPred_succPNat] using h))⟩

@[instance_reducible] private def pec_towerAlgebra (hJ : Monotone J) : Algebra B (pec_diag_tower J hJ).limit :=
  ((pec_diag_tower J hJ).of.comp (algebraMap B C)).toAlgebra

attribute [local instance] pec_towerAlgebra

private def pec_eval (hJ : Monotone J) (n : ℕ) : (pec_diag_tower J hJ).limit →ₐ[B] C ⧸ (pec_diag_tower J hJ).level n where
  toRingHom := (Pi.evalRingHom (fun n => C ⧸ (pec_diag_tower J hJ).level n) n).comp (pec_diag_tower J hJ).limit.subtype
  commutes' _ := rfl

private def pec_cone (hJ : Monotone J) : Cone (pec_quotientDiagram (B := B) J hJ) where
  pt := CommAlgCat.of B (pec_diag_tower J hJ).limit
  π :=
    { app := fun i => CommAlgCat.ofHom (pec_eval J hJ (pec_index i)) ≫
        (pec_quotientDiagram (B := B) J hJ).map (pec_arrow (pec_index_le i))
      naturality := by
        intro i j f
        have h : pec_index j ≤ pec_index i := max_le_max
          (PNat.natPred_monotone (leOfHom f.1)) (PNat.natPred_monotone (leOfHom f.2))
        ext x
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (pec_index i))
        have hx := (pec_diag_tower J hJ).compat x h
        rw [← hy, Ideal.Quotient.factor_mk] at hx
        change Ideal.Quotient.factor (hJ (pec_index_le j)) (x.val (pec_index j)) =
          Ideal.Quotient.factor (hJ ⟨leOfHom f.1, leOfHom f.2⟩)
            (Ideal.Quotient.factor (hJ (pec_index_le i)) (x.val (pec_index i)))
        rw [← hy, ← hx]
        rfl }

private theorem pec_cone_diagonal (hJ : Monotone J) (n : ℕ) (x : (pec_diag_tower J hJ).limit) :
    ((pec_cone (B := B) J hJ).π.app (pec_diagonal n)).hom x = x.val n := by
  have h := (pec_diag_tower J hJ).compat x (show n ≤ pec_index (pec_diagonal n) by rw [pec_index_diagonal])
  exact h

private def pec_cone_lift (hJ : Monotone J) (s : Cone (pec_quotientDiagram (B := B) J hJ)) : s.pt →ₐ[B] (pec_diag_tower J hJ).limit where
  toFun := fun x => ⟨fun n => (s.π.app (pec_diagonal n)).hom x, by
    change (fun n => (s.π.app (pec_diagonal n)).hom x : ∀ n, C ⧸ (pec_diag_tower J hJ).level n) ∈
      TauCeti.ringTowerLimit (pec_diag_tower J hJ).step
    exact TauCeti.mem_ringTowerLimit.mpr (fun n => by
    have h : pec_diagonal (n + 1) ≤ pec_diagonal n := by
      constructor <;> change n.succPNat ≤ (n + 1).succPNat <;>
        exact PNat.natPred_le_natPred.mp (by simp only [Nat.natPred_succPNat]; omega)
    have hh := s.w (pec_arrow h)
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh) x)⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_one' := Subtype.ext (funext fun n => map_one _)
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)
  map_mul' x y := Subtype.ext (funext fun n => map_mul _ _ _)
  commutes' x := Subtype.ext (funext fun n => (s.π.app (pec_diagonal n)).hom.commutes x)

private def pec_cone_isLimit (hJ : Monotone J) : IsLimit (pec_cone (B := B) J hJ) where
  lift s := CommAlgCat.ofHom (pec_cone_lift J hJ s)
  fac s j := by
    exact s.w (pec_arrow (pec_index_le j))
  uniq s f hf := by
    apply CommAlgCat.hom_ext
    ext x
    apply Subtype.ext
    funext n
    have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hf (pec_diagonal n))) x
    exact (pec_cone_diagonal (B := B) J hJ n (f.hom x)).symm.trans h

private theorem pec_limit_iso (hJ : Monotone J) {T : Type*} [Category T]
    (H : CommAlgCat.{u} B ⥤ T)
    (q : CommAlgCat.of B C ⟶ limit (pec_quotientDiagram (B := B) J hJ))
    (hq : ∀ i, q ≫ limit.π (pec_quotientDiagram (B := B) J hJ) i = CommAlgCat.ofHom (Ideal.Quotient.mkₐ B (J i)))
    (hf : IsIso (H.map (CommAlgCat.ofHom
      ({ (pec_diag_tower J hJ).of with commutes' := fun _ => rfl } : C →ₐ[B] (pec_diag_tower J hJ).limit)))) :
    IsIso (H.map q) := by
  let e := (pec_cone_isLimit (B := B) J hJ).conePointUniqueUpToIso (limit.isLimit (pec_quotientDiagram (B := B) J hJ))
  let f : CommAlgCat.of B C ⟶ (pec_cone (B := B) J hJ).pt := CommAlgCat.ofHom
    ({ (pec_diag_tower J hJ).of with commutes' := fun _ => rfl } : C →ₐ[B] (pec_diag_tower J hJ).limit)
  have he : f ≫ e.hom = q := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, hq]
    have h : e.hom ≫ limit.π (pec_quotientDiagram (B := B) J hJ) j = (pec_cone (B := B) J hJ).π.app j :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
    rw [h]
    ext x
    rfl
  rw [← he, H.map_comp]
  have : IsIso (H.map f) := hf
  infer_instance

end AbstractLimit

private def pec_ideal (i : Ix) : Ideal E :=
  precisionIdeal N V a (OrderDual.ofDual i.1) (OrderDual.ofDual i.2)

private theorem pec_ideal_mono : Monotone (pec_ideal N V a) :=
  fun _ _ h => precisionIdeal_le N V a h.1 h.2

private def pec_tower : System E := pec_diag_tower (pec_ideal N V a) (pec_ideal_mono N V a)

private theorem pec_tower_eq :
    pec_tower N V a = (completedChart N V).factorialSystem N̂ a := by
  have h (n : ℕ) : (pec_tower N V a).level n = (completedChart N V).finiteIdeal N̂ a n n := by
    change precisionIdeal N V a n.succPNat n.succPNat = _
    rw [precisionIdeal, PrimeComparison.Chart.finiteIdeal, ← Ideal.map_map, ← Ideal.map_map,
      Ideal.map_pow, (completedBase N).weight_map, ← (completedBase N).ideal_eq]
    rfl
  exact pec_system_ext _ _ (funext h)

local notation "S" => pec_tower N V a

private theorem pec_comparison (p : Nat.Primes) :
    IsIso ((CompletedSupplements.modules Â ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0 ⋙
      completionFunctor (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).map
        (toFactorialCompletion N V a)) := by
  have h := PrimeComparison.p_factorial N̂ (completedChart N V) p a
  have h' : IsIso (PrimeComparison.completeMap p (algebraMap Â E) (S).of) := by
    rw [pec_tower_eq]
    exact h
  let H := CompletedSupplements.modules Â ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0 ⋙
    completionFunctor (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)
  exact pec_limit_iso (B := Â) (pec_ideal N V a) (pec_ideal_mono N V a) H
    (toFactorialCompletion N V a) (toFactorialCompletion_π N V a) h'

end

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Clause c1 states that the comparison E → ℰ
is an isomorphism after derived completion at any prime p. -/
theorem p_factorial (N : AllOrders.Normalized G) (V : Generators G R)
    (p : Nat.Primes) (a : ℕ) :
    IsIso ((derivedPrimeCompletion (G := G) p).map (toFactorialCompletion N V a)) := by
  let M := modules Â
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0
  let F := ModuleCat.restrictScalars (algebraMap A Â)
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let L := completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)
  let f := M.map (toFactorialCompletion N V a)
  have hB : IsIso ((completionFunctor (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).map
      (S.map f)) := pec_comparison N V a p
  have hA : IsIso (L.map (F.mapDerivedCategory.map (S.map f))) :=
    pec_restrict_completion (algebraMap A Â) p.val (S.map f) hB
  let e := F.mapDerivedCategorySingleFunctor 0
  have he : F.mapDerivedCategory.map (S.map f) ≫ e.hom.app (M.obj (factorialCompletion N V a)) =
      e.hom.app (M.obj (envelope N V a)) ≫ T.map (F.map f) := e.hom.naturality f
  change IsIso (L.map (T.map (F.map f)))
  rw [← isIso_comp_left_iff (L.map (e.hom.app (M.obj (envelope N V a)))), ← L.map_comp, ← he,
    L.map_comp]
  infer_instance

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Clause c2 states that the comparison
after derived p-completion commutes with every morphism of diagonal presentations. -/
theorem p_factorial_naturality {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    (N : AllOrders.Normalized G) {V : Generators G R} {V' : Generators G R'}
    (p : Nat.Primes) {a b : ℕ} (ρ : R →ₐ[A ⧸ G.I] R')
    (hρ : ∀ v ∈ V.elems, ρ v ∈ V'.elems) (θ : Fin (a + 1) →o Fin (b + 1)) :
    (derivedPrimeCompletion (G := G) p).map (envelopeMap (N := N) ρ hρ θ) ≫
        (derivedPrimeCompletion (G := G) p).map (toFactorialCompletion N V' b) =
      (derivedPrimeCompletion (G := G) p).map (toFactorialCompletion N V a) ≫
        (derivedPrimeCompletion (G := G) p).map (factorialCompletionMap (N := N) ρ hρ θ) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply limit.hom_ext
  intro i
  let f : envelope N V a ⟶ limit (precisionDiagram N V a) := toFactorialCompletion N V a
  let g : envelope N V' b ⟶ limit (precisionDiagram N V' b) := toFactorialCompletion N V' b
  let α := precisionDiagramMap (N := N) ρ hρ θ
  change (envelopeMap ρ hρ θ ≫ g) ≫ limit.π (precisionDiagram N V' b) i =
    (f ≫ limMap α) ≫ limit.π (precisionDiagram N V' b) i
  have hf : f ≫ limit.π (precisionDiagram N V a) i = toPrecision N V a i :=
    toFactorialCompletion_π N V a i
  have hg : g ≫ limit.π (precisionDiagram N V' b) i = toPrecision N V' b i :=
    toFactorialCompletion_π N V' b i
  rw [Category.assoc, hg, Category.assoc, limMap_π, ← Category.assoc, hf]
  ext x
  rfl

/-- On the affine line over the cyclotomic base, the two cofaces select distinct positions.
The base has nonzero I and is not I-adically complete. Both cofaces have the same input
generator, and their images remain distinct in the factorial completion in degree one. -/
theorem cyclotomicLine_witness :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G)
      (V : Generators G (Polynomial (Polynomial ℤ ⧸ G.I))),
      G.I = Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} ∧
      ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      (∀ n, G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}) ∧
      V.elems = {Polynomial.X} ∧
      let ρ := AlgHom.id (Polynomial ℤ ⧸ G.I) (Polynomial (Polynomial ℤ ⧸ G.I))
      let hρ : ∀ v ∈ V.elems, ρ v ∈ V.elems := fun _ hv => hv
      let θ₀ : Fin (0 + 1) →o Fin (1 + 1) := OrderHom.const _ 0
      let θ₁ : Fin (0 + 1) →o Fin (1 + 1) := OrderHom.const _ 1
      (envelopeMap (N := N) ρ hρ θ₀ ≫ toFactorialCompletion N V 1 ≠
        envelopeMap (N := N) ρ hρ θ₁ ≫ toFactorialCompletion N V 1) ∧
      ¬ IsZero ((derivedPrimeCompletion (G := G) ⟨2, Nat.prime_two⟩).obj
        (factorialCompletion N V 1)) := by
  sorry

end Masullo.ADIV.PrimewiseEnvelopeCompletionsExact
