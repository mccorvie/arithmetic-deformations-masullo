module

public import Masullo.PartI.Chapter2.CrystallineSite.Squares
public import Masullo.PartI.Chapter2.CrystallineSite.Witnesses
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.Basic
import Masullo.PartI.Chapter3.QDeRham.LabelledThickeningsExact_Imports

/-!
# The small étale sites of the charts modulo `h^s`

Complete Lemma I.3.2.1.1, p. 83, second and third sentences, on the `q`-crystalline site `CrisQ X` of
Definition I.2.1.1.1: for an index `i = (U, V, a, r)` and `s ≥ 1`, the closed immersion
`U → T_i ×_S S/(h^s)` induces an equivalence on small étale sites, and the same holds after étale base
change on `T_i`.

* `chartModH i s`, `immersionModH i s`: the fibre product `T_i ×_S S/(h^s)`, with `S = ℤ[q]` and
  `h = q - 1`, and the closed immersion `U → T_i ×_S S/(h^s)` lying over `U ↪ T_i`;
* `immersionModH_etaleSite`: clause `c2`;
* `etaleModH f s`, `residueModH f s`: for `f : W → T_i`, the fibre product `W ×_S S/(h^s)` and the map
  `U ×_{T_i} W → W ×_S S/(h^s)`, which is the base change of `immersionModH i s`
  (`etaleModHMap_isPullback`, `residueModH_isPullback`);
* `residueModH_etaleSite`: clause `c3`, and `CrisQ.residueModH_etaleSite` for the objects of `CrisQ X`;
* `immersion_not_isEquivalence`, `immersionModH_not_isIso`, `specZ_witness`: without the reduction modulo
  `h^s` the statement fails for `r ≥ 6`, and for `r, s ≥ 2` the closed immersion is not an isomorphism.

The small étale site of a scheme `Y` is Mathlib's `Y.Etale` with `Y.smallEtaleTopology`. The functor
induced by `j : Z → Y` is the base change `V ↦ V ×_Y Z`, `Stacks.EtaleCohomology.smallEtaleBaseChange j`.
That it is an equivalence of sites means that it is an equivalence of categories and that a sieve is
covering if and only if its image is.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals
  Stacks.EtaleCohomology

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

/-! ### The scheme `Spec(S/(h^s))` -/

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The scheme `Spec(S/(h^s))`, with `S = ℤ[q]`, `h = q - 1`
and `s ≥ 1`. -/
@[expose] def specModH (s : ℕ+) : Scheme.{0} :=
  Spec (CommRingCat.of (S ⧸ Ideal.span {h ^ s.val}))

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The closed immersion `Spec(S/(h^s)) ↪ Spec(S)`. -/
@[expose] def specModHIncl (s : ℕ+) : specModH s ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {h ^ s.val})))

instance instIsClosedImmersionSpecModHIncl (s : ℕ+) : IsClosedImmersion (specModHIncl s) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The value at `q = 1` of `h^s` is zero for `s ≥ 1`. -/
theorem eval_h_pow (s : ℕ+) : Polynomial.eval 1 (h ^ s.val) = 0 := by
  rw [h, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
    zero_pow s.ne_zero]

/-- The map `S/(h^s) → ℤ`, `q ↦ 1`. -/
@[expose] def evalOneModH (s : ℕ+) : S ⧸ Ideal.span {h ^ s.val} →+* ℤ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 1) (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (eval_h_pow s))))

/-- The map `S/(h^s) → ℤ` is evaluation at `q = 1`. -/
theorem evalOneModH_mk (s : ℕ+) (x : S) :
    evalOneModH s (Ideal.Quotient.mk _ x) = Polynomial.eval 1 x := by rfl

/-- The point `q = 1`, `Spec(ℤ) ↪ Spec(S/(h^s))`. It is the analogue of `pointOne` for `S/(a_r)`. -/
@[expose] def pointOneModH (s : ℕ+) : Spec (CommRingCat.of ℤ) ⟶ specModH s :=
  Spec.map (CommRingCat.ofHom (evalOneModH s))

variable {X : SmSch}

/-! ### The charts modulo `h^s` -/

/-- Paper: Complete §I.2.1.1, p. 54. The structure map `T_i → Spec(S)` given by the action of
`S = ℤ[q]` on `B^a_{U,V,r}`. -/
@[expose] def toSpecS (i : Index (etaleRings X)) : T i ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom i.scalarS)

/-- The map `T_i → Spec(S)` is `T_i → Spec(S/(a_r)) ↪ Spec(S)`. -/
theorem toScalars_toSpecS (i : Index (etaleRings X)) :
    toScalars i ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (habiroSystem.level i.chart.r.val))) =
      toSpecS i :=
  (Spec.map_comp _ _).symm

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The fibre product `T_i ×_S S/(h^s)`, for an index
`i = (U, V, a, r)`. -/
@[expose] def chartModH (i : Index (etaleRings X)) (s : ℕ+) : Scheme.{0} :=
  pullback (toSpecS i) (specModHIncl s)

/-- The closed immersion `T_i ×_S S/(h^s) ↪ T_i`. -/
@[expose] def chartModHIncl (i : Index (etaleRings X)) (s : ℕ+) : chartModH i s ⟶ T i :=
  pullback.fst (toSpecS i) (specModHIncl s)

instance instIsClosedImmersionChartModHIncl (i : Index (etaleRings X)) (s : ℕ+) :
    IsClosedImmersion (chartModHIncl i s) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst (toSpecS i) (specModHIncl s)))

/-- On `U ↪ T_i` the coordinate `q` is `1`: the composite `U ↪ T_i → Spec(S)` is
`U → X → Spec(ℤ)` followed by the point `q = 1` of `Spec(S/(h^s))`. -/
theorem immersion_toSpecS (i : Index (etaleRings X)) (s : ℕ+) :
    immersion i ≫ toSpecS i =
      (toX i ≫ specZIsTerminal.from X.obj ≫ pointOneModH s) ≫ specModHIncl s := by
  have hZ : toX i ≫ specZIsTerminal.from X.obj =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (affineChart i).left.unop)) :=
    specZIsTerminal.hom_ext _ _
  have h1 : immersion i ≫ toSpecS i =
      Spec.map (CommRingCat.ofHom (i.augmentation.comp i.scalarS)) := (Spec.map_comp _ _).symm
  have h2 : pointOneModH s ≫ specModHIncl s =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ))) := (Spec.map_comp _ _).symm
  rw [h1, Category.assoc, Category.assoc, h2, ← Category.assoc, hZ]
  refine Eq.trans ?_ (Spec.map_comp _ _)
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => i.augmentation_scalarS x))

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The closed immersion `U → T_i ×_S S/(h^s)`, with
components `U ↪ T_i` and the point `q = 1` of `Spec(S/(h^s))`. It is the only map lying over
`U ↪ T_i` (`immersionModH_unique`). -/
@[expose] def immersionModH (i : Index (etaleRings X)) (s : ℕ+) : U i ⟶ chartModH i s :=
  pullback.lift (immersion i) (toX i ≫ specZIsTerminal.from X.obj ≫ pointOneModH s)
    (immersion_toSpecS i s)

/-- The map `U → T_i ×_S S/(h^s)` lies over the closed immersion `U ↪ T_i`. -/
theorem immersionModH_incl (i : Index (etaleRings X)) (s : ℕ+) :
    immersionModH i s ≫ chartModHIncl i s = immersion i :=
  pullback.lift_fst _ _ _

/-- The map `U → T_i ×_S S/(h^s)` is determined by the closed immersion `U ↪ T_i`. -/
theorem immersionModH_unique (i : Index (etaleRings X)) (s : ℕ+) (j : U i ⟶ chartModH i s)
    (hj : j ≫ chartModHIncl i s = immersion i) : j = immersionModH i s :=
  (cancel_mono (chartModHIncl i s)).mp (hj.trans (immersionModH_incl i s).symm)

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. "The closed immersion `U → T_i ×_S S/(h^s)`". -/
instance instIsClosedImmersionImmersionModH (i : Index (etaleRings X)) (s : ℕ+) :
    IsClosedImmersion (immersionModH i s) :=
  have : IsClosedImmersion (immersionModH i s ≫ chartModHIncl i s) :=
    (immersionModH_incl i s).symm ▸ instIsClosedImmersionImmersion i
  IsClosedImmersion.of_comp _ (chartModHIncl i s)

section Nil

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- On the finite stage of precision `(m, n)`, the `nm`-th power of an element of the kernel of the
augmentation is `h c + d` with `d ∈ H_n`. -/
private theorem sw327_36_stage_ker_pow (t : Site.Stage)
    (b : t.presentation.toAmbient.Bf t.presentation.J)
    (hb : t.augmentation (Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m, t.n)) b) = 0) :
    ∃ c d : t.presentation.toAmbient.Bf t.presentation.J, d ∈ t.orderRing.H t.n.val ∧
      b ^ (t.n.val * t.m.val) =
        parameter (t.presentation.toAmbient.Bf t.presentation.J) * c + d := by
  have h1 : b ^ (t.n.val * t.m.val) ∈ t.orderRing.mixedIdeal (t.m, t.n) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact t.ker_pow _ hb
  obtain ⟨u, hu, d, hd, he⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.pow_le_self t.m.ne_zero hu)
  exact ⟨c, d, hd, he.symm⟩

/-- The `r`-th power of an element of the kernel of `B^a_V → A_U` is `h c + d` with `d ∈ H_r`. -/
private theorem sw327_36_ker_pow_H (j : Index R) (b : j.presentation.toAmbient.Bf j.presentation.J)
    (hb : j.augmentation (j.res b) = 0) : ∃ c d : j.presentation.toAmbient.Bf j.presentation.J,
      d ∈ j.presentation.fractional.H j.chart.r.val ∧
      b ^ j.chart.r.val = j.coeff (MvPolynomial.C h) * c + d := by
  obtain ⟨c, d, hd, he⟩ := sw327_36_stage_ker_pow
    ⟨R.obj j.chart.label.chart, j.chart.label.generators, j.a, 1, j.chart.r⟩ b
    ((j.augmentation_res b).symm.trans hb)
  exact ⟨c, d, hd, (congrArg (b ^ ·) (mul_one j.chart.r.val)).symm.trans he⟩

/-- The kernel of the augmentation `B^a_V → A_U` does not depend on the precision `r`. -/
private theorem sw327_36_precision (ℓ : Label R) (a : SimplexCategory) {r r' : ℕ+} (hr : r ≤ r')
    (b : (⟨⟨ℓ, r'⟩, a⟩ : Index R).presentation.toAmbient.Bf
      (⟨⟨ℓ, r'⟩, a⟩ : Index R).presentation.J)
    (hb : (⟨⟨ℓ, r⟩, a⟩ : Index R).augmentation ((⟨⟨ℓ, r⟩, a⟩ : Index R).res b) = 0) :
    (⟨⟨ℓ, r'⟩, a⟩ : Index R).augmentation ((⟨⟨ℓ, r'⟩, a⟩ : Index R).res b) = 0 := by
  have h1 := Index.augmentation_ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := ⟨⟨ℓ, r'⟩, a⟩) ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩
    ((⟨⟨ℓ, r'⟩, a⟩ : Index R).res b)
  rw [Index.ringMap_precision ℓ a hr b, hb] at h1
  have h2 : R.map (𝟙 ℓ.chart) = 𝟙 _ := R.map_id _
  change 0 = (R.map (𝟙 ℓ.chart)).hom.hom _ at h1
  rw [h2] at h1
  exact h1.symm

/-- Paper: Complete Lemma I.3.2.1.1 (proof), p. 83. "The `n`th power of any element of the augmentation
ideal thus vanishes on this quotient": the `3r`-th power of an element of the kernel of the augmentation
`B^a_{U,V,r} → A_U` lies in the ideal generated by `h`. This is the case `n = 3r` of "`H_n ⊆ G_r` for
`n ≥ 3r`". -/
theorem augmentation_ker_pow (i : Index R) (x : i.ring) (hx : i.augmentation x = 0) :
    x ^ (3 * i.chart.r.val) ∈ Ideal.span {i.scalarS h} := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨ℓ, r⟩, a⟩ := i
  have hr : r ≤ 3 * r := PNat.coe_le_coe _ _ |>.mp
    (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨c, d, hd, he⟩ := sw327_36_ker_pow_H (⟨⟨ℓ, 3 * r⟩, a⟩ : Index R) b
    (sw327_36_precision ℓ a hr b hx)
  let i : Index R := ⟨⟨ℓ, r⟩, a⟩
  have hd' : i.res d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (i.presentation.fractional.H_three_le_G r.val hd)
  have h2 : i.res b ^ (3 * r.val) = i.scalarS h * i.res c + i.res d := congrArg i.res he
  rw [hd', add_zero] at h2
  exact h2.symm ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Nil

section Surjective

/-- Paper: Complete Lemma I.3.2.1.1 (proof), p. 83. "Thus the closed immersion is defined by a nil ideal":
the closed immersion `U → T_i ×_S S/(h^s)` is surjective on points. -/
theorem immersionModH_surjective (i : Index (etaleRings X)) (s : ℕ+) :
    Function.Surjective (immersionModH i s) := by
  intro x
  let p : PrimeSpectrum i.ring := chartModHIncl i s x
  have hp : i.scalarS h ∈ p.asIdeal := by
    let y : PrimeSpectrum (S ⧸ Ideal.span {h ^ s.val}) :=
      pullback.snd (toSpecS i) (specModHIncl s) x
    have hxy : PrimeSpectrum.comap i.scalarS p =
        PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {h ^ s.val})) y :=
      congrArg (fun k : chartModH i s ⟶ Spec (CommRingCat.of S) => k x)
        (pullback.condition (f := toSpecS i) (g := specModHIncl s))
    have hy : h ^ s.val ∈
        (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {h ^ s.val})) y).asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact y.asIdeal.zero_mem
    rw [← hxy] at hy
    exact (PrimeSpectrum.comap i.scalarS p).isPrime.mem_of_pow_mem _ hy
  have hmem : p ∈ Set.range (PrimeSpectrum.comap i.augmentation) := by
    rw [range_comap_of_surjective _ _ i.augmentation_surjective]
    intro b hb
    exact p.isPrime.mem_of_pow_mem _
      ((Ideal.span_singleton_le_iff_mem _).mpr hp (augmentation_ker_pow i b hb))
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, (chartModHIncl i s).isClosedEmbedding.injective ?_⟩
  refine Eq.trans ?_ hu
  exact congrArg (fun k : U i ⟶ T i => k u) (immersionModH_incl i s)

end Surjective

/-- Paper: Complete Lemma I.3.2.1.1, p. 83, clause `c2`. "For an index `i = (U, V, a, r)` the closed
immersion `U → T_i ×_S S/(h^s)` induces an equivalence on small étale sites": base change along this
closed immersion is an equivalence from the category of schemes étale over `T_i ×_S S/(h^s)` to that of
schemes étale over `U`, and a sieve on `V → T_i ×_S S/(h^s)` is covering if and only if its image is.

The integer `s` is positive, since `T_i ×_S S/(h^0)` is empty. -/
theorem immersionModH_etaleSite (i : Index (etaleRings X)) (s : ℕ+) :
    (smallEtaleBaseChange (immersionModH i s)).IsEquivalence ∧
      ∀ (V : (chartModH i s).Etale) (R : Sieve V),
        R.functorPushforward (smallEtaleBaseChange (immersionModH i s)) ∈
            (U i).smallEtaleTopology ((smallEtaleBaseChange (immersionModH i s)).obj V) ↔
          R ∈ (chartModH i s).smallEtaleTopology V := by
  have : Surjective (immersionModH i s) := ⟨immersionModH_surjective i s⟩
  exact ⟨Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion _
    (immersionModH_surjective i s), fun _ R => functorPushforward_mem_smallEtaleTopology_iff _ R⟩

/-! ### Étale base change on `T_i` -/

section BaseChange

variable {i : Index (etaleRings X)} {W : Scheme.{0}}

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. For `f : W → T_i` the fibre product `W ×_S S/(h^s)`. It is the
base change of `T_i ×_S S/(h^s)` along `f` (`etaleModHMap_isPullback`). -/
@[expose] def etaleModH (f : W ⟶ T i) (s : ℕ+) : Scheme.{0} :=
  pullback (f ≫ toSpecS i) (specModHIncl s)

/-- The closed immersion `W ×_S S/(h^s) ↪ W`. -/
@[expose] def etaleModHIncl (f : W ⟶ T i) (s : ℕ+) : etaleModH f s ⟶ W :=
  pullback.fst (f ≫ toSpecS i) (specModHIncl s)

instance instIsClosedImmersionEtaleModHIncl (f : W ⟶ T i) (s : ℕ+) :
    IsClosedImmersion (etaleModHIncl f s) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst (f ≫ toSpecS i) (specModHIncl s)))

/-- The map `W ×_S S/(h^s) → T_i ×_S S/(h^s)` induced by `f : W → T_i`. -/
@[expose] def etaleModHMap (f : W ⟶ T i) (s : ℕ+) : etaleModH f s ⟶ chartModH i s :=
  pullback.lift (etaleModHIncl f s ≫ f) (pullback.snd (f ≫ toSpecS i) (specModHIncl s))
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The map `W ×_S S/(h^s) → T_i ×_S S/(h^s)` lies over `f`. -/
theorem etaleModHMap_incl (f : W ⟶ T i) (s : ℕ+) :
    etaleModHMap f s ≫ chartModHIncl i s = etaleModHIncl f s ≫ f :=
  pullback.lift_fst _ _ _

/-- `W ×_S S/(h^s)` is the base change of `T_i ×_S S/(h^s)` along `f : W → T_i`. -/
theorem etaleModHMap_isPullback (f : W ⟶ T i) (s : ℕ+) :
    IsPullback (etaleModHMap f s) (etaleModHIncl f s) (chartModHIncl i s) f := by
  have h0 : etaleModHMap f s ≫ pullback.snd (toSpecS i) (specModHIncl s) =
      pullback.snd (f ≫ toSpecS i) (specModHIncl s) := pullback.lift_snd _ _ _
  have h1 : IsPullback (etaleModHMap f s ≫ pullback.snd (toSpecS i) (specModHIncl s))
      (etaleModHIncl f s) (specModHIncl s) (f ≫ toSpecS i) :=
    h0 ▸ (IsPullback.of_hasPullback (f ≫ toSpecS i) (specModHIncl s)).flip
  exact IsPullback.of_right h1 (etaleModHMap_incl f s)
    (IsPullback.of_hasPullback (toSpecS i) (specModHIncl s)).flip

/-- The composites of `U ×_{T_i} W → W` and `U ×_{T_i} W → U → Spec(S/(h^s))` with the maps to `Spec(S)`
agree. -/
theorem residueModH_w (f : W ⟶ T i) (s : ℕ+) :
    pullback.snd (immersion i) f ≫ f ≫ toSpecS i =
      (pullback.fst (immersion i) f ≫ toX i ≫ specZIsTerminal.from X.obj ≫ pointOneModH s) ≫
        specModHIncl s := by
  rw [← Category.assoc, ← pullback.condition, Category.assoc, immersion_toSpecS i s]
  simp only [Category.assoc]

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The map `U ×_{T_i} W → W ×_S S/(h^s)` obtained from
`U → T_i ×_S S/(h^s)` by base change along `f : W → T_i` (`residueModH_isPullback`). It is the only map
lying over `U ×_{T_i} W → W`. -/
@[expose] def residueModH (f : W ⟶ T i) (s : ℕ+) : pullback (immersion i) f ⟶ etaleModH f s :=
  pullback.lift (pullback.snd (immersion i) f)
    (pullback.fst (immersion i) f ≫ toX i ≫ specZIsTerminal.from X.obj ≫ pointOneModH s)
    (residueModH_w f s)

/-- The map `U ×_{T_i} W → W ×_S S/(h^s)` lies over the closed immersion `U ×_{T_i} W ↪ W`. -/
theorem residueModH_incl (f : W ⟶ T i) (s : ℕ+) :
    residueModH f s ≫ etaleModHIncl f s = pullback.snd (immersion i) f :=
  pullback.lift_fst _ _ _

/-- Paper: Complete Lemma I.3.2.1.1, p. 83, clause `c3`. "After étale base change on `T_i`": the map
`U ×_{T_i} W → W ×_S S/(h^s)` is the base change of the closed immersion `U → T_i ×_S S/(h^s)` along
`W ×_S S/(h^s) → T_i ×_S S/(h^s)`. -/
theorem residueModH_isPullback (f : W ⟶ T i) (s : ℕ+) :
    IsPullback (residueModH f s) (pullback.fst (immersion i) f) (etaleModHMap f s)
      (immersionModH i s) := by
  have h1 : IsPullback (residueModH f s ≫ etaleModHIncl f s) (pullback.fst (immersion i) f) f
      (immersionModH i s ≫ chartModHIncl i s) := by
    rw [residueModH_incl, immersionModH_incl]
    exact (IsPullback.of_hasPullback (immersion i) f).flip
  refine IsPullback.of_right h1 ((cancel_mono (chartModHIncl i s)).mp ?_)
    (etaleModHMap_isPullback f s).flip
  rw [Category.assoc, Category.assoc, etaleModHMap_incl, immersionModH_incl, ← Category.assoc,
    residueModH_incl, pullback.condition]

/-- The map `U ×_{T_i} W → W ×_S S/(h^s)` is a closed immersion. -/
instance instIsClosedImmersionResidueModH (f : W ⟶ T i) (s : ℕ+) :
    IsClosedImmersion (residueModH f s) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (residueModH_isPullback f s).flip
    (instIsClosedImmersionImmersionModH i s)

/-- The map `U ×_{T_i} W → W ×_S S/(h^s)` is surjective on points. -/
theorem residueModH_surjective (f : W ⟶ T i) (s : ℕ+) : Function.Surjective (residueModH f s) :=
  (MorphismProperty.of_isPullback (P := @Surjective) (residueModH_isPullback f s).flip
    ⟨immersionModH_surjective i s⟩).surj

end BaseChange

/-- Paper: Complete Lemma I.3.2.1.1, p. 83, clause `c3`. "The same holds after étale base change on
`T_i`": for every scheme `W` étale over `T_i`, the closed immersion `U ×_{T_i} W → W ×_S S/(h^s)`, which is
the base change of `U → T_i ×_S S/(h^s)` (`residueModH_isPullback`), induces an equivalence on small
étale sites. Base change along it is an equivalence from the category of schemes étale over
`W ×_S S/(h^s)` to that of schemes étale over `U ×_{T_i} W`, and a sieve is covering if and only if its
image is. For `W = T_i` this is `immersionModH_etaleSite`. -/
theorem residueModH_etaleSite (i : Index (etaleRings X)) (s : ℕ+) (W : (T i).Etale) :
    (smallEtaleBaseChange (residueModH W.hom s)).IsEquivalence ∧
      ∀ (V : (etaleModH W.hom s).Etale) (R : Sieve V),
        R.functorPushforward (smallEtaleBaseChange (residueModH W.hom s)) ∈
            (pullback (immersion i) W.hom).smallEtaleTopology
              ((smallEtaleBaseChange (residueModH W.hom s)).obj V) ↔
          R ∈ (etaleModH W.hom s).smallEtaleTopology V := by
  have : Surjective (residueModH W.hom s) := ⟨residueModH_surjective W.hom s⟩
  exact ⟨Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion _
    (residueModH_surjective W.hom s), fun _ R => functorPushforward_mem_smallEtaleTopology_iff _ R⟩

/-- Paper: Complete Lemma I.3.2.1.1, p. 83, clause `c3`, for the objects `W → T_i` of the `q`-crystalline
site: the closed immersion `U_W → W ×_S S/(h^s)`, with `U_W = U ×_{T_i} W` as in Definition I.2.1.1.1,
induces an equivalence on small étale sites. -/
theorem CrisQ.residueModH_etaleSite (W : CrisQ X) (s : ℕ+) :
    let j : W.residue ⟶ etaleModH W.toT s := residueModH W.toT s
    j ≫ etaleModHIncl W.toT s = W.residueIncl ∧ (smallEtaleBaseChange j).IsEquivalence ∧
      ∀ (V : (etaleModH W.toT s).Etale) (R : Sieve V),
        R.functorPushforward (smallEtaleBaseChange j) ∈
            W.residue.smallEtaleTopology ((smallEtaleBaseChange j).obj V) ↔
          R ∈ (etaleModH W.toT s).smallEtaleTopology V :=
  ⟨residueModH_incl W.toT s,
    CrystallineSite.residueModH_etaleSite W.idx s (Scheme.Etale.mk W.toT)⟩

/-! ### Witnesses -/

section Witnesses

/-- For `r ≥ 6` the open subset `h ≠ 0` of `T_i` contains a point, with `q` a primitive sixth root of
unity. -/
private theorem sw327_36_exists_point (i : Index (etaleRings X)) (hr : 6 ≤ i.chart.r.val) :
    ∃ p : PrimeSpectrum i.ring, i.scalarS h ∉ p.asIdeal := by
  have hζ := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  obtain ⟨g, hg, -⟩ := i.exists_point hr hζ 0
  refine ⟨⟨RingHom.ker g, RingHom.ker_isPrime g⟩, fun hh => ?_⟩
  have h1 : g (i.scalarS h) = 0 := hh
  rw [hg, h, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at h1
  exact hζ.ne_one (by norm_num) h1

/-- The scalar `h` vanishes on `U ↪ T_i`. -/
private theorem sw327_36_h_mem (i : Index (etaleRings X)) (u : U i) :
    i.scalarS h ∈ (show PrimeSpectrum i.ring from immersion i u).asIdeal := by
  let y : PrimeSpectrum ((etaleRings X).obj i.chart.label.chart).obj := u
  change i.augmentation (i.scalarS h) ∈ y.asIdeal
  rw [i.augmentation_scalarS, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, Int.cast_zero]
  exact y.asIdeal.zero_mem

/-- Paper: Complete §I.2.1.1, p. 54 ("the ideal of the closed immersion need not even be a nil ideal. In
particular a nonempty open of `T^a_{U,V,r}` may have empty inverse image in `U`"). The reduction modulo
`h^s` cannot be omitted in Lemma I.3.2.1.1: for every index `i` with `r ≥ 6`, base change along
`U ↪ T_i` itself is not an equivalence on small étale sites, since the nonempty open subset `h ≠ 0` of
`T_i` has empty inverse image in `U`. -/
theorem immersion_not_isEquivalence (i : Index (etaleRings X)) (hr : 6 ≤ i.chart.r.val) :
    ¬ (smallEtaleBaseChange (immersion i)).IsEquivalence := by
  intro hF
  obtain ⟨p, hp⟩ := sw327_36_exists_point i hr
  let O : (T i).Opens := PrimeSpectrum.basicOpen (i.scalarS h)
  let A : (T i).Etale := Scheme.Etale.mk O.ι
  let E : (T i).Etale := Scheme.Etale.mk (Scheme.emptyTo (T i))
  let g : E ⟶ A := MorphismProperty.Over.homMk (Scheme.emptyTo O.toScheme)
    (Scheme.empty_ext _ _) trivial
  let F := smallEtaleBaseChange (immersion i)
  have h1 : IsEmpty (F.obj A).left := by
    refine ⟨fun z => ?_⟩
    have hz : O.ι (pullback.fst O.ι (immersion i) z) =
        immersion i (pullback.snd O.ι (immersion i) z) :=
      congrArg (fun k : pullback O.ι (immersion i) ⟶ T i => k z) pullback.condition
    have hm : O.ι (pullback.fst O.ι (immersion i) z) ∈ O := (pullback.fst O.ι (immersion i) z).2
    rw [hz] at hm
    exact hm (sw327_36_h_mem i _)
  have h2 : IsIso (F.map g).left := isIso_of_isEmpty _
  have h3 : IsIso (F.map g) := by
    have : IsIso ((Scheme.Etale.forget _ ⋙ Over.forget _).map (F.map g)) := h2
    exact isIso_of_reflects_iso (F.map g) (Scheme.Etale.forget _ ⋙ Over.forget _)
  have h4 : IsIso g := isIso_of_reflects_iso g F
  have h5 : IsIso g.left :=
    inferInstanceAs (IsIso ((Scheme.Etale.forget _ ⋙ Over.forget _).map g))
  exact (inferInstance : IsEmpty (∅ : Scheme.{0})).false ((inv g.left) (⟨p, hp⟩ : O))


/-- The ideal `G_r = d_r F^r` is contained in `F^r`, the kernel of the map to `ℚ ⊗ P/(h, J)^r`. -/
private theorem sw327_36_G_le_ker_tau {P R : Type} [CommRing P] [Algebra S P] [CommRing R]
    [Algebra S R] {V : Presentation P R} {A : CommAlgCat.{0} P} (Y : OrderRing V A) (r : ℕ+) {b : A}
    (hb : b ∈ Y.G r.val) : Y.tau r b = 0 := by
  obtain ⟨_ | n, hn⟩ := r
  · exact (Nat.lt_irrefl 0 hn).elim
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hb
    have hy' : Y.tau ⟨n + 1, hn⟩ y = 0 := hy
    rw [smul_eq_mul, map_mul, hy', mul_zero]

/-- For `r ≥ 2` a ring map `φ : A_U → ℚ` extends to `B^a_{U,V,r} → ℚ[ε]` with `q ↦ 1 + ε`: the ideal
`G_r` consists of elements vanishing to order at least `2` along `(h, J)` over `ℚ`. -/
private theorem sw327_36_exists_dual (i : Index (etaleRings X)) (hr : 2 ≤ i.chart.r.val)
    (φ : ((etaleRings X).obj i.chart.label.chart).obj →+* ℚ) :
    ∃ g : i.ring →+* DualNumber ℚ, g (i.scalarS h) = DualNumber.eps := by
  let A := ((etaleRings X).obj i.chart.label.chart).obj
  let P := i.presentation
  let qε : S →ₐ[ℤ] DualNumber ℚ := Polynomial.aeval (1 + DualNumber.eps)
  let c₀ : TensorProduct ℤ S A →ₐ[ℤ] DualNumber ℚ :=
    Algebra.TensorProduct.productMap qε ((algebraMap ℚ (DualNumber ℚ)).comp φ).toIntAlgHom
  let c := c₀.toRingHom.comp P.ε.toRingHom
  have hc (x : S) : c (algebraMap S _ x) = qε x := by
    have h1 : P.ε (algebraMap S _ x) = algebraMap S (TensorProduct ℤ S A) x := P.ε.commutes x
    have h2 : c₀ (x ⊗ₜ[ℤ] (1 : A)) = qε x * ((algebraMap ℚ (DualNumber ℚ)).comp φ) 1 :=
      Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
    rw [map_one, mul_one] at h2
    exact (congrArg c₀ h1).trans h2
  have hh : qε h = DualNumber.eps := by
    rw [h, map_sub, Polynomial.aeval_X, map_one, add_sub_cancel_left]
  have ha : P.a ≤ (Ideal.span {(DualNumber.eps : DualNumber ℚ)}).comap c := by
    refine sup_le (fun x hx => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · have hx' : P.ε x = 0 := hx
      change c₀ (P.ε x) ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)}
      rw [hx', map_zero]
      exact zero_mem _
    · refine Ideal.mem_comap.mpr ?_
      rw [hc, hh]
      exact Ideal.mem_span_singleton_self _
  have har : ∀ x ∈ P.a ^ i.chart.r.val, c x = 0 := by
    intro x hx
    have h1 := Ideal.pow_le_pow_right hr ((Ideal.le_comap_pow _ _) (Ideal.pow_right_mono ha _ hx))
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.span_singleton_zero] at h1
    exact h1
  let cT : P.T i.chart.r.val →ₐ[ℤ] DualNumber ℚ :=
    Algebra.TensorProduct.productMap (algebraMap ℚ (DualNumber ℚ)).toIntAlgHom
      (Ideal.Quotient.lift _ c har).toIntAlgHom
  have hG : ∀ b ∈ P.fractional.G i.chart.r.val,
      (cT.toRingHom.comp (P.fractional.tau i.chart.r)) b = 0 := fun b hb =>
    (congrArg cT (sw327_36_G_le_ker_tau P.fractional i.chart.r hb)).trans (map_zero cT)
  refine ⟨Ideal.Quotient.lift _ _ hG, ?_⟩
  have h1 : P.fractional.tau i.chart.r (algebraMap _ _ (algebraMap S _ h)) =
      P.toT i.chart.r.val (algebraMap S _ h) := P.fractional.tau_coeff i.chart.r _
  refine (congrArg cT h1).trans ?_
  refine (Algebra.TensorProduct.productMap_right_apply _ _ _).trans ?_
  exact (hc h).trans hh

/-- Non-degeneracy for Lemma I.3.2.1.1: for `r ≥ 2` and `s ≥ 2` the closed immersion `U → T_i ×_S S/(h^s)`
is not an isomorphism, provided `A_U` has a ring map to `ℚ`. On `U` the parameter `h` is zero, while
`T_i ×_S S/(h^s)` has a point with values in `ℚ[ε]` at which `h = ε`. -/
theorem immersionModH_not_isIso (i : Index (etaleRings X)) (s : ℕ+) (hr : 2 ≤ i.chart.r.val)
    (hs : 2 ≤ s.val) (φ : ((etaleRings X).obj i.chart.label.chart).obj →+* ℚ) :
    ¬ IsIso (immersionModH i s) := by
  intro hj
  obtain ⟨g, hg⟩ := sw327_36_exists_dual i hr φ
  have hgs : ∀ x ∈ Ideal.span {h ^ s.val}, (g.comp i.scalarS) x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, RingHom.comp_apply, hg, ← Nat.sub_add_cancel hs, pow_add, sq,
      DualNumber.eps_mul_eps, mul_zero, zero_mul]
  have hl : CommRingCat.ofHom i.scalarS ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {h ^ s.val})) ≫
        CommRingCat.ofHom (Ideal.Quotient.lift _ _ hgs) :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  let m : Spec (CommRingCat.of (DualNumber ℚ)) ⟶ chartModH i s :=
    pullback.lift (Spec.map (CommRingCat.ofHom g))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ _ hgs)))
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map hl).trans (Spec.map_comp _ _)))
  have hm : m ≫ chartModHIncl i s = Spec.map (CommRingCat.ofHom g) := pullback.lift_fst _ _ _
  let k : Spec (CommRingCat.of (DualNumber ℚ)) ⟶ Spec (CommRingCat.of ℤ) :=
    (m ≫ inv (immersionModH i s)) ≫ toX i ≫ specZIsTerminal.from X.obj
  have h1 : Spec.map (CommRingCat.ofHom (g.comp i.scalarS)) =
      Spec.map (CommRingCat.ofHom ((Spec.preimage k).hom.comp (Polynomial.evalRingHom (1 : ℤ)))) := by
    have h2 : Spec.map (CommRingCat.ofHom (g.comp i.scalarS)) =
        (m ≫ inv (immersionModH i s)) ≫ immersion i ≫ toSpecS i := by
      have h0 : (m ≫ inv (immersionModH i s)) ≫ immersion i = m ≫ chartModHIncl i s := by
        rw [← immersionModH_incl i s, Category.assoc, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, h0, hm]
      exact Spec.map_comp (CommRingCat.ofHom i.scalarS) (CommRingCat.ofHom g)
    have h3 : k ≫ pointOneModH s ≫ specModHIncl s =
        Spec.map (CommRingCat.ofHom ((Spec.preimage k).hom.comp (Polynomial.evalRingHom (1 : ℤ)))) := by
      refine Eq.trans ?_ (Spec.map_comp (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ)))
        (Spec.preimage k)).symm
      rw [Spec.map_preimage]
      exact congrArg (k ≫ ·) (Spec.map_comp _ _).symm
    rw [h2, ← h3, immersion_toSpecS i s]
    simp only [k, Category.assoc]
  have h4 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)) h
  have h5 : g (i.scalarS h) = (Spec.preimage k).hom (Polynomial.eval 1 h) := h4
  rw [hg, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero] at h5
  have h6 : (1 : ℚ) = 0 := congrArg TrivSqZeroExt.snd h5
  exact one_ne_zero h6

/-- Non-vacuity for Lemma I.3.2.1.1 at `X = Spec(ℤ)`: in every degree `a` and for all `r, s ≥ 2` there is an
index `i = (U, V, a, r)` with `U` nonempty for which `U → T_i ×_S S/(h^s)` is a closed immersion, is not an
isomorphism, and induces an equivalence of the small étale categories. -/
theorem specZ_witness (a : SimplexCategory) (r s : ℕ+) (hr : 2 ≤ r.val) (hs : 2 ≤ s.val) :
    ∃ i : Index (etaleRings specZ), i.a = a ∧ i.chart.r = r ∧ Nonempty (U i) ∧
      IsClosedImmersion (immersionModH i s) ∧ ¬ IsIso (immersionModH i s) ∧
      (smallEtaleBaseChange (immersionModH i s)).IsEquivalence := by
  obtain ⟨W, ⟨e⟩, -, ha, hr', -⟩ := specZ_object a r
  let φ : ((etaleRings specZ).obj W.idx.chart.label.chart).obj →+* ℤ := e.inv.left.unop.hom
  let x : PrimeSpectrum ((etaleRings specZ).obj W.idx.chart.label.chart).obj :=
    PrimeSpectrum.comap φ ⊥
  exact ⟨W.idx, ha, hr', ⟨x⟩, inferInstance,
    immersionModH_not_isIso W.idx s (hr' ▸ hr) hs ((Int.castRingHom ℚ).comp φ),
    (immersionModH_etaleSite W.idx s).1⟩

end Witnesses
end Masullo.Complete.CrystallineSite
