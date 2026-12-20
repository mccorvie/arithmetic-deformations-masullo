module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Completions
import Masullo.PartIII.Chapter4.LubinTateCrystals.Operators_Imports

/-! Complete, Part III, Chapter 4, the second half of §III.4.3.3 and §III.4.3.4 (PDF pp. 330–332;
TeX lines 29686–29925).

* `series_expansion`, `series_converges`, `series_coefficient_continuous`: Proposition III.4.3.3.2.
* `Decays`, `IsQuasiNilpotent`: Definition III.4.3.4.1.
* `OperatorSystem`, `crystals_equiv_operators`: Theorem III.4.3.4.2. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-! ### Convergence and Proposition III.4.3.3.2 -/

section Convergence

/-- Paper: Complete §III.4.3.3, p. 330. Convergence of a series in an inverse limit of discrete
modules: at each order `r` all but finitely many terms vanish, and `y r` is the finite sum of
the others. -/
@[expose] def HasTowerSum {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)] {J : Type} (x : J → ∀ r, V r)
    (y : ∀ r, V r) : Prop :=
  ∀ r, ∃ s : Finset J, (∀ j, j ∉ s → x j r = 0) ∧ y r = ∑ j ∈ s, x j r

variable {P : Presentation X} {N : VertexModules M X}

/-- Paper: Complete Proposition III.4.3.3.2, p. 330. The condition that for every `r ≥ 1` the
coefficients `m_ν` belong to `b_r N` for all sufficiently large degrees. -/
@[expose] def Decays {J : Type} (deg : J → ℕ) (m : J → completedModule P N) : Prop :=
  ∀ r : ℕ+, ∃ l, ∀ ν, l ≤ deg ν → ∃ n : completedModule P N, m ν = factorialSeries M r • n

variable (P) (W : DividedBasis M)

/-- Paper: Complete §III.4.3.3, (III.4.3.3.1), p. 329. The image in `A_r^a` of the product
`W_ν(𝐗_j, 𝐗_k)`. -/
@[expose] def edgeElement (a : ℕ) (j k : Fin (a + 1)) (ν : P.U → ℕ) (r : ℕ+) :
    ringAt M (P.index r) a :=
  P.toRing M a r (edgeMonomial P.coord W a j k ν)

/-- Paper: Complete Proposition III.4.3.3.2, p. 330. The product of the `W_{ν_l}` on the
successive edges `(l, l + 1)`. For `a = 1` it is `W_ν(𝐗, 𝐘)`. -/
@[expose] def successiveElement (a : ℕ) (ν : Fin a → P.U → ℕ) (r : ℕ+) : ringAt M (P.index r) a :=
  ∏ l, edgeElement P W a l.castSucc l.succ (ν l) r

variable {P}

/-- Paper: Complete Proposition III.4.3.3.2, (III.4.3.3.5), p. 330. The terms `W_ν m_ν` of the
series, with coefficients taken at the first vertex. -/
@[expose] def seriesTerm (a : ℕ) (m : (Fin a → P.U → ℕ) → completedModule P N)
    (ν : Fin a → P.U → ℕ) (r : ℕ+) : VertexPullback N (P.index r) a 0 :=
  VertexPullback.tmul 0 (successiveElement P W a ν r) ((m ν).val r)

/-- Paper: Complete Proposition III.4.3.3.2, p. 330. The sum of the degrees on the edges. -/
@[expose] def successiveDegree (a : ℕ) (ν : Fin a → P.U → ℕ) : ℕ := ∑ l, totalDegree (ν l)

section SeriesHelpers

/-- A single coordinate of high order puts the whole product in the order ideal. -/
private theorem sw339_42_kill (a : ℕ) (ν : Fin a → P.U → ℕ) (r : ℕ+)
    (i : Fin a) (x : P.U) (hx : W.W (ν i x) ∈ orderIdeal M (lineIdeal H) lineIdeal_mem_h r) :
    algebraMap S (ringAt M (P.index r) a) (factorialSeries M r) * successiveElement P W a ν r = 0 := by
  rw [successiveElement]
  simp only [edgeElement, ← map_prod, ← Taylor.toRing_alg M P a r, ← map_mul]
  apply RingHom.mem_ker.mp
  rw [(P.toRing_surjective_ker M a r).2, hFactorialFiltration]
  refine Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
    (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_)
  rw [edgeMonomial_def]
  refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) ?_
  exact Taylor.envelopeMap_order_le M _ lineIdeal_mem_h (vertexIdeal_mem_h P.coord a)
    (lineIdeal_map_le P.coord a _ _ x) r hx

private theorem sw339_42_tmul_zero {A B T : Type} [CommRing A] [CommRing B]
    [AddCommGroup T] [Module A T] (p : A →+* B) (m : T) :
    VertexTensor.tmul p (0 : B) m = 0 := by
  have h := VertexTensor.add_tmul p (0 : B) 0 m
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private theorem sw339_42_kill_tmul (a : ℕ) (ν : Fin a → P.U → ℕ) (r : ℕ+)
    (i : Fin a) (x : P.U) (hx : W.W (ν i x) ∈ orderIdeal M (lineIdeal H) lineIdeal_mem_h r)
    (y : Value N (P.index r)) :
    VertexPullback.tmul 0 (successiveElement P W a ν r) (factorialSeries M r • y) = 0 := by
  rw [scalar_smul_value]
  have he : (vertexMap M (P.index r) a 0).toRingHom
      (algebraMap S (ringAt M (P.index r) 0) (factorialSeries M r)) =
      algebraMap S (ringAt M (P.index r) a) (factorialSeries M r) :=
    (vertexMap M (P.index r) a 0).commutes _
  refine (VertexTensor.tmul_smul (vertexMap M (P.index r) a 0).toRingHom
    (algebraMap S (ringAt M (P.index r) 0) (factorialSeries M r)) (successiveElement P W a ν r) y).trans ?_
  rw [he, smul_eq_mul, sw339_42_kill W a ν r i x hx]
  exact sw339_42_tmul_zero _ y

private theorem sw339_42_finite (a : ℕ) (m : (Fin a → P.U → ℕ) → completedModule P N)
    (hm : Decays (successiveDegree a) m) (r : ℕ+) :
    Function.HasFiniteSupport (fun ν ↦ seriesTerm W a m ν r) := by
  classical
  obtain ⟨l, hl⟩ := hm r
  obtain ⟨n, hn⟩ := W.order r
  refine (Set.Finite.pi (fun _ : Fin a ↦ Set.Finite.pi
    (fun _ : P.U ↦ Set.finite_Iio (max l n)))).subset ?_
  intro ν hν i _ x _
  by_contra h
  have hx : max l n ≤ ν i x := not_lt.mp h
  have hd : ν i x ≤ totalDegree (ν i) :=
    Finset.single_le_sum (f := ν i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
  have ht : totalDegree (ν i) ≤ successiveDegree a ν :=
    Finset.single_le_sum (f := fun j ↦ totalDegree (ν j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  obtain ⟨y, hy⟩ := hl ν ((le_max_left _ _).trans (hx.trans (hd.trans ht)))
  have hne : seriesTerm W a m ν r ≠ 0 := hν
  apply hne
  rw [seriesTerm, hy, Submodule.coe_smul, Pi.smul_apply]
  exact sw339_42_kill_tmul W a ν r i x (hn _ ((le_max_right _ _).trans hx)) (y.val r)

private theorem sw339_42_term_change (a : ℕ) (m : (Fin a → P.U → ℕ) → completedModule P N)
    (ν : Fin a → P.U → ℕ) {s r : ℕ+} (h : s ≤ r) :
    VertexPullback.change N (P.idHom.atLevel h) a (seriesTerm W a m ν r) =
      seriesTerm W a m ν s := by
  rw [seriesTerm, seriesTerm, VertexPullback.change_tmul, (m ν).property h]
  simp only [successiveElement, map_prod, edgeElement, Presentation.toRing_compatible]

end SeriesHelpers

/-- Paper: Complete Proposition III.4.3.3.2, p. 330. Conversely every family with the decay
condition gives a section. -/
theorem series_converges (_hN : IsProjectiveCartesian M X N) (a : ℕ)
    (m : (Fin a → P.U → ℕ) → completedModule P N) (_hm : Decays (successiveDegree a) m) :
    ∃! z : completedPullback P N a, HasTowerSum (seriesTerm W a m) z.val := by
  classical
  have hf := sw339_42_finite W a m _hm
  let y := fun r ↦ ∑ᶠ ν, seriesTerm W a m ν r
  have hy : y ∈ completedPullback P N a := by
    intro s r h
    dsimp only [y]
    rw [map_finsum _ (hf r)]
    exact congrArg finsum (funext fun ν ↦ sw339_42_term_change W a m ν h)
  refine ⟨⟨y, hy⟩, fun r ↦ ?_, fun z hz ↦ Subtype.ext (funext fun r ↦ ?_)⟩
  · have hs : (Function.support fun ν ↦ seriesTerm W a m ν r).Finite := hf r
    exact ⟨hs.toFinset, fun ν h ↦ Classical.byContradiction fun hν ↦ h (hs.mem_toFinset.mpr hν),
      finsum_eq_sum_of_support_subset _ (fun _ h ↦ hs.mem_toFinset.mpr h)⟩
  · obtain ⟨s, hs, hz'⟩ := hz r
    exact hz'.trans (finsum_eq_sum_of_support_subset (fun ν ↦ seriesTerm W a m ν r)
      (s := s) (fun ν h ↦ Classical.byContradiction fun hν ↦ h (hs ν hν))).symm

/-- Paper: Complete Proposition III.4.3.3.2, (III.4.3.3.6), p. 330. The identity
`N / b_r N ≃ N_r / b_r N_r`: the projection `N → N_r` is surjective, and an element of `N` is
divisible by `b_r` when its image in `N_r` is. -/
theorem completedModule_mod_factorial (_hN : IsProjectiveCartesian M X N) (r : ℕ+) :
    (∀ y : Value N (P.index r), ∃ m : completedModule P N, m.val r = y) ∧
      ∀ m : completedModule P N, (∃ y : Value N (P.index r), m.val r = factorialSeries M r • y) ↔
        ∃ n : completedModule P N, m = factorialSeries M r • n := by
  refine ⟨Taylor.extend _hN r, fun m ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    exact Taylor.lift_multiple _hN r m y hy
  · rintro ⟨n, rfl⟩
    exact ⟨n.val r, rfl⟩

section CoefficientHelpers

variable (P : Presentation X) (W : DividedBasis M)

private theorem sw339_42_monomial_map (a : ℕ) (s : ℕ+) (μ : Fin a → P.U → ℕ) :
    P.toRing M a s (Taylor.monomial P W a μ) = successiveElement P W a μ s := by
  rw [Taylor.monomial, map_prod]
  rfl

private theorem sw339_42_read (N : VertexModules M X) (a : ℕ) (ν : Fin a → P.U → ℕ)
    (r : ℕ+) : ∃ s : ℕ+, r ≤ s ∧ ∃ g : VertexPullback N (P.index s) a 0 →+ Value N (P.index r),
      ∀ (m : (Fin a → P.U → ℕ) → completedModule P N) μ,
        g (seriesTerm W a m μ s) = if μ = ν then (m μ).val r else 0 := by
  obtain ⟨s, hs, g, hg⟩ := Taylor.read P W N a ν r
  refine ⟨s, hs, g, ?_⟩
  simpa only [seriesTerm, sw339_42_monomial_map] using hg

private theorem sw339_42_read_sum {T : Type} [AddCommGroup T] {J : Type} [DecidableEq J]
    {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)] {x : J → ∀ r, V r} {y : ∀ r, V r}
    {s : ℕ+} (g : V s →+ T) (ν : J) (m : J → T)
    (hg : ∀ μ, g (x μ s) = if μ = ν then m μ else 0)
    (h : HasTowerSum x y) : g (y s) = m ν := by
  obtain ⟨t, ht, hy⟩ := h s
  rw [hy, map_sum, Finset.sum_eq_single ν, hg, ite_eq_left rfl]
  · exact fun μ _ hμ ↦ (hg μ).trans (ite_eq_right hμ)
  · exact fun hν ↦ (congrArg g (ht ν hν)).trans (map_zero _)

end CoefficientHelpers

/-- Paper: Complete Proposition III.4.3.3.2, p. 330. The coefficient maps are continuous: the
coefficient of index `ν` at order `r` depends only on the section at some order `s`. Since the
expansion is additive in the section, this is stated at zero. -/
theorem series_coefficient_continuous (_hN : IsProjectiveCartesian M X N) (a : ℕ)
    (ν : Fin a → P.U → ℕ) (r : ℕ+) :
    ∃ s : ℕ+, ∀ (z : completedPullback P N a) (m : (Fin a → P.U → ℕ) → completedModule P N),
      Decays (successiveDegree a) m → HasTowerSum (seriesTerm W a m) z.val →
        z.val s = 0 → (m ν).val r = 0 := by
  obtain ⟨s, _, g, hg⟩ := sw339_42_read P W N a ν r
  refine ⟨s, fun z m _ h hz ↦ ?_⟩
  exact (sw339_42_read_sum g ν (fun μ ↦ (m μ).val r) (hg m) h).symm.trans
    ((congrArg g hz).trans (map_zero _))

section ExpansionHelpers

variable {P : Presentation X} (W : DividedBasis M)

private def sw339_42_term (N : VertexModules M X) (a : ℕ) (r : ℕ+) (ν : Fin a → P.U → ℕ) :
    completedModule P N →+ VertexPullback N (P.index r) a 0 :=
  AddMonoidHom.mk' (fun m ↦ VertexPullback.tmul 0 (successiveElement P W a ν r) (m.val r))
    fun m n ↦ VertexTensor.tmul_add (vertexMap M (P.index r) a 0).toRingHom
      (successiveElement P W a ν r) (m.val r) (n.val r)

private def sw339_42_eval (N : VertexModules M X) (a : ℕ) (r : ℕ+) :
    ((Fin a → P.U → ℕ) →₀ completedModule P N) →+ VertexPullback N (P.index r) a 0 :=
  Finsupp.liftAddHom (sw339_42_term W N a r)

private theorem sw339_42_eval_eq (a : ℕ) (r : ℕ+) (p : (Fin a → P.U → ℕ) →₀ completedModule P N) :
    sw339_42_eval W N a r p = ∑ μ ∈ p.support, seriesTerm W a p μ r := by rfl

private theorem sw339_42_eval_surj (hN : IsProjectiveCartesian M X N) (a : ℕ) (r : ℕ+) :
    Function.Surjective (sw339_42_eval W (P := P) N a r) := by
  let L := sw339_42_eval W (P := P) N a r
  intro z
  suffices z ∈ L.range from this
  induction z using VertexTensor.inductionOn with
  | add _ _ hx hy => exact L.range.add_mem hx hy
  | tmul b y =>
    obtain ⟨x, rfl⟩ := (P.toRing_surjective_ker M a r).1 b
    let u : ringAt M (P.index r) a →+ VertexPullback N (P.index r) a 0 :=
      AddMonoidHom.mk' (fun w ↦ VertexPullback.tmul 0 w y)
        fun v w ↦ VertexTensor.add_tmul (vertexMap M (P.index r) a 0).toRingHom v w y
    let t := u.comp (P.toRing M a r).toAddMonoidHom
    refine Taylor.span W a (L.range.comap t) (fun b ν ↦ ?_) x
    obtain ⟨m, hm⟩ := (completedModule_mod_factorial (P := P) hN r).1 (P.toRing M 0 r b • y)
    refine ⟨Finsupp.single ν m, ?_⟩
    have he : L (Finsupp.single ν m) = sw339_42_term W N a r ν m :=
      Finsupp.sum_single_index (map_zero (sw339_42_term W N a r ν))
    refine he.trans ?_
    suffices VertexPullback.tmul 0 (successiveElement P W a ν r) (m.val r) =
        VertexPullback.tmul 0 (P.toRing M a r
          (Taylor.front M P a b * Taylor.monomial P W a ν)) y from this
    rw [hm, map_mul, sw339_42_monomial_map, ← Taylor.front_map]
    exact VertexTensor.tmul_smul (vertexMap M (P.index r) a 0).toRingHom _ _ _

private theorem sw339_42_approx {a : ℕ} (z : completedPullback P N a)
    {s : ℕ+} {p : (Fin a → P.U → ℕ) →₀ completedModule P N}
    (hp : sw339_42_eval W N a s p = z.val s) {r : ℕ+} (h : r ≤ s) :
    sw339_42_eval W N a r p = z.val r := by
  rw [← z.property h, ← hp, sw339_42_eval_eq, sw339_42_eval_eq, map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ (sw339_42_term_change W a p μ h).symm

private theorem sw339_42_eval_read {a : ℕ} {T : Type} [AddCommGroup T] (ν : Fin a → P.U → ℕ)
    {s : ℕ+} (g : VertexPullback N (P.index s) a 0 →+ T) (q : completedModule P N →+ T)
    (hg : ∀ (m : (Fin a → P.U → ℕ) → completedModule P N) μ,
      g (seriesTerm W a m μ s) = if μ = ν then q (m μ) else 0)
    (p : (Fin a → P.U → ℕ) →₀ completedModule P N) :
    g (sw339_42_eval W N a s p) = q (p ν) := by
  rw [sw339_42_eval_eq, map_sum, Finset.sum_eq_single ν, hg, ite_eq_left rfl]
  · exact fun μ _ hμ ↦ (hg p μ).trans (ite_eq_right hμ)
  · intro hν
    rw [hg, Finsupp.notMem_support_iff.mp hν, map_zero, ite_self]

variable {W}

/-- All sufficiently high finite expansions give the same coefficient at the requested order. -/
private theorem sw339_42_stable {a : ℕ} (z : completedPullback P N a)
    (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s) (ν : Fin a → P.U → ℕ) (r : ℕ+) :
    ∃ x : Value N (P.index r), ∃ t : ℕ+, ∀ s, t ≤ s → (p s ν).val r = x := by
  obtain ⟨t, _, g, hg⟩ := sw339_42_read P W N a ν r
  let q : completedModule P N →+ Value N (P.index r) :=
    AddMonoidHom.mk' (fun m ↦ m.val r) (fun _ _ ↦ rfl)
  refine ⟨g (z.val t), t, fun s hs ↦ ?_⟩
  exact (sw339_42_eval_read W ν g q hg (p s)).symm.trans
    (congrArg g (sw339_42_approx W z (hp s) hs))

private theorem sw339_42_limit {a : ℕ} (z : completedPullback P N a)
    (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s) :
    ∃ m : (Fin a → P.U → ℕ) → completedModule P N, ∀ ν r, ∃ t : ℕ+,
      ∀ s, t ≤ s → (p s ν).val r = (m ν).val r := by
  choose x t ht using sw339_42_stable z p hp
  refine ⟨fun ν ↦ ⟨x ν, fun r s h ↦ ?_⟩, fun ν r ↦ ⟨t ν r, ht ν r⟩⟩
  let u := max (t ν r) (t ν s)
  rw [← ht ν r u (le_max_left _ _), ← ht ν s u (le_max_right _ _)]
  exact (p u ν).property h

/-- At level `r` any two expansions agree coefficientwise modulo `b_r`, even at low degrees. -/
private theorem sw339_42_residue {a : ℕ} (z : completedPullback P N a)
    (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s)
    (ν : Fin a → P.U → ℕ) {r s : ℕ+} (h : r ≤ s) :
    ∃ y : Value N (P.index r), (p s ν).val r - (p r ν).val r = factorialSeries M r • y := by
  let b := factorialSeries M r
  let d : Value N (P.index r) →+ Value N (P.index r) :=
    AddMonoidHom.mk' (fun x ↦ b • x) (smul_add b)
  let q := QuotientAddGroup.mk' d.range
  have hq : ∀ x, q x = 0 ↔ x ∈ d.range := fun x ↦ QuotientAddGroup.eq_zero_iff x
  obtain ⟨g, hg⟩ := Taylor.residue P W a ν r q (fun y ↦ (hq _).mpr ⟨y, rfl⟩)
  simp only [sw339_42_monomial_map] at hg
  let u := q.comp (AddMonoidHom.mk' (fun m : completedModule P N ↦ m.val r) (fun _ _ ↦ rfl))
  have he (t : ℕ+) (ht : r ≤ t) : q ((p t ν).val r) = g (z.val r) :=
    (sw339_42_eval_read W ν g u hg (p t)).symm.trans
      (congrArg g (sw339_42_approx W z (hp t) ht))
  obtain ⟨y, hy⟩ := (hq ((p s ν).val r - (p r ν).val r)).mp
    (by rw [map_sub, he s h, he r le_rfl, sub_self])
  exact ⟨y, hy.symm⟩

private theorem sw339_42_decay (hN : IsProjectiveCartesian M X N) {a : ℕ}
    (z : completedPullback P N a) (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s)
    (m : (Fin a → P.U → ℕ) → completedModule P N)
    (hm : ∀ ν r, ∃ t : ℕ+, ∀ s, t ≤ s → (p s ν).val r = (m ν).val r) :
    Decays (successiveDegree a) m := by
  intro r
  obtain ⟨l, hl⟩ := (((p r).support.finite_toSet).image (successiveDegree a)).bddAbove
  refine ⟨l + 1, fun ν hν ↦ ?_⟩
  have hzero : p r ν = 0 := Finsupp.notMem_support_iff.mp fun hx ↦
    (Nat.not_le_of_lt hν) (hl ⟨ν, hx, rfl⟩)
  obtain ⟨t, ht⟩ := hm ν r
  obtain ⟨y, hy⟩ := sw339_42_residue z p hp ν (le_max_left r t)
  rw [ht _ (le_max_right _ _), hzero, Submodule.coe_zero, Pi.zero_apply, sub_zero] at hy
  exact ((completedModule_mod_factorial hN r).2 (m ν)).mp ⟨y, hy⟩

private theorem sw339_42_high {a : ℕ} (z : completedPullback P N a)
    (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s)
    (ν : Fin a → P.U → ℕ) {r s : ℕ+} (h : r ≤ s) (i : Fin a) (x : P.U)
    (hx : W.W (ν i x) ∈ orderIdeal M (lineIdeal H) lineIdeal_mem_h r) :
    seriesTerm W a (p s) ν r = seriesTerm W a (p r) ν r := by
  obtain ⟨y, hy⟩ := sw339_42_residue z p hp ν h
  let L : Value N (P.index r) →+ VertexPullback N (P.index r) a 0 :=
    AddMonoidHom.mk' (VertexPullback.tmul 0 (successiveElement P W a ν r))
      (VertexTensor.tmul_add (vertexMap M (P.index r) a 0).toRingHom _)
  suffices L ((p s ν).val r) = L ((p r ν).val r) from this
  rw [← sub_eq_zero, ← map_sub, hy]
  exact sw339_42_kill_tmul W a ν r i x hx y

/-- Choose a single order that determines all coefficients in the finite box. Outside
the box, agreement modulo `b_r` already gives equality of the terms. -/
private theorem sw339_42_realize {a : ℕ} (z : completedPullback P N a)
    (p : ℕ+ → (Fin a → P.U → ℕ) →₀ completedModule P N)
    (hp : ∀ s, sw339_42_eval W N a s (p s) = z.val s)
    (m : (Fin a → P.U → ℕ) → completedModule P N)
    (hm : ∀ ν r, ∃ t : ℕ+, ∀ s, t ≤ s → (p s ν).val r = (m ν).val r) :
    HasTowerSum (seriesTerm W a m) z.val := by
  classical
  intro r
  choose t ht using fun ν ↦ hm ν r
  obtain ⟨n, hn⟩ := W.order r
  have hf := Set.Finite.pi (fun _ : Fin a ↦ Set.Finite.pi (fun _ : P.U ↦ Set.finite_Iio n))
  obtain ⟨l, hl⟩ := (hf.image t).bddAbove
  let s := max r l
  have hrs : r ≤ s := le_max_left _ _
  have he (ν : Fin a → P.U → ℕ) : seriesTerm W a m ν r = seriesTerm W a (p s) ν r := by
    by_cases h : t ν ≤ s
    · rw [seriesTerm, seriesTerm, ht ν s h]
    obtain ⟨i, x, hx⟩ : ∃ i x, n ≤ ν i x := by
      by_contra! hlt
      exact h ((hl ⟨ν, fun i _ x _ ↦ hlt i x, rfl⟩).trans (le_max_right _ _))
    let u := max s (t ν)
    have hu := sw339_42_high z p hp ν (hrs.trans (le_max_left s (t ν))) i x (hn _ hx)
    rw [seriesTerm, ht ν u (le_max_right _ _)] at hu
    exact hu.trans (sw339_42_high z p hp ν hrs i x (hn _ hx)).symm
  refine ⟨(p s).support, fun ν hν ↦ ?_, ?_⟩
  · rw [he]
    exact (congrArg (sw339_42_term W N a r ν) (Finsupp.notMem_support_iff.mp hν)).trans
      (map_zero _)
  · rw [← sw339_42_approx W z (hp s) hrs, sw339_42_eval_eq]
    exact Finset.sum_congr rfl fun ν _ ↦ (he ν).symm

end ExpansionHelpers

/-- Paper: Complete Proposition III.4.3.3.2 (Convergence for the `h`-factorial filtration),
p. 330. Each element of `N^{(a)}` has a unique expansion `∑_ν W_ν m_ν` with `m_ν ∈ N`, where for
every `r ≥ 1` one has `m_ν ∈ b_r N` for all sufficiently large degrees. For `a = 1` this is the
expansion (III.4.3.3.5) in `N^{(1)}`. For general `a` one uses products of the `W_ν` on the
successive edges and the sum of their degrees. -/
theorem series_expansion (_hN : IsProjectiveCartesian M X N) (a : ℕ)
    (z : completedPullback P N a) :
    ∃! m : (Fin a → P.U → ℕ) → completedModule P N,
      Decays (successiveDegree a) m ∧ HasTowerSum (seriesTerm W a m) z.val := by
  choose p hp using fun r ↦ sw339_42_eval_surj W _hN a r (z.val r)
  obtain ⟨m, hm⟩ := sw339_42_limit z p hp
  have hs := sw339_42_realize z p hp m hm
  refine ⟨m, ⟨sw339_42_decay _hN z p hp m hm, hs⟩, fun m' hm' ↦ ?_⟩
  funext ν
  apply Subtype.ext
  funext r
  obtain ⟨s, _, g, hg⟩ := sw339_42_read P W N a ν r
  exact (sw339_42_read_sum g ν (fun μ ↦ (m' μ).val r) (hg m') hm'.2).symm.trans
    (sw339_42_read_sum g ν (fun μ ↦ (m μ).val r) (hg m) hs)

end Convergence

/-! ### Definition III.4.3.4.1 and the operators on functions -/

section Operators

variable (P : Presentation X) (W : DividedBasis M)

/-- The map `p_1 : A_r^0 → A_r^1` applied to an element of `Ê^0`, at each order. -/
@[expose] def secondVertex (f : completedRing M P 0) (r : ℕ+) : ringAt M (P.index r) 1 :=
  vertexMap M (P.index r) 1 1 (f.val r)

section ScalarHelpers

variable (M X)

private def sw339_42_unit : VertexModules M X :=
  PresheafOfModules.unit (vertexRings M X ⋙ forget₂ _ RingCat)

variable {X}

local notation "𝒰" => sw339_42_unit M X

/-- The sections of the unit on a vertex are its ring of functions. -/
private def sw339_42_value (i : ConnIndex X) : Value 𝒰 i ≃+ ringAt M i 0 :=
  valueEquiv 𝒰 i

private theorem sw339_42_value_smul (i : ConnIndex X) (b : ringAt M i 0) (m : Value 𝒰 i) :
    sw339_42_value M i (b • m) = b * sw339_42_value M i m :=
  valueEquiv_smul 𝒰 i b m

private theorem sw339_42_value_change {i' i : ConnIndex X} (f : i' ⟶ i) (m : Value 𝒰 i) :
    sw339_42_value M i' (Value.change 𝒰 f m) =
      ringMap M f (𝟙 ⦋0⦌) (sw339_42_value M i m) :=
  Value.change_def 𝒰 f m

private def sw339_42_scalar : completedModule P 𝒰 ≃ completedRing M P 0 where
  toFun m := ⟨fun r ↦ sw339_42_value M _ (m.val r), fun _ _ h ↦ by
    rw [← sw339_42_value_change, m.property h]⟩
  invFun z := ⟨fun r ↦ (sw339_42_value M _).symm (z.val r), fun s _ h ↦ by
    apply (sw339_42_value M (P.index s)).injective
    rw [sw339_42_value_change, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, z.property h]⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ AddEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (funext fun _ ↦ AddEquiv.apply_symm_apply _ _)

private theorem sw339_42_scalar_smul (s : S) (m : completedModule P 𝒰) :
    sw339_42_scalar M P (s • m) = s • sw339_42_scalar M P m := by
  apply Subtype.ext
  funext r
  rw [Subalgebra.coe_smul, Pi.smul_apply, Algebra.smul_def]
  exact sw339_42_value_smul M (P.index r) _ (m.val r)

private def sw339_42_insert (i : ConnIndex X) : ringAt M i 1 →+ VertexPullback 𝒰 i 1 0 :=
  AddMonoidHom.mk' (fun x ↦ VertexPullback.tmul 0 x ((sw339_42_value M i).symm 1))
    fun x y ↦ VertexTensor.add_tmul (vertexMap M i 1 0).toRingHom x y ((sw339_42_value M i).symm 1)

private def sw339_42_product (i : ConnIndex X) : ringAt M i 1 →+ Value 𝒰 i →+ ringAt M i 1 :=
  let v := vertexMap M i 1 0
  let e := sw339_42_value M i
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun m ↦ x * v (e m))
    fun m n ↦ by rw [map_add, map_add, mul_add])
    fun x y ↦ AddMonoidHom.ext fun m ↦ add_mul x y (v (e m))

private theorem sw339_42_balanced (i : ConnIndex X) (b : ringAt M i 0)
    (x : ringAt M i 1) (m : Value 𝒰 i) :
    sw339_42_product M i ((vertexMap M i 1 0).toRingHom b • x) m =
      sw339_42_product M i x (b • m) := by
  let v := vertexMap M i 1 0
  let e := sw339_42_value M i
  suffices v b * x * v (e m) = x * v (e (b • m)) from this
  rw [mul_comm (v b), mul_assoc, sw339_42_value_smul, map_mul]

private theorem sw339_42_insert_inj (i : ConnIndex X) :
    Function.Injective (sw339_42_insert M i) := by
  apply Function.LeftInverse.injective (g := VertexTensor.lift (vertexMap M i 1 0).toRingHom
    (sw339_42_product M i) (sw339_42_balanced M i))
  intro x
  refine (VertexTensor.lift_tmul (vertexMap M i 1 0).toRingHom (sw339_42_product M i)
    (sw339_42_balanced M i) x ((sw339_42_value M i).symm 1)).trans ?_
  suffices x * vertexMap M i 1 0 (sw339_42_value M i ((sw339_42_value M i).symm 1)) = x from this
  rw [AddEquiv.apply_symm_apply, map_one, mul_one]

private theorem sw339_42_insert_mul (i : ConnIndex X) (x : ringAt M i 1) (m : Value 𝒰 i) :
    sw339_42_insert M i (x * vertexMap M i 1 0 (sw339_42_value M i m)) =
      VertexPullback.tmul 0 x m := by
  have he : sw339_42_value M i m • (sw339_42_value M i).symm 1 = m := by
    apply (sw339_42_value M i).injective
    rw [sw339_42_value_smul, AddEquiv.apply_symm_apply, mul_one]
  rw [mul_comm]
  exact (VertexTensor.tmul_smul (vertexMap M i 1 0).toRingHom (sw339_42_value M i m) x
    ((sw339_42_value M i).symm 1)).symm.trans
    (congrArg (VertexPullback.tmul 0 x) he)

private theorem sw339_42_vertex_one {i' i : ConnIndex X} (f : i' ⟶ i) (b : ringAt M i 0) :
    ringMap M f (𝟙 ⦋1⦌) (vertexMap M i 1 1 b) = vertexMap M i' 1 1 (ringMap M f (𝟙 ⦋0⦌) b) := by
  refine (ringMap_comp M f (𝟙 i) _ _ b).trans (Eq.trans ?_ (ringMap_comp M (𝟙 i') f _ _ b).symm)
  rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

private def sw339_42_section (f : completedRing M P 0) : completedPullback P 𝒰 1 :=
  ⟨fun r ↦ sw339_42_insert M _ (secondVertex P f r), fun s r h ↦ by
    have he : Value.change 𝒰 (P.idHom.atLevel h) ((sw339_42_value M (P.index r)).symm 1) =
        (sw339_42_value M (P.index s)).symm 1 := by
      apply (sw339_42_value M (P.index s)).injective
      rw [sw339_42_value_change, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_one]
    exact (VertexPullback.change_tmul 𝒰 (P.idHom.atLevel h) 1 (secondVertex P f r)
      ((sw339_42_value M _).symm 1)).trans (congrArg₂ (VertexPullback.tmul 0)
        ((sw339_42_vertex_one M _ _).trans (congrArg _ (f.property h))) he)⟩

private theorem sw339_42_sum_iff {V T : ℕ+ → Type} [∀ r, AddCommGroup (V r)]
    [∀ r, AddCommGroup (T r)] {J K : Type} (e : J ≃ K)
    (u : ∀ r, T r →+ V r) (hu : ∀ r, Function.Injective (u r))
    {x : J → ∀ r, V r} {x' : K → ∀ r, T r} {y : ∀ r, V r} {y' : ∀ r, T r}
    (hx : ∀ j r, u r (x' (e j) r) = x j r) (hy : ∀ r, u r (y' r) = y r) :
    HasTowerSum x y ↔ HasTowerSum x' y' := by
  classical
  constructor
  · intro h r
    obtain ⟨s, hs, hsum⟩ := h r
    refine ⟨s.map e.toEmbedding, fun k hk ↦ ?_, hu r ?_⟩
    · have h₀ := hs (e.symm k) fun hj ↦ hk (Finset.mem_map.mpr ⟨_, hj, e.apply_symm_apply k⟩)
      rw [← hx, e.apply_symm_apply] at h₀
      exact hu r (h₀.trans (map_zero _).symm)
    · rw [hy, hsum, map_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ (hx j r).symm
  · intro h r
    obtain ⟨s, hs, hsum⟩ := h r
    refine ⟨s.map e.symm.toEmbedding, fun j hj ↦ ?_, ?_⟩
    · rw [← hx, hs (e j) (fun hk ↦ hj (Finset.mem_map.mpr ⟨_, hk, e.symm_apply_apply j⟩)),
        map_zero]
    · rw [← hy, hsum, map_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ ↦ by
        exact (congrArg (fun l ↦ u r (x' l r)) (e.apply_symm_apply k).symm).trans (hx _ _)

private theorem sw339_42_projective (X : (smoothBSchemes H).FullSubcategory) :
    IsProjectiveCartesian M X (sw339_42_unit M X) :=
  Masullo.ADIV.finiteCartesian_unit (vertexRings M X)

end ScalarHelpers

/-- Paper: Complete §III.4.3.4, (III.4.3.4.1), p. 331. The value of `f ∈ Ê^0` at the second vertex
has a unique expansion `p_1(f) = ∑_α W_α p_0(∂_α^G f)`, by Proposition III.4.3.3.2 for the structure
sheaf. The coefficients belong to `b_r Ê^0` for all sufficiently large `|α|`. -/
theorem existsUnique_scalarOperator (f : completedRing M P 0) :
    ∃! d : (P.U → ℕ) → completedRing M P 0,
      (∀ r : ℕ+, ∃ l, ∀ α, l ≤ totalDegree α →
        ∃ e : completedRing M P 0, d α = factorialSeries M r • e) ∧
      HasTowerSum (fun α r ↦ edgeElement P W 1 0 1 α r *
        vertexMap M (P.index r) 1 0 ((d α).val r)) (secondVertex P f) := by
  let e := Equiv.funUnique (Fin 1) (P.U → ℕ)
  let u := sw339_42_scalar M P
  have h := series_expansion W (sw339_42_projective M X) 1 (sw339_42_section M P f)
  refine (Equiv.existsUnique_congr (e.arrowCongr u) ?_).mp h
  intro m
  refine and_congr ?_ (sw339_42_sum_iff e (fun r ↦ sw339_42_insert M (P.index r))
    (fun r ↦ sw339_42_insert_inj M (P.index r)) ?_ (fun _ ↦ rfl))
  · refine forall_congr' fun r ↦ exists_congr fun l ↦ e.forall_congr fun ν ↦ ?_
    have he : successiveDegree (P := P) 1 ν = totalDegree (e ν) := Fin.sum_univ_one _
    rw [he, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    refine imp_congr_right fun _ ↦ u.exists_congr fun y ↦ ?_
    exact u.injective.eq_iff.symm.trans
      (iff_of_eq (congrArg (u (m ν) = ·) (sw339_42_scalar_smul M P (factorialSeries M r) y)))
  · intro ν r
    rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
      e.symm_apply_apply, seriesTerm, successiveElement, Fin.prod_univ_one]
    exact sw339_42_insert_mul M (P.index r) (edgeElement P W 1 0 1 (ν 0) r) ((m ν).val r)

/-- Paper: Complete §III.4.3.4, (III.4.3.4.1), p. 331. The operators `∂_α^G` on `Ê^0`. -/
def scalarOperator (α : P.U → ℕ) (f : completedRing M P 0) : completedRing M P 0 :=
  (existsUnique_scalarOperator P W f).exists.choose α

/-- Characterization of `∂_α^G`. -/
theorem scalarOperator_spec (f : completedRing M P 0) :
    (∀ r : ℕ+, ∃ l, ∀ α, l ≤ totalDegree α →
      ∃ e : completedRing M P 0, scalarOperator P W α f = factorialSeries M r • e) ∧
    HasTowerSum (fun α r ↦ edgeElement P W 1 0 1 α r *
      vertexMap M (P.index r) 1 0 ((scalarOperator P W α f).val r)) (secondVertex P f) :=
  (existsUnique_scalarOperator P W f).exists.choose_spec

/-- A polynomial over `S` in the variables of the presentation, as an element of `Ê^0`. -/
@[expose] def polynomialScalar : P[P.U] →+* completedRing M P 0 :=
  (toCompletedRing M P 0).comp (firstVertexPoly P.coord 0)

variable {P} {N : VertexModules M X}

/-- Paper: Complete Definition III.4.3.4.1, p. 331. The conditions on a family of operators
`∇_ν : N → N`, `ν ∈ ℕ^U`: each is continuous, and `∇_0 = 1`. The `S`-linearity is part of the
type. Continuity is for the topology given by the kernels of the projections `N → N_r`. -/
structure IsOperatorFamily
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N) : Prop where
  continuous (ν : P.U → ℕ) (r : ℕ+) :
    ∃ s : ℕ+, ∀ m : completedModule P N, m.val s = 0 → (op ν m).val r = 0
  zero : op 0 = LinearMap.id

/-- Paper: Complete Definition III.4.3.4.1, (III.4.3.4.4), p. 331. The family is `h`-factorially
quasi-nilpotent if for every `m ∈ N` and `r ≥ 1` one has `∇_ν(m) ∈ b_r N` for all sufficiently large
`|ν|`. The bound may depend on `m` and `r`. -/
@[expose] def IsQuasiNilpotent
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N) : Prop :=
  ∀ m, Decays totalDegree fun ν ↦ op ν m

section FkCEasyHelpers

private theorem fkC_finite_totalDegree_lt {ι : Type} [Fintype ι] (l : ℕ) :
    {ν : ι → ℕ | totalDegree ν < l}.Finite := by
  classical
  refine (Set.Finite.pi (fun _ : ι ↦ Set.finite_Iio l)).subset fun ν hν x _ ↦ ?_
  exact (Finset.single_le_sum (f := ν) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_lt hν

end FkCEasyHelpers

/-- Paper: Complete Definition III.4.3.4.1, p. 331. Equivalently, the image of `∇_ν(m)` in
`N_r / b_r N_r` vanishes for all but finitely many `ν`. -/
theorem isQuasiNilpotent_iff (_hN : IsProjectiveCartesian M X N)
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N) :
    IsQuasiNilpotent op ↔ ∀ (m : completedModule P N) (r : ℕ+),
      {ν | ¬ ∃ y : Value N (P.index r), (op ν m).val r = factorialSeries M r • y}.Finite := by
  constructor
  · intro h m r
    obtain ⟨l, hl⟩ := h m r
    refine (fkC_finite_totalDegree_lt l).subset fun ν hν ↦ ?_
    by_contra hlt
    obtain ⟨n, hn⟩ := hl ν (not_lt.mp hlt)
    exact hν ⟨n.val r, congrArg (fun z : completedModule P N ↦ z.val r) hn⟩
  · intro h m r
    obtain ⟨l, hl⟩ := ((h m r).image totalDegree).bddAbove
    refine ⟨l + 1, fun ν hν ↦ ?_⟩
    have hy : ∃ y : Value N (P.index r), (op ν m).val r = factorialSeries M r • y := by
      by_contra hc
      exact absurd (hl ⟨ν, hc, rfl⟩) (by omega)
    exact ((completedModule_mod_factorial _hN r).2 (op ν m)).mp hy

/-- Paper: Complete Theorem III.4.3.4.2, (III.4.3.4.8), p. 332. The term `W_ν ⊗ m` of a Taylor
series, at each order. -/
@[expose] def taylorTerm (ν : P.U → ℕ) (m : completedModule P N) (r : ℕ+) :
    VertexPullback N (P.index r) 1 0 :=
  VertexPullback.tmul 0 (edgeElement P W 1 0 1 ν r) (m.val r)

end Operators

/-! ### Theorem III.4.3.4.2 -/

section OperatorSystems

variable (X) (W : DividedBasis M)

/-- Paper: Complete Theorem III.4.3.4.2, (i)–(iii), p. 331. A system of finite projective
`A_r^0`-modules with transitive base changes, and on each limit `N = lim_r N_r` an `h`-factorially
quasi-nilpotent family of operators with the Leibniz rule (III.4.3.4.5), the integrability
condition (III.4.3.4.6) and the rule (III.4.3.4.7) for a change of presentation. -/
structure OperatorSystem where
  N : VertexModules M X
  projective : IsProjectiveCartesian M X N
  op (P : Presentation X) : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N
  family (P) : IsOperatorFamily (op P)
  quasiNilpotent (P) : IsQuasiNilpotent (op P)
  leibniz (P : Presentation X) (γ : P.U → ℕ) (f : completedRing M P 0) (m : completedModule P N) :
    HasTowerSum (fun q : (P.U → ℕ) × (P.U → ℕ) ↦
      (polynomialScalar (M := M) P (productCoeff P.coord W q.1 q.2 γ) •
        scalarOperator P W q.1 f • op P q.2 m).val) (op P γ (f • m)).val
  integrable (P : Presentation X) (α β : P.U → ℕ) (m : completedModule P N) :
    HasTowerSum (fun ν : P.U → ℕ ↦
      (polynomialScalar (M := M) P (additionCoeff P.coord W ν α β) • op P ν m).val) (op P α (op P β m)).val
  /-- On the left the variables of `W_ν(𝐗, 𝐘)` are replaced by their images. Two indices can give
  the same variable after substitution. -/
  change {P Q : Presentation X} (f : Presentation.Hom Q P) (m : completedModule P N) :
    ∃ z : completedPullback Q N 1,
      HasTowerSum (fun (ν : P.U → ℕ) r ↦ VertexPullback.tmul 0
        (ringMap M (f.atLevel (le_refl r)) (𝟙 ⦋1⦌) (edgeElement P W 1 0 1 ν r))
        ((completedChange N f (op P ν m)).val r)) z.val ∧
      HasTowerSum (fun ν ↦ taylorTerm W ν (op Q ν (completedChange N f m))) z.val

variable {X W}

/-- Paper: Complete Theorem III.4.3.4.2, p. 332. Morphisms are compatible module maps commuting
with the operators. -/
@[ext] structure OperatorSystem.Hom (C D : OperatorSystem X W) where
  hom : C.N ⟶ D.N
  commutes (P : Presentation X) (ν : P.U → ℕ) (m : completedModule P C.N) :
    D.op P ν (completedMap hom P m) = completedMap hom P (C.op P ν m)

instance instCategoryOperatorSystem : Category.{1} (OperatorSystem X W) where
  Hom := OperatorSystem.Hom
  id C := ⟨𝟙 C.N, fun P ν m ↦ by rw [completedMap_id, completedMap_id]⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, fun P ν m ↦ by
    rw [completedMap_comp, completedMap_comp, ψ.commutes, φ.commutes]⟩
  id_comp _ := OperatorSystem.Hom.ext (Category.id_comp _)
  comp_id _ := OperatorSystem.Hom.ext (Category.comp_id _)
  assoc _ _ _ := OperatorSystem.Hom.ext (Category.assoc _ _ _)

variable (X W)

/-- The underlying system of modules. -/
@[expose] def OperatorSystem.forget : OperatorSystem X W ⥤ VertexModules M X where
  obj := OperatorSystem.N
  map φ := OperatorSystem.Hom.hom φ

variable {X W}

/-- Paper: Complete Theorem III.4.3.4.2, (III.4.3.4.8), p. 332. On passage to the limit over `r`
the Grothendieck connection is `∇(m) = ∑_{|ν| > 0} W_ν ⊗ ∇_ν(m)` in `N^{(1)}`, under an
identification `φ` of the modules. -/
@[expose] def IsTaylorSeries (D : OperatorSystem X W) (C : ConnSystem M X) (φ : D.N ⟶ C.N) : Prop :=
  ∀ (P : Presentation X) (m : completedModule P D.N),
    HasTowerSum (fun ν : {ν : P.U → ℕ // 0 < totalDegree ν} ↦
        taylorTerm W ν.val (completedMap φ P (D.op P ν.val m)))
      fun r ↦ ConnTarget.toPullback C.N (P.index r) (C.conn (P.index r) ((completedMap φ P m).val r))

/-- Two systems of operators, for two choices of the divided polynomials, with the same Taylor
series `∑_ν W_ν ⊗ ∇_ν(m)` in `N^{(1)}`. -/
@[expose] def HaveSameTaylorSeries {W W' : DividedBasis M} (D : OperatorSystem X W)
    (D' : OperatorSystem X W') (φ : D.N ⟶ D'.N) : Prop :=
  ∀ (P : Presentation X) (m : completedModule P D.N), ∃ z : completedPullback P D'.N 1,
    HasTowerSum (fun ν ↦ taylorTerm W ν (completedMap φ P (D.op P ν m))) z.val ∧
      HasTowerSum (fun ν ↦ taylorTerm W' ν (D'.op P ν (completedMap φ P m))) z.val

section FkCTaylorHelpers

variable {P : Presentation X} {N : VertexModules M X}

/-- Reindexing a tower sum along an equivalence. -/
private theorem fkC_towerSum_reindex {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)] {J K : Type}
    (e : J ≃ K) {x : K → ∀ r, V r} {x' : J → ∀ r, V r} {y : ∀ r, V r}
    (hx : ∀ j r, x' j r = x (e j) r) (h : HasTowerSum x' y) : HasTowerSum x y := by
  classical
  intro r
  obtain ⟨s, hs, hy⟩ := h r
  refine ⟨s.map e.toEmbedding, fun k hk ↦ ?_, ?_⟩
  · have := hs (e.symm k) fun hm ↦ hk (Finset.mem_map.mpr ⟨_, hm, e.apply_symm_apply k⟩)
    rw [hx, e.apply_symm_apply] at this
    exact this
  · rw [hy, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ hx j r

private theorem fkC_towerSum_unique {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)] {J : Type}
    {x : J → ∀ r, V r} {y y' : ∀ r, V r} (h : HasTowerSum x y) (h' : HasTowerSum x y') :
    y = y' := by
  classical
  funext r
  obtain ⟨s, hs, hy⟩ := h r
  obtain ⟨s', hs', hy'⟩ := h' r
  rw [hy, hy', Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ hs j hj,
    Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun j _ hj ↦ hs' j hj]

private theorem fkC_seriesTerm_one (W : DividedBasis M)
    (m : (Fin 1 → P.U → ℕ) → completedModule P N) (ν : Fin 1 → P.U → ℕ) (r : ℕ+) :
    seriesTerm W 1 m ν r = taylorTerm W (ν 0) (m ν) r := by
  rw [seriesTerm, taylorTerm, successiveElement, Fin.prod_univ_one]
  rfl

private theorem fkC_successiveDegree_one {ι : Type} [Fintype ι] (ν : Fin 1 → ι → ℕ) :
    ∑ l, totalDegree (ν l) = totalDegree (ν 0) := Fin.sum_univ_one _

/-- The Taylor series of a decaying family converges. -/
private theorem fkC_taylor_converges (W : DividedBasis M) (hN : IsProjectiveCartesian M X N)
    (m : (P.U → ℕ) → completedModule P N) (hm : Decays totalDegree m) :
    ∃ z : completedPullback P N 1, HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z.val := by
  obtain ⟨z, hz, _⟩ := series_converges W hN 1 (fun ν ↦ m (ν 0)) fun r ↦ by
    obtain ⟨l, hl⟩ := hm r
    exact ⟨l, fun ν hν ↦ hl (ν 0) (hν.trans_eq (fkC_successiveDegree_one ν))⟩
  exact ⟨z, fkC_towerSum_reindex (Equiv.funUnique (Fin 1) (P.U → ℕ))
    (fun ν r ↦ fkC_seriesTerm_one W _ ν r) hz⟩

/-- Decaying coefficients of a Taylor series are determined by its sum. -/
private theorem fkC_taylor_unique (W : DividedBasis M) (hN : IsProjectiveCartesian M X N)
    {m m' : (P.U → ℕ) → completedModule P N} (hm : Decays totalDegree m)
    (hm' : Decays totalDegree m') {z : ∀ r, VertexPullback N (P.index r) 1 0}
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z)
    (h' : HasTowerSum (fun ν ↦ taylorTerm W ν (m' ν)) z) : m = m' := by
  obtain ⟨z₀, hz₀⟩ := fkC_taylor_converges W hN m hm
  obtain rfl := fkC_towerSum_unique hz₀ h
  have key (k : (P.U → ℕ) → completedModule P N) (hk : Decays totalDegree k)
      (hs : HasTowerSum (fun ν ↦ taylorTerm W ν (k ν)) z₀.val) :
      Decays (successiveDegree 1) (fun ν ↦ k (ν 0)) ∧
        HasTowerSum (seriesTerm W 1 fun ν ↦ k (ν 0)) z₀.val := by
    refine ⟨fun r ↦ ?_, fkC_towerSum_reindex (Equiv.funUnique (Fin 1) (P.U → ℕ)).symm
      (fun ν r ↦ (fkC_seriesTerm_one W _ _ r).symm) hs⟩
    obtain ⟨l, hl⟩ := hk r
    exact ⟨l, fun ν hν ↦ hl (ν 0) (hν.trans_eq (fkC_successiveDegree_one ν))⟩
  have he := (series_expansion W hN 1 z₀).unique (key m hm h) (key m' hm' h')
  funext ν
  exact congrFun he fun _ ↦ ν

private theorem fkC_completedMap_smul {N' : VertexModules M X} (φ : N ⟶ N') (s : S)
    (m : completedModule P N) : completedMap φ P (s • m) = s • completedMap φ P m :=
  Subtype.ext (funext fun r ↦ (completedMap_val φ P (s • m) r).trans
    ((map_smul (Value.map φ (P.index r)) (algebraMap S (ringAt M (P.index r) 0) s) (m.val r)).trans
      (congrArg (algebraMap S (ringAt M (P.index r) 0) s • ·) (completedMap_val φ P m r).symm)))

private theorem fkC_decays_map {J : Type} {deg : J → ℕ} {N' : VertexModules M X} (φ : N ⟶ N')
    {m : J → completedModule P N} (hm : Decays deg m) :
    Decays deg fun j ↦ completedMap φ P (m j) := by
  intro r
  obtain ⟨l, hl⟩ := hm r
  refine ⟨l, fun ν hν ↦ ?_⟩
  obtain ⟨n, hn⟩ := hl ν hν
  exact ⟨completedMap φ P n, (congrArg _ hn).trans (fkC_completedMap_smul φ _ n)⟩

private theorem fkC_towerSum_map {N' : VertexModules M X} (φ : N ⟶ N') (W : DividedBasis M)
    {m : (P.U → ℕ) → completedModule P N} {z : ∀ r, VertexPullback N (P.index r) 1 0}
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z) :
    HasTowerSum (fun ν ↦ taylorTerm W ν (completedMap φ P (m ν)))
      fun r ↦ VertexPullback.map φ (P.index r) 1 (z r) := by
  intro r
  obtain ⟨s, hs, hz⟩ := h r
  have ht (ν : P.U → ℕ) : taylorTerm W ν (completedMap φ P (m ν)) r =
      VertexPullback.map φ (P.index r) 1 (taylorTerm W ν (m ν) r) :=
    (congrArg (VertexPullback.tmul 0 _) (completedMap_val φ P (m ν) r)).trans
      (VertexPullback.map_tmul φ (P.index r) 1 _ _).symm
  refine ⟨s, fun ν hν ↦ ?_, ?_⟩
  · exact (ht ν).trans ((congrArg _ (hs ν hν)).trans (map_zero _))
  · exact (congrArg _ hz).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ ↦ (ht ν).symm))

variable {W W' : DividedBasis M}

private theorem fkC_commutes {D : OperatorSystem X W} {D₁ D₂ : OperatorSystem X W'}
    (φ₁ : D.N ≅ D₁.N) (φ₂ : D.N ≅ D₂.N) (h₁ : HaveSameTaylorSeries D D₁ φ₁.hom)
    (h₂ : HaveSameTaylorSeries D D₂ φ₂.hom) (P : Presentation X) (ν : P.U → ℕ)
    (m : completedModule P D₁.N) :
    D₂.op P ν (completedMap (φ₁.inv ≫ φ₂.hom) P m) =
      completedMap (φ₁.inv ≫ φ₂.hom) P (D₁.op P ν m) := by
  let m' := completedMap φ₁.inv P m
  have e₁ : completedMap φ₁.hom P m' = m := by
    rw [← completedMap_comp, Iso.inv_hom_id, completedMap_id]
  have e₂ : completedMap φ₂.hom P m' = completedMap (φ₁.inv ≫ φ₂.hom) P m :=
    (completedMap_comp _ _ _ _).symm
  obtain ⟨z₁, hz₁, hz₁'⟩ := h₁ P m'
  obtain ⟨z₂, hz₂, hz₂'⟩ := h₂ P m'
  rw [e₁] at hz₁'
  rw [e₂] at hz₂'
  have hm := fkC_towerSum_map (φ₁.inv ≫ φ₂.hom) W hz₁
  have hc (μ : P.U → ℕ) : completedMap (φ₁.inv ≫ φ₂.hom) P (completedMap φ₁.hom P (D.op P μ m')) =
      completedMap φ₂.hom P (D.op P μ m') := by
    rw [← completedMap_comp, Iso.hom_inv_id_assoc]
  simp only [hc] at hm
  have hz := fkC_towerSum_unique hm hz₂
  have hm' := fkC_towerSum_map (φ₁.inv ≫ φ₂.hom) W' hz₁'
  rw [hz] at hm'
  exact congrFun (fkC_taylor_unique W' D₂.projective (D₂.quasiNilpotent P _)
    (fkC_decays_map _ (D₁.quasiNilpotent P m)) hz₂' hm') ν

end FkCTaylorHelpers

section ChangeBasisHelpers

variable {P : Presentation X} {W W' : DividedBasis M}

/-- Reinsert the constant term omitted in the difference connection. -/
private theorem sw339_42_restore_zero {ι : Type} [Fintype ι] {V : ℕ+ → Type}
    [∀ r, AddCommGroup (V r)] (x : (ι → ℕ) → ∀ r, V r) {y : ∀ r, V r}
    (h : HasTowerSum (fun ν : {ν : ι → ℕ // 0 < totalDegree ν} ↦ x ν.val) y) :
    HasTowerSum x (fun r ↦ x 0 r + y r) := by
  classical
  let e := Function.Embedding.subtype (fun ν : ι → ℕ ↦ 0 < totalDegree ν)
  intro r
  obtain ⟨s, hs, hy⟩ := h r
  refine ⟨insert 0 (s.map e), fun ν hν ↦ ?_, ?_⟩
  · have hp : 0 < totalDegree ν := by
      by_contra! hn
      have he : ν = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := ν) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hn)
      exact hν (Finset.mem_insert.mpr (Or.inl he))
    exact hs ⟨ν, hp⟩ fun hmem ↦
      hν (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨ν, hp⟩, hmem, rfl⟩))
  · have h0 : (0 : ι → ℕ) ∉ s.map e := by
      intro hm
      obtain ⟨ν, _, he⟩ := Finset.mem_map.mp hm
      have hp : 0 < totalDegree (e ν) := ν.property
      rw [he] at hp
      simp only [totalDegree, Pi.zero_apply, Finset.sum_const_zero, lt_self_iff_false] at hp
    rw [Finset.sum_insert h0, Finset.sum_map]
    exact congrArg (x 0 r + ·) hy

private theorem sw339_42_full {D : OperatorSystem X W} {C : ConnSystem M X}
    {φ : D.N ⟶ C.N} (h : IsTaylorSeries D C φ) (m : completedModule P D.N) :
    HasTowerSum (fun ν ↦ taylorTerm W ν (completedMap φ P (D.op P ν m))) fun r ↦
      VertexPullback.tmul 0 1 ((completedMap φ P m).val r) +
        ConnTarget.toPullback C.N (P.index r) (C.conn (P.index r) ((completedMap φ P m).val r)) := by
  have hs := sw339_42_restore_zero (fun ν ↦ taylorTerm W ν (completedMap φ P (D.op P ν m))) (h P m)
  have he (r : ℕ+) : taylorTerm W 0 (completedMap φ P (D.op P 0 m)) r =
      VertexPullback.tmul 0 1 ((completedMap φ P m).val r) := by
    rw [(D.family P).zero, LinearMap.id_apply, taylorTerm, edgeElement, edgeMonomial_zero, map_one]
  simp only [he] at hs
  exact hs

private theorem sw339_42_precomp {D E : OperatorSystem X W} {C : ConnSystem M X}
    {φ : E.N ⟶ C.N} (h : IsTaylorSeries E C φ) (f : D ⟶ E) :
    IsTaylorSeries D C (f.hom ≫ φ) := by
  intro P m
  have hs := h P (completedMap f.hom P m)
  simp only [f.commutes, ← completedMap_comp] at hs
  exact hs

/-- Compare the two full sums in the common connection, then transport back to `E`. -/
private theorem sw339_42_compare {D : OperatorSystem X W} {E : OperatorSystem X W'}
    {C : ConnSystem M X} (φ : D.N ≅ C.N) (ψ : E.N ≅ C.N) (hφ : IsTaylorSeries D C φ.hom)
    (hψ : IsTaylorSeries E C ψ.hom) :
    HaveSameTaylorSeries D E (φ.hom ≫ ψ.inv) := by
  intro P m
  let n := completedMap (φ.hom ≫ ψ.inv) P m
  have he : completedMap ψ.hom P n = completedMap φ.hom P m := by
    dsimp only [n]
    rw [← completedMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := fkC_towerSum_map ψ.inv W (sw339_42_full hφ m)
  have k := fkC_towerSum_map ψ.inv W' (sw339_42_full hψ n)
  simp only [← completedMap_comp] at h
  simp only [he, ← completedMap_comp, Iso.hom_inv_id, completedMap_id] at k
  obtain ⟨z, hz⟩ := fkC_taylor_converges W' E.projective (fun ν ↦ E.op P ν n)
    (E.quasiNilpotent P n)
  exact ⟨z, (fkC_towerSum_unique k hz) ▸ h, hz⟩

private theorem sw339_42_same_crystal {D : OperatorSystem X W} {E : OperatorSystem X W'}
    (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory)
    (φ : D.N ≅ (evaluation M X).obj ℳ.obj) (ψ : E.N ≅ (evaluation M X).obj ℳ.obj)
    (h : ∀ (C : ConnSystem M X) (i : C.N ≅ (evaluation M X).obj ℳ.obj),
      IsDifferenceConnection ℳ.obj C i.hom → IsTaylorSeries D C (φ.hom ≫ i.inv) ∧
        IsTaylorSeries E C (ψ.hom ≫ i.inv)) :
    HaveSameTaylorSeries D E (φ.hom ≫ ψ.inv) := by
  obtain ⟨_, _, e, κ, _, he⟩ := crystals_equiv_connections M X
  let C : ConnSystem M X := (e.functor.obj ℳ).obj
  let i : C.N ≅ (evaluation M X).obj ℳ.obj := κ.app ℳ
  obtain ⟨hφ, hψ⟩ := h C i (he ℳ)
  have hs := sw339_42_compare (D := D) (E := E) (C := C) (φ ≪≫ i.symm) (ψ ≪≫ i.symm) hφ hψ
  rw [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc] at hs
  exact hs

private def sw339_42_comparison
    (e : (IsLocallyFreeCrystal M X).FullSubcategory ≌ OperatorSystem X W)
    (e' : (IsLocallyFreeCrystal M X).FullSubcategory ≌ OperatorSystem X W')
    (κ : e.functor ⋙ OperatorSystem.forget X W ≅ (IsLocallyFreeCrystal M X).ι ⋙ evaluation M X)
    (κ' : e'.functor ⋙ OperatorSystem.forget X W' ≅ (IsLocallyFreeCrystal M X).ι ⋙ evaluation M X) :
    OperatorSystem.forget X W ≅ (e.symm.trans e').functor ⋙ OperatorSystem.forget X W' :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse (κ ≪≫ κ'.symm) ≪≫
    (Functor.associator _ _ _).symm

end ChangeBasisHelpers

/-! ### Passage between the Taylor sum and its coefficients -/

section Descent

variable {W : DividedBasis M} {P : Presentation X} {N : VertexModules M X}

private theorem towerSum_add {J : Type} {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)]
    {x y : J → ∀ r, V r} {a b : ∀ r, V r} (h : HasTowerSum x a) (k : HasTowerSum y b) :
    HasTowerSum (fun j r ↦ x j r + y j r) (fun r ↦ a r + b r) := by
  classical
  intro r
  obtain ⟨s, hs, ha⟩ := h r
  obtain ⟨t, ht, hb⟩ := k r
  refine ⟨s ∪ t, fun j hj ↦ ?_, ?_⟩
  · rw [Finset.mem_union, not_or] at hj
    simp only [hs j hj.1, ht j hj.2, add_zero]
  · simp only [ha, hb, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_subset (f := fun j ↦ x j r) Finset.subset_union_left fun j _ hj ↦ hs j hj)
      (Finset.sum_subset (f := fun j ↦ y j r) Finset.subset_union_right fun j _ hj ↦ ht j hj)

/-- The sum with its constant term is additive before any finite-level descent. -/
private theorem additive_sum (D : OperatorSystem X W) (P : Presentation X) :
    ∃ T : completedModule P D.N →+ completedPullback P D.N 1,
      ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (T m).val := by
  choose T hT using fun m ↦ fkC_taylor_converges W D.projective (fun ν ↦ D.op P ν m)
    (D.quasiNilpotent P m)
  have he (x y : completedModule P D.N) (ν : P.U → ℕ) (r : ℕ+) :
      taylorTerm W ν (D.op P ν (x + y)) r =
        taylorTerm W ν (D.op P ν x) r + taylorTerm W ν (D.op P ν y) r := by
    rw [map_add]
    exact VertexTensor.tmul_add (vertexMap M (P.index r) 1 0).toRingHom
      (edgeElement P W 1 0 1 ν r) ((D.op P ν x).val r) ((D.op P ν y).val r)
  have hadd (x y) : T (x + y) = T x + T y := by
    have h := hT (x + y)
    have hs (ν : P.U → ℕ) := funext (he x y ν)
    simp only [hs] at h
    exact Subtype.ext (fkC_towerSum_unique h (towerSum_add (hT x) (hT y)))
  exact ⟨AddMonoidHom.mk' T hadd, hT⟩

/-- At each fixed order, all terms vanish on a common open submodule. For high
indices divisibility by b_r suffices, so continuity is used only in a finite box. -/
private theorem open_kernel (D : OperatorSystem X W) (P : Presentation X) (r : ℕ+) :
    ∃ s : ℕ+, r ≤ s ∧ ∀ m : completedModule P D.N, m.val s = 0 →
      ∀ ν, taylorTerm W ν (D.op P ν m) r = 0 := by
  choose t ht using fun ν ↦ (D.family P).continuous ν r
  obtain ⟨n, hn⟩ := W.order r
  have hf := Set.Finite.pi (fun _ : P.U ↦ Set.finite_Iio n)
  obtain ⟨l, hl⟩ := (hf.image t).bddAbove
  let s := max r l
  have hs : r ≤ s := le_max_left _ _
  refine ⟨s, hs, fun m hm ν ↦ ?_⟩
  have hz (j : ℕ+) (hj : j ≤ s) : m.val j = 0 :=
    (m.property hj).symm.trans ((congrArg (Value.change D.N (P.idHom.atLevel hj)) hm).trans
      (map_zero _))
  by_cases h : t ν ≤ s
  · let u : Value D.N (P.index r) →+ VertexPullback D.N (P.index r) 1 0 :=
      AddMonoidHom.mk' (VertexPullback.tmul 0 (edgeElement P W 1 0 1 ν r))
        (VertexTensor.tmul_add (vertexMap M (P.index r) 1 0).toRingHom _)
    exact (congrArg u (ht ν m (hz _ h))).trans (map_zero _)
  obtain ⟨x, hx⟩ : ∃ x, n ≤ ν x := by
    by_contra! hlt
    exact h ((hl ⟨ν, fun x _ ↦ hlt x, rfl⟩).trans (le_max_right _ _))
  obtain ⟨y, hy⟩ := ((completedModule_mod_factorial D.projective r).2 m).mp
    ⟨0, (hz r hs).trans (smul_zero _).symm⟩
  rw [hy, map_smul, taylorTerm, Submodule.coe_smul, Pi.smul_apply]
  have hk := sw339_42_kill_tmul W (P := P) 1 (fun _ ↦ ν) r 0 x (hn _ hx)
    ((D.op P ν y).val r)
  rw [successiveElement, Fin.prod_univ_one] at hk
  exact hk

/-- Descend the full Taylor sum to N_r once the coefficient Leibniz rule has
been identified with the scalar identity at the second vertex. -/
private theorem descend_at_order (D : OperatorSystem X W) (P : Presentation X)
    (T : completedModule P D.N →+ completedPullback P D.N 1)
    (hT : ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (T m).val)
    (hL : ∀ (f : completedRing M P 0) (m : completedModule P D.N) (r : ℕ+),
      (T (f • m)).val r = secondVertex P f r • (T m).val r) (r : ℕ+) :
    ∃ t : Value D.N (P.index r) →+ VertexPullback D.N (P.index r) 1 0,
      (∀ m : completedModule P D.N, t (m.val r) = (T m).val r) ∧
      ∀ (b : ringAt M (P.index r) 0) x, t (b • x) = vertexMap M (P.index r) 1 1 b • t x := by
  obtain ⟨s, hs, hzero⟩ := open_kernel D P r
  let p : completedModule P D.N →+ Value D.N (P.index r) :=
    AddMonoidHom.mk' (fun m ↦ m.val r) fun _ _ ↦ rfl
  let t : completedModule P D.N →+ VertexPullback D.N (P.index r) 1 0 :=
    AddMonoidHom.mk' (fun m ↦ (T m).val r) fun x y ↦
      congrArg (fun z : completedPullback P D.N 1 ↦ z.val r) (map_add T x y)
  have hp : Function.Surjective p := (completedModule_mod_factorial D.projective r).1
  have hk : p.ker ≤ t.ker := by
    intro m hm
    refine Taylor.density D.projective hs t (fun x hx ↦ ?_) (fun f hf y ↦ ?_) m hm
    · obtain ⟨a, _, ha⟩ := hT x r
      exact ha.trans (Finset.sum_eq_zero fun ν _ ↦ hzero x hx ν)
    · exact (hL f y r).trans (by rw [secondVertex, hf, map_zero, zero_smul])
  let u : {g : completedModule P D.N →+ VertexPullback D.N (P.index r) 1 0 // p.ker ≤ g.ker} :=
    ⟨t, hk⟩
  let v := p.liftOfSurjective hp u
  have hv (m : completedModule P D.N) : v (m.val r) = (T m).val r :=
    AddMonoidHom.liftOfRightInverse_comp_apply p _ (Function.rightInverse_surjInv hp) u m
  refine ⟨v, hv, fun b x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (P.toRing_surjective_ker M 0 r).1 b
  obtain ⟨m, rfl⟩ := (completedModule_mod_factorial (P := P) D.projective r).1 x
  rw [← toCompletedRing_val, ← completed_smul_val, hv, hv]
  exact hL _ _ _

end Descent

section ProductComparison

variable {W : DividedBasis M} {P : Presentation X} {N : VertexModules M X}

private theorem polynomial_front (a : ℕ) (s : ℕ+) (p : P[P.U]) :
    vertexMap M (P.index s) a 0 ((polynomialScalar (M := M) P p).val s) =
      P.toRing M a s (firstVertexPoly (M := M) P.coord a p) := by
  rw [polynomialScalar, RingHom.comp_apply, toCompletedRing_val, Taylor.front_map]
  congr 1
  simp only [Taylor.front, vertexEnvelopeMap, firstVertexPoly, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, envelopeMap_algebraMap, MvPolynomial.rename_rename]
  rfl

private theorem expand_tensor {A B V J : Type} [CommRing A] [CommRing B]
    [AddCommGroup V] [Module A V] (p : A →+* B) (a : B) (z : V)
    (s : Finset J) (c : J → A) (d : J → B)
    (h : a = ∑ j ∈ s, p (c j) * d j) :
    VertexTensor.tmul p a z = ∑ j ∈ s, VertexTensor.tmul p (d j) (c j • z) := by
  let t : B →+ VertexTensor p B V := AddMonoidHom.mk' (fun q ↦ VertexTensor.tmul p q z)
    (fun q q' ↦ VertexTensor.add_tmul p q q' z)
  refine (congrArg t h).trans ((map_sum t _ _).trans ?_)
  exact Finset.sum_congr rfl fun j _ ↦ (VertexTensor.tmul_smul p (c j) (d j) z).symm

private theorem mul_tensor {A B V J : Type} [CommRing A] [CommRing B]
    [AddCommGroup V] [Module A V] (p : A →+* B) (a b : B) (v : A) (z : V)
    (s : Finset J) (c : J → A) (d : J → B)
    (h : a * b = ∑ j ∈ s, p (c j) * d j) :
    (a * p v) • VertexTensor.tmul p b z =
      ∑ j ∈ s, VertexTensor.tmul p (d j) (c j • v • z) := by
  refine Eq.trans ?_ (expand_tensor p (a * b) (v • z) s c d h)
  rw [VertexTensor.smul_tmul, VertexTensor.tmul_smul]
  simp only [smul_eq_mul]
  congr 1
  ac_rfl

private theorem product_eval (α β : P.U → ℕ) (s : ℕ+)
    (f : completedRing M P 0) (m : completedModule P N) :
    ∃ A : (P.U → ℕ) →₀ P[P.U], (∀ γ, A γ = productCoeff P.coord W α β γ) ∧
      (edgeElement P W 1 0 1 α s * vertexMap M (P.index s) 1 0 (f.val s)) • taylorTerm W β m s =
      ∑ γ ∈ A.support, taylorTerm W γ (polynomialScalar (M := M) P (A γ) • f • m) s := by
  obtain ⟨A, hA, he⟩ := productCoeff_spec P.coord W α β
  refine ⟨A, hA, ?_⟩
  let tr := P.toRing M 1 s
  let p := (vertexMap M (P.index s) 1 0).toRingHom
  let b : (P.U → ℕ) → ringAt M (P.index s) 0 := fun γ ↦
    ((polynomialScalar (M := M) P (A γ))).val s
  let d : (P.U → ℕ) → ringAt M (P.index s) 1 := fun γ ↦ edgeElement P W 1 0 1 γ s
  have hprod : edgeElement P W 1 0 1 α s * edgeElement P W 1 0 1 β s =
      ∑ γ ∈ A.support, p (b γ) * d γ := by
    refine (map_mul tr _ _).symm.trans ((congrArg tr he).trans ?_)
    rw [Finsupp.sum]
    refine (map_sum tr.toAddMonoidHom _ _).trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
    exact (map_mul tr _ _).trans (congrArg (fun z ↦ z * d γ)
      (polynomial_front 1 s (A γ)).symm)
  exact mul_tensor p _ _ (f.val s) (m.val s) A.support b d hprod

private theorem read_one (γ : P.U → ℕ) (r : ℕ+) :
    ∃ s : ℕ+, r ≤ s ∧ ∃ g : VertexPullback N (P.index s) 1 0 →+ Value N (P.index r),
      ∀ (μ : P.U → ℕ) (m : completedModule P N),
        g (taylorTerm W μ m s) = if μ = γ then m.val r else 0 := by
  obtain ⟨s, hs, g, hg⟩ := sw339_42_read P W N 1 (fun _ ↦ γ) r
  refine ⟨s, hs, g, fun μ m ↦ ?_⟩
  have he : (fun _ : Fin 1 ↦ μ) = (fun _ : Fin 1 ↦ γ) ↔ μ = γ :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ congrArg (fun v : P.U → ℕ ↦ fun _ : Fin 1 ↦ v) h⟩
  have ht := hg (fun _ ↦ m) (fun _ ↦ μ)
  rw [fkC_seriesTerm_one] at ht
  simpa only [he] using ht

/-- Read one product term, including the case of a missing output index. -/
private theorem read_product (γ : P.U → ℕ) {r s : ℕ+}
    (g : VertexPullback N (P.index s) 1 0 →+ Value N (P.index r))
    (hg : ∀ (μ : P.U → ℕ) (m : completedModule P N),
      g (taylorTerm W μ m s) = if μ = γ then m.val r else 0)
    (α β : P.U → ℕ) (f : completedRing M P 0) (m : completedModule P N) :
    g ((edgeElement P W 1 0 1 α s * vertexMap M (P.index s) 1 0 (f.val s)) • taylorTerm W β m s) =
      (polynomialScalar (M := M) P (productCoeff P.coord W α β γ) • f • m).val r := by
  classical
  obtain ⟨A, hA, he⟩ := product_eval (W := W) α β s f m
  rw [he, map_sum, Finset.sum_eq_single γ, hg, ite_eq_left rfl, hA]
  · intro μ _ hμ
    rw [hg, ite_eq_right hμ]
  · intro hγ
    have hz : A γ = 0 := Finsupp.notMem_support_iff.mp hγ
    rw [hg, ite_eq_left rfl, hz, map_zero, zero_smul]
    rfl

end ProductComparison

section ProductTower

private theorem distribute_reader {J K A V Z : Type} [Ring A] [AddCommGroup V]
    [Module A V] [AddCommGroup Z] (a : J → A) (b : K → V) (x : A) (y : V)
    (s : Finset J) (t : Finset K) (ha : ∀ j, j ∉ s → a j = 0)
    (hb : ∀ k, k ∉ t → b k = 0) (hx : x = ∑ j ∈ s, a j) (hy : y = ∑ k ∈ t, b k)
    (g : V →+ Z) (u : J × K → Z) (hu : ∀ j k, g (a j • b k) = u (j, k)) :
    ∃ q : Finset (J × K), (∀ p, p ∉ q → u p = 0) ∧ g (x • y) = ∑ p ∈ q, u p := by
  classical
  refine ⟨s ×ˢ t, fun p hp ↦ ?_, ?_⟩
  · rw [← hu p.1 p.2]
    by_cases hj : p.1 ∈ s
    · have hk : p.2 ∉ t := fun h ↦ hp (Finset.mem_product.mpr ⟨hj, h⟩)
      rw [hb _ hk, smul_zero, map_zero]
    · rw [ha _ hj, zero_smul, map_zero]
  · rw [hx, hy, Finset.sum_smul, Finset.sum_product, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hu j k

variable {P : Presentation X} {N : VertexModules M X} {W : DividedBasis M}

/-- Extract the coefficients of a product of sections using the finite support at the
order supplying the coefficient reader. This is the Leibniz comparison in both directions. -/
private theorem product_coefficients (f : completedRing M P 0)
    (m n : (P.U → ℕ) → completedModule P N) (z w : completedPullback P N 1)
    (hz : HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z.val)
    (hw : HasTowerSum (fun ν ↦ taylorTerm W ν (n ν)) w.val)
    (h : ∀ r, w.val r = secondVertex P f r • z.val r) (γ : P.U → ℕ) :
    HasTowerSum (fun q : (P.U → ℕ) × (P.U → ℕ) ↦
      (polynomialScalar (M := M) P (productCoeff P.coord W q.1 q.2 γ) •
        scalarOperator P W q.1 f • m q.2).val) (n γ).val := by
  classical
  intro r
  obtain ⟨s, hrs, g, hg⟩ := read_one (W := W) (N := N) γ r
  obtain ⟨a, ha, hfa⟩ := (scalarOperator_spec P W f).2 s
  obtain ⟨b, hb, hzb⟩ := hz s
  let c : (P.U → ℕ) → ringAt M (P.index s) 1 := fun α ↦
    edgeElement P W 1 0 1 α s * vertexMap M (P.index s) 1 0 ((scalarOperator P W α f).val s)
  let d : (P.U → ℕ) → VertexPullback N (P.index s) 1 0 := fun β ↦ taylorTerm W β (m β) s
  let u : (P.U → ℕ) × (P.U → ℕ) → Value N (P.index r) := fun q ↦
    (polynomialScalar (M := M) P (productCoeff P.coord W q.1 q.2 γ) • scalarOperator P W q.1 f • m q.2).val r
  have hr := sw339_42_read_sum g γ (fun ν ↦ (n ν).val r) (fun μ ↦ hg μ (n μ)) hw
  obtain ⟨q, hq, hsum⟩ := distribute_reader c d (secondVertex P f s) (z.val s) a b ha hb hfa hzb g u
    (fun j k ↦ read_product γ g hg j k (scalarOperator P W j f) (m k))
  exact ⟨q, hq, hr.symm.trans ((congrArg g (h s)).trans hsum)⟩

private theorem taylor_expand (hN : IsProjectiveCartesian M X N) (z : completedPullback P N 1) :
    ∃ m : (P.U → ℕ) → completedModule P N,
      Decays totalDegree m ∧ HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z.val := by
  obtain ⟨m, hm, _⟩ := series_expansion W hN 1 z
  let e := Equiv.funUnique (Fin 1) (P.U → ℕ)
  refine ⟨fun ν ↦ m (e.symm ν), ?_, ?_⟩
  · intro r
    obtain ⟨l, hl⟩ := hm.1 r
    refine ⟨l, fun ν hν ↦ hl (e.symm ν) ?_⟩
    rw [successiveDegree, Fin.sum_univ_one]
    exact hν
  · exact fkC_towerSum_reindex e (fun ν r ↦
      (fkC_seriesTerm_one W m ν r).trans (congrArg (fun x ↦ taylorTerm W (ν 0) x r)
        (congrArg m (e.symm_apply_apply ν)).symm)) hm.2

private def scalar_product (f : completedRing M P 0) (z : completedPullback P N 1) :
    completedPullback P N 1 :=
  ⟨fun r ↦ secondVertex P f r • z.val r, fun s r h ↦ by
    rw [VertexPullback.change_smul, z.property h]
    exact congrArg (fun b ↦ b • z.val s) ((sw339_42_vertex_one M _ _).trans
      (congrArg (vertexMap M (P.index s) 1 1) (f.property h)))⟩

/-- Construct the scalar identity from the operator Leibniz axiom on the completed module. -/
private theorem scalar_law (D : OperatorSystem X W) (P : Presentation X)
    (T : completedModule P D.N →+ completedPullback P D.N 1)
    (hT : ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (T m).val)
    (f : completedRing M P 0) (m : completedModule P D.N) (r : ℕ+) :
    (T (f • m)).val r = secondVertex P f r • (T m).val r := by
  let z := scalar_product f (T m)
  obtain ⟨n, hn, hs⟩ := taylor_expand (W := W) D.projective z
  have h : ∀ γ, HasTowerSum (fun q : (P.U → ℕ) × (P.U → ℕ) ↦
      (polynomialScalar (M := M) P (productCoeff P.coord W q.1 q.2 γ) •
        scalarOperator P W q.1 f • D.op P q.2 m).val) (n γ).val :=
    product_coefficients f _ n (T m) z (hT m) hs (fun _ ↦ rfl)
  have he : n = fun γ ↦ D.op P γ (f • m) := by
    funext γ
    apply Subtype.ext
    exact fkC_towerSum_unique (h γ) (D.leibniz P γ f m)
  rw [he] at hs
  exact congrFun (fkC_towerSum_unique (hT (f • m)) hs) r

private theorem descend_series (D : OperatorSystem X W) (P : Presentation X) :
    ∃ T : completedModule P D.N →+ completedPullback P D.N 1,
      (∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (T m).val) ∧
      ∀ r : ℕ+, ∃ t : Value D.N (P.index r) →+ VertexPullback D.N (P.index r) 1 0,
        (∀ m : completedModule P D.N, t (m.val r) = (T m).val r) ∧
        ∀ (b : ringAt M (P.index r) 0) x, t (b • x) = vertexMap M (P.index r) 1 1 b • t x := by
  obtain ⟨T, hT⟩ := additive_sum D P
  exact ⟨T, hT, fun r ↦ descend_at_order D P T hT (scalar_law D P T hT) r⟩

end ProductTower

section TwoEdges

variable {P : Presentation X} {W : DividedBasis M} {N : VertexModules M X}

private def pair_term (W : DividedBasis M) (α β : P.U → ℕ) (m : completedModule P N) (s : ℕ+) :
    VertexPullback N (P.index s) 2 0 :=
  VertexPullback.tmul 0 (edgeElement P W 2 0 1 α s * edgeElement P W 2 1 2 β s) (m.val s)

private def direct_term (W : DividedBasis M) (μ : P.U → ℕ) (m : completedModule P N) (s : ℕ+) :
    VertexPullback N (P.index s) 2 0 :=
  VertexPullback.tmul 0 (edgeElement P W 2 0 2 μ s) (m.val s)

private theorem series_pair (W : DividedBasis M)
    (m : (Fin 2 → P.U → ℕ) → completedModule P N) (ν : Fin 2 → P.U → ℕ) (s : ℕ+) :
    seriesTerm W 2 m ν s = pair_term W (ν 0) (ν 1) (m ν) s := by
  rw [seriesTerm, successiveElement, Fin.prod_univ_two]
  rfl

private theorem pair_read (ν : Fin 2 → P.U → ℕ) (r : ℕ+) :
    ∃ s : ℕ+, ∃ g : VertexPullback N (P.index s) 2 0 →+ Value N (P.index r),
      ∀ (α β : P.U → ℕ) (m : completedModule P N),
        g (pair_term W α β m s) = if (α, β) = (ν 0, ν 1) then m.val r else 0 := by
  obtain ⟨s, _, g, hg⟩ := sw339_42_read P W N 2 ν r
  refine ⟨s, g, fun α β m ↦ ?_⟩
  have he : ![α, β] = ν ↔ (α, β) = (ν 0, ν 1) := by
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
  have ht := hg (fun _ ↦ m) ![α, β]
  rw [series_pair] at ht
  simp only [he] at ht
  exact ht

private theorem addition_eval (μ : P.U → ℕ) (s : ℕ+) (m : completedModule P N) :
    ∃ C : ((P.U → ℕ) × (P.U → ℕ)) →₀ P[P.U],
      (∀ α β, C (α, β) = additionCoeff P.coord W μ α β) ∧
      direct_term W μ m s =
        ∑ q ∈ C.support, pair_term W q.1 q.2 (polynomialScalar (M := M) P (C q) • m) s := by
  obtain ⟨C, hC, he⟩ := additionCoeff_spec P.coord W μ
  refine ⟨C, hC, ?_⟩
  let tr := P.toRing M 2 s
  let p := (vertexMap M (P.index s) 2 0).toRingHom
  let b := fun q ↦ (polynomialScalar (M := M) P (C q)).val s
  let d := fun q : (P.U → ℕ) × (P.U → ℕ) ↦
    edgeElement P W 2 0 1 q.1 s * edgeElement P W 2 1 2 q.2 s
  have hprod : edgeElement P W 2 0 2 μ s = ∑ q ∈ C.support, p (b q) * d q := by
    refine (congrArg tr he).trans ?_
    rw [Finsupp.sum]
    refine (map_sum tr.toAddMonoidHom _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    exact (map_mul tr _ _).trans (congrArg₂ (· * ·)
      (polynomial_front 2 s (C q)).symm (map_mul tr _ _))
  exact expand_tensor p _ (m.val s) C.support b d hprod

/-- Reading the direct edge gives the addition coefficients. -/
private theorem read_direct (ν : Fin 2 → P.U → ℕ) {r s : ℕ+}
    (g : VertexPullback N (P.index s) 2 0 →+ Value N (P.index r))
    (hg : ∀ (α β : P.U → ℕ) (m : completedModule P N),
      g (pair_term W α β m s) = if (α, β) = (ν 0, ν 1) then m.val r else 0)
    (μ : P.U → ℕ) (m : completedModule P N) :
    g (direct_term W μ m s) =
      (polynomialScalar (M := M) P (additionCoeff P.coord W μ (ν 0) (ν 1)) • m).val r := by
  classical
  obtain ⟨C, hC, he⟩ := addition_eval (W := W) μ s m
  rw [he, map_sum, Finset.sum_eq_single (ν 0, ν 1), hg, ite_eq_left rfl, hC]
  · intro q _ hq
    rw [hg, ite_eq_right hq]
  · intro hν
    have hz : C (ν 0, ν 1) = 0 := Finsupp.notMem_support_iff.mp hν
    rw [hg, ite_eq_left rfl, hz, map_zero, zero_smul]
    rfl

private theorem edge_substitution (W : DividedBasis M) (j k : Fin 3) (h : j ≤ k) (μ : P.U → ℕ)
    (s : ℕ+) :
    edgeMap M (P.index s) 2 j k h (edgeElement P W 1 0 1 μ s) =
      edgeElement P W 2 j k μ s := by
  let θ := SimplexCategory.mkOfLe (n := 2) j k h
  refine (Presentation.ringMap_toRing M P.idHom (le_refl s) θ _).trans ?_
  refine congrArg (P.toRing M 2 s) ?_
  rw [edgeMonomial_def, edgeMonomial_def, map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  refine Taylor.envelopeMap_comp M _ _ _ (lineIdeal_map_le P.coord 1 0 1 x)
    (P.idHom.vertexIdeal_le θ.toOrderHom) (lineIdeal_map_le P.coord 2 j k x) ?_ _
  funext l
  fin_cases l <;> rfl

end TwoEdges

section Comparison

private theorem towerSum_map {J : Type} {V T : ℕ+ → Type}
    [∀ r, AddCommGroup (V r)] [∀ r, AddCommGroup (T r)]
    {x : J → ∀ r, V r} {y : ∀ r, V r} (h : HasTowerSum x y)
    (f : ∀ r, V r →+ T r) (u : J → ∀ r, T r) (hu : ∀ j r, f r (x j r) = u j r) :
    HasTowerSum u (fun r ↦ f r (y r)) := by
  intro r
  obtain ⟨a, ha, he⟩ := h r
  refine ⟨a, fun j hj ↦ (hu j r).symm.trans ((congrArg (f r) (ha j hj)).trans (map_zero _)), ?_⟩
  refine (congrArg (f r) he).trans ((map_sum (f r) _ _).trans ?_)
  exact Finset.sum_congr rfl fun j _ ↦ hu j r

variable {P : Presentation X} {W : DividedBasis M} {N : VertexModules M X}

private theorem sum_compatible {J : Type} {x : J → ∀ r, VertexPullback N (P.index r) 2 0}
    {y : ∀ r, VertexPullback N (P.index r) 2 0} (h : HasTowerSum x y)
    (hx : ∀ j, x j ∈ completedPullback P N 2) : y ∈ completedPullback P N 2 := by
  classical
  intro s r hsr
  obtain ⟨a, ha, hr⟩ := h r
  obtain ⟨b, hb, hs⟩ := h s
  rw [hr, hs, Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ ha j hj,
    Finset.sum_subset (Finset.subset_union_right (s₁ := a)) fun j _ hj ↦ hb j hj, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hx j hsr

/-- Read successive sums from the inside out, selecting one pair of indices. -/
private theorem read_iterated (ν : Fin 2 → P.U → ℕ) {r s : ℕ+}
    (g : VertexPullback N (P.index s) 2 0 →+ Value N (P.index r))
    (hg : ∀ (α β : P.U → ℕ) (m : completedModule P N),
      g (pair_term W α β m s) = if (α, β) = (ν 0, ν 1) then m.val r else 0)
    (n : (P.U → ℕ) → (P.U → ℕ) → completedModule P N)
    {u : (P.U → ℕ) → ∀ s, VertexPullback N (P.index s) 2 0}
    {y : ∀ s, VertexPullback N (P.index s) 2 0}
    (hu : ∀ β, HasTowerSum (fun α ↦ pair_term W α β (n α β)) (u β)) (hy : HasTowerSum u y) :
    g (y s) = (n (ν 0) (ν 1)).val r := by
  refine sw339_42_read_sum g (ν 1) (fun β ↦ (n (ν 0) β).val r) (fun β ↦ ?_) hy
  refine sw339_42_read_sum g (ν 0) (fun α ↦ if β = ν 1 then (n α β).val r else 0)
    (fun α ↦ ?_) (hu β)
  rw [hg]
  by_cases h : α = ν 0 <;> simp only [Prod.mk.injEq, h, true_and, false_and, ite_true, ite_false]

private theorem read_series (ν : Fin 2 → P.U → ℕ) {r s : ℕ+}
    (g : VertexPullback N (P.index s) 2 0 →+ Value N (P.index r))
    (hg : ∀ (α β : P.U → ℕ) (m : completedModule P N),
      g (pair_term W α β m s) = if (α, β) = (ν 0, ν 1) then m.val r else 0)
    {m : (Fin 2 → P.U → ℕ) → completedModule P N}
    {y : ∀ s, VertexPullback N (P.index s) 2 0} (hy : HasTowerSum (seriesTerm W 2 m) y) :
    g (y s) = (m ν).val r := by
  refine sw339_42_read_sum g ν (fun μ ↦ (m μ).val r) (fun μ ↦ ?_) hy
  have he : (μ 0, μ 1) = (ν 0, ν 1) ↔ μ = ν := by
    constructor
    · intro h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro h
      rw [h]
  rw [series_pair, hg]
  simp only [he]

private theorem coeff_direct (ν : Fin 2 → P.U → ℕ)
    (m : (P.U → ℕ) → completedModule P N)
    {x : ∀ s, VertexPullback N (P.index s) 2 0}
    (hx : HasTowerSum (fun μ ↦ direct_term W μ (m μ)) x)
    (a : completedModule P N)
    (ha : ∀ (r s : ℕ+) (g : VertexPullback N (P.index s) 2 0 →+ Value N (P.index r)),
      (∀ (α β : P.U → ℕ) (b : completedModule P N),
        g (pair_term W α β b s) = if (α, β) = (ν 0, ν 1) then b.val r else 0) →
      g (x s) = a.val r) :
    HasTowerSum (fun μ ↦
      (polynomialScalar (M := M) P (additionCoeff P.coord W μ (ν 0) (ν 1)) • m μ).val) a.val := by
  intro r
  obtain ⟨s, g, hg⟩ := pair_read (W := W) (N := N) ν r
  obtain ⟨t, ht, he⟩ := hx s
  refine ⟨t, fun μ hμ ↦ ?_, ?_⟩
  · exact (read_direct ν g hg μ (m μ)).symm.trans
      ((congrArg g (ht μ hμ)).trans (map_zero _))
  · rw [← ha r s g hg, he, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ read_direct ν g hg μ (m μ)

/-- Compare the direct edge with two successive expansions, keeping the latter as nested
sums. The inner and outer supports may be chosen independently at the order of the reader. -/
private theorem compare_edges (hN : IsProjectiveCartesian M X N)
    (m : (P.U → ℕ) → completedModule P N)
    (n : (P.U → ℕ) → (P.U → ℕ) → completedModule P N)
    {x y : ∀ s, VertexPullback N (P.index s) 2 0}
    {u : (P.U → ℕ) → ∀ s, VertexPullback N (P.index s) 2 0}
    (hx : HasTowerSum (fun μ ↦ direct_term W μ (m μ)) x)
    (hu : ∀ β, HasTowerSum (fun α ↦ pair_term W α β (n α β)) (u β))
    (hy : HasTowerSum u y) :
    x = y ↔ ∀ α β, HasTowerSum (fun μ ↦
      (polynomialScalar (M := M) P (additionCoeff P.coord W μ α β) • m μ).val) (n α β).val := by
  constructor
  · rintro rfl α β
    exact coeff_direct ![α, β] m hx (n α β)
      (fun _ _ g hg ↦ read_iterated ![α, β] g hg n hu hy)
  intro h
  have hx' : x ∈ completedPullback P N 2 := by
    refine sum_compatible hx fun μ s r hsr ↦ ?_
    rw [direct_term, direct_term, VertexPullback.change_tmul, (m μ).property hsr]
    rw [edgeElement, edgeElement, Presentation.toRing_compatible]
  have hy' : y ∈ completedPullback P N 2 := by
    refine sum_compatible hy fun β ↦ sum_compatible (hu β) fun α s r hsr ↦ ?_
    rw [pair_term, pair_term, VertexPullback.change_tmul, (n α β).property hsr]
    simp only [map_mul, edgeElement, Presentation.toRing_compatible]
  obtain ⟨a, ⟨_, ha⟩, _⟩ := series_expansion W hN 2 (P := P) ⟨x, hx'⟩
  obtain ⟨b, ⟨_, hb⟩, _⟩ := series_expansion W hN 2 (P := P) ⟨y, hy'⟩
  have hab : a = b := by
    funext ν
    apply Subtype.ext
    have hp := coeff_direct ν m hx (a ν) fun _ _ g hg ↦ read_series ν g hg ha
    refine (fkC_towerSum_unique hp (h (ν 0) (ν 1))).trans ?_
    funext r
    obtain ⟨s, g, hg⟩ := pair_read (W := W) (N := N) ν r
    exact (read_iterated ν g hg n hu hy).symm.trans (read_series ν g hg hb)
  rw [hab] at ha
  exact fkC_towerSum_unique ha hb

end Comparison

section Cocycle

variable {P : Presentation X} {W : DividedBasis M} {N : VertexModules M X}

private theorem right_mul {A B V : Type} [CommRing A] [CommRing B]
    [AddCommGroup V] [Module A V] (p : A →+* B) (a b : B) (x : V) :
    b • VertexTensor.tmul p a x = VertexTensor.tmul p (a * b) x := by
  rw [VertexTensor.smul_tmul, smul_eq_mul, mul_comm]

private theorem inner_sum
    (t : ∀ r, Value N (P.index r) →+ VertexPullback N (P.index r) 1 0)
    (l : ∀ r, VertexPullback N (P.index r) 1 0 →+ VertexPullback N (P.index r) 2 0)
    (hl : ∀ r b x, l r (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M (P.index r) 2 0 1 (by decide) b) x)
    (β : P.U → ℕ) (m : completedModule P N) (n : (P.U → ℕ) → completedModule P N)
    (h : HasTowerSum (fun α ↦ taylorTerm W α (n α)) (fun r ↦ t r (m.val r))) :
    HasTowerSum (fun α ↦ pair_term W α β (n α))
      (fun r ↦ edgeElement P W 2 1 2 β r • l r (t r (m.val r))) := by
  let f : ∀ r, VertexPullback N (P.index r) 1 0 →+ VertexPullback N (P.index r) 2 0 :=
    fun r ↦ AddMonoidHom.mk' (fun z ↦ edgeElement P W 2 1 2 β r • l r z)
      (fun z w ↦ by rw [map_add, smul_add])
  refine towerSum_map h f (fun α ↦ pair_term W α β (n α)) fun α r ↦ ?_
  simp only [f, AddMonoidHom.mk'_apply, taylorTerm, hl, edge_substitution]
  exact right_mul (vertexMap M (P.index r) 2 0).toRingHom
    (edgeElement P W 2 0 1 α r) (edgeElement P W 2 1 2 β r) ((n α).val r)

/-- The two-edge coefficient identity (III.4.3.4.6) is equivalent to the cocycle on
the given vector. Here d and l are pullbacks to 02 and 01, and k applies t to the
coefficients of the 12 pullback. -/
private theorem cocycle_iff (hN : IsProjectiveCartesian M X N)
    (t : ∀ r, Value N (P.index r) →+ VertexPullback N (P.index r) 1 0)
    (d l k : ∀ r, VertexPullback N (P.index r) 1 0 →+ VertexPullback N (P.index r) 2 0)
    (hd : ∀ r b x, d r (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M (P.index r) 2 0 2 (by decide) b) x)
    (hl : ∀ r b x, l r (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M (P.index r) 2 0 1 (by decide) b) x)
    (hk : ∀ r b x, k r (VertexPullback.tmul 0 b x) =
      edgeMap M (P.index r) 2 1 2 (by decide) b • l r (t r x))
    (m : (P.U → ℕ) → completedModule P N)
    (n : (P.U → ℕ) → (P.U → ℕ) → completedModule P N)
    (z : ∀ r, VertexPullback N (P.index r) 1 0)
    (hz : HasTowerSum (fun μ ↦ taylorTerm W μ (m μ)) z)
    (hm : ∀ β, HasTowerSum (fun α ↦ taylorTerm W α (n α β)) (fun r ↦ t r ((m β).val r))) :
    (∀ r, d r (z r) = k r (z r)) ↔ ∀ α β, HasTowerSum (fun μ ↦
      (polynomialScalar (M := M) P (additionCoeff P.coord W μ α β) • m μ).val) (n α β).val := by
  let u := fun (β : P.U → ℕ) (r : ℕ+) ↦ edgeElement P W 2 1 2 β r • l r (t r ((m β).val r))
  have hx := towerSum_map hz d (fun μ ↦ direct_term W μ (m μ)) fun μ r ↦ by
    simp only [taylorTerm, hd, edge_substitution, direct_term]
  have hy := towerSum_map hz k u fun β r ↦ by
    simp only [taylorTerm, hk, edge_substitution, u]
  have hu (β) : HasTowerSum (fun α ↦ pair_term W α β (n α β)) (u β) :=
    inner_sum t l hl β (m β) (fun α ↦ n α β) (hm β)
  exact (show (∀ r, d r (z r) = k r (z r)) ↔ (fun r ↦ d r (z r)) = (fun r ↦ k r (z r))
      from ⟨funext, fun h r ↦ congrFun h r⟩).trans (compare_edges hN m n hx hu hy)

end Cocycle

section Normalization

variable {P : Presentation X} {N : VertexModules M X} {W : DividedBasis M}

private theorem diagonal_edge (W : DividedBasis M) (μ : P.U → ℕ) (hμ : μ ≠ 0) (s : ℕ+) :
    repeatVertex M (P.index s) (edgeElement P W 1 0 1 μ s) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < μ x := by
    by_contra! h
    exact hμ (funext fun x ↦ Nat.eq_zero_of_le_zero (h x))
  let θ := SimplexCategory.σ (n := 0) 0
  refine (Presentation.ringMap_toRing M P.idHom (le_refl s) θ _).trans ?_
  refine (congrArg (P.toRing M 0 s) ?_).trans (map_zero _)
  rw [edgeMonomial_def, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  refine (Taylor.envelopeMap_comp M _ _ _ (lineIdeal_map_le P.coord 1 0 1 x)
    (P.idHom.vertexIdeal_le θ.toOrderHom) (lineIdeal_map_le P.coord 0 0 0 x) ?_ _).trans ?_
  · funext l
    fin_cases l <;> rfl
  · exact Taylor.diagonal_line W _ _ (by intro l; fin_cases l <;> rfl) _ hx

private theorem constant_term (m : (P.U → ℕ) → completedModule P N)
    {z : ∀ r, VertexPullback N (P.index r) 1 0}
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z)
    (r : ℕ+) (s : VertexPullback N (P.index r) 1 0 →+ Value N (P.index r))
    (hs : ∀ b x, s (VertexPullback.tmul 0 b x) = repeatVertex M (P.index r) b • x) :
    s (z r) = (m 0).val r := by
  classical
  refine sw339_42_read_sum s 0 (fun ν ↦ (m ν).val r) (fun μ ↦ ?_) h
  rw [taylorTerm, hs]
  by_cases hμ : μ = 0
  · rw [ite_eq_left hμ, hμ, edgeElement, edgeMonomial_zero, map_one, map_one, one_smul]
  · rw [ite_eq_right hμ, diagonal_edge W μ hμ, zero_smul]

/-- The positive-degree subseries has the given sum after deleting the constant term. -/
private theorem omit_zero {ι : Type} [Fintype ι] {V : ℕ+ → Type} [∀ r, AddCommGroup (V r)]
    (x : (ι → ℕ) → ∀ r, V r) (y : ∀ r, V r) (h : HasTowerSum x (fun r ↦ x 0 r + y r)) :
    HasTowerSum (fun ν : {ν : ι → ℕ // 0 < totalDegree ν} ↦ x ν.val) y := by
  classical
  choose a ha _ using fun r ↦ h r
  let t (r) := (a r).subtype (fun ν ↦ 0 < totalDegree ν)
  let z := fun r ↦ ∑ ν ∈ t r, x ν.val r
  have hz : HasTowerSum (fun ν : {ν : ι → ℕ // 0 < totalDegree ν} ↦ x ν.val) z :=
    fun r ↦ ⟨t r, fun ν hν ↦ ha r ν.val (fun hm ↦ hν (Finset.mem_subtype.mpr hm)), rfl⟩
  have he := fkC_towerSum_unique h (sw339_42_restore_zero x hz)
  have e : y = z := funext fun r ↦ add_left_cancel (congrFun he r)
  exact e.symm ▸ hz

private theorem positive_series
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N)
    (h0 : op 0 = LinearMap.id) (m : completedModule P N)
    (y : ∀ r, VertexPullback N (P.index r) 1 0)
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (op ν m))
      (fun r ↦ VertexPullback.tmul 0 1 (m.val r) + y r)) :
    HasTowerSum (fun ν : {ν : P.U → ℕ // 0 < totalDegree ν} ↦
      taylorTerm W ν.val (op ν.val m)) y := by
  refine omit_zero (fun ν ↦ taylorTerm W ν (op ν m)) y ?_
  have he (r : ℕ+) : taylorTerm W 0 (op 0 m) r = VertexPullback.tmul 0 1 (m.val r) := by
    rw [h0, LinearMap.id_apply, taylorTerm, edgeElement, edgeMonomial_zero, map_one]
  simp only [he]
  exact h

end Normalization

section TaylorIdentities

variable {W : DividedBasis M} {P : Presentation X} {N : VertexModules M X}

/-- The cocycle comparison on the limit detects the finite connection equation at
every order, since each vector at that order lifts to the limit. -/
private theorem integrability_iff (hN : IsProjectiveCartesian M X N)
    (c : ∀ i, Value N i →+ ConnTarget N i)
    (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ i x, t i x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c i x))
    (hs : ∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x)
    (op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N)
    (h : ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (op ν m))
      (fun r ↦ t (P.index r) (m.val r))) :
    (∀ r, Taylor.FlatAt (P.index r) (c (P.index r))) ↔
      ∀ (α β : P.U → ℕ) (m : completedModule P N), HasTowerSum (fun ν ↦
        (polynomialScalar (M := M) P (additionCoeff P.coord W ν α β) • op ν m).val)
        (op α (op β m)).val := by
  choose d l k hd hl hk he using fun r ↦
    Taylor.triangle (P.index r) (c _) (t _) (ht _) (hs _)
  have hc (m : completedModule P N) := cocycle_iff hN (fun r ↦ t (P.index r))
    d l k hd hl hk (fun ν ↦ op ν m) (fun α β ↦ op α (op β m)) _ (h m) (fun β ↦ h (op β m))
  constructor
  · exact fun hflat α β m ↦ (hc m).mp (fun r ↦ (he r).mp (hflat r) (m.val r)) α β
  · intro hi r
    refine (he r).mpr fun x ↦ ?_
    obtain ⟨m, hm⟩ := (completedModule_mod_factorial (P := P) hN r).1 x
    rw [← hm]
    exact (hc m).mpr (fun α β ↦ hi α β m) r

/-- Chart substitution is applied to the sum, so no injectivity condition on
the map of variables is needed. -/
private theorem substitute {Q : Presentation X} (f : Presentation.Hom Q P)
    (m : (P.U → ℕ) → completedModule P N)
    {z : ∀ r, VertexPullback N (P.index r) 1 0}
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (m ν)) z) :
    HasTowerSum (fun (ν : P.U → ℕ) r ↦ VertexPullback.tmul 0
      (ringMap M (f.atLevel (le_refl r)) (𝟙 ⦋1⦌) (edgeElement P W 1 0 1 ν r))
      ((completedChange N f (m ν)).val r))
      (fun r ↦ VertexPullback.change N (f.atLevel (le_refl r)) 1 (z r)) := by
  refine towerSum_map h (fun r ↦ VertexPullback.change N (f.atLevel (le_refl r)) 1) _ ?_
  intro ν r
  rw [taylorTerm, VertexPullback.change_tmul, completedChange_val]

end TaylorIdentities

/-! ### The two constructions on objects -/

section OperatorsToConnection

variable {W : DividedBasis M}

/-- The maps obtained by descent agree on overlaps and under reduction of order. -/
private theorem descended_maps (D : OperatorSystem X W) :
    ∃ t : ∀ i, Value D.N i →+ VertexPullback D.N i 1 0,
      (∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x) ∧
      (∀ {i' i} (f : i' ⟶ i) x, VertexPullback.change D.N f 1 (t i x) =
        t i' (Value.change D.N f x)) ∧
      ∀ (P : Presentation X) (m : completedModule P D.N),
        HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (fun r ↦ t (P.index r) (m.val r)) := by
  choose T hT finite using descend_series D
  choose u ht hs using fun i : ConnIndex X ↦ finite ⟨i.Y, i.U, i.gen⟩ i.r
  let t : ∀ i, Value D.N i →+ VertexPullback D.N i 1 0 := u
  have e (P : Presentation X) (m : completedModule P D.N) (r) :
      t (P.index r) (m.val r) = (T P m).val r := ht (P.index r) m
  refine ⟨t, hs, Taylor.compatible_of_levels t ?_ ?_, fun P m ↦ ?_⟩
  · intro P s r h x
    obtain ⟨m, rfl⟩ := (completedModule_mod_factorial (P := P) D.projective r).1 x
    rw [m.property h, e, e]
    exact (T P m).property h
  · intro P Q f r x
    obtain ⟨m, rfl⟩ := (completedModule_mod_factorial (P := P) D.projective r).1 x
    obtain ⟨z, h₁, h₂⟩ := D.change f m
    have h := fkC_towerSum_unique
      (substitute f (fun ν ↦ D.op P ν m) (hT P m)) h₁
    rw [← completedChange_val, e, e]
    exact congrFun (h.trans (fkC_towerSum_unique h₂ (hT Q (completedChange D.N f m)))) r
  · simp only [e]
    exact hT P m

/-- The identity operator at index zero normalizes the finite maps. -/
private theorem descended_difference (D : OperatorSystem X W)
    (t : ∀ i, Value D.N i →+ VertexPullback D.N i 1 0)
    (h : ∀ (P : Presentation X) (m : completedModule P D.N),
      HasTowerSum (fun ν ↦ taylorTerm W ν (D.op P ν m)) (fun r ↦ t (P.index r) (m.val r)))
    (i : ConnIndex X) :
    ∃ c : Value D.N i →+ ConnTarget D.N i,
      ∀ x, t i x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback D.N i (c x) := by
  let P : Presentation X := ⟨i.Y, i.U, i.gen⟩
  obtain ⟨s, hs⟩ := Taylor.diagonal D.N i
  refine Taylor.difference i (t i) s hs fun x ↦ ?_
  obtain ⟨m, hm⟩ := (completedModule_mod_factorial (P := P) D.projective i.r).1 x
  have he := constant_term (fun ν ↦ D.op P ν m) (h P m) i.r s hs
  rw [(D.family P).zero, LinearMap.id_apply] at he
  exact (congrArg (s.comp (t i)) hm.symm).trans (he.trans hm)

private theorem operators_to_connection (D : OperatorSystem X W) :
    ∃ (B : (ConnSystem.IsProjective M X).FullSubcategory) (φ : D.N ≅ B.obj.N),
      IsTaylorSeries D B.obj φ.hom := by
  obtain ⟨t, hs, hf, ht⟩ := descended_maps D
  choose c hc using descended_difference D t ht
  have hconn := (Taylor.connection_iff c t hc).mpr ⟨hs, hf⟩
  have hi (i : ConnIndex X) : Taylor.FlatAt i (c i) := by
    let P : Presentation X := ⟨i.Y, i.U, i.gen⟩
    exact (integrability_iff D.projective c t hc hs (D.op P) (ht P)).mpr (D.integrable P) i.r
  let C : ConnSystem M X := ⟨D.N, D.projective.2, c, ⟨hconn, hi⟩⟩
  refine ⟨⟨C, D.projective⟩, Iso.refl D.N, ?_⟩
  suffices IsTaylorSeries D C (𝟙 D.N) from this
  intro P m
  simp only [completedMap_id]
  refine positive_series (D.op P) (D.family P).zero m
    (fun r ↦ ConnTarget.toPullback D.N (P.index r) (c _ (m.val r))) ?_
  simp only [← hc]
  exact ht P m

end OperatorsToConnection

section ConnectionToOperators

variable {W : DividedBasis M} {N : VertexModules M X} {P : Presentation X}

private def transport_section (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (hf : ∀ {i' i} (f : i' ⟶ i) x, VertexPullback.change N f 1 (t i x) =
      t i' (Value.change N f x)) (m : completedModule P N) :
    completedPullback P N 1 :=
  ⟨fun r ↦ t _ (m.val r), fun _ _ h ↦ (hf _ _).trans (congrArg _ (m.property h))⟩

/-- Base scalars act term by term. This uses only additivity of a coefficient reader. -/
private theorem scaled_expansion (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (hs : ∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x)
    (m : completedModule P N) (a : (P.U → ℕ) → completedModule P N)
    (h : HasTowerSum (fun ν ↦ taylorTerm W ν (a ν)) (fun r ↦ t _ (m.val r))) (s : S) :
    HasTowerSum (fun ν ↦ taylorTerm W ν (s • a ν)) (fun r ↦ t _ ((s • m).val r)) := by
  let f (r : ℕ+) : VertexPullback N (P.index r) 1 0 →+ VertexPullback N (P.index r) 1 0 :=
    AddMonoidHom.mk' (s • ·) fun _ _ ↦ smul_add _ _ _
  have e (r : ℕ+) : t _ ((s • m).val r) = f r (t _ (m.val r)) := by
    simp only [Submodule.coe_smul, Pi.smul_apply, scalar_smul_value, hs, AlgHom.commutes,
      f, AddMonoidHom.mk'_apply, scalar_smul_pullback]
  simp only [e]
  exact towerSum_map h f _ fun ν r ↦
    (Taylor.scalar_tensor (P.index r) (edgeElement P W 1 0 1 ν r) s ((a ν).val r)).symm

/-- For each coefficient and output order, one additive reader at a fixed higher
order computes all values, including those on sums and scalar multiples. -/
private theorem read_coefficient (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (hs : ∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x)
    (a : completedModule P N → (P.U → ℕ) → completedModule P N)
    (ha : ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (a m ν)) (fun r ↦ t _ (m.val r)))
    (ν : P.U → ℕ) (r : ℕ+) :
    (∃ s : ℕ+, ∀ m : completedModule P N, m.val s = 0 → (a m ν).val r = 0) ∧
    (∀ m n, (a (m + n) ν).val r = (a m ν).val r + (a n ν).val r) ∧
    (∀ (b : S) m, (a (b • m) ν).val r = (b • a m ν).val r) := by
  classical
  obtain ⟨s, _, g, hg⟩ := read_one (P := P) (N := N) (W := W) ν r
  have e (m) : g (t (P.index s) (m.val s)) = (a m ν).val r :=
    sw339_42_read_sum g ν (fun μ ↦ (a m μ).val r) (fun μ ↦ hg μ (a m μ)) (ha m)
  refine ⟨⟨s, fun m hm ↦ ?_⟩, fun m n ↦ ?_, fun b m ↦ ?_⟩
  · rw [← e, hm, map_zero, map_zero]
  · rw [← e, ← e, ← e, Submodule.coe_add, Pi.add_apply, map_add, map_add]
  · exact (e (b • m)).symm.trans (sw339_42_read_sum g ν (fun μ ↦ (b • a m μ).val r)
      (fun μ ↦ hg μ (b • a m μ)) (scaled_expansion t hs m (a m) (ha m) b))

/-- Expand on a chart, using the diagonal for the zeroth operator. -/
private theorem chart_operators (W : DividedBasis M) (hN : IsProjectiveCartesian M X N)
    (c : ∀ i, Value N i →+ ConnTarget N i)
    (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ i x, t i x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c i x))
    (hs : ∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x)
    (hf : ∀ {i' i} (f : i' ⟶ i) x, VertexPullback.change N f 1 (t i x) =
      t i' (Value.change N f x)) (P : Presentation X) :
    ∃ op : (P.U → ℕ) → completedModule P N →ₗ[S] completedModule P N,
      IsOperatorFamily op ∧ IsQuasiNilpotent op ∧
      ∀ m, HasTowerSum (fun ν ↦ taylorTerm W ν (op ν m)) (fun r ↦ t _ (m.val r)) := by
  choose a ha h using fun m : completedModule P N ↦
    taylor_expand (W := W) hN (transport_section t hf m)
  have h' (m : completedModule P N) :
      HasTowerSum (fun ν ↦ taylorTerm W ν (a m ν)) (fun r ↦ t _ (m.val r)) := h m
  have hr := read_coefficient t hs a h'
  let op (ν : P.U → ℕ) : completedModule P N →ₗ[S] completedModule P N :=
    { toFun := fun m ↦ a m ν
      map_add' := fun m n ↦ Subtype.ext (funext fun r ↦ (hr ν r).2.1 m n)
      map_smul' := fun b m ↦ Subtype.ext (funext fun r ↦ (hr ν r).2.2 b m) }
  refine ⟨op, ⟨fun ν r ↦ (hr ν r).1, ?_⟩, ha, h'⟩
  apply LinearMap.ext
  intro m
  refine Subtype.ext (funext fun r ↦ ?_)
  obtain ⟨s, hs'⟩ := Taylor.diagonal N (P.index r)
  exact (constant_term (a m) (h' m) r s hs').symm.trans
    ((congrArg s (ht _ (m.val r))).trans (Taylor.constant _ s hs' _ _))

private theorem connection_to_operators (W : DividedBasis M)
    (B : (ConnSystem.IsProjective M X).FullSubcategory) :
    ∃ (D : OperatorSystem X W) (φ : D.N ≅ B.obj.N), IsTaylorSeries D B.obj φ.hom := by
  obtain ⟨t, ht, hs, hf⟩ := Taylor.transport_maps B.obj
  have hN : IsProjectiveCartesian M X B.obj.N := B.property
  choose op hfamily hdecay h using chart_operators W hN B.obj.conn t ht hs hf
  refine ⟨⟨B.obj.N, hN, op, hfamily, hdecay, ?_, ?_, ?_⟩, Iso.refl B.obj.N, ?_⟩
  · intro P γ f m
    exact product_coefficients f (fun ν ↦ op P ν m) (fun ν ↦ op P ν (f • m))
      (transport_section t hf m) (transport_section t hf (f • m)) (h P m) (h P (f • m))
      (fun r ↦ hs (P.index r) (f.val r) (m.val r)) γ
  · intro P
    exact (integrability_iff hN B.obj.conn t ht hs (op P) (h P)).mp
      (fun r ↦ B.obj.isConn.integrable (P.index r))
  · intro P Q f m
    refine ⟨transport_section t hf (completedChange B.obj.N f m), ?_, h Q _⟩
    have e := substitute f (fun ν ↦ op P ν m) (h P m)
    simp only [hf, ← completedChange_val] at e
    exact e
  · intro P m
    have e := h P m
    simp only [ht] at e
    have he := positive_series (op P) (hfamily P).zero m
      (fun r ↦ ConnTarget.toPullback B.obj.N (P.index r) (B.obj.conn _ (m.val r))) e
    simpa only [Iso.refl_hom, completedMap_id] using he

end ConnectionToOperators

/-! ### Morphisms and the equivalence over the underlying modules -/

section TaylorCorrespondence

variable {W : DividedBasis M} {N' : VertexModules M X}
variable {D E : OperatorSystem X W} {C C' : ConnSystem M X}

private theorem transport_series {φ : D.N ⟶ C.N} (h : IsTaylorSeries D C φ)
    (f : C.N ⟶ N') (P : Presentation X) (m : completedModule P D.N) :
    HasTowerSum (fun ν : {ν : P.U → ℕ // 0 < totalDegree ν} ↦
      taylorTerm W ν.val (completedMap (φ ≫ f) P (D.op P ν.val m))) fun r ↦
        ConnTarget.toPullback N' (P.index r) (ConnTarget.map f (P.index r)
          (C.conn (P.index r) ((completedMap φ P m).val r))) := by
  simp only [← Taylor.natural]
  refine towerSum_map (h P m) (fun r ↦ VertexPullback.map f (P.index r) 1) _ ?_
  intro ν r
  rw [completedMap_comp, taylorTerm, taylorTerm, VertexPullback.map_tmul, completedMap_val f]

private theorem postcompose_series {φ : D.N ⟶ C.N} (h : IsTaylorSeries D C φ) (f : C ⟶ C') :
    IsTaylorSeries D C' (φ ≫ f.hom) := by
  intro P m
  simp only [completedMap_comp, completedMap_val f.hom, f.horizontal]
  simpa only [completedMap_comp, completedMap_val f.hom] using transport_series h f.hom P m

/-- Equality of Taylor series on lifts detects horizontality at each finite order. -/
private theorem horizontal (φ : D.N ≅ C.N) (h : IsTaylorSeries D C φ.hom)
    (f : C.N ⟶ C'.N) (hf : IsTaylorSeries D C' (φ.hom ≫ f)) (i : ConnIndex X)
    (x : Value C.N i) :
    C'.conn i (Value.map f i x) = ConnTarget.map f i (C.conn i x) := by
  let P : Presentation X := ⟨i.Y, i.U, i.gen⟩
  obtain ⟨m, hm⟩ := (completedModule_mod_factorial (P := P) D.projective i.r).1
    (Value.map φ.inv i x)
  have hx : (completedMap φ.hom P m).val i.r = x := by
    refine (completedMap_val _ _ _ _).trans ((congrArg (Value.map φ.hom i) hm).trans ?_)
    rw [← Value.map_comp_apply, Iso.inv_hom_id, Value.map_id_apply]
  have hs := congrFun (fkC_towerSum_unique (hf P m)
    (transport_series h f P m)) i.r
  apply Taylor.injective C'.N i
  have hx' : (completedMap (φ.hom ≫ f) P m).val i.r = Value.map f i x :=
    (congrArg (fun y : completedModule P C'.N ↦ y.val i.r)
      (completedMap_comp φ.hom f P m)).trans ((completedMap_val f P _ i.r).trans
        (congrArg (Value.map f i) hx))
  exact (congrArg (fun y ↦ ConnTarget.toPullback C'.N i (C'.conn i y)) hx'.symm).trans
    (hs.trans (congrArg (fun y ↦ ConnTarget.toPullback C'.N i
      (ConnTarget.map f i (C.conn i y))) hx))

/-- Transport a horizontal map to the coefficient systems. -/
private def lift_morphism {φ : D.N ⟶ C.N} (h : IsTaylorSeries D C φ)
    (ψ : E.N ≅ C.N) (k : IsTaylorSeries E C ψ.hom) : D ⟶ E where
  hom := φ ≫ ψ.inv
  commutes P ν m := by
    let n := completedMap (φ ≫ ψ.inv) P m
    have he : completedMap ψ.hom P n = completedMap φ P m := by
      dsimp only [n]
      rw [← completedMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have a := fkC_towerSum_map ψ.inv W (sw339_42_full h m)
    have b := fkC_towerSum_map ψ.inv W (sw339_42_full k n)
    simp only [← completedMap_comp] at a
    simp only [he, ← completedMap_comp, Iso.hom_inv_id, completedMap_id] at b
    exact congrFun (fkC_taylor_unique W E.projective (E.quasiNilpotent P n)
      (fkC_decays_map _ (D.quasiNilpotent P m)) b a) ν

/-- Two expansions of the same connection give isomorphic operator systems. -/
private def comparison_iso (φ : D.N ≅ C.N) (ψ : E.N ≅ C.N)
    (h : IsTaylorSeries D C φ.hom) (k : IsTaylorSeries E C ψ.hom) : D ≅ E where
  hom := lift_morphism h ψ k
  inv := lift_morphism k φ h
  hom_inv_id := OperatorSystem.Hom.ext (by
    change (φ.hom ≫ ψ.inv) ≫ ψ.hom ≫ φ.inv = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])
  inv_hom_id := OperatorSystem.Hom.ext (by
    change (ψ.hom ≫ φ.inv) ≫ φ.hom ≫ ψ.inv = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

private def operator_functor (A : (ConnSystem.IsProjective M X).FullSubcategory → OperatorSystem X W)
    (u : ∀ B, (A B).N ≅ B.obj.N) (h : ∀ B, IsTaylorSeries (A B) B.obj (u B).hom) :
    (ConnSystem.IsProjective M X).FullSubcategory ⥤ OperatorSystem X W where
  obj := A
  map {B B'} f := lift_morphism (postcompose_series (h B) f.hom) (u B') (h B')
  map_id B := OperatorSystem.Hom.ext (by
    change ((u B).hom ≫ 𝟙 _) ≫ (u B).inv = 𝟙 _
    rw [Category.comp_id, Iso.hom_inv_id])
  map_comp {B B' B''} f g := OperatorSystem.Hom.ext (by
    change ((u B).hom ≫ f.hom.hom ≫ g.hom.hom) ≫ (u B'').inv =
      (((u B).hom ≫ f.hom.hom) ≫ (u B').inv) ≫ ((u B').hom ≫ g.hom.hom) ≫ (u B'').inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- The Taylor construction is fully faithful by uniqueness of coefficients and
essentially surjective by descent of the sum. -/
private theorem connection_equivalence (W : DividedBasis M) :
    ∃ (e : (ConnSystem.IsProjective M X).FullSubcategory ≌ OperatorSystem X W)
      (j : e.functor ⋙ OperatorSystem.forget X W ≅
        (ConnSystem.IsProjective M X).ι ⋙ ConnSystem.forget M X),
      ∀ B, IsTaylorSeries (e.functor.obj B) B.obj (j.hom.app B) := by
  choose A u h using connection_to_operators (X := X) W
  let T := operator_functor A u h
  have hT {B B' : (ConnSystem.IsProjective M X).FullSubcategory} (f : B ⟶ B') :
      (T.map f).hom = ((u B).hom ≫ f.hom.hom) ≫ (u B').inv := rfl
  have : T.Faithful := by
    constructor
    intro B B' f g he
    have he' := congrArg (fun k : T.obj B ⟶ T.obj B' ↦ k.hom) he
    have hf : f.hom.hom = g.hom.hom := (cancel_epi (u B).hom).mp
      ((cancel_mono (u B').inv).mp ((hT f).symm.trans (he'.trans (hT g))))
    exact ObjectProperty.hom_ext _ (ConnSystem.Hom.ext hf)
  have : T.Full := by
    constructor
    intro B B' f₀
    let f : A B ⟶ A B' := f₀
    let v := (u B).inv ≫ f.hom ≫ (u B').hom
    have hv : IsTaylorSeries (A B) B'.obj ((u B).hom ≫ v) := by
      dsimp only [v]
      rw [Iso.hom_inv_id_assoc]
      exact sw339_42_precomp (h B') f
    let g : B ⟶ B' := ObjectProperty.homMk
      (⟨v, horizontal (C' := B'.obj) (u B) (h B) v hv⟩ : ConnSystem.Hom B.obj B'.obj)
    refine ⟨g, OperatorSystem.Hom.ext ((hT g).trans ?_)⟩
    change ((u B).hom ≫ v) ≫ (u B').inv = f.hom
    dsimp only [v]
    rw [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : T.EssSurj := by
    constructor
    intro D
    obtain ⟨B, φ, hφ⟩ := operators_to_connection D
    exact ⟨B, ⟨comparison_iso (u B) φ (h B) hφ⟩⟩
  have : T.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨T.asEquivalence, NatIso.ofComponents
    (F := T ⋙ OperatorSystem.forget X W)
    (G := (ConnSystem.IsProjective M X).ι ⋙ ConnSystem.forget M X) u ?_, h⟩
  intro B B' f
  change (((u B).hom ≫ f.hom.hom) ≫ (u B').inv) ≫ (u B').hom = (u B).hom ≫ f.hom.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TaylorCorrespondence

/-- Paper: Complete Theorem III.4.3.4.2 (Lubin–Tate crystals in terms of the higher operators),
p. 331. To give a finite locally free Lubin–Tate crystal is equivalent to giving a system of
finite projective modules with operators as in (i)–(iii). On modules the equivalence is evaluation
on the charts with one vertex, and the Grothendieck connection of the crystal is the Taylor
series (III.4.3.4.8) of the operators. -/
theorem crystals_equiv_operators (W : DividedBasis M) :
    ∃ (e : (IsLocallyFreeCrystal M X).FullSubcategory ≌ OperatorSystem X W)
      (κ : e.functor ⋙ OperatorSystem.forget X W ≅ (IsLocallyFreeCrystal M X).ι ⋙ evaluation M X),
      ∀ (ℳ : (IsLocallyFreeCrystal M X).FullSubcategory) (C : ConnSystem M X)
        (ψ : C.N ≅ (evaluation M X).obj ℳ.obj), IsDifferenceConnection ℳ.obj C ψ.hom →
          IsTaylorSeries (e.functor.obj ℳ) C (κ.hom.app ℳ ≫ ψ.inv) := by
  obtain ⟨_, _, e, κ, _, he⟩ := crystals_equiv_connections M X
  obtain ⟨t, j, ht⟩ := connection_equivalence (X := X) W
  refine ⟨e.trans t, (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft e.functor j ≪≫ κ,
    fun L C ψ hψ ↦ ?_⟩
  let B := e.functor.obj L
  let u : (t.functor.obj B).N ⟶ B.obj.N := j.hom.app B
  let v : B.obj.N ⟶ (evaluation M X).obj L.obj := κ.hom.app L
  let f : B.obj ⟶ C := ⟨v ≫ ψ.inv, Taylor.horizontal_of_difference L ψ (he L) hψ⟩
  have h : IsTaylorSeries (t.functor.obj B) C (u ≫ v ≫ ψ.inv) := postcompose_series (ht B) f
  have heq : ((𝟙 (t.functor.obj B).N ≫ u ≫ v) ≫ ψ.inv) = u ≫ v ≫ ψ.inv := by
    rw [Category.id_comp, Category.assoc]
  exact heq.symm ▸ h

/-- Paper: Complete Theorem III.4.3.4.2, p. 332. The description is independent of the choice of
the polynomials in Lemma III.4.3.2.1: for two choices there is an equivalence which is the identity
on the underlying modules and preserves the Taylor series. -/
theorem operatorSystem_change_basis (W W' : DividedBasis M) :
    ∃ (e : OperatorSystem X W ≌ OperatorSystem X W')
      (κ : OperatorSystem.forget X W ≅ e.functor ⋙ OperatorSystem.forget X W'),
      ∀ D, HaveSameTaylorSeries D (e.functor.obj D) (κ.hom.app D) := by
  obtain ⟨e, κ, h⟩ := crystals_equiv_operators (X := X) W
  obtain ⟨e', κ', h'⟩ := crystals_equiv_operators (X := X) W'
  refine ⟨e.symm.trans e', sw339_42_comparison e e' κ κ', fun D ↦ ?_⟩
  let ℳ := e.inverse.obj D
  let E := e'.functor.obj ℳ
  let u := (e.counitIso.app D).symm
  let v : D.N ≅ (e.functor.obj ℳ).N := (OperatorSystem.forget X W).mapIso u
  let φ : (e.functor.obj ℳ).N ≅ (evaluation M X).obj ℳ.obj := κ.app ℳ
  let ψ : E.N ≅ (evaluation M X).obj ℳ.obj := κ'.app ℳ
  have hk : (sw339_42_comparison e e' κ κ').hom.app D = (v.hom ≫ φ.hom) ≫ ψ.inv := by
    simp only [sw339_42_comparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]
    rfl
  rw [hk]
  refine sw339_42_same_crystal (D := D) (E := E) ℳ (v ≪≫ φ) ψ fun C i hi ↦ ⟨?_, h' ℳ C i hi⟩
  rw [Iso.trans_hom, Category.assoc]
  exact sw339_42_precomp (h ℳ C i hi) u.hom

/-- Paper: Complete Theorem III.4.3.4.2, p. 332. The identification for two choices of divided
polynomials is canonical, hence compatible with a third choice: the operators are determined by
the Taylor series. -/
theorem sameTaylorSeries_unique {W W' : DividedBasis M} {D : OperatorSystem X W}
    {D₁ D₂ : OperatorSystem X W'} (φ₁ : D.N ≅ D₁.N) (φ₂ : D.N ≅ D₂.N)
    (_h₁ : HaveSameTaylorSeries D D₁ φ₁.hom) (_h₂ : HaveSameTaylorSeries D D₂ φ₂.hom) :
    ∃! e : D₁ ≅ D₂, OperatorSystem.Hom.hom e.hom = φ₁.inv ≫ φ₂.hom := by
  refine ⟨⟨⟨φ₁.inv ≫ φ₂.hom, fkC_commutes φ₁ φ₂ _h₁ _h₂⟩,
    ⟨φ₂.inv ≫ φ₁.hom, fkC_commutes φ₂ φ₁ _h₂ _h₁⟩,
    OperatorSystem.Hom.ext ?_, OperatorSystem.Hom.ext ?_⟩, rfl, fun e he ↦
      Iso.ext (OperatorSystem.Hom.ext he)⟩
  · change (φ₁.inv ≫ φ₂.hom) ≫ φ₂.inv ≫ φ₁.hom = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  · change (φ₂.inv ≫ φ₁.hom) ≫ φ₁.inv ≫ φ₂.hom = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

end OperatorSystems

end Masullo.ADIII.LTCrystals
