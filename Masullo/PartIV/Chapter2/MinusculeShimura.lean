module

public import Masullo.PartIV.Chapter2.ShimuraGroups
import Masullo.PartIV.Chapter2.MinusculeShimura_Imports

/-! Complete IV.2.9.1 (sht:sec:shimura), p. 438. Bounds, points, and the Tate line. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]
local notation "𝕜[" r "]" => AlgebraicClosure (ZMod r)
local notation "W₀[" r "]" => WittVector r 𝕜[r]
local notation "Q₀[" r "]" => FractionRing W₀[r]
local notation "ℤ₀" => 𝓞 ℚ
local notation "S₀" => GlobalDisc ℚ ℚ ℤ₀

/-- Paper: Complete IV.2.9.1, p. 438. Dominant tuple with the ones first.
The parameter d ranges from zero through n. -/
def shimuraMu (n : ℕ) (d : Fin (n+1)) (i : Fin n) : ℤ :=
  if i.val < d.val then 1 else 0

/-- Paper: Complete IV.2.9.1, p. 438. Coordinates of the minuscule bound. -/
theorem shimuraMu_def (d : Fin (n+1)) (i : Fin n) :
    shimuraMu n d i = if i.val < d.val then 1 else 0 := by rfl

/-- Paper: Complete IV.2.9.1, p. 438. In particular the bound admits
only the displayed relative position. -/
theorem shimuraMu_bound (d : Fin (n+1)) :
    LegMinuscule (shimuraMu n d) ∧ ∑ i, shimuraMu n d i = (d.val : ℤ) ∧
      ∀ a, LegBound a (shimuraMu n d) ↔ a = shimuraMu n d := by
  have dominant : Antitone (shimuraMu n d) := by
    intro i j hij
    rw [shimuraMu_def, shimuraMu_def]
    by_cases hj : j.val < d.val
    · rw [ite_eq_left hj, ite_eq_left (lt_of_le_of_lt (Fin.le_def.mp hij) hj)]
    · rw [ite_eq_right hj]
      split <;> decide
  have minuscule : LegMinuscule (shimuraMu n d) := by
    refine ⟨dominant, 0, fun i => ?_⟩
    rw [shimuraMu_def]
    split <;> simp only [zero_add, true_or, or_true]
  refine ⟨minuscule, ?_, fun a => ⟨fun h => h.eq_minuscule minuscule, ?_⟩⟩
  · simp only [shimuraMu_def, Finset.sum_boole, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt_succ d.isLt)]
  · rintro rfl
    exact LegBound.refl dominant

/-- Paper: Complete IV.2.9.1, p. 438. The Newton vector in dominant order.
One common positive iterate of bφ acts on a basis by powers of p. -/
@[expose] def ShtukaDatum.Newton (D : ShtukaDatum p n) (ν : Fin n → ℚ) : Prop :=
  let σ := WittVector.FractionRing.frobenius p 𝕜[p]
  let F := fun x : Fin n → Q₀[p] => (GeneralLinearGroup.toLin D.b).toLinearEquiv (σ ∘ x)
  Antitone ν ∧ ∃ (m : ℕ) (_ : 0 < m) (a : Fin n → ℤ)
    (e : Module.Basis (Fin n) Q₀[p] (Fin n → Q₀[p])),
    ∀ i, F^[m] (e i) = (p : Q₀[p]) ^ a i • e i ∧ ν i * m = a i

/-- Paper: Complete IV.2.9.1, p. 438. Membership in B(GLₙ, μ⁻¹).
The dominant inverse reverses the tuple before negating it.
HasDegree d means ord det b = −d, with the covariant convention. -/
@[expose] def ShtukaDatum.ShimuraAdmissible (D : ShtukaDatum p n) : Prop :=
  D.HasDegree (∑ i, D.μ i) ∧ ∃ ν, D.Newton ν ∧
    (∀ k : Fin n, ∑ i ∈ Finset.Iic k, ν i ≤ ∑ i ∈ Finset.Iic k, -(D.μ i.rev : ℚ)) ∧
    ∑ i, ν i = ∑ i : Fin n, -(D.μ i.rev : ℚ)

/-- Paper: Complete IV.2.9.1, p. 438. The lattice above L determined
by a subspace of L/ξL. The test is on ξx before reduction. -/
@[expose] def flagLattice {O K C : Type} [CommRing O] [CommRing K] [Field C]
    [Algebra O K] (red : O →+* C) (z : Kˣ) (D : Submodule C (Fin n → C)) :
    Set (Fin n → K) :=
  {x | ∃ u : Fin n → O, (z : K) • x = algebraMap O K ∘ u ∧ red ∘ u ∈ D}

section

private theorem submoduleIntervalEquiv {R S M N P : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module R P]
    {σ : R →+* S} [RingHomSurjective σ] (a : M →ₛₗ[σ] N) (ha : Function.Surjective a)
    (j : M →ₗ[R] P) (hj : Function.Injective j) (H : Submodule R P)
    (hH : H ≤ j.range) (hker : a.ker = H.comap j) :
    ∃ e : Submodule S N ≃ {Λ : Submodule R P // H ≤ Λ ∧ Λ ≤ j.range},
      ∀ D, (e D).val = (D.comap a).map j := by
  let forward (D : Submodule S N) : {Λ : Submodule R P // H ≤ Λ ∧ Λ ≤ j.range} :=
    ⟨(D.comap a).map j, fun x hx => by
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (hH hx)
      exact Submodule.mem_map.mpr ⟨u, Submodule.mem_comap.mpr (by
        rw [LinearMap.mem_ker.mp (hker.ge hx)]
        exact D.zero_mem), rfl⟩,
      fun _ hx => by
        obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hx
        exact LinearMap.mem_range_self j u⟩
  let backward (Λ : {Λ : Submodule R P // H ≤ Λ ∧ Λ ≤ j.range}) : Submodule S N :=
    (Λ.val.comap j).map a
  refine ⟨⟨forward, backward, ?_, ?_⟩, fun _ => rfl⟩
  · intro D
    dsimp only [forward, backward]
    rw [Submodule.comap_map_eq_of_injective hj, Submodule.map_comap_eq_of_surjective ha]
  · intro Λ
    apply Subtype.ext
    dsimp only [forward, backward]
    rw [Submodule.comap_map_eq_self (hker.le.trans (Submodule.comap_mono Λ.prop.1)),
      Submodule.map_comap_eq_self Λ.prop.2]

private theorem coordinateReduction_ker {O C : Type} [CommRing O] [Field C]
    {red : O →+* C} {t : O} (ker : RingHom.ker red = Ideal.span {t})
    (a : (Fin n → O) →ₛₗ[red] (Fin n → C)) (ha : ∀ u, a u = red ∘ u)
    (u : Fin n → O) : u ∈ a.ker ↔ ∃ v : Fin n → O, u = t • v := by
  rw [LinearMap.mem_ker, ha]
  constructor
  · intro hu
    have hdvd (i : Fin n) : t ∣ u i := by
      apply Ideal.mem_span_singleton.mp
      rw [← ker, RingHom.mem_ker]
      exact congrFun hu i
    choose v hv using hdvd
    exact ⟨v, funext hv⟩
  · rintro ⟨v, rfl⟩
    have ht : red t = 0 := RingHom.mem_ker.mp (ker.symm ▸ Ideal.mem_span_singleton_self t)
    funext i
    refine (red.map_mul t (v i)).trans ?_
    change red t * red (v i) = 0
    rw [ht, zero_mul]

end

/-- Paper: Complete IV.2.9.1, p. 438. Inverse images give exactly the
intermediate lattices [SW2, Proposition 19.4.2]. The formula for the inverse
exhibits the subspace ξΞ/ξL. -/
theorem flagLattice_correspondence {O K C : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Field C] [Algebra O K] [IsFractionRing O K]
    (red : O →+* C) (surj : Function.Surjective red)
    (t : O) (ht : Irreducible t) (ker : RingHom.ker red = Ideal.span {t})
    (z : Kˣ) (hz : z.val = algebraMap O K t) (n : ℕ) :
    let L := Set.range fun u : Fin n → O => algebraMap O K ∘ u
    ∃ e : Submodule C (Fin n → C) ≃
        {Λ : Submodule O (Fin n → K) // L ⊆ Λ ∧ ∀ x ∈ Λ, z.val • x ∈ L},
      ∀ D, ((e D).val : Set (Fin n → K)) = flagLattice red z D ∧
        ∀ v, v ∈ D ↔ ∃ u : Fin n → O, red ∘ u = v ∧
          (z⁻¹.val : K) • (algebraMap O K ∘ u) ∈ (e D).val := by
  classical
  intro L
  let : RingHomSurjective red := ⟨surj⟩
  let a : (Fin n → O) →ₛₗ[red] (Fin n → C) :=
    { toFun := fun u => red ∘ u
      map_add' := fun u v => funext fun i => red.map_add (u i) (v i)
      map_smul' := fun c u => funext fun i => red.map_mul c (u i) }
  let b : (Fin n → O) →ₗ[O] (Fin n → K) :=
    LinearMap.pi fun i => (Algebra.linearMap O K).comp (LinearMap.proj i)
  let j : (Fin n → O) →ₗ[O] (Fin n → K) := (z⁻¹.val : K) • b
  have hj_apply (u : Fin n → O) : j u = z⁻¹ • b u := rfl
  have hj' (u : Fin n → O) : z • j u = b u := by rw [hj_apply, smul_inv_smul]
  have hparam (u : Fin n → O) : j (t • u) = b u := by
    rw [hj_apply, map_smul]
    have hz' : t • b u = z • b u := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Units.smul_def, hz]
      rfl
    rw [hz', inv_smul_smul]
  have ha : Function.Surjective a := Function.Surjective.piMap (fun _ => surj)
  have hj : Function.Injective j := fun u v eq =>
    Function.Injective.piMap (fun _ => IsFractionRing.injective O K)
      ((hj' u).symm.trans ((congrArg (z • ·) eq).trans (hj' v)))
  have hH : b.range ≤ j.range := by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨t • u, hparam u⟩
  have hker : a.ker = b.range.comap j := by
    ext u
    rw [coordinateReduction_ker ker a (fun _ => rfl), Submodule.mem_comap, LinearMap.mem_range]
    exact ⟨fun ⟨v, eq⟩ => ⟨v, (hparam v).symm.trans (congrArg j eq.symm)⟩,
      fun ⟨v, eq⟩ => ⟨v, hj (eq.symm.trans (hparam v).symm)⟩⟩
  have range_j (x : Fin n → K) : x ∈ j.range ↔ z.val • x ∈ L := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hj' u).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [hj_apply, ← show z • x = b u from hu.symm, inv_smul_smul]⟩
  have equivPred (Λ : Submodule O (Fin n → K)) :
      (b.range ≤ Λ ∧ Λ ≤ j.range) ↔ (L ⊆ Λ ∧ ∀ x ∈ Λ, z.val • x ∈ L) :=
    and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => range_j x
  obtain ⟨e, he⟩ := submoduleIntervalEquiv a ha j hj b.range hH hker
  refine ⟨e.trans (Equiv.subtypeEquivRight equivPred), fun D => ⟨?_, ?_⟩⟩
  · ext x
    change x ∈ (e D).val ↔ x ∈ flagLattice red z D
    rw [he, Submodule.mem_map]
    refine ⟨fun ⟨u, hu, eq⟩ => ⟨u, eq ▸ hj' u, hu⟩, ?_⟩
    rintro ⟨u, eq, hu⟩
    exact ⟨u, hu, by rw [hj_apply, ← show z • x = b u from eq, inv_smul_smul]⟩
  · intro v
    change v ∈ D ↔ ∃ u, a u = v ∧ j u ∈ (e D).val
    rw [he]
    simp only [← Submodule.mem_comap (f := j), Submodule.comap_map_eq_of_injective hj,
      Submodule.mem_comap]
    exact ⟨fun hv => let ⟨u, hu⟩ := ha v; ⟨u, hu, hu.symm ▸ hv⟩,
      fun ⟨_, eq, hu⟩ => eq ▸ hu⟩

section

open Matrix

variable {R Q K : Type} [CommRing R] [CommRing Q] [CommRing K]

-- For an integral matrix A with image the preimage of a summand L modulo t,
-- the inverse flag is ker(A mod t). We compute its stalk ranks by comparing
-- det A with powers of t. Only regularity of t is needed for cancellation.
private theorem localColumns (S : Type) [CommRing S] [IsLocalRing S] [Algebra Q S]
    (M : Type) [AddCommGroup M] [Module Q M] [Module.Finite Q M] [Module.Projective Q M] :
    ∃ (v : Fin (Module.finrank S (S ⊗[Q] M)) → M)
      (b : Module.Basis (Fin (Module.finrank S (S ⊗[Q] M))) S (S ⊗[Q] M)),
      ∀ i, b i = 1 ⊗ₜ[Q] v i := by
  classical
  have hs := Submodule.baseChange_eq_span S (⊤ : Submodule Q M)
  rw [Submodule.baseChange_top, Submodule.map_top, LinearMap.coe_range] at hs
  have := Module.finitePresentation_of_projective S (S ⊗[Q] M)
  obtain ⟨κ, v, b, hb⟩ := Module.exists_basis_of_span_of_flat (TensorProduct.mk Q S M 1) hs.symm
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite κ
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  exact ⟨v ∘ e.symm, b.reindex e, fun i => (b.reindex_apply e i).trans (hb _)⟩

private theorem summandData {L : Submodule Q (Fin n → Q)} (h : IsComplemented L) :
    Module.Finite Q L ∧ Module.Projective Q L := by
  obtain ⟨T, hT⟩ := h
  exact ⟨Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective hT),
    Module.Projective.of_split _ _ (Submodule.projectionOnto_comp_subtype hT)⟩

-- A basis adapted to a summand at a prime can be chosen from global sections.
private theorem adaptedBasis (S : Type) [CommRing S] [IsLocalRing S] [Algebra Q S]
    (L : Submodule Q (Fin n → Q)) (h : IsComplemented L) :
    ∃ (y : Fin n → Fin n → Q) (d : Module.Basis (Fin n) S (Fin n → S)),
      (∀ i, d i = algebraMap Q S ∘ y i) ∧
      ∀ j : Fin n, j.val < Module.finrank S (S ⊗[Q] L) → y j ∈ L := by
  classical
  obtain ⟨T, ht⟩ := h
  obtain ⟨hL, pL⟩ := summandData (L := L) ⟨_, ht⟩
  obtain ⟨hT, pT⟩ := summandData (L := T) ⟨_, ht.symm⟩
  obtain ⟨u, b, hb⟩ := localColumns (Q := Q) S L
  obtain ⟨v, c, hc⟩ := localColumns (Q := Q) S T
  let k := Module.finrank S (S ⊗[Q] L)
  let m := Module.finrank S (S ⊗[Q] T)
  let e := L.prodEquivOfIsCompl T ht
  let g := ((TensorProduct.prodRight Q S S L T).symm.trans (LinearEquiv.baseChange Q S _ _ e)).trans
    (TensorProduct.piScalarRight Q S S (Fin n))
  have card : k + m = n := by
    simpa only [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] using
      (Module.finrank_eq_card_basis ((b.prod c).map g)).symm
  let a : (Fin k ⊕ Fin m) ≃ Fin n := finSumFinEquiv.trans (finCongr card)
  let w : (Fin k ⊕ Fin m) → L × T := Sum.elim (fun i => (u i, 0)) (fun i => (0, v i))
  let d := ((b.prod c).map g).reindex a
  have hd (i) : d i = algebraMap Q S ∘ e (w (a.symm i)) := by
    have he (j) : (b.prod c) j = TensorProduct.prodRight Q S S L T (1 ⊗ₜ[Q] w j) := by
      rw [TensorProduct.prodRight_tmul, Module.Basis.prod_apply]
      cases j <;> simp only [w, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, hb, hc, TensorProduct.tmul_zero]
    simp only [d, Module.Basis.reindex_apply, Module.Basis.map_apply, he, g,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, mul_one, Function.comp_def]
  refine ⟨fun i => e (w (a.symm i)), d, hd, fun j hj => ?_⟩
  have hj' : a.symm j = Sum.inl (⟨j.val, hj⟩ : Fin k) := by
    apply a.symm_apply_eq.mpr
    exact Fin.ext rfl
  change e (w (a.symm j)) ∈ L
  rw [hj']
  simpa only [w, Sum.elim_inl, e, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero,
    add_zero] using (u ⟨j.val, hj⟩).prop

private theorem adaptedColumns (r : R →+* Q) (hr : Function.Surjective r)
    (L : Submodule Q (Fin n → Q)) (h : IsComplemented L) (x : PrimeSpectrum Q) :
    ∃ P : Matrix (Fin n) (Fin n) R, IsUnit (algebraMap Q (Localization.AtPrime x.asIdeal)
      (r P.det)) ∧ ∀ j : Fin n, j.val < Module.rankAtStalk L x → r ∘ P.col j ∈ L := by
  classical
  let S := Localization.AtPrime x.asIdeal
  obtain ⟨y, d, hd, hy⟩ := adaptedBasis S L h
  choose P hP using fun i j => hr (y j i)
  refine ⟨Matrix.of P, ?_, ?_⟩
  · simp only [RingHom.map_det, RingHom.mapMatrix_apply]
    have he : ((Matrix.of P).map r).map (algebraMap Q S) = (Pi.basisFun S (Fin n)).toMatrix d := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, hP, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr, hd, Function.comp_apply]
    rw [he, ← Module.Basis.det_apply]
    exact (Pi.basisFun S (Fin n)).isUnit_det d
  · intro j hj
    rw [Module.rankAtStalk_eq_finrank_tensorProduct] at hj
    rw [show r ∘ (Matrix.of P).col j = y j from funext fun i => hP i j]
    exact hy j hj

private theorem splitRanks (a : Module.End Q (Fin n → Q)) (h : IsComplemented a.range) :
    IsComplemented a.ker ∧ ∀ x : PrimeSpectrum Q,
      Module.rankAtStalk a.ker x + Module.rankAtStalk a.range x = n := by
  obtain ⟨hf, hp⟩ := summandData h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property a.rangeRestrict LinearMap.id
    a.surjective_rangeRestrict
  have hsec (x : a.range) : a (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let π := (LinearMap.id - s.comp a.rangeRestrict).codRestrict a.ker fun x =>
    LinearMap.mem_ker.mpr (by simp only [LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, hsec, LinearMap.rangeRestrict,
      LinearMap.codRestrict_apply, sub_self])
  have hk : IsComplemented a.ker := ⟨_, LinearMap.isCompl_of_proj (f := π) fun x => by
    have he : a.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp x.prop)
    apply Subtype.ext
    simp only [π, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, he, map_zero, sub_zero]⟩
  obtain ⟨hkf, hkp⟩ := summandData hk
  let e : (a.ker × a.range) ≃ₗ[Q] (Fin n → Q) :=
    { a.ker.subtype.coprod s with
      invFun := fun x => (π x, a.rangeRestrict x)
      left_inv := by
        rintro ⟨u, v⟩
        have he : a.rangeRestrict (u.val + s v) = v := Subtype.ext (by
          exact (map_add a _ _).trans (by rw [LinearMap.mem_ker.mp u.prop, zero_add, hsec]))
        apply Prod.ext _ he
        apply Subtype.ext
        exact (congrArg (fun w => u.val + s v - s w) he).trans (add_sub_cancel_right _ _)
      right_inv := fun x => sub_add_cancel x (s (a.rangeRestrict x)) }
  refine ⟨hk, fun x => ?_⟩
  have : Nontrivial Q := x.nontrivial
  have hh := Module.rankAtStalk_eq_of_equiv e
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_eq_finrank_of_free (M := Fin n → Q),
    Module.finrank_fin_fun] at hh
  exact congrFun hh x

private theorem orderBound (t : R) (ht : IsRegular t) (r : R →+* Q) (hz : r t = 0)
    {m k : ℕ} {a : R} (ha : IsUnit (r a)) [Nontrivial Q]
    (hd : t ^ k ∣ t ^ m * a) : k ≤ m := by
  by_contra! h
  obtain ⟨b, hb⟩ := (pow_dvd_pow t h).trans hd
  rw [pow_succ, mul_assoc] at hb
  have he := (ht.pow m).left hb
  rw [he, map_mul, hz, zero_mul] at ha
  exact not_isUnit_zero ha

-- Scaling the columns outside the image by t makes the whole matrix lift through A.
private theorem imageBound (t : R) (ht : IsRegular t) (r : R →+* Q)
    (hr : Function.Surjective r) (hz : r t = 0)
    (A : Matrix (Fin n) (Fin n) R) (d : ℕ) (hd : Associated A.det (t ^ d))
    (L : Submodule Q (Fin n → Q)) (hc : IsComplemented L)
    (hl : ∀ u, r ∘ u ∈ L ↔ ∃ v, A *ᵥ v = u)
    (x : PrimeSpectrum Q) (k : ℕ) (hsum : k + Module.rankAtStalk L x = n) : d ≤ k := by
  let q := (algebraMap Q (Localization.AtPrime x.asIdeal)).comp r
  have hq : q t = 0 := by rw [RingHom.comp_apply, hz, map_zero]
  obtain ⟨P, hP, hmem⟩ := adaptedColumns r hr L hc x
  let c (j : Fin n) := if j.val < Module.rankAtStalk L x then 1 else t
  have hv (j) : ∃ v, A *ᵥ v = c j • P.col j := by
    apply (hl _).mp
    dsimp only [c]
    split
    · rename_i hj
      rw [one_smul]
      exact hmem j hj
    · rw [show r ∘ (t • P.col j) = 0 by
        ext i; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
          hz, zero_mul, Pi.zero_apply]]
      exact L.zero_mem
  choose V hV using hv
  have eq : A * (Matrix.of V)ᵀ = Matrix.of fun i j => c j * P i j :=
    Matrix.ext fun i j => congrFun (hV j) i
  have hc' : ∏ j, c j = t ^ k := by
    simp only [c, Finset.prod_ite, Finset.prod_const, one_pow, one_mul,
      Fin.card_filter_val_lt]
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin n => j.val < Module.rankAtStalk L x)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hcard
    congr 1
    omega
  apply orderBound t ht q hq hP
  rw [← hc', ← Matrix.det_mul_row, ← eq, Matrix.det_mul]
  exact hd.symm.dvd.trans (dvd_mul_right _ _)

-- In the opposite direction, lifting the kernel basis produces k columns
-- of A * P divisible by t. The determinant of P stays a unit at the chosen prime.
private theorem matrixRank (t : R) (ht : IsRegular t) (r : R →+* Q)
    (hr : Function.Surjective r) (hz : r t = 0)
    (ker : ∀ a, r a = 0 → t ∣ a)
    (A : Matrix (Fin n) (Fin n) R) (d : ℕ)
    (hd : Associated A.det (t ^ d))
    (L : Submodule Q (Fin n → Q)) (hc : IsComplemented L)
    (hl : ∀ u, r ∘ u ∈ L ↔ ∃ v, A *ᵥ v = u)
    (a : Module.End Q (Fin n → Q)) (ha : ∀ u, a (r ∘ u) = r ∘ (A *ᵥ u)) :
    IsComplemented a.ker ∧ ∀ x : PrimeSpectrum Q, Module.rankAtStalk a.ker x = d := by
  have he : a.range = L := by
    ext y
    obtain ⟨u, rfl⟩ : ∃ u, r ∘ u = y := Function.Surjective.piMap (fun _ => hr) y
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨w, rfl⟩ : ∃ w, r ∘ w = v := Function.Surjective.piMap (fun _ => hr) v
      rw [← hv, ha, hl]
      exact ⟨_, rfl⟩
    · intro hu
      obtain ⟨v, rfl⟩ := (hl u).mp hu
      exact ⟨_, ha v⟩
  obtain ⟨hk, hs⟩ := splitRanks a (he.symm ▸ hc)
  rw [he] at hs
  refine ⟨hk, fun x => ?_⟩
  have hsum := hs x
  let q := (algebraMap Q (Localization.AtPrime x.asIdeal)).comp r
  have hq : q t = 0 := by rw [RingHom.comp_apply, hz, map_zero]
  apply le_antisymm
  · obtain ⟨P, hP, hmem⟩ := adaptedColumns r hr a.ker hk x
    let c (j : Fin n) := if j.val < Module.rankAtStalk a.ker x then t else 1
    have hv (i j) : c j ∣ (A * P) i j := by
      dsimp only [c]
      split
      · rename_i hj
        have h := LinearMap.mem_ker.mp (hmem j hj)
        rw [ha] at h
        exact ker _ (congrFun h i)
      · exact one_dvd _
    choose V hV using hv
    have eq : A * P = Matrix.of fun i j => c j * Matrix.of V i j := Matrix.ext hV
    apply orderBound t ht q hq hP
    rw [← (hd.mul_right P.det).dvd_iff_dvd_right, ← Matrix.det_mul, eq, Matrix.det_mul_row]
    simp only [c, Finset.prod_ite, Finset.prod_const, Fin.card_filter_val_lt, one_pow,
      mul_one, min_eq_right (show Module.rankAtStalk a.ker x ≤ n by omega)]
    exact dvd_mul_right _ _
  · exact imageBound t ht r hr hz A d hd L hc hl x _ hsum

-- The determinant modification is a line with relative position d.
private theorem detChart {Y : LegCurve p} {D : ShtukaDatum p n} {Z : LegTest p}
    (y : LocalShtukaChart Y D Z) (d : Fin (n+1)) (bound : D.μ = shimuraMu n d) :
    ∃ (E : ShtukaDatum p 1) (z : LocalShtukaChart Y E Z),
      E.μ = (fun _ => (d.val : ℤ)) ∧ z.β = GeneralLinearGroup.scalar _ y.β.det := by
  let E : ShtukaDatum p 1 :=
    ⟨GeneralLinearGroup.scalar _ D.b.det, fun _ => (d.val : ℤ), fun _ _ _ => le_rfl⟩
  refine ⟨E, ⟨GeneralLinearGroup.scalar _ y.β.det, ?_, ?_⟩, rfl, rfl⟩
  · have he := congrArg GeneralLinearGroup.det y.descent
    rw [map_mul, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det] at he
    dsimp only [E]
    rw [GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul, he]
  · intro W hW f
    obtain ⟨a, U, V, ha, hA⟩ := y.bound W hW f
    have he := congrArg GeneralLinearGroup.det hA
    rw [map_mul, map_mul, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det,
      GeneralLinearGroup.map_det, GeneralLinearGroup.map_det] at he
    have hd : (legDiagonal W.uniformizer a).det = W.uniformizer ^ (d.val : ℤ) := by
      rw [bound] at ha
      rw [(shimuraMu_bound d).2.2 a |>.mp ha]
      apply Units.ext
      change (Matrix.diagonal (fun i => (W.uniformizer ^ shimuraMu n d i).val)).det = _
      simp only [Matrix.det_diagonal, shimuraMu_def, apply_ite, zpow_one, zpow_zero,
        Units.val_one, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, Fin.card_filter_val_lt,
        min_eq_right (Nat.le_of_lt_succ d.isLt), zpow_natCast, Units.val_pow_eq_pow_val]
    refine ⟨E.μ, GeneralLinearGroup.scalar _ U.det, GeneralLinearGroup.scalar _ V.det,
      LegBound.refl E.dominant, ?_⟩
    have he' : legDiagonal W.uniformizer E.μ =
        GeneralLinearGroup.scalar _ (W.uniformizer ^ (d.val : ℤ)) := by
      apply Units.ext
      rfl
    rw [he', GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar,
      GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul, ← map_mul, he, hd]

-- The two shifts of the determinant give integral multipliers u and v
-- for t⁻ᵈ det A and its inverse, respectively.
private theorem detOrders (q : R →+* K) (hq : Function.Injective q) (t : R)
    (z : Kˣ) (hz : z.val = q t) (b : Kˣ) (d : ℕ) (a : R) (ha : q a = b.val)
    (lo : ∃ u, (z ^ (-(d : ℤ))).val * b.val = q u)
    (hi : ∃ v, q t = (z ^ (-((d : ℤ) - 1))).val * (b.val * q v)) :
    Associated a (t ^ d) := by
  obtain ⟨u, hu⟩ := lo
  obtain ⟨v, hv⟩ := hi
  rw [neg_sub, sub_eq_add_neg, _root_.zpow_add, zpow_one, Units.val_mul, mul_assoc, ← hz] at hv
  have huv : u * v = 1 := hq (by
    rw [map_mul, ← hu, map_one, mul_assoc]
    exact z.isUnit.mul_right_inj.mp (hv.symm.trans (mul_one _).symm))
  apply Associated.symm
  refine ⟨⟨u, v, huv, (mul_comm _ _).trans huv⟩, hq ?_⟩
  change q (t ^ d * u) = q a
  rw [map_mul, map_pow, ← hz, ← hu, ha, _root_.zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val,
    ← mul_assoc, Units.mul_inv, one_mul]

private theorem integralMatrix (q : R →+* K) (hq : Function.Injective q)
    (r : R →+* Q) (B : GL (Fin n) K) (L : Submodule Q (Fin n → Q))
    (hL : ∀ y, (∃ x, y = B.val *ᵥ (q ∘ x)) ↔ ∃ x, y = q ∘ x ∧ r ∘ x ∈ L) :
    ∃ A : Matrix (Fin n) (Fin n) R, A.map q = B.val ∧
      ∀ u, r ∘ u ∈ L ↔ ∃ v, A *ᵥ v = u := by
  classical
  have hcol (j : Fin n) : ∃ x, B.val.col j = q ∘ x := by
    obtain ⟨x, hx, _⟩ := (hL _).mp ⟨Pi.single j 1, rfl⟩
    rw [show q ∘ Pi.single j 1 = Pi.single j 1 by
      ext i; simp only [Function.comp_apply, Pi.single_apply, apply_ite q, map_one, map_zero],
      Matrix.mulVec_single_one] at hx
    exact ⟨x, hx⟩
  choose P hP using hcol
  let A := (Matrix.of P)ᵀ
  have hA : A.map q = B.val := Matrix.ext fun i j => (congrFun (hP j) i).symm
  have hmap (v) : q ∘ (A *ᵥ v) = B.val *ᵥ (q ∘ v) :=
    (funext fun i => q.map_mulVec A v i).trans (by rw [hA])
  refine ⟨A, hA, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := (hL _).mpr ⟨u, rfl, hu⟩
    exact ⟨v, Function.Injective.piMap (fun _ => hq) ((hmap v).trans hv.symm)⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw, hm⟩ := (hL _).mp ⟨v, hmap v⟩
    rwa [show A *ᵥ v = w from Function.Injective.piMap (fun _ => hq) hw]

-- If B x is integral, t B x lifts through A because it reduces to zero in L.
-- Conversely a kernel vector gives divisibility of every coordinate of A u.
private theorem inverseTest (q : R →+* K) (r : R →+* Q)
    (t : R) (ker : ∀ a, r a = 0 ↔ t ∣ a) (B : GL (Fin n) K)
    (A : Matrix (Fin n) (Fin n) R) (hA : A.map q = B.val)
    (L : Submodule Q (Fin n → Q)) (hl : ∀ u, r ∘ u ∈ L ↔ ∃ v, A *ᵥ v = u)
    (z : Kˣ) (hz : z.val = q t) (x : Fin n → K) :
    (∀ i, (B.val *ᵥ x) i ∈ Set.range q) ↔
      ∃ u, z.val • x = q ∘ u ∧ r ∘ u ∈ (A.map r).mulVecLin.ker := by
  have he (u) : z.val • x = q ∘ u ↔ z.val • (B.val *ᵥ x) = q ∘ (A *ᵥ u) := by
    have hi : Function.Injective (fun x => B.val *ᵥ x) :=
      (GeneralLinearGroup.toLin B).toLinearEquiv.injective
    rw [← hi.eq_iff, Matrix.mulVec_smul, ← hA, ← show q ∘ (A *ᵥ u) =
      A.map q *ᵥ (q ∘ u) from funext fun i => q.map_mulVec A u i]
  have hk (u) : r ∘ u ∈ (A.map r).mulVecLin.ker ↔ ∀ i, t ∣ (A *ᵥ u) i := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← show r ∘ (A *ᵥ u) =
      A.map r *ᵥ (r ∘ u) from funext fun i => r.map_mulVec A u i, funext_iff]
    simp only [Function.comp_apply, Pi.zero_apply, ker]
  constructor
  · intro h
    choose v hv using h
    have ht : r t = 0 := (ker t).mpr dvd_rfl
    obtain ⟨u, hu⟩ := (hl (t • v)).mp (by
      rw [show r ∘ (t • v) = 0 by ext i; simp [ht]]
      exact L.zero_mem)
    refine ⟨u, (he u).mpr ?_, (hk u).mpr ?_⟩
    · rw [hu, hz]
      ext i
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hv]
    · rw [hu]
      exact fun i => ⟨v i, rfl⟩
  · rintro ⟨u, hu, h⟩ i
    obtain ⟨v, hv⟩ := (hk u).mp h i
    have hh := congrFun ((he u).mp hu) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hv, map_mul, ← hz] at hh
    exact ⟨v, z.isUnit.mul_right_inj.mp hh.symm⟩

private theorem scalarLine (b : Kˣ) (v : Fin 1 → K) :
    (GeneralLinearGroup.toLin (GeneralLinearGroup.scalar _ b)).toLinearEquiv v 0 =
      b.val * v 0 := by
  change Matrix.mulVec (Matrix.scalar (Fin 1) b.val) v 0 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq]

end

/-- Paper: Complete IV.2.9.1, p. 438. In families the inverse
modification gives a direct summand of rank d v-locally. This is
the inverse-lattice version of the flag in §IV.2.8.2. -/
theorem family_inverse_flag {Y : LegCurve p} {D : ShtukaDatum p n} {Z : LegTest p}
    (y : LocalShtukaChart Y D Z) (d : Fin (n+1)) (bound : D.μ = shimuraMu n d) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      let I := Ideal.span {W.inc W.ξ}
      let Q := W.R ⧸ I
      let B := (GeneralLinearGroup.toLin (map (f.punct.comp (Y.expand Z)) y.β)).toLinearEquiv
      ∃ N : Submodule Q (Fin n → Q), IsComplemented N ∧ Module.Finite Q N ∧
        (∀ x : PrimeSpectrum Q, Module.rankAtStalk (R := Q) N x = d.val) ∧
        ∀ x : Fin n → W.K, (∀ i, B x i ∈ Set.range (algebraMap W.R W.K)) ↔
          ∃ u : Fin n → W.R, W.uniformizer.val • x = algebraMap W.R W.K ∘ u ∧
            Ideal.Quotient.mk I ∘ u ∈ N := by
  obtain ⟨E, z, hE, hz⟩ := detChart y d bound
  obtain ⟨V, hV, h⟩ := minuscule_flag y 0 (by
    intro i
    rw [bound, shimuraMu_def]
    split <;> simp)
  -- The image at shift d is integral. At shift d - 1 it contains t times the lattice.
  obtain ⟨U, hU, lo⟩ := minuscule_flag z d.val (by rw [hE]; exact fun _ => Or.inl rfl)
  obtain ⟨T, hT, hi⟩ := minuscule_flag z (d.val - 1) (by
    rw [hE]; exact fun _ => Or.inr (sub_add_cancel _ _).symm)
  refine ⟨V ⊓ (U ⊓ T), Y.v.intersection_covering hV (Y.v.intersection_covering hU hT), ?_⟩
  intro W f hf I Q B
  let t := W.inc W.ξ
  let q := algebraMap W.R W.K
  let r := Ideal.Quotient.mk I
  let G := map (f.punct.comp (Y.expand Z)) y.β
  have hq : Function.Injective q := IsLocalization.injective W.K
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp W.parameter))
  have ker (a) : r a = 0 ↔ t ∣ a := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have ht := (ker t).mpr dvd_rfl
  obtain ⟨L, hc, hL⟩ := h W f hf.1
  simp only [neg_zero, zpow_zero, Units.val_one, one_smul] at hL
  obtain ⟨A, hA, hl⟩ := integralMatrix q hq r G L hL
  have hdet : Associated A.det (t ^ d.val) := by
    have he : map (f.punct.comp (Y.expand Z)) z.β =
        GeneralLinearGroup.scalar _ G.det := by
      dsimp only [G]
      rw [hz, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_det]
    refine detOrders q hq t W.uniformizer rfl G.det d.val A.det ?_ ?_ ?_
    · exact (q.map_det A).trans (congrArg Matrix.det hA)
    · obtain ⟨_, _, hu⟩ := lo W f hf.2.1
      rw [he] at hu
      obtain ⟨u, hu, _⟩ := (hu _).mp ⟨fun _ => 1, rfl⟩
      have e := congrFun hu 0
      simp only [Pi.smul_apply, smul_eq_mul, scalarLine, Function.comp_apply, map_one, mul_one] at e
      exact ⟨_, e⟩
    · obtain ⟨N, _, hv⟩ := hi W f hf.2.2
      rw [he] at hv
      obtain ⟨v, hv⟩ := (hv _).mpr ⟨fun _ => t, rfl, by
        exact (show r ∘ (fun _ : Fin 1 => t) = 0 from funext fun _ => ht).symm ▸ N.zero_mem⟩
      have e := congrFun hv 0
      simp only [Pi.smul_apply, smul_eq_mul, scalarLine, Function.comp_apply] at e
      exact ⟨_, e⟩
  obtain ⟨hk, hr⟩ := matrixRank t W.parameter r (Ideal.Quotient.mk_surjective) ht
    (fun a => (ker a).mp) A d.val hdet L hc hl (A.map r).mulVecLin
    (fun u => funext fun i => (r.map_mulVec A u i).symm)
  exact ⟨_, hk, (summandData hk).1, hr, inverseTest q r t ker G A hA L hl W.uniformizer rfl⟩

/-- Paper: Complete IV.2.9.1, p. 438. A smooth affinoid chart over
breve ℚₚ. We use a flat, topologically finite type integral model,
and the infinitesimal lifting criterion on the generic fibre. Bounded
maps on integral models may acquire a common denominator after lifting.
Deviation: smooth rigid spaces are specified by their affinoid charts. -/
structure SmoothPeriodChart (p : ℕ) [Fact p.Prime] where
  A : Type
  [ring : CommRing A]
  [nontrivial : Nontrivial A]
  coeff : W₀[p] →+* A
  regular : IsRegular (p : A)
  complete : IsAdicComplete (Ideal.span {(p : A)}) A
  finiteType : ∃ s : Finset A, ∀ x : A, ∃ y ∈ Subring.closure
    (Set.range coeff ∪ (s : Set A)), (p : A) ∣ x - y
  lift {B : Type} [CommRing B] (b : W₀[p] →+* B) (ht : IsRegular (p : B))
      (hc : IsAdicComplete (Ideal.span {(p : B)}) B)
      (hft : ∃ s : Finset B, ∀ x : B, ∃ y ∈ Subring.closure
        (Set.range b ∪ (s : Set B)), (p : B) ∣ x - y)
      (I : Ideal B) (hi : I ^ 2 = ⊥) (hreg : IsRegular (p : B ⧸ I))
      (q : Localization.Away (p : B) →+* Localization.Away (p : B ⧸ I))
      (hq : q.comp (algebraMap B _) = (algebraMap (B ⧸ I) _).comp (Ideal.Quotient.mk I))
      (f : A →+* Localization.Away (p : B ⧸ I))
      (hf : f.comp coeff = (q.comp (algebraMap B _)).comp b)
      (hb : ∃ r : ℕ, ∀ x, (p : Localization.Away (p : B ⧸ I)) ^ r * f x ∈
        Set.range (algebraMap (B ⧸ I) _)) :
    ∃ g : A →+* Localization.Away (p : B), q.comp g = f ∧
      g.comp coeff = (algebraMap B _).comp b ∧
      ∃ r : ℕ, ∀ x, (p : Localization.Away (p : B)) ^ r * g x ∈ Set.range (algebraMap B _)

attribute [instance] SmoothPeriodChart.ring SmoothPeriodChart.nontrivial

/-- Paper: Complete IV.2.9.1, p. 438. A cover of the diamond by open
smooth affinoids. The test plus rings are integrally closed. -/
structure SmoothPeriodAtlas {Y : LegCurve p} (S : Sheaf Y.v (Type 1)) where
  I : Type 1
  chart : I → SmoothPeriodChart p
  app (i) (Z : LegTest p) (f : (chart i).A →+* Z.O)
    (_ : f.comp (chart i).coeff = (WittVector.fontaineTheta Z.O p).comp
      (WittVector.map Z.residue)) : S.obj.obj (op Z)
  mono (i Z f g h k) : app i Z f h = app i Z g k → f = g
  natural (i Z f h) {W} (a : LegMap W Z) (k) :
    S.obj.map a.arrow.op (app i Z f h) = app i W (a.plus.comp f) k
  opens (i Z) (x : S.obj.obj (op Z)) :
    LegOpen (Z := Z) (fun W a => ∃ f h, app i W f h = S.obj.map a.op x)
  cover (Z : LegTest p) (_ : Z.Geometric) (x : S.obj.obj (op Z)) :
    ∃ i f h, app i Z f h = x

section MinusculeCriterion

-- For a decreasing zero / minus-one tuple, dominance at fixed total
-- is equivalent to the two endpoint bounds, including in rank zero.
private theorem minusculeDominance {ν v : Fin n → ℚ} (hν : Antitone ν)
    (hv : Antitone v) (h01 : ∀ i, v i = 0 ∨ v i = -1) (hs : ∑ i, ν i = ∑ i, v i) :
    (∀ k, ∑ i ∈ Finset.Iic k, ν i ≤ ∑ i ∈ Finset.Iic k, v i) ↔
    ∀ i, -1 ≤ ν i ∧ ν i ≤ 0 := by
  constructor
  · intro h i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have h0 : Finset.Iic (0 : Fin (n + 1)) = {0} := by
        ext j
        rw [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
      have htop := h 0
      rw [h0, Finset.sum_singleton, Finset.sum_singleton] at htop
      let k := Fin.last n
      have hpre : ∑ j ∈ Finset.univ.erase k, ν j ≤ ∑ j ∈ Finset.univ.erase k, v j := by
        by_cases hn : n = 0
        · have hempty : Finset.univ.erase k = ∅ := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
              not_ne_iff]
            exact Fin.ext (by simp only [k, Fin.val_last]; omega)
          rw [hempty, Finset.sum_empty, Finset.sum_empty]
        · let l : Fin (n + 1) := ⟨n - 1, by omega⟩
          have hset : Finset.univ.erase k = Finset.Iic l := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iic, Fin.le_def,
              Ne, Fin.ext_iff, k, Fin.val_last, l]
            omega
          rw [hset]
          exact h l
      rw [← Finset.sum_erase_add _ ν (Finset.mem_univ k),
        ← Finset.sum_erase_add _ v (Finset.mem_univ k)] at hs
      have hk : v k ≤ ν k := by linarith only [hs, hpre]
      refine ⟨le_trans ?_ (hk.trans (hν (Fin.le_last i))),
        (hν (Fin.zero_le i)).trans (htop.trans ?_)⟩
      · rcases h01 k with h | h <;> norm_num [h]
      · rcases h01 0 with h | h <;> norm_num [h]
  · intro h k
    rcases h01 k with hk | hk
    · exact Finset.sum_le_sum fun i hi =>
        (h i).2.trans (hk ▸ hv (Finset.mem_Iic.mp hi))
    · have hc : ∑ i ∈ (Finset.Iic k)ᶜ, v i ≤ ∑ i ∈ (Finset.Iic k)ᶜ, ν i := by
        apply Finset.sum_le_sum
        intro i hi
        have hki := lt_of_not_ge (fun e => Finset.mem_compl.mp hi (Finset.mem_Iic.mpr e))
        exact (hv hki.le).trans (hk.symm ▸ (h i).1)
      rw [← Finset.sum_add_sum_compl (Finset.Iic k) ν,
        ← Finset.sum_add_sum_compl (Finset.Iic k) v] at hs
      linarith only [hc, hs]

private theorem minusculeNumerics (D : ShtukaDatum p n) (d : Fin (n+1))
    (hμ : D.μ = shimuraMu n d) {ν : Fin n → ℚ} (hn : Antitone ν)
    (m : ℕ) (hm : 0 < m) (a : Fin n → ℤ) (he : ∀ i, ν i * m = a i) :
    ((∀ k : Fin n, ∑ i ∈ Finset.Iic k, ν i ≤ ∑ i ∈ Finset.Iic k, -(D.μ i.rev : ℚ)) ∧
      ∑ i, ν i = ∑ i : Fin n, -(D.μ i.rev : ℚ)) ↔
    (∀ i, -(m : ℤ) ≤ a i ∧ a i ≤ 0) ∧ ∑ i, a i = -(∑ i, D.μ i) * m := by
  let v := fun i : Fin n => -(D.μ i.rev : ℚ)
  have hv : Antitone v := fun _ _ h =>
    neg_le_neg (Int.cast_le.mpr (D.dominant (Fin.rev_anti h)))
  have h01 : ∀ i, v i = 0 ∨ v i = -1 := by
    intro i
    dsimp only [v]
    rw [hμ, shimuraMu_def]
    split <;> norm_num
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  have tot : (∑ i, ν i = ∑ i, v i) ↔ ∑ i, a i = -(∑ i, D.μ i) * m := by
    have hv' : ∑ i, v i = -((∑ i, D.μ i : ℤ) : ℚ) := by
      rw [Int.cast_sum, ← Finset.sum_neg_distrib]
      exact Equiv.sum_comp Fin.revPerm (fun i => -(D.μ i : ℚ))
    rw [hv', ← mul_left_inj' hp.ne', Finset.sum_mul]
    simp_rw [he]
    exact_mod_cast Iff.rfl
  have bounds : (∀ i, -1 ≤ ν i ∧ ν i ≤ 0) ↔ ∀ i, -(m : ℤ) ≤ a i ∧ a i ≤ 0 := by
    apply forall_congr'
    intro i
    rw [← mul_le_mul_iff_left₀ hp, ← mul_le_mul_iff_left₀ hp (b := ν i),
      he, neg_one_mul, zero_mul]
    exact_mod_cast Iff.rfl
  rw [← tot, ← bounds, and_comm, and_comm (b := ∑ i, ν i = ∑ i, v i)]
  exact and_congr_right (minusculeDominance hn hv h01)

private theorem shimuraBinary {D : ShtukaDatum p n} {d : Fin (n+1)}
    (hμ : D.μ = shimuraMu n d) (i) : D.μ i = 0 ∨ D.μ i = 1 := by
  rw [hμ, shimuraMu_def]
  split <;> simp only [true_or, or_true]

-- The spatial and basic-point clauses of localShtukaSpaces, restricted
-- to zero-one bounds. Both clauses must hold on the curve of the period map.
private def MinusculeSpaces (Y : LegCurve p) : Prop :=
  ∀ (n : ℕ) (D : ShtukaDatum p n), (∀ i, D.μ i = 0 ∨ D.μ i = 1) →
    ∀ K : TateLevel p n, ∃ S : LocalShtukaSpace Y D K, LocallySpatialLegDiamond S.sht ∧
      ((n = 1 ∨ D.IsBasic) → D.HasDegree (∑ i, D.μ i) →
        ∃ W : LegTest p, W.Geometric ∧ Nonempty (S.sht.obj.obj (op W)))

private theorem minusculeSpacesOfBasic (Y : LegCurve p)
    (spatial : ∀ (n : ℕ) (D : ShtukaDatum p n), (∀ i, D.μ i = 0 ∨ D.μ i = 1) →
      ∀ K : TateLevel p n, ∃ S : LocalShtukaSpace Y D K, LocallySpatialLegDiamond S.sht)
    (basic : ∀ (n : ℕ) (D : ShtukaDatum p n), 2 ≤ n →
      (∀ i, D.μ i = 0 ∨ D.μ i = 1) → D.IsBasic → D.HasDegree (∑ i, D.μ i) →
      ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) :
    MinusculeSpaces Y := by
  intro n D hu K
  obtain ⟨S, hS⟩ := spatial n D hu K
  refine ⟨S, hS, fun hb hd => ?_⟩
  obtain ⟨P, _⟩ := deRhamPeriods_exist p
  obtain ⟨C⟩ := complexPeriodPoint P
  by_cases hzero : n = 0
  · subst n
    obtain ⟨x⟩ := rankZeroChart_exists Y C.test D
    exact ⟨C.test, C.geometric, ⟨S.point x⟩⟩
  by_cases hone : n = 1
  · subst n
    obtain ⟨x⟩ := rankOneChart_exists Y C.test C.geometric D hd
    exact ⟨C.test, C.geometric, ⟨S.point x⟩⟩
  obtain ⟨Z, hZ, ⟨x⟩⟩ := basic n D (by omega) hu (hb.resolve_left hone) hd
  exact ⟨Z, hZ, ⟨S.point x⟩⟩

private theorem minusculeSufficient (Y : LegCurve p)
    (spaces : MinusculeSpaces Y)
    (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1))
    (hμ : D.μ = shimuraMu n d) (_ : n ≠ 1) (hb : ¬ D.IsBasic) (ha : D.ShimuraAdmissible) :
    ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W) := by
  obtain ⟨_, ν, ⟨hn, m, hm, a, b, he⟩, h⟩ := ha
  obtain ⟨hi, hs⟩ := (minusculeNumerics D d hμ hn m hm a (fun i => (he i).2)).mp h
  refine minusculeChartOfBasicPoints Y ?_ D hb (shimuraBinary hμ) m hm a hi hs b
    (fun i => (he i).1)
  intro k E hu hE hd
  obtain ⟨K, _⟩ := integralLevel_exists p k
  obtain ⟨S, _, hS⟩ := spaces k E hu K
  exact ⟨K, S, hS (.inr hE) hd⟩

-- One common iterate on a basis, with the exponents in arbitrary order.
private def HasFrobeniusBasis (D : ShtukaDatum p n) : Prop :=
  let σ := WittVector.FractionRing.frobenius p 𝕜[p]
  ∃ (m : ℕ) (_ : 0 < m) (a : Fin n → ℤ) (e : Module.Basis (Fin n) Q₀[p] (Fin n → Q₀[p])),
    ∀ i, (fun x : Fin n → Q₀[p] =>
      (GeneralLinearGroup.toLin D.b).toLinearEquiv (σ ∘ x))^[m] (e i) = (p : Q₀[p]) ^ a i • e i

private theorem newtonOfBasis (D : ShtukaDatum p n) (h : HasFrobeniusBasis D) :
    ∃ ν, D.Newton ν := by
  obtain ⟨m, hm, a, e, he⟩ := h
  let v := fun i => (a i : ℚ) / m
  let τ := Tuple.sortDesc v
  refine ⟨v ∘ τ, Tuple.antitone_sortDesc v, m, hm, a ∘ τ, e.reindex τ.symm, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  exact ⟨he (τ i), div_mul_cancel₀ _ (by exact_mod_cast hm.ne')⟩

private theorem minusculeNecessary (Y : LegCurve p)
    (vanish : ∀ W : LegTest p, W.Geometric → ∀ z : Y.M W, Y.φ W z = z →
      ∀ v : W.R, Y.expand W z = W.uniformizer.val * algebraMap W.R W.K v → z = 0)
    (basis : ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
      D.μ = shimuraMu n d → ¬ D.IsBasic →
      (∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) →
      HasFrobeniusBasis D)
    (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1))
    (hμ : D.μ = shimuraMu n d)
    (h : ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) :
    D.ShimuraAdmissible := by
  have hF : HasFrobeniusBasis D := by
    by_cases hb : D.IsBasic
    · obtain ⟨m, hm, c, b, he⟩ := hb
      exact ⟨m, hm, fun _ => c, b, he⟩
    exact basis n D d hμ hb h
  obtain ⟨ν, hn⟩ := newtonOfBasis D hF
  obtain ⟨hd, m, hm, a, b, he⟩ := hn
  obtain ⟨W, hW, ⟨x⟩⟩ := h
  obtain ⟨hg, ho⟩ := minusculeOrdersOfChart (vanish W hW) x hW (shimuraBinary hμ)
    m hm a b (fun i => (he i).1)
  exact ⟨hg, ν, ⟨hd, m, hm, a, b, he⟩,
    (minusculeNumerics D d hμ hd m hm a (fun i => (he i).2)).mpr ho⟩

end MinusculeCriterion

section Transport

variable {Y : LegCurve p} {D : ShtukaDatum p n} {K : TateLevel p n}

-- A single open smooth affinoid of a presentation of the diamond.
private structure PeriodNeighborhood (S : LocalShtukaSpace Y D K) where
  chart : SmoothPeriodChart p
  app (Z : LegTest p) (f : chart.A →+* Z.O)
    (_ : f.comp chart.coeff = (WittVector.fontaineTheta Z.O p).comp
      (WittVector.map Z.residue)) : S.sht.obj.obj (op Z)
  mono (Z f g h k) : app Z f h = app Z g k → f = g
  natural (Z f h) {W} (a : LegMap W Z) (k) :
    S.sht.obj.map a.arrow.op (app Z f h) = app W (a.plus.comp f) k
  opens (Z) (x : S.sht.obj.obj (op Z)) :
    LegOpen (Z := Z) (fun W a => ∃ f h, app W f h = S.sht.obj.map a.op x)

private def HasPeriodNeighborhoods (S : LocalShtukaSpace Y D K) : Prop :=
  ∀ (Z : LegTest p), Z.Geometric → ∀ z : LocalShtukaChart Y D Z,
    ∃ U : PeriodNeighborhood S, ∃ f h, U.app Z f h = S.point z

private theorem atlasOfNeighborhoods (S : LocalShtukaSpace Y D K)
    (H : HasPeriodNeighborhoods S) : Nonempty (SmoothPeriodAtlas (Y := Y) S.sht) := by
  refine ⟨{ I := PeriodNeighborhood S
            chart := fun U => U.chart
            app := fun U => U.app
            mono := fun U => U.mono
            natural := fun U => U.natural
            opens := fun U => U.opens
            cover := ?_ }⟩
  intro Z hZ x
  obtain ⟨z, rfl⟩ := S.geometric hZ x
  exact H Z hZ z

-- At a fixed level, the unique forgetful maps are inverse.
private theorem spaceIso (S T : LocalShtukaSpace Y D K) : Nonempty (S.sht ≅ T.sht) := by
  obtain ⟨f, hf, _⟩ := forgetTateLevel S T le_rfl
  obtain ⟨g, hg, _⟩ := forgetTateLevel T S le_rfl
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (forgetTateLevel S S le_rfl).unique
    · intro Z z
      change g.hom.app (op Z) (f.hom.app (op Z) (S.point z)) = S.point z
      rw [hf, hg]
    · intro Z z
      rfl
  · apply (forgetTateLevel T T le_rfl).unique
    · intro Z z
      change f.hom.app (op Z) (g.hom.app (op Z) (T.point z)) = T.point z
      rw [hg, hf]
    · intro Z z
      rfl

-- Transport the smooth atlas along an isomorphism of the sheaves.
private def transferAtlas {S T : Sheaf Y.v (Type 1)} (e : S ≅ T)
    (A : SmoothPeriodAtlas (Y := Y) S) : SmoothPeriodAtlas (Y := Y) T := by
  have left (Z : LegTest p) (x : S.obj.obj (op Z)) :
      e.inv.hom.app (op Z) (e.hom.hom.app (op Z) x) = x := by
    change (e.hom ≫ e.inv).hom.app (op Z) x = x
    rw [e.hom_inv_id]
    rfl
  have right (Z : LegTest p) (x : T.obj.obj (op Z)) :
      e.hom.hom.app (op Z) (e.inv.hom.app (op Z) x) = x := by
    change (e.inv ≫ e.hom).hom.app (op Z) x = x
    rw [e.inv_hom_id]
    rfl
  have hinj (Z : LegTest p) : Function.Injective (e.hom.hom.app (op Z)) := by
    intro a b h
    exact (left Z a).symm.trans ((congrArg (e.inv.hom.app (op Z)) h).trans (left Z b))
  refine { I := A.I
           chart := A.chart
           app := fun i Z f h => e.hom.hom.app (op Z) (A.app i Z f h)
           mono := ?_
           natural := ?_
           opens := ?_
           cover := ?_ }
  · intro i Z f g h k he
    exact A.mono i Z f g h k (hinj Z he)
  · intro i Z f h W a k
    rw [← NatTrans.naturality_apply, A.natural i Z f h a k]
  · intro i Z x
    obtain ⟨U, hU, hU'⟩ := A.opens i Z (e.inv.hom.app (op Z) x)
    refine ⟨U, hU, fun W a => ?_⟩
    rw [← hU' W a]
    have eq : T.obj.map a.op x =
        e.hom.hom.app (op W) (S.obj.map a.op (e.inv.hom.app (op Z) x)) := by
      rw [NatTrans.naturality_apply, right]
    dsimp only
    rw [eq]
    constructor
    · rintro ⟨f, h, hf⟩
      exact ⟨f, h, hinj W hf⟩
    · rintro ⟨f, h, hf⟩
      exact ⟨f, h, congrArg (e.hom.hom.app (op W)) hf⟩
  · intro Z hZ x
    obtain ⟨i, f, h, hf⟩ := A.cover Z hZ (e.inv.hom.app (op Z) x)
    exact ⟨i, f, h, by rw [hf, right]⟩

end Transport

section Reduction

-- The only remaining nonemptiness inputs on the chosen curve are necessity
-- for every minuscule datum, and sufficiency outside the basic and line cases.
-- The period theorem need only construct one presentation at each open level.
private theorem minusculeReduction (p : ℕ) [Fact p.Prime] (Y : LegCurve p) (ES : LegEndSystem Y)
    (spaces : MinusculeSpaces Y)
    (necessary : ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
      D.μ = shimuraMu n d →
      (∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) → D.ShimuraAdmissible)
    (sufficient : ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
      D.μ = shimuraMu n d → n ≠ 1 → ¬ D.IsBasic → D.ShimuraAdmissible →
      ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W))
    (period : ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
      D.μ = shimuraMu n d → D.ShimuraAdmissible →
      ∀ (K : TateLevel p n), IsOpen (K.K : Set (GL (Fin n) ℤ_[p])) →
        ∃ S : LocalShtukaSpace Y D K, Nonempty (SmoothPeriodAtlas (Y := Y) S.sht)) :
    ∃ (Y : LegCurve p) (_ : LegEndSystem Y), ∀ (n : ℕ) (D : ShtukaDatum p n)
      (d : Fin (n+1)), D.μ = shimuraMu n d →
      ∃ S : ∀ K : TateLevel p n, LocalShtukaSpace Y D K,
        (∀ K, LocallySpatialLegDiamond (S K).sht ∧
          (D.ShimuraAdmissible ↔ ∃ Z : LegTest p, Z.Geometric ∧
            Nonempty ((S K).sht.obj.obj (op Z))) ∧
          (IsOpen (K.K : Set (GL (Fin n) ℤ_[p])) → Nonempty (SmoothPeriodAtlas (Y := Y) (S K).sht))) ∧
        ∀ K L, K.K ≤ L.K → ∃! f : (S K).sht ⟶ (S L).sht, ∀ (Z) (z : LocalShtukaChart Y D Z),
          f.hom.app (op Z) ((S K).point z) = (S L).point z := by
  refine ⟨Y, ES, ?_⟩
  intro n D d hμ
  choose S hS using spaces n D (shimuraBinary hμ)
  refine ⟨S, ?_, fun K L h => forgetTateLevel (S K) (S L) h⟩
  intro K
  have eq : D.ShimuraAdmissible ↔ ∃ Z : LegTest p, Z.Geometric ∧
      Nonempty ((S K).sht.obj.obj (op Z)) := by
    constructor
    · intro ha
      by_cases hb : n = 1 ∨ D.IsBasic
      · exact (hS K).2 hb ha.1
      · obtain ⟨Z, hZ, ⟨z⟩⟩ := sufficient n D d hμ (fun h => hb (Or.inl h))
          (fun h => hb (Or.inr h)) ha
        exact ⟨Z, hZ, ⟨(S K).point z⟩⟩
    · rintro ⟨Z, hZ, ⟨s⟩⟩
      obtain ⟨z, _⟩ := (S K).geometric hZ s
      exact necessary n D d hμ ⟨Z, hZ, ⟨z⟩⟩
  refine ⟨(hS K).1, eq, fun hK => ?_⟩
  by_cases ha : D.ShimuraAdmissible
  · obtain ⟨T, ⟨A⟩⟩ := period n D d hμ ha K hK
    obtain ⟨e⟩ := spaceIso T (S K)
    exact ⟨transferAtlas e A⟩
  exact ⟨{ I := PEmpty
           chart := fun i => i.elim
           app := fun i => i.elim
           mono := fun i => i.elim
           natural := fun i => i.elim
           opens := fun i => i.elim
           cover := fun Z hZ s => (ha (eq.mpr ⟨Z, hZ, ⟨s⟩⟩)).elim }⟩

/-- Paper: Complete IV.2.9.1, p. 438. Reconstruction: existence of a basis
diagonalizing some positive iterate of Frobenius, restricted to nonbasic
data admitting a geometric modification. This is the existence part of
Dieudonné–Manin. No ordering, slope bounds or degree formula are assumed. -/
private theorem minusculeNonbasicBasis (Y : LegCurve p) :
    ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
      D.μ = shimuraMu n d → ¬ D.IsBasic →
      (∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) →
      HasFrobeniusBasis D := by sorry

/-- Paper: Complete IV.2.9.1, p. 438. Reconstruction: analytic input for
the period map [SW2, Proposition 23.3.3 and §24.1]. On the same curve as
the spatial presentations and basic points of IV.2.8.1, an invariant
section of positive order vanishes, and each framed geometric point at
admissible open level has a smooth affinoid neighborhood. The existential
curve in localShtukaSpaces alone does not specify these properties. -/
private theorem minusculePeriodData (p : ℕ) [Fact p.Prime] :
    ∃ (Y : LegCurve p) (_ : LegEndSystem Y),
      (∀ (n : ℕ) (D : ShtukaDatum p n), (∀ i, D.μ i = 0 ∨ D.μ i = 1) →
        ∀ K : TateLevel p n, ∃ S : LocalShtukaSpace Y D K, LocallySpatialLegDiamond S.sht) ∧
      (∀ (n : ℕ) (D : ShtukaDatum p n), 2 ≤ n →
        (∀ i, D.μ i = 0 ∨ D.μ i = 1) → D.IsBasic → D.HasDegree (∑ i, D.μ i) →
        ∃ W : LegTest p, W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) ∧
      (∀ W : LegTest p, W.Geometric → ∀ z : Y.M W, Y.φ W z = z →
        ∀ v : W.R, Y.expand W z = W.uniformizer.val * algebraMap W.R W.K v → z = 0) ∧
      ∀ (n : ℕ) (D : ShtukaDatum p n) (d : Fin (n+1)),
        D.μ = shimuraMu n d → D.ShimuraAdmissible →
        ∀ (K : TateLevel p n), IsOpen (K.K : Set (GL (Fin n) ℤ_[p])) →
          ∃ S : LocalShtukaSpace Y D K, HasPeriodNeighborhoods S := by sorry

end Reduction

/-- Paper: Complete IV.2.9.1, p. 438. Rapoport's criterion and the
period map [SW2, Propositions 24.1.2 and 23.3.3, §24.1]. One curve and
one system of ends suffice at all levels. The transition maps are
forgetful on framed charts. -/
theorem minuscule_local_shimura (p : ℕ) [Fact p.Prime] :
    ∃ (Y : LegCurve p) (_ : LegEndSystem Y), ∀ (n : ℕ) (D : ShtukaDatum p n)
      (d : Fin (n+1)), D.μ = shimuraMu n d →
      ∃ S : ∀ K : TateLevel p n, LocalShtukaSpace Y D K,
        (∀ K, LocallySpatialLegDiamond (S K).sht ∧
          (D.ShimuraAdmissible ↔ ∃ Z : LegTest p, Z.Geometric ∧
            Nonempty ((S K).sht.obj.obj (op Z))) ∧
          (IsOpen (K.K : Set (GL (Fin n) ℤ_[p])) → Nonempty (SmoothPeriodAtlas (Y := Y) (S K).sht))) ∧
        ∀ K L, K.K ≤ L.K → ∃! f : (S K).sht ⟶ (S L).sht, ∀ (Z) (z : LocalShtukaChart Y D Z),
          f.hom.app (op Z) ((S K).point z) = (S L).point z := by
  obtain ⟨Y, ES, spatial, basic, vanish, neighborhoods⟩ := minusculePeriodData p
  have spaces := minusculeSpacesOfBasic Y spatial basic
  refine minusculeReduction p Y ES spaces
    (minusculeNecessary Y vanish (minusculeNonbasicBasis Y)) (minusculeSufficient Y spaces) ?_
  intro n D d hμ ha K hK
  obtain ⟨S, hS⟩ := neighborhoods n D d hμ ha K hK
  exact ⟨S, atlasOfNeighborhoods S hS⟩

/-- Paper: Complete IV.2.9.1, p. 438. The multiplicative formal group
over the integers, with the positive prime generators of III.1.2.2.5.
Deviation: E-056. In multiplicativeGroup_divisionSeries_witness the law
is X+Y−XY, so q=1−h. The summary uses the opposite parameter. -/
structure MultiplicativeBase where
  ground : Ground ℚ ℚ
  generators : CoherentGenerators ground
  G : IntegralModel generators
  positive (v) : generators.pi v = (v.asIdeal.absNorm : ℤ₀)
  law : G.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
    MvPowerSeries.X 0 * MvPowerSeries.X 1
  factor (v) : G.divisionFactor v 1 =
    ∑ i ∈ Finset.range v.asIdeal.absNorm, (1 - PowerSeries.X) ^ i

/-- Paper: Complete IV.2.9.1–2, p. 438. The first cyclotomic leg,
its residue field E and the origin. The same global base can be used
at many primes. Deviation: E-056, the coordinate of CyclotomicPoints
is the negative of the canonical parameter. -/
structure FirstDivision (M : MultiplicativeBase) (p : ℕ) [Fact p.Prime] where
  v : HeightOneSpectrum ℤ₀
  hw : v.asIdeal.LiesOver v.asIdeal
  norm : v.asIdeal.absNorm = p
  degree : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1
  P : DeRhamPeriods p
  C : PeriodPoint P
  leg : FixedLeg M.G ⟨v,v,hw,0⟩ C
  cyclo : CyclotomicPoints P leg.tower
  sign : cyclo.h = -familyDivisionFactor M.G v v ℤ₀ 0
  k : DiscFields leg.d 0
  origin : Function.Bijective (algebraMap ℤ_[p] k.O)
  unramified : Module.finrank ℚ_[p] k.E₀ = 1
  generated : Algebra.adjoin ℚ_[p]
    {k.red (toDivisionDisc M.G v v ℤ₀ 1 (1 + cyclo.h))} = ⊤

variable {M : MultiplicativeBase}

section

-- The rational example of III.4.1.1 with the model fixed before choosing a prime.
private theorem multiplicativeAct {A : Type*} [CommRing A] {G : FormalGroup A}
    (ρ : TauCeti.FormalModule A G)
    (hlaw : G.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (n : ℕ) :
    (ρ.act (n : A)).toPowerSeries = 1 - (1 - PowerSeries.X) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ρ.act_zero, pow_zero, sub_self]
  | succ n ih =>
    have h1 : (ρ.act 1).toPowerSeries = PowerSeries.X := by
      rw [ρ.act_one]
      exact TauCeti.FormalGroupHom.id_toPowerSeries G
    rw [Nat.cast_succ, ρ.act_add, h1, hlaw, ih]
    have hA0 : (1 - (1 - PowerSeries.X : PowerSeries A) ^ n).constantCoeff = 0 := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X,
        sub_zero, one_pow, sub_self]
    have hsub : MvPowerSeries.HasSubst
        (![1 - (1 - PowerSeries.X : PowerSeries A) ^ n, PowerSeries.X] :
          Fin 2 → PowerSeries A) :=
      MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hA0) PowerSeries.HasSubst.X'
    rw [MvPowerSeries.subst_sub hsub, MvPowerSeries.subst_add hsub, MvPowerSeries.subst_mul hsub,
      MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub]
    change (1 - (1 - PowerSeries.X) ^ n) + PowerSeries.X -
        (1 - (1 - PowerSeries.X) ^ n) * PowerSeries.X = 1 - (1 - PowerSeries.X) ^ (n + 1)
    ring

private theorem multiplicativeSum {A : Type*} [CommRing A] (p : ℕ) :
    (PowerSeries.X : PowerSeries A) * ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k =
      1 - (1 - PowerSeries.X) ^ p := by
  have h := geom_sum_mul_neg (1 - PowerSeries.X : PowerSeries A) p
  rw [sub_sub_cancel, mul_comm] at h
  exact h

private theorem simultaneousMultiplicativeBase :
    ∃ M : MultiplicativeBase, ∀ (v : HeightOneSpectrum ℤ₀) (s : LocalGround M.ground v v),
      M.G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ v.asIdeal.absNorm := by
  obtain ⟨g, c, hpi, _, hprincipal, _, _, hgroup⟩ := rationalExample
  let M := (globalRelativeFormalModule c).some
  have hlaw : M.law.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    have hmap : M.law.toPowerSeries.map (algebraMap (𝓞 ℚ) ℚ) =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (𝓞 ℚ)).map
          (algebraMap (𝓞 ℚ) ℚ) := by
      rw [M.law_map, hgroup, map_sub, map_add, map_mul, MvPowerSeries.map_X, MvPowerSeries.map_X]
    apply MvPowerSeries.ext
    intro m
    apply RingOfIntegers.coe_injective
    have h := congrArg (MvPowerSeries.coeff m) hmap
    rwa [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h
  have hformula (v : HeightOneSpectrum ℤ₀) :
      (M.idealHom (primeIdeal v)).toPowerSeries =
        1 - (1 - PowerSeries.X) ^ v.asIdeal.absNorm := by
    let p := v.asIdeal.absNorm
    have hσ : g.sigma (primeIdeal v) = 1 := by
      apply AlgEquiv.ext
      intro a
      have he := (g.sigma (primeIdeal v)).commutes a
      simpa only [Algebra.algebraMap_self_apply, AlgEquiv.one_apply] using he
    have htwist : (idealLog c).map (g.sigma (primeIdeal v)).toRingHom = idealLog c := by
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_map, hσ]
      rfl
    have hisog : isogenySeries c (primeIdeal v) = scalarSeries c (p : 𝓞 ℚ) := by
      have hl : ((idealPrincipalizer c (primeIdeal v) : 𝓞 ℚ) : ℚ) =
          algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by rw [hprincipal]; rfl
      rw [isogenySeries, scalarSeries]
      dsimp only
      rw [hl]
      congr 1
      exact PowerSeries.substInvOfIsUnit_congr htwist _ _
    have hphi_eq_act : (M.idealHom (primeIdeal v)).toPowerSeries =
        (M.action.act (p : 𝓞 ℚ)).toPowerSeries := by
      apply PowerSeries.map_injective (algebraMap (𝓞 ℚ) ℚ) RingOfIntegers.coe_injective
      rw [M.idealHom_map, hisog, M.action_map]
    rw [hphi_eq_act, multiplicativeAct M.action hlaw]
  refine ⟨⟨g, c, M, hpi, hlaw, ?_⟩, ?_⟩
  · intro v
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ₀))
    rw [IntegralModel.divisionFactor, pow_zero, multiplicativeSum]
    exact (M.X_mul_firstDivisionFactor v).trans (hformula v)
  · intro v s
    rw [M.localFrobenius_X s, hformula, localDiscMap, map_sub, map_one, map_pow, map_sub,
      map_one, PowerSeries.map_X]

-- Construct the compatible roots for this same model, using the tower as in IV.2.7.1.
private theorem firstDivisionFactors {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 ℚ)} (s : LocalGround g v v)
    (hd : G.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k)
    (hφ : G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p)
    (j : ℕ) :
    let a := familyDivisionFactor G v v (𝓞 ℚ) 0
    let q := 1 - a
    familyLocalFrobenius G s (𝓞 ℚ) q = q ^ p ∧
      (Polynomial.cyclotomic (p ^ (j + 1)) (LocalDisc ℚ ℚ v (𝓞 ℚ))).eval q =
        familyDivisionFactor G v v (𝓞 ℚ) (j + 1) := by
  let a := familyDivisionFactor G v v (𝓞 ℚ) 0
  let q := 1 - a
  let b := LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ)
  have ha : a = b PowerSeries.X := by
    simp only [a, familyDivisionFactor, IntegralModel.localDivisionFactor, IntegralModel.divisionFactor,
      localDiscMap, PowerSeries.map_X]
    rfl
  have hq : familyLocalFrobenius G s (𝓞 ℚ) q = q ^ p := by
    change familyLocalFrobenius G s (𝓞 ℚ) (1 - a) = _
    rw [map_sub, map_one, ha, ← RingHom.comp_apply, familyLocalFrobenius_fromBase,
      RingHom.comp_apply, hφ]
    simp only [map_sub, map_one, map_pow, sub_sub_cancel, q, ha, b]
  refine ⟨hq, ?_⟩
  have hs (j : ℕ) :
      ∑ k ∈ Finset.range p, (q ^ (p ^ j)) ^ k = familyDivisionFactor G v v (𝓞 ℚ) (j + 1) := by
    induction j with
    | zero =>
      simp only [pow_zero, pow_one, Nat.zero_add, familyDivisionFactor,
        IntegralModel.localDivisionFactor, hd, localDiscMap, map_sum, map_pow, map_sub, map_one,
        PowerSeries.map_X, q, ha, b]
    | succ j ih =>
      rw [← familyLocalFrobenius_divisionFactor_succ G s (𝓞 ℚ) j, ← ih, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_pow, hq, ← pow_mul, pow_succ' p j, Nat.mul_assoc]
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (Fact.out : p.Prime)]
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] using hs j

private theorem firstDivisionPoints {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {G : IntegralModel c} {v : HeightOneSpectrum (𝓞 ℚ)} (R : DeRhamPeriods p)
    (U : DivisionTower G v v p) (s : LocalGround g v v)
    (hd : G.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k)
    (hφ : G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p) :
    ∃ e : CyclotomicPoints R U, e.h = -familyDivisionFactor G v v (𝓞 ℚ) 0 := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  have := R.complete
  let a := familyDivisionFactor G v v (𝓞 ℚ) 0
  let q := 1 - a
  let s' := canonicalLocalGround g U.hw
  have hφ' : G.localFrobenius s' PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p :=
    (G.localFrobenius_X s').trans ((G.localFrobenius_X s).symm.trans hφ)
  have hstep : familyLocalFrobenius G s' (𝓞 ℚ) q = q ^ p :=
    (firstDivisionFactors G s' hd hφ' 0).1
  have hfac (j : ℕ) : (Polynomial.cyclotomic (p ^ (j + 1))
      (LocalDisc ℚ ℚ v (𝓞 ℚ))).eval q = familyDivisionFactor G v v (𝓞 ℚ) (j + 1) :=
    (firstDivisionFactors G s' hd hφ' j).2
  let z (j : ℕ) := U.ι j q
  have hz (j : ℕ) : z (j + 1) ^ p = z j := by
    rw [← map_pow, ← hstep]
    exact RingHom.congr_fun (U.compatible j) q
  refine ⟨{ h := -a
            coordinate := (Associated.refl a).neg_left
            factor := hfac
            roots := PreTilt.ofRoots z hz
            primitive := ?_
            untilt := fun j ↦ by
              let F := (frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm
              have hiter (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : (F ^ n) x = (F : _ → _)^[n] x := by
                induction n generalizing x with
                | zero => rfl
                | succ n ih =>
                  rw [pow_succ, Function.iterate_succ_apply]
                  exact ih (F x)
              rw [hiter, PreTilt.untilt_iterate_ofRoots]
              rfl }, rfl⟩
  intro j
  change IsPrimitiveRoot (z j) (p ^ j)
  cases j with
  | zero =>
    rw [pow_zero, IsPrimitiveRoot.one_right_iff]
    simp only [z, q, map_sub, map_one, a, U.point_zero, sub_zero]
  | succ j =>
    apply (Polynomial.isRoot_cyclotomic_iff_charZero (pow_pos (Fact.out : p.Prime).pos _)).mp
    change (Polynomial.cyclotomic (p ^ (j + 1)) _).eval (U.ι (j + 1) q) = 0
    rw [← Polynomial.map_cyclotomic (p ^ (j + 1)) (U.ι (j + 1)), Polynomial.eval_map_apply, hfac]
    rw [← RingHom.mem_ker, U.primitive]
    exact Ideal.mem_span_singleton_self _

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {G : IntegralModel c}
  {v : HeightOneSpectrum ℤ₀} {P : DeRhamPeriods p} {U : DivisionTower G v v p}
  {J : PeriodEvaluation P U} {D : DiscPeriods J}

local notation "Vₚ" => v.adicCompletionIntegers ℚ
local notation "ι₀" => LocalDisc.fromBase ℚ ℚ v ℤ₀
local notation "disc[" j "]" => DivisionDisc G v v ℤ₀ j
local notation "incl[" j "]" => RingHom.comp (toDivisionDisc G v v ℤ₀ j) ι₀

-- Weierstrass division lets us use polynomials even before inverting the prime.
private theorem divisionPolynomial (G : IntegralModel c) (hw : v.asIdeal.LiesOver v.asIdeal)
    (j : ℕ) (x : PowerSeries Vₚ ⧸ Ideal.span {G.localDivisionFactor v v j}) :
    ∃ f : Polynomial Vₚ, Ideal.Quotient.mk (Ideal.span {G.localDivisionFactor v v j})
      (f : PowerSeries Vₚ) = x := by
  cases j with
  | zero =>
    have hk : RingHom.ker (PowerSeries.constantCoeff (R := Vₚ)) =
        Ideal.span {G.localDivisionFactor v v 0} := by
      ext b
      rw [RingHom.mem_ker, Ideal.mem_span_singleton,
        show G.localDivisionFactor v v 0 = PowerSeries.X from PowerSeries.map_X _,
        PowerSeries.X_dvd_iff]
    let e := (Ideal.quotEquivOfEq hk.symm).trans
      (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
    refine ⟨Polynomial.C (e x), e.injective ?_⟩
    rw [Polynomial.coe_C]
    exact PowerSeries.constantCoeff_C (e x)
  | succ j =>
    obtain ⟨f, u, hm, he, _, h⟩ := G.localDivisionFactor_exists_eisenstein hw j
    let hwf : (G.localDivisionFactor v v (j + 1)).IsWeierstrassFactorization f
        (u : PowerSeries Vₚ) :=
      ⟨⟨he.isWeaklyEisensteinAt, hm⟩, u.isUnit, h.trans (mul_comm _ _)⟩
    obtain ⟨a, ha⟩ := hwf.algEquivQuotient.surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, ha⟩

-- The residue is a localization of the integral quotient. Clear its denominator
-- and use that a subalgebra of a finite field extension is closed under inverses.
private theorem discGeneration (hw : v.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    (r : disc[j] →+* E) (hs : Function.Surjective r)
    (hk : RingHom.ker r = Ideal.span {divisionFactorDisc G v v ℤ₀ j})
    (S : Subalgebra ℚ_[p] E)
    (hc : ∀ a : Vₚ, r (incl[j] (PowerSeries.C a)) ∈ S)
    (hx : r (incl[j] PowerSeries.X) ∈ S) (y : E) : y ∈ S := by
  let I := Ideal.span {G.localDivisionFactor v v j}
  let Q := PowerSeries Vₚ ⧸ I
  let π := PowerSeries.C (algebraMap ℤ₀ Vₚ (algebraMap ℤ₀ ℤ₀ (canonicalGlobalUniformizer v)))
  let t := Ideal.Quotient.mk I π
  let L := Localization.Away t
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  obtain ⟨e, he⟩ := divisionDisc_residueField_iso G hw j
  let ρ : disc[j] →+* L := e.toRingHom.comp (IsLocalRing.residue _)
  have hρ : Function.Surjective ρ := e.surjective.comp IsLocalRing.residue_surjective
  have hker : RingHom.ker ρ ≤ RingHom.ker r := by
    have hmax : IsLocalRing.maximalIdeal disc[j] = RingHom.ker r :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
        (divisionFactorDisc_irreducible G hw j)).trans hk.symm
    intro x hx
    have hz : e (IsLocalRing.residue disc[j] x) = 0 := RingHom.mem_ker.mp hx
    exact hmax.le ((IsLocalRing.residue_eq_zero_iff x).mp
      (e.injective (hz.trans (map_zero e).symm)))
  let l := ρ.liftOfSurjective hρ ⟨r, hker⟩
  have hl (x) : l (ρ x) = r x := RingHom.liftOfSurjective_comp_apply ρ hρ _ x
  have hb (b : PowerSeries Vₚ) :
      l (algebraMap Q L (Ideal.Quotient.mk I b)) = r (incl[j] b) :=
    (congrArg l (he b).symm).trans (hl _)
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj t (ρ z)
  obtain ⟨b, rfl⟩ := divisionPolynomial G hw j a
  have hp (f : Polynomial Vₚ) : r (incl[j] (f : PowerSeries Vₚ)) ∈ S := by
    induction f using Polynomial.induction_on' with
    | add _ _ ha hb => rw [Polynomial.coe_add, map_add, map_add]; exact S.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow, map_mul, map_pow]
      exact S.mul_mem (hc a) (S.pow_mem hx n)
  have h := congrArg l ha
  rw [map_mul, map_pow, hl] at h
  have cleared : r z * l (algebraMap Q L t) ^ m = r (incl[j] (b : PowerSeries Vₚ)) :=
    h.trans (hb b)
  have ht : l (algebraMap Q L t) ∈ S := (hb π).symm ▸ hc _
  have hn : l (algebraMap Q L t) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := L) t).map l).ne_zero
  rw [← mul_inv_cancel_right₀ (pow_ne_zero m hn) (r z), cleared]
  exact S.mul_mem (hp b) (S.inv_mem_of_algebraic (x := ⟨_, S.pow_mem ht m⟩)
    (Algebra.IsAlgebraic.isAlgebraic _))

private theorem rationalTowerConstants (U : DivisionTower G v v p) (x : Vₚ) :
    ∃ a : ℚ_[p], (U.emb x : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] a := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  have hv : (Rat.HeightOneSpectrum.primesEquiv (R := ℤ₀)).symm pp = v := by
    apply (Rat.HeightOneSpectrum.primesEquiv (R := ℤ₀)).symm_apply_eq.mpr
    apply Subtype.ext
    rw [Rat.HeightOneSpectrum.coe_primesEquiv, ← Rat.HeightOneSpectrum.absNorm_asIdeal,
      absNorm_eq_residueChar_pow_inertiaDeg, U.below,
      Ideal.inertiaDeg_eq_one_of_surjective Rat.algebraMap_int_ringOfIntegers_bijective.surjective
        v.asIdeal,
      pow_one]
  have he : ∃ f : ℤ_[p] →+* Vₚ, Function.Surjective f ∧ Continuous f := by
    rw [← hv]
    let e := PadicInt.adicCompletionIntegersEquiv ℤ₀ pp
    exact ⟨e.toRingEquiv.toRingHom, e.surjective, e.continuous⟩
  obtain ⟨f, hf, hcont⟩ := he
  obtain ⟨a, rfl⟩ := hf x
  refine ⟨algebraMap ℤ_[p] ℚ_[p] a, ?_⟩
  apply congr_fun (PadicInt.denseRange_intCast.equalizer
    (continuous_subtypeVal.comp (U.continuous.comp hcont))
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtypeVal) _)
  funext b
  change (U.emb (f (b : ℤ_[p])) : ℂ_[p]) =
    algebraMap ℚ_[p] ℂ_[p] ((b : ℤ_[p]) : ℚ_[p])
  simp only [map_intCast, SubringClass.coe_intCast, PadicInt.coe_intCast]

private theorem discConstants (j : ℕ) {E : Type} [Field E] [Algebra ℚ_[p] E]
    (r : disc[j] →+* E) (e : E →ₐ[ℚ_[p]] ℂ_[p])
    (he : ∀ x, e (r x) = P.res (D.ε j x)) (S : Subalgebra ℚ_[p] E) (a : Vₚ) :
    r (incl[j] (PowerSeries.C a)) ∈ S := by
  obtain ⟨b, hb⟩ := rationalTowerConstants U
    (((canonicalLocalGround g U.hw).tauInt.symm ^ j) a)
  have h : e (r (incl[j] (PowerSeries.C a))) = e (algebraMap ℚ_[p] E b) := by
    rw [he, e.commutes, RingHom.comp_apply, ← RingHom.comp_apply, D.induced j,
      RingHom.comp_apply, D.reduces, ← RingHom.comp_apply, J.theta_i, U.constants, hb]
  rw [e.injective h]
  exact S.algebraMap_mem b

private theorem firstOrigin (k : DiscFields D 0) :
    Function.Bijective (algebraMap ℤ_[p] k.O) ∧ Module.finrank ℚ_[p] k.E₀ = 1 := by
  let e := k.ι.comp k.step
  have he (x) : e (k.prev x) = P.res (D.ε 0 x) := by
    have hs : k.step (k.prev x) =
        k.red (divisionDiscFrob G ℤ₀ (canonicalLocalGround g U.hw) 0 x) :=
      RingHom.congr_fun k.compatible.symm x
    rw [AlgHom.comp_apply, hs, k.embedding, ← RingHom.comp_apply, D.compatible 0]
  have hx : k.prev (incl[0] PowerSeries.X) = 0 := by
    rw [← RingHom.mem_ker, k.prev_kernel, Ideal.mem_span_singleton]
    have hz : G.localDivisionFactor v v 0 = PowerSeries.X := PowerSeries.map_X _
    rw [← hz]
    exact dvd_refl _
  have bij : Function.Bijective (algebraMap ℚ_[p] k.E₀) := by
    refine ⟨(algebraMap ℚ_[p] k.E₀).injective, fun x => Algebra.mem_bot.mp ?_⟩
    exact discGeneration U.hw 0 k.prev k.prev_surj k.prev_kernel ⊥
      (discConstants (D := D) 0 k.prev e he ⊥) (hx.symm ▸ Subalgebra.zero_mem _) x
  let := ((algebraMap ℚ_[p] k.E₀).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] k.E₀ := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨⟨fun a b h => ?_, fun x => ?_⟩, Module.finrank_of_bijective_algebraMap bij⟩
  · have hh := congrArg k.incl h
    rw [k.zp_eq, k.zp_eq] at hh
    exact IsFractionRing.injective ℤ_[p] ℚ_[p] (bij.1 hh)
  · obtain ⟨a, ha⟩ := bij.2 (k.incl x)
    have hi := (k.integral _).mp ⟨x, ha.symm⟩
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_algebraMap_iff.mp hi)
    exact ⟨b, k.inj (by rw [k.zp_eq, hb, ha])⟩

private theorem firstGenerated (k : DiscFields D 0) (e : CyclotomicPoints P U)
    (h : e.h = -familyDivisionFactor G v v ℤ₀ 0) :
    Algebra.adjoin ℚ_[p] {k.red (toDivisionDisc G v v ℤ₀ 1 (1 + e.h))} = ⊤ := by
  let S := Algebra.adjoin ℚ_[p] {k.red (toDivisionDisc G v v ℤ₀ 1 (1 + e.h))}
  have hx : k.red (incl[1] PowerSeries.X) ∈ S := by
    have hz : G.localDivisionFactor v v 0 = PowerSeries.X := PowerSeries.map_X _
    have hm : k.red (toDivisionDisc G v v ℤ₀ 1 (1 + e.h)) ∈ S :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [h, familyDivisionFactor, hz, ← sub_eq_add_neg, map_sub, map_one, map_sub, map_one] at hm
    have hh := S.sub_mem S.one_mem hm
    rw [sub_sub_cancel] at hh
    exact hh
  exact top_unique fun x _ => discGeneration U.hw 1 k.red RingHomSurjective.is_surjective
    k.kernel S (discConstants (D := D) 1 k.red k.ι k.embedding S) hx x

private theorem firstDivisionAt (M : MultiplicativeBase) (p : ℕ) [Fact p.Prime]
    (hφ : ∀ (v : HeightOneSpectrum ℤ₀) (s : LocalGround M.ground v v),
      M.G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ v.asIdeal.absNorm) :
    Nonempty (FirstDivision M p) := by
  obtain ⟨_, _, v, s, _, _, _, _, hv, hn, hr, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p (Fact.out : p.Prime)
  obtain ⟨P, C, _⟩ := local_space_witness p
  obtain ⟨U⟩ := divisionTower_exists M.G s.liesOver hv
  obtain ⟨J⟩ := periodEvaluation_exists P U
  obtain ⟨b⟩ := ramifiedCompletion_exists J
  obtain ⟨d, _⟩ := periodMap b
  obtain ⟨k⟩ := discFields_exist d 0
  let s' := canonicalLocalGround M.ground U.hw
  obtain ⟨e, he⟩ := firstDivisionPoints P U s' (by rw [M.factor, hn]) (by rw [hφ v s', hn])
  let coeff (j : ℕ) := ((d.ε j).comp (toDivisionDisc M.G v v ℤ₀ j)).comp
    (algebraMap ℤ₀ (LocalDisc ℚ ℚ v ℤ₀))
  let L : FixedLeg M.G ⟨v, v, U.hw, 0⟩ C :=
    { tower := U
      J := J
      d := d
      coeff := coeff 0
      onA := fun j => by
        let a := Rat.ringOfIntegersEquiv.symm
        have h : (coeff j).comp a.toRingHom = (coeff 0).comp a.toRingHom := Subsingleton.elim _ _
        exact RingHom.ext fun x => by
          obtain ⟨i, rfl⟩ := a.surjective x
          exact RingHom.congr_fun h i }
  have hf := Ideal.inertiaDeg_eq_one_of_surjective
    Rat.algebraMap_int_ringOfIntegers_bijective.surjective v.asIdeal
  obtain ⟨ho, hu⟩ := firstOrigin k
  exact ⟨⟨v, U.hw, hn, by rw [hr, hf, mul_one], P, C, L, e, he, k, ho, hu,
    firstGenerated k e he⟩⟩

end

/-- Paper: Complete IV.2.9.1–2, p. 438. Simultaneously choose compatible
roots and actual periods at every rational prime. -/
theorem firstDivision_exists :
    ∃ M : MultiplicativeBase, ∀ (p : ℕ) [Fact p.Prime], Nonempty (FirstDivision M p) := by
  obtain ⟨M, hφ⟩ := simultaneousMultiplicativeBase
  exact ⟨M, fun p _ => firstDivisionAt M p hφ⟩


/-- Paper: Complete IV.2.9.1, p. 438. A comparison written on columns in
one global basis. The zero index is the step from the origin to the first divisor. -/
@[expose] def EdgeMatrix {X : Shtuka.{0,0,0,0} M.G ℤ₀ n}
    (e : Module.Basis (Fin n) S₀ X.carrier) (x : PunctureIndex ℚ ℚ)
    (A : Matrix (Fin n) (Fin n) (PuncturedDivisionDisc M.G x.v x.w ℤ₀ (x.level + 1))) : Prop :=
  ∀ j, X.edge x.v x.w x.liesOver x.level
    (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e j))) =
      ∑ i, PullbackModule.tmul _ (A i j) (e i)

variable (ℓ : FirstDivision M p)
local notation "Dₚ" => LocalDisc ℚ ℚ ℓ.v ℤ₀
local notation "Dₜ" => AdicLocalRing M.G ℓ.v ℓ.v ℤ₀
local notation "tₚ" => familyDivisionFactor M.G ℓ.v ℓ.v ℤ₀ 1
local notation "δ" => IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := Dₜ) tₚ)
local notation "J₁" => ℓ.leg.J
local notation "i₁" => PeriodEvaluation.i J₁ 1
local notation "ι" => algebraMap ℓ.leg.J.W.P (Localization.Away (i₁ tₚ))

/-- Paper: Complete Example IV.2.9.1.1, p. 438. One adic matrix at p,
restricted at *every* divisor by AdicExtensionAt, and the identity at
the other primes. The BKF matrix uses i₁ and the residue matrix uses
the induced Witt reduction, which sends the roots to one. -/
structure AdicMatrixExample (A : Matrix (Fin n) (Fin n) Dₜ)
    (D : ShtukaDatum p n) where
  X : Shtuka.{0,0,0,0} M.G ℤ₀ n
  e : Module.Basis (Fin n) S₀ X.carrier
  elsewhere (x : PunctureIndex ℚ ℚ) (_ : x.v ≠ ℓ.v) : EdgeMatrix (X := X) e x 1
  a : AdicExtensionAt X ℓ.v ℓ.v ℓ.leg.tower.hw
  matrix (j) : a.adicComp (PullbackModule.tmul _ 1 (e j)) =
    ∑ i, PullbackModule.tmul _ (A i j) (e i)
  B : FrobeniusSpecialization J₁ a
  bkf (j) : B.bkf.linear (PullbackModule.tmul _ 1
    (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e j)))) =
      ∑ i, PullbackModule.tmul ι (B.extend (A i j))
        (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e i)))
  res : ℓ.leg.J.W.P →+* W₀[p]
  residue_frob (x) : res (ℓ.leg.J.W.φ x) = WittVector.frobenius (res x)
  residue_ker (x) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    (res x).coeff 0 = 0 ↔ ¬ IsUnit (ℓ.leg.J.W.modπ x)
  zero : res (i₁ ℓ.cyclo.h) = 0
  prime : res (i₁ tₚ) = p
  reduce : Localization.Away (i₁ tₚ) →+* Q₀[p]
  comm : reduce.comp ι = (algebraMap W₀[p] Q₀[p]).comp res
  residue : D.b.val = A.map (reduce.comp B.extend)
  factors : CyclicFactors J₁
  cyclic : CyclicBKF factors B

/-- Paper: Complete Example IV.2.9.1.1 (sht:Tate), p. 438. The
covariant line has multiplier t⁻¹, specializing to i₁(t)⁻¹ and then
p⁻¹. The dual is the first-factor twist of §IV.2.1 and has a simple zero.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem tate_line_and_dual :
    let A := Matrix.diagonal (fun _ : Fin 1 => δ⁻¹.val)
    ∃ (D : ShtukaDatum p 1) (X : AdicMatrixExample ℓ A D),
      D.μ = shimuraMu 1 1 ∧ D.b.val 0 0 = (p : Q₀[p])⁻¹ ∧
      D.Newton (fun _ => -1) ∧ D.ShimuraAdmissible ∧
      X.B.extend (A 0 0) * ι (i₁ tₚ) = 1 ∧ ι (i₁ tₚ) ≠ 1 ∧
      hodgeType X.X ℓ.hw 0 = (fun _ => -1) ∧
      hodgeType (firstFactorTwistAdicLine M.G ℤ₀ ℓ.v ℓ.v ℓ.hw).toShtuka ℓ.hw 0 =
        (fun _ => 1) ∧
      ∃ (Y : LegCurve p) (ES : LegEndSystem Y),
        Nonempty (CyclicComparison ℓ.C Y ES X.cyclic) ∧
        ∃ (K : TateLevel p 1) (S : LocalShtukaSpace Y D K),
          K.K = ⊤ ∧ Nonempty (SmoothPeriodAtlas (Y := Y) S.sht) ∧
          Nonempty (S.sht.obj.obj (op ℓ.C.test)) := by sorry

end Masullo.PartIV.Shtukas
