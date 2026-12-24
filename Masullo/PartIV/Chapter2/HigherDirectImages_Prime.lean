module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Masullo.PartIV.Chapter2.HigherDirectImages_Prime_Imports

/-! Complete IV.2.5.3, p. 427. The prime-coefficient calculation.
A p-adic basis compares the coefficient groups additively at cofinal levels.
No choice of transition maps between the finite-level identifications is needed. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Prime
open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory Limits
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section
variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]
  [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
private theorem group_equiv (n : ℕ) :
    Nonempty ((R ⧸ Ideal.span {(p : R)^n}) ≃+ (Fin (Module.finrank ℤ_[p] R) → ZMod (p^n))) := by
  let d := Module.finrank ℤ_[p] R
  let e : R ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := (Module.finBasis ℤ_[p] R).equivFun
  let u : ℤ_[p] →+* ZMod (p^n) := PadicInt.toZModPow n
  let f : R →+ (Fin d → ZMod (p^n)) :=
    { toFun := fun r i => u (e r i)
      map_zero' := by funext i; simp
      map_add' := by intro a b; ext i; simp }
  have hs : Function.Surjective f := by
    intro v
    choose w hw using fun i => ZMod.ringHom_surjective u (v i)
    exact ⟨e.symm w,by change (fun i => u (e (e.symm w) i)) = v; rw [e.apply_symm_apply]; exact funext hw⟩
  have hk (z : R) : f z = 0 ↔ z ∈ Ideal.span {(p : R)^n} := by
    have hr (b) : u b = 0 ↔ (p : ℤ_[p])^n ∣ b := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    have ht (y : R) : e ((p : R)^n*y) = (p : ℤ_[p])^n • e y := by
      rw [← map_smul,Algebra.smul_def,map_pow,map_natCast]
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hz
      choose a ha using fun i => (hr (e z i)).mp (congr_fun hz i)
      exact ⟨e.symm a, e.injective (by rw [ht,e.apply_symm_apply]; exact funext ha)⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (hr (e _ i)).mpr ⟨e y i,by rw [ht]; rfl⟩
  let I := Ideal.span {(p : R)^n}
  let v := QuotientAddGroup.lift I.toAddSubgroup f (fun z hz => (hk z).mpr hz)
  refine ⟨AddEquiv.ofBijective v ⟨?_,?_⟩⟩
  · intro a b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    intro he
    apply Ideal.Quotient.eq.mpr
    exact (hk _).mp ((map_sub f a b).trans (sub_eq_zero.mpr he))
  · intro z
    obtain ⟨r,rfl⟩ := hs z
    exact ⟨Ideal.Quotient.mk I r,rfl⟩
end

section
universe w
variable {A B : AddCommGrpCat.{w}}
private theorem eval_sum {ι : Type} (s : Finset ι) (f : ι → (A ⟶ B)) (z : A) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,← ih]; rfl

private theorem card_pi (T : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{w}) [T.Additive]
    (M : Type 1) [AddCommGroup M] (d : ℕ) :
    Nat.card (T.obj (AddCommGrpCat.of (Fin d → M))) = Nat.card (T.obj (AddCommGrpCat.of M)) ^ d := by
  let B := AddCommGrpCat.of M
  let A := AddCommGrpCat.of (Fin d → M)
  let i (k : Fin d) : B ⟶ A := AddCommGrpCat.ofHom (AddMonoidHom.single (fun _ => M) k)
  let p (k : Fin d) : A ⟶ B := AddCommGrpCat.ofHom
    (X := Fin d → M) (Y := M) ⟨⟨fun z => z k,rfl⟩,fun _ _ => rfl⟩
  have h (k j : Fin d) : i k ≫ p j = if k = j then 𝟙 B else 0 := by
    split
    · subst j
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
      change Pi.single (M := fun _ : Fin d => M) k (z : M) k = z
      simp
    · rename_i h
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
      change Pi.single (M := fun _ : Fin d => M) k (z : M) j = 0
      simp [Ne.symm h]
  have hh : ∑ k, p k ≫ i k = 𝟙 A := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
    change (∑ k, p k ≫ i k) z = z
    rw [eval_sum]
    funext j
    change (∑ k, Pi.single (M := fun _ : Fin d => M) k ((z : Fin d → M) k) : Fin d → M) j = z j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  let e : T.obj A ≃ (Fin d → T.obj B) :=
    { toFun := fun z k => T.map (p k) z
      invFun := fun v => ∑ k, T.map (i k) (v k)
      left_inv := by
        intro z
        have he := congrArg T.map hh
        rw [T.map_sum,T.map_id] at he
        simp only [T.map_comp] at he
        exact (eval_sum _ (fun k => T.map (p k) ≫ T.map (i k)) z).symm.trans
          (ConcreteCategory.congr_hom he z)
      right_inv := by
        intro v
        funext j
        change (T.map (p j)).hom (∑ k, T.map (i k) (v k)) = v j
        rw [map_sum,Finset.sum_eq_single j]
        · have he : T.map (i j) ≫ T.map (p j) = 𝟙 _ := by rw [← T.map_comp,h,ite_eq_left rfl,T.map_id]
          exact ConcreteCategory.congr_hom he (v j)
        · intro k _ hk
          have he : T.map (i k) ≫ T.map (p j) = 0 := by rw [← T.map_comp,h,ite_eq_right hk,T.map_zero]
          exact ConcreteCategory.congr_hom he (v k)
        · simp }
  exact (Nat.card_congr e).trans (by rw [Nat.card_fun,Nat.card_fin])
end

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
variable (v : HeightOneSpectrum (𝓞 F))
local notation "V" => HeightOneSpectrum.adicCompletionIntegers F v

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension
private theorem free_padics (p : ℕ) [Fact p.Prime] (hp : residueChar v = p) :
    ∃ i : ℤ_[p] →+* V,
      letI := i.toAlgebra
      Module.Finite ℤ_[p] V ∧ Module.Free ℤ_[p] V := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pp
  have hpw : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hp]
    exact CharP.cast_eq_zero _ _
  have : v.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := 𝓞 ℚ) v.isPrime.ne_top pp).mpr hpw
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) pp
  let f := adicCompletionIntegersExtension ℚ F q v
  let z := f.comp e.toRingEquiv.toRingHom
  let := z.toAlgebra
  let : Algebra ℤ_[p] (q.adicCompletionIntegers ℚ) := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] (q.adicCompletionIntegers ℚ) V := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [algebraMap_adicCompletionIntegersExtensionAlgebra ℚ F q v]
    rfl
  have : Module.Finite ℤ_[p] (q.adicCompletionIntegers ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℤ_[p] _) e.surjective
  have : Module.Finite ℤ_[p] V := Module.Finite.trans (q.adicCompletionIntegers ℚ) V
  have : Module.IsTorsionFree ℤ_[p] V := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((adicCompletionIntegersExtension_injective ℚ F q v).comp e.injective)
  exact ⟨z, inferInstance, inferInstance⟩

private theorem size (m : ℕ) :
    Nat.card (V ⧸ Ideal.span {canonicalLocalUniformizer v ^ m}) = v.asIdeal.absNorm ^ m := by
  rw [← v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := F)]
  apply TauCeti.natCard_eq_pow_of_length_eq
  change Ring.ord V (canonicalLocalUniformizer v ^ m) = (m : ℕ∞)
  have h := canonicalLocalUniformizer_irreducible v
  rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero h.ne_zero),Ring.ord_of_irreducible h,nsmul_eq_mul,mul_one]

private theorem coeff (p : ℕ) [Fact p.Prime] (hp : residueChar v = p) :
    ∃ e d : ℕ, 0 < e ∧ 0 < d ∧ v.asIdeal.absNorm^e = p^d ∧
      ∀ n : ℕ, Nonempty ((V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (e*n)}) ≃+
        (Fin d → ZMod (p^n))) := by
  have hv : ¬ IsUnit (p : V) := by
    rw [v.isUnit_natCast_adicCompletionIntegers_iff]
    intro h
    apply h
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,← hp]
    exact CharP.cast_eq_zero _ _
  obtain ⟨e,he⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : V) ≠ 0)
    (canonicalLocalUniformizer_irreducible v)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero,associated_one_iff_isUnit] at he
    exact hv he
  obtain ⟨u,hf,hb⟩ := free_padics v p hp
  let := u.toAlgebra
  let d := Module.finrank ℤ_[p] V
  have h (n : ℕ) : Nonempty ((V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (e*n)}) ≃+
      (Fin d → ZMod (p^n))) := by
    have hh : Ideal.span {canonicalLocalUniformizer v ^ (e*n)} = Ideal.span {(p : V)^n} := by
      rw [pow_mul,← Ideal.span_singleton_pow,← Ideal.span_singleton_pow (p : V),
        Ideal.span_singleton_eq_span_singleton.mpr he]
    exact ⟨(Ideal.quotEquivOfEq hh).toAddEquiv.trans (group_equiv p n (R := V)).some⟩
  refine ⟨e,d,he0,Module.finrank_pos,?_,h⟩
  have h1 := Nat.card_congr (h 1).some.toEquiv
  rw [Nat.card_fun,Nat.card_fin,size,mul_one,pow_one,Nat.card_eq_fintype_card,ZMod.card] at h1
  exact h1

open AlgebraicGeometry

/-- Order of the finite coefficient cohomology group. -/
@[expose] public def count (Y : Scheme.{0}) (M : Type) [AddCommGroup M] (i : ℕ) : ℕ :=
  Nat.card (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} M))) i)

private theorem count_pi (Y : Scheme.{0}) (i d : ℕ) (B M : Type) [AddCommGroup B] [AddCommGroup M]
    (e : B ≃+ (Fin d → M)) : count Y B i = count Y M i ^ d := by
  let T := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1} ⋙
    Sheaf.functorH.{2,1} Y.smallEtaleTopology i
  let u : ULift.{1} B ≃+ (Fin d → ULift.{1} M) :=
    (AddEquiv.ulift.trans e).trans (AddEquiv.piCongrRight (fun _ => AddEquiv.ulift.symm))
  let w : AddCommGrpCat.of (ULift.{1} B) ≅ AddCommGrpCat.of (Fin d → ULift.{1} M) :=
    AddEquiv.toAddCommGrpIso u
  let h := T.mapIso w
  exact (Nat.card_congr (Equiv.ofBijective h.hom (ConcreteCategory.bijective_of_isIso _))).trans
    (card_pi T (ULift.{1} M) d)

/-- A prime-power order formula with bounded additive error in the exponent. -/
@[expose] public def Growth (Y : Scheme.{0}) (p i r : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ a : ℕ, a ≤ c ∧ count Y (ZMod (p^(n+1))) i = p^(r*(n+1)+a)

private theorem exp_eq {p q e d n r b a c : ℕ} (hp : 1 < p) (hd : 0 < d)
    (hq : q^e = p^d)
    (h : q^(r * (e*n) + a) = (p^(b*n+c))^d) :
    e * (r*n) + a = e * (b*n) + e*c := by
  have he : (p^d)^(r * (e*n)+a) = (p^d)^((b*n+c)*e) := by
    calc
      _ = (q^(r * (e*n)+a))^e := by rw [← hq,← pow_mul,← pow_mul,mul_comm]
      _ = (p^d)^((b*n+c)*e) := by rw [h]; simp only [← pow_mul]; rw [mul_comm (b*n+c) d,mul_assoc]
  have hm := Nat.pow_right_injective (a := p^d) (one_lt_pow₀ hp hd.ne') he
  rw [← mul_add]
  rw [Nat.mul_left_comm e r n,hm,mul_comm]

private theorem slope (Y : Scheme.{0}) (i r b : ℕ)
    (h : ∃ c : ℕ, ∀ n : ℕ, ∃ a : ℕ, a ≤ c ∧
        count Y (V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (n+1)}) i =
          v.asIdeal.absNorm^(r*(n+1)+a))
    (hg : Growth Y (residueChar v) i b) : r = b := by
  let p := residueChar v
  have hp : Fact p.Prime := ⟨residueChar_prime v⟩
  obtain ⟨e,d,he,hd,hq,hu⟩ := coeff v p rfl
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := hg
  let n := a+e*c+1
  have hn : 0 < n := Nat.succ_pos _
  have he' : 0 < e*n := Nat.mul_pos he hn
  have hh : ∀ j : ℕ, j+1 = e*n → ∃ z, z ≤ a ∧
      count Y (V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (e*n)}) i =
        v.asIdeal.absNorm^(r*(e*n)+z) := by
    intro j h'
    rw [← h']
    exact ha j
  obtain ⟨z,hz,ez⟩ := hh (e*n-1) (by omega)
  obtain ⟨w,hw,ew⟩ := hc (a+e*c)
  have eq : v.asIdeal.absNorm^(r*(e*n)+z) = (p^(b*n+w))^d :=
    ez.symm.trans ((count_pi Y i d _ _ (hu n).some).trans (congrArg (· ^ d) ew))
  have eq' := exp_eq (p := p) (Nat.Prime.one_lt hp.out) hd hq eq
  have hw' := Nat.mul_le_mul_left e hw
  have hz' : z < e*n := lt_of_lt_of_le (show z < n by dsimp [n];omega)
    (Nat.le_mul_of_pos_left n he)
  have hw'' : e*w < e*n := lt_of_lt_of_le (show e*w < n by dsimp [n];omega)
    (Nat.le_mul_of_pos_left n he)
  rcases lt_trichotomy r b with h' | h' | h'
  · have hl := Nat.mul_le_mul_left e (Nat.mul_le_mul_right n (show r+1 ≤ b from h'))
    rw [Nat.add_mul,one_mul,Nat.mul_add] at hl
    omega
  · exact h'
  · have hl := Nat.mul_le_mul_left e (Nat.mul_le_mul_right n (show b+1 ≤ r from h'))
    rw [Nat.add_mul,one_mul,Nat.mul_add] at hl
    omega

section ReductionLength
open CochainComplex HomologicalComplex
open scoped nonZeroDivisors

variable {O : Type} [CommRing O]

-- Universal coefficients, keeping both torsion contributions.
private theorem cone_length (L : CochainComplex (ModuleCat.{0} O) ℤ) (i : ℤ) (a : O) :
    Module.length O ((mappingCone (a • 𝟙 L)).homology i) =
      Module.length O ((L.homology i) ⧸ LinearMap.range (LinearMap.lsmul O (L.homology i) a)) +
      Module.length O (LinearMap.ker (LinearMap.lsmul O (L.homology (i+1)) a)) := by
  let T := mappingCone.triangle (a • 𝟙 L)
  have ht := DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 L)
  let m := (homologyMap T.mor₂ i).hom
  let d := (homologyδOfTriangle T i (i+1) rfl).hom
  have h₁ : Function.Exact (homologyMap (a • 𝟙 L) i).hom m :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (homologyMap_exact₂_of_distTriang T ht i)
  have h₂ : Function.Exact m d :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (homologyMap_exact₃_of_distTriang T ht i (i+1) rfl)
  have h₃ : Function.Exact d (homologyMap (a • 𝟙 L) (i+1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (homologyMap_exact₁_of_distTriang T ht i (i+1) rfl)
  rw [homologyMap_smul_id_of_linear] at h₁ h₃
  refine d.length_eq_length_ker_add_length_range.trans ?_
  rw [h₂.linearMap_ker_eq, ← m.quotKerEquivRange.length_eq, h₁.linearMap_ker_eq,
    ← h₃.linearMap_ker_eq]
  rfl

variable [IsDomain O] [IsDiscreteValuationRing O]

private theorem quotient_length (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M]
    (t : O) (ht : Irreducible t) (n : ℕ) :
    let P := LinearMap.range (LinearMap.lsmul O M (t^n))
    Module.length O (M ⧸ P) =
      Module.length O ((Submodule.torsion O M).map P.mkQ) + ↑(Module.finrank O M * n) := by
  intro P
  let T := Submodule.torsion O M
  let b := LinearMap.lsmul O (M ⧸ T) (t^n)
  have h : P.map T.mkQ = LinearMap.range b := by
    rw [← LinearMap.range_comp]
    have he : T.mkQ.comp (LinearMap.lsmul O M (t^n)) = b.comp T.mkQ :=
      LinearMap.ext fun z => T.mkQ.map_smul _ z
    rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr T.mkQ_surjective)]
  have hc : (LinearMap.range b).comap T.mkQ = P ⊔ T := by
    rw [← h, Submodule.comap_map_eq, Submodule.ker_mkQ]
  rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup T P, ← hc,
    LinearMap.length_quotient_comap_of_surjective T.mkQ T.mkQ_surjective]
  have hv := TauCeti.length_quotient_lsmul_eq_finrank_mul_ord (M := M ⧸ T)
    (pow_ne_zero n ht.ne_zero)
  rw [finrank_quotient_eq_of_le_torsion (M' := T) le_rfl, Ring.ord_pow
    (mem_nonZeroDivisors_of_ne_zero ht.ne_zero), Ring.ord_of_irreducible ht, nsmul_eq_mul,
    mul_one, ← Nat.cast_mul] at hv
  exact congrArg (_ + ·) hv

private theorem stage_length (L : CochainComplex (ModuleCat.{0} O) ℤ) (i : ℤ)
    [Module.Finite O (L.homology i)] [Module.Finite O (L.homology (i+1))]
    (t : O) (ht : Irreducible t) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ e : ℕ, e ≤ c ∧
      Module.length O ((derivedElemStage t L n).homology i) =
        ↑(Module.finrank O (L.homology i) * (n+1) + e) := by
  let M := L.homology i
  let N := L.homology (i+1)
  let U := Submodule.torsion O M
  let V₁ := Submodule.torsion O N
  have hU : Module.length O U ≠ ⊤ :=
    Module.length_ne_top_iff.mpr Submodule.torsion_isTorsion.isFiniteLength
  have hV : Module.length O V₁ ≠ ⊤ :=
    Module.length_ne_top_iff.mpr Submodule.torsion_isTorsion.isFiniteLength
  refine ⟨(Module.length O U).toNat + (Module.length O V₁).toNat, fun n => ?_⟩
  let P := LinearMap.range (LinearMap.lsmul O M (t^(n+1)))
  let D := LinearMap.ker (LinearMap.lsmul O N (t^(n+1)))
  have h₁ : Module.length O (U.map P.mkQ) ≤ Module.length O U := by
    rw [TauCeti.length_map_mkQ]
    exact Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)
  have h₂ : Module.length O D ≤ Module.length O V₁ :=
    Submodule.length_mono (fun z hz => (Submodule.mem_torsion_iff z).mpr
      ⟨⟨t^(n+1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ht.ne_zero)⟩, hz⟩)
  refine ⟨_, Nat.add_le_add (ENat.toNat_le_toNat h₁ hU) (ENat.toNat_le_toNat h₂ hV), ?_⟩
  refine (cone_length L i (t^(n+1))).trans ?_
  rw [quotient_length _ _ ht, Nat.cast_add, Nat.cast_add,
    ENat.natCast_toNat (ne_top_of_le_ne_top hU h₁), ENat.natCast_toNat (ne_top_of_le_ne_top hV h₂)]
  exact (congrArg (· + Module.length O D) (add_comm (Module.length O (U.map P.mkQ)) (↑(Module.finrank O M * (n+1))))).trans (add_assoc _ _ _)

end ReductionLength

/-- Paper: Complete IV.2.5.3, p. 427. Recover the rational rank of an integral
étale model from orders with ordinary prime-power coefficients. The possible
torsion errors in the two adjacent degrees are uniformly bounded. -/
public theorem rank_of_growth (Y : Scheme.{0}) (i r : ℕ)
    (L : CochainComplex (ModuleCat.{0} V) ℤ)
    (hf : ∀ j : ℕ, Module.Finite V (L.homology (j : ℤ)))
    (he : ∀ n : ℕ, Nonempty (((derivedElemStage (canonicalLocalUniformizer v) L n).homology
      (i : ℤ)) ≃+ Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (n+1)})))) i))
    (hg : Growth Y (residueChar v) i r) :
    Module.finrank (v.adicCompletion F)
      (PullbackModule (v.adicCompletionIntegers F).subtype (L.homology (i : ℤ))) = r := by
  have : Module.Finite V (L.homology (i : ℤ)) := hf i
  have : Module.Finite V (L.homology ((i : ℤ)+1)) := by
    rw [show (i : ℤ) + 1 = ((i+1 : ℕ) : ℤ) by omega]
    exact hf (i+1)
  have hr : Module.finrank (v.adicCompletion F)
      (PullbackModule (v.adicCompletionIntegers F).subtype (L.homology (i : ℤ))) =
      Module.finrank V (L.homology (i : ℤ)) :=
    (TensorProduct.isBaseChange V (L.homology (i : ℤ)) (v.adicCompletion F)).finrank_eq
  rw [hr]
  apply slope v Y i _ r _ hg
  obtain ⟨c, hc⟩ := stage_length L i (canonicalLocalUniformizer v)
    (canonicalLocalUniformizer_irreducible v)
  refine ⟨c, fun n => ?_⟩
  obtain ⟨e, h, eq⟩ := hc n
  refine ⟨e, h, (Nat.card_congr (he n).some.symm.toEquiv).trans ?_⟩
  rw [TauCeti.natCard_eq_pow_of_length_eq eq,
    v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := F)]

/-- The same growth estimate implies finiteness for residue-field coefficients. -/
public theorem residue_finite (Y : Scheme.{0}) (i r : ℕ) (hg : Growth Y (residueChar v) i r) :
    Finite (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (V ⧸ Ideal.span {canonicalLocalUniformizer v ^ (0+1)})))) i) := by
  let p := residueChar v
  have : Fact p.Prime := ⟨residueChar_prime v⟩
  let k := 𝓞 F ⧸ v.asIdeal
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let t := canonicalLocalUniformizer v
  have ht : Ideal.span {t ^ (0+1)} = IsLocalRing.maximalIdeal V := by
    rw [pow_one, ← (canonicalLocalUniformizer_irreducible v).maximalIdeal_eq]
  let e : (V ⧸ Ideal.span {t ^ (0+1)}) ≃+ k := (Ideal.quotEquivOfEq ht).toAddEquiv.trans
    (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm.toAddEquiv
  let u := e.trans (Module.finBasis (ZMod p) k).equivFun.toAddEquiv
  apply Nat.finite_of_card_ne_zero
  change count Y (V ⧸ Ideal.span {t ^ (0+1)}) i ≠ 0
  rw [count_pi _ _ _ _ _ u]
  apply pow_ne_zero

  obtain ⟨_,h⟩ := hg
  obtain ⟨_,_,he⟩ := h 0
  rw [Nat.zero_add, pow_one] at he
  rw [he]
  exact pow_ne_zero _ (residueChar_prime v).ne_zero

end Masullo.PartIV.Shtukas.DirectImage.Prime
