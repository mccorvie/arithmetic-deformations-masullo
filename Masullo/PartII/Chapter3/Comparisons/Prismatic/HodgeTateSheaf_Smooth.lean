module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Smooth_Imports

/-!
# The completion of a smooth scheme over a bounded prism is smooth

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2 (p. 11) and §4 (p. 36).
Complete, Theorem II.3.8.3.1, p. 209.

`SmoothPadic` asks for local presentations by `p`-adically complete algebras which are completely
flat over the residue ring `A / I`. For a crystalline prism this is immediate, as `p = 0` there.
Here the prism is any bounded prism. The bound on `p`-power torsion in `A / I` passes to a flat
algebra `T` and to its completion, so the map from `T` to its completion has uniquely
`p`-divisible kernel and cokernel, and these have no Tor against `A / (I, p)`.

The algebraic lemmas follow `Masullo.Foundations.PrismaticSite.EtaleDescent_Completion`, whose
versions are private and treat the completion of the ring itself.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.HodgeTate

open TauCeti CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

universe u

section FlatTorsion
variable {p b : ℕ} {A R : Type u} [CommRing A] [CommRing R]

private theorem flat_torsion [Algebra A R] [Module.Flat A R]
    (h : ∀ x : A, (∃ m : ℕ, (p : A)^m * x = 0) → (p : A)^b * x = 0) :
    ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0 := by
  let k (m : ℕ) : Ideal A := (LinearMap.mul A A ((p : A)^m)).ker
  have eq (m : ℕ) (x : R) : x ∈ (k m).map (algebraMap A R) ↔ (p : R)^m * x = 0 := by
    unfold k
    rw [LinearMap.mem_map_ker_iff_of_flat, LinearMap.baseChange_tmul,
      ← (Algebra.TensorProduct.rid A R R).injective.eq_iff, Algebra.TensorProduct.rid_tmul,
      map_zero, LinearMap.mul_apply', mul_one, Algebra.smul_def, map_pow, map_natCast]
  rintro x ⟨m, hm⟩
  have le : k m ≤ k b := fun z hz => h z ⟨m, hz⟩
  exact (eq b x).mp (Ideal.map_mono le ((eq m x).mpr hm))

/-- A bound on `p`-power torsion passes to the `p`-adic completion. -/
private theorem completion_torsion {K : Ideal R} (hK : K = Ideal.span {(p : R)})
    (h : ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0) :
    ∀ x : AdicCompletion K R, (∃ m : ℕ, (p : AdicCompletion K R)^m * x = 0) →
      (p : AdicCompletion K R)^b * x = 0 := by
  rintro x ⟨m, hx⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K (n+m) x)
  have hm : (p : R)^m * r ∈ K^(n+m) := by
    have e := congrArg (AdicCompletion.evalₐ K (n+m)) hx
    rw [map_mul, map_pow, map_natCast, ← hr, _root_.map_zero] at e
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
    exact e
  rw [hK, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
  obtain ⟨t, ht⟩ := hm
  have hz : (p : R)^b * (r - p^n*t) = 0 := h _ ⟨m, by
    rw [mul_sub, ← ht, sub_eq_zero, pow_add]
    ring⟩
  have hp : (p : R)^n ∈ K^n := Ideal.pow_mem_pow (hK ▸ Ideal.mem_span_singleton_self _) n
  rw [map_mul, map_pow, map_natCast, AdicCompletion.evalₐ_eq_mk_of_le
    (Nat.le_add_right n m) hr.symm, _root_.map_zero, ← map_natCast (Ideal.Quotient.mk (K^n)),
    ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    show (p : R)^b * r = p^b * t * p^n by linear_combination hz]
  exact Ideal.mul_mem_left _ _ hp
end FlatTorsion

section TorVanishing
variable {R : Type u} [CommRing R]

section Tor

private def quotientSequence {M : Type u} [AddCommGroup M] [Module R M] (I : Submodule R M) :
    ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)

private theorem quotient_exact {M : Type u} [AddCommGroup M] [Module R M] (I : Submodule R M) :
    (quotientSequence I).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (LinearMap.exact_subtype_mkQ I x).mp hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr I.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective

/-- By symmetry of Tor, multiplication by p acts both by zero and invertibly. -/
private theorem tor_inverted {p : ℕ} (N M : ModuleCat.{u} R)
    (hN : ∀ x : N, p • x = 0) (hM : Function.Bijective (fun x : M => p • x)) (k : ℕ) :
    IsZero (((Tor (ModuleCat R) k).obj N).obj M) := by
  have hi : IsIso (p • 𝟙 M) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (p • 𝟙 M).hom
    rw [ModuleCat.hom_nsmul]
    exact hM
  have hz : p • 𝟙 N = 0 := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_nsmul]
    exact LinearMap.ext hN
  let F := ((tensoringLeft (ModuleCat R)).obj N).leftDerived k
  let G := ((tensoringLeft (ModuleCat R)).obj M).leftDerived k
  have hF : IsIso (p • 𝟙 (F.obj M)) := by rw [← F.map_id, ← F.map_nsmul]; infer_instance
  have hG : p • 𝟙 (G.obj N) = 0 := by rw [← G.map_id, ← G.map_nsmul, hz, G.map_zero]
  obtain ⟨e⟩ := tor_symm_canonically_iso R k
  let i : F.obj M ≅ G.obj N := (e.app N).app M
  have he : 𝟙 (F.obj M) = 0 := by
    apply (cancel_mono (p • 𝟙 (F.obj M))).mp
    rw [Category.id_comp, zero_comp]
    apply (cancel_mono i.hom).mp
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
    simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero] using
      congrArg (i.hom ≫ ·) hG
  exact (IsZero.iff_id_eq_zero _).mpr he

private theorem tor_of_kernel_cokernel {p : ℕ} (N : ModuleCat.{u} R)
    (hN : ∀ x : N, p • x = 0)
    {M S : Type u} [AddCommGroup M] [Module R M] [Module.Flat R M] [AddCommGroup S] [Module R S]
    (f : M →ₗ[R] S)
    (hk : Function.Bijective (fun x : LinearMap.ker f => p • x))
    (hc : Function.Bijective (fun x : S ⧸ LinearMap.range f => p • x)) (k : ℕ) :
    IsZero (((Tor (ModuleCat R) (k+1)).obj N).obj (ModuleCat.of R S)) := by
  let F := (tensoringLeft (ModuleCat R)).obj N
  let U : ShortComplex (ModuleCat.{u} R) :=
    ModuleCat.shortComplexOfCompEqZero f.ker.subtype f.rangeRestrict (by
      ext x
      exact x.property)
  have hU : U.ShortExact := by
    have : Mono U.f := (ModuleCat.mono_iff_injective _).mpr f.ker.subtype_injective
    have : Epi U.g := (ModuleCat.epi_iff_surjective _).mpr (by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩)
    refine ⟨?_⟩
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => ⟨⟨x, congrArg Subtype.val (show f.rangeRestrict x = 0 from hx)⟩, rfl⟩
  have h₁ : IsZero ((F.leftDerived k).obj U.X₁) := tor_inverted N _ hN hk k
  have h₂ : IsZero ((F.leftDerived (k+1)).obj U.X₂) :=
    (_root_.isZero_Tor_succ_of_flat (ModuleCat.of R M) N k).of_iso
      (((tor_symm_canonically_iso R (k+1)).some.app N).app (ModuleCat.of R M))
  have h₃ : IsZero ((F.leftDerived (k+1)).obj U.X₃) :=
    (F.leftDerived_exact_δ₁ hU k).isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)
  have h₄ := tor_inverted N (ModuleCat.of R (S ⧸ f.range)) hN hc (k+1)
  exact (F.leftDerived_exact (quotient_exact f.range) (k+1)).isZero_X₂
    (h₃.eq_of_src _ _) (h₄.eq_of_tgt _ _)

end Tor

section CompletionMap

variable {R S : Type u} [CommRing R] [CommRing S] [Module R S] {p b : ℕ}

/-- For a map inducing isomorphisms modulo every power of p, the common torsion
bound makes its kernel and cokernel uniquely p-divisible. -/
private theorem ker_coker (f : R →ₗ[R] S)
    (hR : ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0)
    (hS : ∀ x : S, (∃ m : ℕ, (p : S)^m * x = 0) → (p : S)^b * x = 0)
    (hs : ∀ (x : S) (n : ℕ), ∃ r : R, (p : S)^n ∣ x - f r)
    (hi : ∀ (r : R) (n : ℕ), (p : S)^n ∣ f r → (p : R)^n ∣ r) :
    Function.Bijective (fun x : LinearMap.ker f => p • x) ∧
    Function.Bijective (fun x : S ⧸ LinearMap.range f => p • x) := by
  have hf (r : R) (n : ℕ) : f (p^n*r) = (p : S)^n * f r := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have kill {T : Type u} [CommRing T]
      (h : ∀ x : T, (∃ m : ℕ, (p : T)^m * x = 0) → (p : T)^b * x = 0)
      {x : T} (hx : (p : T) * x = 0) (hd : (p : T)^b ∣ x) : x = 0 := by
    obtain ⟨y, rfl⟩ := hd
    exact h y ⟨b+1, by rwa [pow_succ', mul_assoc]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply kill hR
    · rw [mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    · apply hi
      rw [map_sub, show f x = 0 from x.property, show f y = 0 from y.property, sub_zero]
      exact dvd_zero _
  · rintro ⟨x, hx⟩
    change f x = 0 at hx
    obtain ⟨r, rfl⟩ := hi x (b+1) (hx.symm ▸ dvd_zero _)
    rw [hf] at hx
    refine ⟨⟨p^b*r, show f _ = 0 by rw [hf]; exact hS _ ⟨b+1, hx⟩⟩, ?_⟩
    apply Subtype.ext
    change p • ((p : R)^b*r) = (p : R)^(b+1)*r
    rw [nsmul_eq_mul, pow_succ', mul_assoc]
  · suffices ∀ x : S ⧸ f.range, p • x = 0 → x = 0 by
      intro x y h
      exact sub_eq_zero.mp (this _ (by rw [smul_sub]; exact sub_eq_zero.mpr h))
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective f.range x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, nsmul_eq_mul] at hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨r, t, ht⟩ := hs y b
    have hv : (p : S)^(b+1) ∣ f (z - p*r) := by
      rw [map_sub, hz, ← nsmul_eq_mul p r, map_nsmul, nsmul_eq_mul, ← mul_sub, ht,
        ← mul_assoc, ← pow_succ']
      exact dvd_mul_right _ _
    obtain ⟨u, hu⟩ := hi _ _ hv
    have hu' := congrArg f hu
    rw [map_sub, hz, ← nsmul_eq_mul p r, map_nsmul, nsmul_eq_mul, hf,
      ← mul_sub, pow_succ', mul_assoc] at hu'
    have eq : y - f r - p^b * f u = 0 := kill hS
      (by rw [mul_sub, hu', sub_self]) (by rw [ht, ← mul_sub]; exact dvd_mul_right _ _)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨p^b*u+r, by rw [map_add, hf, ← sub_eq_zero.mp eq, sub_add_cancel]⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective f.range x
    obtain ⟨r, t, ht⟩ := hs y 1
    rw [pow_one] at ht
    refine ⟨Submodule.Quotient.mk t, ?_⟩
    dsimp only
    rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, ← ht, Submodule.Quotient.mk_sub,
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f r), sub_zero]

end CompletionMap
end TorVanishing

section Completion
variable {p b : ℕ} {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

private theorem completion_dvd {K : Ideal T} (hK : K = Ideal.span {(p : T)}) (n : ℕ)
    (x : AdicCompletion K T) : (p : AdicCompletion K T)^n ∣ x ↔
      x ∈ (K^n).map (algebraMap T (AdicCompletion K T)) := by
  have e : (K^n).map (algebraMap T (AdicCompletion K T)) =
      Ideal.span {(p : AdicCompletion K T)^n} := by
    rw [congrArg (· ^ n) hK, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      map_pow, map_natCast]
  rw [e, Ideal.mem_span_singleton]

/-- The `p`-adic completion of a flat algebra over a ring with bounded `p`-power torsion is
completely flat. The kernel and cokernel of the completion map are uniquely `p`-divisible. -/
private theorem completion_completelyFlat [Module.Flat R T] {K : Ideal T}
    (hK : K = Ideal.span {(p : T)})
    (h : ∀ x : R, (∃ m : ℕ, (p : R)^m * x = 0) → (p : R)^b * x = 0) :
    IsCompletelyFlatModule R (Ideal.span {(p : R)}) (ModuleCat.of R (AdicCompletion K T)) := by
  have fg : K.FG := hK ▸ ⟨{(p : T)}, by simp⟩
  have hT := flat_torsion (R := T) h
  let S := AdicCompletion K T
  obtain ⟨hk, hc⟩ := ker_coker (Algebra.linearMap T S) hT (completion_torsion hK hT)
    (fun x n => by
      obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n x
      exact ⟨r, (completion_dvd hK n _).mpr hr⟩)
    (fun r n hr => by
      have := (AdicCompletion.algebraMap_mem_map_pow_iff n).mp ((completion_dvd hK n _).mp hr)
      rwa [hK, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this)
  let I : Ideal R := Ideal.span {(p : R)}
  let N := ModuleCat.of R (R ⧸ I)
  have hN : ∀ x : N, p • x = 0 := fun x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change p • Ideal.Quotient.mk I r = 0
    rw [← map_nsmul, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (tor_of_kernel_cokernel N hN ((Algebra.linearMap T S).restrictScalars R) hk hc k).of_iso
      (((tor_symm_canonically_iso R (k+1)).some.app (ModuleCat.of R S)).app N)
  · have eT : I.map (algebraMap R T) = K := by
      rw [hK, Ideal.map_span, Set.image_singleton, map_natCast]
    have eS : I.map (algebraMap R S) = K.map (algebraMap T S) := by
      refine Eq.trans ?_ (congrArg (Ideal.map (algebraMap T S)) eT)
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    have e1 : (K^1).map (algebraMap T S) = K.map (algebraMap T S) :=
      congrArg (Ideal.map (algebraMap T S)) (pow_one K)
    let q : T ⧸ I.map (algebraMap R T) →+* S ⧸ I.map (algebraMap R S) :=
      Ideal.quotientMap _ (algebraMap T S) (by
        rw [eT, eS]; exact Ideal.le_comap_map)
    have hq : Function.Bijective q := by
      refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
      · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hx' : algebraMap T S t ∈ K.map (algebraMap T S) :=
          eS ▸ Ideal.Quotient.eq_zero_iff_mem.mp hx
        refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
        rw [eT, ← pow_one K]
        exact (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp (e1.symm ▸ hx')
      · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg 1 s
        refine ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.mpr ?_).symm⟩
        rw [eS, ← e1]
        exact hr
    let l : (T ⧸ I.map (algebraMap R T)) →ₗ[R ⧸ I] (S ⧸ I.map (algebraMap R S)) :=
      { toFun := q
        map_add' := map_add q
        map_smul' := fun a x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl }
    have hT' : Module.Flat (R ⧸ I) (T ⧸ I.map (algebraMap R T)) :=
      Module.Flat.of_linearEquiv
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv
    exact Module.Flat.of_linearEquiv
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv.symm.trans
        (LinearEquiv.ofBijective l hq).symm)
end Completion

section Levels
variable {R T T' : Type u} [CommRing R] [CommRing T] [CommRing T'] [Algebra R T]

/-- The quotient of an algebra by an extended ideal is a pushout. -/
private theorem quotient_pushout (I : Ideal R) (q : T →+* T') (hq : Function.Surjective q)
    (hk : RingHom.ker q = I.map (algebraMap R T)) :
    ∃ i : R ⧸ I →+* T', IsPushout (CommRingCat.ofHom (algebraMap R T))
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom q) (CommRingCat.ofHom i) := by
  let i : R ⧸ I →+* T' := Ideal.Quotient.lift I (q.comp (algebraMap R T)) fun a ha =>
    RingHom.mem_ker.mp (hk.ge (Ideal.mem_map_of_mem _ ha))
  have hs (s : PushoutCocone (CommRingCat.ofHom (algebraMap R T))
      (CommRingCat.ofHom (Ideal.Quotient.mk I))) : RingHom.ker q ≤ RingHom.ker s.inl.hom := by
    rw [hk, Ideal.map_le_iff_le_comap]
    intro a ha
    exact (ConcreteCategory.congr_hom s.condition a).trans
      ((congrArg s.inr.hom (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero _))
  refine ⟨i, ⟨⟨CommRingCat.hom_ext (RingHom.ext fun _ => rfl)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom ((q.liftOfSurjective hq) ⟨s.inl.hom, hs s⟩)) (fun s => ?_)
    (fun s => ?_) (fun s m h₁ _ => ?_)⟩⟩⟩
  · exact CommRingCat.hom_ext (RingHom.liftOfSurjective_comp q hq _)
  · apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    exact (RingHom.liftOfSurjective_comp_apply q hq _ (algebraMap R T a)).trans
      (ConcreteCategory.congr_hom s.condition a)
  · apply CommRingCat.hom_ext
    refine RingHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hq y
    exact (ConcreteCategory.congr_hom h₁ x).trans
      (RingHom.liftOfSurjective_comp_apply q hq ⟨s.inl.hom, hs s⟩ x).symm
end Levels

section Target
open PadicFormalTarget
variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)
local notation "R₀" => (P.obj.carrier ⧸ P.obj.prism.ideal)

/-- Completion by base change is functorial over the residue base. -/
private def completeOver : Over (Spec (CommRingCat.of R₀)) ⥤ PadicFormalTarget P where
  obj X := ofScheme P X.hom
  map f :=
    { app n := ((Over.pullback (baseMap P n)).map f).left
      over n := Over.w ((Over.pullback (baseMap P n)).map f)
      naturality n := by
        apply pullback.hom_ext
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc] }
  map_id X := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_id X)
  map_comp f g := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_comp f g)

/-- Each level of a map of completions is a base change of the original map. -/
private theorem completeOver_cartesian {X Y : Over (Spec (CommRingCat.of R₀))} (f : X ⟶ Y)
    (n : ℕ) : IsPullback (pullback.fst X.hom (baseMap P n)) (((completeOver P).map f).app n) f.left
      (pullback.fst Y.hom (baseMap P n)) := by
  have e : ((completeOver P).map f).app n ≫ pullback.fst Y.hom (baseMap P n) =
      pullback.fst X.hom (baseMap P n) ≫ f.left := pullback.lift_fst _ _ _
  refine (IsPullback.of_right ?_ e (IsPullback.of_hasPullback Y.hom (baseMap P n)).flip).flip
  have h₁ : ((completeOver P).map f).app n ≫ pullback.snd Y.hom (baseMap P n) =
      pullback.snd X.hom (baseMap P n) := ((completeOver P).map f).over n
  rw [h₁, Over.w f]
  exact (IsPullback.of_hasPullback X.hom (baseMap P n)).flip

/-- The map from the spectrum of the completion of an algebra to its spectrum. -/
private def completionMap (T : Type u) [CommRing T] [Algebra R₀ T] (K : Ideal T) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R₀ (AdicCompletion K T)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R₀ T))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap T (AdicCompletion K T)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- The reductions of a flat algebra and of its `p`-adic completion agree. -/
private theorem completion_levels (T : Type u) [CommRing T] [Algebra R₀ T] (K : Ideal T)
    (hK : K = Ideal.span {(p : T)}) (n : ℕ) :
    IsIso (((completeOver P).map (completionMap P T K)).app
            n) := by
  let S := AdicCompletion K T
  let I : Ideal R₀ := Ideal.span {(p : R₀)} ^ (n+1)
  have fg : K.FG := hK ▸ ⟨{(p : T)}, by simp⟩
  have eT : I.map (algebraMap R₀ T) = K^(n+1) := by
    rw [hK, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]
  have eS : I.map (algebraMap R₀ S) = (K^(n+1)).map (algebraMap T S) := by
    refine Eq.trans ?_ (congrArg (Ideal.map (algebraMap T S)) eT)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let q : S →+* T ⧸ K^(n+1) := (AdicCompletion.evalₐ K (n+1)).toRingHom
  have hqm : q.comp (algebraMap T S) = Ideal.Quotient.mk (K^(n+1)) :=
    RingHom.ext (AdicCompletion.evalₐ_of K (n+1))
  have hq : Function.Surjective q := fun y => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap T S t, RingHom.congr_fun hqm t⟩
  obtain ⟨i, hi⟩ := quotient_pushout I q hq
    ((AdicCompletion.ker_evalₐ_eq_map_powTC fg (n+1)).trans eS.symm)
  obtain ⟨j, hj⟩ := quotient_pushout I (Ideal.Quotient.mk (K^(n+1))) Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans eT.symm)
  have hij : i = j := by
    apply Ideal.Quotient.ringHom_ext
    have h₁ : i.comp (Ideal.Quotient.mk I) = q.comp (algebraMap R₀ S) :=
      (congrArg CommRingCat.Hom.hom hi.w).symm
    have h₂ : j.comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk (K^(n+1))).comp (algebraMap R₀ T) :=
      (congrArg CommRingCat.Hom.hom hj.w).symm
    rw [h₁, h₂, ← hqm, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  subst hij
  have pi := isPullback_SpecMap_of_isPushout _ _ _ _ hi
  have pj := isPullback_SpecMap_of_isPushout _ _ _ _ hj
  let a := pi.isoPullback
  let b := pj.isoPullback
  have key : a.hom ≫ ((completeOver P).map (completionMap P T K)).app n = b.hom := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·)
        (completeOver_cartesian P (completionMap P T K) n).w.symm).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pi.isoPullback_hom_fst).trans ?_)
      refine Eq.trans ?_ pj.isoPullback_hom_fst.symm
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hqm]
    · refine (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·)
        (((completeOver P).map (completionMap P T K)).over n)).trans ?_)
      exact pi.isoPullback_hom_snd.trans pj.isoPullback_hom_snd.symm
  rw [(Iso.eq_inv_comp a).mpr key]
  exact (a.symm ≪≫ b).isIso_hom

private theorem flatAffinePresentation {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of R)) [Flat g] [IsAffine Z] :
    ∃ (T : CommAlgCat.{u} R), Module.Flat R T ∧
      Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≅ Over.mk g) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ g)
  let : Algebra R Γ(Z, ⊤) := φ.hom.toAlgebra
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance)
  exact ⟨CommAlgCat.of R Γ(Z, ⊤), hflat, ⟨Over.isoMk Z.isoSpec.symm hφ.symm⟩⟩

/-- The completion of an affine smooth scheme over the residue base. -/
private theorem affine_smooth {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of R₀)) [Smooth g]
    [IsAffine Z] : SmoothPadic P (ofScheme P g) := by
  obtain ⟨T, hflat, ⟨e⟩⟩ := flatAffinePresentation g
  let K : Ideal T := Ideal.span {(p : T)}
  have fg : K.FG := ⟨{(p : T)}, by simp [K]⟩
  let S : CommAlgCat.{u} R₀ := CommAlgCat.of R₀ (AdicCompletion K T)
  have h₀ : IsAdicComplete (Ideal.span {(p : T)}) (AdicCompletion K T) :=
    AdicCompletion.isAdicComplete fg
  have h : IsAdicComplete (Ideal.span {(p : S)}) S :=
    (IsAdicComplete.span_natCast_iff (R := T) (S := AdicCompletion K T) p).mp h₀
  have h' : IsAdicComplete (Ideal.span {(p : R₀)}) S :=
    (IsAdicComplete.span_natCast_iff (R := R₀) (S := AdicCompletion K T) p).mpr h
  obtain ⟨b, hb⟩ := P.obj.prism.isBounded_iff.mp P.property
  have hl := completion_levels P T K rfl
  let i : ofSpf P S h ⟶ ofScheme P g :=
    (completeOver P).map (completionMap P T K) ≫
      (completeOver P).map e.hom
  have hi (n : ℕ) : IsIso (i.app n) := by
    have h₁ := hl n
    have h₂ : IsIso (((completeOver P).map e.hom).app n) :=
      inferInstanceAs (IsIso ((Over.pullback (baseMap P n) ⋙ Over.forget _).map e.hom))
    exact IsIso.comp_isIso' h₁ h₂
  refine ⟨fun n => inferInstanceAs (Smooth (pullback.snd g (baseMap P n))), fun x =>
    ⟨S, h, i, IsDerivedComplete.of_isAdicComplete, completion_completelyFlat rfl hb,
      fun n => inferInstance, (i.app 0).surjective x⟩⟩

/-- Paper: BS §1.2, p. 11 and §4, p. 36. The `p`-adic completion of an arbitrary smooth scheme
over the residue base of a bounded prism is a smooth formal target. -/
theorem ofScheme_smooth {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of R₀)) [Smooth g] :
    SmoothPadic P (ofScheme P g) := by
  apply OpenDescent.smoothPadic_of_local
  · exact fun n => inferInstanceAs (Smooth (pullback.snd g (baseMap P n)))
  · intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pullback.fst g (baseMap P 0) x)) isOpen_univ
    have : IsAffine (U : Scheme) := hU
    let j : Over.mk ((Scheme.Opens.ι U) ≫ g) ⟶ Over.mk g := Over.homMk (Scheme.Opens.ι U) rfl
    have hj (n : ℕ) := completeOver_cartesian P j n
    refine ⟨ofScheme P ((Scheme.Opens.ι U) ≫ g), (completeOver P).map j, affine_smooth P _,
      fun n => ?_, ?_⟩
    · exact MorphismProperty.of_isPullback (hj n)
        (inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U)))
    · obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (hj 0) (⟨_, hz⟩ : U) x rfl
      exact ⟨y, hy⟩
end Target

end Masullo.Foundations.PrismaticSite.HodgeTate
end
end
