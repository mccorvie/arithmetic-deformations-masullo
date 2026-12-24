module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Masullo.PartIV.Chapter2.HigherDirectImages_PrimeLimit_Imports

/-! Complete IV.2.5.3.1, p. 427. Passage from the ordinary p-adic rank to
finite coefficient orders. Write Aₙ for degree-i cohomology with coefficients
ℤ/pⁿ and M for its inverse limit. Exactness in the middle for the coefficient
sequences gives ker(M → Aₙ) = pⁿM. Once the images in A₁ stabilize, the maps
Aₙ → Aₙ₊₁ induced by multiplication by p surject on the cokernels of the
projections from M. Thus their lengths stay bounded. Only finiteness of A₁
in this same degree is required. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Prime

open CategoryTheory Opposite Limits
open scoped nonZeroDivisors

section Coefficients

variable (p : ℕ) [Fact p.Prime]

private def reduce {m n : ℕ} (h : m ≤ n) :
    AddCommGrpCat.of (ZMod (p ^ n)) ⟶ AddCommGrpCat.of (ZMod (p ^ m)) :=
  AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom

private def insertPow (m n : ℕ) :
    AddCommGrpCat.of (ZMod (p ^ m)) ⟶ AddCommGrpCat.of (ZMod (p ^ (m+n))) :=
  AddCommGrpCat.ofHom (ZMod.lift (p^m)
    ⟨(p^n) • Int.castAddHom (ZMod (p^(m+n))), by
      change (p^n : ℕ) • (((p^m : ℕ) : ℤ) : ZMod (p^(m+n))) = 0
      rw [Int.cast_natCast, nsmul_eq_mul,
        ← Nat.cast_mul, mul_comm, ← pow_add, ZMod.natCast_self]⟩)

private theorem insert_cast (m n : ℕ) (a : ℤ) :
    insertPow p m n (a : ZMod (p^m)) = (p^n : ℕ) • (a : ZMod (p^(m+n))) :=
  ZMod.lift_coe _ _ a

private theorem insert_injective (m n : ℕ) :
    Function.Injective (insertPow p m n) := by
  apply (injective_iff_map_eq_zero _).2
  intro a
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  rw [insert_cast, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    pow_add, mul_comm (p^m), Nat.cast_mul]
  exact Int.dvd_of_mul_dvd_mul_left
    (Int.ofNat_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))

private theorem insert_exact (m n : ℕ) :
    Function.Exact (insertPow p m n) (reduce p (Nat.le_add_left n m)) := by
  intro a
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  change ZMod.castHom (pow_dvd_pow p (Nat.le_add_left n m)) (ZMod (p^n))
    (a : ZMod (p^(m+n))) = 0 ↔ _
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : ZMod (p^m)), by rw [insert_cast, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [insert_cast, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at hb
    exact (dvd_sub_left (dvd_mul_right _ _)).mp ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow p (Nat.le_add_left n m))).trans hb)

private theorem insert_short (m n : ℕ) :
    ∃ z : insertPow p m n ≫ reduce p (Nat.le_add_left n m) = 0,
      (ShortComplex.mk _ _ z).ShortExact := by
  have hx := insert_exact p m n
  have hz : insertPow p m n ≫ reduce p (Nat.le_add_left n m) = 0 := by
    ext x
    exact (hx _).mpr ⟨x, rfl⟩
  refine ⟨hz, ?_⟩
  exact
    { exact := (ShortComplex.ab_exact_iff_function_exact _).mpr hx
      mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (insert_injective p m n)
      epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr
        (ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_add_left n m))) }

end Coefficients

section Additive
universe v
variable (T : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{v}) [T.Additive] (p : ℕ) [Fact p.Prime]

private theorem nsmul_apply {A B : AddCommGrpCat.{v}} (f : A ⟶ B) (m : ℕ) (x : A) :
    (m • f) x = m • f x := by
  induction m with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact congrArg (· + f x) ih

private theorem annihilated (n : ℕ) (x : T.obj (AddCommGrpCat.of (ZMod (p^n)))) :
    (p^n : ℕ) • x = 0 := by
  have h : (p^n : ℕ) • 𝟙 (AddCommGrpCat.of (ZMod (p^n))) = 0 := by
    ext a
    rw [nsmul_apply]
    change (p^n : ℕ) • (a : ZMod (p^n)) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have e := congrArg (fun f => T.map f) h
  rw [T.map_nsmul, T.map_id, T.map_zero] at e
  exact (nsmul_apply (𝟙 _) (p^n) x).symm.trans (by rw [e]; rfl)

private def level (n : ℕ) : ModuleCat.{v} ℤ_[p] :=
  let M := T.obj (AddCommGrpCat.of (ZMod (p^n)))
  letI : Module (ZMod (p^n)) M := AddCommGroup.zmodModule (annihilated T p n)
  letI : Module ℤ_[p] M := Module.compHom M (PadicInt.toZModPow n)
  ModuleCat.of ℤ_[p] M

private theorem level_killed (n : ℕ) (x : level T p n) : (p : ℤ_[p])^n • x = 0 := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact annihilated T p n x

private theorem approx {n k : ℕ} (x : level T p n) (a : ℤ_[p]) (h : n ≤ k) :
    a • x = a.appr k • x := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k a)
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul]
  obtain ⟨u, hu⟩ := pow_dvd_pow (p : ℤ_[p]) h
  rw [hu, mul_comm, mul_smul, level_killed, smul_zero, smul_zero]

private def act {m n : ℕ} (f : AddCommGrpCat.of (ZMod (p^m)) ⟶ AddCommGrpCat.of (ZMod (p^n))) :
    level T p m →ₗ[ℤ_[p]] level T p n where
  toFun x := T.map f x
  map_add' := map_add (T.map f).hom
  map_smul' a x := by
    dsimp only [RingHom.id_apply]
    rw [approx T p x a (le_max_left m n)]
    exact (map_nsmul (T.map f).hom _ _).trans
      (approx T p (T.map f x) a (le_max_right m n)).symm

private def down {m n : ℕ} (h : m ≤ n) := act T p (reduce p h)
private def up (m n : ℕ) := act T p (insertPow p m n)

private theorem down_self (m : ℕ) (x : level T p m) : down T p le_rfl x = x := by
  have h : reduce p (le_refl m) = 𝟙 _ := by
    ext a
    exact DFunLike.congr_fun (ZMod.castHom_self (n := p^m)) a
  change T.map (reduce p (le_refl m)) x = x
  rw [h, T.map_id]
  rfl

private theorem down_down {m n k : ℕ} (h : m ≤ n) (l : n ≤ k) (x : level T p k) :
    down T p h (down T p l x) = down T p (h.trans l) x := by
  have he : reduce p l ≫ reduce p h = reduce p (h.trans l) := by
    ext a
    exact DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p l)) a
  exact (T.map_comp_apply (reduce p l) (reduce p h) x).symm.trans (by rw [he])

private theorem down_up (m n : ℕ) (x : level T p m) :
    down T p (Nat.le_add_right m n) (up T p m n x) = (p : ℤ_[p])^n • x := by
  have he : insertPow p m n ≫ reduce p (Nat.le_add_right m n) =
      (p^n : ℕ) • 𝟙 (AddCommGrpCat.of (ZMod (p^m))) := by
    ext a
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    rw [AddCommGrpCat.comp_apply, insert_cast, nsmul_apply, AddCommGrpCat.id_apply]
    exact (map_nsmul (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m n)) (ZMod (p^m)))
      (p^n) (a : ZMod (p^(m+n)))).trans (by rw [map_intCast])
  refine (T.map_comp_apply (insertPow p m n) (reduce p (Nat.le_add_right m n)) x).symm.trans ?_
  rw [he, T.map_nsmul, T.map_id, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact nsmul_apply (𝟙 _) (p^n) x

private theorem up_down (m n : ℕ) (x : level T p (m+n)) :
    up T p m n (down T p (Nat.le_add_right m n) x) = (p : ℤ_[p])^n • x := by
  have he : reduce p (Nat.le_add_right m n) ≫ insertPow p m n =
      (p^n : ℕ) • 𝟙 (AddCommGrpCat.of (ZMod (p^(m+n)))) := by
    ext a
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    rw [AddCommGrpCat.comp_apply, nsmul_apply, AddCommGrpCat.id_apply]
    have hh : reduce p (Nat.le_add_right m n) (a : ZMod (p^(m+n))) = (a : ZMod (p^m)) :=
      map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m n)) (ZMod (p^m))) a
    rw [hh, insert_cast]
  refine (T.map_comp_apply (reduce p (Nat.le_add_right m n)) (insertPow p m n) x).symm.trans ?_
  rw [he, T.map_nsmul, T.map_id, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact nsmul_apply (𝟙 _) (p^n) x

private def compatible : Submodule ℤ_[p] (∀ m, level T p m) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), down T p h (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  add_mem' {x y} hx hy _ n h := (map_add _ (x n) (y n)).trans (congrArg₂ (· + ·) (hx h) (hy h))
  smul_mem' a x hx _ n h := (map_smul _ a (x n)).trans (congrArg (a • ·) (hx h))

private def proj (m : ℕ) : compatible T p →ₗ[ℤ_[p]] level T p m :=
  (LinearMap.proj m).comp (compatible T p).subtype

private theorem proj_down (x : compatible T p) {m n : ℕ} (h : m ≤ n) :
    down T p h (proj T p n x) = proj T p m x := x.property h

-- A compatible choice from any system of nonempty finite fibres.
private theorem select (P : ∀ n, level T p n → Prop) (hfin : ∀ n, Finite (level T p n))
    (hex : ∀ n, ∃ x, P n x)
    (hm : ∀ {m n} (h : m ≤ n) (x), P n x → P m (down T p h x)) :
    ∃ x : compatible T p, ∀ n, P n (proj T p n x) := by
  let D : ℕᵒᵖ ⥤ Type v :=
    { obj n := {x // P n.unop x}
      map f := ↾fun x => ⟨down T p (leOfHom f.unop) x.val, hm _ _ x.property⟩
      map_id n := by
        ext x
        exact down_self T p _ _
      map_comp f g := by
        ext x
        exact (down_down T p (leOfHom g.unop) (leOfHom f.unop) _).symm }
  have : ∀ n, Finite (D.obj n) := fun _ => Subtype.finite
  have : ∀ n, Nonempty (D.obj n) := fun n => nonempty_subtype.mpr (hex n.unop)
  obtain ⟨x, hx⟩ := nonempty_sections_of_finite_inverse_system D
  exact ⟨⟨fun n => (x (op n)).val, fun _ _ h =>
    congrArg Subtype.val (hx (homOfLE h).op)⟩, fun n => (x (op n)).property⟩

private def MiddleExact : Prop :=
  ∀ m n : ℕ, Function.Exact (up T p m n) (down T p (Nat.le_add_left n m))

private theorem levels_finite (he : MiddleExact T p) (hf : Finite (level T p 1)) :
    ∀ m, Finite (level T p m) := by
  intro m
  induction m with
  | zero =>
    have : Subsingleton (level T p 0) := subsingleton_of_forall_eq 0 fun x => by
      simpa only [pow_zero, one_smul] using level_killed T p 0 x
    infer_instance
  | succ m ih => exact Function.Exact.finite (he m 1)

-- Solve the division problem at level m using the class at level m+n,
-- then select a compatible family of solutions.
private theorem ker_proj (he : MiddleExact T p) (hf : ∀ m, Finite (level T p m)) (n : ℕ) :
    LinearMap.ker (proj T p n) =
      LinearMap.range (LinearMap.lsmul ℤ_[p] (compatible T p) ((p : ℤ_[p])^n)) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have hex (m : ℕ) : ∃ y : level T p m, (p : ℤ_[p])^n • y = proj T p m x := by
      obtain ⟨y, hy⟩ := (he m n (proj T p (m+n) x)).mp
        ((proj_down T p x (Nat.le_add_left n m)).trans hx)
      exact ⟨y, by rw [← down_up, hy, proj_down]⟩
    obtain ⟨y, hy⟩ := select T p _ hf hex (by
      intro m k h y hy
      rw [← map_smul, hy, proj_down])
    exact ⟨y, Subtype.ext (funext hy)⟩
  · rintro ⟨y, rfl⟩
    rw [LinearMap.lsmul_apply, map_smul, level_killed]

private theorem limit_finite (he : MiddleExact T p) (hf : ∀ m, Finite (level T p m)) :
    Module.Finite ℤ_[p] (compatible T p) := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have h (n : ℕ) : I ^ n • (⊤ : Submodule ℤ_[p] (compatible T p)) =
      LinearMap.ker (proj T p n) := by
    rw [ker_proj T p he hf, TauCeti.range_lsmul_eq_smul_top]
    dsimp only [I]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  refine Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top I ?_ ?_
  · rw [eq_bot_iff]
    intro x hx
    apply Subtype.ext
    funext n
    have hm := (Submodule.mem_iInf _).mp hx n
    rw [h] at hm
    exact hm
  · have h1 := h 1
    rw [pow_one] at h1
    have : Finite (compatible T p ⧸ I • (⊤ : Submodule ℤ_[p] (compatible T p))) := by
      rw [h1]
      exact Finite.of_injective _ (proj T p 1).quotKerEquivRange.injective
    exact Module.Finite.of_finite

-- Images of the maps to level one eventually consist of classes liftable to the limit.
private theorem stable (hf : ∀ m, Finite (level T p m)) :
    ∃ k, ∀ m, k ≤ m → ∀ x : level T p (m+1),
      ∃ y, proj T p 1 y = down T p (Nat.le_add_left 1 m) x := by
  let I (m : ℕ) := LinearMap.range (down T p (Nat.le_add_left 1 m))
  have hi : Antitone I := by
    intro m n h x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨down T p (Nat.succ_le_succ h) y, down_down T p _ _ y⟩
  have : IsArtinian ℤ_[p] (level T p 1) := isArtinian_of_finite
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition hi
  refine ⟨k, fun m hm x => ?_⟩
  let b := down T p (Nat.le_add_left 1 m) x
  have hb : b ∈ I k := hi hm ⟨x, rfl⟩
  have hex (n : ℕ) : ∃ z : level T p n, ∀ h : 1 ≤ n, down T p h z = b := by
    have hbn : b ∈ I (max k n) := (hk _ (le_max_left k n)) ▸ hb
    obtain ⟨t, ht⟩ := hbn
    exact ⟨down T p (Nat.le_succ_of_le (le_max_right k n)) t,
      fun h => (down_down T p h _ _).trans ht⟩
  obtain ⟨y, hy⟩ := select T p _ hf hex (by
    intro n l h z hz h1
    exact (down_down T p h1 h z).trans (hz (h1.trans h)))
  exact ⟨y, (down_self T p 1 _).symm.trans (hy 1 le_rfl)⟩

-- Once the images in level one stabilize, the next cokernel is a quotient
-- of the previous one via the coefficient inclusion.
private theorem coker_step (he : MiddleExact T p) (m : ℕ)
    (h : ∀ x : level T p (m+1), ∃ y, proj T p 1 y = down T p (Nat.le_add_left 1 m) x) :
    Module.length ℤ_[p] (level T p (m+1) ⧸ LinearMap.range (proj T p (m+1))) ≤
      Module.length ℤ_[p] (level T p m ⧸ LinearMap.range (proj T p m)) := by
  let I (n : ℕ) := LinearMap.range (proj T p n)
  have hi : I m ≤ (I (m+1)).comap (up T p m 1) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨(p : ℤ_[p])^1 • y, ?_⟩
    rw [map_smul, ← up_down, proj_down]
  apply Module.length_le_of_surjective ((I m).mapQ (I (m+1)) (up T p m 1) hi)
  rintro ⟨x⟩
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := (he m 1 (x - proj T p (m+1) y)).mp (by
    rw [map_sub, proj_down, hy, sub_self])
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  rw [Submodule.mapQ_apply, hz, Submodule.Quotient.mk_sub]
  exact sub_eq_self.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)

private theorem coker_bound (he : MiddleExact T p) (hf : ∀ m, Finite (level T p m)) :
    ∃ c : ℕ, ∀ n, Module.length ℤ_[p] (level T p n ⧸ LinearMap.range (proj T p n)) ≤ c := by
  let L (n : ℕ) := Module.length ℤ_[p] (level T p n ⧸ LinearMap.range (proj T p n))
  have hL (n : ℕ) : L n ≠ ⊤ := by
    have : IsArtinian ℤ_[p] (level T p n) := isArtinian_of_finite
    have : IsNoetherian ℤ_[p] (level T p n) := isNoetherian_of_finite _ _
    exact Module.length_ne_top
  obtain ⟨k, hk⟩ := stable T p hf
  let c := (Finset.range (k+1)).sup (fun n => (L n).toNat)
  have hc (n : ℕ) (h : n ≤ k) : L n ≤ c := by
    rw [← ENat.natCast_toNat (hL n)]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => (L j).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  refine ⟨c, fun n => ?_⟩
  rcases le_total n k with h | h
  · exact hc n h
  · induction n, h using Nat.le_induction with
    | base => exact hc k le_rfl
    | succ m hm ih => exact (coker_step T p he m (hk m hm)).trans ih

-- The image of the limit has the expected free contribution, up to a
-- quotient of its fixed torsion submodule.
private theorem image_length (M : Type v) [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Finite ℤ_[p] M] (n : ℕ) :
    let U := Submodule.torsion ℤ_[p] M
    let P := LinearMap.range (LinearMap.lsmul ℤ_[p] M ((p : ℤ_[p])^n))
    Module.length ℤ_[p] (M ⧸ P) =
      ↑(Module.finrank ℤ_[p] M * n) + Module.length ℤ_[p] (U.map P.mkQ) := by
  intro U P
  let t := (p : ℤ_[p])^n
  let Q := LinearMap.range (LinearMap.lsmul ℤ_[p] (M ⧸ U) t)
  have hm : P.map U.mkQ = Q := by
    dsimp only [P, Q, t]
    rw [TauCeti.range_lsmul_eq_smul_top, TauCeti.range_lsmul_eq_smul_top,
      ← Submodule.ideal_span_singleton_smul, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr U.mkQ_surjective, Submodule.ideal_span_singleton_smul]
  have hq : Q.comap U.mkQ = P ⊔ U := by
    rw [← hm, Submodule.comap_map_eq, Submodule.ker_mkQ]
  rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup U P, ← hq,
    LinearMap.length_quotient_comap_of_surjective U.mkQ U.mkQ_surjective, add_comm]
  have h := TauCeti.length_quotient_lsmul_eq_finrank_mul_ord (M := M ⧸ U)
    (pow_ne_zero n (PadicInt.irreducible_p (p := p)).ne_zero)
  rw [finrank_quotient_eq_of_le_torsion (M' := U) le_rfl,
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero PadicInt.irreducible_p.ne_zero),
    Ring.ord_of_irreducible PadicInt.irreducible_p, nsmul_eq_mul, mul_one, ← Nat.cast_mul] at h
  exact congrArg (· + Module.length ℤ_[p] (U.map P.mkQ)) h

private theorem level_growth (he : MiddleExact T p) (hf : Finite (level T p 1)) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ a : ℕ, a ≤ c ∧ Nat.card (level T p n) =
      p ^ (Module.finrank ℤ_[p] (compatible T p) * n + a) := by
  have hfin := levels_finite T p he hf
  have := limit_finite T p he hfin
  let M := compatible T p
  let U := Submodule.torsion ℤ_[p] M
  have hU : Module.length ℤ_[p] U ≠ ⊤ :=
    Module.length_ne_top_iff.mpr Submodule.torsion_isTorsion.isFiniteLength
  obtain ⟨c, hc⟩ := coker_bound T p he hfin
  refine ⟨(Module.length ℤ_[p] U).toNat + c, fun n => ?_⟩
  let P := LinearMap.range (LinearMap.lsmul ℤ_[p] M ((p : ℤ_[p])^n))
  let I := LinearMap.range (proj T p n)
  have h₁ : Module.length ℤ_[p] (U.map P.mkQ) ≤ Module.length ℤ_[p] U := by
    rw [TauCeti.length_map_mkQ]
    exact Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)
  have h₂ := hc n
  have h₂' : (Module.length ℤ_[p] (level T p n ⧸ I)).toNat ≤ c :=
    (ENat.toNat_le_toNat h₂ (ENat.natCast_ne_top c)).trans_eq (ENat.toNat_natCast c)
  refine ⟨_, Nat.add_le_add (ENat.toNat_le_toNat h₁ hU) h₂', ?_⟩
  conv_rhs => lhs; rw [← PadicInt.card_residueField p]
  apply TauCeti.natCard_eq_pow_of_length_eq
  rw [Module.length_eq_add_of_exact I.subtype I.mkQ I.subtype_injective I.mkQ_surjective
      (LinearMap.exact_subtype_mkQ I), ← (proj T p n).quotKerEquivRange.length_eq,
    ker_proj T p he hfin, image_length, Nat.cast_add, Nat.cast_add,
    ENat.natCast_toNat (ne_top_of_le_ne_top hU h₁),
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top c) h₂), add_assoc]

end Additive

section Sheaf

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{1}] [HasExt.{2} (Sheaf J AddCommGrpCat.{1})]
  (i : ℕ)

private def cohomology : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{2} :=
  AddCommGrpCat.uliftFunctor.{1,0} ⋙ constantSheaf J AddCommGrpCat.{1} ⋙ Sheaf.functorH.{2,1} J i

private instance cohomology_additive : (cohomology J i).Additive := by
  unfold cohomology
  infer_instance

private theorem cohomology_exact (p : ℕ) [Fact p.Prime] : MiddleExact (cohomology J i) p := by
  intro m n
  obtain ⟨z, hz⟩ := insert_short p m n
  let S := ShortComplex.mk _ _ z
  have hs : S.ShortExact := hz
  let U := AddCommGrpCat.uliftFunctor.{1,0}
  have hu := hs.map_of_exact U
  have : PreservesFiniteLimits (constantSheaf J AddCommGrpCat.{1}) := by
    unfold constantSheaf
    have : PreservesFiniteLimits (Functor.const Cᵒᵖ (C := AddCommGrpCat.{1})) :=
      ⟨fun _ _ _ => PreservesLimitsOfSize.preservesLimitsOfShape⟩
    exact comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (constantSheaf J AddCommGrpCat.{1}) := by
    unfold constantSheaf
    have : PreservesFiniteColimits (Functor.const Cᵒᵖ (C := AddCommGrpCat.{1})) :=
      ⟨fun _ _ _ => PreservesColimitsOfSize.preservesColimitsOfShape⟩
    exact comp_preservesFiniteColimits _ _
  have h := hu.map_of_exact (constantSheaf J AddCommGrpCat.{1})
  let Z := (constantSheaf J AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Abelian.Ext.covariant_sequence_exact₂' Z h i)

variable (p : ℕ) [Fact p.Prime]

/-- Paper: Complete IV.2.5.3.1, p. 427. The ordinary integral p-adic
cohomology module of the site, formed as the limit over the finite
constant coefficient groups. See `integral_spec` for its projections. -/
public def integral : ModuleCat.{2} ℤ_[p] :=
  ModuleCat.of ℤ_[p] (compatible (cohomology J i) p)

/-- The integral module embeds additively into the product of the cohomology
groups. Its image is the compatible families under coefficient reduction,
and the action at each level uses the scalar reduced modulo pⁿ. -/
public theorem integral_spec :
    let T := AddCommGrpCat.uliftFunctor.{1,0} ⋙ constantSheaf J AddCommGrpCat.{1} ⋙
      Sheaf.functorH.{2,1} J i
    let r {m n : ℕ} (h : m ≤ n) :=
      T.map (AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).toAddMonoidHom)
    ∃ f : integral J i p →+ (∀ n : ℕ, T.obj (AddCommGrpCat.of (ZMod (p^n)))),
      Function.Injective f ∧
      (∀ x, x ∈ Set.range f ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n), r h (x n) = x m) ∧
      ∀ a : ℤ_[p], ∀ x n, f (a • x) n = a.appr n • f x n := by
  intro T r
  let D := compatible (cohomology J i) p
  refine ⟨D.subtype.toAddMonoidHom, D.subtype_injective, ?_, ?_⟩
  · exact fun x => ⟨fun ⟨y, h⟩ => h ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  · exact fun a x n => approx (cohomology J i) p (proj (cohomology J i) p n x) a le_rfl

private theorem finite_one (hf : Finite (Sheaf.H
    ((constantSheaf J AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod p)))) i)) :
    Finite (level (cohomology J i) p 1) := by
  change Finite ((cohomology J i).obj (AddCommGrpCat.of (ZMod (p^1))))
  rw [pow_one]
  exact hf

/-- Finiteness for mod p coefficients implies finite generation of the integral limit. -/
public theorem integral_finite (hf : Finite (Sheaf.H
    ((constantSheaf J AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod p)))) i)) :
    Module.Finite ℤ_[p] (integral J i p) :=
  let he := cohomology_exact J i p
  limit_finite _ _ he (levels_finite _ _ he (finite_one J i p hf))

/-- Paper: Complete IV.2.5.3.1, p. 427. For the ordinary prime-power
coefficient tower, the rational rank controls all orders with bounded
error as soon as cohomology in this degree is finite modulo p. -/
public theorem growth_of_finite (hf : Finite (Sheaf.H
    ((constantSheaf J AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod p)))) i)) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ a : ℕ, a ≤ c ∧
      Nat.card (Sheaf.H ((constantSheaf J AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod (p^(n+1)))))) i) =
          p^(Module.finrank ℤ_[p] (integral J i p) * (n+1) + a) := by
  obtain ⟨c, hc⟩ := level_growth _ _ (cohomology_exact J i p)
    (finite_one J i p hf)
  exact ⟨c, fun n => hc (n+1)⟩

end Sheaf

end Masullo.PartIV.Shtukas.DirectImage.Prime
