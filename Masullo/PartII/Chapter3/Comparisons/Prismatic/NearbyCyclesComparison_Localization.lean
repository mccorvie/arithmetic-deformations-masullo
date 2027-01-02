module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Values
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Two localizations modulo powers of p

Complete, Theorem II.3.8.4.1, p. 211. The affine formula inverts the Frobenius orbit of a generator
of the ideal in the Čech–Alexander rings. The sheaf-level definition inverts all elements which
become units in every `p`-nilpotent algebra where the generator is a unit. The second localization
receives a map from the first, and this map is a quasi-isomorphism after derived reduction modulo
every power of `p`. No regularity of `p` is used.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CochainComplex HomologicalComplex

universe u v w

section Cones

variable {X Y : CochainComplex AddCommGrpCat.{u} ℤ}

private def pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i) :
    (mappingCone f).X i :=
  (mappingCone.inl f).v j i (by omega) a + (mappingCone.inr f).f i b

private theorem pair_surj (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (v : (mappingCone f).X i) : ∃ (a : X.X j) (b : Y.X i), v = pair f h a b := by
  refine ⟨(mappingCone.fst f).val.v i j h v, (mappingCone.snd f).v i i (add_zero i) v, ?_⟩
  exact (congrArg (fun k : (mappingCone f).X i ⟶ (mappingCone f).X i => k v)
    (mappingCone.id_X f i j h)).symm

private theorem pair_zero (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i)
    (he : pair f h a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · have e := congrArg ((mappingCone.fst f).val.v i j h) he
    rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, map_zero] at e
    exact (add_zero a).symm.trans e
  · have e := congrArg ((mappingCone.snd f).v i i (add_zero i)) he
    rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, map_zero] at e
    exact (zero_add b).symm.trans e

private theorem pair_d (f : X ⟶ Y) {i j k : ℤ} (h : i + 1 = j) (h' : j + 1 = k)
    (a : X.X j) (b : Y.X i) :
    (mappingCone f).d i j (pair f h a b) =
      pair f h' (-X.d j k a) (f.f j a + Y.d i j b) := by
  rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    mappingCone.inl_v_d f j i k _ (by omega), mappingCone.inr_f_d]
  rw [pair, map_neg, map_add]
  change (mappingCone.inr f).f j (f.f j a) - (mappingCone.inl f).v k j (by omega) (X.d j k a) +
    (mappingCone.inr f).f j (Y.d i j b) = _
  abel

private theorem pair_map (m : ℕ) (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : X.X i) :
    (mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)).f i
      (pair (m • 𝟙 X) h a b) = pair (m • 𝟙 Y) h (f.f j a) (f.f i b) := by
  rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    mappingCone.map, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f]
  simp [pair]

private theorem pair_add (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a c : X.X j) (b d : Y.X i) :
    pair f h a b + pair f h c d = pair f h (a + c) (b + d) := by
  simp only [pair, map_add]
  abel

private theorem neg_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : Y.X i) : -pair f h a b = pair f h (-a) (-b) := by
  simp only [pair, map_neg]
  abel

private theorem scalar_apply (m : ℕ) (i : ℤ) (x : X.X i) :
    (m • 𝟙 X).f i x = m • x := by
  rw [nsmul_f_apply, id_f]
  rfl

/-- A map of abelian groups whose cone is uniquely divisible by `m`, in terms of elements. -/
@[expose] def exactMod (m : ℕ) {A B : AddCommGrpCat.{u}} (g : A ⟶ B) : Prop :=
  (∀ y : B, ∃ (b : A) (z : B), y = g b + m • z) ∧
  (∀ (b : A) (x : B), g b + m • x = 0 → ∃ s : A, m • s = -b ∧ g s = x) ∧
  (∀ b : A, m • b = 0 → g b = 0 → b = 0)

private theorem dd (X : CochainComplex AddCommGrpCat.{u} ℤ) (i j k : ℤ)
    (a : X.X i) : X.d j k (X.d i j a) = 0 := by
  rw [← AddCommGrpCat.comp_apply, d_comp_d]
  rfl

private theorem fd (f : X ⟶ Y) (i j : ℤ) (a : X.X i) :
    f.f j (X.d i j a) = Y.d i j (f.f i a) := by
  rw [← AddCommGrpCat.comp_apply, ← f.comm, AddCommGrpCat.comp_apply]

-- A cycle in the cone of the comparison is a boundary. The two
-- rightmost equations choose the primitive, the leftmost determines ds.
private theorem solve (m : ℕ) (f : X ⟶ Y) (hf : ∀ i, exactMod m (f.f i))
    {i j k : ℤ} (a : X.X k) (b : X.X j) (x : Y.X j) (y : Y.X i)
    (hb : m • a + X.d j k b = 0) (hx : f.f k a + -Y.d j k x = 0)
    (hy : f.f j b + (m • x + Y.d i j y) = 0) :
    ∃ (s : X.X j) (t : X.X i) (z : Y.X i), X.d j k s = a ∧
      -(m • s + X.d i j t) = b ∧ f.f j s + -Y.d i j z = x ∧ f.f i t + m • z = y := by
  obtain ⟨t, z, ht⟩ := (hf i).1 y
  have h : f.f j (b + X.d i j t) + m • (x + Y.d i j z) = 0 := by
    rw [ht, map_add, map_nsmul] at hy
    rw [map_add, fd, smul_add, add_add_add_comm, add_assoc]
    exact hy
  obtain ⟨s, hs, hs'⟩ := (hf j).2.1 _ _ h
  refine ⟨s, t, z, ?_, by rw [hs]; abel, by rw [hs']; abel, ht.symm⟩
  apply sub_eq_zero.mp
  apply (hf k).2.2
  · rw [smul_sub, ← map_nsmul, hs, map_neg, map_add, dd, add_zero,
      ← eq_neg_of_add_eq_zero_left hb, sub_self]
  · rw [map_sub, fd, hs', map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hx, neg_neg, sub_self]

private theorem scalar_comm (m : ℕ) (f : X ⟶ Y) :
    (m • 𝟙 X) ≫ f = f ≫ (m • 𝟙 Y) := by simp

private theorem quasiIso_mod (m : ℕ) (f : X ⟶ Y) (hf : ∀ i, exactMod m (f.f i)) :
    QuasiIso (mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)) := by
  let g := mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  intro i
  rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp), ShortComplex.ab_exact_iff]
  intro v hv
  change (mappingCone g).d i (i+1) v = 0 at hv
  obtain ⟨ab, xy, rfl⟩ := pair_surj g (i := i) rfl v
  obtain ⟨a, b, rfl⟩ := pair_surj (m • 𝟙 X) (i := i+1) rfl ab
  obtain ⟨x, y, rfl⟩ := pair_surj (m • 𝟙 Y) (i := i) rfl xy
  rw [pair_d _ _ rfl] at hv
  obtain ⟨hab, hxy⟩ := pair_zero _ _ _ _ hv
  rw [neg_eq_zero, pair_d _ _ rfl, scalar_apply] at hab
  have hb := (pair_zero _ _ _ _ hab).2
  dsimp only [g] at hxy
  rw [pair_map, pair_d _ _ rfl, scalar_apply, pair_add] at hxy
  obtain ⟨hx, hy⟩ := pair_zero _ _ _ _ hxy
  obtain ⟨s, t, z, hs, ht, hz, he⟩ := solve m f hf a b x y hb hx hy
  have h : i - 1 + 1 = i := by omega
  refine ⟨pair g h (pair (m • 𝟙 X) rfl s t) (pair (m • 𝟙 Y) h z 0), ?_⟩
  change (mappingCone g).d (i-1) i _ = _
  rw [pair_d _ _ rfl, pair_d _ _ rfl, scalar_apply, neg_pair, neg_neg, hs, ht]
  dsimp only [g]
  rw [pair_map, pair_d _ _ rfl, scalar_apply, map_zero, add_zero, pair_add, hz, he]

private theorem exactMod_conjugate {A B A' B' : AddCommGrpCat.{u}} (m : ℕ)
    (e : A' ≅ A) (e' : B' ≅ B) (g : A ⟶ B) (h : exactMod m g) :
    exactMod m (e.hom ≫ g ≫ e'.inv) := by
  refine ⟨fun y => ?_, fun b x hx => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 (e'.hom y)
    refine ⟨e.inv b, e'.inv z, ?_⟩
    simpa [map_nsmul] using congrArg e'.inv hz
  · have eq : g (e.hom b) + m • e'.hom x = 0 := by
      simpa [map_nsmul] using congrArg e'.hom hx
    obtain ⟨s, hs, hs'⟩ := h.2.1 _ _ eq
    refine ⟨e.inv s, ?_, ?_⟩
    · simpa [map_nsmul] using congrArg e.inv hs
    · simpa using congrArg e'.inv hs'
  · have eq := h.2.2 (e.hom b) (by rw [← map_nsmul, hb, map_zero])
      (by simpa using congrArg e'.hom h0)
    simpa using congrArg e.inv eq

/-- A map which is exact modulo `m` in every degree is a quasi-isomorphism after derived reduction. -/
theorem quasiIso_mod_extend {K L : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ)
    (f : K ⟶ L) (hf : ∀ i, exactMod m (f.f i)) :
    let g := extendMap f ComplexShape.embeddingUpNat
    QuasiIso (mappingCone.map (m • 𝟙 _) (m • 𝟙 _) g g (by simp)) := by
  let e := ComplexShape.embeddingUpNat
  apply quasiIso_mod
  intro i
  by_cases h : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := h
    rw [extendMap_f _ _ hn]
    exact exactMod_conjugate m _ _ _ (hf n)
  · have := AddCommGrpCat.subsingleton_of_isZero
      (K.isZero_extend_X e i (fun n hn => h ⟨n, hn⟩))
    have := AddCommGrpCat.subsingleton_of_isZero
      (L.isZero_extend_X e i (fun n hn => h ⟨n, hn⟩))
    exact ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩

end Cones

section Fractions

variable {A : Type u} [CommRing A] {S₀ S : Submonoid A}
  {D : Type v} [CommRing D] {E : Type v} [CommRing E] (α : A →+* D) (loc : D →+* E)
  {M : Type w} [AddCommGroup M] [Module A M]

/-- The data of a localization of `D` at the image of `S₀`, in terms of elements. -/
structure IsFraction (S₀ : Submonoid A) (α : A →+* D) (loc : D →+* E) : Prop where
  surj (y : E) : ∃ (x : D) (s : S₀), loc (α s) * y = loc x
  eq_zero (x : D) (h : loc x = 0) : ∃ s : S₀, α s * x = 0
  isUnit (s : S₀) : IsUnit (loc (α s))

variable {α loc}

private theorem fraction_unique (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    {y : E} {x x' : D} {s s' : S₀} (hx : loc (α s) * y = loc x) (hx' : loc (α s') * y = loc x') :
    LocalizedModule.mk (e x) (⟨s, hS s.2⟩ : S) = LocalizedModule.mk (e x') (⟨s', hS s'.2⟩ : S) := by
  obtain ⟨c, hc⟩ := h.eq_zero (α s' * x - α s * x') (by
    rw [map_sub, map_mul, map_mul, ← hx, ← hx']
    ring)
  refine LocalizedModule.mk_eq.mpr ⟨⟨c, hS c.2⟩, ?_⟩
  change (c : A) • (s' : A) • e x = (c : A) • (s : A) • e x'
  rw [← he, ← he, ← he, ← he]
  refine congrArg e (sub_eq_zero.mp ?_)
  rw [← mul_sub, hc]

/-- The map from the smaller localization of a ring to the larger localization of its module. -/
def fraction (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x) :
    E →+ LocalizedModule S M :=
  AddMonoidHom.mk' (fun y => LocalizedModule.mk (e (h.surj y).choose)
      (⟨(h.surj y).choose_spec.choose, hS (h.surj y).choose_spec.choose.2⟩ : S)) fun y z => by
    let s := (h.surj y).choose_spec.choose
    let t := (h.surj z).choose_spec.choose
    have hy : loc (α s) * y = loc (h.surj y).choose := (h.surj y).choose_spec.choose_spec
    have hz : loc (α t) * z = loc (h.surj z).choose := (h.surj z).choose_spec.choose_spec
    rw [LocalizedModule.mk_add_mk]
    refine (fraction_unique hS e h he (h.surj (y + z)).choose_spec.choose_spec
      (x' := α t * (h.surj y).choose + α s * (h.surj z).choose) (s' := s * t) ?_).trans ?_
    · rw [map_add, map_mul, map_mul, ← hy, ← hz]
      change loc (α ((s : A) * t)) * (y + z) = _
      rw [map_mul, map_mul]
      ring
    · rw [map_add, he, he]
      rfl

theorem fraction_eq (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    {y : E} {x : D} (s : S₀) (hx : loc (α s) * y = loc x) :
    fraction hS e h he y = LocalizedModule.mk (e x) (⟨s, hS s.2⟩ : S) :=
  fraction_unique hS e h he (h.surj y).choose_spec.choose_spec hx

private theorem fraction_smul (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    (a : A) (y : E) :
    fraction hS e h he (loc (α a) * y) = a • fraction hS e h he y := by
  obtain ⟨x, s, hx⟩ := h.surj y
  rw [fraction_eq hS e h he s hx, fraction_eq hS e h he (x := α a * x) s (by
    rw [map_mul, ← hx]
    ring), he, LocalizedModule.smul'_mk]

theorem fraction_loc (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    (x : D) : fraction hS e h he (loc x) = LocalizedModule.mk (e x) 1 :=
  fraction_eq hS e h he 1 (by rw [Submonoid.coe_one, map_one, map_one, one_mul])

private theorem fraction_zero (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    (y : E) (hy : fraction hS e h he y = 0) :
    ∃ s : S, loc (α s) * y = 0 := by
  obtain ⟨x, s, hx⟩ := h.surj y
  rw [fraction_eq hS e h he s hx, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hy
  obtain ⟨c, hc⟩ := hy
  have hc' : (c : A) • e x = 0 := by
    have hc₁ : (c : A) • ((1 : S) : A) • e x = (c : A) • (s : A) • (0 : M) := hc
    simpa using hc₁
  rw [← he] at hc'
  refine ⟨c * ⟨s, hS s.2⟩, ?_⟩
  change loc (α ((c : A) * s)) * y = 0
  rw [map_mul, map_mul, mul_assoc, hx, ← map_mul, (map_eq_zero_iff e e.injective).mp hc', map_zero]

private theorem smul_cancel (s : S) {x y : LocalizedModule S M} (hxy : (s : A) • x = (s : A) • y) :
    x = y := by
  have hu := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap S M) s
  exact ((Module.End.isUnit_iff _).mp hu).1 hxy

private theorem smul_div (s : S) (y : LocalizedModule S M) : ∃ x, (s : A) • x = y := by
  have hu := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap S M) s
  exact ((Module.End.isUnit_iff _).mp hu).2 y

/-- If every element of `S` is invertible in `E` modulo `m`, the comparison is an isomorphism
after derived reduction modulo `m`. -/
theorem fraction_exact (hS : S₀ ≤ S) (e : D ≃+ M) (h : IsFraction S₀ α loc)
    (he : ∀ a x, e (α a * x) = a • e x)
    (m : ℕ) (hu : ∀ s ∈ S, ∃ t c : E, loc (α s) * t = 1 + m * c) :
    (∀ y, ∃ b z, y = fraction hS e h he b + m • z) ∧
    (∀ b x, fraction hS e h he b + m • x = 0 → ∃ s, m • s = -b ∧ fraction hS e h he s = x) ∧
    (∀ b : E, m • b = 0 → fraction hS e h he b = 0 → b = 0) := by
  let g := fraction hS e h he
  refine ⟨fun y => ?_, fun b x hx => ?_, fun b hb h0 => ?_⟩
  · induction y using LocalizedModule.induction_on with | h d s => ?_
    obtain ⟨t, c, ht⟩ := hu s s.2
    obtain ⟨z, hz⟩ := smul_div s (g (c * loc (e.symm d)))
    refine ⟨t * loc (e.symm d), -z, smul_cancel s ?_⟩
    have h₁ : (s : A) • LocalizedModule.mk d s = g (loc (e.symm d)) := by
      refine Eq.trans ?_ (fraction_loc hS e h he (e.symm d)).symm
      rw [LocalizedModule.smul'_mk, e.apply_symm_apply]
      exact LocalizedModule.mk_cancel s d
    rw [h₁, smul_add, ← fraction_smul, smul_comm (s : A) m, smul_neg, hz, ← mul_assoc, ht, add_mul,
      one_mul, mul_assoc, ← nsmul_eq_mul, map_add, map_nsmul, neg_nsmul]
    exact (add_neg_cancel_right _ _).symm
  · obtain ⟨d, s, hd⟩ : ∃ (d : D) (s : S), (s : A) • x = g (loc d) := by
      induction x using LocalizedModule.induction_on with | h d s => ?_
      refine ⟨e.symm d, s, Eq.trans ?_ (fraction_loc hS e h he (e.symm d)).symm⟩
      rw [LocalizedModule.smul'_mk, e.apply_symm_apply]
      exact LocalizedModule.mk_cancel s d
    have h₁ : g (loc (α s) * b + m • loc d) = 0 := by
      rw [map_add, map_nsmul, ← hd, fraction_smul, smul_comm m, ← smul_add, hx, smul_zero]
    obtain ⟨r, hr⟩ := fraction_zero hS e h he _ h₁
    obtain ⟨t, c, ht⟩ := hu (r * s : S) (r * s : S).2
    have ht' : loc (α r) * loc (α s) * t = 1 + m * c := by
      rw [← ht, ← map_mul, ← map_mul]
      rfl
    have hr' : loc (α r) * loc (α s) * b = -(m * (loc (α r) * loc d)) := by
      rw [nsmul_eq_mul] at hr
      linear_combination hr
    have hq : loc (α r) * loc (α s) * (t * (loc (α r) * loc d) + c * b) = loc (α r) * loc d := by
      linear_combination (loc (α r) * loc d) * ht' + c * hr'
    refine ⟨t * (loc (α r) * loc d) + c * b, ?_, smul_cancel (r * s) ?_⟩
    · rw [nsmul_eq_mul]
      linear_combination t * hr' - b * ht'
    · have h₂ : (((r * s : S) : A)) • x = g (loc (α r) * loc d) := by
        change ((r : A) * s) • x = _
        rw [mul_smul, hd, ← fraction_smul]
      have h₃ : loc (α ((r * s : S) : A)) * (t * (loc (α r) * loc d) + c * b) =
          loc (α r) * loc d := by
        refine Eq.trans (congrArg (· * _) ?_) hq
        rw [← map_mul, ← map_mul]
        rfl
      rw [h₂, ← fraction_smul, h₃]
  · obtain ⟨s, hs⟩ := fraction_zero hS e h he b h0
    obtain ⟨t, c, ht⟩ := hu s s.2
    rw [nsmul_eq_mul] at hb
    linear_combination (-b) * ht + t * hs - c * hb

end Fractions

end Masullo.Foundations.PrismaticSite.NearbyLaurent
