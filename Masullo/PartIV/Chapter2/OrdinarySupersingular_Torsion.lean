module

public import Masullo.PartIV.Chapter2.ShimuraGroups
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Torsion_Imports

/-! Finite-level construction of the map to the étale quotient in Complete IV.2.9.3.1.

The integral points of the target are divisible, so a map on a cyclic subgroup of the
special fibre extends to a homomorphism on all special points. At every finite level
we interpolate its values on reduction classes by the Chinese remainder theorem.
Tate coordinates give enough integral points to detect equality on the level and its
square. This proves compatibility and additivity over every test algebra. -/

noncomputable section
namespace Masullo.PartIV.Shtukas
namespace TorsionReduction

open scoped TensorProduct

section Evaluation
variable {A R K k : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [Field K] [Algebra A K] [Field k]

private def Separates (A R : Type) [CommRing A] [CommRing R] [Algebra A R] : Prop :=
  ∀ x y : R, (∀ f : R →ₐ[A] A, f x = f y) → x = y

-- Distinct section maps, viewed as linear forms with values in K, form a basis.
private theorem separates_of_card {ι I : Type} [Fintype ι] [Fintype I] [Nonempty I]
    (b : Module.Basis ι A R) (i : A →ₐ[A] K) (hi : Function.Injective i)
    (g : I → (R →ₐ[A] A)) (hg : Function.Injective g)
    (hc : Fintype.card I = Fintype.card ι) : Separates A R := by
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  let u : I → (R →ₐ[A] K) := fun j => i.comp (g j)
  have hu : Function.Injective u := by
    intro x y h
    exact hg (AlgHom.ext fun z => hi (DFunLike.congr_fun h z))
  have hli := (linearIndependent_algHom_toLinearMap A R K).comp u hu
  have hdim : Fintype.card I = Module.finrank K (R →ₗ[A] K) := by
    rw [Module.finrank_linearMap_self, Module.finrank_eq_card_basis b, hc]
  have hspan := hli.span_eq_top_of_card_eq_finrank hdim
  intro x y hxy
  have he (f : R →ₗ[A] K) : f x = f y := by
    have hm : f ∈ Submodule.span K (Set.range (AlgHom.toLinearMap ∘ u)) := by
      rw [hspan]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, rfl⟩ := hf
      exact congrArg i (hxy (g j))
    | zero => rfl
    | add f g _ _ hf hg => rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg]
    | smul a f _ hf => rw [LinearMap.smul_apply, LinearMap.smul_apply, hf]
  apply b.repr.injective
  ext j
  exact hi (he (i.toLinearMap.comp (b.coord j)))

private theorem separates_tensor {ι I : Type} [Fintype ι] [Fintype I] [Nonempty I]
    (b : Module.Basis ι A R) (i : A →ₐ[A] K) (hi : Function.Injective i)
    (g : I → (R →ₐ[A] A)) (hg : Function.Injective g)
    (hc : Fintype.card I = Fintype.card ι) : Separates A (R ⊗[A] R) := by
  let h (j : I × I) := Algebra.TensorProduct.lift (g j.1) (g j.2) (fun _ _ => Commute.all _ _)
  apply separates_of_card (b.tensorProduct b) i hi h _
    (by rw [Fintype.card_prod, Fintype.card_prod, hc])
  intro x y he
  apply Prod.ext
  · apply hg
    simpa only [h, Algebra.TensorProduct.lift_comp_includeLeft] using
      congrArg (fun t => t.comp (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] R)) he
  · apply hg
    simpa only [h, Algebra.TensorProduct.lift_comp_includeRight'] using
      congrArg (fun t => t.comp (Algebra.TensorProduct.includeRight : R →ₐ[A] R ⊗[A] R)) he

private theorem section_lift [IsIntegrallyClosed A] [IsFractionRing A K] [Module.Finite A R]
    (g : R →ₐ[A] K) : ∃ f : R →ₐ[A] A, ∀ x, algebraMap A K (f x) = g x := by
  choose t ht using fun x => IsIntegrallyClosed.algebraMap_eq_of_integral
    ((Algebra.IsIntegral.isIntegral (R := A) x).map g)
  have hi := IsFractionRing.injective A K
  exact ⟨{ toFun := t
           map_zero' := hi (by rw [ht, map_zero, map_zero])
           map_one' := hi (by rw [ht, map_one, map_one])
           map_add' := fun x y => hi (by rw [ht, map_add, map_add, ht, ht])
           map_mul' := fun x y => hi (by rw [ht, map_mul, map_mul, ht, ht])
           commutes' := fun a => hi (by rw [ht, g.commutes, Algebra.algebraMap_self_apply]) }, ht⟩

-- Reduction of integral sections exhausts the special fibre. Otherwise the
-- product of elements cutting out all sections would miss the given point.
private theorem special_lift [Finite (R →ₐ[A] A)] (h : Separates A R)
    (s : A →+* k) (g : R →+* k) (hg : g.comp (algebraMap A R) = s) :
    ∃ f : R →ₐ[A] A, s.comp f.toRingHom = g := by
  classical
  let := Fintype.ofFinite (R →ₐ[A] A)
  by_contra! hn
  have H (f : R →ₐ[A] A) : ∃ x : R, f x = 0 ∧ g x ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (show (⇑(s.comp f.toRingHom)) ≠ ⇑g from
      fun he => hn f (RingHom.ext (congrFun he)))
    refine ⟨x - algebraMap A R (f x), ?_, ?_⟩
    · rw [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
    · rw [map_sub, show g (algebraMap A R (f x)) = s (f x) from RingHom.congr_fun hg (f x),
        sub_ne_zero]
      exact Ne.symm hx
  choose t ht hnz using H
  have he : (∏ f, t f) = 0 := by
    apply h
    intro f
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ f) (ht f)
  have he' := congrArg g he
  rw [map_prod, map_zero] at he'
  exact (Finset.prod_ne_zero_iff.mpr fun f _ => hnz f) he'

private theorem section_coprime (s : A →+* k) (hs : ∀ a, s a = 0 ↔ ¬ IsUnit a)
    (f g : R →ₐ[A] A) (h : s.comp f.toRingHom ≠ s.comp g.toRingHom) :
    IsCoprime (RingHom.ker f.toRingHom) (RingHom.ker g.toRingHom) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show (⇑(s.comp f.toRingHom)) ≠ ⇑(s.comp g.toRingHom)
    from fun e => h (RingHom.ext (congrFun e)))
  have hu : IsUnit (f x - g x) := by
    by_contra hn
    have he := (hs _).mpr hn
    rw [map_sub, sub_eq_zero] at he
    exact hx he
  let z := algebraMap A R ↑hu.unit⁻¹
  refine Ideal.isCoprime_iff_exists.mpr ⟨(algebraMap A R (f x) - x) * z, ?_,
    (x - algebraMap A R (g x)) * z, ?_, ?_⟩
  · change f _ = 0
    rw [map_mul, map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self, zero_mul]
  · change g _ = 0
    rw [map_mul, map_sub, g.commutes, Algebra.algebraMap_self_apply, sub_self, zero_mul]
  · rw [← add_mul, sub_add_sub_cancel, ← map_sub]
    exact (map_mul (algebraMap A R) hu.unit.val ↑hu.unit⁻¹).symm.trans
      (by rw [Units.mul_inv, map_one])

private theorem coprime_inf {ι : Type} [Finite ι] {I : Ideal R} (J : ι → Ideal R)
    (h : ∀ i, IsCoprime I (J i)) : IsCoprime I (⨅ i, J i) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, iInf_true] using
    Ideal.isCoprime_biInf (J := J) (s := Finset.univ) (fun j _ => h j)

-- A function on sections factoring through reduction is represented by
-- an element of R, even when distinct sections have the same reduction.
private theorem interpolate [Finite (R →ₐ[A] A)] [Algebra A k]
    (hs : ∀ a, algebraMap A k a = 0 ↔ ¬ IsUnit a) (t : (R →ₐ[A] k) → A) :
    ∃ x : R, ∀ f : R →ₐ[A] A, f x = t ((Algebra.ofId A k).comp f) := by
  classical
  let red (f : R →ₐ[A] A) := (Algebra.ofId A k).comp f
  let F (v : Set.range red) := { f : R →ₐ[A] A // red f = v.val }
  let I (v : Set.range red) : Ideal R := ⨅ f : F v, RingHom.ker f.val.toRingHom
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro v w h
    apply coprime_inf
    intro g
    apply IsCoprime.symm
    apply coprime_inf
    intro f
    apply section_coprime (algebraMap A k) hs
    intro e
    have he : red g.val = red f.val := AlgHom.ext (RingHom.congr_fun e)
    exact h (Subtype.ext (f.property.symm.trans (he.symm.trans g.property)))
  let b (v : Set.range red) := algebraMap A R (t v.val)
  obtain ⟨u, hu⟩ := (Ideal.quotientInfRingEquivPiQuotient I hI).surjective
    (fun v => Ideal.Quotient.mk (I v) (b v))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨x, fun f => ?_⟩
  let v : Set.range red := ⟨red f, f, rfl⟩
  have hv := congrFun hu v
  rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, Ideal.Quotient.eq] at hv
  have hh : f (x - b v) = 0 := (iInf_le (fun g : F v =>
    RingHom.ker g.val.toRingHom) ⟨f, rfl⟩ : I v ≤ RingHom.ker f.toRingHom) hv
  rw [map_sub, sub_eq_zero, show b v = algebraMap A R (t v.val) from rfl,
    f.commutes, Algebra.algebraMap_self_apply] at hh
  exact hh

end Evaluation

section Points
variable {p n r : ℕ} [Fact p.Prime] {A B C D : Type} [CommRing A] [CommRing B]
  [CommRing C] [CommRing D]

-- Use algebra maps for the finite-level calculations, transporting along
-- the base triangle only once.
private def over (X : DivisiblePoints p A) (f : A →+* B) (g : A →+* C)
    (u : B →+* C) (h : u.comp f = g) : X.pts f →+ X.pts g :=
  h ▸ X.push f u

private theorem over_comp (X : DivisiblePoints p A) (f : A →+* B) (g : A →+* C)
    (i : A →+* D) (u : B →+* C) (v : C →+* D) (h : u.comp f = g) (l : v.comp g = i)
    (x : X.pts f) :
    over X g i v l (over X f g u h x) =
      over X f i (v.comp u) ((congrArg (v.comp ·) h).trans l) x := by
  subst g i
  exact (X.comp_push f u v x).symm

private theorem over_level {X : DivisiblePoints p A} (L : TorsionLevel X n r)
    (f : A →+* B) (g : A →+* C) (u : B →+* C) (h : u.comp f = g)
    (t : L.R →+* B) (ht : t.comp (algebraMap A L.R) = f) :
    over X f g u h (L.points f ⟨t, ht⟩).val =
      (L.points g ⟨u.comp t, (congrArg (u.comp ·) ht).trans h⟩).val := by
  subst g
  exact (L.natural f u t ht).symm

variable [Algebra A B] [Algebra A C] [Algebra A D]

private def push (X : DivisiblePoints p A) (u : B →ₐ[A] C) :
    X.pts (algebraMap A B) →+ X.pts (algebraMap A C) :=
  over X _ _ u.toRingHom u.comp_algebraMap

private theorem push_comp (X : DivisiblePoints p A) (u : B →ₐ[A] C) (v : C →ₐ[A] D)
    (x : X.pts (algebraMap A B)) :
    push X v (push X u x) = push X (v.comp u) x :=
  over_comp X _ _ _ _ _ u.comp_algebraMap v.comp_algebraMap x

private def sectionPoint {X : DivisiblePoints p A} (L : TorsionLevel X n r)
    (t : L.R →ₐ[A] B) : X.pts (algebraMap A B) :=
  (L.points _ ⟨t.toRingHom, t.comp_algebraMap⟩).val

private theorem sectionPoint_torsion {X : DivisiblePoints p A} (L : TorsionLevel X n r)
    (t : L.R →ₐ[A] B) : p ^ r • sectionPoint L t = 0 :=
  (L.points _ ⟨t.toRingHom, t.comp_algebraMap⟩).property

private theorem sectionPoint_inj {X : DivisiblePoints p A} (L : TorsionLevel X n r) :
    Function.Injective (sectionPoint (B := B) L) := by
  intro t u h
  have he : (⟨t.toRingHom, t.comp_algebraMap⟩ :
      {g : L.R →+* B // g.comp (algebraMap A L.R) = algebraMap A B}) =
      ⟨u.toRingHom, u.comp_algebraMap⟩ :=
    (L.points _).injective (Subtype.ext h)
  exact AlgHom.ext fun x => RingHom.congr_fun (congrArg Subtype.val he) x

private theorem sectionPoint_surj {X : DivisiblePoints p A} (L : TorsionLevel X n r)
    (x : X.pts (algebraMap A B)) (hx : p ^ r • x = 0) :
    ∃ t : L.R →ₐ[A] B, sectionPoint L t = x := by
  obtain ⟨⟨t, ht⟩, he⟩ := (L.points _).surjective ⟨x, hx⟩
  exact ⟨{ t with commutes' := RingHom.congr_fun ht }, congrArg Subtype.val he⟩

private theorem push_sectionPoint {X : DivisiblePoints p A} (L : TorsionLevel X n r)
    (t : L.R →ₐ[A] B) (u : B →ₐ[A] C) :
    push X u (sectionPoint L t) = sectionPoint L (u.comp t) :=
  over_level L _ _ _ u.comp_algebraMap _ t.comp_algebraMap

private theorem common_level (X : BTGroup p A n) (x y : X.pts (algebraMap A B)) :
    ∃ (r : ℕ) (u v : (X.level r).R →ₐ[A] B),
      sectionPoint (X.level r) u = x ∧ sectionPoint (X.level r) v = y := by
  obtain ⟨r, hr⟩ := X.torsion _ x
  obtain ⟨t, ht⟩ := X.torsion _ y
  obtain ⟨u, hu⟩ := sectionPoint_surj (X.level (r+t)) x
    (by rw [pow_add, mul_comm, mul_smul, hr, smul_zero])
  obtain ⟨v, hv⟩ := sectionPoint_surj (X.level (r+t)) y
    (by rw [pow_add, mul_smul, ht, smul_zero])
  exact ⟨r+t, u, v, hu, hv⟩

private theorem detect_points (X : BTGroup p A n) (h : Separates A B)
    (x y : X.pts (algebraMap A B))
    (he : ∀ g : B →ₐ[A] A, push X.toDivisiblePoints g x = push X.toDivisiblePoints g y) :
    x = y := by
  obtain ⟨r, u, v, rfl, rfl⟩ := common_level X x y
  apply congrArg (sectionPoint (X.level r))
  apply AlgHom.ext
  intro z
  apply h
  intro g
  have e := he g
  rw [push_sectionPoint, push_sectionPoint] at e
  exact DFunLike.congr_fun (sectionPoint_inj _ e) z

private theorem push_inj (X : BTGroup p A n) (i : B →ₐ[A] C) (hi : Function.Injective i) :
    Function.Injective (push X.toDivisiblePoints i) := by
  intro x y h
  obtain ⟨r, u, v, rfl, rfl⟩ := common_level X x y
  rw [push_sectionPoint, push_sectionPoint] at h
  exact congrArg (sectionPoint (X.level r))
    (AlgHom.ext fun z => hi (DFunLike.congr_fun (sectionPoint_inj _ h) z))

end Points

section Tate
variable {p n : ℕ} [Fact p.Prime] {A K : Type} [CommRing A] [IsDomain A]
  [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]

private theorem generic_lift (X : BTGroup p A n) :
    Function.Surjective (push X.toDivisiblePoints (Algebra.ofId A K)) := by
  intro x
  obtain ⟨r, hr⟩ := X.torsion _ x
  obtain ⟨g, rfl⟩ := sectionPoint_surj (X.level r) x hr
  let := Module.Finite.of_basis (X.level r).basis
  obtain ⟨f, hf⟩ := section_lift g
  exact ⟨sectionPoint (X.level r) f, (push_sectionPoint _ _ _).trans
    (congrArg _ (AlgHom.ext hf))⟩

-- Representatives of every residue vector give distinct Tate points.
private theorem tate_separates (X : BTGroup p A n) (T : TateCoordinates X (algebraMap A K))
    (r : ℕ) :
    Separates A (X.level r).R ∧ Separates A ((X.level r).R ⊗[A] (X.level r).R) := by
  let L := X.level r
  let I := Fin n → ZMod (p ^ r)
  let v (j : I) : Fin n → ℤ_[p] := fun a => (j a).val
  have hv : Function.Injective (fun j => T.atLevel r (v j)) := by
    intro j l he
    dsimp only at he
    have he' : T.atLevel r (v j - v l) = 0 := by rw [map_sub, he, sub_self]
    funext a
    have h := (T.kernel r _).mp he' a
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, map_sub, sub_eq_zero] at h
    simpa only [v, map_natCast, ZMod.natCast_zmod_val] using h
  have hs (j : I) : ∃ g : L.R →ₐ[A] A,
      sectionPoint L ((Algebra.ofId A K).comp g) = T.atLevel r (v j) := by
    obtain ⟨x, hx⟩ := generic_lift X (T.atLevel r (v j))
    have ht : p ^ r • x = 0 := by
      apply push_inj X (Algebra.ofId A K) (IsFractionRing.injective A K)
      rw [map_nsmul, hx, map_zero]
      exact (T.image _ _).mp ⟨_, rfl⟩
    obtain ⟨g, rfl⟩ := sectionPoint_surj L x ht
    exact ⟨g, (push_sectionPoint _ _ _).symm.trans hx⟩
  choose g hg using hs
  have hi : Function.Injective g := by
    intro a b h
    apply hv
    dsimp only
    rw [← hg, ← hg, h]
  have hc : Fintype.card I = Fintype.card (Fin (p ^ (r * n))) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, pow_mul]
  exact ⟨separates_of_card L.basis (Algebra.ofId A K) (IsFractionRing.injective A K) g hi hc,
    separates_tensor L.basis (Algebra.ofId A K) (IsFractionRing.injective A K) g hi hc⟩

-- On integral points, multiplication by p is surjective by Tate compatibility.
private theorem integral_roots (X : BTGroup p A n) (T : TateCoordinates X (algebraMap A K))
    (x : X.pts (algebraMap A A)) :
    ∃ y : X.pts (algebraMap A A), p • y = x := by
  let j := push X.toDivisiblePoints (Algebra.ofId A K)
  obtain ⟨r, hr⟩ := X.torsion _ (j x)
  obtain ⟨v, hv⟩ := (T.image _ _).mpr hr
  obtain ⟨y, hy⟩ := generic_lift X (T.atLevel (r+1) v)
  refine ⟨y, push_inj X (Algebra.ofId A K) (IsFractionRing.injective A K) ?_⟩
  rw [map_nsmul, hy, T.compatible]
  exact hv

private theorem p_primary_divisible {G : Type} [AddCommGroup G]
    (ht : ∀ x : G, ∃ r : ℕ, p ^ r • x = 0) (hd : ∀ x : G, ∃ y, p • y = x)
    {m : ℕ} (hm : m ≠ 0) : Function.Surjective (fun x : G => m • x) := by
  intro x
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    have hp : p.Prime := Fact.out
    by_cases h : p ∣ m
    · obtain ⟨d, rfl⟩ := h
      obtain ⟨z, hz⟩ := hd x
      have hd' : d ≠ 0 := right_ne_zero_of_mul hm
      have hlt : d < p * d := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hd')
      obtain ⟨y, hy⟩ := ih d hlt hd' z
      dsimp only at hy ⊢
      exact ⟨y, by rw [mul_smul, hy, hz]⟩
    obtain ⟨r, hr⟩ := ht x
    obtain ⟨a, b, he⟩ := (((hp.coprime_iff_not_dvd.mpr h).symm).pow_right r).isCoprime
    refine ⟨a • x, ?_⟩
    have he' := congrArg (fun z : ℤ => z • x) he
    rw [add_smul, mul_comm a, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hr,
      smul_zero, add_zero, one_smul] at he'
    exact he'

private theorem integral_generator (Y : BTGroup p A 1) (T : TateCoordinates Y (algebraMap A K)) :
    ∃ y : Y.pts (algebraMap A A), p • y = 0 ∧ y ≠ 0 := by
  let v : Fin 1 → ℤ_[p] := fun _ => 1
  obtain ⟨y, hy⟩ := generic_lift Y (T.atLevel 1 v)
  refine ⟨y, ?_, ?_⟩
  · apply push_inj Y (Algebra.ofId A K) (IsFractionRing.injective A K)
    rw [map_nsmul, hy, map_zero]
    simpa only [pow_one] using (T.image 1 (T.atLevel 1 v)).mp ⟨v, rfl⟩
  · intro he
    rw [he, map_zero] at hy
    have h := (T.kernel 1 v).mp hy.symm 0
    rw [pow_one] at h
    exact (PadicInt.not_isUnit_iff.mpr (PadicInt.norm_lt_one_iff_dvd _ |>.mpr
      (dvd_refl (p : ℤ_[p])))) (isUnit_of_dvd_one h)

end Tate

section Character
variable {p : ℕ} [Fact p.Prime]

private theorem cyclic_generator {G : Type} [AddCommGroup G] (x : G) (hx : p • x = 0)
    (hn : x ≠ 0) : ∃ f : ZMod p →+ G, Function.Injective f ∧ f 1 = x := by
  let H := AddSubgroup.torsionBy G p
  let : Module (ZMod p) H := AddSubgroup.torsionBy.zmodModule
  let u : H := ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  let l := LinearMap.toSpanSingleton (ZMod p) H u
  have hi : Function.Injective l := LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton _ hu)
  refine ⟨H.subtype.comp l.toAddMonoidHom, H.subtype_injective.comp hi, ?_⟩
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
    one_smul]
  rfl

-- Extend the prescribed value at the chosen p-torsion point using Baer's criterion.
private theorem extend_character {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (x : G) (hx : p • x = 0) (hn : x ≠ 0)
    (y : H) (hy : p • y = 0) (hne : y ≠ 0)
    (ht : ∀ z : H, ∃ r : ℕ, p ^ r • z = 0) (hd : ∀ z : H, ∃ w, p • w = z) :
    ∃ f : G →+ H, f x ≠ 0 := by
  let := divisibleByOfSMulRightSurj H ℕ (p_primary_divisible ht hd)
  let := AddGroup.divisibleByIntOfDivisibleByNat H
  obtain ⟨u, hu, hux⟩ := cyclic_generator x hx hn
  obtain ⟨v, _, hvy⟩ := cyclic_generator y hy hne
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible H).extension_property_addMonoidHom u hu v
  refine ⟨f, ?_⟩
  rw [← hux, ← AddMonoidHom.comp_apply, hf, hvy]
  exact hne

end Character

section Lift
variable {p n m r : ℕ} [Fact p.Prime] {A k : Type} [CommRing A] [IsDomain A]
  [Field k] [Algebra A k]

private theorem interpolate_map {R S : Type} [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Finite (R →ₐ[A] A)] (h : Separates A R)
    (hs : ∀ a, algebraMap A k a = 0 ↔ ¬ IsUnit a)
    (g : (R →ₐ[A] k) → (S →ₐ[A] A)) :
    ∃ u : S →ₐ[A] R, ∀ f : R →ₐ[A] A, f.comp u = g ((Algebra.ofId A k).comp f) := by
  choose u hu using fun y => interpolate (R := R) hs (fun v => g v y)
  refine ⟨{ toFun := u
            map_zero' := h _ _ fun f => by rw [hu, map_zero, map_zero]
            map_one' := h _ _ fun f => by rw [hu, map_one, map_one]
            map_add' := fun x y => h _ _ fun f => by rw [hu, map_add, map_add, hu, hu]
            map_mul' := fun x y => h _ _ fun f => by rw [hu, map_mul, map_mul, hu, hu]
            commutes' := fun a => h _ _ fun f => by
              rw [hu, AlgHom.commutes, AlgHom.commutes] }, ?_⟩
  exact fun f => AlgHom.ext fun y => hu y f

-- Apply the interpolated ring map to the universal point of the source level.
private theorem lift_level (X : BTGroup p A n) (Y : BTGroup p A m)
    (h : Separates A (X.level r).R) (hs : ∀ a, algebraMap A k a = 0 ↔ ¬ IsUnit a)
    (q : X.pts (algebraMap A k) →+ Y.pts (algebraMap A A)) :
    ∃ y : Y.pts (algebraMap A (X.level r).R), ∀ f : (X.level r).R →ₐ[A] A,
      push Y.toDivisiblePoints f y = q (push X.toDivisiblePoints (Algebra.ofId A k)
        (sectionPoint (X.level r) f)) := by
  let L := X.level r
  let N := Y.level r
  let := Module.Finite.of_basis L.basis
  let := Module.Free.of_basis L.basis
  have H (v : L.R →ₐ[A] k) : ∃ t : N.R →ₐ[A] A, sectionPoint N t = q (sectionPoint L v) :=
    sectionPoint_surj N _ (by rw [← map_nsmul, sectionPoint_torsion, map_zero])
  choose g hg using H
  obtain ⟨u, hu⟩ := interpolate_map h hs g
  refine ⟨sectionPoint N u, fun f => ?_⟩
  rw [push_sectionPoint, push_sectionPoint, hu, hg]

private theorem lift_special_point (X : BTGroup p A n) (h : Separates A (X.level r).R)
    (x : X.pts (algebraMap A k)) (hx : p ^ r • x = 0) :
    ∃ z : X.pts (algebraMap A A), p ^ r • z = 0 ∧
      push X.toDivisiblePoints (Algebra.ofId A k) z = x := by
  let := Module.Finite.of_basis (X.level r).basis
  let := Module.Free.of_basis (X.level r).basis
  obtain ⟨g, rfl⟩ := sectionPoint_surj (X.level r) x hx
  obtain ⟨f, hf⟩ := special_lift h _ g.toRingHom g.comp_algebraMap
  refine ⟨sectionPoint _ f, sectionPoint_torsion _ _, ?_⟩
  rw [push_sectionPoint]
  exact congrArg (sectionPoint _) (AlgHom.ext (RingHom.congr_fun hf))

end Lift

section Assembly
variable {p n m : ℕ} [Fact p.Prime] {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] {X : BTGroup p A n} {Y : BTGroup p A m}

-- Each level is determined by its values on integral points. This also
-- forces agreement along the transition maps and with the group law.
private structure Values (X : BTGroup p A n) (Y : BTGroup p A m) where
  sep (r : ℕ) : Separates A (X.level r).R ∧
    Separates A ((X.level r).R ⊗[A] (X.level r).R)
  sections : X.pts (algebraMap A A) →+ Y.pts (algebraMap A A)
  level (r : ℕ) : Y.pts (algebraMap A (X.level r).R)
  agree (r : ℕ) (f : (X.level r).R →ₐ[A] A) :
    push Y.toDivisiblePoints f (level r) = sections (sectionPoint (X.level r) f)

namespace Values
variable (w : Values X Y)

private theorem transition {r t : ℕ} (hle : r ≤ t) :
    ∃ u : (X.level t).R →ₐ[A] (X.level r).R,
      sectionPoint (X.level t) u = sectionPoint (X.level r) (AlgHom.id _ _) ∧
      push Y.toDivisiblePoints u (w.level t) = w.level r := by
  let x := sectionPoint (X.level r) (AlgHom.id _ _)
  have ht : p ^ t • x = 0 := by
    obtain ⟨a, ha⟩ := pow_dvd_pow p hle
    rw [ha, mul_comm, mul_smul, sectionPoint_torsion, smul_zero]
  obtain ⟨u, hu⟩ := sectionPoint_surj (X.level t) x ht
  refine ⟨u, hu, detect_points Y (w.sep r).1 _ _ ?_⟩
  intro f
  rw [push_comp, w.agree, w.agree, ← push_sectionPoint, hu, push_sectionPoint,
    AlgHom.comp_id]

private theorem agree_le {r t : ℕ} (hle : r ≤ t) (f : (X.level r).R →ₐ[A] B)
    (g : (X.level t).R →ₐ[A] B) (h : sectionPoint (X.level r) f = sectionPoint (X.level t) g) :
    push Y.toDivisiblePoints f (w.level r) = push Y.toDivisiblePoints g (w.level t) := by
  obtain ⟨u, hu, he⟩ := w.transition hle
  have hg : f.comp u = g := by
    apply sectionPoint_inj (X.level t)
    rw [← push_sectionPoint, hu, push_sectionPoint, AlgHom.comp_id, h]
  rw [← he, push_comp, hg]

private theorem evaluate (x : X.pts (algebraMap A B)) :
    ∃ y : Y.pts (algebraMap A B), ∀ r (f : (X.level r).R →ₐ[A] B),
      sectionPoint (X.level r) f = x → push Y.toDivisiblePoints f (w.level r) = y := by
  obtain ⟨t, ht⟩ := X.torsion _ x
  obtain ⟨g, rfl⟩ := sectionPoint_surj (X.level t) x ht
  refine ⟨push Y.toDivisiblePoints g (w.level t), fun r f h => ?_⟩
  rcases le_total r t with hle | hle
  · exact w.agree_le hle f g h
  · exact (w.agree_le hle g f h.symm).symm

private def value (x : X.pts (algebraMap A B)) : Y.pts (algebraMap A B) :=
  (w.evaluate x).choose

private theorem value_section (r : ℕ) (f : (X.level r).R →ₐ[A] B) :
    w.value (sectionPoint (X.level r) f) = push Y.toDivisiblePoints f (w.level r) :=
  ((w.evaluate _).choose_spec r f rfl).symm

private theorem value_natural (u : B →ₐ[A] C) (x : X.pts (algebraMap A B)) :
    w.value (push X.toDivisiblePoints u x) = push Y.toDivisiblePoints u (w.value x) := by
  obtain ⟨t, ht⟩ := X.torsion _ x
  obtain ⟨g, rfl⟩ := sectionPoint_surj (X.level t) x ht
  rw [push_sectionPoint, value_section, value_section, push_comp]

private theorem value_sections (x : X.pts (algebraMap A A)) : w.value x = w.sections x := by
  obtain ⟨t, ht⟩ := X.torsion _ x
  obtain ⟨g, rfl⟩ := sectionPoint_surj (X.level t) x ht
  rw [value_section, w.agree]

private theorem value_add_sep (hs : Separates A B) (x y : X.pts (algebraMap A B)) :
    w.value (x + y) = w.value x + w.value y := by
  apply detect_points Y hs
  intro f
  rw [map_add, ← value_natural, ← value_natural, ← value_natural, map_add, value_sections,
    value_sections, value_sections, map_add]

private theorem value_add (x y : X.pts (algebraMap A B)) :
    w.value (x + y) = w.value x + w.value y := by
  obtain ⟨r, f, g, rfl, rfl⟩ := common_level X x y
  let R := (X.level r).R
  let i : R →ₐ[A] R ⊗[A] R := Algebra.TensorProduct.includeLeft
  let j : R →ₐ[A] R ⊗[A] R := Algebra.TensorProduct.includeRight
  let u := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hi : u.comp i = f := Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hj : u.comp j = g := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have h := congrArg (push Y.toDivisiblePoints u) (w.value_add_sep (w.sep r).2
    (sectionPoint (X.level r) i) (sectionPoint (X.level r) j))
  rw [map_add, ← value_natural, ← value_natural, ← value_natural, map_add,
    push_sectionPoint, push_sectionPoint, hi, hj] at h
  exact h

private def app (f : A →+* B) : X.pts f →+ Y.pts f :=
  letI := f.toAlgebra
  AddMonoidHom.mk' w.value w.value_add

omit [Algebra A B] [Algebra A C] in
private theorem natural (f : A →+* B) (g : B →+* C) (x : X.pts f) :
    w.app (g.comp f) (X.push f g x) = Y.push f g (w.app f x) := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let u : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  exact w.value_natural u x

end Values
end Assembly

section Quotient
variable {p n : ℕ} [Fact p.Prime] {A K k : Type} [CommRing A] [IsDomain A]
  [Field k]

private theorem nonzero_map [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra A k] (X : BTGroup p A n) (Y : BTGroup p A 1)
    (T : TateCoordinates X (algebraMap A K)) (T' : TateCoordinates Y (algebraMap A K))
    (hs : ∀ a, algebraMap A k a = 0 ↔ ¬ IsUnit a)
    (x : X.pts (algebraMap A k)) (hx : p • x = 0) (hn : x ≠ 0) :
    ∃ (w : Values X Y) (z : X.pts (algebraMap A K)), p • z = 0 ∧ w.value z ≠ 0 := by
  obtain ⟨y, hy, hne⟩ := integral_generator Y T'
  obtain ⟨q, hq⟩ := extend_character x hx hn y hy hne (Y.torsion _) (integral_roots Y T')
  have sep := tate_separates X T
  choose t ht using fun r => lift_level X Y (sep r).1 hs q
  let w : Values X Y :=
    ⟨sep, q.comp (push X.toDivisiblePoints (Algebra.ofId A k)), t, ht⟩
  obtain ⟨u, hu, he⟩ := lift_special_point X (sep 1).1 x (by rw [pow_one]; exact hx)
  rw [pow_one] at hu
  let i := Algebra.ofId A K
  refine ⟨w, push X.toDivisiblePoints i u, by rw [← map_nsmul, hu, map_zero], ?_⟩
  rw [w.value_natural, w.value_sections]
  intro hz
  have hh := push_inj Y i (IsFractionRing.injective A K) (hz.trans (map_zero _).symm)
  exact hq ((congrArg q he.symm).trans hh)

/-- Paper: Complete, proof of IV.2.9.3.1, p. 440. Over the valuation ring, a nonzero
special point of order p gives a natural morphism into a height-one group that is
nonzero on generic p-torsion. We use only the Tate coordinates of both groups. -/
public theorem exists_torsion_map [ValuationRing A] [NormedField K]
    (i : A →+* K) (hi : Function.Injective i) (hi' : ∀ z, z ∈ Set.range i ↔ ‖z‖ ≤ 1)
    (s : A →+* k) (hs : ∀ a, s a = 0 ↔ ¬ IsUnit a)
    (X : BTGroup p A n) (Y : BTGroup p A 1)
    (T : TateCoordinates X i) (T' : TateCoordinates Y i)
    (x : X.pts s) (hx : p • x = 0) (hn : x ≠ 0) :
    ∃ (f : ∀ {B : Type} [CommRing B] (a : A →+* B), X.pts a →+ Y.pts a),
      (∀ {B C : Type} [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) (v),
        f (b.comp a) (X.push a b v) = Y.push a b (f a v)) ∧
      ∃ z : X.pts i, p • z = 0 ∧ f i z ≠ 0 := by
  let := i.toAlgebra
  let := s.toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : IsFractionRing A K := by
    apply IsFractionRing.of_field
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · obtain ⟨a, ha⟩ := (hi' _).mpr hz
      exact ⟨a, 1, by rw [map_one, div_one]; exact ha.symm⟩
    · have hle : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hz)
      obtain ⟨a, ha⟩ := (hi' _).mpr hle
      exact ⟨1, a, by rw [map_one, one_div, show algebraMap A K a = z⁻¹ from ha, inv_inv]⟩
  have := (ValuationRing.integers A K).isIntegrallyClosed
  obtain ⟨w, z, hz, hw⟩ := nonzero_map (k := k) (K := K) X Y T T' hs x hx hn
  exact ⟨fun a => w.app a, fun a b v => w.natural a b v, z, hz, hw⟩

end Quotient

section PrimitiveRow
open scoped Matrix
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)
variable {p : ℕ} [Fact p.Prime]

private theorem complete_row {R : Type} [CommRing R] (r : Fin 2 → R)
    (h : IsUnit (r 0) ∨ IsUnit (r 1)) :
    ∃ g : GL (Fin 2) R, ∀ j, g⁻¹.val 1 j = r j := by
  obtain h | h := h
  · let H : GL (Fin 2) R := GeneralLinearGroup.mk'' !![0, 1; r 0, r 1] (by
      rw [Matrix.det_fin_two]
      change IsUnit ((0 : R) * r 1 - 1 * r 0)
      rw [zero_mul, one_mul, zero_sub]
      exact h.neg)
    refine ⟨H⁻¹, fun j => ?_⟩
    rw [inv_inv]
    fin_cases j <;> rfl
  · let H : GL (Fin 2) R := GeneralLinearGroup.mk'' !![1, 0; r 0, r 1] (by
      rw [Matrix.det_fin_two]
      change IsUnit ((1 : R) * r 1 - 0 * r 0)
      rw [one_mul, zero_mul, sub_zero]
      exact h)
    refine ⟨H⁻¹, fun j => ?_⟩
    rw [inv_inv]
    fin_cases j <;> rfl

private theorem row_kernel {R C : Type} [CommRing R] [Field C] (f : R →+* C)
    (g : GL (Fin 2) R) :
    let A : Matrix (Fin 1) (Fin 2) C := Matrix.of fun _ j => f (g⁻¹.val 1 j)
    let c : Fin 2 → C := fun i => f (g.val i 0)
    c ≠ 0 ∧ LinearMap.ker (Matrix.toLin' A) = Submodule.span C {c} := by
  dsimp only
  let G := map f g
  let H := map f g⁻¹
  let v : Fin 2 → C := Pi.single 0 1
  let c : Fin 2 → C := fun i => f (g.val i 0)
  let A : Matrix (Fin 1) (Fin 2) C := Matrix.of fun _ j => f (g⁻¹.val 1 j)
  have hHG : H.val * G.val = 1 := by
    rw [← GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hGH : G.val * H.val = 1 := by
    rw [← GeneralLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hc : G.val.mulVec v = c := Matrix.mulVec_single_one G.val 0
  have hA (x : Fin 2 → C) : A.mulVec x 0 = H.val.mulVec x 1 := rfl
  refine ⟨fun hn => ?_, ?_⟩
  · have he := congrArg (H.val.mulVec) (hc.trans hn)
    rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact one_ne_zero (congrFun he 0)
  · ext x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hzero : H.val.mulVec x 1 = 0 := (hA x).symm.trans (congrFun hx 0)
      have he : H.val.mulVec x = (H.val.mulVec x 0) • v := by
        apply funext
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [v, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · simp only [v, Pi.smul_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            smul_eq_mul, mul_zero, hzero]
      refine ⟨H.val.mulVec x 0, ?_⟩
      have hh := congrArg (G.val.mulVec) he
      rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec, Matrix.mulVec_smul, hc] at hh
      exact hh.symm
    · rintro ⟨a, rfl⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      change A.mulVec (a • c) i = (0 : Fin 1 → C) i
      rw [hi, hA, Matrix.mulVec_smul, ← hc, Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
      simp only [v, Pi.smul_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_zero, Pi.zero_apply]

/-- A row with nonzero action at level one extends to an integral change
of basis. Its kernel over the coefficient field is the given line. -/
public theorem primitive_kernel {O C : Type} [CommRing O] [Field C]
    {i : O →+* C} {Y : BTGroup p O 1} (T : TateCoordinates Y i)
    (m : ℤ_[p] →+* C) (V : Submodule C (Fin 2 → C)) (hv : Module.finrank C V = 1)
    (A : Matrix (Fin 1) (Fin 2) ℤ_[p]) (ha : ∀ x ∈ V, (A.map m).mulVec x ∈
      (⊥ : Submodule C (Fin 1 → C))) (t : Fin 2 → ℤ_[p])
    (hn : T.atLevel 1 (A.mulVec t) ≠ 0) :
    ∃ g : GL (Fin 2) ℤ_[p],
      A = Matrix.of (fun (_ : Fin 1) (j : Fin 2) => g⁻¹.val 1 j) ∧
      V = Submodule.span C {fun j => m (g.val j 0)} ∧
      V = LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Fin 1) (j : Fin 2) =>
        m (g⁻¹.val 1 j))) := by
  let r : Fin 2 → ℤ_[p] := fun j => A 0 j
  have hu : IsUnit (r 0) ∨ IsUnit (r 1) := by
    by_contra! hu
    have hd (i : Fin 2) : (p : ℤ_[p]) ∣ r i := by
      fin_cases i
      · exact (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hu.1)
      · exact (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hu.2)
    apply hn
    apply (T.kernel 1 _).mpr
    intro i
    rw [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Subsingleton.elim i 0]
    exact dvd_add (dvd_mul_of_dvd_left (hd 0) _) (dvd_mul_of_dvd_left (hd 1) _)
  obtain ⟨g, hg⟩ := complete_row r hu
  have hA : A = Matrix.of (fun (_ : Fin 1) (j : Fin 2) => g⁻¹.val 1 j) := by
    ext i j
    rw [Matrix.of_apply, Subsingleton.elim i 0, hg]
  obtain ⟨hc, hk⟩ := row_kernel m g
  let B : Matrix (Fin 1) (Fin 2) C := Matrix.of fun _ j => m (g⁻¹.val 1 j)
  have hB : A.map m = B := by
    rw [hA]
    rfl
  have hle : V ≤ LinearMap.ker (Matrix.toLin' B) := by
    intro x hx
    have hmem := ha x hx
    rw [Submodule.mem_bot, hB] at hmem
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact hmem
  rw [hk] at hle
  have hspan : V = Submodule.span C {fun i => m (g.val i 0)} :=
    Submodule.eq_of_le_of_finrank_eq hle (hv.trans (finrank_span_singleton hc).symm)
  exact ⟨g, hA, hspan, hspan.trans hk.symm⟩

end PrimitiveRow
end TorsionReduction
end Masullo.PartIV.Shtukas
