module

public import Masullo.PartIV.Chapter2.FixedDiscFamilies
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber

/-! Complete Part IV, Chapter 2, §IV.2.2.3 ("A first order calculation",
Proposition IV.2.2.3.1, `sht:tangent`, `sht:deformations`, p. 415):
* Dual numbers `R[ε] = DualNumber R = TrivSqZeroExt R R` with reduction `R[ε] →ₐ[A] R`
  (`dualNumberProj`) and section `R →ₐ[A] R[ε]` (`dualNumberIncl`).
* Commutation of all family rings (IV.2.1.1.2)–(IV.2.1.1.5) and fixed-disc rings (IV.2.2.4.1)
  with dual numbers (`familyRings_dualNumber_equiv`, `fixedRings_dualNumber_equiv`).
* The two-term deformation complex (IV.2.2.3.1):
  `End_{S_R}(M) → ∏_x End_{L_{x,R}}(M_x^{(0)}), u ↦ (i_x(u) - α_x s_x(u) α_x^{-1})_x`,
  with `DeformationH0` (kernel) and `DeformationH1` (cokernel).
* First-order lifts with identified reduction (`FirstOrderLift`, `FirstOrderLiftClasses`) and
  infinitesimal automorphisms inducing the identity (`InfinitesimalAut`).
* Proposition IV.2.2.3.1 (`sht:tangent`) for the punctured (`Sht_{G,r}`), adic (`Sht^{ad}_{G,r}`),
  and fixed-arithmetic-disc (`Sht^{fix}_{G,r}`) moduli functors. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped DualNumber TensorProduct

/-! ### Dual numbers and commutation with the family and fixed-disc rings (p. 415) -/

section DualNumbers

variable (F : Type*) [Field F] [NumberField F]
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.2.3, p. 415. Canonical `A`-algebra reduction homomorphism
`R[ε] →ₐ[A] R` sending `ε ↦ 0`. -/
@[expose] def dualNumberProj : DualNumber R →ₐ[𝓞 F] R :=
  TrivSqZeroExt.fstHom (𝓞 F) R R

/-- Paper: Complete IV.2.2.3, p. 415. Canonical `A`-algebra section homomorphism
`R →ₐ[A] R[ε]` sending `r ↦ r + 0·ε`. -/
@[expose] def dualNumberIncl : R →ₐ[𝓞 F] DualNumber R :=
  TrivSqZeroExt.inlAlgHom (𝓞 F) R R

@[simp] theorem dualNumberProj_comp_incl :
    (dualNumberProj F R).comp (dualNumberIncl F R) = AlgHom.id (𝓞 F) R := by
  ext r; rfl

/-- Paper: Complete IV.2.2.3, p. 415. A dual-number identification preserves
reduction, the section, and the specified image of the parameter `ε`. -/
structure DualNumberRingIso {A B : Type*} [CommRing A] [CommRing B]
    (proj : B →+* A) (incl : A →+* B) (epsilon : B) where
  equiv : DualNumber A ≃+* B
  proj_apply (z : DualNumber A) : proj (equiv z) = z.fst
  incl_apply (a : A) : equiv (TrivSqZeroExt.inl a) = incl a
  epsilon_apply : equiv (TrivSqZeroExt.inr (1 : A)) = epsilon

/-- Paper: Complete IV.2.2.3, p. 415. Existence of a dual-number identification
with the specified structure maps. -/
@[expose] def IsDualNumberEquiv {A B : Type*} [CommRing A] [CommRing B]
    (proj : B →+* A) (incl : A →+* B) (epsilon : B) : Prop :=
  Nonempty (DualNumberRingIso proj incl epsilon)

end DualNumbers

section

private theorem dualRing_apply {A B : Type*} [CommRing A] [CommRing B]
    {p : B →+* A} {i : A →+* B} {e : B} (d : DualNumberRingIso p i e) (z : DualNumber A) :
    d.equiv z = i z.fst + i z.snd * e := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z]
  have he : d.equiv (ε : DualNumber A) = e := d.epsilon_apply
  rw [map_add, d.incl_apply, DualNumber.inr_eq_smul_eps, ← TrivSqZeroExt.inl_mul_eq_smul,
    map_mul, d.incl_apply, he]

private theorem dualRing_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (p : B →+* A) (i : A →+* B) (e : B) (hpi : p.comp i = RingHom.id A)
    (hp : p e = 0) (he : e * e = 0)
    (hb : Function.Bijective (fun z : DualNumber A => i z.fst + i z.snd * e)) :
    IsDualNumberEquiv p i e := by
  let data : {q : (A →ₐ[ℤ] B) × B // q.2 * q.2 = 0 ∧ ∀ a, Commute q.2 (q.1 a)} :=
    ⟨(i.toIntAlgHom, e), he, fun a => mul_comm _ _⟩
  let f : DualNumber A →+* B := (DualNumber.lift data).toRingHom
  have hf (z : DualNumber A) : f z = i z.fst + i z.snd * e :=
    DualNumber.lift_apply_apply data z
  have hbij : Function.Bijective f := by
    rwa [show (f : DualNumber A → B) = _ from funext hf]
  refine ⟨⟨RingEquiv.ofBijective f hbij, ?_, ?_, ?_⟩⟩
  · intro z
    rw [RingEquiv.ofBijective_apply, hf, map_add, map_mul, hp, mul_zero, add_zero]
    exact RingHom.congr_fun hpi z.fst
  · intro a
    exact DualNumber.lift_apply_inl data a
  · exact DualNumber.lift_apply_eps data

private theorem dualRing_tensor {K C R : Type*} [CommRing K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] :
    IsDualNumberEquiv
      (Algebra.TensorProduct.map (AlgHom.id K C) (TrivSqZeroExt.fstHom K R R)).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id K C) (TrivSqZeroExt.inlAlgHom K R R)).toRingHom
      (1 ⊗ₜ[K] TrivSqZeroExt.inr (1 : R)) := by
  let p : C ⊗[K] DualNumber R →+* C ⊗[K] R :=
    (Algebra.TensorProduct.map (AlgHom.id K C) (TrivSqZeroExt.fstHom K R R)).toRingHom
  let i : C ⊗[K] R →+* C ⊗[K] DualNumber R :=
    (Algebra.TensorProduct.map (AlgHom.id K C) (TrivSqZeroExt.inlAlgHom K R R)).toRingHom
  let q : C ⊗[K] DualNumber R →ₗ[K] C ⊗[K] R :=
    TensorProduct.map LinearMap.id ((TrivSqZeroExt.sndHom R R).restrictScalars K)
  let e : C ⊗[K] DualNumber R := 1 ⊗ₜ[K] TrivSqZeroExt.inr (1 : R)
  have hi (c : C) (r : R) : i (c ⊗ₜ[K] r) = c ⊗ₜ[K] TrivSqZeroExt.inl r := rfl
  have hpt (c : C) (r : DualNumber R) : p (c ⊗ₜ[K] r) = c ⊗ₜ[K] r.fst := rfl
  have hqt (c : C) (r : DualNumber R) : q (c ⊗ₜ[K] r) = c ⊗ₜ[K] r.snd := rfl
  have hie (c : C) (r : R) :
      i (c ⊗ₜ[K] r) * e = c ⊗ₜ[K] TrivSqZeroExt.inr r := by
    rw [hi, show e = 1 ⊗ₜ[K] TrivSqZeroExt.inr (1 : R) from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, TrivSqZeroExt.inl_mul_inr,
      smul_eq_mul, mul_one]
  have hpi : p.comp i = RingHom.id _ := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c r => rfl
    | add a b ha hb => simp only [map_add, RingHom.id_apply, ha, hb]
  refine dualRing_of_bijective p i e hpi ?_ ?_ ?_
  · exact TensorProduct.tmul_zero _ _
  · simp only [e, Algebra.TensorProduct.tmul_mul_tmul, TrivSqZeroExt.inr_mul_inr,
      TensorProduct.tmul_zero]
  have hp (a : C ⊗[K] R) : p (i a) = a := RingHom.congr_fun hpi a
  have hq (a : C ⊗[K] R) : q (i a) = 0 := by
    induction a using TensorProduct.inductionOn with
    | tmul c r => exact TensorProduct.tmul_zero _ _
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hqe (a : C ⊗[K] R) : q (i a * e) = a := by
    induction a using TensorProduct.inductionOn with
    | tmul c r => rw [hie, hqt, TrivSqZeroExt.snd_inr]
    | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb]
  constructor
  · intro a b h
    apply TrivSqZeroExt.ext
    · simpa only [map_add, map_mul, hp, show p e = 0 from TensorProduct.tmul_zero _ _,
        mul_zero, add_zero] using congrArg p h
    · simpa only [map_add, hq, hqe, zero_add] using congrArg q h
  · intro z
    have hs (a : C ⊗[K] DualNumber R) : i (p a) + i (q a) * e = a := by
      induction a using TensorProduct.inductionOn with
      | tmul c r =>
        rw [hpt, hqt, hi, hie, ← TensorProduct.tmul_add, r.inl_fst_add_inr_snd_eq]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, add_mul, add_add_add_comm, ha, hb]
    exact ⟨⟨p z, q z⟩, hs z⟩

private theorem dualRing_powerSeries {A B : Type*} [CommRing A] [CommRing B]
    {p : B →+* A} {i : A →+* B} {e : B} (d : DualNumberRingIso p i e) :
    IsDualNumberEquiv (PowerSeries.map p) (PowerSeries.map i) (PowerSeries.C e) := by
  have hpi (a : A) : p (i a) = a := by rw [← d.incl_apply, d.proj_apply, TrivSqZeroExt.fst_inl]
  have hpe : p e = 0 := by rw [← d.epsilon_apply, d.proj_apply, TrivSqZeroExt.fst_inr]
  have he : e * e = 0 := by rw [← d.epsilon_apply, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  refine dualRing_of_bijective _ _ _ ?_ ?_ ?_ ?_
  · rw [← PowerSeries.map_comp, show p.comp i = RingHom.id A from RingHom.ext hpi]
    exact RingHom.ext fun a => congrFun PowerSeries.map_id a
  · rw [PowerSeries.map_C, hpe, map_zero]
  · rw [← map_mul, he, map_zero]
  · let f (z : DualNumber (PowerSeries A)) :=
      PowerSeries.map i z.fst + PowerSeries.map i z.snd * PowerSeries.C e
    have hc (n : ℕ) (z : DualNumber (PowerSeries A)) :
        PowerSeries.coeff n (f z) =
          d.equiv ⟨PowerSeries.coeff n z.fst, PowerSeries.coeff n z.snd⟩ := by
      refine Eq.trans ?_ (dualRing_apply d _).symm
      simp only [f, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
      rfl
    suffices Function.Bijective f by exact this
    constructor
    · intro x y h
      apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
      · exact congrArg TrivSqZeroExt.fst (d.equiv.injective ((hc n x).symm.trans (h ▸ hc n y)))
      · exact congrArg TrivSqZeroExt.snd (d.equiv.injective ((hc n x).symm.trans (h ▸ hc n y)))
    · intro b
      let a (n : ℕ) := d.equiv.symm (PowerSeries.coeff n b)
      let z : DualNumber (PowerSeries A) :=
        ⟨PowerSeries.mk (fun n => (a n).fst), PowerSeries.mk (fun n => (a n).snd)⟩
      refine ⟨z, ?_⟩
      apply PowerSeries.ext
      intro n
      refine (hc n z).trans ?_
      have ha : (⟨PowerSeries.coeff n z.fst, PowerSeries.coeff n z.snd⟩ : DualNumber A) = a n := by
        exact TrivSqZeroExt.ext (PowerSeries.coeff_mk (R := A) n (fun k => (a k).fst))
          (PowerSeries.coeff_mk (R := A) n (fun k => (a k).snd))
      exact (congrArg d.equiv ha).trans (d.equiv.apply_symm_apply _)

private def mapDual {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun z := ⟨f z.fst, f z.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f _ _
    · exact (map_add f (x.fst * y.snd) (x.snd * y.fst)).trans
        (congr (congrArg (· + ·) (map_mul f x.fst y.snd)) (map_mul f x.snd y.fst))

private theorem dualRing_natural {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {p : B →+* A} {i : A →+* B} {e : B}
    {p' : D →+* C} {i' : C →+* D} {e' : D}
    (d : DualNumberRingIso p i e) (d' : DualNumberRingIso p' i' e')
    (f : A →+* C) (g : B →+* D) (hi : ∀ a, g (i a) = i' (f a)) (he : g e = e')
    (z : DualNumber A) :
    g (d.equiv z) = d'.equiv (mapDual f z) := by
  rw [dualRing_apply, dualRing_apply, map_add, map_mul, hi, hi, he]
  rfl

private theorem dualRing_away {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {p : B →+* A} {i : A →+* B} {e : B} (d : DualNumberRingIso p i e)
    [Algebra A C] [Algebra B D] (a : A) (b : B) (hab : i a = b)
    [IsLocalization.Away a C] [IsLocalization.Away b D]
    (P : D →+* C) (I : C →+* D)
    (hP : ∀ y, P (algebraMap B D y) = algebraMap A C (p y))
    (hI : ∀ x, I (algebraMap A C x) = algebraMap B D (i x)) :
    IsDualNumberEquiv P I (algebraMap B D e) := by
  let f : B →+* DualNumber C :=
    (mapDual (algebraMap A C)).comp d.equiv.symm.toRingHom
  have hf (z : DualNumber A) : f (d.equiv z) = mapDual (algebraMap A C) z := by
    rw [show f (d.equiv z) = mapDual (algebraMap A C) (d.equiv.symm (d.equiv z)) from rfl,
      d.equiv.symm_apply_apply]
  have hfb : f b = TrivSqZeroExt.inl (algebraMap A C a) := by
    rw [← hab, ← d.incl_apply, hf]
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_zero _
  have hu : IsUnit (f b) := by
    rw [hfb, TrivSqZeroExt.isUnit_inl_iff]
    exact IsLocalization.Away.algebraMap_isUnit a
  let inv : D →+* DualNumber C := IsLocalization.Away.lift b hu
  have hinv (y : B) : inv (algebraMap B D y) = f y := IsLocalization.Away.lift_eq b hu y
  have hpi : P.comp I = RingHom.id C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingHom.id_apply, hI, hP, ← d.incl_apply, d.proj_apply,
      TrivSqZeroExt.fst_inl]
  have hp : P (algebraMap B D e) = 0 := by
    rw [hP, ← d.epsilon_apply, d.proj_apply, TrivSqZeroExt.fst_inr, map_zero]
  have he : algebraMap B D e * algebraMap B D e = 0 := by
    rw [← map_mul, ← d.epsilon_apply, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero]
  refine dualRing_of_bijective P I _ hpi hp he ?_
  let data : {q : (C →ₐ[ℤ] D) × D // q.2 * q.2 = 0 ∧ ∀ x, Commute q.2 (q.1 x)} :=
    ⟨(I.toIntAlgHom, algebraMap B D e), he, fun x => mul_comm _ _⟩
  let g : DualNumber C →+* D := (DualNumber.lift data).toRingHom
  have hg (z : DualNumber C) : g z = I z.fst + I z.snd * algebraMap B D e :=
    DualNumber.lift_apply_apply data z
  have hgi (x : C) : g (TrivSqZeroExt.inl x) = I x := DualNumber.lift_apply_inl data x
  have hge : g (ε : DualNumber C) = algebraMap B D e := DualNumber.lift_apply_eps data
  suffices Function.Bijective g by
    rwa [show (g : DualNumber C → D) = _ from funext hg] at this
  have hleft : inv.comp g = RingHom.id (DualNumber C) := by
    apply DualNumber.ringHom_ext
    · apply IsLocalization.ringHom_ext (Submonoid.powers a)
      apply RingHom.ext
      intro x
      have hx : algebraMap C (DualNumber C) (algebraMap A C x) =
          TrivSqZeroExt.inl (algebraMap A C x) := rfl
      simp only [RingHom.comp_apply, RingHom.id_apply, hx, hgi, hI, hinv]
      rw [← d.incl_apply, hf]
      exact TrivSqZeroExt.ext rfl (map_zero _)
    · rw [RingHom.comp_apply, hge, hinv, ← d.epsilon_apply, hf, RingHom.id_apply]
      exact TrivSqZeroExt.ext (map_zero _) (map_one _)
  have hright : g.comp inv = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := d.equiv.surjective y
    simp only [RingHom.comp_apply, RingHom.id_apply, hinv]
    rw [hf, hg, dualRing_apply, map_add, map_mul]
    exact congr (congrArg (· + ·) (hI z.fst))
      (congrArg (· * algebraMap B D e) (hI z.snd))
  have hleft' : Function.LeftInverse inv g := fun z => RingHom.congr_fun hleft z
  have hright' : Function.RightInverse inv g := fun z => RingHom.congr_fun hright z
  exact ⟨hleft'.injective, hright'.surjective⟩

private theorem dualRing_tower {A B : Type*} [CommRing A] [CommRing B]
    {S T : ℕ → Type*} [∀ n, CommRing (S n)] [∀ n, CommRing (T n)]
    {s : ∀ n, S (n + 1) →+* S n} {t : ∀ n, T (n + 1) →+* T n}
    {π : ∀ n, A →+* S n} {ρ : ∀ n, B →+* T n}
    (hA : TauCeti.IsRingTowerLimit s π) (hB : TauCeti.IsRingTowerLimit t ρ)
    (p : B →+* A) (i : A →+* B) (e : B)
    {pn : ∀ n, T n →+* S n} {in_ : ∀ n, S n →+* T n} {en : ∀ n, T n}
    (d : ∀ n, DualNumberRingIso (pn n) (in_ n) (en n))
    (hp : ∀ n b, π n (p b) = pn n (ρ n b))
    (hi : ∀ n a, ρ n (i a) = in_ n (π n a))
    (he : ∀ n, ρ n e = en n)
    (hti : ∀ n a, t n (in_ (n + 1) a) = in_ n (s n a))
    (hte : ∀ n, t n (en (n + 1)) = en n) :
    IsDualNumberEquiv p i e := by
  refine dualRing_of_bijective p i e ?_ ?_ ?_ ?_
  · apply RingHom.ext
    intro a
    apply hA.ext
    intro n
    simp only [RingHom.comp_apply, RingHom.id_apply, hp, hi, ← (d n).incl_apply,
      (d n).proj_apply, TrivSqZeroExt.fst_inl]
  · apply hA.ext
    intro n
    rw [hp, he, ← (d n).epsilon_apply, (d n).proj_apply, TrivSqZeroExt.fst_inr, map_zero]
  · apply hB.ext
    intro n
    rw [map_mul, he, ← (d n).epsilon_apply, ← map_mul, TrivSqZeroExt.inr_mul_inr,
      map_zero, map_zero]
  · let f (z : DualNumber A) := i z.fst + i z.snd * e
    have hf (n : ℕ) (z : DualNumber A) :
        ρ n (f z) = (d n).equiv (mapDual (π n) z) := by
      refine Eq.trans ?_ (dualRing_apply (d n) _).symm
      simp only [f, map_add, map_mul, hi, he]
      rfl
    suffices Function.Bijective f by exact this
    constructor
    · intro z w h
      have hcoord (n : ℕ) : mapDual (π n) z = mapDual (π n) w :=
        (d n).equiv.injective ((hf n z).symm.trans ((congrArg (ρ n) h).trans (hf n w)))
      exact TrivSqZeroExt.ext (hA.ext fun n => congrArg TrivSqZeroExt.fst (hcoord n))
        (hA.ext fun n => congrArg TrivSqZeroExt.snd (hcoord n))
    · intro b
      let z (n : ℕ) := (d n).equiv.symm (ρ n b)
      have hz (n : ℕ) : (d n).equiv (z n) = ρ n b := (d n).equiv.apply_symm_apply _
      have hzcomp (n : ℕ) : mapDual (s n) (z (n + 1)) = z n := by
        apply (d n).equiv.injective
        rw [← dualRing_natural (d (n + 1)) (d n) (s n) (t n) (hti n) (hte n), hz, hz]
        exact hB.τ_π n b
      let hfst (n : ℕ) : s n (z (n + 1)).fst = (z n).fst :=
        congrArg TrivSqZeroExt.fst (hzcomp n)
      let hsnd (n : ℕ) : s n (z (n + 1)).snd = (z n).snd :=
        congrArg TrivSqZeroExt.snd (hzcomp n)
      let a : DualNumber A :=
        ⟨hA.lift (fun n => (z n).fst) hfst, hA.lift (fun n => (z n).snd) hsnd⟩
      refine ⟨a, hB.ext fun n => (hf n a).trans ?_⟩
      refine (congrArg (d n).equiv ?_).trans (hz n)
      exact TrivSqZeroExt.ext (hA.π_lift _ hfst n) (hA.π_lift _ hsnd n)

private theorem dualRing_tensor_tower {K R A B : Type*} [CommRing K] [CommRing R]
    [CommRing A] [CommRing B] [Algebra K R]
    {S : ℕ → Type*} [∀ n, CommRing (S n)] [∀ n, Algebra K (S n)]
    (s : ∀ n, S (n + 1) →ₐ[K] S n)
    {π : ∀ n, A →+* S n ⊗[K] R} {ρ : ∀ n, B →+* S n ⊗[K] DualNumber R}
    (hA : TauCeti.IsRingTowerLimit
      (fun n => (Algebra.TensorProduct.map (s n) (AlgHom.id K R)).toRingHom) π)
    (hB : TauCeti.IsRingTowerLimit
      (fun n => (Algebra.TensorProduct.map (s n) (AlgHom.id K (DualNumber R))).toRingHom) ρ)
    (p : B →+* A) (i : A →+* B) (e : B)
    (hp : ∀ n b, π n (p b) =
      Algebra.TensorProduct.map (AlgHom.id K (S n)) (TrivSqZeroExt.fstHom K R R) (ρ n b))
    (hi : ∀ n a, ρ n (i a) =
      Algebra.TensorProduct.map (AlgHom.id K (S n)) (TrivSqZeroExt.inlAlgHom K R R) (π n a))
    (he : ∀ n, ρ n e = 1 ⊗ₜ[K] TrivSqZeroExt.inr (1 : R)) :
    IsDualNumberEquiv p i e := by
  let d (n : ℕ) := Classical.choice (dualRing_tensor (K := K) (C := S n) (R := R))
  refine dualRing_tower hA hB p i e d hp hi he ?_ ?_
  · intro n a
    induction a using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro n
    exact congrArg (fun x : S n => x ⊗ₜ[K] TrivSqZeroExt.inr (1 : R)) (map_one (s n))

end
section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem fixedDivisionDisc_dual (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (FixedDivisionDisc.baseChange G v w (DualNumber R) j (dualNumberProj F R))
        (FixedDivisionDisc.baseChange G v w R j (dualNumberIncl F R))
        (FixedDivisionDisc.fromParam G v w (DualNumber R) j (TrivSqZeroExt.inr (1 : R))) := by
  let tr (m : ℕ) : FixedDivisionQuot G v w j (m + 1) →ₐ[𝓞 F] FixedDivisionQuot G v w j m :=
    { toRingHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
      commutes' := fun _ => rfl }
  exact dualRing_tensor_tower tr (FixedDivisionDisc.isRingTowerLimit G v w R j)
    (FixedDivisionDisc.isRingTowerLimit G v w (DualNumber R) j) _ _ _
    (FixedDivisionDisc.π_baseChange G v w (DualNumber R) j (dualNumberProj F R))
    (FixedDivisionDisc.π_baseChange G v w R j (dualNumberIncl F R))
    (fun n => FixedDivisionDisc.π_fromParam G v w (DualNumber R) j n _)

private theorem fixedDivisionFactor_dualIncl (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    FixedDivisionDisc.baseChange G v w R j (dualNumberIncl F R) (fixedDivisionFactor G v w R j) =
      fixedDivisionFactor G v w (DualNumber R) j := by
  apply (FixedDivisionDisc.isRingTowerLimit G v w (DualNumber R) j).ext
  intro n
  rw [fixedDivisionFactor, fixedDivisionFactor, FixedDivisionDisc.π_baseChange,
    FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromBase, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one]

end

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem fixedGlobalToDivisionDisc_tmul (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (s : PowerSeries (𝓞 H)) (a : R) :
    fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a) =
      FixedDivisionDisc.fromBase G v w R j
        (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)) *
      FixedDivisionDisc.fromParam G v w R j a := by
  apply (FixedDivisionDisc.isRingTowerLimit G v w R j).ext
  intro n
  rw [π_fixedGlobalToDivisionDisc_tmul, map_mul, FixedDivisionDisc.π_fromBase,
    FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem fixedDivision_baseChange_generators (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : DivisionDisc G v w (𝓞 F) j) (a : R) :
    FixedDivisionDisc.baseChange G v w R j f (FixedDivisionDisc.fromBase G v w R j x) =
      FixedDivisionDisc.fromBase G v w R' j x ∧
    FixedDivisionDisc.baseChange G v w R j f (FixedDivisionDisc.fromParam G v w R j a) =
      FixedDivisionDisc.fromParam G v w R' j (f a) := by
  constructor <;> apply (FixedDivisionDisc.isRingTowerLimit G v w R' j).ext <;> intro n
  · rw [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_fromBase,
      FixedDivisionDisc.π_fromBase, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  · rw [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_fromParam,
      FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

private theorem fixedShtukaLegs_tmul (G : IntegralModel c)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (x : PunctureIndex F H)
    (s : PowerSeries (𝓞 H)) (a : R) :
    let l := x.level
    let k (j : ℕ) :=
      globalToDivisionDisc G x.v x.w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)
    let ι := algebraMap (FixedDivisionDisc G x.v x.w R (l + 1))
      (FixedPuncturedDisc G x.v x.w R (l + 1))
    let param := FixedDivisionDisc.fromParam G x.v x.w R (l + 1) a
    (fixedShtukaDiagram G R).iMap x (s ⊗ₜ[𝓞 F] a) =
      ι (FixedDivisionDisc.fromBase G x.v x.w R (l + 1) (k (l + 1)) * param) ∧
    (fixedShtukaDiagram G R).sMap x (s ⊗ₜ[𝓞 F] a) =
      ι (FixedDivisionDisc.fromBase G x.v x.w R (l + 1)
        (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g x.liesOver) l (k l)) * param) := by
  let σ := canonicalLocalGround g x.liesOver
  let l := x.level
  let k (j : ℕ) :=
    globalToDivisionDisc G x.v x.w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)
  let ι (j : ℕ) := algebraMap (FixedDivisionDisc G x.v x.w R j)
    (FixedPuncturedDisc G x.v x.w R j)
  let P (j : ℕ) := FixedDivisionDisc.fromParam G x.v x.w R j a
  let B (j : ℕ) := FixedDivisionDisc.fromBase G x.v x.w R j
  constructor
  · exact congrArg (ι (l + 1)) (fixedGlobalToDivisionDisc_tmul G x.v x.w (l + 1) R s a)
  · calc
      _ = fixedPuncturedDiscFrob G x.v x.w R σ l (ι l (B l (k l) * P l)) :=
        congrArg (fun z => fixedPuncturedDiscFrob G x.v x.w R σ l (ι l z))
          (fixedGlobalToDivisionDisc_tmul G x.v x.w l R s a)
      _ = ι (l + 1) (B (l + 1) (divisionDiscFrob G (𝓞 F) σ l (k l)) * P (l + 1)) := by
        rw [show ι l = algebraMap _ _ from rfl, fixedPuncturedDiscFrob_algebraMap, map_mul]
        exact congrArg (ι (l + 1)) (congr
          (congrArg (· * ·) (fixedDivisionDiscFrob_characterize G x.v x.w R σ l (k l) a).1)
          (fixedDivisionDiscFrob_characterize G x.v x.w R σ l (k l) a).2)

private theorem fixedShtukaLegs_generators (G : IntegralModel c)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : PunctureIndex F H)
    (leg : FixedGlobalDisc F H R →+* FixedPuncturedDisc G x.v x.w R (x.level + 1))
    (leg' : FixedGlobalDisc F H R' →+* FixedPuncturedDisc G x.v x.w R' (x.level + 1))
    (y : PowerSeries (𝓞 H) → DivisionDisc G x.v x.w (𝓞 F) (x.level + 1))
    (hleg : ∀ (s : PowerSeries (𝓞 H)) (a : R),
      leg (s ⊗ₜ[𝓞 F] a) =
        algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
          (FixedPuncturedDisc G x.v x.w R (x.level + 1))
          (FixedDivisionDisc.fromBase G x.v x.w R (x.level + 1) (y s) *
            FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1) a))
    (hleg' : ∀ (s : PowerSeries (𝓞 H)) (a : R'),
      leg' (s ⊗ₜ[𝓞 F] a) =
        algebraMap (FixedDivisionDisc G x.v x.w R' (x.level + 1))
          (FixedPuncturedDisc G x.v x.w R' (x.level + 1))
          (FixedDivisionDisc.fromBase G x.v x.w R' (x.level + 1) (y s) *
            FixedDivisionDisc.fromParam G x.v x.w R' (x.level + 1) a)) :
    (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f).comp leg =
      leg'.comp (FixedGlobalDisc.baseChange F H f) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    have h := fixedDivision_baseChange_generators G x.v x.w (x.level + 1) f (y s) a
    refine (congrArg (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f)
      (hleg s a)).trans ?_
    rw [FixedPuncturedDisc.baseChange_algebraMap, map_mul, h.1, h.2]
    exact (hleg' s (f a)).symm
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congr (congrArg (· + ·) ha) hb).trans (map_add _ a b).symm)

end

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem globalDisc_dual (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (GlobalDisc.baseChange F H (dualNumberProj F R))
      (GlobalDisc.baseChange F H (dualNumberIncl F R))
      (GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))) :=
  dualRing_powerSeries (Classical.choice (dualRing_tensor (K := 𝓞 F) (C := 𝓞 H) (R := R)))

private theorem localCoeffRing_dual (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (LocalCoeffRing.baseChange F H w (dualNumberProj F R))
      (LocalCoeffRing.baseChange F H w (dualNumberIncl F R))
      (LocalCoeffRing.fromParam F H w (DualNumber R) (TrivSqZeroExt.inr (1 : R))) :=
  dualRing_tensor_tower (LocalCoeffQuot.transition F H w)
    (LocalCoeffRing.isRingTowerLimit F H w R) (LocalCoeffRing.isRingTowerLimit F H w (DualNumber R))
    _ _ _ (LocalCoeffRing.π_baseChange F H w (dualNumberProj F R))
    (LocalCoeffRing.π_baseChange F H w (dualNumberIncl F R))
    (fun n => LocalCoeffRing.π_fromParam F H w (DualNumber R) n _)

private theorem localDisc_dual (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (LocalDisc.baseChange F H w (dualNumberProj F R))
      (LocalDisc.baseChange F H w (dualNumberIncl F R))
      ((PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R))) (TrivSqZeroExt.inr (1 : R))) :=
  dualRing_powerSeries (Classical.choice (localCoeffRing_dual (F := F) w R))

private theorem localDisc_baseChange_fromBase {w : HeightOneSpectrum (𝓞 H)}
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (z : PowerSeries (w.adicCompletionIntegers H)) :
    LocalDisc.baseChange F H w f (LocalDisc.fromBase F H w R z) =
      LocalDisc.fromBase F H w R' z := by
  have h :
      (LocalDisc.baseChange F H w f).comp (LocalDisc.fromBase F H w R) =
        LocalDisc.fromBase F H w R' := by
    change (PowerSeries.map (LocalCoeffRing.baseChange F H w f)).comp
        (PowerSeries.map (LocalCoeffRing.fromInt F H w R)) =
      PowerSeries.map (LocalCoeffRing.fromInt F H w R')
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  exact RingHom.congr_fun h z

private theorem adicLocalRing_dual (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (AdicLocalRing.baseChange G v w (dualNumberProj F R))
      (AdicLocalRing.baseChange G v w (dualNumberIncl F R))
      (((algebraMap (LocalDisc F H w (DualNumber R)) _).comp
        (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) := by
  have hf : LocalDisc.baseChange F H w (dualNumberIncl F R) (familyDivisionFactor G v w R 1) =
      familyDivisionFactor G v w (DualNumber R) 1 :=
    localDisc_baseChange_fromBase (dualNumberIncl F R) (G.localDivisionFactor v w 1)
  exact dualRing_away (Classical.choice (localDisc_dual (F := F) w R)) _ _ hf _ _
    (AdicLocalRing.baseChange_algebraMap G v w (dualNumberProj F R))
    (AdicLocalRing.baseChange_algebraMap G v w (dualNumberIncl F R))

private theorem localDiscInv_dual (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (LocalDiscInv.baseChange F H v w (dualNumberProj F R))
      (LocalDiscInv.baseChange F H v w (dualNumberIncl F R))
      (((algebraMap (LocalDisc F H w (DualNumber R)) _).comp
        (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) := by
  have hf : LocalDisc.baseChange F H w (dualNumberIncl F R) (localDiscUniformizer F H v w R) =
      localDiscUniformizer F H v w (DualNumber R) :=
    localDisc_baseChange_fromBase (dualNumberIncl F R) _
  exact dualRing_away (Classical.choice (localDisc_dual (F := F) w R)) _ _ hf _ _
    (LocalDiscInv.baseChange_algebraMap v w (dualNumberProj F R))
    (LocalDiscInv.baseChange_algebraMap v w (dualNumberIncl F R))

end

section

private theorem adicCompletion_tower {A : Type*} [CommRing A] (I : Ideal A) :
    TauCeti.IsRingTowerLimit (fun n => Ideal.Quotient.factorPow I (Nat.le_succ n))
      (fun n => (AdicCompletion.evalₐ I n).toRingHom) := by
  have hcompat (x : AdicCompletion I A) {m n : ℕ} (h : m ≤ n) :
      Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
        AdicCompletion.evalₐ I m x := AdicCompletion.factor_evalₐTC h x
  refine ⟨fun n => RingHom.ext fun x => hcompat x (Nat.le_succ n), ?_⟩
  intro x hx
  let step (n : ℕ) := Ideal.Quotient.factorPow I (Nat.le_succ n)
  let T := TauCeti.ringTowerLimit (A := fun n => A ⧸ I ^ n) step
  let π (n : ℕ) : T →+* A ⧸ I ^ n := TauCeti.ringTowerLimit.π (A := fun n => A ⧸ I ^ n) step n
  have hπ {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (π n) = π m := by
    induction n, h using Nat.le_induction with
    | base =>
      apply RingHom.ext
      intro y
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π m y)
      exact congrArg (Ideal.Quotient.factorPow I (le_refl m)) hz.symm |>.trans
        ((Ideal.Quotient.factor_mk _ _).trans hz)
    | succ n h ih =>
      have hfactor : Ideal.Quotient.factorPow I (Nat.le_succ_of_le h) =
          (Ideal.Quotient.factorPow I h).comp (step n) := by
        apply RingHom.ext
        intro q
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        rfl
      rw [hfactor, RingHom.comp_assoc,
        (TauCeti.isRingTowerLimit_ringTowerLimit (A := fun n => A ⧸ I ^ n) step).comp_eq n, ih]
  let L : TauCeti.IsRingTowerLimit step π :=
    TauCeti.isRingTowerLimit_ringTowerLimit (A := fun n => A ⧸ I ^ n) step
  obtain ⟨y, hy, _⟩ := L.existsUnique x hx
  have hL (n : ℕ) : AdicCompletion.evalₐ I n (AdicCompletion.liftRingHom I π hπ y) = x n :=
    (AdicCompletion.evalₐ_liftRingHom I π hπ n y).trans (hy n)
  exact ⟨AdicCompletion.liftRingHom I π hπ y, hL,
    fun z hz => AdicCompletion.ext_evalₐ fun n => (hz n).trans (hL n).symm⟩

private theorem dualRing_span_quotient {A B : Type*} [CommRing A] [CommRing B]
    {p : B →+* A} {i : A →+* B} {e : B} (d : DualNumberRingIso p i e)
    {a : A} {b : B} (hab : i a = b) (n : ℕ)
    {P : (B ⧸ (Ideal.span {b}) ^ n) →+* (A ⧸ (Ideal.span {a}) ^ n)}
    {I : (A ⧸ (Ideal.span {a}) ^ n) →+* (B ⧸ (Ideal.span {b}) ^ n)}
    (hP : ∀ y, P (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (p y))
    (hI : ∀ x, I (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (i x)) :
    IsDualNumberEquiv P I (Ideal.Quotient.mk _ e) := by
  let qa : A →+* A ⧸ (Ideal.span {a}) ^ n := Ideal.Quotient.mk _
  let qb : B →+* B ⧸ (Ideal.span {b}) ^ n := Ideal.Quotient.mk _
  have hpi : P.comp I = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.comp_apply, RingHom.id_apply, hI, hP, ← d.incl_apply, d.proj_apply,
      TrivSqZeroExt.fst_inl]
  have hp : P (qb e) = 0 := by
    exact (hP e).trans (by rw [← d.epsilon_apply, d.proj_apply, TrivSqZeroExt.fst_inr, map_zero])
  have he : qb e * qb e = 0 := by
    rw [← map_mul, ← d.epsilon_apply, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero]
  refine dualRing_of_bijective P I (qb e) hpi hp he ?_
  let f (z : DualNumber (A ⧸ (Ideal.span {a}) ^ n)) := I z.fst + I z.snd * qb e
  have hf (z : DualNumber A) : f (mapDual qa z) = qb (d.equiv z) := by
    rw [dualRing_apply, map_add, map_mul]
    exact congr (congrArg (· + ·) (hI z.fst)) (congrArg (· * qb e) (hI z.snd))
  have hsurj : Function.Surjective (mapDual qa) := by
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.fst
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective z.snd
    exact ⟨⟨x, y⟩, TrivSqZeroExt.ext hx hy⟩
  suffices Function.Bijective f by exact this
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    rw [hf, hf] at hxy
    have hmem : d.equiv (x - y) ∈ (Ideal.span {b}) ^ n := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hxy
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨u, rfl⟩ := d.equiv.surjective q
    have hb : b ^ n = d.equiv (TrivSqZeroExt.inl (a ^ n)) := by
      rw [d.incl_apply, map_pow, hab]
    rw [hb, ← map_mul] at hq
    have h := d.equiv.injective hq
    apply TrivSqZeroExt.ext
    · apply Ideal.Quotient.eq.mpr
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨u.fst, congrArg TrivSqZeroExt.fst h⟩
    · apply Ideal.Quotient.eq.mpr
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨u.snd, ?_⟩
      simpa only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, op_smul_eq_mul, smul_eq_mul,
        zero_mul, add_zero] using congrArg TrivSqZeroExt.snd h
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, rfl⟩ := d.equiv.surjective z
    exact ⟨mapDual qa u, hf u⟩

end

section

private theorem dualRing_completion {A B : Type*} [CommRing A] [CommRing B]
    {p : B →+* A} {i : A →+* B} {e : B} (d : DualNumberRingIso p i e) {a : A} {b : B}
    (hab : i a = b)
    (hp : Ideal.span {b} ≤ (Ideal.span {a}).comap p.toIntAlgHom)
    (hi : Ideal.span {a} ≤ (Ideal.span {b}).comap i.toIntAlgHom) :
    IsDualNumberEquiv (AdicCompletion.mapₐ p.toIntAlgHom hp).toRingHom
      (AdicCompletion.mapₐ i.toIntAlgHom hi).toRingHom
      (algebraMap B (AdicCompletion (Ideal.span {b}) B) e) := by
  let Ia : Ideal A := Ideal.span {a}
  let Ib : Ideal B := Ideal.span {b}
  let pn (n : ℕ) : (B ⧸ Ib ^ n) →+* (A ⧸ Ia ^ n) :=
    Ideal.quotientMap _ p ((Ideal.pow_right_mono hp n).trans (Ideal.le_comap_pow _ n))
  let in_ (n : ℕ) : (A ⧸ Ia ^ n) →+* (B ⧸ Ib ^ n) :=
    Ideal.quotientMap _ i ((Ideal.pow_right_mono hi n).trans (Ideal.le_comap_pow _ n))
  let en (n : ℕ) : B ⧸ Ib ^ n := Ideal.Quotient.mk _ e
  let dn (n : ℕ) : DualNumberRingIso (pn n) (in_ n) (en n) :=
    Classical.choice (dualRing_span_quotient d hab n (P := pn n) (I := in_ n)
      (fun _ => rfl) (fun _ => rfl))
  refine dualRing_tower (adicCompletion_tower Ia) (adicCompletion_tower Ib) _ _ _ dn ?_ ?_ ?_ ?_ ?_
  · exact fun n x => AdicCompletion.evalₐ_mapₐ p.toIntAlgHom hp n x
  · exact fun n x => AdicCompletion.evalₐ_mapₐ i.toIntAlgHom hi n x
  · exact fun n => AdicCompletion.evalₐ_of Ib n e
  · intro n x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  · intro n
    rfl

end

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem adicCompletion_map_unique {A B : Type*} [CommRing A] [CommRing B]
    {Ia : Ideal A} {Ib : Ideal B} (hfa : Ia.FG) (hfb : Ib.FG) (k : A →+* B)
    (hk : Ia ≤ Ib.comap k.toIntAlgHom)
    (K : AdicCompletion Ia A →+* AdicCompletion Ib B)
    (hK : ∀ x, K (algebraMap A _ x) = algebraMap B _ (k x)) :
    K = (AdicCompletion.mapₐ k.toIntAlgHom hk).toRingHom := by
  let ιa := algebraMap A (AdicCompletion Ia A)
  let ιb := algebraMap B (AdicCompletion Ib B)
  let : IsAdicComplete (Ib.map ιb) (AdicCompletion Ib B) :=
    AdicCompletion.isAdicComplete_self _ hfb
  have hmap {L : AdicCompletion Ia A →+* AdicCompletion Ib B}
      (hL : ∀ x, L (ιa x) = ιb (k x)) : Ia.map ιa ≤ (Ib.map ιb).comap L := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact show L (ιa x) ∈ Ib.map ιb from hL x ▸ Ideal.mem_map_of_mem ιb (hk hx)
  have hmapₐ (x : A) :
      (AdicCompletion.mapₐ k.toIntAlgHom hk).toRingHom (ιa x) = ιb (k x) :=
    AdicCompletion.mapₐ_of k.toIntAlgHom hk x
  exact AdicCompletion.ringHom_ext hfa (hmap hK) (hmap hmapₐ) <|
    RingHom.ext fun x => (hK x).trans (hmapₐ x).symm

private theorem divisionFactorInv_baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' : Type*}
    [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w R j) =
      divisionFactorInv G v w R' j := by
  rw [divisionFactorInv, divisionFactorInv, LocalDiscInv.baseChange_algebraMap]
  exact congrArg (algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R'))
    (localDisc_baseChange_fromBase f (G.localDivisionFactor v w j))

private theorem divisionDisc_dual (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (DivisionDisc.baseChange G v w j (dualNumberProj F R))
      (DivisionDisc.baseChange G v w j (dualNumberIncl F R))
      (((toDivisionDisc G v w (DualNumber R) j).comp
        (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) := by
  let Ia := Ideal.span {divisionFactorInv G v w R j}
  let Ib := Ideal.span {divisionFactorInv G v w (DualNumber R) j}
  have hp : Ib ≤ Ia.comap (LocalDiscInv.baseChange F H v w (dualNumberProj F R)).toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact (divisionFactorInv_baseChange G v w j (dualNumberProj F R)).symm ▸ Ideal.mem_span_singleton_self _
  have hi : Ia ≤ Ib.comap (LocalDiscInv.baseChange F H v w (dualNumberIncl F R)).toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact (divisionFactorInv_baseChange G v w j (dualNumberIncl F R)).symm ▸ Ideal.mem_span_singleton_self _
  have hfa : Ia.FG := Submodule.fg_span_singleton _
  have hfb : Ib.FG := Submodule.fg_span_singleton _
  have hP := adicCompletion_map_unique hfb hfa _ hp (DivisionDisc.baseChange G v w j (dualNumberProj F R))
    (DivisionDisc.baseChange_algebraMap G v w j (dualNumberProj F R))
  have hI := adicCompletion_map_unique hfa hfb _ hi (DivisionDisc.baseChange G v w j (dualNumberIncl F R))
    (DivisionDisc.baseChange_algebraMap G v w j (dualNumberIncl F R))
  exact hP.symm ▸ hI.symm ▸ dualRing_completion (Classical.choice (localDiscInv_dual v w R))
    (divisionFactorInv_baseChange G v w j (dualNumberIncl F R)) hp hi

private theorem puncturedDivisionDisc_dual (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (PuncturedDivisionDisc.baseChange G v w j (dualNumberProj F R))
      (PuncturedDivisionDisc.baseChange G v w j (dualNumberIncl F R))
      (((toPuncturedDisc G v w (DualNumber R) j).comp
        (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) := by
  have hf : DivisionDisc.baseChange G v w j (dualNumberIncl F R) (divisionFactorDisc G v w R j) =
      divisionFactorDisc G v w (DualNumber R) j := by
    rw [divisionFactorDisc, divisionFactorDisc, DivisionDisc.baseChange_algebraMap,
      divisionFactorInv_baseChange]
  exact dualRing_away (Classical.choice (divisionDisc_dual G v w j R)) _ _ hf _ _
    (PuncturedDivisionDisc.baseChange_algebraMap G v w j (dualNumberProj F R))
    (PuncturedDivisionDisc.baseChange_algebraMap G v w j (dualNumberIncl F R))

end

section

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem localFamilyDiscMap_param (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (a : R) :
    localFamilyDiscMap F H w R (GlobalDisc.fromParam F H R a) =
      PowerSeries.C (LocalCoeffRing.fromParam F H w R a) := by
  refine (PowerSeries.map_C (LocalCoeffRing.fromBaseTensor F H w R) (1 ⊗ₜ[𝓞 F] a)).trans ?_
  apply congrArg PowerSeries.C
  rw [LocalCoeffRing.fromBaseTensor_tmul, map_one, map_one, one_mul]

private theorem legMap_param (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] {T : Type*} [CommRing T]
    (f : LocalDisc F H w R →+* T) (a : R) (n : ℕ) :
    legMap G s R f n (GlobalDisc.fromParam F H R a) =
      f (PowerSeries.C (LocalCoeffRing.fromParam F H w R a)) := by
  change f (((familyLocalFrobenius G s R) ^ n)
    (localFamilyDiscMap F H w R (GlobalDisc.fromParam F H R a))) = _
  rw [localFamilyDiscMap_param]
  apply congrArg f
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (congrArg (familyLocalFrobenius G s R) ih).trans
      (familyLocalFrobenius_fromParam G s R a)

end

section DualNumberRingCommutation

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.2.3, proof of Proposition IV.2.2.3.1, p. 415. The rings in
(IV.2.1.1.2)–(IV.2.1.1.5) acquire dual numbers on replacing `R` by `R[ε]`, since every
operation commutes with this finite direct sum. -/
theorem familyRings_dualNumber_equiv (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (GlobalDisc.baseChange F H (dualNumberProj F R))
        (GlobalDisc.baseChange F H (dualNumberIncl F R))
        ((GlobalDisc.fromParam F H (DualNumber R)) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (LocalCoeffRing.baseChange F H w (dualNumberProj F R))
        (LocalCoeffRing.baseChange F H w (dualNumberIncl F R))
        ((LocalCoeffRing.fromParam F H w (DualNumber R)) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (LocalDisc.baseChange F H w (dualNumberProj F R))
        (LocalDisc.baseChange F H w (dualNumberIncl F R))
        ((PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R))) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (AdicLocalRing.baseChange G v w (dualNumberProj F R))
        (AdicLocalRing.baseChange G v w (dualNumberIncl F R))
        (((algebraMap (LocalDisc F H w (DualNumber R)) _).comp
          (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (DivisionDisc.baseChange G v w j (dualNumberProj F R))
        (DivisionDisc.baseChange G v w j (dualNumberIncl F R))
        (((toDivisionDisc G v w (DualNumber R) j).comp
          (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (PuncturedDivisionDisc.baseChange G v w j (dualNumberProj F R))
        (PuncturedDivisionDisc.baseChange G v w j (dualNumberIncl F R))
        (((toPuncturedDisc G v w (DualNumber R) j).comp
          (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R))) := by
  exact ⟨globalDisc_dual (F := F) (H := H) R, localCoeffRing_dual (F := F) w R,
    localDisc_dual (F := F) w R, adicLocalRing_dual G v w R,
    divisionDisc_dual G v w j R, puncturedDivisionDisc_dual G v w j R⟩

/-- Paper: Complete IV.2.2.3–IV.2.2.4, pp. 415–416. The fixed-arithmetic-disc rings of
(IV.2.2.4.1) likewise commute with replacing `R` by `R[ε]`. -/
theorem fixedRings_dualNumber_equiv (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsDualNumberEquiv (FixedGlobalDisc.baseChange F H (dualNumberProj F R))
        (FixedGlobalDisc.baseChange F H (dualNumberIncl F R))
        ((Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (FixedDivisionDisc.baseChange G v w (DualNumber R) j (dualNumberProj F R))
        (FixedDivisionDisc.baseChange G v w R j (dualNumberIncl F R))
        ((FixedDivisionDisc.fromParam G v w (DualNumber R) j) (TrivSqZeroExt.inr (1 : R))) ∧
    IsDualNumberEquiv (FixedPuncturedDisc.baseChange G v w (DualNumber R) j (dualNumberProj F R))
        (FixedPuncturedDisc.baseChange G v w R j (dualNumberIncl F R))
        (((algebraMap (FixedDivisionDisc G v w (DualNumber R) j) _).comp
          (FixedDivisionDisc.fromParam G v w (DualNumber R) j)) (TrivSqZeroExt.inr (1 : R))) := by
  have h := fixedDivisionDisc_dual G v w j R
  refine ⟨dualRing_tensor, h, ?_⟩
  exact dualRing_away (Classical.choice h) _ _ (fixedDivisionFactor_dualIncl G v w j R) _ _
    (FixedPuncturedDisc.baseChange_algebraMap G v w (DualNumber R) j (dualNumberProj F R))
    (FixedPuncturedDisc.baseChange_algebraMap G v w R j (dualNumberIncl F R))

/-- Paper: Complete IV.2.2.3, p. 415. Chosen dual-number identifications of a
two-leg diagram commute with both the source and the target leg. -/
structure DualNumberLegs {B Bε I : Type*} [CommRing B] [CommRing Bε]
    {L Lε : I → Type*} [∀ x, CommRing (L x)] [∀ x, CommRing (Lε x)]
    (D : ModuliDiagram B I L) (Dε : ModuliDiagram Bε I Lε)
    {p : Bε →+* B} {i : B →+* Bε} {eps : Bε}
    {pL : ∀ x, Lε x →+* L x} {iL : ∀ x, L x →+* Lε x} {epsL : ∀ x, Lε x}
    (e : DualNumberRingIso p i eps) (eL : ∀ x, DualNumberRingIso (pL x) (iL x) (epsL x)) : Prop where
  i_comm (x : I) (z : DualNumber B) :
    Dε.iMap x (e.equiv z) = (eL x).equiv (TrivSqZeroExt.inl (D.iMap x z.fst) + TrivSqZeroExt.inr (D.iMap x z.snd))
  s_comm (x : I) (z : DualNumber B) :
    Dε.sMap x (e.equiv z) = (eL x).equiv (TrivSqZeroExt.inl (D.sMap x z.fst) + TrivSqZeroExt.inr (D.sMap x z.snd))

/-- Paper: Complete IV.2.2.3–IV.2.2.4, p. 415. The dual-number identifications
for `shtukaDiagram` can be chosen compatibly with the two legs. -/
theorem shtuka_dualNumber_legs (G : IntegralModel c)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    ∃ (e : DualNumberRingIso (GlobalDisc.baseChange F H (dualNumberProj F R))
        (GlobalDisc.baseChange F H (dualNumberIncl F R))
        ((GlobalDisc.fromParam F H (DualNumber R)) (TrivSqZeroExt.inr (1 : R))))
      (eL : ∀ x : PunctureIndex F H,
        DualNumberRingIso (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) (dualNumberProj F R))
          (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) (dualNumberIncl F R))
          (((toPuncturedDisc G x.v x.w (DualNumber R) (x.level + 1)).comp
            (PowerSeries.C.comp (LocalCoeffRing.fromParam F H x.w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R)))),
      DualNumberLegs (shtukaDiagram G R) (shtukaDiagram G (DualNumber R)) e eL := by
  let e := Classical.choice (globalDisc_dual (F := F) (H := H) R)
  let eL := fun x : PunctureIndex F H =>
    Classical.choice (puncturedDivisionDisc_dual G x.v x.w (x.level + 1) R)
  refine ⟨e, eL, ⟨?_, ?_⟩⟩
  · intro x z
    let f := (shtukaDiagram G R).iMap x
    let f' := (shtukaDiagram G (DualNumber R)).iMap x
    have hi := PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G x.v x.w
      (x.level + 1) (dualNumberIncl F R)
    have he := congrArg (toPuncturedDisc G x.v x.w (DualNumber R) (x.level + 1))
      (localFamilyDiscMap_param (F := F) x.w (DualNumber R) (TrivSqZeroExt.inr (1 : R)))
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun hi a).symm) he z).trans ?_
    exact congrArg (eL x).equiv (mapDual f z).inl_fst_add_inr_snd_eq.symm
  · intro x z
    let f := (shtukaDiagram G R).sMap x
    let f' := (shtukaDiagram G (DualNumber R)).sMap x
    let s := canonicalLocalGround g x.liesOver
    have hi : (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) (dualNumberIncl F R)).comp f =
        f'.comp (GlobalDisc.baseChange F H (dualNumberIncl F R)) := by
      simp only [f, f', shtukaDiagram]
      rw [← RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob,
        RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc,
        ← RingHom.comp_assoc]
    have he : f' (GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))) =
        toPuncturedDisc G x.v x.w (DualNumber R) (x.level + 1)
          (PowerSeries.C (LocalCoeffRing.fromParam F H x.w (DualNumber R) (TrivSqZeroExt.inr (1 : R)))) := by
      exact (RingHom.congr_fun (shtukaDiagram_sMap_eq_legMap G (DualNumber R) x) _).trans
        (legMap_param G s (DualNumber R) _ _ 1)
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun hi a).symm) he z).trans ?_
    exact congrArg (eL x).equiv (mapDual f z).inl_fst_add_inr_snd_eq.symm

/-- Paper: Complete IV.2.2.3–IV.2.2.4, p. 415. The dual-number identifications
for `adicShtukaDiagram` can be chosen compatibly with the two legs. -/
theorem adicShtuka_dualNumber_legs (G : IntegralModel c)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    ∃ (e : DualNumberRingIso (GlobalDisc.baseChange F H (dualNumberProj F R))
        (GlobalDisc.baseChange F H (dualNumberIncl F R))
        ((GlobalDisc.fromParam F H (DualNumber R)) (TrivSqZeroExt.inr (1 : R))))
      (eL : ∀ x : PlaceIndex F H,
        DualNumberRingIso (AdicLocalRing.baseChange G x.v x.w (dualNumberProj F R))
          (AdicLocalRing.baseChange G x.v x.w (dualNumberIncl F R))
          (((algebraMap (LocalDisc F H x.w (DualNumber R)) _).comp
            (PowerSeries.C.comp (LocalCoeffRing.fromParam F H x.w (DualNumber R)))) (TrivSqZeroExt.inr (1 : R)))),
      DualNumberLegs (adicShtukaDiagram G R) (adicShtukaDiagram G (DualNumber R)) e eL := by
  let e := Classical.choice (globalDisc_dual (F := F) (H := H) R)
  let eL := fun x : PlaceIndex F H => Classical.choice (adicLocalRing_dual G x.v x.w R)
  refine ⟨e, eL, ⟨?_, ?_⟩⟩
  · intro x z
    let f := (adicShtukaDiagram G R).iMap x
    let f' := (adicShtukaDiagram G (DualNumber R)).iMap x
    let s := canonicalLocalGround g x.liesOver
    have hi := AdicLocalRing.baseChange_comp_legMap G s (dualNumberIncl F R) 0
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun hi a).symm)
      (legMap_param G s (DualNumber R) _ _ 0) z).trans ?_
    exact congrArg (eL x).equiv (mapDual f z).inl_fst_add_inr_snd_eq.symm
  · intro x z
    let f := (adicShtukaDiagram G R).sMap x
    let f' := (adicShtukaDiagram G (DualNumber R)).sMap x
    let s := canonicalLocalGround g x.liesOver
    have hi := AdicLocalRing.baseChange_comp_legMap G s (dualNumberIncl F R) 1
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun hi a).symm)
      (legMap_param G s (DualNumber R) _ _ 1) z).trans ?_
    exact congrArg (eL x).equiv (mapDual f z).inl_fst_add_inr_snd_eq.symm

/-- Paper: Complete IV.2.2.3–IV.2.2.4, p. 415. The dual-number identifications
for `fixedShtukaDiagram` can be chosen compatibly with the two legs. -/
theorem fixedShtuka_dualNumber_legs (G : IntegralModel c)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    ∃ (e : DualNumberRingIso (FixedGlobalDisc.baseChange F H (dualNumberProj F R))
        (FixedGlobalDisc.baseChange F H (dualNumberIncl F R))
        ((Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))) (TrivSqZeroExt.inr (1 : R))))
      (eL : ∀ x : PunctureIndex F H,
        DualNumberRingIso (FixedPuncturedDisc.baseChange G x.v x.w (DualNumber R) (x.level + 1) (dualNumberProj F R))
          (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) (dualNumberIncl F R))
          (((algebraMap (FixedDivisionDisc G x.v x.w (DualNumber R) (x.level + 1)) _).comp
            (FixedDivisionDisc.fromParam G x.v x.w (DualNumber R) (x.level + 1))) (TrivSqZeroExt.inr (1 : R)))),
      DualNumberLegs (fixedShtukaDiagram G R) (fixedShtukaDiagram G (DualNumber R)) e eL := by
  let e := Classical.choice (dualRing_tensor (K := 𝓞 F) (C := PowerSeries (𝓞 H)) (R := R))
  let eL (x : PunctureIndex F H) :=
    Classical.choice (fixedRings_dualNumber_equiv G x.v x.w (x.level + 1) R).2.2
  refine ⟨e, eL, ⟨?_, ?_⟩⟩
  · intro x z
    let f := (fixedShtukaDiagram G R).iMap x
    let f' := (fixedShtukaDiagram G (DualNumber R)).iMap x
    have h := fixedShtukaLegs_generators G (dualNumberIncl F R) x f f'
      (fun s => globalToDivisionDisc G x.v x.w (𝓞 F) (x.level + 1)
        (GlobalDisc.fromBase F H (𝓞 F) s))
      (fun s a => (fixedShtukaLegs_tmul G R x s a).1)
      (fun s a => (fixedShtukaLegs_tmul G (DualNumber R) x s a).1)
    have he := (fixedShtukaLegs_tmul G (DualNumber R) x 1 (TrivSqZeroExt.inr (1 : R))).1
    simp only [map_one, one_mul] at he
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun h a).symm) he z).trans ?_
    apply congrArg (eL x).equiv
    exact (mapDual f z).inl_fst_add_inr_snd_eq.symm
  · intro x z
    let f := (fixedShtukaDiagram G R).sMap x
    let f' := (fixedShtukaDiagram G (DualNumber R)).sMap x
    have h := fixedShtukaLegs_generators G (dualNumberIncl F R) x f f'
      (fun s => divisionDiscFrob G (𝓞 F) (canonicalLocalGround g x.liesOver) x.level
        (globalToDivisionDisc G x.v x.w (𝓞 F) x.level (GlobalDisc.fromBase F H (𝓞 F) s)))
      (fun s a => (fixedShtukaLegs_tmul G R x s a).2)
      (fun s a => (fixedShtukaLegs_tmul G (DualNumber R) x s a).2)
    have he := (fixedShtukaLegs_tmul G (DualNumber R) x 1 (TrivSqZeroExt.inr (1 : R))).2
    simp only [map_one, one_mul] at he
    refine (dualRing_natural e (eL x) f f' (fun a => (RingHom.congr_fun h a).symm) he z).trans ?_
    apply congrArg (eL x).equiv
    exact (mapDual f z).inl_fst_add_inr_snd_eq.symm

end DualNumberRingCommutation

/-! ### The deformation complex (IV.2.2.3.1) (`sht:deformations`) -/

section DeformationComplex

variable {base : Type*} [CommRing base] {Idx : Type*} {target : Idx → Type*}
variable [∀ x, CommRing (target x)]

private theorem pullbackModule_map_zero {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : R →+* S) :
    PullbackModule.map f (0 : M →ₗ[R] N) = 0 := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [PullbackModule.map_tmul, LinearMap.zero_apply, LinearMap.zero_apply]
  exact TensorProduct.tmul_zero _ _

private theorem pullbackModule_map_add {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : R →+* S)
    (φ ψ : M →ₗ[R] N) :
    PullbackModule.map f (φ + ψ) = PullbackModule.map f φ + PullbackModule.map f ψ := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [PullbackModule.map_tmul, LinearMap.add_apply, LinearMap.add_apply,
    PullbackModule.map_tmul, PullbackModule.map_tmul, PullbackModule.tmul_add]

private def deformationDiffAt {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] (iMap sMap : R →+* S)
    (α : PullbackModule sMap M ≃ₗ[S] PullbackModule iMap M) :
    Module.End R M →+ Module.End S (PullbackModule iMap M) where
  toFun u :=
    PullbackModule.map iMap u -
      α.toLinearMap.comp ((PullbackModule.map sMap u).comp α.symm.toLinearMap)
  map_zero' := by
    rw [pullbackModule_map_zero, pullbackModule_map_zero, LinearMap.zero_comp, LinearMap.comp_zero,
      sub_zero]
  map_add' u v := by
    rw [pullbackModule_map_add, pullbackModule_map_add, LinearMap.add_comp, LinearMap.comp_add,
      sub_add_sub_comm]

/-- Paper: Complete IV.2.2.3, (IV.2.2.3.1) (`sht:deformations`), p. 415. The differential of the
two-term deformation complex at an object `X = (M, α)` of `D.toGroupoid r`:
`End_{base}(M) → ∏_x End_{target x}(M_x^{(0)}), u ↦ (i_x(u) - α_x s_x(u) α_x^{-1})_x`. -/
@[expose] def ModuliDiagram.deformationDiff (D : ModuliDiagram base Idx target) {r : ℕ}
    (X : D.toGroupoid r) :
    Module.End base X.obj.carrier →+
      (∀ x : Idx, Module.End (target x) (PullbackModule (D.iMap x) X.obj.carrier)) where
  toFun u x :=
    let α : PullbackModule (D.sMap x) X.obj.carrier ≃ₗ[target x]
        PullbackModule (D.iMap x) X.obj.carrier := X.iso.eval x
    PullbackModule.map (D.iMap x) u -
      α.toLinearMap.comp ((PullbackModule.map (D.sMap x) u).comp α.symm.toLinearMap)
  map_zero' := by
    funext x
    exact (deformationDiffAt (D.iMap x) (D.sMap x) (X.iso.eval x)).map_zero
  map_add' u v := by
    funext x
    exact (deformationDiffAt (D.iMap x) (D.sMap x) (X.iso.eval x)).map_add u v

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415. Degree-zero
cohomology `H^0 = ker(deformationDiff)` of the complex (IV.2.2.3.1). -/
@[expose] def ModuliDiagram.DeformationH0 (D : ModuliDiagram base Idx target) {r : ℕ}
    (X : D.toGroupoid r) : AddSubgroup (Module.End base X.obj.carrier) :=
  (D.deformationDiff X).ker

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415. Degree-one
cohomology `H^1 = coker(deformationDiff)` of the complex (IV.2.2.3.1). -/
@[expose] def ModuliDiagram.DeformationH1 (D : ModuliDiagram base Idx target) {r : ℕ}
    (X : D.toGroupoid r) : Type _ :=
  (∀ x : Idx, Module.End (target x) (PullbackModule (D.iMap x) X.obj.carrier)) ⧸
    (D.deformationDiff X).range

instance instAddCommGroupDeformationH1 (D : ModuliDiagram base Idx target) {r : ℕ}
    (X : D.toGroupoid r) : AddCommGroup (D.DeformationH1 X) :=
  inferInstanceAs (AddCommGroup
    ((∀ x : Idx, Module.End (target x) (PullbackModule (D.iMap x) X.obj.carrier)) ⧸
      (D.deformationDiff X).range))

end DeformationComplex

/-! ### First-order lifts and infinitesimal automorphisms (Proposition IV.2.2.3.1) -/

section LiftsAndInfAut

variable {𝒞_Rε 𝒞_R : Type*} [Groupoid 𝒞_Rε] [Groupoid 𝒞_R]

/-- Paper: Complete IV.2.2.3, p. 415. A first-order lift of an object `X` over `R` to `R[ε]`
together with an identification `reductionIso` of its reduction with `X`. -/
structure FirstOrderLift (red : 𝒞_Rε ⥤ 𝒞_R) (X : 𝒞_R) where
  lift : 𝒞_Rε
  reductionIso : red.obj lift ⟶ X

/-- Paper: Complete IV.2.2.3, p. 415. An isomorphism of first-order lifts compatible with the
given identifications of their reductions with `X`. -/
structure FirstOrderLiftEquiv {red : 𝒞_Rε ⥤ 𝒞_R} {X : 𝒞_R}
    (L₁ L₂ : FirstOrderLift red X) where
  hom : L₁.lift ⟶ L₂.lift
  comm : red.map hom ≫ L₂.reductionIso = L₁.reductionIso

/-- Equivalence relation on first-order lifts given by existence of a compatible isomorphism. -/
def FirstOrderLift.setoid (red : 𝒞_Rε ⥤ 𝒞_R) (X : 𝒞_R) : Setoid (FirstOrderLift red X) where
  r L₁ L₂ := Nonempty (FirstOrderLiftEquiv L₁ L₂)
  iseqv :=
    { refl := fun L => ⟨⟨𝟙 L.lift, by rw [red.map_id, Category.id_comp]⟩⟩
      symm := fun {L₁ L₂} ⟨e⟩ =>
        ⟨⟨Groupoid.inv e.hom, by
          have h1 : red.map (Groupoid.inv e.hom) ≫ red.map e.hom = 𝟙 (red.obj L₂.lift) := by
            rw [← red.map_comp, Groupoid.inv_comp, red.map_id]
          calc red.map (Groupoid.inv e.hom) ≫ L₁.reductionIso
              = red.map (Groupoid.inv e.hom) ≫ (red.map e.hom ≫ L₂.reductionIso) := by rw [e.comm]
            _ = (red.map (Groupoid.inv e.hom) ≫ red.map e.hom) ≫ L₂.reductionIso := by
                rw [Category.assoc]
            _ = L₂.reductionIso := by rw [h1, Category.id_comp]⟩⟩
      trans := fun {L₁ L₂ L₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨⟨e₁.hom ≫ e₂.hom, by
          rw [red.map_comp, Category.assoc, e₂.comm, e₁.comm]⟩⟩ }

/-- Characterizing equivalence for `FirstOrderLift.setoid`. -/
theorem FirstOrderLift.setoid_iff {red : 𝒞_Rε ⥤ 𝒞_R} {X : 𝒞_R}
    (L₁ L₂ : FirstOrderLift red X) :
    (FirstOrderLift.setoid red X).r L₁ L₂ ↔ Nonempty (FirstOrderLiftEquiv L₁ L₂) := by
  rfl

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415. The set of isomorphism classes of
first-order lifts of `X` with identified reduction. -/
@[expose] def FirstOrderLiftClasses (red : 𝒞_Rε ⥤ 𝒞_R) (X : 𝒞_R) : Type _ :=
  Quotient (FirstOrderLift.setoid red X)

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415. The group of automorphisms of a
lift `triv` over `R[ε]` whose reduction along `red : 𝒞_Rε ⥤ 𝒞_R` is the identity. -/
structure InfinitesimalAut (red : 𝒞_Rε ⥤ 𝒞_R) (triv : 𝒞_Rε) where
  hom : triv ⟶ triv
  red_eq_id : red.map hom = 𝟙 (red.obj triv)

@[ext] theorem InfinitesimalAut.ext {red : 𝒞_Rε ⥤ 𝒞_R} {triv : 𝒞_Rε}
    {φ ψ : InfinitesimalAut red triv} (h : φ.hom = ψ.hom) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

instance instGroupInfinitesimalAut (red : 𝒞_Rε ⥤ 𝒞_R) (triv : 𝒞_Rε) :
    Group (InfinitesimalAut red triv) where
  one := ⟨𝟙 triv, red.map_id triv⟩
  mul φ ψ := ⟨φ.hom ≫ ψ.hom, by rw [red.map_comp, φ.red_eq_id, ψ.red_eq_id, Category.id_comp]⟩
  inv φ := ⟨Groupoid.inv φ.hom, by
    have h1 : red.map (Groupoid.inv φ.hom) ≫ red.map φ.hom = 𝟙 (red.obj triv) := by
      rw [← red.map_comp, Groupoid.inv_comp, red.map_id]
    rwa [φ.red_eq_id, Category.comp_id] at h1⟩
  mul_assoc _ _ _ := by apply InfinitesimalAut.ext; exact Category.assoc _ _ _
  one_mul _ := by apply InfinitesimalAut.ext; exact Category.id_comp _
  mul_one _ := by apply InfinitesimalAut.ext; exact Category.comp_id _
  inv_mul_cancel φ := by apply InfinitesimalAut.ext; exact Groupoid.inv_comp φ.hom

end LiftsAndInfAut

section PerturbationDefs

variable {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂] {ι : Type*}
variable {T₁ T₂ : ι → Type*} [∀ x, CommRing (T₁ x)] [∀ x, CommRing (T₂ x)]
variable {D₁ : ModuliDiagram B₁ ι T₁} {D₂ : ModuliDiagram B₂ ι T₂}

/-- Paper: Complete IV.2.2.3, (IV.2.2.3.1), p. 415. Scalar extension of an endomorphism of `i₁^* M` to `i₂^* (f₀^* M)`. -/
@[expose] def pushforwardEnd {B₁ B₂ T₁ T₂ : Type*} [CommRing B₁] [CommRing B₂] [CommRing T₁]
    [CommRing T₂] (f₀ : B₁ →+* B₂) (fₓ : T₁ →+* T₂) {i₁ : B₁ →+* T₁} {i₂ : B₂ →+* T₂}
    (hi : fₓ.comp i₁ = i₂.comp f₀) {M : Type*} [AddCommGroup M] [Module B₁ M]
    (b : Module.End T₁ (PullbackModule i₁ M)) :
    Module.End T₂ (PullbackModule i₂ (PullbackModule f₀ M)) :=
  let E := ((PullbackModule.compEquiv f₀ i₂ M).trans (PullbackModule.congr hi.symm M)).trans
    (PullbackModule.compEquiv i₁ fₓ M).symm
  E.symm.toLinearMap.comp ((PullbackModule.map fₓ b).comp E.toLinearMap)

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415.
`L` is, through `θ`, the scalar extension of `X` with comparisons `(1 + ε b_x) α_x`. -/
@[expose] def ModuliDiagram.IsPerturbation (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀) {r : ℕ} (eps : B₂)
    (X : D₁.toGroupoid r) (L : D₂.toGroupoid r)
    (θ : L.obj.carrier ≃ₗ[B₂] PullbackModule f₀ X.obj.carrier)
    (b : ∀ x, Module.End (T₁ x) (PullbackModule (D₁.iMap x) X.obj.carrier)) : Prop :=
  ∀ x,
    let αL : PullbackModule (D₂.sMap x) L.obj.carrier ≃ₗ[T₂ x]
      PullbackModule (D₂.iMap x) L.obj.carrier := L.iso.eval x
    let αX : PullbackModule (D₁.sMap x) X.obj.carrier ≃ₗ[T₁ x]
      PullbackModule (D₁.iMap x) X.obj.carrier := X.iso.eval x
    (PullbackModule.map (D₂.iMap x) θ.toLinearMap).comp αL.toLinearMap =
      (LinearMap.id + D₂.iMap x eps • pushforwardEnd f₀ (fₓ x) (hi x) (b x)).comp
        ((pushforwardComp f₀ (fₓ x) (hi x) (hs x) αX).toLinearMap.comp
          (PullbackModule.map (D₂.sMap x) θ.toLinearMap))

end PerturbationDefs

/-! ### Proposition IV.2.2.3.1 (`sht:tangent`) for `Sht`, `Sht^{ad}`, and `Sht^{fix}` -/

section
variable {A B N : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module B N]
variable {p : B →+* A} {i : A →+* B} {e : B}

private theorem dual_mul_equiv (d : DualNumberRingIso p i e) (z : DualNumber A) :
    e * d.equiv z = d.equiv (TrivSqZeroExt.inr z.fst) := by
  refine (congrArg (· * d.equiv z) d.epsilon_apply.symm).trans ((map_mul d.equiv _ _).symm.trans ?_)
  apply congrArg d.equiv
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
      smul_eq_mul, op_smul_eq_mul, zero_mul, one_mul, zero_add]

private theorem dual_mul_range (d : DualNumberRingIso p i e) (x : B) :
    p x = 0 ↔ ∃ t, e * t = x := by
  obtain ⟨z, rfl⟩ := d.equiv.surjective x
  rw [d.proj_apply]
  constructor
  · intro hz
    refine ⟨d.equiv (TrivSqZeroExt.inl z.snd), ?_⟩
    rw [dual_mul_equiv, TrivSqZeroExt.fst_inl]
    apply congrArg d.equiv
    exact TrivSqZeroExt.ext hz.symm rfl
  · rintro ⟨t, ht⟩
    obtain ⟨w, rfl⟩ := d.equiv.surjective t
    have hw := d.equiv.injective ((dual_mul_equiv d w).symm.trans ht)
    exact (congrArg TrivSqZeroExt.fst hw).symm

private theorem dual_mul_ker (d : DualNumberRingIso p i e) (x : B) :
    e * x = 0 ↔ p x = 0 := by
  obtain ⟨z, rfl⟩ := d.equiv.surjective x
  rw [d.proj_apply, dual_mul_equiv]
  constructor
  · intro h
    have hz : TrivSqZeroExt.inr z.fst = (0 : DualNumber A) :=
      d.equiv.injective (h.trans (map_zero d.equiv).symm)
    exact congrArg TrivSqZeroExt.snd hz
  · intro h
    rw [h, TrivSqZeroExt.inr_zero, map_zero]

private theorem tensor_mulLeft {B N : Type*} [CommRing B] [AddCommGroup N] [Module B N]
    (b : B) (t : B ⊗[B] N) :
    TensorProduct.lid B N ((LinearMap.mulLeft B b).rTensor N t) =
      b • TensorProduct.lid B N t := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
      TensorProduct.lid_tmul, mul_smul]
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu, smul_add]

private theorem dual_module_red_exact [Module.Flat B N] (d : DualNumberRingIso p i e) (n : N) :
    PullbackModule.toBase p N n = 0 ↔ ∃ m : N, e • m = n := by
  let q : B →ₗ[B] ScalarTarget p := Algebra.linearMap B (ScalarTarget p)
  have hq (b : B) : q b = (ScalarTarget.ringEquiv p).symm (p b) := rfl
  have H : Function.Exact (LinearMap.mulLeft B e) q := fun x => dual_mul_range d x
  have h := Module.Flat.rTensor_exact N H ((TensorProduct.lid B N).symm n)
  have ht : q.rTensor N ((TensorProduct.lid B N).symm n) = PullbackModule.toBase p N n := by
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, hq, map_one,
      PullbackModule.toBase_apply]
    rfl
  refine ⟨fun hz => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨t, ht'⟩ := (h.mp (ht.trans hz))
    have hr := congrArg (TensorProduct.lid B N) ht'
    rw [tensor_mulLeft, LinearEquiv.apply_symm_apply] at hr
    exact ⟨_, hr⟩
  · rw [← ht]
    refine h.mpr ⟨(TensorProduct.lid B N).symm m, (TensorProduct.lid B N).injective ?_⟩
    rw [tensor_mulLeft, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hm]

private theorem dual_module_mul_exact [Module.Flat B N] (d : DualNumberRingIso p i e) (n : N) :
    e • n = 0 ↔ ∃ m : N, e • m = n := by
  have H : Function.Exact (LinearMap.mulLeft B e) (LinearMap.mulLeft B e) :=
    fun x => (dual_mul_ker d x).trans (dual_mul_range d x)
  have h := Module.Flat.rTensor_exact N H ((TensorProduct.lid B N).symm n)
  have ht :
      TensorProduct.lid B N ((LinearMap.mulLeft B e).rTensor N ((TensorProduct.lid B N).symm n)) =
        e • n := (tensor_mulLeft e _).trans (congrArg (e • ·) (LinearEquiv.apply_symm_apply _ _))
  refine ⟨fun hz => ?_, fun ⟨m, hm⟩ => ?_⟩
  · have hz' := (TensorProduct.lid B N).injective (ht.trans (hz.trans (map_zero _).symm))
    obtain ⟨t, ht'⟩ := h.mp hz'
    have hr := congrArg (TensorProduct.lid B N) ht'
    rw [tensor_mulLeft, LinearEquiv.apply_symm_apply] at hr
    exact ⟨_, hr⟩
  · have hz' := h.mpr ⟨(TensorProduct.lid B N).symm m, (TensorProduct.lid B N).injective (by
      rw [tensor_mulLeft, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hm])⟩
    rw [← ht, hz', map_zero]

private theorem pullback_toBase_surjective (hp : Function.Surjective p) :
    Function.Surjective (PullbackModule.toBase p N) := by
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul a m =>
    obtain ⟨b, rfl⟩ := hp a
    exact ⟨b • m, by rw [PullbackModule.toBase_apply, PullbackModule.tmul_smul, one_mul]⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, by rw [map_add, hm, hn]⟩

end

section

variable {A B M N : Type*} [CommRing A] [CommRing B]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable {p : B →+* A} {i : A →+* B} {e : B}
variable (d : DualNumberRingIso p i e) (α : PullbackModule p N ≃ₗ[A] M)

include d in
private theorem dualRing_mul_section (b : B) : i (p b) * e = b * e := by
  obtain ⟨z, rfl⟩ := d.equiv.surjective b
  rw [d.proj_apply, ← d.incl_apply, mul_comm (d.equiv (TrivSqZeroExt.inl z.fst)),
    mul_comm (d.equiv z), dual_mul_equiv, dual_mul_equiv, TrivSqZeroExt.fst_inl]

include d in
private theorem dualRing_proj_surj : Function.Surjective p :=
  fun a => ⟨d.equiv (TrivSqZeroExt.inl a), d.proj_apply _⟩

private def moduleRed : N →ₛₗ[p] M :=
  α.toLinearMap.comp (PullbackModule.toBase p N)

private theorem moduleRed_apply (n : N) : moduleRed α n = α (PullbackModule.tmul p 1 n) :=
  congrArg α (PullbackModule.toBase_apply p n)

private def epsSemi (d : DualNumberRingIso p i e) : N →ₛₗ[i.comp p] N where
  toFun n := e • n
  map_add' := smul_add e
  map_smul' b n := by
    rw [RingHom.comp_apply, ← mul_smul, mul_comm e, ← mul_smul, dualRing_mul_section d b]

private def epsLift : M →ₛₗ[i] N :=
  (PullbackModule.liftSemi p i (epsSemi d)).comp α.symm.toLinearMap

private theorem epsLift_red (n : N) : epsLift d α (moduleRed α n) = e • n := by
  rw [moduleRed_apply]
  show PullbackModule.liftSemi p i (epsSemi d) (α.symm (α (PullbackModule.tmul p 1 n))) = _
  rw [α.symm_apply_apply, PullbackModule.liftSemi_tmul, map_one, one_smul]
  rfl

include d in
private theorem moduleRed_surj : Function.Surjective (moduleRed α) :=
  α.surjective.comp (pullback_toBase_surjective (N := N) (dualRing_proj_surj d))

include d in
private theorem moduleRed_exact [Module.Flat B N] (n : N) :
    moduleRed α n = 0 ↔ ∃ m : N, e • m = n := by
  rw [moduleRed_apply, ← map_zero α, α.injective.eq_iff]
  simpa only [PullbackModule.toBase_apply] using dual_module_red_exact d n

private theorem epsLift_injective [Module.Flat B N] : Function.Injective (epsLift d α) := by
  intro a b h
  have hz : epsLift d α (a - b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨n, hn⟩ := moduleRed_surj d α (a - b)
  rw [← hn, epsLift_red] at hz
  exact sub_eq_zero.mp (hn.symm.trans
    ((moduleRed_exact d α n).mpr ((dual_module_mul_exact d n).mp hz)))

private theorem mul_epsLift (b : B) (m : M) : b • epsLift d α m = epsLift d α (p b • m) := by
  obtain ⟨n, rfl⟩ := moduleRed_surj d α m
  rw [← (moduleRed α).map_smulₛₗ, epsLift_red, epsLift_red, smul_comm]

private def liftEnd (u : Module.End A M) : Module.End B N where
  toFun n := epsLift d α (u (moduleRed α n))
  map_add' n m := by rw [map_add, map_add, map_add]
  map_smul' b n := by
    change epsLift d α (u (moduleRed α (b • n))) = b • epsLift d α (u (moduleRed α n))
    rw [(moduleRed α).map_smulₛₗ, map_smul, mul_epsLift]

private theorem liftEnd_apply (u : Module.End A M) (n : N) :
    liftEnd d α u n = epsLift d α (u (moduleRed α n)) := rfl

private theorem liftEnd_red [Module.Flat B N] (u : Module.End A M) (n : N) :
    moduleRed α (liftEnd d α u n) = 0 := by
  obtain ⟨m, hm⟩ := moduleRed_surj d α (u (moduleRed α n))
  exact (moduleRed_exact d α _).mpr ⟨m, (epsLift_red d α m).symm.trans
    (congrArg (epsLift d α) hm)⟩

private theorem liftEnd_injective [Module.Flat B N] : Function.Injective (liftEnd d α) := by
  intro u v h
  apply LinearMap.ext
  intro m
  obtain ⟨n, rfl⟩ := moduleRed_surj d α m
  exact epsLift_injective d α (LinearMap.congr_fun h n)

private theorem exists_liftEnd [Module.Flat B N] (v : Module.End B N)
    (hv : ∀ n, moduleRed α (v n) = 0) : ∃ u, liftEnd d α u = v := by
  let f (n : N) := Function.invFun (epsLift d α) (v n)
  have hf (n : N) : epsLift d α (f n) = v n := by
    apply Function.invFun_eq
    obtain ⟨m, hm⟩ := (moduleRed_exact d α _).mp (hv n)
    exact ⟨moduleRed α m, (epsLift_red d α m).trans hm⟩
  have hadd (n m : N) : f (n + m) = f n + f m := by
    apply epsLift_injective d α
    rw [hf, map_add v, map_add (epsLift d α), hf, hf]
  have hsmul (b : B) (m : N) : f (b • m) = p b • f m := by
    apply epsLift_injective d α
    rw [hf, ← mul_epsLift, hf, map_smul]
  let f' : N →ₛₗ[(RingHom.id A).comp p] M := ⟨⟨f, hadd⟩, hsmul⟩
  refine ⟨(PullbackModule.liftSemi p (RingHom.id A) f').comp α.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro n
  rw [liftEnd_apply]
  suffices (PullbackModule.liftSemi p (RingHom.id A) f') (α.symm (moduleRed α n)) = f n by
    exact (congrArg (epsLift d α) this).trans (hf n)
  rw [moduleRed_apply, α.symm_apply_apply, PullbackModule.liftSemi_tmul, map_one, one_smul]
  rfl

private def squareZeroAut [Module.Flat B N] (u : Module.End A M) : N ≃ₗ[B] N where
  toLinearMap := LinearMap.id + liftEnd d α u
  invFun n := n - liftEnd d α u n
  left_inv n := by
    change n + liftEnd d α u n - liftEnd d α u (n + liftEnd d α u n) = n
    rw [map_add, liftEnd_apply d α u (liftEnd d α u n), liftEnd_red, map_zero, map_zero,
      add_zero, add_sub_cancel_right]
  right_inv n := by
    change n - liftEnd d α u n + liftEnd d α u (n - liftEnd d α u n) = n
    rw [map_sub, liftEnd_apply d α u (liftEnd d α u n), liftEnd_red, map_zero, map_zero,
      sub_zero, sub_add_cancel]

end

section

variable {A B C D M N : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable {p : B →+* A} {p' : D →+* C} {i : A →+* B} {i' : C →+* D} {e : B} {e' : D}
variable {f : A →+* C} {g : B →+* D}

private def reduceLeg (h : p'.comp g = f.comp p) :
    PullbackModule p' (PullbackModule g N) ≃ₗ[C] PullbackModule f (PullbackModule p N) :=
  ((PullbackModule.compEquiv g p' N).trans (PullbackModule.congr h N)).trans
    (PullbackModule.compEquiv p f N).symm

private def legReduction (h : p'.comp g = f.comp p) (α : PullbackModule p N ≃ₗ[A] M) :
    PullbackModule p' (PullbackModule g N) ≃ₗ[C] PullbackModule f M :=
  (reduceLeg h).trans (PullbackModule.mapEquiv f α)

private theorem legReduction_tmul (h : p'.comp g = f.comp p) (α : PullbackModule p N ≃ₗ[A] M)
    (a : D) (n : N) :
    moduleRed (legReduction h α) (PullbackModule.tmul g a n) =
      PullbackModule.tmul f (p' a) (moduleRed α n) := by
  rw [moduleRed_apply]
  simp only [legReduction, reduceLeg, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    one_mul, moduleRed_apply]

private theorem map_liftEnd (d : DualNumberRingIso p i e) (d' : DualNumberRingIso p' i' e')
    (h : p'.comp g = f.comp p) (he : g e = e') (α : PullbackModule p N ≃ₗ[A] M)
    (u : Module.End A M) :
    PullbackModule.map g (liftEnd d α u) =
      liftEnd d' (legReduction h α) (PullbackModule.map f u) := by
  apply PullbackModule.semilinear_ext
  intro n
  rw [PullbackModule.map_tmul, liftEnd_apply, liftEnd_apply, legReduction_tmul,
    PullbackModule.map_tmul, map_one]
  obtain ⟨m, hm⟩ := moduleRed_surj d α (u (moduleRed α n))
  rw [← hm, epsLift_red, PullbackModule.tmul_smul, one_mul, he]
  have hred := legReduction_tmul h α 1 m
  rw [map_one] at hred
  rw [← hred, epsLift_red, PullbackModule.smul_tmul, mul_one]

end

section

variable {A B M₁ M₂ N₁ N₂ : Type*} [CommRing A] [CommRing B] {p : B →+* A}
variable {i : A →+* B} {e : B}
variable [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
variable [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
variable (α₁ : PullbackModule p N₁ ≃ₗ[A] M₁) (α₂ : PullbackModule p N₂ ≃ₗ[A] M₂)
variable (s : N₁ ≃ₗ[B] N₂) (t : M₁ ≃ₗ[A] M₂)

private theorem epsLift_natural (d : DualNumberRingIso p i e)
    (H : ∀ n, moduleRed α₂ (s n) = t (moduleRed α₁ n)) (a : M₁) :
    s (epsLift d α₁ a) = epsLift d α₂ (t a) := by
  obtain ⟨n, rfl⟩ := moduleRed_surj d α₁ a
  rw [← H, epsLift_red, epsLift_red, map_smul]

private theorem liftEnd_comm_iff [Module.Flat B N₂] (d : DualNumberRingIso p i e)
    (H : ∀ n, moduleRed α₂ (s n) = t (moduleRed α₁ n))
    (u : Module.End A M₁) (v : Module.End A M₂) :
    (∀ n, s (liftEnd d α₁ u n) = liftEnd d α₂ v (s n)) ↔ ∀ m, t (u m) = v (t m) := by
  have eq (n : N₁) :
      s (liftEnd d α₁ u n) = liftEnd d α₂ v (s n) ↔
        t (u (moduleRed α₁ n)) = v (t (moduleRed α₁ n)) := by
    simp only [liftEnd_apply, epsLift_natural α₁ α₂ s t d H, H, (epsLift_injective d α₂).eq_iff]
  exact ⟨fun h m => by
    obtain ⟨n, rfl⟩ := moduleRed_surj d α₁ m
    exact (eq n).mp (h n), fun h n => (eq n).mpr (h _)⟩

end

section
variable {A B C D N : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [AddCommGroup N] [Module B N]
variable {p : B →+* A} {q : D →+* C} {sB iB : B →+* D} {sA iA : A →+* C}

private theorem pushforward_reduceLeg
    (hi : q.comp iB = iA.comp p) (hs : q.comp sB = sA.comp p)
    (s : PullbackModule sB N ≃ₗ[D] PullbackModule iB N) (n : PullbackModule sB N) :
    pushforwardComp p q hi hs s (reduceLeg hs (PullbackModule.tmul q 1 n)) =
      reduceLeg hi (PullbackModule.tmul q 1 (s n)) := by
  have hcongr := (PullbackModule.congr_symm hs N).symm
  simp only [pushforwardComp, reduceLeg, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    hcongr, LinearEquiv.symm_apply_apply, PullbackModule.mapEquiv_tmul]

end

section

variable {A B I : Type*} [CommRing A] [CommRing B]
variable {C D : I → Type*} [∀ x, CommRing (C x)] [∀ x, CommRing (D x)]
variable {DA : ModuliDiagram A I C} {DB : ModuliDiagram B I D}
variable {p : B →+* A} {q : ∀ x, D x →+* C x}
variable {hi : ∀ x, (q x).comp (DB.iMap x) = (DA.iMap x).comp p}
variable {hs : ∀ x, (q x).comp (DB.sMap x) = (DA.sMap x).comp p}
variable {r : ℕ} {X : DA.toGroupoid r}

private def comparisonAt {A I : Type*} [CommRing A] {C : I → Type*} [∀ x, CommRing (C x)]
    {D : ModuliDiagram A I C} {r : ℕ} (X : D.toGroupoid r) (x : I) :
    PullbackModule (D.sMap x) X.obj.carrier ≃ₗ[C x] PullbackModule (D.iMap x) X.obj.carrier :=
  X.iso.eval x

private theorem lift_reduction_comm (L : FirstOrderLift (ModuliDiagram.pushforward p q hi hs r) X)
    (x : I) (n : PullbackModule (DB.sMap x) L.lift.obj.carrier) :
    let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
    moduleRed (legReduction (hi x) α) (comparisonAt L.lift x n) =
      comparisonAt X x (moduleRed (legReduction (hs x) α) n) := by
  let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
  have h : (PullbackModule.mapEquiv (DA.sMap x) α).trans (comparisonAt X x) =
      (pushforwardComp p (q x) (hi x) (hs x) (comparisonAt L.lift x)).trans
        (PullbackModule.mapEquiv (DA.iMap x) α) := congrArg (fun h : PiGroupoid.Hom _ _ => h.eval x) L.reductionIso.comm
  have hm := LinearEquiv.congr_fun h (reduceLeg (hs x) (PullbackModule.tmul (q x) 1 n))
  simp only [moduleRed_apply, legReduction, LinearEquiv.trans_apply]
  refine Eq.trans ?_ hm.symm
  change PullbackModule.mapEquiv (DA.iMap x) α
        (reduceLeg (hi x) (PullbackModule.tmul (q x) 1 (comparisonAt L.lift x n))) =
      PullbackModule.mapEquiv (DA.iMap x) α
        (pushforwardComp p (q x) (hi x) (hs x) (comparisonAt L.lift x)
          (reduceLeg (hs x) (PullbackModule.tmul (q x) 1 n)))
  rw [pushforward_reduceLeg]

private theorem deformationH0_iff (u : Module.End A X.obj.carrier) :
    u ∈ DA.DeformationH0 X ↔
      ∀ (x : I) (m : PullbackModule (DA.sMap x) X.obj.carrier),
        comparisonAt X x (PullbackModule.map (DA.sMap x) u m) =
          PullbackModule.map (DA.iMap x) u (comparisonAt X x m) := by
  change DA.deformationDiff X u = 0 ↔ _
  constructor
  · intro h x m
    have hx := congrFun h x
    have heq : PullbackModule.map (DA.iMap x) u =
        (comparisonAt X x).toLinearMap.comp ((PullbackModule.map (DA.sMap x) u).comp
          (comparisonAt X x).symm.toLinearMap) := sub_eq_zero.mp hx
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      using (LinearMap.congr_fun heq (comparisonAt X x m)).symm
  · intro h
    funext x
    apply sub_eq_zero.mpr
    apply LinearMap.ext
    intro m
    change PullbackModule.map (DA.iMap x) u m =
      comparisonAt X x (PullbackModule.map (DA.sMap x) u ((comparisonAt X x).symm m))
    simpa only [LinearEquiv.apply_symm_apply]
      using (h x ((comparisonAt X x).symm m)).symm

end

section

variable {A B I : Type*} [CommRing A] [CommRing B]
variable {C D : I → Type*} [∀ x, CommRing (C x)] [∀ x, CommRing (D x)]
variable {DA : ModuliDiagram A I C} {DB : ModuliDiagram B I D}
variable {p : B →+* A} {q : ∀ x, D x →+* C x}
variable {hi : ∀ x, (q x).comp (DB.iMap x) = (DA.iMap x).comp p}
variable {hs : ∀ x, (q x).comp (DB.sMap x) = (DA.sMap x).comp p}
variable {r : ℕ} {X : DA.toGroupoid r}
variable {i : A →+* B} {j : ∀ x, C x →+* D x} {e : B} {εL : ∀ x, D x}

private theorem infinitesimal_comm_iff
    (L : FirstOrderLift (ModuliDiagram.pushforward p q hi hs r) X)
    (d : DualNumberRingIso p i e) (dL : ∀ x, DualNumberRingIso (q x) (j x) (εL x))
    (heI : ∀ x, DB.iMap x e = εL x) (heS : ∀ x, DB.sMap x e = εL x)
    (u : Module.End A X.obj.carrier) :
    let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
    let f : L.lift.obj ⟶ L.lift.obj := squareZeroAut d α u
    (DB.sFunctor r).map f ≫ L.lift.iso = L.lift.iso ≫ (DB.iFunctor r).map f ↔
      u ∈ DA.DeformationH0 X := by
  let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
  let f : L.lift.obj ⟶ L.lift.obj := squareZeroAut d α u
  have hx (x : I) :
      let a := comparisonAt L.lift x
      ∀ n, a (PullbackModule.mapEquiv (DB.sMap x) (squareZeroAut d α u) n) =
          PullbackModule.mapEquiv (DB.iMap x) (squareZeroAut d α u) (a n) ↔
        a (liftEnd (dL x) (legReduction (hs x) α) (PullbackModule.map (DA.sMap x) u) n) =
          liftEnd (dL x) (legReduction (hi x) α) (PullbackModule.map (DA.iMap x) u) (a n) := by
    dsimp only
    intro n
    rw [← map_liftEnd d (dL x) (hs x) (heS x), ← map_liftEnd d (dL x) (hi x) (heI x)]
    have happ (k : B →+* D x) (z : PullbackModule k L.lift.obj.carrier) :
        PullbackModule.mapEquiv k (squareZeroAut d α u) z =
          PullbackModule.map k (LinearMap.id + liftEnd d α u) z :=
      LinearMap.congr_fun (PullbackModule.mapEquiv_toLinearMap k (squareZeroAut d α u)) z
    rw [happ (DB.sMap x) n, happ (DB.iMap x) (comparisonAt L.lift x n)]
    change comparisonAt L.lift x (PullbackModule.map (DB.sMap x) (LinearMap.id + liftEnd d α u) n) =
        PullbackModule.map (DB.iMap x) (LinearMap.id + liftEnd d α u) (comparisonAt L.lift x n) ↔ _
    rw [pullbackModule_map_add, pullbackModule_map_add, PullbackModule.map_id, PullbackModule.map_id,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.id_apply, map_add]
    exact add_right_inj (comparisonAt L.lift x n)
  have hpoint (x : I) :
      (∀ n, comparisonAt L.lift x (PullbackModule.mapEquiv (DB.sMap x) (squareZeroAut d α u) n) =
        PullbackModule.mapEquiv (DB.iMap x) (squareZeroAut d α u) (comparisonAt L.lift x n)) ↔
      ∀ m, comparisonAt X x (PullbackModule.map (DA.sMap x) u m) =
        PullbackModule.map (DA.iMap x) u (comparisonAt X x m) := by
    let : Module.Projective (D x) (PullbackModule (DB.iMap x) L.lift.obj.carrier) :=
      ((Vect.pullback (DB.iMap x) r).obj L.lift.obj).projective
    exact (forall_congr' (hx x)).trans
      (liftEnd_comm_iff (legReduction (hs x) α) (legReduction (hi x) α)
        (comparisonAt L.lift x) (comparisonAt X x) (dL x) (lift_reduction_comm L x) _ _)
  refine Iff.trans ?_ ((forall_congr' hpoint).trans (deformationH0_iff u).symm)
  constructor
  · intro h x n
    have h' : (PullbackModule.mapEquiv (DB.sMap x) (squareZeroAut d α u)).trans (comparisonAt L.lift x) =
        (comparisonAt L.lift x).trans (PullbackModule.mapEquiv (DB.iMap x) (squareZeroAut d α u)) :=
      congrArg (fun k : PiGroupoid.Hom _ _ => k.eval x) h
    exact LinearEquiv.congr_fun h' n
  · intro h
    apply PiGroupoid.Hom.ext
    intro x
    exact LinearEquiv.ext (h x)

private theorem firstOrder_H0 (L : FirstOrderLift (ModuliDiagram.pushforward p q hi hs r) X)
    (d : DualNumberRingIso p i e) (dL : ∀ x, DualNumberRingIso (q x) (j x) (εL x))
    (heI : ∀ x, DB.iMap x e = εL x) (heS : ∀ x, DB.sMap x e = εL x) :
    let red := ModuliDiagram.pushforward p q hi hs r
    let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
    ∃ E : InfinitesimalAut red L.lift ≃* Multiplicative (DA.DeformationH0 X),
      ∀ (φ : InfinitesimalAut red L.lift) (m n : L.lift.obj.carrier),
        moduleRed α n = (Multiplicative.toAdd (E φ)).val (moduleRed α m) →
          (show L.lift.obj.carrier ≃ₗ[B] L.lift.obj.carrier from φ.hom.hom) m = m + e • n := by
  let red := ModuliDiagram.pushforward p q hi hs r
  let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
  let N := L.lift.obj.carrier
  have hred (a : N ≃ₗ[B] N) (h : ∀ m, moduleRed α (a m) = moduleRed α m) :
      PullbackModule.mapEquiv p a = LinearEquiv.refl A (PullbackModule p N) := by
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro n
    rw [PullbackModule.mapEquiv_toLinearMap, PullbackModule.map_tmul]
    apply α.injective
    change α (PullbackModule.tmul p 1 (a n)) = α (PullbackModule.tmul p 1 n)
    exact (moduleRed_apply α (a n)).symm.trans ((h n).trans (moduleRed_apply α n))
  let make (u : DA.DeformationH0 X) : InfinitesimalAut red L.lift :=
    ⟨⟨squareZeroAut d α u.val, (infinitesimal_comm_iff L d dL heI heS u.val).mpr u.property⟩,
      HomotopyEqualizer.Hom.ext (hred _ (fun m => by
        change moduleRed α (m + liftEnd d α u.val m) = moduleRed α m
        rw [map_add, liftEnd_red, add_zero]))⟩
  have hmake (u : DA.DeformationH0 X) (m : N) :
      (show N ≃ₗ[B] N from (make u).hom.hom) m = m + liftEnd d α u.val m := rfl
  have hbij : Function.Bijective make := by
    constructor
    · intro u v h
      apply Subtype.ext
      apply liftEnd_injective d α
      apply LinearMap.ext
      intro n
      have hh := congrArg (fun a => (show N ≃ₗ[B] N from a.hom.hom) n) h
      exact add_left_cancel ((hmake u n).symm.trans (hh.trans (hmake v n)))
    · intro φ
      let f : N ≃ₗ[B] N := φ.hom.hom
      let v := f.toLinearMap - LinearMap.id
      have hφ : PullbackModule.mapEquiv p f = LinearEquiv.refl A (PullbackModule p N) :=
        congrArg HomotopyEqualizer.Hom.hom φ.red_eq_id
      have hv (n : N) : moduleRed α (v n) = 0 := by
        change moduleRed α (f n - n) = 0
        rw [map_sub, sub_eq_zero, moduleRed_apply, moduleRed_apply]
        exact congrArg α ((PullbackModule.mapEquiv_tmul p f 1 n).symm.trans
          (LinearEquiv.congr_fun hφ (PullbackModule.tmul p 1 n)))
      obtain ⟨u, hu⟩ := exists_liftEnd d α v hv
      have he : squareZeroAut d α u = f := by
        apply LinearEquiv.ext
        intro n
        change n + liftEnd d α u n = f n
        rw [hu]
        exact add_sub_cancel _ _
      have hmem : u ∈ DA.DeformationH0 X := (infinitesimal_comm_iff L d dL heI heS u).mp (by
        change (DB.sFunctor r).map (squareZeroAut d α u) ≫ L.lift.iso =
          L.lift.iso ≫ (DB.iFunctor r).map (squareZeroAut d α u)
        rw [he]
        exact φ.hom.comm)
      exact ⟨⟨u, hmem⟩, InfinitesimalAut.ext (HomotopyEqualizer.Hom.ext he)⟩
  let f : Multiplicative (DA.DeformationH0 X) →* InfinitesimalAut red L.lift :=
    { toFun := fun u => make (Multiplicative.toAdd u)
      map_one' := by
        apply InfinitesimalAut.ext
        apply HomotopyEqualizer.Hom.ext
        apply LinearEquiv.ext
        intro n
        rw [hmake, liftEnd_apply]
        change n + epsLift d α ((0 : Module.End A X.obj.carrier) (moduleRed α n)) = n
        rw [LinearMap.zero_apply, map_zero, add_zero]
      map_mul' u v := by
        apply InfinitesimalAut.ext
        apply HomotopyEqualizer.Hom.ext
        apply LinearEquiv.ext
        intro n
        change (show N ≃ₗ[B] N from (make (Multiplicative.toAdd u + Multiplicative.toAdd v)).hom.hom) n =
          (show N ≃ₗ[B] N from (make (Multiplicative.toAdd v)).hom.hom)
            ((show N ≃ₗ[B] N from (make (Multiplicative.toAdd u)).hom.hom) n)
        rw [hmake, hmake, hmake, liftEnd_apply d α _ (_ + _), map_add (moduleRed α),
          liftEnd_red, add_zero, liftEnd_apply, liftEnd_apply]
        change n + epsLift d α (((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val)
          (moduleRed α n)) = n + epsLift d α ((Multiplicative.toAdd u).val (moduleRed α n)) +
            epsLift d α ((Multiplicative.toAdd v).val (moduleRed α n))
        exact (congrArg (n + ·) (map_add (epsLift d α) _ _)).trans (add_assoc _ _ _).symm }
  let E : Multiplicative (DA.DeformationH0 X) ≃* InfinitesimalAut red L.lift :=
    MulEquiv.ofBijective f (show Function.Bijective f from hbij)
  refine ⟨E.symm, ?_⟩
  intro φ m n h
  have hf : make (Multiplicative.toAdd (E.symm φ)) = φ := E.apply_symm_apply φ
  exact (congrArg (fun a => (show N ≃ₗ[B] N from a.hom.hom) m) hf).symm.trans (by
    rw [hmake, liftEnd_apply, ← h, epsLift_red])

end

section

private def mapInfinitesimalAut {C D C' D' : Type*} [Groupoid C] [Groupoid D]
    [Groupoid C'] [Groupoid D'] (red : C ⥤ C') (red' : D ⥤ D') (E : C ≌ D) (Y : C)
    (h : ∀ f : Y ⟶ Y,
      red'.map (E.functor.map f) = 𝟙 _ ↔ red.map f = 𝟙 _) :
    InfinitesimalAut red Y ≃* InfinitesimalAut red' (E.functor.obj Y) := by
  let F : InfinitesimalAut red Y →* InfinitesimalAut red' (E.functor.obj Y) :=
    { toFun := fun a => ⟨E.functor.map a.hom, (h a.hom).mpr a.red_eq_id⟩
      map_one' := InfinitesimalAut.ext (E.functor.map_id Y)
      map_mul' := fun a b => InfinitesimalAut.ext (E.functor.map_comp a.hom b.hom) }
  refine MulEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b he
    exact InfinitesimalAut.ext (E.functor.map_injective (congrArg InfinitesimalAut.hom he))
  · intro a
    obtain ⟨b, hb⟩ := E.functor.map_surjective a.hom
    have hr : red.map b = 𝟙 _ := (h b).mp ((congrArg red'.map hb).trans a.red_eq_id)
    exact ⟨⟨b, hr⟩, InfinitesimalAut.ext hb⟩

end

/-! ### Marked trivializations and the classification of first-order lifts -/

section

variable {A B M N P : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]
variable {p : B →+* A} {i : A →+* B} {e : B}
variable (d : DualNumberRingIso p i e)

private theorem dual_split (d : DualNumberRingIso p i e) : p.comp i = RingHom.id A := by
  ext a
  rw [RingHom.comp_apply, ← d.incl_apply, d.proj_apply]
  rfl

private def splitReduction (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule p (PullbackModule i M) ≃ₗ[A] M :=
  ((PullbackModule.compEquiv i p M).trans (PullbackModule.congr (dual_split d) M)).trans
    (show PullbackModule (RingHom.id A) M ≃ₗ[A] M from TensorProduct.lid A M)

private theorem splitReduction_tmul (b : B) (m : M) :
    moduleRed (splitReduction d M) (PullbackModule.tmul i b m) = p b • m := by
  rw [moduleRed_apply, splitReduction, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PullbackModule.compEquiv_tmul, one_mul, PullbackModule.congr_tmul]
  exact TensorProduct.lid_tmul m (p b)

-- A map inducing the identity on reduction also induces it on the square-zero submodule.
include d in
private theorem marked_bijective [Module.Flat B N] [Module.Flat B P]
    (α : PullbackModule p N ≃ₗ[A] M) (β : PullbackModule p P ≃ₗ[A] M)
    (f : P →ₗ[B] N) (hf : ∀ z, moduleRed α (f z) = moduleRed β z) :
    Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    obtain ⟨w, rfl⟩ := (moduleRed_exact d β z).mp (by rw [← hf, hz, map_zero])
    rw [map_smul, ← epsLift_red d α, hf, ← map_zero (epsLift d α)] at hz
    rw [← epsLift_red d β, epsLift_injective d α hz, map_zero]
  · intro n
    obtain ⟨z, hz⟩ := moduleRed_surj d β (moduleRed α n)
    obtain ⟨w, hw⟩ := (moduleRed_exact d α (n - f z)).mp (by rw [map_sub, hf, hz, sub_self])
    obtain ⟨v, hv⟩ := moduleRed_surj d β (moduleRed α w)
    exact ⟨e • v + z, by
      rw [map_add, map_smul, ← epsLift_red d α, hf, hv, epsLift_red, hw, sub_add_cancel]⟩

private theorem marked_trivialization [Module.Flat B N] [Module.Projective B (PullbackModule i M)]
    (α : PullbackModule p N ≃ₗ[A] M) :
    ∃ θ : N ≃ₗ[B] PullbackModule i M, ∀ n, moduleRed (splitReduction d M) (θ n) = moduleRed α n := by
  let β := splitReduction d M
  let : Module B M := Module.compHom M p
  let f : N →ₗ[B] M := ⟨(moduleRed α).toAddHom, (moduleRed α).map_smulₛₗ⟩
  let g : PullbackModule i M →ₗ[B] M := ⟨(moduleRed β).toAddHom, (moduleRed β).map_smulₛₗ⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f g (moduleRed_surj d α)
  have h (z) : moduleRed α (s z) = moduleRed β z := LinearMap.congr_fun hs z
  let t := LinearEquiv.ofBijective s (marked_bijective d α β s h)
  refine ⟨t.symm, fun n => (h (t.symm n)).symm.trans ?_⟩
  exact congrArg (moduleRed α) (t.apply_symm_apply n)

private theorem squareZeroAut_apply [Module.Flat B N] (α : PullbackModule p N ≃ₗ[A] M)
    (u : Module.End A M) (n : N) : squareZeroAut d α u n = n + liftEnd d α u n := rfl

private theorem exists_squareZeroAut [Module.Flat B N] (α : PullbackModule p N ≃ₗ[A] M)
    (s : N ≃ₗ[B] N) (h : ∀ n, moduleRed α (s n) = moduleRed α n) :
    ∃ u, squareZeroAut d α u = s := by
  obtain ⟨u, hu⟩ := exists_liftEnd d α (s.toLinearMap - LinearMap.id) (fun n => by
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub, h, sub_self])
  refine ⟨u, LinearEquiv.ext fun n => ?_⟩
  rw [squareZeroAut_apply, hu, LinearMap.sub_apply, LinearMap.id_apply, add_sub_cancel,
    LinearEquiv.coe_toLinearMap]

end

section

variable {A B C D M : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [AddCommGroup M] [Module A M]
variable {p : B →+* A} {q : D →+* C} {i : A →+* B} {j : C →+* D} {e : B} {δ : D}
variable {f s : A →+* C} {g t : B →+* D}
variable (d : DualNumberRingIso p i e) (l : DualNumberRingIso q j δ)

private theorem split_leg_red (h : q.comp g = f.comp p) (k : j.comp f = g.comp i)
    (z : PullbackModule j (PullbackModule f M)) :
    moduleRed (legReduction h (splitReduction d M)) (reduceLeg k z) =
      moduleRed (splitReduction l (PullbackModule f M)) z := by
  induction z using PullbackModule.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a m =>
    rw [splitReduction_tmul]
    induction m using PullbackModule.inductionOn with
    | add _ _ ha hb => rw [PullbackModule.tmul_add, map_add, map_add, ha, hb, smul_add]
    | tmul c m =>
      simp only [reduceLeg, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
        PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, legReduction_tmul,
        splitReduction_tmul, map_one, one_smul, map_mul, PullbackModule.smul_tmul]
      rw [← RingHom.comp_apply, dual_split l, RingHom.id_apply]

include l in
private theorem split_comp_red (h : q.comp g = f.comp p) (k : j.comp f = g.comp i)
    (hs : q.comp t = s.comp p) (ks : j.comp s = t.comp i)
    (a : PullbackModule s M ≃ₗ[C] PullbackModule f M)
    (n : PullbackModule t (PullbackModule i M)) :
    moduleRed (legReduction h (splitReduction d M)) (pushforwardComp i j k ks a n) =
      a (moduleRed (legReduction hs (splitReduction d M)) n) := by
  obtain ⟨z, rfl⟩ := (reduceLeg ks (N := M)).surjective n
  induction z using PullbackModule.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  | tmul c m =>
    rw [← mul_one c, ← PullbackModule.smul_tmul, map_smul, map_smul,
      pushforward_reduceLeg, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_smul,
      split_leg_red d l h k, split_leg_red d l hs ks, splitReduction_tmul, splitReduction_tmul,
      map_smul a]

include l in
private theorem pushforwardEnd_red (h : q.comp g = f.comp p) (k : j.comp f = g.comp i)
    (b : Module.End C (PullbackModule f M))
    (n : PullbackModule g (PullbackModule i M)) :
    moduleRed (legReduction h (splitReduction d M)) (pushforwardEnd i j k b n) =
      b (moduleRed (legReduction h (splitReduction d M)) n) := by
  obtain ⟨z, rfl⟩ := (reduceLeg k (N := M)).surjective n
  have eq : pushforwardEnd i j k b (reduceLeg k z) = reduceLeg k (PullbackModule.map j b z) := by
    simp only [pushforwardEnd, reduceLeg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, ← PullbackModule.congr_symm k M]
  rw [eq, split_leg_red d l h k, split_leg_red d l h k]
  clear eq
  induction z using PullbackModule.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul a m => rw [PullbackModule.map_tmul, splitReduction_tmul, splitReduction_tmul, map_smul]

private theorem liftEnd_eq_pushforward (h : q.comp g = f.comp p) (k : j.comp f = g.comp i)
    (he : g e = δ) (b : Module.End C (PullbackModule f M)) :
    liftEnd l (legReduction h (splitReduction d M)) b = g e • pushforwardEnd i j k b := by
  apply LinearMap.ext
  intro n
  rw [liftEnd_apply, ← pushforwardEnd_red d l h k, epsLift_red, LinearMap.smul_apply, he]

end

section

variable {A B M N P : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]
variable {p : B →+* A} {i : A →+* B} {e : B}
variable (d : DualNumberRingIso p i e) (α : PullbackModule p N ≃ₗ[A] M)
variable (β : PullbackModule p P ≃ₗ[A] M)

private theorem marked_comm_iff (θ : N ≃ₗ[B] P) :
    (PullbackModule.mapEquiv p θ).trans β = α ↔
      ∀ n, moduleRed β (θ n) = moduleRed α n := by
  constructor
  · intro h n
    simpa only [moduleRed_apply, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]
      using LinearEquiv.congr_fun h (PullbackModule.tmul p 1 n)
  · intro h
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro n
    simpa only [moduleRed_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      PullbackModule.mapEquiv_tmul] using h n

private theorem marked_of_generators (θ : N ≃ₗ[B] PullbackModule i M)
    (h : ∀ m, α (PullbackModule.tmul p 1 (θ.symm (PullbackModule.tmul i 1 m))) = m) :
    ∀ n, moduleRed (splitReduction d M) (θ n) = moduleRed α n := by
  intro n
  obtain ⟨z, rfl⟩ := θ.symm.surjective n
  rw [θ.apply_symm_apply]
  induction z using PullbackModule.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul b m =>
    rw [splitReduction_tmul, ← mul_one b, ← PullbackModule.smul_tmul, map_smul,
      LinearMap.map_smulₛₗ, moduleRed_apply, h, mul_one]

private theorem marked_leg {C D : Type*} [CommRing C] [CommRing D]
    {q : D →+* C} {f : A →+* C} {g : B →+* D} (h : q.comp g = f.comp p)
    (θ : N ≃ₗ[B] P) (hθ : ∀ n, moduleRed β (θ n) = moduleRed α n)
    (n : PullbackModule g N) :
    moduleRed (legReduction h β) (PullbackModule.mapEquiv g θ n) =
      moduleRed (legReduction h α) n := by
  induction n using PullbackModule.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a n => rw [PullbackModule.mapEquiv_tmul, legReduction_tmul, legReduction_tmul, hθ]

end

section

variable {A B M₁ M₂ N₁ N₂ : Type*} [CommRing A] [CommRing B] {p : B →+* A}
variable {i : A →+* B} {e : B}
variable [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
variable [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
variable (α₁ : PullbackModule p N₁ ≃ₗ[A] M₁) (α₂ : PullbackModule p N₂ ≃ₗ[A] M₂)
variable (s : N₁ ≃ₗ[B] N₂) (t : M₁ ≃ₗ[A] M₂)
variable (d : DualNumberRingIso p i e)

-- Compute the change of coefficients on both sides of a comparison.
private theorem gauge_equation [Module.Flat B N₁] [Module.Flat B N₂]
    (H : ∀ n, moduleRed α₂ (s n) = t (moduleRed α₁ n))
    (u : Module.End A M₁) (v b c : Module.End A M₂) :
    (∀ n, squareZeroAut d α₂ c (s (n + liftEnd d α₁ u n)) =
      squareZeroAut d α₂ b (s n) + liftEnd d α₂ v (squareZeroAut d α₂ b (s n))) ↔
    v - t.toLinearMap.comp (u.comp t.symm.toLinearMap) = c - b := by
  have eq (n : N₁) :
      squareZeroAut d α₂ c (s (n + liftEnd d α₁ u n)) =
        squareZeroAut d α₂ b (s n) + liftEnd d α₂ v (squareZeroAut d α₂ b (s n)) ↔
      (v - t.toLinearMap.comp (u.comp t.symm.toLinearMap)) (t (moduleRed α₁ n)) =
        (c - b) (t (moduleRed α₁ n)) := by
    rw [squareZeroAut_apply, squareZeroAut_apply, liftEnd_apply d α₂ c, H,
      liftEnd_apply d α₂ v, map_add (moduleRed α₁), map_add (moduleRed α₂),
      liftEnd_red, liftEnd_red, add_zero, add_zero, H, map_add s, liftEnd_apply,
      epsLift_natural α₁ α₂ s t d H, liftEnd_apply, H, add_assoc, add_assoc,
      add_right_inj, ← map_add, ← map_add, (epsLift_injective d α₂).eq_iff,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, t.symm_apply_apply,
      sub_eq_sub_iff_add_eq_add, add_comm (v _), add_comm (c _), eq_comm]
  constructor
  · intro h
    apply LinearMap.ext
    intro m
    obtain ⟨y, rfl⟩ := t.surjective m
    obtain ⟨n, rfl⟩ := moduleRed_surj d α₁ y
    exact (eq n).mp (h n)
  · exact fun h n => (eq n).mpr (LinearMap.congr_fun h _)

private theorem map_squareZeroAut [Module.Flat B N₁] {C D : Type*} [CommRing C] [CommRing D]
    {q : D →+* C} {j : C →+* D} {δ : D} {f : A →+* C} {g : B →+* D}
    (l : DualNumberRingIso q j δ) (h : q.comp g = f.comp p) (he : g e = δ)
    (u : Module.End A M₁) (n : PullbackModule g N₁) :
    PullbackModule.mapEquiv g (squareZeroAut d α₁ u) n =
      n + liftEnd l (legReduction h α₁) (PullbackModule.map f u) n := by
  have ha : PullbackModule.mapEquiv g (squareZeroAut d α₁ u) n =
      PullbackModule.map g (LinearMap.id + liftEnd d α₁ u) n :=
    LinearMap.congr_fun (PullbackModule.mapEquiv_toLinearMap g (squareZeroAut d α₁ u)) n
  rw [ha, pullbackModule_map_add, PullbackModule.map_id, map_liftEnd d l h he,
    LinearMap.add_apply, LinearMap.id_apply]

end

section

universe u v

variable {A B : Type u} [CommRing A] [CommRing B] {I : Type*}
variable {C D : I → Type*} [∀ x, CommRing (C x)] [∀ x, CommRing (D x)]

-- The projection and section commute with both legs. The legs agree on ε.
private structure TangentData (DA : ModuliDiagram A I C) (DB : ModuliDiagram B I D)
    (p : B →+* A) (q : ∀ x, D x →+* C x) (i : A →+* B) (j : ∀ x, C x →+* D x) (e : B) where
  hi : ∀ x, (q x).comp (DB.iMap x) = (DA.iMap x).comp p
  hs : ∀ x, (q x).comp (DB.sMap x) = (DA.sMap x).comp p
  ki : ∀ x, (j x).comp (DA.iMap x) = (DB.iMap x).comp i
  ks : ∀ x, (j x).comp (DA.sMap x) = (DB.sMap x).comp i
  d : DualNumberRingIso p i e
  δ : ∀ x, D x
  l : ∀ x, DualNumberRingIso (q x) (j x) (δ x)
  ei : ∀ x, DB.iMap x e = δ x
  es : ∀ x, DB.sMap x e = δ x

variable {DA : ModuliDiagram A I C} {DB : ModuliDiagram B I D}
variable {p : B →+* A} {q : ∀ x, D x →+* C x}
variable {i : A →+* B} {j : ∀ x, C x →+* D x} {e : B}

private def tangentDataOfLegs {d : DualNumberRingIso p i e} {δ : ∀ x, D x}
    {l : ∀ x, DualNumberRingIso (q x) (j x) (δ x)} (h : DualNumberLegs DA DB d l)
    (hi : ∀ x, (q x).comp (DB.iMap x) = (DA.iMap x).comp p)
    (hs : ∀ x, (q x).comp (DB.sMap x) = (DA.sMap x).comp p)
    (ki : ∀ x, (j x).comp (DA.iMap x) = (DB.iMap x).comp i)
    (ks : ∀ x, (j x).comp (DA.sMap x) = (DB.sMap x).comp i) :
    TangentData DA DB p q i j e := by
  have ei (x : I) := h.i_comm x (TrivSqZeroExt.inr 1)
  have es (x : I) := h.s_comm x (TrivSqZeroExt.inr 1)
  simp only [d.epsilon_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero,
    map_one, TrivSqZeroExt.inl_zero, zero_add, (l _).epsilon_apply] at ei es
  exact ⟨hi, hs, ki, ks, d, δ, l, ei, es⟩

variable {r : ℕ} (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)

private theorem extended_projective (x : I) :
    Module.Projective (D x) (PullbackModule (DB.iMap x) (PullbackModule i X.obj.carrier)) :=
  ((Vect.pullback (DB.iMap x) r).obj ((Vect.pullback i r).obj X.obj)).projective

private def perturbedComparison (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r) (x : I)
    (b : Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier)) :
    PullbackModule (DB.sMap x) (PullbackModule i X.obj.carrier) ≃ₗ[D x]
      PullbackModule (DB.iMap x) (PullbackModule i X.obj.carrier) :=
  let := extended_projective (DB := DB) (i := i) X x
  (pushforwardComp i (j x) (Z.ki x) (Z.ks x) (comparisonAt X x)).trans
    (squareZeroAut (Z.l x) (legReduction (Z.hi x) (splitReduction Z.d X.obj.carrier)) b)

private theorem perturbedComparison_red (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r) (x : I)
    (b : Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier))
    (n : PullbackModule (DB.sMap x) (PullbackModule i X.obj.carrier)) :
    let α := splitReduction Z.d X.obj.carrier
    moduleRed (legReduction (Z.hi x) α) (perturbedComparison Z X x b n) =
      comparisonAt X x (moduleRed (legReduction (Z.hs x) α) n) := by
  let := extended_projective (DB := DB) (i := i) X x
  dsimp only [perturbedComparison, LinearEquiv.trans_apply]
  rw [squareZeroAut_apply, map_add, liftEnd_red, add_zero]
  exact split_comp_red Z.d (Z.l x) (Z.hi x) (Z.ki x) (Z.hs x) (Z.ks x) _ _

-- Realize a cochain on the split module, with its canonical marking.
private def normalLift (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)
    (b : ∀ x, Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier)) :
    FirstOrderLift (ModuliDiagram.pushforward.{u, u, _, _, _, max u v} p q Z.hi Z.hs r) X where
  lift := ⟨(Vect.pullback i r).obj X.obj, ⟨fun x => perturbedComparison Z X x (b x)⟩⟩
  reductionIso := ⟨splitReduction Z.d X.obj.carrier, by
    apply PiGroupoid.Hom.ext
    intro x
    let α := splitReduction Z.d X.obj.carrier
    let s := perturbedComparison Z X x (b x)
    change (PullbackModule.mapEquiv (DA.sMap x) α).trans (comparisonAt X x) =
      (pushforwardComp p (q x) (Z.hi x) (Z.hs x) s).trans (PullbackModule.mapEquiv (DA.iMap x) α)
    apply LinearEquiv.ext
    intro z
    obtain ⟨y, rfl⟩ := (reduceLeg (Z.hs x) (N := PullbackModule i X.obj.carrier)).surjective z
    obtain ⟨n, rfl⟩ := pullback_toBase_surjective (dualRing_proj_surj (Z.l x)) y
    rw [PullbackModule.toBase_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      pushforward_reduceLeg]
    have h := perturbedComparison_red Z X x (b x) n
    dsimp only at h
    rw [moduleRed_apply, moduleRed_apply] at h
    exact h.symm⟩

private theorem lift_class_eq_iff (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)
    (L K : FirstOrderLift (ModuliDiagram.pushforward.{u, u, _, _, _, max u v} p q Z.hi Z.hs r) X) :
    Quotient.mk (FirstOrderLift.setoid _ X) L = Quotient.mk (FirstOrderLift.setoid _ X) K ↔
      ∃ θ : L.lift.obj.carrier ≃ₗ[B] K.lift.obj.carrier,
        (∀ n, moduleRed (M := X.obj.carrier) (p := p) K.reductionIso.hom (θ n) =
          moduleRed (M := X.obj.carrier) (p := p) L.reductionIso.hom n) ∧
        ∀ x n, comparisonAt K.lift x (PullbackModule.mapEquiv (DB.sMap x) θ n) =
          PullbackModule.mapEquiv (DB.iMap x) θ (comparisonAt L.lift x n) := by
  constructor
  · intro heq
    obtain ⟨φ⟩ := (FirstOrderLift.setoid_iff L K).mp (Quotient.exact heq)
    refine ⟨φ.hom.hom, (marked_comm_iff _ _ _).mp (congrArg HomotopyEqualizer.Hom.hom φ.comm), ?_⟩
    intro x n
    have h := congrArg (fun k : PiGroupoid.Hom _ _ => k.eval x) φ.hom.comm
    exact LinearEquiv.congr_fun h n
  · rintro ⟨θ, hθ, hc⟩
    apply Quotient.sound
    apply (FirstOrderLift.setoid_iff L K).mpr
    exact ⟨⟨⟨θ, PiGroupoid.Hom.ext fun x => LinearEquiv.ext (hc x)⟩,
      HomotopyEqualizer.Hom.ext ((marked_comm_iff _ _ _).mpr hθ)⟩⟩

-- Compare the transported lift with the split comparison. Their ratio reduces to the identity.
private theorem exists_perturbedComparison (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)
    (L : FirstOrderLift (ModuliDiagram.pushforward.{u, u, _, _, _, max u v} p q Z.hi Z.hs r) X)
    (θ : L.lift.obj.carrier ≃ₗ[B] PullbackModule i X.obj.carrier)
    (hθ : ∀ n, moduleRed (splitReduction Z.d X.obj.carrier) (θ n) =
      moduleRed (M := X.obj.carrier) (p := p) L.reductionIso.hom n) (x : I) :
    ∃ b, ∀ n, perturbedComparison Z X x b (PullbackModule.mapEquiv (DB.sMap x) θ n) =
      PullbackModule.mapEquiv (DB.iMap x) θ (comparisonAt L.lift x n) := by
  let α := splitReduction Z.d X.obj.carrier
  let β : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
  let a := pushforwardComp i (j x) (Z.ki x) (Z.ks x) (comparisonAt X x)
  let S := (PullbackModule.mapEquiv (DB.sMap x) θ).trans a
  let T := (comparisonAt L.lift x).trans (PullbackModule.mapEquiv (DB.iMap x) θ)
  let := extended_projective (DB := DB) (i := i) X x
  have h (z) : moduleRed (legReduction (Z.hi x) α) (S.symm.trans T z) =
      moduleRed (legReduction (Z.hi x) α) z := by
    obtain ⟨n, rfl⟩ := S.surjective z
    rw [LinearEquiv.trans_apply, S.symm_apply_apply]
    dsimp only [S, T, a, LinearEquiv.trans_apply]
    rw [marked_leg β α (Z.hi x) θ hθ, split_comp_red Z.d (Z.l x) (Z.hi x) (Z.ki x)
      (Z.hs x) (Z.ks x), marked_leg β α (Z.hs x) θ hθ]
    exact lift_reduction_comm L x n
  obtain ⟨b, hb⟩ := exists_squareZeroAut (Z.l x) (legReduction (Z.hi x) α) (S.symm.trans T) h
  refine ⟨b, fun n => ?_⟩
  exact (LinearEquiv.congr_fun hb (S n)).trans (congrArg T (S.symm_apply_apply n))

private theorem normalLift_surjective (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r) :
    Function.Surjective (fun b => Quotient.mk (FirstOrderLift.setoid _ X) (normalLift Z X b)) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ L =>
    let α : PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier := L.reductionIso.hom
    let : Module.Projective B (PullbackModule i X.obj.carrier) :=
      ((Vect.pullback i r).obj X.obj).projective
    obtain ⟨θ, hθ⟩ := marked_trivialization Z.d α
    choose b hb using exists_perturbedComparison Z X L θ hθ
    exact ⟨b, ((lift_class_eq_iff Z X L (normalLift Z X b)).mpr ⟨θ, hθ, hb⟩).symm⟩

private theorem comparison_change (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r) [Module.Flat B (PullbackModule i X.obj.carrier)]
    (b c : ∀ x, Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier))
    (θ : PullbackModule i X.obj.carrier ≃ₗ[B] PullbackModule i X.obj.carrier)
    (u : Module.End A X.obj.carrier) (hθ : θ = squareZeroAut Z.d (splitReduction Z.d X.obj.carrier) u) :
    (∀ x n, perturbedComparison Z X x (c x) (PullbackModule.mapEquiv (DB.sMap x) θ n) =
      PullbackModule.mapEquiv (DB.iMap x) θ (perturbedComparison Z X x (b x) n)) ↔
      DA.deformationDiff X u = c - b := by
  rw [hθ, funext_iff]
  apply forall_congr'
  intro x
  let := extended_projective (DB := DB) (i := i) X x
  let : Module.Projective (D x) (PullbackModule (DB.sMap x) (PullbackModule i X.obj.carrier)) :=
    ((Vect.pullback (DB.sMap x) r).obj ((Vect.pullback i r).obj X.obj)).projective
  let α := splitReduction Z.d X.obj.carrier
  let a := pushforwardComp i (j x) (Z.ki x) (Z.ks x) (comparisonAt X x)
  refine Iff.trans ?_ (gauge_equation (legReduction (Z.hs x) α) (legReduction (Z.hi x) α) a
    (comparisonAt X x) (Z.l x) (split_comp_red Z.d (Z.l x) (Z.hi x) (Z.ki x)
      (Z.hs x) (Z.ks x) _) (PullbackModule.map (DA.sMap x) u) (PullbackModule.map (DA.iMap x) u)
        (b x) (c x))
  apply forall_congr'
  intro n
  rw [map_squareZeroAut _ Z.d (Z.l x) (Z.hs x) (Z.es x),
    map_squareZeroAut _ Z.d (Z.l x) (Z.hi x) (Z.ei x)]
  simp only [perturbedComparison, LinearEquiv.trans_apply, a, α, squareZeroAut_apply]

private theorem normalLift_eq_iff (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)
    (b c : ∀ x, Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier)) :
    Quotient.mk (FirstOrderLift.setoid _ X) (normalLift Z X b) =
      Quotient.mk (FirstOrderLift.setoid _ X) (normalLift Z X c) ↔
    (QuotientAddGroup.mk b : DA.DeformationH1 X) = QuotientAddGroup.mk c := by
  let : Module.Projective B (PullbackModule i X.obj.carrier) := ((Vect.pullback i r).obj X.obj).projective
  let α := splitReduction Z.d X.obj.carrier
  have hq : (QuotientAddGroup.mk b : DA.DeformationH1 X) = QuotientAddGroup.mk c ↔
      ∃ u, DA.deformationDiff X u = c - b :=
    eq_comm.trans (QuotientAddGroup.eq_iff_sub_mem (N := (DA.deformationDiff X).range))
  rw [hq, lift_class_eq_iff Z X]
  change (∃ θ : PullbackModule i X.obj.carrier ≃ₗ[B] PullbackModule i X.obj.carrier,
    (∀ n, moduleRed α (θ n) = moduleRed α n) ∧
    ∀ x n, perturbedComparison Z X x (c x) (PullbackModule.mapEquiv (DB.sMap x) θ n) =
      PullbackModule.mapEquiv (DB.iMap x) θ (perturbedComparison Z X x (b x) n)) ↔ _
  constructor
  · rintro ⟨θ, hθ, hc⟩
    obtain ⟨u, hu⟩ := exists_squareZeroAut Z.d α θ hθ
    exact ⟨u, (comparison_change Z X b c θ u hu.symm).mp hc⟩
  · rintro ⟨u, hu⟩
    let θ := squareZeroAut Z.d α u
    have hc := (comparison_change Z X b c θ u rfl).mpr hu
    refine ⟨θ, ?_, hc⟩
    intro n
    dsimp only [θ]
    rw [squareZeroAut_apply, map_add, liftEnd_red, add_zero]

private theorem normalLift_of_perturbation (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r)
    (L : FirstOrderLift (ModuliDiagram.pushforward.{u, u, _, _, _, max u v} p q Z.hi Z.hs r) X)
    (θ : L.lift.obj.carrier ≃ₗ[B] PullbackModule i X.obj.carrier)
    (b : ∀ x, Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier))
    (hθ : ∀ m, (show PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier from
      L.reductionIso.hom) (PullbackModule.tmul p 1 (θ.symm (PullbackModule.tmul i 1 m))) = m)
    (hb : ModuliDiagram.IsPerturbation i j Z.ki Z.ks e X L.lift θ b) :
    Quotient.mk (FirstOrderLift.setoid _ X) L =
      Quotient.mk (FirstOrderLift.setoid _ X) (normalLift Z X b) := by
  refine (lift_class_eq_iff Z X _ _).mpr ⟨θ, marked_of_generators Z.d _ θ hθ, ?_⟩
  intro x n
  change perturbedComparison Z X x (b x) (PullbackModule.mapEquiv (DB.sMap x) θ n) =
    PullbackModule.mapEquiv (DB.iMap x) θ (comparisonAt L.lift x n)
  have h := LinearMap.congr_fun (hb x) n
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap] at h
  dsimp only [perturbedComparison, LinearEquiv.trans_apply]
  rw [squareZeroAut_apply, liftEnd_eq_pushforward Z.d (Z.l x) (Z.hi x) (Z.ki x) (Z.ei x),
    ← LinearEquiv.coe_toLinearMap (PullbackModule.mapEquiv (DB.sMap x) θ),
    ← LinearEquiv.coe_toLinearMap (PullbackModule.mapEquiv (DB.iMap x) θ),
    PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap]
  exact h.symm

private theorem equiv_of_same_fibers {S T U : Type*} (f : S → T) (g : S → U)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : ∃ E : T ≃ U, ∀ a, E (f a) = g a := by
  choose w hw using hf
  choose z hz using hg
  have F (a) : g (w (f a)) = g a := (h _ _).mp (hw _)
  have G (a) : f (z (g a)) = f a := (h _ _).mpr (hz _)
  exact ⟨⟨fun t => g (w t), fun s => f (z s), fun t => (G _).trans (hw t),
    fun s => (F _).trans (hz s)⟩, F⟩

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415. For a two-leg diagram over
dual numbers, the marked lifts and the cokernel are both quotients of the same cochains.
The normal lift construction identifies the two equivalence relations. -/
private theorem firstOrder_H1 (Z : TangentData DA DB p q i j e)
    (X : ModuliDiagram.toGroupoid.{u, _, _, max u v} DA r) :
    let red := ModuliDiagram.pushforward.{u, u, _, _, _, max u v} p q Z.hi Z.hs r
    ∃ E : FirstOrderLiftClasses red X ≃ DA.DeformationH1 X,
      ∀ (L : FirstOrderLift red X) (θ : L.lift.obj.carrier ≃ₗ[B] PullbackModule i X.obj.carrier)
        (b : ∀ x, Module.End (C x) (PullbackModule (DA.iMap x) X.obj.carrier)),
        (∀ m, (show PullbackModule p L.lift.obj.carrier ≃ₗ[A] X.obj.carrier from
          L.reductionIso.hom) (PullbackModule.tmul p 1 (θ.symm (PullbackModule.tmul i 1 m))) = m) →
        ModuliDiagram.IsPerturbation i j Z.ki Z.ks e X L.lift θ b →
        E (Quotient.mk (FirstOrderLift.setoid red X) L) = QuotientAddGroup.mk b := by
  obtain ⟨E, hE⟩ := equiv_of_same_fibers _ _ (normalLift_surjective Z X)
    (QuotientAddGroup.mk_surjective (s := (DA.deformationDiff X).range)) (normalLift_eq_iff Z X)
  exact ⟨E, fun L θ b hθ hb =>
    (congrArg E (normalLift_of_perturbation Z X L θ b hθ hb)).trans (hE b)⟩

end

section

-- Equivalences commuting with reduction up to natural isomorphism transport marked lifts.
private theorem transport_lift_classes {C D C' D' : Type*}
    [Groupoid C] [Groupoid D] [Groupoid C'] [Groupoid D']
    (red : C ⥤ C') (red' : D ⥤ D') (E : C ≌ D) (F : C' ≌ D')
    (t : E.functor ⋙ red' ⟶ red ⋙ F.functor) (X : C') :
    ∃ T : FirstOrderLiftClasses red X ≃ FirstOrderLiftClasses red' (F.functor.obj X),
      ∀ L : FirstOrderLift red X, T (Quotient.mk (FirstOrderLift.setoid red X) L) =
        Quotient.mk (FirstOrderLift.setoid red' (F.functor.obj X))
          ⟨E.functor.obj L.lift, t.app L.lift ≫ F.functor.map L.reductionIso⟩ := by
  let send (L : FirstOrderLift red X) : FirstOrderLift red' (F.functor.obj X) :=
    ⟨E.functor.obj L.lift, t.app L.lift ≫ F.functor.map L.reductionIso⟩
  let mk := Quotient.mk (FirstOrderLift.setoid red X)
  let mk' := Quotient.mk (FirstOrderLift.setoid red' (F.functor.obj X))
  have surj : Function.Surjective (fun L => mk' (send L)) := by
    intro k
    induction k using Quotient.inductionOn with
    | _ K =>
      let Y := E.inverse.obj K.lift
      let f : E.functor.obj Y ⟶ K.lift := E.counitIso.hom.app K.lift
      obtain ⟨a, ha⟩ := F.functor.map_surjective
        (Groupoid.inv (t.app Y) ≫ red'.map f ≫ K.reductionIso)
      refine ⟨⟨Y, a⟩, Quotient.sound ?_⟩
      apply (FirstOrderLift.setoid_iff _ _).mpr
      refine ⟨⟨f, ?_⟩⟩
      change red'.map f ≫ K.reductionIso = t.app Y ≫ F.functor.map a
      rw [ha, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  refine equiv_of_same_fibers mk (fun L => mk' (send L)) (fun k => Quotient.exists_rep k) surj ?_
  intro L K
  have comm (f : L.lift ⟶ K.lift) :
      red.map f ≫ K.reductionIso = L.reductionIso ↔
      red'.map (E.functor.map f) ≫ (send K).reductionIso = (send L).reductionIso := by
    have ht : red'.map (E.functor.map f) ≫ t.app K.lift =
        t.app L.lift ≫ F.functor.map (red.map f) := t.naturality f
    dsimp only [send]
    rw [← Category.assoc, ht, Category.assoc, ← Functor.map_comp,
      cancel_epi, F.functor.map_injective.eq_iff]
  constructor
  · intro h
    obtain ⟨a⟩ := (FirstOrderLift.setoid_iff L K).mp (Quotient.exact h)
    exact Quotient.sound ((FirstOrderLift.setoid_iff _ _).mpr
      ⟨⟨E.functor.map a.hom, (comm _).mp a.comm⟩⟩)
  · intro h
    obtain ⟨a⟩ := (FirstOrderLift.setoid_iff (send L) (send K)).mp (Quotient.exact h)
    obtain ⟨f, hf⟩ := E.functor.map_surjective (X := L.lift) (Y := K.lift) a.hom
    exact Quotient.sound ((FirstOrderLift.setoid_iff _ _).mpr
      ⟨⟨f, (comm _).mpr (by rw [hf]; exact a.comm)⟩⟩)

end

section PropTangent

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.2.1, p. 413. Base change commutes with the punctured target leg. -/
theorem shtukaDiagram_baseChange_i (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PunctureIndex F H) :
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f).comp ((shtukaDiagram G R).iMap x) =
      ((shtukaDiagram G R').iMap x).comp (GlobalDisc.baseChange F H f) := by
  exact PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G x.v x.w (x.level + 1) f

/-- Paper: Complete IV.2.2.1, p. 413. Base change commutes with the punctured Frobenius source leg. -/
theorem shtukaDiagram_baseChange_s (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PunctureIndex F H) :
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f).comp ((shtukaDiagram G R).sMap x) =
      ((shtukaDiagram G R').sMap x).comp (GlobalDisc.baseChange F H f) := by
  simp only [shtukaDiagram]
  rw [← RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob,
    RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc,
    ← RingHom.comp_assoc]

/-- Paper: Complete IV.2.2.1, p. 413. Base change commutes with the adic target leg. -/
theorem adicShtukaDiagram_baseChange_i (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PlaceIndex F H) :
    (AdicLocalRing.baseChange G x.v x.w f).comp ((adicShtukaDiagram G R).iMap x) =
      ((adicShtukaDiagram G R').iMap x).comp (GlobalDisc.baseChange F H f) := by
  apply RingHom.ext
  intro a
  simp only [adicShtukaDiagram, legMap, pow_zero, RingHom.comp_apply,
    AdicLocalRing.baseChange_algebraMap]
  exact congrArg (algebraMap (LocalDisc F H x.w R') (AdicLocalRing G x.v x.w R'))
    (RingHom.congr_fun (LocalDisc.baseChange_comp_localFamilyDiscMap F H x.w f) a)

/-- Paper: Complete IV.2.2.1, p. 413. Base change commutes with the adic Frobenius source leg. -/
theorem adicShtukaDiagram_baseChange_s (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PlaceIndex F H) :
    (AdicLocalRing.baseChange G x.v x.w f).comp ((adicShtukaDiagram G R).sMap x) =
      ((adicShtukaDiagram G R').sMap x).comp (GlobalDisc.baseChange F H f) := by
  exact AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g x.liesOver) f 1

section

private theorem shtuka_pullback_comparison (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') {r : ℕ}
    (X : Shtuka G R r) (x : PunctureIndex F H) :
    comparisonAt ((shtukaEquivModuli G R' r).functor.obj ((Shtuka.pullback G f r).obj X)) x =
      pushforwardComp (GlobalDisc.baseChange F H f)
        (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f)
        (shtukaDiagram_baseChange_i G f x) (shtukaDiagram_baseChange_s G f x)
        (comparisonAt ((shtukaEquivModuli G R r).functor.obj X) x) := by
  change (PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R' x.level)
      (puncturedDiscFrob G R' (canonicalLocalGround g x.liesOver) x.level)
      (PullbackModule (GlobalDisc.baseChange F H f) X.carrier)).symm.trans
      (Shtuka.pullbackEdge G f x.liesOver x.level (X.edge x.v x.w x.liesOver x.level)) = _
  apply LinearEquiv.ext
  intro n
  simp only [Shtuka.pullbackEdge, pushforwardComp, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

end

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415 (punctured version,
`H^0`). For an object `X` of `Sht_{G,r}(R)`, the group of automorphisms of any marked lift over
`R[ε]` inducing the identity on `X` is isomorphic to `H^0` of (IV.2.2.3.1), with
`1 + εu` corresponding to `u`. -/
theorem shtuka_firstOrder_H0.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : Shtuka.{uF, uH, uR, max uH uR uM} G R r)
    (L : FirstOrderLift (Shtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G
      (dualNumberProj F R) r) X) :
    let eps : GlobalDisc F H (DualNumber R) :=
      GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))
    let red₁ (m : L.lift.carrier) : X.carrier := L.reductionIso.toLinearEquiv
      (PullbackModule.tmul (GlobalDisc.baseChange F H (dualNumberProj F R)) 1 m)
    ∃ e : InfinitesimalAut (Shtuka.pullback G (dualNumberProj F R) r) L.lift ≃*
        Multiplicative ((shtukaDiagram G R).DeformationH0 ((shtukaEquivModuli G R r).functor.obj X)),
      ∀ (φ : InfinitesimalAut (Shtuka.pullback G (dualNumberProj F R) r) L.lift)
        (m n : L.lift.carrier),
        red₁ n = (Multiplicative.toAdd (e φ)).val (red₁ m) →
          φ.hom.toLinearEquiv m = m + eps • n := by
  let red := Shtuka.pullback G (dualNumberProj F R) r
  let E := shtukaEquivModuli G (DualNumber R) r
  let E₀ := shtukaEquivModuli G R r
  let Y := E₀.functor.obj X
  let D := shtukaDiagram G R
  let Dε := shtukaDiagram G (DualNumber R)
  let p := GlobalDisc.baseChange F H (dualNumberProj F R)
  let q (x : PunctureIndex F H) :=
    PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) (dualNumberProj F R)
  let hi := shtukaDiagram_baseChange_i G (dualNumberProj F R)
  let hs := shtukaDiagram_baseChange_s G (dualNumberProj F R)
  let red' := ModuliDiagram.pushforward (D₁ := Dε) (D₂ := D) p q hi hs r
  let L' : FirstOrderLift red' Y :=
    ⟨E.functor.obj L.lift, ⟨L.reductionIso.toLinearEquiv, by
      apply PiGroupoid.Hom.ext
      intro x
      have h := congrArg (fun h : PiGroupoid.Hom _ _ => h.eval x)
        (E₀.functor.map L.reductionIso).comm
      let α := L.reductionIso.toLinearEquiv
      change (PullbackModule.mapEquiv (D.sMap x) α).trans (comparisonAt Y x) =
        (comparisonAt (red'.obj (E.functor.obj L.lift)) x).trans
          (PullbackModule.mapEquiv (D.iMap x) α)
      exact h.trans
        (congrArg (fun a => a.trans (PullbackModule.mapEquiv (D.iMap x) α))
          (shtuka_pullback_comparison G (dualNumberProj F R) L.lift x))⟩⟩
  have hred (f : L.lift ⟶ L.lift) :
      red'.map (E.functor.map f) = 𝟙 _ ↔ red.map f = 𝟙 _ := by
    exact ⟨fun h => ShtukaEquiv.ext (congrArg HomotopyEqualizer.Hom.hom h),
      fun h => HomotopyEqualizer.Hom.ext (congrArg ShtukaEquiv.toLinearEquiv h)⟩
  let T := mapInfinitesimalAut red red' E L.lift hred
  obtain ⟨d, dL, h⟩ := shtuka_dualNumber_legs G R
  have heI (x : PunctureIndex F H) := h.i_comm x (TrivSqZeroExt.inr 1)
  have heS (x : PunctureIndex F H) := h.s_comm x (TrivSqZeroExt.inr 1)
  simp only [d.epsilon_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero,
    map_one, TrivSqZeroExt.inl_zero, zero_add, (dL _).epsilon_apply] at heI heS
  obtain ⟨U, hU⟩ := firstOrder_H0 (hi := hi) (hs := hs) L' d dL heI heS
  refine ⟨T.trans U, fun φ m n hn => hU (T φ) m n ?_⟩
  have hα (z : L.lift.carrier) :
      moduleRed L'.reductionIso.hom z =
        L.reductionIso.toLinearEquiv (PullbackModule.tmul p 1 z) :=
    moduleRed_apply L'.reductionIso.hom z
  exact (hα n).trans (hn.trans (congrArg (Multiplicative.toAdd (U (T φ))).val (hα m).symm))

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415 (punctured version,
`H^1`). For an object `X` of `Sht_{G,r}(R)`, the set of isomorphism classes of first-order lifts
of `X` with identified reduction is in bijection with `H^1` of (IV.2.2.3.1). The lift with
comparisons `(1 + εb_x) α_x` in a compatible trivialization goes to the class of `b`. -/
theorem shtuka_firstOrder_H1.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : Shtuka.{uF, uH, uR, max uH uR uM} G R r) :
    let red := Shtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G (dualNumberProj F R) r
    let eps : GlobalDisc F H (DualNumber R) :=
      GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))
    ∃ e : FirstOrderLiftClasses red X ≃
        (shtukaDiagram G R).DeformationH1 ((shtukaEquivModuli G R r).functor.obj X),
      ∀ (L : FirstOrderLift red X)
        (θ : L.lift.carrier ≃ₗ[GlobalDisc F H (DualNumber R)]
          PullbackModule (GlobalDisc.baseChange F H (dualNumberIncl F R)) X.carrier)
        (b : ∀ x : PunctureIndex F H,
          Module.End (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
            (PullbackModule ((shtukaDiagram G R).iMap x) X.carrier)),
        (∀ m : X.carrier,
          L.reductionIso.toLinearEquiv
            (PullbackModule.tmul (GlobalDisc.baseChange F H (dualNumberProj F R)) 1
              (θ.symm (PullbackModule.tmul
                (GlobalDisc.baseChange F H (dualNumberIncl F R)) 1 m))) = m) →
        ModuliDiagram.IsPerturbation (D₁ := shtukaDiagram G R)
          (D₂ := shtukaDiagram G (DualNumber R))
          (GlobalDisc.baseChange F H (dualNumberIncl F R))
          (fun x => PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) (dualNumberIncl F R))
          (shtukaDiagram_baseChange_i G (dualNumberIncl F R))
          (shtukaDiagram_baseChange_s G (dualNumberIncl F R))
          eps ((shtukaEquivModuli G R r).functor.obj X)
          ((shtukaEquivModuli G (DualNumber R) r).functor.obj L.lift) θ b →
        e (Quotient.mk (FirstOrderLift.setoid red X) L) = QuotientAddGroup.mk b := by
  obtain ⟨d, l, h⟩ := shtuka_dualNumber_legs G R
  let Z := tangentDataOfLegs h
    (shtukaDiagram_baseChange_i G (dualNumberProj F R))
    (shtukaDiagram_baseChange_s G (dualNumberProj F R))
    (shtukaDiagram_baseChange_i G (dualNumberIncl F R))
    (shtukaDiagram_baseChange_s G (dualNumberIncl F R))
  let red := Shtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G (dualNumberProj F R) r
  let E := shtukaEquivModuli.{uF, uH, uR, max uH uR uM} G (DualNumber R) r
  let E₀ := shtukaEquivModuli.{uF, uH, uR, max uH uR uM} G R r
  let red' := ModuliDiagram.pushforward.{_, _, _, _, _, max uH uR uM} _ _ Z.hi Z.hs r
  let t : E.functor ⋙ red' ⟶ red ⋙ E₀.functor :=
    { app := fun Y => by
        let P := red'.obj (E.functor.obj Y)
        let Q := E₀.functor.obj (red.obj Y)
        have hPQ : P.iso = Q.iso := by
          apply PiGroupoid.Hom.ext
          intro x
          exact (shtuka_pullback_comparison G (dualNumberProj F R) Y x).symm
        refine ⟨𝟙 P.obj, ?_⟩
        let D := shtukaDiagram G R
        change (D.sFunctor r).map (𝟙 P.obj) ≫ Q.iso = P.iso ≫ (D.iFunctor r).map (𝟙 P.obj)
        exact (congrArg (· ≫ Q.iso) ((D.sFunctor r).map_id P.obj)).trans
          ((Category.id_comp Q.iso).trans (hPQ.symm.trans ((Category.comp_id P.iso).symm.trans
            (congrArg (P.iso ≫ ·) ((D.iFunctor r).map_id P.obj).symm))))
      naturality := by intro Y Y' f; apply HomotopyEqualizer.Hom.ext; rfl }
  obtain ⟨T, hT⟩ := transport_lift_classes red red' E E₀ t X
  obtain ⟨U, hU⟩ := firstOrder_H1.{max uH uR, uM, _, _, _} Z (E₀.functor.obj X)
  refine ⟨T.trans U, fun L θ b hθ hb => ?_⟩
  let L' : FirstOrderLift red' (E₀.functor.obj X) :=
    ⟨E.functor.obj L.lift, t.app L.lift ≫ E₀.functor.map L.reductionIso⟩
  exact (congrArg U (hT L)).trans (hU L' θ b hθ hb)

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415 (adic version,
`H^0`). The isomorphism sends an infinitesimal automorphism `1 + εu` to `u`. -/
theorem adicShtuka_firstOrder_H0.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : AdicShtuka.{uF, uH, uR, max uH uR uM} G R r)
    (L : FirstOrderLift (AdicShtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G
      (dualNumberProj F R) r) X) :
    let eps : GlobalDisc F H (DualNumber R) :=
      GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))
    let red₁ (m : L.lift.carrier) : X.carrier := L.reductionIso.toLinearEquiv
      (PullbackModule.tmul (GlobalDisc.baseChange F H (dualNumberProj F R)) 1 m)
    ∃ e : InfinitesimalAut (AdicShtuka.pullback G (dualNumberProj F R) r) L.lift ≃*
        Multiplicative ((adicShtukaDiagram G R).DeformationH0
          ((adicShtukaEquivModuli G R r).functor.obj X)),
      ∀ (φ : InfinitesimalAut (AdicShtuka.pullback G (dualNumberProj F R) r) L.lift)
        (m n : L.lift.carrier),
        red₁ n = (Multiplicative.toAdd (e φ)).val (red₁ m) →
          φ.hom.toLinearEquiv m = m + eps • n := by
  let red := AdicShtuka.pullback G (dualNumberProj F R) r
  let E := adicShtukaEquivModuli G (DualNumber R) r
  let E₀ := adicShtukaEquivModuli G R r
  let Y := E₀.functor.obj X
  let D := adicShtukaDiagram G R
  let Dε := adicShtukaDiagram G (DualNumber R)
  let p := GlobalDisc.baseChange F H (dualNumberProj F R)
  let q (x : PlaceIndex F H) := AdicLocalRing.baseChange G x.v x.w (dualNumberProj F R)
  let hi := adicShtukaDiagram_baseChange_i G (dualNumberProj F R)
  let hs := adicShtukaDiagram_baseChange_s G (dualNumberProj F R)
  let red' := ModuliDiagram.pushforward (D₁ := Dε) (D₂ := D) p q hi hs r
  let L' : FirstOrderLift red' Y := ⟨E.functor.obj L.lift, E₀.functor.map L.reductionIso⟩
  have hred (f : L.lift ⟶ L.lift) :
      red'.map (E.functor.map f) = 𝟙 _ ↔ red.map f = 𝟙 _ := by
    exact ⟨fun h => AdicShtukaEquiv.ext (congrArg HomotopyEqualizer.Hom.hom h),
      fun h => HomotopyEqualizer.Hom.ext (congrArg AdicShtukaEquiv.toLinearEquiv h)⟩
  let T := mapInfinitesimalAut red red' E L.lift hred
  obtain ⟨d, dL, h⟩ := adicShtuka_dualNumber_legs G R
  have heI (x : PlaceIndex F H) := h.i_comm x (TrivSqZeroExt.inr 1)
  have heS (x : PlaceIndex F H) := h.s_comm x (TrivSqZeroExt.inr 1)
  simp only [d.epsilon_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero,
    map_one, TrivSqZeroExt.inl_zero, zero_add, (dL _).epsilon_apply] at heI heS
  obtain ⟨U, hU⟩ := firstOrder_H0 (hi := hi) (hs := hs) L' d dL heI heS
  refine ⟨T.trans U, fun φ m n hn => hU (T φ) m n ?_⟩
  have hα (z : L.lift.carrier) :
      moduleRed L'.reductionIso.hom z =
        L.reductionIso.toLinearEquiv (PullbackModule.tmul p 1 z) :=
    moduleRed_apply L'.reductionIso.hom z
  exact (hα n).trans (hn.trans (congrArg (Multiplicative.toAdd (U (T φ))).val (hα m).symm))

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1 (`sht:tangent`), p. 415 (adic version,
`H^1`). The class with comparisons `(1 + εb_x) α_x` in a compatible trivialization
goes to the cohomology class of `b`. -/
theorem adicShtuka_firstOrder_H1.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : AdicShtuka.{uF, uH, uR, max uH uR uM} G R r) :
    let red := AdicShtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G (dualNumberProj F R) r
    let eps : GlobalDisc F H (DualNumber R) :=
      GlobalDisc.fromParam F H (DualNumber R) (TrivSqZeroExt.inr (1 : R))
    ∃ e : FirstOrderLiftClasses red X ≃
        (adicShtukaDiagram G R).DeformationH1 ((adicShtukaEquivModuli G R r).functor.obj X),
      ∀ (L : FirstOrderLift red X)
        (θ : L.lift.carrier ≃ₗ[GlobalDisc F H (DualNumber R)]
          PullbackModule (GlobalDisc.baseChange F H (dualNumberIncl F R)) X.carrier)
        (b : ∀ x : PlaceIndex F H, Module.End (AdicLocalRing G x.v x.w R)
            (PullbackModule ((adicShtukaDiagram G R).iMap x) X.carrier)),
        (∀ m : X.carrier,
          L.reductionIso.toLinearEquiv
            (PullbackModule.tmul (GlobalDisc.baseChange F H (dualNumberProj F R)) 1
              (θ.symm (PullbackModule.tmul
                (GlobalDisc.baseChange F H (dualNumberIncl F R)) 1 m))) = m) →
        ModuliDiagram.IsPerturbation (D₁ := adicShtukaDiagram G R)
          (D₂ := adicShtukaDiagram G (DualNumber R))
          (GlobalDisc.baseChange F H (dualNumberIncl F R))
          (fun x => AdicLocalRing.baseChange G x.v x.w (dualNumberIncl F R))
          (adicShtukaDiagram_baseChange_i G (dualNumberIncl F R))
          (adicShtukaDiagram_baseChange_s G (dualNumberIncl F R))
          eps ((adicShtukaEquivModuli G R r).functor.obj X)
          ((adicShtukaEquivModuli G (DualNumber R) r).functor.obj L.lift) θ b →
        e (Quotient.mk (FirstOrderLift.setoid red X) L) = QuotientAddGroup.mk b := by
  obtain ⟨d, l, h⟩ := adicShtuka_dualNumber_legs G R
  let Z := tangentDataOfLegs h
    (adicShtukaDiagram_baseChange_i G (dualNumberProj F R))
    (adicShtukaDiagram_baseChange_s G (dualNumberProj F R))
    (adicShtukaDiagram_baseChange_i G (dualNumberIncl F R))
    (adicShtukaDiagram_baseChange_s G (dualNumberIncl F R))
  let red := AdicShtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G (dualNumberProj F R) r
  let E := adicShtukaEquivModuli.{uF, uH, uR, max uH uR uM} G (DualNumber R) r
  let E₀ := adicShtukaEquivModuli.{uF, uH, uR, max uH uR uM} G R r
  let red' := ModuliDiagram.pushforward.{_, _, _, _, _, max uH uR uM} _ _ Z.hi Z.hs r
  let t : E.functor ⋙ red' ⟶ red ⋙ E₀.functor :=
    { app := fun _ => 𝟙 _
      naturality := by intro Y Y' f; apply HomotopyEqualizer.Hom.ext; rfl }
  obtain ⟨T, hT⟩ := transport_lift_classes red red' E E₀ t X
  obtain ⟨U, hU⟩ := firstOrder_H1.{max uH uR, uM, _, _, _} Z (E₀.functor.obj X)
  refine ⟨T.trans U, fun L θ b hθ hb => ?_⟩
  let L' : FirstOrderLift red' (E₀.functor.obj X) :=
    ⟨E.functor.obj L.lift, t.app L.lift ≫ E₀.functor.map L.reductionIso⟩
  exact (congrArg U (hT L)).trans (hU L' θ b hθ hb)

/-- Paper: Complete IV.2.2.3–IV.2.2.4, Proposition IV.2.2.3.1 (`sht:tangent`), pp. 415–416
(fixed-arithmetic-disc version, `H^0`). The isomorphism sends `1 + εu` to `u`. -/
theorem fixedShtuka_firstOrder_H0.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : FixedShtuka.{uF, uH, uR, max uH uR uM} G R r)
    (L : FirstOrderLift (FixedShtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G
      (dualNumberProj F R) r) X) :
    let eps : FixedGlobalDisc F H (DualNumber R) :=
      Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))
        (TrivSqZeroExt.inr (1 : R))
    let red₁ (m : L.lift.obj.carrier) : X.obj.carrier :=
      (show PullbackModule (FixedGlobalDisc.baseChange F H (dualNumberProj F R))
          L.lift.obj.carrier ≃ₗ[FixedGlobalDisc F H R] X.obj.carrier from L.reductionIso.hom)
      (PullbackModule.tmul (FixedGlobalDisc.baseChange F H (dualNumberProj F R)) 1 m)
    ∃ e : InfinitesimalAut (FixedShtuka.pullback G (dualNumberProj F R) r) L.lift ≃*
        Multiplicative ((fixedShtukaDiagram G R).DeformationH0 X),
      ∀ (φ : InfinitesimalAut (FixedShtuka.pullback G (dualNumberProj F R) r) L.lift)
        (m n : L.lift.obj.carrier),
        red₁ n = (Multiplicative.toAdd (e φ)).val (red₁ m) →
          (show L.lift.obj.carrier ≃ₗ[FixedGlobalDisc F H (DualNumber R)] L.lift.obj.carrier
            from φ.hom.hom) m = m + eps • n := by
  obtain ⟨d, dL, h⟩ := fixedShtuka_dualNumber_legs G R
  have heI (x : PunctureIndex F H) := h.i_comm x (TrivSqZeroExt.inr 1)
  have heS (x : PunctureIndex F H) := h.s_comm x (TrivSqZeroExt.inr 1)
  simp only [d.epsilon_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero,
    map_one, TrivSqZeroExt.inl_zero, zero_add, (dL _).epsilon_apply] at heI heS
  obtain ⟨E, hE⟩ := firstOrder_H0
    (hi := fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj F R))
    (hs := fixedPuncturedDisc_baseChange_comm_s G (dualNumberProj F R)) L d dL heI heS
  refine ⟨E, fun φ m n hn => hE φ m n ?_⟩
  exact (moduleRed_apply L.reductionIso.hom n).trans
    (hn.trans (congrArg (Multiplicative.toAdd (E φ)).val (moduleRed_apply L.reductionIso.hom m).symm))

/-- Paper: Complete IV.2.2.3–IV.2.2.4, Proposition IV.2.2.3.1 (`sht:tangent`), pp. 415–416
(fixed-arithmetic-disc version, `H^1`). The class with comparisons `(1 + εb_x) α_x` in a
compatible trivialization goes to the cohomology class of `b`. -/
theorem fixedShtuka_firstOrder_H1.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type uR) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : FixedShtuka.{uF, uH, uR, max uH uR uM} G R r) :
    let red := FixedShtuka.pullback.{uF, uH, uR, uR, max uH uR uM} G (dualNumberProj F R) r
    let eps : FixedGlobalDisc F H (DualNumber R) :=
      Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))
        (TrivSqZeroExt.inr (1 : R))
    ∃ e : FirstOrderLiftClasses red X ≃ (fixedShtukaDiagram G R).DeformationH1 X,
      ∀ (L : FirstOrderLift red X)
        (θ : L.lift.obj.carrier ≃ₗ[FixedGlobalDisc F H (DualNumber R)]
          PullbackModule (FixedGlobalDisc.baseChange F H (dualNumberIncl F R)) X.obj.carrier)
        (b : ∀ x : PunctureIndex F H,
          Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
            (PullbackModule ((fixedShtukaDiagram G R).iMap x) X.obj.carrier)),
        (∀ m : X.obj.carrier,
          (show PullbackModule (FixedGlobalDisc.baseChange F H (dualNumberProj F R))
              L.lift.obj.carrier ≃ₗ[FixedGlobalDisc F H R] X.obj.carrier from L.reductionIso.hom)
            (PullbackModule.tmul (FixedGlobalDisc.baseChange F H (dualNumberProj F R)) 1
              (θ.symm (PullbackModule.tmul
                (FixedGlobalDisc.baseChange F H (dualNumberIncl F R)) 1 m))) = m) →
        ModuliDiagram.IsPerturbation (D₁ := fixedShtukaDiagram G R)
          (D₂ := fixedShtukaDiagram G (DualNumber R))
          (FixedGlobalDisc.baseChange F H (dualNumberIncl F R))
          (fun x => FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) (dualNumberIncl F R))
          (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl F R))
          (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl F R)) eps X L.lift θ b →
        e (Quotient.mk (FirstOrderLift.setoid red X) L) = QuotientAddGroup.mk b := by
  obtain ⟨d, l, h⟩ := fixedShtuka_dualNumber_legs G R
  let Z := tangentDataOfLegs h
    (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj F R))
    (fixedPuncturedDisc_baseChange_comm_s G (dualNumberProj F R))
    (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl F R))
    (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl F R))
  exact firstOrder_H1.{max uH uR, uM, _, _, _} Z X

end PropTangent

end Masullo.PartIV.Shtukas
