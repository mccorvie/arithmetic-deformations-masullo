module
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Augment
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Tactic.Module

/-!
# Multiplication on an injective resolution and a shifted resolution of the quotient

Paper: Complete Theorem I.3.5.3.2, p. 103. An auxiliary construction in an abelian
category, used to compare torsion étale cochains with cochains for a finer topology.
Suppose `m` is injective on `Z` with quotient `Q`. Given injective resolutions `I` of `Z`
and `J` of `Q`, there is an extension of `I` by `J` placed one degree higher, and a
homotopy equivalence from `I` to it which covers multiplication by `m` on `I`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
universe v w

variable {A : Type w} [Category.{v} A] [Abelian A]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A complex placed one degree higher, with
zero in degree zero. -/
@[expose] public def shifted (K : CochainComplex A ℕ) : CochainComplex A ℕ :=
  CochainComplex.augment K (0 : (0 : A) ⟶ K.X 0) zero_comp

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The terms of the shifted complex are injective
when the original terms are. -/
public theorem shifted_injective (K : CochainComplex A ℕ) [∀ n, Injective (K.X n)] (n : ℕ) :
    Injective ((shifted K).X n) := by
  cases n with
  | zero => exact inferInstanceAs (Injective (0 : A))
  | succ n => exact inferInstanceAs (Injective (K.X n))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The differentials of the shifted complex are
the original differentials. -/
public theorem shifted_d_succ (K : CochainComplex A ℕ) (n : ℕ) :
    (shifted K).d (n + 1) (n + 2) = K.d n (n + 1) :=
  CochainComplex.augment_d_succ_succ _ _ _ _ _

section Twist
variable (I K : CochainComplex A ℕ) (t : (n : ℕ) → (I.X n ⟶ K.X (n + 1)))

private def tw (n : ℕ) : I.X n ⊞ K.X n ⟶ I.X (n + 1) ⊞ K.X (n + 1) :=
  biprod.desc (biprod.lift (I.d n (n + 1)) (t n)) (biprod.lift 0 (K.d n (n + 1)))

private theorem tw_sq
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0)
    (n : ℕ) : tw I K t n ≫ tw I K t (n + 1) = 0 := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [tw, biprod.lift_desc, ht]

private def twist
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0) : CochainComplex A ℕ :=
  CochainComplex.of (fun n ↦ I.X n ⊞ K.X n) (tw I K t) (tw_sq I K t ht)

private theorem twist_d
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0)
    (n : ℕ) : (twist I K t ht).d n (n + 1) = tw I K t n :=
  CochainComplex.of_d (fun n ↦ I.X n ⊞ K.X n) (tw I K t) n

private theorem inr_tw (n : ℕ) : biprod.inr ≫ tw I K t n = K.d n (n + 1) ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp [tw]

private theorem tw_fst (n : ℕ) : tw I K t n ≫ biprod.fst = biprod.fst ≫ I.d n (n + 1) := by
  apply biprod.hom_ext' <;> simp [tw]

private theorem lift_tw {T : A} (n : ℕ) (x : T ⟶ I.X n) (y : T ⟶ K.X n) :
    biprod.lift x y ≫ tw I K t n =
      biprod.lift (x ≫ I.d n (n + 1)) (x ≫ t n + y ≫ K.d n (n + 1)) := by
  apply biprod.hom_ext <;> simp [tw, biprod.lift_desc]

private def lower
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0) : K ⟶ twist I K t ht where
  f n := (biprod.inr : K.X n ⟶ I.X n ⊞ K.X n)
  comm' := by
    rintro n _ rfl
    rw [twist_d]
    exact inr_tw I K t n

private def upper
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0) : twist I K t ht ⟶ I where
  f n := (biprod.fst : I.X n ⊞ K.X n ⟶ I.X n)
  comm' := by
    rintro n _ rfl
    rw [twist_d]
    exact (tw_fst I K t n).symm

private def splitting
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0)
    (n : ℕ) : (ShortComplex.mk ((lower I K t ht).f n) ((upper I K t ht).f n)
    (biprod.inr_fst)).Splitting where
  r := (biprod.snd : I.X n ⊞ K.X n ⟶ K.X n)
  s := (biprod.inl : I.X n ⟶ I.X n ⊞ K.X n)
  f_r := biprod.inr_snd
  s_g := biprod.inl_fst
  id := (add_comm _ _).trans biprod.total

private theorem twist_exact_iff
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0) (n : ℕ) :
    (twist I K t ht).ExactAt (n + 1) ↔ ∀ ⦃T : A⦄ (x : T ⟶ I.X (n + 1))
      (y : T ⟶ K.X (n + 1)), x ≫ I.d (n + 1) (n + 2) = 0 →
      x ≫ t (n + 1) + y ≫ K.d (n + 1) (n + 2) = 0 →
      ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (a : T' ⟶ I.X n)
        (b : T' ⟶ K.X n), π ≫ x = a ≫ I.d n (n + 1) ∧
          π ≫ y = a ≫ t n + b ≫ K.d n (n + 1) := by
  have key : (ShortComplex.mk (tw I K t n) (tw I K t (n + 1)) (tw_sq I K t ht n)).Exact ↔
      (twist I K t ht).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    refine ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_)
    · exact (Category.id_comp _).trans ((twist_d I K t ht n).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans
        ((twist_d I K t ht (n + 1)).trans (Category.comp_id _).symm)
  rw [← key, ShortComplex.exact_iff_exact_up_to_refinements]
  constructor
  · intro h T x y hx hy
    obtain ⟨T', π, hπ, c, hc⟩ := h (biprod.lift x y) (by
      dsimp only
      rw [lift_tw, hx, hy]
      apply biprod.hom_ext <;> simp)
    dsimp only at c hc
    have e : c = biprod.lift (c ≫ biprod.fst) (c ≫ biprod.snd) := by
      apply biprod.hom_ext <;> simp
    rw [e, lift_tw] at hc
    refine ⟨T', π, hπ, c ≫ biprod.fst, c ≫ biprod.snd, ?_, ?_⟩
    · simpa using congrArg (· ≫ biprod.fst) hc
    · simpa using congrArg (· ≫ biprod.snd) hc
  · intro h T c hc
    dsimp only at c hc
    have e : c = biprod.lift (c ≫ biprod.fst) (c ≫ biprod.snd) := by
      apply biprod.hom_ext <;> simp
    rw [e, lift_tw] at hc
    obtain ⟨T', π, hπ, a, b, ha, hb⟩ := h (c ≫ biprod.fst) (c ≫ biprod.snd)
      (by simpa using congrArg (· ≫ biprod.fst) hc) (by simpa using congrArg (· ≫ biprod.snd) hc)
    refine ⟨T', π, hπ, biprod.lift a b, ?_⟩
    dsimp only
    rw [lift_tw]
    apply biprod.hom_ext <;> simp [ha, hb]

variable (m : ℕ) (s : (n : ℕ) → (I.X n ⟶ K.X n))

private theorem comp_lift {S T B C : A} (f : S ⟶ T) (x : T ⟶ B) (y : T ⟶ C) :
    f ≫ biprod.lift x y = biprod.lift (f ≫ x) (f ≫ y) := by
  apply biprod.hom_ext <;> simp

private def cross
    (ht : ∀ n, I.d n (n + 1) ≫ t (n + 1) + t n ≫ K.d (n + 1) (n + 2) = 0)
    (hs : ∀ n, m • t n + s n ≫ K.d n (n + 1) = I.d n (n + 1) ≫ s (n + 1)) : I ⟶ twist I K t ht where
  f n := (biprod.lift (m • 𝟙 _) (s n) : I.X n ⟶ I.X n ⊞ K.X n)
  comm' := by
    rintro n _ rfl
    rw [twist_d]
    refine (lift_tw I K t n _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    congr 1
    · simp
    · simpa using hs n

end Twist

section Resolution
variable {Z Q : A} (I : InjectiveResolution Z) (J : InjectiveResolution Q) (m : ℕ) (q : Z ⟶ Q)

private def tt (n : ℕ) : I.cocomplex.X n ⟶ (shifted J.cocomplex).X (n + 1) :=
  ((-1 : ℤ) ^ n • (InjectiveResolution.desc q J I).f n : I.cocomplex.X n ⟶ J.cocomplex.X n)

private theorem shifted_d (n : ℕ) : (shifted J.cocomplex).d (n + 1) (n + 2) =
    J.cocomplex.d n (n + 1) := shifted_d_succ _ _

private theorem tt_comm (n : ℕ) : I.cocomplex.d n (n + 1) ≫ tt I J q (n + 1) +
    tt I J q n ≫ (shifted J.cocomplex).d (n + 1) (n + 2) = 0 := by
  rw [shifted_d]
  change I.cocomplex.d n (n + 1) ≫ ((-1 : ℤ) ^ (n + 1) • (InjectiveResolution.desc q J I).f (n+1)) +
    ((-1 : ℤ) ^ n • (InjectiveResolution.desc q J I).f n) ≫ J.cocomplex.d n (n + 1) = 0
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, HomologicalComplex.Hom.comm, pow_succ]
  module

private theorem null (w : (m • 𝟙 Z) ≫ q = 0)
    : Nonempty (Homotopy (m • InjectiveResolution.desc q J I) 0) := by
  refine ⟨InjectiveResolution.descHomotopy (0 : Z ⟶ Q) _ _ ?_ ?_⟩
  · rw [Preadditive.comp_nsmul, InjectiveResolution.desc_commutes, ← Preadditive.nsmul_comp,
      ← Functor.map_nsmul]
    congr 2
    simpa using w
  · simp

private def ss (h : Homotopy (m • InjectiveResolution.desc q J I) 0) :
    ∀ n, I.cocomplex.X n ⟶ (shifted J.cocomplex).X n
  | 0 => 0
  | n + 1 => ((-1 : ℤ) ^ n • h.hom (n + 1) n : I.cocomplex.X (n + 1) ⟶ J.cocomplex.X n)

private theorem ss_comm (h : Homotopy (m • InjectiveResolution.desc q J I) 0) (n : ℕ) :
    m • tt I J q n + ss I J m q h n ≫ (shifted J.cocomplex).d n (n + 1) =
      I.cocomplex.d n (n + 1) ≫ ss I J m q h (n + 1) := by
  have e := h.comm n
  cases n with
  | zero =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex] at e
    simp only [HomologicalComplex.zero_f, add_zero, HomologicalComplex.nsmul_f_apply] at e
    have e' : m • ((-1 : ℤ) ^ 0 • (InjectiveResolution.desc q J I).f 0) =
      I.cocomplex.d 0 1 ≫ ((-1 : ℤ) ^ 0 • h.hom 1 0) := by simpa using e
    refine Eq.trans ?_ e'
    refine (congrArg (m • tt I J q 0 + ·) zero_comp).trans (add_zero _)
  | succ n =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at e
    simp only [HomologicalComplex.zero_f, add_zero, HomologicalComplex.nsmul_f_apply] at e
    rw [shifted_d]
    change m • ((-1 : ℤ) ^ (n + 1) • (InjectiveResolution.desc q J I).f (n + 1)) +
      ((-1 : ℤ) ^ n • h.hom (n + 1) n) ≫ J.cocomplex.d n (n + 1) =
      I.cocomplex.d (n + 1) (n + 2) ≫ ((-1 : ℤ) ^ (n + 1) • h.hom (n + 2) (n + 1))
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_comm m, e, pow_succ]
    module

private abbrev ff : CochainComplex A ℕ :=
  twist I.cocomplex (shifted J.cocomplex) (tt I J q) (tt_comm I J q)

private def th (h : Homotopy (m • InjectiveResolution.desc q J I) 0) : I.cocomplex ⟶ ff I J q :=
  cross _ _ _ m (ss I J m q h) (tt_comm I J q) (ss_comm I J m q h)

private theorem tt_zero : I.ι.f 0 ≫ tt I J q 0 = (q ≫ J.ι.f 0 : _ ⟶ J.cocomplex.X 0) := by
  change I.ι.f 0 ≫ ((-1 : ℤ) ^ 0 • (InjectiveResolution.desc q J I).f 0) = _
  rw [pow_zero, one_smul]
  exact InjectiveResolution.desc_commutes_zero q J I

private theorem ff_exact (w : (m • 𝟙 Z) ≫ q = 0)
    (hq : (ShortComplex.mk _ q w).ShortExact) (n : ℕ) : (ff I J q).ExactAt (n + 1) := by
  refine (twist_exact_iff _ _ _ _ _).mpr ?_
  intro T x y hx hy
  obtain ⟨T₁, π₁, h₁, a, ha⟩ := (I.exact_succ n).exact_up_to_refinements x hx
  dsimp only at ha
  have hb : (π₁ ≫ y - a ≫ tt I J q n) ≫ (shifted J.cocomplex).d (n + 1) (n + 2) = 0 := by
    have e₁ := congrArg (π₁ ≫ ·) hy
    have e₂ := congrArg (a ≫ ·) (tt_comm I J q n)
    simp only [Preadditive.comp_add, comp_zero, ← Category.assoc] at e₁ e₂
    rw [ha] at e₁
    rw [Preadditive.sub_comp, sub_eq_zero]
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact add_left_cancel (e₁.trans e₂.symm)
  cases n with
  | zero =>
    rw [shifted_d] at hb
    obtain ⟨T₂, π₂, h₂, z, hz⟩ := J.exact₀.exact_up_to_refinements
      (π₁ ≫ y - a ≫ tt I J q 0 : T₁ ⟶ J.cocomplex.X 0) hb
    have := hq.epi_g
    obtain ⟨T₃, π₃, h₃, z', hz'⟩ := surjective_up_to_refinements_of_epi q z
    refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ π₂ ≫ a + z' ≫ I.ι.f 0, 0, ?_, ?_⟩
    · simp only [Category.assoc, ha, Preadditive.add_comp, I.ι_f_zero_comp_complex_d, comp_zero,
        add_zero]
    · have e : z' ≫ I.ι.f 0 ≫ tt I J q 0 = π₃ ≫ π₂ ≫ (π₁ ≫ y - a ≫ tt I J q 0) := by
        refine (congrArg (z' ≫ ·) (tt_zero I J q)).trans ?_
        refine Eq.trans ?_ (congrArg (π₃ ≫ ·) hz.symm)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ J.ι.f 0) hz'.symm).trans (Category.assoc _ _ _))
      simp only [Preadditive.add_comp, Category.assoc, e, zero_comp, Preadditive.comp_sub]
      abel
  | succ n =>
    rw [shifted_d] at hb
    obtain ⟨T₂, π₂, h₂, c, hc⟩ := (J.exact_succ n).exact_up_to_refinements
      (π₁ ≫ y - a ≫ tt I J q (n + 1) : T₁ ⟶ J.cocomplex.X (n + 1)) hb
    refine ⟨T₂, π₂ ≫ π₁, inferInstance, π₂ ≫ a, c, by simp [ha], ?_⟩
    rw [shifted_d]
    have hc' : π₂ ≫ (π₁ ≫ y - a ≫ tt I J q (n + 1)) = c ≫ J.cocomplex.d n (n + 1) := hc
    refine Eq.trans ?_ (congrArg ((π₂ ≫ a) ≫ tt I J q (n + 1) + ·) hc')
    simp only [Category.assoc, Preadditive.comp_sub]
    abel

private instance ff_injective (n : ℕ) : Injective ((ff I J q).X n) := by
  have := shifted_injective J.cocomplex n
  exact inferInstanceAs (Injective (I.cocomplex.X n ⊞ (shifted J.cocomplex).X n))

private theorem th_fst (h : Homotopy (m • InjectiveResolution.desc q J I) 0) :
    th I J m q h ≫ upper _ _ _ _ = m • 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (biprod.lift_fst _ _).trans (by simp)

private theorem quasi_zero (w : (m • 𝟙 Z) ≫ q = 0)
    (hq : (ShortComplex.mk _ q w).ShortExact)
    (h : Homotopy (m • InjectiveResolution.desc q J I) 0) :
    QuasiIsoAt (I.ι ≫ th I J m q h) 0 := by
  have hm : Mono (m • 𝟙 Z) := hq.mono_f
  have ef : (I.ι ≫ th I J m q h).f 0 ≫ (upper I.cocomplex _ _ (tt_comm I J q)).f 0 =
      (m • 𝟙 Z) ≫ I.ι.f 0 := by
    rw [← HomologicalComplex.comp_f, Category.assoc, th_fst]
    simp
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · constructor
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro T c hc
      change T ⟶ I.cocomplex.X 0 ⊞ (shifted J.cocomplex).X 0 at c
      have hc' : c ≫ tw _ _ (tt I J q) 0 = 0 :=
        (congrArg (c ≫ ·) (twist_d _ _ _ (tt_comm I J q) _).symm).trans hc
      have hK : IsZero ((shifted J.cocomplex).X 0) := isZero_zero A
      have e : c = biprod.lift (c ≫ biprod.fst) 0 := by
        apply biprod.hom_ext
        · simp
        · exact hK.eq_of_tgt _ _
      rw [e, lift_tw] at hc'
      have h₁ : (c ≫ biprod.fst) ≫ I.cocomplex.d 0 1 = 0 := by
        simpa using congrArg (· ≫ biprod.fst) hc'
      have h₂ : (c ≫ biprod.fst) ≫ tt I J q 0 = 0 := by
        simpa using congrArg (· ≫ biprod.snd) hc'
      obtain ⟨T₁, π₁, _, z, hz⟩ := I.exact₀.exact_up_to_refinements _ h₁
      dsimp only at z hz
      have hq' : z ≫ q = 0 := by
        rw [← cancel_mono (J.ι.f 0), zero_comp, Category.assoc]
        refine (congrArg (z ≫ ·) (tt_zero I J q)).symm.trans ?_
        have h₃ : (π₁ ≫ c ≫ biprod.fst) ≫ tt I J q 0 = 0 := by
          rw [Category.assoc, h₂, comp_zero]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tt I J q 0) hz.symm).trans h₃)
      obtain ⟨T₂, π₂, _, z', hz'⟩ := hq.exact.exact_up_to_refinements z hq'
      dsimp only at z' hz'
      refine ⟨T₂, π₂ ≫ π₁, inferInstance, z', ?_⟩
      refine biprod.hom_ext _ _ ?_ (hK.eq_of_tgt _ _)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (z' ≫ ·) ef)).symm
      have fin : (π₂ ≫ π₁) ≫ (c ≫ biprod.fst) = z' ≫ (m • 𝟙 Z) ≫ I.ι.f 0 := by
        rw [Category.assoc, hz, ← Category.assoc, hz', Category.assoc]
      exact (Category.assoc _ _ _).trans fin
    · refine @mono_of_mono _ _ _ _ _ _ ((upper I.cocomplex _ _ (tt_comm I J q)).f 0) ?_
      change Mono ((I.ι ≫ th I J m q h).f 0 ≫ (upper I.cocomplex _ _ (tt_comm I J q)).f 0)
      rw [ef]
      infer_instance
  · simp
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 Z 1 one_ne_zero).eq_of_tgt _ _
  · simp

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Multiplication by `m` on an injective
resolution `I` of `Z` factors as a homotopy equivalence followed by a termwise split
surjection, whose kernel is an injective resolution of `Z / m` placed one degree higher. -/
public theorem exists_twist (w : (m • 𝟙 Z) ≫ q = 0)
    (hq : (ShortComplex.mk _ q w).ShortExact) : ∃ (F : CochainComplex A ℕ)
    (k : shifted J.cocomplex ⟶ F)
    (r : F ⟶ I.cocomplex) (e : HomotopyEquiv I.cocomplex F), e.hom ≫ r = m • 𝟙 _ ∧
    ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting := by
  obtain ⟨h⟩ := null I J m q w
  have hz := quasi_zero I J m q w hq h
  let P : InjectiveResolution Z :=
    { cocomplex := ff I J q
      ι := I.ι ≫ th I J m q h
      quasiIso := ⟨fun n ↦ by
        cases n with
        | zero => exact hz
        | succ n =>
          rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
          exact ff_exact I J m q w hq n⟩ }
  let e := InjectiveResolution.homotopyEquiv I P
  have g : Homotopy e.hom (th I J m q h) :=
    InjectiveResolution.descHomotopy (𝟙 Z) (I := I) (J := P) _ _ (by simp [e]) (by simp [P])
  refine ⟨ff I J q, lower _ _ _ _, upper _ _ _ _,
    { hom := th I J m q h
      inv := e.inv
      homotopyHomInvId := (g.symm.compRight e.inv).trans e.homotopyHomInvId
      homotopyInvHomId := (g.symm.compLeft e.inv).trans e.homotopyInvHomId }, th_fst I J m q h,
    fun n ↦ ⟨biprod.inr_fst, ⟨splitting _ _ _ _ n⟩⟩⟩

end Resolution

end Masullo.Complete.BettiLattices.FormalGluing.Support
