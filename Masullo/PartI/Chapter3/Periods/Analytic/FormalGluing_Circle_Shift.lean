module
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Extension classes from an acyclic resolution with shifted cohomology

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `T` be a complex in nonnegative degrees whose only
cohomology is `H¹`. Splicing the short exact sequences of cycles gives a class in
`Extⁿ(Zⁿ⁺¹(T), H¹(T))`. If an exact functor `F` takes the terms of `T` to objects without higher
extensions from `P`, composition with this class identifies `Extⁿ(P, F H¹(T))` with the quotient
of `Hom(P, F Zⁿ⁺¹(T))` by `Hom(P, F Tⁿ)`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex
universe w w' v v' u u'

section Splice
variable {A : Type u} [Category.{v} A] [Abelian A] (T : CochainComplex A ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every cohomology object of `T` vanishes except the
one in degree one. -/
@[expose] public def OnlyFirst : Prop := T.ExactAt 0 ∧ ∀ i, T.ExactAt (i + 2)

variable {T}

private theorem cycles_zero (i : ℕ) : T.iCycles i ≫ T.toCycles i (i + 1) = 0 := by
  rw [← cancel_mono (T.iCycles (i + 1)), Category.assoc, toCycles_i, iCycles_d, zero_comp]

private theorem cycles_exact {i : ℕ} (h : T.ExactAt (i + 1)) :
    (ShortComplex.mk (T.iCycles i) (T.toCycles i (i + 1)) (cycles_zero i)).ShortExact := by
  have he : Epi (T.toCycles i (i + 1)) := by
    refine Preadditive.epi_of_cancel_zero _ fun {W} k hk ↦ ?_
    have hc := T.homologyIsCokernel i (i + 1) (CochainComplex.prev_nat_succ i)
    have hd : T.homologyπ (i + 1) ≫ hc.desc (CokernelCofork.ofπ k hk) = k :=
      hc.fac (CokernelCofork.ofπ k hk) WalkingParallelPair.one
    rw [← hd, h.isZero_homology.eq_of_src (hc.desc _) 0, comp_zero]
  refine ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {W} k hk ↦ ?_)⟩
  refine ⟨T.liftCycles k (i + 1) (CochainComplex.next ℕ i) ?_, T.liftCycles_i _ _ _ _⟩
  dsimp only at k hk
  rw [← T.toCycles_i i (i + 1), ← Category.assoc, hk, zero_comp]

private theorem first_exact (h : T.ExactAt 0) :
    (ShortComplex.mk (T.toCycles 0 1) (T.homologyπ 1)
      (T.toCycles_comp_homologyπ 0 1)).ShortExact := by
  have hz : T.iCycles 0 = 0 := by
    have : IsIso (T.homologyπ 0) := T.isIso_homologyπ _ 0 rfl (T.shape _ _ (by simp))
    exact (h.isZero_homology.of_iso (asIso (T.homologyπ 0))).eq_of_src _ _
  have hm : Mono (T.toCycles 0 1 ≫ T.iCycles 1) := by
    rw [toCycles_i]
    refine Preadditive.mono_of_cancel_zero _ fun {W} k hk ↦ ?_
    rw [← T.liftCycles_i k 1 (CochainComplex.next ℕ 0) hk, hz, comp_zero]
  have hm' : Mono (T.toCycles 0 1) := mono_of_mono (T.toCycles 0 1) (T.iCycles 1)
  exact ⟨ShortComplex.exact_of_g_is_cokernel _
    (T.homologyIsCokernel 0 1 (CochainComplex.prev_nat_succ 0))⟩

variable [HasExt.{w} A]

/-- The spliced class ending at the cycles of degree one. -/
private def splice (hT : OnlyFirst T) : ∀ n : ℕ, Ext.{w} (T.cycles (n + 1)) (T.cycles 1) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (cycles_exact (hT.2 n)).extClass.comp (splice hT n) (add_comm 1 n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The class of `T` in `Extⁿ(Zⁿ⁺¹(T), H¹(T))`. -/
public def shiftClass (hT : OnlyFirst T) (n : ℕ) : Ext.{w} (T.cycles (n + 1)) (T.homology 1) n :=
  (splice hT n).comp (Ext.mk₀ (T.homologyπ 1)) (add_zero n)

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (P : B)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. No term of `F T` has higher extensions from `P`. -/
@[expose] public def TermsAcyclic (T : CochainComplex A ℕ) : Prop :=
  ∀ i j, Subsingleton (Ext.{w'} P (F.obj (T.X i)) (j + 1))

variable {F P}

private theorem map_exact {X₁ X₂ X₃ : A} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {z : f ≫ g = 0}
    (hS : (ShortComplex.mk f g z).ShortExact) : ∃ (z' : F.map f ≫ F.map g = 0)
      (hS' : (ShortComplex.mk (F.map f) (F.map g) z').ShortExact),
        hS.extClass.mapExactFunctor F = (hS'.extClass : Ext.{w'} (F.obj X₃) (F.obj X₁) 1) :=
  ⟨((ShortComplex.mk f g z).map F).zero, hS.map_of_exact F, Ext.mapExactFunctor_extClass F hS⟩

section Step
variable {X₁ X₂ X₃ : B} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}

private theorem step_bijective {z : f ≫ g = 0} (hS : (ShortComplex.mk f g z).ShortExact)
    (h : ∀ j, Subsingleton (Ext.{w'} P X₂ (j + 1))) (k : ℕ) :
    Function.Bijective (fun y : Ext.{w'} P X₃ (k + 1) ↦ y.comp hS.extClass rfl) := by
  constructor
  · refine (injective_iff_map_eq_zero ((AddMonoidHom.mk' (fun y : Ext.{w'} P X₃ (k + 1) ↦
      y.comp hS.extClass rfl) fun _ _ ↦ Ext.add_comp _ _ _ _))).mpr fun y e ↦ ?_
    obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ P hS y rfl e
    rw [← ht, (h k).elim t 0, Ext.zero_comp]
  · intro x
    exact Ext.covariant_sequence_exact₁ P hS x ((h (k + 1)).elim _ _) rfl

private theorem step_zero {z : f ≫ g = 0} (hS : (ShortComplex.mk f g z).ShortExact)
    (h : ∀ j, Subsingleton (Ext.{w'} P X₂ (j + 1))) :
    Function.Surjective (fun y : P ⟶ X₃ ↦ (Ext.mk₀.{w'} y).comp hS.extClass (zero_add 1)) ∧
      ∀ y : P ⟶ X₃, (Ext.mk₀.{w'} y).comp hS.extClass (zero_add 1) = 0 ↔
        ∃ t : P ⟶ X₂, t ≫ g = y := by
  refine ⟨fun x ↦ ?_, fun y ↦ ⟨fun e ↦ ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ P hS x ((h 0).elim _ _) (zero_add 1)
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    exact ⟨y, hy⟩
  · obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ P hS _ (zero_add 1) e
    obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective _ _).surjective t
    exact ⟨t, (Ext.mk₀_bijective _ _).injective (by rw [← ht, Ext.mk₀_comp_mk₀])⟩
  · rintro ⟨t, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

private theorem last_surjective {z : f ≫ g = 0} (hS : (ShortComplex.mk f g z).ShortExact)
    (h : ∀ j, Subsingleton (Ext.{w'} P X₁ (j + 1))) (k : ℕ) :
    Function.Surjective (fun y : Ext.{w'} P X₂ k ↦ y.comp (Ext.mk₀ g) (add_zero k)) :=
  fun x ↦ Ext.covariant_sequence_exact₃ P hS x rfl ((h k).elim _ _)

private theorem last_injective {z : f ≫ g = 0} (hS : (ShortComplex.mk f g z).ShortExact)
    (h : ∀ j, Subsingleton (Ext.{w'} P X₁ (j + 1))) (k : ℕ) :
    Function.Injective (fun y : Ext.{w'} P X₂ (k + 1) ↦
      y.comp (Ext.mk₀ g) (add_zero (k + 1))) := by
  refine (injective_iff_map_eq_zero ((AddMonoidHom.mk' (fun y : Ext.{w'} P X₂ (k + 1) ↦
    y.comp (Ext.mk₀ g) (add_zero (k + 1))) fun _ _ ↦ Ext.add_comp _ _ _ _))).mpr fun y e ↦ ?_
  obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₂ P hS y e
  rw [← ht, (h k).elim t 0, Ext.zero_comp]

end Step

private theorem splice_bijective (hT : OnlyFirst T) (ha : TermsAcyclic.{w'} F P T)
    (n : ℕ) : ∀ (k l : ℕ) (h : k + 1 + n = l), Function.Bijective
    (fun y : Ext.{w'} P (F.obj (T.cycles (n + 1))) (k + 1) ↦
      y.comp ((splice hT n).mapExactFunctor F) h) := by
  induction n with
  | zero =>
    rintro k _ rfl
    convert Function.bijective_id using 1
    funext y
    rw [splice, Ext.mapExactFunctor_mk₀, F.map_id]
    exact Ext.comp_mk₀_id y
  | succ n ih =>
    intro k l h
    obtain ⟨_, hS, e⟩ := map_exact (F := F) (cycles_exact (hT.2 n))
    have b := (ih (k + 1) l (by lia)).comp (step_bijective (P := P) hS (ha (n + 1)) k)
    convert b using 1
    funext y
    rw [splice, Ext.mapExactFunctor_comp, e]
    exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

private theorem class_succ (hT : OnlyFirst T) (n : ℕ) : shiftClass hT (n + 1) =
    (cycles_exact (hT.2 n)).extClass.comp (shiftClass hT n) (add_comm 1 n) := by
  rw [shiftClass, splice, shiftClass]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

private theorem class_bijective (hT : OnlyFirst T) (ha : TermsAcyclic.{w'} F P T)
    (n k l : ℕ) (h : k + 1 + n = l) : Function.Bijective
    (fun y : Ext.{w'} P (F.obj (T.cycles (n + 1))) (k + 1) ↦
      y.comp ((shiftClass hT n).mapExactFunctor F) h) := by
  obtain ⟨_, h₁, _⟩ := map_exact (F := F) (first_exact hT.1)
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨k + n, by lia⟩
  have b := Function.Bijective.comp
    ⟨last_injective (P := P) h₁ (ha 0) l, last_surjective (P := P) h₁ (ha 0) (l + 1)⟩
    (splice_bijective hT ha n k (l + 1) h)
  convert b using 1
  funext y
  rw [shiftClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every class in `Extⁿ(P, F H¹(T))` comes from a map
to the cycles of degree `n + 1`, and two maps give the same class exactly when they differ by a
coboundary. -/
public theorem shift_spec (hT : OnlyFirst T) (ha : TermsAcyclic.{w'} F P T) (n : ℕ) :
    Function.Surjective (fun y : P ⟶ F.obj (T.cycles (n + 1)) ↦
      (Ext.mk₀.{w'} y).comp ((shiftClass hT n).mapExactFunctor F) (zero_add n)) ∧
    ∀ y : P ⟶ F.obj (T.cycles (n + 1)),
      (Ext.mk₀.{w'} y).comp ((shiftClass hT n).mapExactFunctor F) (zero_add n) = 0 ↔
        ∃ t : P ⟶ F.obj (T.X n), t ≫ F.map (T.toCycles n (n + 1)) = y := by
  cases n with
  | zero =>
    obtain ⟨z, h₁, _⟩ := map_exact (F := F) (first_exact hT.1)
    have e (y : P ⟶ F.obj (T.cycles 1)) :
        (Ext.mk₀.{w'} y).comp ((shiftClass hT 0).mapExactFunctor F) (zero_add 0) =
          Ext.mk₀ (y ≫ F.map (T.homologyπ 1)) := by
      rw [shiftClass, splice, Ext.mk₀_comp_mk₀, Category.id_comp, Ext.mapExactFunctor_mk₀,
        Ext.mk₀_comp_mk₀]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := last_surjective h₁ (ha 0) 0 x
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
      exact ⟨y, (e y).trans ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)⟩
    · rw [e, Ext.mk₀_eq_zero_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have := h₁.mono_f
        exact ⟨h₁.exact.lift y h, h₁.exact.lift_f y h⟩
      · rintro ⟨t, rfl⟩
        rw [Category.assoc, z, comp_zero]
  | succ n =>
    obtain ⟨_, hS, c⟩ := map_exact (F := F) (cycles_exact (hT.2 n))
    obtain ⟨s, k⟩ := step_zero (P := P) hS (ha (n + 1))
    have b := class_bijective (F := F) hT ha n 0 (n + 1) (by lia)
    have e (y : P ⟶ F.obj (T.cycles (n + 2))) :
        (Ext.mk₀.{w'} y).comp ((shiftClass hT (n + 1)).mapExactFunctor F) (zero_add (n + 1)) =
          ((Ext.mk₀.{w'} y).comp hS.extClass (zero_add 1)).comp
            ((shiftClass hT n).mapExactFunctor F) (by lia) := by
      rw [class_succ, Ext.mapExactFunctor_comp, c]
      exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := b.surjective x
      obtain ⟨y, rfl⟩ := s a
      exact ⟨y, e y⟩
    · refine Iff.trans ?_ (k y)
      rw [e]
      refine ⟨fun h ↦ b.injective (h.trans (Ext.zero_comp _ _ _ _ _).symm), fun h ↦ ?_⟩
      exact (congrArg (fun a ↦ Ext.comp a ((shiftClass hT n).mapExactFunctor F) (by lia)) h).trans
        (Ext.zero_comp _ _ _ _ _)

/-- The initial projection and the successor equation of the spliced class. -/
public theorem shiftClass_equations (h : OnlyFirst T) :
    shiftClass.{w} h 0 = Ext.mk₀ (T.homologyπ 1) ∧ ∀ n : ℕ,
    ∃ (z : T.iCycles (n+1) ≫ T.toCycles (n+1) (n+2) = 0)
      (s : (ShortComplex.mk _ _ z).ShortExact),
      shiftClass.{w} h (n+1) = s.extClass.comp (shiftClass h n) (add_comm 1 n) :=
  ⟨(Ext.mk₀_comp_mk₀ (𝟙 (T.cycles 1)) (T.homologyπ 1)).trans
    (congrArg Ext.mk₀ (Category.id_comp _)), fun n ↦ ⟨_, cycles_exact (h.2 n), class_succ h n⟩⟩

end Splice
end Masullo.Complete.BettiLattices.FormalGluing
