module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tate
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Tower_Imports

/-! Passage from finite-level Tate coordinates to the completed cochains in
Complete (III.4.5.2.3), p. 345. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits Opposite

attribute [local instance] HasDerivedCategory.standard

section
variable {V A : Type*} [CommRing V] [AddCommGroup A] [Module V A]

private theorem congr_iff (t : V) (n : ℕ) (x y : A) :
    x ≡ y [SMOD (Ideal.span {t} ^ n • (⊤ : Submodule V A))] ↔
      ∃ z : A, x - y = t ^ n • z := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨z, _, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, Submodule.mem_top, h.symm⟩⟩

private theorem eq_of_congr (t : V) [IsAdicComplete (Ideal.span {t}) A] (x y : A)
    (h : ∀ n : ℕ, ∃ z : A, x - y = t ^ (n+1) • z) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr
  rintro (_|n) <;> rw [congr_iff]
  · exact ⟨_ - _, by rw [pow_zero, one_smul]⟩
  · exact h n

end

section
variable {V A : Type} [CommRing V] [AddCommGroup A] [Module V A]
/-- The completion along an extended principal ideal is complete over the scalar ring. -/
theorem completeExtendedIdeal {T : Type} [CommRing T] [Algebra V T] (t : V)
    (J : Ideal T) (hJ : J = Ideal.span {algebraMap V T t}) :
    IsAdicComplete (Ideal.span {t}) (AdicCompletion J T) := by
  apply (IsAdicComplete.map_algebraMap_iff (Ideal.span {t}) _ (S := T)).mp
  rw [Ideal.map_span, Set.image_singleton, ← hJ]
  apply AdicCompletion.isAdicComplete
  rw [hJ]
  exact Submodule.fg_span_singleton _

private theorem ulift_congr_iff (t : V) (n : ℕ) (x y : ULift.{1} A) :
    x ≡ y [SMOD (Ideal.span {(ULift.up t : ULift.{1} V)} ^ n •
      (⊤ : Submodule (ULift.{1} V) (ULift.{1} A)))] ↔
    x.down ≡ y.down [SMOD (Ideal.span {t} ^ n • (⊤ : Submodule V A))] := by
  rw [congr_iff, congr_iff]
  exact ⟨fun ⟨z, h⟩ => ⟨z.down, congrArg ULift.down h⟩,
    fun ⟨z, h⟩ => ⟨ULift.up z, congrArg ULift.up h⟩⟩

/-- Completeness of the coefficient module survives simultaneous universe lift of
the ring and the module. -/
theorem completeUp (t : V) (h : IsAdicComplete (Ideal.span {t}) A) :
    IsAdicComplete (Ideal.span {(ULift.up t : ULift.{1} V)}) (ULift.{1} A) where
  haus' x hx := congrArg ULift.up (h.haus x.down fun n => (ulift_congr_iff t n x 0).mp (hx n))
  prec' f hf := by
    obtain ⟨x, hx⟩ := h.prec (f := fun n => (f n).down) fun {m n} hmn =>
      (ulift_congr_iff t m (f m) (f n)).mp (hf hmn)
    exact ⟨ULift.up x, fun n => (ulift_congr_iff t n _ _).mpr (hx n)⟩

end

section
variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {ι : Type}

private theorem restricted_converges (t : V) [hc : IsAdicComplete (Ideal.span {t}) A]
    (x : ℕ → restrictedFamilies t (fun _ : ι => A))
    (hx : ∀ m n : ℕ, m ≤ n → ∀ i, ∃ z : A, (x m).val i - (x n).val i = t ^ (m+1) • z) :
    ∃ y : restrictedFamilies t (fun _ : ι => A),
      ∀ m i, ∃ z : A, (x m).val i - y.val i = t ^ (m+1) • z := by
  have h (i : ι) : ∃ a : A, ∀ m : ℕ, ∃ z : A, (x m).val i - a = t ^ (m+1) • z := by
    obtain ⟨a, ha⟩ := hc.prec (f := fun n => (x (n-1)).val i) (by
      intro m n hmn
      rw [congr_iff]
      cases m with
      | zero => exact ⟨_ - _, by rw [pow_zero, one_smul]⟩
      | succ m => exact hx m (n-1) (by omega) i)
    exact ⟨a, fun m => (congr_iff t _ _ _).mp (ha (m+1))⟩
  choose y hy using h
  refine ⟨⟨y, ?_⟩, fun m i => hy i m⟩
  intro r
  apply ((x r).property r).subset
  intro i hi
  rintro ⟨z, hz⟩
  obtain ⟨u, hu⟩ := hy i r
  exact hi ⟨z - t • u, by rw [smul_sub, smul_smul, ← pow_succ, ← hu, ← hz, sub_sub_cancel]⟩

private theorem restricted_isLimit_equiv (t : V) [IsAdicComplete (Ideal.span {t}) A]
    (F : ℕᵒᵖ ⥤ ModuleCat.{1} V) (s : Cone F) (hs : IsLimit s)
    (q : ∀ n : ℕ, restrictedFamilies t (fun _ : ι => A) →ₗ[V] (F.obj (op n)))
    (hq : ∀ n, Function.Surjective (q n))
    (hk : ∀ n x y, q n x = q n y ↔ ∀ i, ∃ z : A, x.val i - y.val i = t ^ (n+1) • z)
    (htr : ∀ m n (h : m ≤ n) x, F.map (homOfLE h).op (q n x) = q m x) :
    ∃ e : s.pt ≃ₗ[V] restrictedFamilies t (fun _ : ι => A),
      ∀ n x, q n (e x) = s.π.app (op n) x := by
  let C : Cone F := {
    pt := ModuleCat.of V (restrictedFamilies t (fun _ : ι => A))
    π := NatTrans.ofOpSequence (fun n => ModuleCat.ofHom (q n)) (fun n => by
      exact ModuleCat.hom_ext (LinearMap.ext fun x => (htr n (n+1) n.le_succ x).symm)) }
  let u := hs.lift C
  have hu (n : ℕ) (x : restrictedFamilies t (fun _ : ι => A)) :
      s.π.app (op n) (u x) = q n x := ConcreteCategory.congr_hom (hs.fac C (op n)) x
  have hinj : Function.Injective u.hom := by
    intro x y h
    apply Subtype.ext
    funext i
    apply eq_of_congr t
    intro n
    exact (hk n x y).mp (by rw [← hu, ← hu, h]) i
  have hsurj : Function.Surjective u.hom := by
    intro a
    choose x hx using fun n => hq n (s.π.app (op n) a)
    have hm (m n : ℕ) (h : m ≤ n) : q m (x m) = q m (x n) := by
      rw [hx, ← htr m n h, hx]
      exact (ConcreteCategory.congr_hom (s.w (homOfLE h).op) a).symm
    obtain ⟨y, hy⟩ := restricted_converges t x fun m n h => (hk m _ _).mp (hm m n h)
    refine ⟨y, Concrete.isLimit_ext F hs _ _ ?_⟩
    intro j
    exact (hu j.unop y).trans (((hk j.unop _ _).mpr (hy j.unop)).symm.trans (hx j.unop))
  let e := LinearEquiv.ofBijective u.hom ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun n a => ?_⟩
  rw [← hu]
  exact congrArg (s.π.app (op n)) (e.apply_symm_apply a)

end

section
variable {V A : Type 1} [CommRing V] [AddCommGroup A] [Module V A] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))
local notation "BasisAt" n => {b : Mon // tateDegree b = n}

/-- Paper: Complete (III.4.5.2.3), p. 345. The degreewise coordinates of a tower of
finite-level cochains. A stage at r uses representatives modulo t^(r+1). Only finitely
many entries of a representative survive at that stage. -/
structure TateReductions (t : V) (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V)
    (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ) where
  q : ∀ (r : ℕ) (n : ℤ), restrictedFamilies t (fun _ : BasisAt n => A) →ₗ[V] (F.obj (op r)).X n
  surj : ∀ r n, Function.Surjective (q r n)
  congr : ∀ r n x y, q r n x = q r n y ↔
    ∀ i, ∃ z : A, x.val i - y.val i = t ^ (r+1) • z
  transition : ∀ r s (h : r ≤ s) n x, (F.map (homOfLE h).op).f n (q s n x) = q r n x
  diff : ∀ r n x y, (F.obj (op r)).d n (n+1) (q r n x) = q r (n+1) y →
    ∀ b, ∃ z : A, y.val b - tateDiffCoeff p X lam (tateCoeff x) b.val = t ^ (r+1) • z

private theorem limitCoordinates (t : V) [IsAdicComplete (Ideal.span {t}) A]
    (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V) (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ)
    (h : TateReductions t p X lam F) :
    Nonempty (TateCoordinates t p X lam (limit F)) := by
  have hex (n : ℤ) :
      ∃ e : (limit F).X n ≃ₗ[V] restrictedFamilies t (fun _ : BasisAt n => A),
        ∀ r x, h.q r n (e x) = (limit.π F (op r)).f n x := by
    let E := HomologicalComplex.eval (ModuleCat.{1} V) (ComplexShape.up ℤ) n
    exact restricted_isLimit_equiv t (F ⋙ E) _ (isLimitOfPreserves E (limit.isLimit F))
      (fun r => h.q r n) (fun r => h.surj r n) (fun r => h.congr r n)
      (fun r s hrs => h.transition r s hrs n)
  choose e he using hex
  refine ⟨⟨e, fun n x b => eq_of_congr t _ _ fun r => h.diff r n _ _ ?_ b⟩⟩
  rw [he, he]
  exact ConcreteCategory.congr_hom ((limit.π F (op r)).comm n (n+1)) x

open CountableMilnorTower

private theorem milnorCompletion (t : V) (K : CochainComplex (ModuleCat.{1} V) ℤ) :
    countableMilnorFunctor.obj (Functor.ofOpSequence (derivedElemStep t K)) =
      derivedElemCompletion t K := by
  change CochainComplex.mappingCocone (oneMinusShift _) =
    CochainComplex.mappingCocone (derivedElemOneMinusShift t K)
  congr 1
  apply Pi.hom_ext
  intro n
  rw [oneMinusShift_π, Functor.ofOpSequence_map_homOfLE_succ]
  exact (derivedElemOneMinusShift_π t K n).symm

/-- Paper: Complete (III.4.5.2.3), p. 345. A compatible comparison on the power
quotients suffices. Surjectivity of the transitions identifies the ordinary limit of
Tate cochains with the Milnor limit, and coefficientwise completeness computes its terms. -/
theorem ofTateReductions (t : V) [IsAdicComplete (Ideal.span {t}) A]
    (p : ℕ) (X : Idx → Module.End V A) (lam : ℕ → V) (K : CochainComplex (ModuleCat.{1} V) ℤ)
    (F : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ) (h : TateReductions t p X lam F)
    (f : Functor.ofOpSequence (derivedElemStep t K) ⟶ F)
    (hf : ∀ r : ℕ, QuasiIso (f.app (op r))) :
    Nonempty (TateCoordinates t p X lam (limit F)) ∧
      Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t K) ≅
        DerivedCategory.Q.obj (limit F)) := by
  have epi (r : ℕ) : Epi (F.map (homOfLE (Nat.le_succ r)).op) := by
    apply HomologicalComplex.epi_of_epi_f
    intro n
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨x, rfl⟩ := h.surj r n y
    exact ⟨_, h.transition r (r+1) r.le_succ n x⟩
  have hf' := map_quasiIso_and_milnor_triangle.1 f hf
  have hg := quasiIso_augmentationMap_ofCone (limit.cone F) (limit.isLimit F)
  refine ⟨limitCoordinates t p X lam F h, ?_⟩
  rw [← milnorCompletion]
  exact ⟨asIso (DerivedCategory.Q.map (countableMilnorFunctor.map f)) ≪≫
    (asIso (DerivedCategory.Q.map (TowerAugmentation.ofCone (limit.cone F)).augmentationMap)).symm⟩

end

section Ordinary

open CochainComplex

variable {V : Type 1} [CommRing V] (t : V) (K : CochainComplex (ModuleCat.{1} V) ℤ)

private theorem quotientSquare (r : ℕ) :
    ((t ^ (r+2)) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ ((t ^ (r+1)) • 𝟙 K) := by
  rw [Category.comp_id,Linear.smul_comp,Category.id_comp,smul_smul,pow_succ']

/-- Reduction from the ordinary quotient by one more power of the scalar. -/
def quotientStep (r : ℕ) :
    cokernel ((t ^ (r+2)) • 𝟙 K) ⟶ cokernel ((t ^ (r+1)) • 𝟙 K) :=
  cokernel.map _ _ (t • 𝟙 K) (𝟙 K) (quotientSquare t K r).symm

/-- The ordinary tower with stage r the cokernel of the scalar power r+1. -/
@[expose] def quotientTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} V) ℤ :=
  Functor.ofOpSequence (X := fun r => cokernel ((t ^ (r+1)) • 𝟙 K)) (quotientStep t K)

/-- A class modulo the higher power reduces to the class of the same element. -/
theorem quotientStep_π (r : ℕ) :
    cokernel.π ((t ^ (r+2)) • 𝟙 K) ≫ quotientStep t K r = cokernel.π ((t ^ (r+1)) • 𝟙 K) := by
  rw [quotientStep, cokernel.map, cokernel.π_desc, Category.id_comp]

private theorem desc_compatible (r : ℕ) :
    derivedElemStep t K r ≫
      mappingCone.descShortComplex (ShortComplex.cokernelSequence ((t ^ (r+1)) • 𝟙 K)) =
    mappingCone.descShortComplex (ShortComplex.cokernelSequence ((t ^ (r+2)) • 𝟙 K)) ≫
      quotientStep t K r := by
  let S (n : ℕ) := ShortComplex.cokernelSequence ((t ^ (n+1)) • 𝟙 K)
  let f : S (r+1) ⟶ S r := {
    τ₁ := t • 𝟙 K
    τ₂ := 𝟙 K
    τ₃ := quotientStep t K r
    comm₁₂ := (quotientSquare t K r).symm
    comm₂₃ := by
      change 𝟙 K ≫ cokernel.π _ = cokernel.π _ ≫ quotientStep t K r
      rw [quotientStep_π,Category.id_comp] }
  rw [derivedElemStep_def]
  exact mappingCone.map_descShortComplex _ _ f

/-- For a complex regular in every degree the derived reductions admit a
natural quasi-isomorphism to the tower of ordinary quotients. -/
theorem derivedToQuotients (h : ∀ n, IsSMulRegular (K.X n) t) :
    ∃ f : Functor.ofOpSequence (derivedElemStep t K) ⟶ quotientTower t K,
      ∀ r : ℕ, QuasiIso (f.app (op r)) := by
  let S (n : ℕ) := ShortComplex.cokernelSequence ((t ^ (n+1)) • 𝟙 K)
  have hs (r) : (S r).ShortExact := by
    have : Mono ((t ^ (r+1)) • 𝟙 K) := by
      apply HomologicalComplex.mono_of_mono_f
      intro i
      exact (ModuleCat.mono_iff_injective _).mpr ((h i).pow (r+1))
    exact {
      exact := ShortComplex.cokernelSequence_exact _
      mono_f := this
      epi_g := inferInstanceAs (Epi (cokernel.π ((t ^ (r+1)) • 𝟙 K))) }
  unfold quotientTower
  refine ⟨NatTrans.ofOpSequence (fun r => mappingCone.descShortComplex (S r)) ?_,
    fun r => mappingCone.quasiIso_descShortComplex (hs r)⟩
  intro r
  rw [Functor.ofOpSequence_map_homOfLE_succ,Functor.ofOpSequence_map_homOfLE_succ]
  exact desc_compatible t K r

end Ordinary

section Regularity

open scoped TensorProduct

private theorem flat_extension {B V : Type 1} [CommRing B] [CommRing V] (f : B →+* V)
    (M : ModuleCat.{1} B) [Module.Flat B M] :
    Module.Flat V ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  exact inferInstanceAs (Module.Flat V (V ⊗[B] M))

/-- Flat coefficients remain regular after lifting universes and extending
scalars to the local ground ring. -/
theorem regular_extension {B V : Type} [CommRing B] [CommRing V] [IsDomain V] (f : B →+* V)
    (t : V) (ht : t ≠ 0) (M : ModuleCat.{0} B) [Module.Flat B M] :
    IsSMulRegular ((ModuleCat.extendScalars (uliftRingHom f)).obj ((moduleCatLift B).obj M))
      (ULift.up t : ULift.{1} V) := by
  have : Module.Flat (ULift.{1} B) ((moduleCatLift B).obj M) := by
    change Module.Flat (ULift.{1} B) (ULift.{1} M)
    rw [Module.Flat.ulift_left_iff,Module.Flat.ulift_right_iff]
    infer_instance
  have := flat_extension (uliftRingHom f) ((moduleCatLift B).obj M)
  exact smul_right_injective _ (show (ULift.up t : ULift.{1} V) ≠ 0 from
    fun h => ht (congrArg ULift.down h))

end Regularity

end Masullo.ADIII.IntegralTate
