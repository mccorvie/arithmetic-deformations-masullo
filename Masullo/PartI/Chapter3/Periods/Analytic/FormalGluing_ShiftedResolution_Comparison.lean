module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Shift
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescentTwist

/-!
# Comparison with an injective resolution in degree one

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. For the finite coefficient comparison,
first divide degree one by boundaries, then extend the prescribed map on cohomology
into an injective resolution. We use the unsigned placement of `Support.shifted`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution

open CategoryTheory Limits HomologicalComplex Support
open scoped ZeroObject

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℕ) {Q : A}
  (J : InjectiveResolution Q)

/-- Truncate below degree one and reindex so the cokernel of the first differential
is in degree zero. -/
@[expose] def tail : CochainComplex A ℕ :=
  CochainComplex.augment (CochainComplex.truncate.obj (CochainComplex.truncate.obj K))
    (K.fromOpcycles 1 2) (K.fromOpcycles_d 1 2 3)

/-- Projection onto the good truncation. -/
def projection : K ⟶ shifted (tail K) where
  f
    | 0 => 0
    | 1 => K.pOpcycles 1
    | _ + 2 => 𝟙 _
  comm' := by
    rintro (_ | _ | n) _ rfl
    · exact zero_comp.trans (K.d_pOpcycles 0 1).symm
    · exact (K.p_fromOpcycles 1 2).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- In degree one the canonical projection is the cokernel of the incoming differential. -/
theorem projection_one : (projection K).f 1 = K.pOpcycles 1 := by rfl

/-- In every higher degree the projection is the identity. -/
theorem projection_higher (n : ℕ) : (projection K).f (n + 2) = 𝟙 (K.X (n + 2)) := by rfl

/-- Shift a comparison by one, including the map between the two zero objects. -/
@[expose] def shiftMap {L M : CochainComplex A ℕ} (f : L ⟶ M) : shifted L ⟶ shifted M where
  f
    | 0 => 0
    | n + 1 => f.f n
  comm' := by
    rintro (_ | n) _ rfl
    · exact zero_comp.trans zero_comp.symm
    · exact f.comm n (n + 1)

section

private theorem exactHigher (h : OnlyFirst K) (n : ℕ) :
    (ShortComplex.mk _ _ (K.d_comp_d (n+1) (n+2) (n+3))).Exact :=
  (K.exactAt_iff' (n+1) (n+2) (n+3) (CochainComplex.prev_nat_succ _)
    (CochainComplex.next ℕ _)).mp (h.2 n)

private theorem exactTail (h : OnlyFirst K) (n : ℕ) :
    (ShortComplex.mk _ _ ((tail K).d_comp_d n (n+1) (n+2))).Exact := by
  cases n with
  | succ i => exact exactHigher K h (i+1)
  | zero =>
    let φ : ShortComplex.mk _ _ (K.d_comp_d 1 2 3) ⟶
        ShortComplex.mk _ _ (K.fromOpcycles_d 1 2 3) :=
      { τ₁ := K.pOpcycles 1
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := (K.p_fromOpcycles 1 2).trans (Category.comp_id _).symm
        comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (K.pOpcycles 1))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X 2)))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 (K.X 3)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (exactHigher K h 0)

private theorem exactStart :
    (ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles 1 2)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel 1 2 (CochainComplex.next ℕ 1))

end

variable (e : K.homology 1 ≅ Q)

/-- Comparison on the truncated complex, extending the augmentation by injectivity
as in Mathlib's comparison of injective resolutions. -/
def descend (h : OnlyFirst K) : tail K ⟶ J.cocomplex := by
  let a := Injective.factorThru (e.hom ≫ J.ι.f 0) (K.homologyι 1)
  have ha : K.homologyι 1 ≫ a ≫ J.cocomplex.d 0 1 = 0 := by
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc,
      J.ι_f_zero_comp_complex_d, comp_zero]
  refine CochainComplex.mkHom _ _ a ((exactStart K).descToInjective _ ha)
    ((exactStart K).comp_descToInjective _ ha) ?_
  rintro n ⟨b, c, w⟩
  have hc : (tail K).d n (n+1) ≫ c ≫ J.cocomplex.d (n+1) (n+2) = 0 := by
    rw [← Category.assoc, w, Category.assoc, d_comp_d, comp_zero]
  exact ⟨(exactTail K h n).descToInjective _ hc, (exactTail K h n).comp_descToInjective _ hc⟩

/-- The normalized comparison through the good truncation. -/
def compare (h : OnlyFirst K) : K ⟶ shifted J.cocomplex :=
  projection K ≫ shiftMap (descend K J e h)

/-- The comparison factors as cochain maps through the good truncation. -/
theorem compare_factorization (h : OnlyFirst K) :
    compare K J e h = projection K ≫ shiftMap (descend K J e h) := by rfl

/-- Degree one is the quotient map followed by the first extension. -/
theorem compare_one (h : OnlyFirst K) :
    (compare K J e h).f 1 = K.pOpcycles 1 ≫ (descend K J e h).f 0 := by rfl

/-- On cycles the comparison represents exactly the chosen identification with Q. -/
theorem compare_cycles (h : OnlyFirst K) :
    K.iCycles 1 ≫ (compare K J e h).f 1 = K.homologyπ 1 ≫ e.hom ≫ J.ι.f 0 := by
  let a := Injective.factorThru (e.hom ≫ J.ι.f 0) (K.homologyι 1)
  change K.iCycles 1 ≫ K.pOpcycles 1 ≫ a = _
  rw [← Category.assoc, ← homology_π_ι, Category.assoc, Injective.comp_factorThru]

section
local notation "S" => shifted J.cocomplex

private def cyclesIso : (S).cycles 1 ≅ Q :=
  ((S).cyclesIsKernel 1 2 (CochainComplex.next ℕ 1)).conePointUniqueUpToIso J.isLimitKernelFork

private theorem cyclesIso_comp : (cyclesIso J).hom ≫ J.ι.f 0 = (S).iCycles 1 :=
  ((S).cyclesIsKernel 1 2 (CochainComplex.next ℕ 1)).conePointUniqueUpToIso_hom_comp
    J.isLimitKernelFork WalkingParallelPair.zero

/-- The only cohomology of the shifted resolution is in degree one. -/
theorem shifted_onlyFirst : OnlyFirst S := by
  refine ⟨ShortComplex.exact_of_isZero_X₂ _ (isZero_zero A), fun n ↦ ?_⟩
  rw [exactAt_iff' _ (n+1) (n+2) (n+3) (CochainComplex.prev_nat_succ _) (CochainComplex.next ℕ _)]
  exact J.exact_succ n

private theorem shifted_d_zero : (S).d 0 1 = 0 := by rfl

/-- Identify first cohomology using the kernel fork of the given resolution. -/
def shiftedFirst : (S).homology 1 ≅ Q :=
  ((S).isoHomologyπ 0 1 (CochainComplex.prev_nat_succ 0) (shifted_d_zero J)).symm ≪≫ cyclesIso J

/-- The inverse to the resolution augmentation on representatives. -/
theorem shiftedFirst_comp :
    (S).homologyπ 1 ≫ (shiftedFirst J).hom ≫ J.ι.f 0 = (S).iCycles 1 := by
  unfold shiftedFirst
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Category.assoc,
    isoHomologyπ_hom_inv_id, Category.id_comp, cyclesIso_comp]

/-- The normalized map on cohomology is equivalent to a concrete formula on cycles. -/
theorem normalization_iff (f : K ⟶ S) :
    homologyMap f 1 ≫ (shiftedFirst J).hom = e.hom ↔
      K.iCycles 1 ≫ f.f 1 = K.homologyπ 1 ≫ e.hom ≫ J.ι.f 0 := by
  rw [← cancel_epi (K.homologyπ 1), ← cancel_mono (J.ι.f 0), Category.assoc,
    Category.assoc, homologyπ_naturality_assoc, Category.assoc, shiftedFirst_comp]
  erw [cyclesMap_i]
  exact Iff.rfl

/-- The exact normalization in degree one, with no sign change. -/
theorem compare_homology (h : OnlyFirst K) :
    homologyMap (compare K J e h) 1 ≫ (shiftedFirst J).hom = e.hom :=
  (normalization_iff K J e _).mpr (compare_cycles K J e h)

/-- Comparison is a quasi-isomorphism of sheaf complexes before taking sections. -/
theorem compare_quasi (h : OnlyFirst K) : QuasiIso (compare K J e h) := by
  constructor
  rintro (_ | _ | n)
  · exact (quasiIsoAt_iff_exactAt _ _ h.1).mpr (shifted_onlyFirst J).1
  · rw [quasiIsoAt_iff_isIso_homologyMap,
      (shiftedFirst J).eq_comp_inv.mpr (compare_homology K J e h)]
    infer_instance
  · exact (quasiIsoAt_iff_exactAt _ _ (h.2 n)).mpr ((shifted_onlyFirst J).2 n)

end

section

-- The coinductive homotopy argument follows Mathlib's InjectiveResolution.descHomotopyZero.
-- At the first step we work with all cycles, since the source need not be injective.
private def nullHomotopy (h : OnlyFirst K) {L : CochainComplex A ℕ}
    [∀ n, Injective (L.X n)] (hL : IsZero (L.X 0)) (f : K ⟶ L)
    (hf : K.iCycles 1 ≫ f.f 1 = 0) : Homotopy f 0 := by
  have h₁ : (ShortComplex.mk _ _ (K.iCycles_d 1 2)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel 1 2 (CochainComplex.next ℕ 1))
  refine Homotopy.mkCoinductive f 0 (hL.eq_of_tgt _ _) (h₁.descToInjective _ hf) ?_ ?_
  · rw [zero_comp, zero_add]
    exact (h₁.comp_descToInjective _ hf).symm
  rintro n ⟨a, b, w⟩
  have hz : K.d (n+1) (n+2) ≫ (f.f (n+2) - b ≫ L.d (n+1) (n+2)) = 0 := by
    rw [Preadditive.comp_sub, ← f.comm, w, Preadditive.add_comp, Category.assoc,
      d_comp_d, comp_zero, zero_add, Category.assoc, sub_self]
  refine ⟨(exactHigher K h n).descToInjective _ hz, ?_⟩
  rw [← sub_eq_iff_eq_add', (exactHigher K h n).comp_descToInjective _ hz]

end

/-- Any two comparisons with the given normalization are cochain homotopic. -/
def uniqueness (h : OnlyFirst K) (f g : K ⟶ shifted J.cocomplex)
    (hf : homologyMap f 1 ≫ (shiftedFirst J).hom = e.hom)
    (hg : homologyMap g 1 ≫ (shiftedFirst J).hom = e.hom) : Homotopy f g := by
  have : ∀ n, Injective ((shifted J.cocomplex).X n) := shifted_injective J.cocomplex
  refine Homotopy.equivSubZero.invFun (nullHomotopy K h (isZero_zero A) (f - g) ?_)
  rw [sub_f_apply, Preadditive.comp_sub, sub_eq_zero]
  exact ((normalization_iff K J e f).mp hf).trans ((normalization_iff K J e g).mp hg).symm

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
