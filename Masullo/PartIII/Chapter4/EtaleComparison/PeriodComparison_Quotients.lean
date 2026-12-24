module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Regular.RegularSequence
public import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison_Quotients_Imports

/-! # Quotients by powers of a weakly regular pair

The ordinary tower for Complete III.4.4.2.1, p. 338. In each degree,
reduce first by the disc variable and then by the uniformizer.
-/

public section
noncomputable section

namespace Masullo.ADIII.PairQuotients

open CategoryTheory Limits Opposite CountableMilnorTower RingTheory.Sequence
attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A]

-- Reduction modulo an ideal, as in StacksFrontier.Homology.Perfect.ProductOfIdeals.
private def reduce (I : Ideal A) : ModuleCat.{0} A ⥤ ModuleCat.{0} A where
  obj M := ModuleCat.of A (M ⧸ (I • (⊤ : Submodule A M)))
  map {M N} f := ModuleCat.ofHom <|
    (I • (⊤ : Submodule A M)).mapQ (I • (⊤ : Submodule A N)) f.hom
      (Submodule.smul_top_le_comap_smul_top I f.hom)
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

private instance reduce_additive (I : Ideal A) : (reduce I).Additive where
  map_add {M N} f g := by
    ext x
    obtain ⟨x, rfl⟩ := (I • (⊤ : Submodule A M)).mkQ_surjective x
    exact map_add (I • (⊤ : Submodule A N)).mkQ (f x) (g x)

private def modComplex (I : Ideal A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :=
  ((reduce I).mapHomologicalComplex (.up ℤ)).obj K

private def modπ (I : Ideal A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    K ⟶ modComplex I K where
  f n := ModuleCat.ofHom (Submodule.mkQ (I • (⊤ : Submodule A (K.X n))))
  comm' _ _ _ := rfl

private def changeMod {I J : Ideal A} (h : I ≤ J) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    modComplex I K ⟶ modComplex J K where
  f n := ModuleCat.ofHom (Submodule.factor (Submodule.smul_mono_left
    (N := (⊤ : Submodule A (K.X n))) h))
  comm' _ _ _ := by
    ext x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rfl

private def tower (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (J : ℕ → Ideal A) (hJ : Antitone J) : Tower.{0,0} (A := A) where
  obj n := modComplex (J n.unop) K
  map f := changeMod (hJ (leOfHom f.unop)) K
  map_id n := by
    ext i x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rfl
  map_comp f g := by
    ext i x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rfl

private theorem exactScalar {K L : CochainComplex (ModuleCat.{0} A) ℤ} (a : A)
    (p : K ⟶ L) (hr : ∀ i, IsSMulRegular (K.X i) a)
    (hex : ∀ i, Function.Exact (fun x : K.X i ↦ a • x) (p.f i).hom)
    (hs : ∀ i, Function.Surjective (p.f i).hom) :
    ∃ w : (a • 𝟙 K) ≫ p = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (a • 𝟙 K) ≫ p = 0 := HomologicalComplex.Hom.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hex i _).mpr ⟨x, rfl⟩))
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i => ?_)⟩
  exact ModuleCat.shortComplex_shortExact _ (hex i) (hr i) (hs i)

private theorem modExact (b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hr : ∀ i, IsSMulRegular (K.X i) b) :
    ∃ w : (b • 𝟙 K) ≫ modπ (Ideal.span {b}) K = 0, (ShortComplex.mk _ _ w).ShortExact := by
  apply exactScalar b _ hr _ (fun i => Submodule.mkQ_surjective _)
  intro i x
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦ ⟨y, Submodule.mem_top, h⟩⟩

private theorem pairExact (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hr : ∀ i, IsSMulRegular (QuotSMulTop b (K.X i)) a) :
    let L := modComplex (Ideal.span {b}) K
    ∃ w : (a • 𝟙 L) ≫ changeMod (show Ideal.span {b} ≤ Ideal.span {a} ⊔ Ideal.span {b} from
      le_sup_right) K = 0, (ShortComplex.mk _ _ w).ShortExact := by
  intro L
  apply exactScalar
  · intro i
    change IsSMulRegular (K.X i ⧸ (Ideal.span {b} • (⊤ : Submodule A (K.X i)))) a
    rw [Submodule.ideal_span_singleton_smul]
    exact hr i
  · intro i x
    let U := Ideal.span {b} • (⊤ : Submodule A (K.X i))
    let V := (Ideal.span {a} ⊔ Ideal.span {b}) • (⊤ : Submodule A (K.X i))
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    change V.mkQ x = 0 ↔ ∃ y : (K.X i ⧸ U), a • y = U.mkQ x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    dsimp only [V]
    rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
      exact ⟨U.mkQ y, by rw [← map_smul, map_add, show U.mkQ v = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr hv, add_zero]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y,rfl⟩ := U.mkQ_surjective y
      refine ⟨a • y, Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial, x - a • y, ?_, by abel⟩
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change U.mkQ (x - a • y) = 0
      rw [map_sub, map_smul, hy, sub_self]
  · exact fun i => Submodule.factor_surjective (Submodule.smul_mono_left le_sup_right)

section Cofinal

variable {I : Ideal A} {J : ℕ → Ideal A}
    {K L : CochainComplex (ModuleCat.{0} A) ℤ}

private def cofinalπ
    (hi : ∀ n, I ^ (n+1+(n+1)) ≤ J n)
    (e : ∀ i, L.X i ≃ₗ[A] AdicCompletion I (K.X i))
    (he : ∀ i j x, e j (L.d i j x) = AdicCompletion.map I (K.d i j).hom (e i x)) (n : ℕ) :
    L ⟶ modComplex (J n) K where
  f i := ModuleCat.ofHom ((Submodule.factor (Submodule.smul_mono_left (hi n))).comp
    ((AdicCompletion.eval I (K.X i) (n+1+(n+1))).comp (e i).toLinearMap))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (modComplex (J n) K).d i j (Submodule.factor (Submodule.smul_mono_left (hi n))
      ((e i x).val (n+1+(n+1)))) = Submodule.factor (Submodule.smul_mono_left (hi n))
        ((e j (L.d i j x)).val (n+1+(n+1)))
    rw [he, AdicCompletion.map_val_apply]
    obtain ⟨y,hy⟩ := Submodule.mkQ_surjective _ ((e i x).val (n+1+(n+1)))
    rw [← hy]
    rfl

private def cofinalCone
    (hJ : Antitone J)
    (hi : ∀ n, I ^ (n+1+(n+1)) ≤ J n)
    (e : ∀ i, L.X i ≃ₗ[A] AdicCompletion I (K.X i))
    (he : ∀ i j x, e j (L.d i j x) = AdicCompletion.map I (K.d i j).hom (e i x)) : Cone (tower K J hJ) where
  pt := L
  π := {
    app n := cofinalπ hi e he n.unop
    naturality := by
      intro m n f
      ext i x
      have hf := leOfHom f.unop
      have h := AdicCompletion.transitionMap_comp_eval_apply I (K.X i)
        (show n.unop+1+(n.unop+1) ≤ m.unop+1+(m.unop+1) by omega) (e i x)
      change Submodule.factor (Submodule.smul_mono_left (hi n.unop)) ((e i x).val (n.unop+1+(n.unop+1))) =
        Submodule.factor (Submodule.smul_mono_left (hJ hf))
          (Submodule.factor (Submodule.smul_mono_left (hi m.unop)) ((e i x).val (m.unop+1+(m.unop+1))))
      rw [Submodule.factor_comp_apply, ← h]
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ ((e i x).val (m.unop+1+(m.unop+1)))
      rw [← hy]
      rfl }

private def cofinalLimit
    (hJ : Antitone J)
    (lo : ∀ n, J n ≤ I ^ n) (hi : ∀ n, I ^ (n+1+(n+1)) ≤ J n)
    (e : ∀ i, L.X i ≃ₗ[A] AdicCompletion I (K.X i))
    (he : ∀ i j x, e j (L.d i j x) = AdicCompletion.map I (K.d i j).hom (e i x)) :
    IsLimit (cofinalCone hJ hi e he) := by
  apply HomologicalComplex.isLimitOfEval
  intro i
  let F := tower K J hJ ⋙ HomologicalComplex.eval _ _ i
  let q (s : Cone F) (n : ℕ) : s.pt →ₗ[A] K.X i ⧸ (I ^ n • (⊤ : Submodule A (K.X i))) :=
    (Submodule.factor (Submodule.smul_mono_left (lo n))).comp (s.π.app (op n)).hom
  have hq (s : Cone F) {m n : ℕ} (h : m ≤ n) :
      AdicCompletion.transitionMap I (K.X i) h ∘ₗ q s n = q s m := by
    apply LinearMap.ext
    intro x
    have w : Submodule.factor (Submodule.smul_mono_left (hJ h)) (s.π.app (op n) x) =
        s.π.app (op m) x := ConcreteCategory.congr_hom (s.w (homOfLE h).op) x
    change AdicCompletion.transitionMap I (K.X i) h
      (Submodule.factor (Submodule.smul_mono_left (lo n)) (s.π.app (op n) x)) =
      Submodule.factor (Submodule.smul_mono_left (lo m)) (s.π.app (op m) x)
    rw [← w]
    obtain ⟨y, hy⟩ := (J n • (⊤ : Submodule A (K.X i))).mkQ_surjective (s.π.app (op n) x)
    erw [← hy]
    rfl
  let l (s : Cone F) := AdicCompletion.lift I (q s) (hq s)
  refine ⟨fun s => ModuleCat.ofHom ((e i).symm.toLinearMap.comp (l s)), ?_, ?_⟩
  · intro s n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let m := n.unop+1+(n.unop+1)
    change Submodule.factor (Submodule.smul_mono_left (hi n.unop))
      ((e i ((e i).symm (l s x))).val m) = s.π.app n x
    rw [LinearEquiv.apply_symm_apply]
    change Submodule.factor (Submodule.smul_mono_left (hi n.unop))
      (Submodule.factor (Submodule.smul_mono_left (lo m)) (s.π.app (op m) x)) = _
    erw [Submodule.factor_comp_apply]
    exact ConcreteCategory.congr_hom (s.w (homOfLE (show n.unop ≤ m by unfold m; omega)).op) x
  · intro s f hf
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (e i).injective
    change e i (f x) = e i ((e i).symm (l s x))
    rw [LinearEquiv.apply_symm_apply]
    apply AdicCompletion.ext
    intro n
    change (e i (f x)).val n = Submodule.factor (Submodule.smul_mono_left (lo n)) (s.π.app (op n) x)
    have w : Submodule.factor (Submodule.smul_mono_left (hi n)) ((e i (f x)).val (n+1+(n+1))) =
        s.π.app (op n) x := ConcreteCategory.congr_hom (hf (op n)) x
    erw [← w, Submodule.factor_comp_apply]
    exact (AdicCompletion.transitionMap_comp_eval_apply I (K.X i)
      (show n ≤ n+1+(n+1) by omega) (e i (f x))).symm

end Cofinal

/-- Paper: Complete III.4.4.2.1, p. 338. The termwise completion is the Milnor
limit of a tower of quotients. Each projection is the composite of two regular
quotients, first by a power of `b` and then by the same power of `a`. -/
theorem quotientTower (a b : A) (K L : CochainComplex (ModuleCat.{0} A) ℤ)
    (hr : ∀ i, IsWeaklyRegular (K.X i) [b, a])
    (e : ∀ i, L.X i ≃ₗ[A] AdicCompletion (Ideal.span {a,b}) (K.X i))
    (he : ∀ i j x, e j (L.d i j x) =
      AdicCompletion.map (Ideal.span {a,b}) (K.d i j).hom (e i x)) :
    ∃ (V : Tower.{0,0} (A := A)) (p : ∀ n : ℕ, K ⟶ V.obj (op n)),
      Nonempty (DerivedCategory.Q.obj (countableMilnorObj V) ≅ DerivedCategory.Q.obj L) ∧
      (∀ n, p (n+1) ≫ V.map (homOfLE n.le_succ).op = p n) ∧
      ∀ n, ∃ (U : CochainComplex (ModuleCat.{0} A) ℤ) (f : K ⟶ U) (g : U ⟶ V.obj (op n)),
        f ≫ g = p n ∧
        (∃ w : (b^(n+1) • 𝟙 K) ≫ f = 0, (ShortComplex.mk _ _ w).ShortExact) ∧
        (∃ w : (a^(n+1) • 𝟙 U) ≫ g = 0, (ShortComplex.mk _ _ w).ShortExact) := by
  let I := Ideal.span {a,b}
  let J (n : ℕ) := Ideal.span {a^(n+1)} ⊔ Ideal.span {b^(n+1)}
  have hJ : Antitone J := by
    intro m n h
    simp only [J, ← Ideal.span_singleton_pow]
    exact sup_le_sup (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
      (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
  have lo (n : ℕ) : J n ≤ I ^ n := by
    apply le_trans _ (Ideal.pow_le_pow_right n.le_succ)
    dsimp only [I, J]
    rw [Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact sup_le (Ideal.pow_right_mono le_sup_left _) (Ideal.pow_right_mono le_sup_right _)
  have hi (n : ℕ) : I ^ (n+1+(n+1)) ≤ J n := by
    dsimp only [I, J]
    rw [Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_add_le_pow_sup_pow
  let V := tower K J hJ
  have epi (n : ℕ) : Epi (V.map (homOfLE n.le_succ).op) := by
    apply HomologicalComplex.epi_of_epi_f
    intro i
    exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.factor_surjective
      (Submodule.smul_mono_left (hJ n.le_succ)))
  have h := quasiIso_augmentationMap_ofCone (cofinalCone hJ hi e he)
    (cofinalLimit hJ lo hi e he)
  let j := asIso (DerivedCategory.Q.map
    (TowerAugmentation.ofCone (cofinalCone hJ hi e he)).augmentationMap)
  refine ⟨V, fun n => modπ (J n) K, ⟨j.symm⟩, fun _ => rfl, ?_⟩
  intro n
  exact ⟨_, modπ (Ideal.span {b^(n+1)}) K, changeMod le_sup_right K, rfl,
    modExact _ K (fun i => ((isWeaklyRegular_cons_iff _ _ _).mp (hr i)).1.pow _),
    pairExact _ _ K (fun i => (hr i).isSMulRegular_quotSMulTop_pow _ _)⟩

end Masullo.ADIII.PairQuotients
