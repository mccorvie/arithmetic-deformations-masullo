module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalChart
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalComparison_Imports

/-!
# The chain over the original base and its joint completion

Paper: Complete Theorem II.3.7.1.4, p. 205, with Definitions II.1.2.1.1–2, p. 140. The normalized
all-orders prism `AllOrders.Normalized G` is the input of the joint completion of `GeneralBase`. The
chain `C_A^fac → C_A^et` of `OriginalChart` is built over the original base `A`. Here it is
compared with the chain of the jointly completed base, and the base `B` with its p-derivation is
identified.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section CsBridgeReflection
open DerivedComplete

private theorem csBridge_unique {C D : Type*} [Category* C] [Category* D] {H S T : C ⥤ D}
    (η : H ⟶ S) (θ : H ⟶ T) (P : D → Prop) (hS : ∀ X, P (S.obj X)) (hT : ∀ X, P (T.obj X))
    (hη : ∀ X E, P E → Function.Bijective fun g : S.obj X ⟶ E => η.app X ≫ g)
    (hθ : ∀ X E, P E → Function.Bijective fun g : T.obj X ⟶ E => θ.app X ≫ g) :
    ∃ e : S ≅ T, ∀ X, η.app X ≫ e.hom.app X = θ.app X := by
  choose f h₁ using fun X => (hη X (T.obj X) (hT X)).surjective (θ.app X)
  choose g h₂ using fun X => (hθ X (S.obj X) (hS X)).surjective (η.app X)
  have hηf (X) : η.app X ≫ f X = θ.app X := h₁ X
  have hθg (X) : θ.app X ≫ g X = η.app X := h₂ X
  let e (X) : S.obj X ≅ T.obj X :=
    { hom := f X
      inv := g X
      hom_inv_id := (hη X (S.obj X) (hS X)).injective (by
        exact (Category.assoc (η.app X) (f X) (g X)).symm.trans
          (by rw [hηf, hθg, Category.comp_id]))
      inv_hom_id := (hθ X (T.obj X) (hT X)).injective (by
        exact (Category.assoc (θ.app X) (g X) (f X)).symm.trans
          (by rw [hθg, hηf, Category.comp_id])) }
  have hnat {X Y} (k : X ⟶ Y) : S.map k ≫ (e Y).hom = (e X).hom ≫ T.map k := by
    apply (hη X (T.obj Y) (hT Y)).injective
    show η.app X ≫ (S.map k ≫ f Y) = η.app X ≫ (f X ≫ T.map k)
    rw [← Category.assoc, ← η.naturality k, Category.assoc, hηf,
      ← Category.assoc, hηf, θ.naturality]
  exact ⟨NatIso.ofComponents e hnat, hηf⟩

universe u
variable {A : Type u} [CommRing A]

private theorem csBridge_reflection (K : Ideal A) (hK : K.FG) :
    (∀ X, _root_.IsDerivedComplete K ((completionFunctor K hK).obj X)) ∧
    ∀ X E, _root_.IsDerivedComplete K E → Function.Bijective
      (fun f : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ f) := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact h

variable {B : Type u} [CommRing B] (φ : A →+* B)

private abbrev csBridge_res : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory

private theorem csBridge_map_smul (a : A) (X : DerivedCategory (ModuleCat.{u} B)) :
    (csBridge_res φ).map (φ a • 𝟙 X) = a • 𝟙 ((csBridge_res φ).obj X) := by
  let e := (DerivedCategory.Q (C := ModuleCat.{u} B)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := ModuleCat.{u} B)).objPreimage X
  have h0 : ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (φ a • 𝟙 Y) = a • 𝟙 _ := by
    ext n x
    rfl
  have h1 : (csBridge_res φ).map (φ a • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.naturality
      (φ a • 𝟙 Y)
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.app Y)]
    have h2 : φ a • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} A)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi ((csBridge_res φ).map e.hom), ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- The cone of `b` on any object is derived complete at `b`. -/
private theorem csBridge_cone_complete (b : B) {W W' : DerivedCategory (ModuleCat.{u} B)}
    {v : W ⟶ W'} {w : W' ⟶ W⟦(1 : ℤ)⟧}
    (hT : Pretriangulated.Triangle.mk (b • 𝟙 W) v w ∈ Pretriangulated.distinguishedTriangles) :
    IsDerivedCompleteAt W' b := by
  have hv : (b • 𝟙 W) ≫ v = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  have hw : w ≫ (b • 𝟙 W)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ hT
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  rw [Linear.smul_comp, Category.id_comp] at hv
  obtain ⟨c, hc⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hT (b • 𝟙 W') (by
    show v ≫ (b • 𝟙 W') = 0
    rw [Linear.comp_smul, Category.comp_id, hv])
  have hc' : b • 𝟙 W' = w ≫ c := hc
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, ?_⟩
  refine End.ext ?_
  rw [smul_id_pow, End.zero_asHom, pow_two, mul_smul]
  conv_lhs => rw [hc']
  rw [← Linear.smul_comp, hw, zero_comp]

private theorem csBridge_orthogonal (s : Set A) (l : List A) :
    ∀ W : DerivedCategory (ModuleCat.{u} B),
      (∀ a ∈ s, a ∈ l ∨ IsDerivedCompleteAt W (φ a)) → (∀ a ∈ l, a ∈ s) →
      (∀ E, (∀ a ∈ s, IsDerivedCompleteAt E (φ a)) → IsLeftOrthogonalShifts E W) →
      ∀ E, (∀ a ∈ s, IsDerivedCompleteAt E a) →
        IsLeftOrthogonalShifts E ((csBridge_res φ).obj W) := by
  induction l with
  | nil =>
    intro W hW _ h E _ k q
    have h0 := h W (fun a ha => (hW a ha).resolve_left List.not_mem_nil) 0
      ((shiftFunctorZero _ ℤ).hom.app W)
    have hz : IsZero W := by
      rw [IsZero.iff_id_eq_zero]
      have e := Iso.inv_hom_id_app (shiftFunctorZero (DerivedCategory (ModuleCat.{u} B)) ℤ) W
      rw [h0, comp_zero] at e
      exact e.symm
    exact (((shiftFunctor _ k).map_isZero ((csBridge_res φ).map_isZero hz))).eq_of_src _ _
  | cons a l ih =>
    intro W hW hl h E hE
    obtain ⟨W', v, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle (φ a • 𝟙 W)
    have ha := csBridge_cone_complete (φ a) hT
    have hT' := (csBridge_res φ).map_distinguished _ hT
    refine isLeftOrthogonalShifts_of_distTriang (f := a) (hE a (hl a List.mem_cons_self))
      (v := (csBridge_res φ).map v)
      (w := (csBridge_res φ).map w ≫ ((csBridge_res φ).commShiftIso (1 : ℤ)).hom.app W) ?_
      (ih W' (fun c hc => ?_) (fun c hc => hl c (List.mem_cons_of_mem a hc)) (fun E' hE' => ?_)
        E hE)
    · rw [← csBridge_map_smul]
      exact hT'
    · rcases hW c hc with hc | hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr ha
        · exact Or.inl hc
      · exact Or.inr (isDerivedCompleteAt_of_distTriang
          (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ hT))
          (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) W _ hc)
          (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) W _ hc))
    · intro k q
      have hk := Pretriangulated.Triangle.shift_distinguished _ hT k
      obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hk q (h E' hE' k _)
      have h1 := h E' hE' (k + 1) ((shiftFunctorAdd _ k (1 : ℤ)).hom.app W ≫ r)
      have h2 : r = 0 := by
        rw [← cancel_epi ((shiftFunctorAdd (DerivedCategory (ModuleCat.{u} B)) k (1 : ℤ)).hom.app W)]
        exact h1.trans comp_zero.symm
      rw [hr, h2]
      exact comp_zero

private theorem csBridge_cone_orthogonal {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y W : C}
    {η : X ⟶ Y} {g : Y ⟶ W} {d : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Pretriangulated.Triangle.mk η g d ∈ Pretriangulated.distinguishedTriangles)
    (P : C → Prop) (hP : ∀ E (n : ℤ), P E → P (E⟦n⟧))
    (hη : ∀ E, P E → Function.Bijective fun q : Y ⟶ E => η ≫ q) (E : C) (hE : P E) (q : W ⟶ E) :
    q = 0 := by
  have h1 : η ≫ g = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  have h3 : d ≫ η⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ hT
  have h2 : g ≫ q = 0 := (hη E hE).injective (by
    show η ≫ g ≫ q = η ≫ 0
    rw [← Category.assoc, h1, zero_comp, comp_zero])
  obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hT q h2
  have hr' : q = d ≫ r := hr
  let c := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨t, ht⟩ := (hη (E⟦(-1 : ℤ)⟧) (hP E _ hE)).surjective (c.homEquiv X E r)
  have ht' : η⟦(1 : ℤ)⟧' ≫ (c.homEquiv Y E).symm t = r := by
    rw [← Adjunction.homEquiv_naturality_left_symm]
    exact (congrArg _ ht).trans ((c.homEquiv X E).symm_apply_apply r)
  rw [hr', ← ht', ← Category.assoc, h3, zero_comp]

private theorem csBridge_map_reflection (s : Finset A) {X Y : DerivedCategory (ModuleCat.{u} B)}
    (η : X ⟶ Y) {L : Ideal B} (hL : L = Ideal.span (φ '' s))
    (hη : ∀ E, _root_.IsDerivedComplete L E → Function.Bijective fun q : Y ⟶ E => η ≫ q)
    (E : DerivedCategory (ModuleCat.{u} A)) (hE : ∀ a ∈ s, IsDerivedCompleteAt E a) :
    Function.Bijective fun q : (csBridge_res φ).obj Y ⟶ E => (csBridge_res φ).map η ≫ q := by
  obtain ⟨W, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle η
  have hT' := (csBridge_res φ).map_distinguished _ hT
  have hcomp (E' : DerivedCategory (ModuleCat.{u} B))
      (hE' : ∀ a ∈ (s : Set A), IsDerivedCompleteAt E' (φ a)) : _root_.IsDerivedComplete L E' := by
    obtain ⟨Q, -, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt B E'
    have hLQ : L ≤ Q := by
      rw [hL, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact (hmem _).mpr (hE' a ha)
    exact fun x hx => (hmem x).mp (hLQ hx)
  have hW (E' : DerivedCategory (ModuleCat.{u} B))
      (hE' : ∀ a ∈ (s : Set A), IsDerivedCompleteAt E' (φ a)) : IsLeftOrthogonalShifts E' W := by
    intro k q
    let c := (shiftEquiv (DerivedCategory (ModuleCat.{u} B)) k).toAdjunction
    have h0 := csBridge_cone_orthogonal hT (_root_.IsDerivedComplete L)
      (fun E n h => isDerivedComplete_shift L h n) hη _
      (isDerivedComplete_shift L (hcomp E' hE') (-k)) (c.homEquiv W E' q)
    refine (c.homEquiv W E').injective (h0.trans ?_)
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]
  have hFW := csBridge_orthogonal φ (s : Set A) s.toList W
    (fun a ha => Or.inl (Finset.mem_toList.mpr ha)) (fun a ha => Finset.mem_toList.mp ha) hW E hE
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ hT' (q - q') (by
      show (csBridge_res φ).map η ≫ (q - q') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    have h1 := hFW 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ r)
    have h2 : r = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).hom.app
        ((csBridge_res φ).obj W))]
      exact h1.trans comp_zero.symm
    rw [hr, h2]
    exact comp_zero
  · obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _
      (Pretriangulated.inv_rot_of_distTriang _ hT') q (hFW (-1) _)
    exact ⟨r, hr.symm⟩

private theorem csBridge_restrict {K : Ideal A} (hK : K.FG) {L : Ideal B} (hL : L.FG)
    (h : L = K.map φ) :
    ∃ ρ : csBridge_res φ ⋙ completionFunctor K hK ≅ completionFunctor L hL ⋙ csBridge_res φ,
      ∀ Z, (completionUnit K hK).app ((csBridge_res φ).obj Z) ≫ ρ.hom.app Z =
        (csBridge_res φ).map ((completionUnit L hL).app Z) := by
  have hA := csBridge_reflection K hK
  have hB := csBridge_reflection L hL
  refine csBridge_unique (H := csBridge_res φ) (Functor.whiskerLeft (csBridge_res φ) (completionUnit K hK))
    (Functor.whiskerRight (completionUnit L hL) (csBridge_res φ)) (_root_.IsDerivedComplete K)
    (fun X => hA.1 _) (fun X => ?_) (fun X E hE => hA.2 _ E hE) (fun X E hE => ?_)
  · exact (isDerivedComplete_restrictScalars_iff A B φ K _).mpr (h ▸ hB.1 X)
  · obtain ⟨s, rfl⟩ := hK
    exact csBridge_map_reflection φ s ((completionUnit L hL).app X)
      (h.trans (Ideal.map_span φ _)) (hB.2 X) E fun a ha => hE a (Ideal.subset_span ha)

end CsBridgeReflection

section CsBridgeBase
variable {A : Type*} [CommRing A] (I K : Ideal A)

local notation "C" => AdicCompletion I A
local notation "i" => algebraMap A (AdicCompletion I A)

private theorem csBridge_level_bijective (hI : I.FG) (h : I ≤ K) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap ((K.map i) ^ n) i
      (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map) : A ⧸ K ^ n →+* C ⧸ (K.map i) ^ n) := by
  let π : C →+* A ⧸ K ^ n := (Ideal.Quotient.factor (Ideal.pow_right_mono h n)).comp
    (AdicCompletion.evalₐ I n).toRingHom
  have hπ (a : A) : π (i a) = Ideal.Quotient.mk (K ^ n) a :=
    (congrArg (Ideal.Quotient.factor (Ideal.pow_right_mono h n))
      (AdicCompletion.evalₐ_of I n a)).trans (Ideal.Quotient.factor_mk _ a)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_pow] at hx
    have hle : (K ^ n).map i ≤ RingHom.ker π := Ideal.map_le_iff_le_comap.mpr fun b hb => by
      rw [Ideal.mem_comap, RingHom.mem_ker, hπ, Ideal.Quotient.eq_zero_iff_mem]
      exact hb
    exact (hπ a).symm.trans (hle hx)
  · intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n c)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← Ideal.map_pow]
    have hk : i a - c ∈ (I ^ n • ⊤ : Submodule A C) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact ha
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hk
    exact Ideal.map_mono (Ideal.pow_right_mono h n) hk

private theorem csBridge_complete_twice (hI : I.FG) (h : I ≤ K) {L : Ideal C} (hL : L = K.map i) :
    ∃ e : AdicCompletion L C ≃+* AdicCompletion K A,
      ∀ a, e (algebraMap C _ (i a)) = algebraMap A _ a := by
  subst hL
  let b (n : ℕ) : A ⧸ K ^ n ≃+* C ⧸ (K.map i) ^ n :=
    RingEquiv.ofBijective _ (csBridge_level_bijective I K hI h n)
  have hb (n : ℕ) (a : A) : b n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (i a) := by
    rfl
  have hfac {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ K ^ n) :
      Ideal.Quotient.factorPow (K.map i) hmn (b n x) = b m (Ideal.Quotient.factorPow K hmn x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg _ (hb n a)).trans (hb m a).symm
  have hev {R : Type _} [CommRing R] (Q : Ideal R) {m n : ℕ} (hmn : m ≤ n)
      (x : AdicCompletion Q R) : Ideal.Quotient.factorPow Q hmn (AdicCompletion.evalₐ Q n x) =
        AdicCompletion.evalₐ Q m x := by
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective Q R x
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk Q hmn x
  let u : AdicCompletion (K.map i) C →+* AdicCompletion K A :=
    AdicCompletion.liftRingHom K
      (fun n => (b n).symm.toRingHom.comp (AdicCompletion.evalₐ (K.map i) n).toRingHom)
      (fun {m n} hmn => RingHom.ext fun x => by
        refine (b m).injective ?_
        refine (hfac hmn _).symm.trans ?_
        refine (congrArg _ ((b n).apply_symm_apply _)).trans ?_
        exact (hev _ hmn x).trans ((b m).apply_symm_apply _).symm)
  let v : AdicCompletion K A →+* AdicCompletion (K.map i) C :=
    AdicCompletion.liftRingHom (K.map i)
      (fun n => (b n).toRingHom.comp (AdicCompletion.evalₐ K n).toRingHom)
      (fun {m n} hmn => RingHom.ext fun x =>
        (hfac hmn _).trans (congrArg (b m) (hev _ hmn x)))
  have hu (n x) : AdicCompletion.evalₐ K n (u x) =
      (b n).symm (AdicCompletion.evalₐ (K.map i) n x) := AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  have hv (n x) : AdicCompletion.evalₐ (K.map i) n (v x) =
      b n (AdicCompletion.evalₐ K n x) := AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  refine ⟨RingEquiv.ofRingHom u v (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_)
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_), fun a =>
      AdicCompletion.ext_evalₐ fun n => ?_⟩
  · exact (hu n _).trans ((congrArg _ (hv n x)).trans ((b n).symm_apply_apply _))
  · exact (hv n _).trans ((congrArg _ (hu n x)).trans ((b n).apply_symm_apply _))
  · refine (hu n _).trans ((b n).symm_apply_eq.mpr ?_)
    refine (AdicCompletion.evalₐ_of _ n (i a)).trans ?_
    refine (hb n a).symm.trans (congrArg (b n) ?_)
    exact (AdicCompletion.evalₐ_of _ n a).symm

end CsBridgeBase

section CsBridgeDelta

universe u

private theorem csBridge_canonicalDelta {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B)
    (Λ : PreLambdaStructure A) (hΛ : Λ.IsSpecial) (M : PreLambdaStructure B) (hM : M.IsSpecial)
    (p : Nat.Primes) (hp : IsSMulRegular B (p.val : B))
    (h : ∀ a, M.adams p.val (i a) = i (Λ.adams p.val a)) (a : A) :
    canonicalDelta M p (i a) = i (canonicalDelta Λ p a) := by
  refine hp ?_
  have h1 := h a
  rw [adams_eq_pow_add_delta M hM, adams_eq_pow_add_delta Λ hΛ, map_add, map_mul, map_pow,
    map_natCast] at h1
  exact add_left_cancel h1

end CsBridgeDelta

section CsBridgeRaise
universe u
variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

private def csBridge_raiseModule :
    ModuleCat.restrictScalars.{u} φ ⋙ ModuleCat.uliftFunctor.{u + 1, u} A ≅
      ModuleCat.uliftFunctor.{u + 1, u} B ⋙ ModuleCat.restrictScalars.{u + 1} φ :=
  NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    (show (ModuleCat.uliftFunctor.{u + 1, u} A).obj ((ModuleCat.restrictScalars.{u} φ).obj M) ≃ₗ[A]
        (ModuleCat.restrictScalars.{u + 1} φ).obj ((ModuleCat.uliftFunctor.{u + 1, u} B).obj M) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })) (fun _ => rfl)

private theorem csBridge_raise_restrict :
    Nonempty ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory ⋙ raise A ≅
      raise B ⋙ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory) :=
  ⟨CategoryTheory.Functor.mapDerivedCategorySquareIso (csBridge_raiseModule φ)⟩

end CsBridgeRaise

section Joint

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable {N : AllOrders.Normalized G} (J : JointCompletion N)

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction of scalars along the structure
map `A → Â`, on derived categories of modules in any universe. -/
@[expose] def restrictAdic : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A)) ⥤
    DerivedCategory (ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategory

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction of scalars along `A → Â` in the
universe above that of the chain algebras, where the prismatic cohomology lives. -/
@[expose] def restrictAdicRaised : DerivedCategory (ModuleCat.{u + 1} (AdicCompletion G.I A)) ⥤
    DerivedCategory (ModuleCat.{u + 1} A) :=
  (ModuleCat.restrictScalars.{u + 1} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategory

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11) (proof). Derived `(p,I)`-
completion over `A` of a module over the jointly completed ring `Â` is the restriction of its derived
`(p,Î)`-completion over `Â`: completion depends only on the ideal, and `Î = IÂ`. -/
theorem restrictCompletion_iso (p : Nat.Primes) :
    ∃ ρ : restrictAdic G ⋙ primeCompletionO G p ≅
        primeCompletion J.prism p ⋙ restrictAdic G,
      ∀ Z : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A)),
        (primeCompletionUnitO G p).app ((restrictAdic G).obj Z) ≫ ρ.hom.app Z =
          (restrictAdic G).map ((primeCompletionUnit J.prism p).app Z) := by
  refine csBridge_restrict (algebraMap A (AdicCompletion G.I A))
    ((Submodule.fg_span_singleton _).sup (prismFg_I G))
    ((Submodule.fg_span_singleton _).sup J.prism.locallyPrincipal.fg) ?_
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, ← J.ideal_eq]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The base `B` and its p-derivation are the
same for the original and the jointly completed input. The completed base `B = Â_(p,Î)` of the joint
completion is the `(p,I)`-adic completion of `A`, compatibly with the maps from `A`, and its
p-derivation `σₚ` restricts on `A` to the canonical p-derivation of the λ-structure of `A`. -/
theorem jointCompletion_base (p : Nat.Primes) :
    ∃ e : CompletedBase J.prism p ≃+* AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A,
      (∀ a : A, e (algebraMap (AdicCompletion G.I A) (CompletedBase J.prism p)
          (algebraMap A (AdicCompletion G.I A) a)) =
        algebraMap A (AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A) a) ∧
      ∀ a : A, e ((completedBaseEquiv J.prism p).symm
          ((J.prism.completedDeltaRing p (J.normalization.bounded p)).delta
            (completedBaseEquiv J.prism p
              (algebraMap (AdicCompletion G.I A) (CompletedBase J.prism p)
                (algebraMap A (AdicCompletion G.I A) a))))) =
        algebraMap A (AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A)
          (canonicalDelta G.lambda p a) := by
  have := N.noetherian
  have := N.torsionFree
  have hL : Ideal.span {(p.val : AdicCompletion G.I A)} ⊔ J.prism.I =
      (Ideal.span {(p.val : A)} ⊔ G.I).map (algebraMap A (AdicCompletion G.I A)) := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, ← J.ideal_eq]
  obtain ⟨e, he⟩ := csBridge_complete_twice G.I (Ideal.span {(p.val : A)} ⊔ G.I)
    G.locallyPrincipal.fg le_sup_right hL
  have hp : IsSMulRegular (AdicCompletion G.I A) (p.val : AdicCompletion G.I A) := by
    have h0 : IsSMulRegular A (p.val : A) := fun x y hxy =>
      sub_eq_zero.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp (by
        rw [nsmul_eq_mul, mul_sub, sub_eq_zero]
        exact hxy))
    have h1 := h0.of_flat (S := AdicCompletion G.I A)
    rwa [map_natCast] at h1
  have hδ (a : A) := csBridge_canonicalDelta (algebraMap A (AdicCompletion G.I A)) G.lambda
    G.special J.prism.lambda J.prism.special p hp (J.adams p.val p.property.ne_zero) a
  refine ⟨(completedBaseEquiv J.prism p).toRingEquiv.trans e, fun a => ?_, fun a => ?_⟩
  · exact (congrArg e ((completedBaseEquiv J.prism p).commutes _)).trans (he a)
  · refine (congrArg e ((completedBaseEquiv J.prism p).apply_symm_apply _)).trans ?_
    rw [(completedBaseEquiv J.prism p).commutes]
    refine (congrArg e ((J.prism.completedDeltaRing_apply p _ _).trans
      (congrArg _ (hδ a)))).trans ?_
    exact he _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The original chain `C_A^fac → C_A^et` over
`A`, built before any completion with the prime-power fractions `F`, is compared with the chain of
the jointly completed input, restricted to `A`. There are natural maps `κ` from the original
functors to the restricted ones, intertwining the comparison maps `θ`, and after derived `(p,I)`-
completion over `A` they become isomorphisms for every prime `p`. Thus the completed original
functors are the restricted completed functors, compatibly with the maps from the uncompleted
functors, which are the units. -/
theorem jointComparison_exists (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    ∃ (κF : factorialSectionsO f N .primePower ⟶
        factorialSections (J.structureMap f) J.normalization ⋙ restrictAdic G)
      (κE : etaleSectionsO f N .primePower ⟶
        etaleSections (J.structureMap f) J.normalization ⋙ restrictAdic G),
      κF ≫ Functor.whiskerRight (factorialToEtale (J.structureMap f) J.normalization)
          (restrictAdic G) = factorialToEtaleO f N .primePower ≫ κE ∧
      ∀ p : Nat.Primes, IsIso (Functor.whiskerRight κF (primeCompletionO G p)) ∧
        IsIso (Functor.whiskerRight κE (primeCompletionO G p)) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), second equivalence. The
second comparison over the original base: for the original, uncompleted chain with the prime-power
fractions, `LΛ_(p,I) C_A^fac(Y) ≃ RΓ_Δ(Y_p^(1)/B)` as functors of `Y` étale over `X`, where the
prismatic cohomology is that of the jointly completed prism, restricted to `A`. The ideal `(p,I)` is
that of the original base `A`.
-- TODO(later): compatibility of this isomorphism with the maps `κ` of `jointComparison_exists` and
-- with the isomorphism of `prismaticComparison` needs the commutation of the universe lift with the
-- restriction of scalars on derived categories, which the library does not have. -/
theorem prismaticComparisonO_exists (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (p : Nat.Primes) :
    letI : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
    Nonempty ((factorialSectionsO f N .primePower ⋙ primeCompletionO G p) ⋙ raise A ≅
      prismaticSections (J.structureMap f) J.normalization p ⋙
        restrictBase J.prism p ⋙ restrictAdicRaised G) := by
  have : Smooth (J.structureMap f) := (J.smooth_structureMap_iff f).mpr (by assumption)
  obtain ⟨κF, _, -, hκ⟩ := jointComparison_exists J f
  have := (hκ p).1
  obtain ⟨ρ, -⟩ := restrictCompletion_iso J p
  obtain ⟨σ⟩ := csBridge_raise_restrict (algebraMap A (AdicCompletion G.I A))
  obtain ⟨e, -⟩ := prismaticComparison_exists (J.structureMap f) J.normalization p
  let S := factorialSections (J.structureMap f) J.normalization
  let e₁ : factorialSectionsO f N .primePower ⋙ primeCompletionO G p ≅
      (S ⋙ primeCompletion J.prism p) ⋙ restrictAdic G :=
    asIso (Functor.whiskerRight κF (primeCompletionO G p)) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S ρ ≪≫ (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerRight e₁ (raise A) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (S ⋙ primeCompletion J.prism p) σ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (restrictAdicRaised G) ≪≫
    Functor.associator _ _ _⟩

end Joint

section Witness

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (non-vacuity). The hypotheses of the original chain
hold together over the integral prism of all orders: the identity `Spec ℤ → Spec(ℤ/I)` is smooth and
has a labelled chart `(U,V)` of the original base, with the smooth algebra of sections of `U` over
`A₀` generated by `V`. -/
theorem originalChain_witness :
    ∃ f : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)),
      Smooth f ∧ Nonempty (OEtaleChart AllOrders.intPrism f) := by
  let e : (ℤ ⧸ AllOrders.intPrism.I) ≃+* ℤ :=
    (Ideal.quotEquivOfEq AllOrders.intPrism_I).trans (RingEquiv.quotientBot ℤ)
  let f : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hf : Smooth f := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.Smooth.of_bijective e.bijective
  obtain ⟨C, -⟩ := OEtaleChart.labelsExist f
    ((equivSmallModel.{0} ((Spec (CommRingCat.of ℤ)).AffineEtaleᵒᵖ)).functor.obj
      (op (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of ℤ))))))
  exact ⟨f, hf, ⟨C⟩⟩

end Witness

end Masullo.ADIV.CompletedSupplements
