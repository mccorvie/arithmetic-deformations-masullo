module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalEta
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.StageDecalage_Imports

/-! Complete, Proposition I.3.1.5.1, p. 82. Testing a décalage comparison
modulo a second scalar, after flat localization. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.StageDecalage

open CategoryTheory Limits HomologicalComplex CochainComplex
open scoped TensorProduct ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

variable {R L : Type} [CommRing R] [CommRing L]

local notation "E[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

section Cones
open mappingCone

variable (c : R) {X Y : CochainComplex (ModuleCat.{0} R) ℤ}

private def incl (hX : ∀ i, IsSMulRegular (X.X i) c) (i : ℤ) :
    (decalage c X hX).X i ⟶ X.X i :=
  ModuleCat.ofHom (decalageCycles c X i).subtype

private def scale (hX : ∀ i, IsSMulRegular (X.X i) c) (i : ℤ) :
    X.X i ⟶ (decalage c X hX).X i :=
  ModuleCat.ofHom ((LinearMap.lsmul R (X.X i) c).codRestrict (decalageCycles c X i)
    (fun x => (mem_decalageCycles_iff _ _ _ _).mpr
      ⟨_, (map_smul (X.d i (i+1)).hom c x).symm⟩))

private theorem scale_incl (hX : ∀ i, IsSMulRegular (X.X i) c) (i : ℤ) :
    scale c hX i ≫ incl c hX i = c • 𝟙 _ := by
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem incl_scale (hX : ∀ i, IsSMulRegular (X.X i) c) (i : ℤ) :
    incl c hX i ≫ scale c hX i = c • 𝟙 _ := by
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem incl_d (hX : ∀ i, IsSMulRegular (X.X i) c) (i : ℤ) :
    incl c hX i ≫ X.d i (i+1) =
      c • ((decalage c X hX).d i (i+1) ≫ incl c hX (i+1)) := by
  rw [decalage_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (smul_decalageDiv c X hX i x).symm)

private theorem lift_incl (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    (NaturalEta.lift c hX hY u).f i ≫ incl c hY i = incl c hX i ≫ u.f i :=
  ModuleCat.hom_ext (LinearMap.ext (NaturalEta.lift_val c hX hY u i))

-- Coordinates on the two cones are (x, y) in degrees i+1 and i.
private def diagonal {X' Y' : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y) (v : X' ⟶ Y') (i : ℤ)
    (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i) :
    (mappingCone u).X i ⟶ (mappingCone v).X i :=
  (fst u).val.v i (i+1) rfl ≫ a ≫ (inl v).v (i+1) i (by omega) +
    (snd u).v i i (add_zero i) ≫ b ≫ (inr v).f i

@[reassoc]
private theorem diag_fst {X' Y' : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y) (v : X' ⟶ Y') (i : ℤ)
    (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i) :
    diagonal u v i a b ≫ (fst v).val.v i (i+1) rfl = (fst u).val.v i (i+1) rfl ≫ a := by
  simp [diagonal]

@[reassoc]
private theorem diag_snd {X' Y' : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y) (v : X' ⟶ Y') (i : ℤ)
    (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i) :
    diagonal u v i a b ≫ (snd v).v i i (add_zero i) = (snd u).v i i (add_zero i) ≫ b := by
  simp [diagonal]

private theorem diag_comp {X' Y' : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y) (v : X' ⟶ Y') (i : ℤ)
    (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i)
    (a' : X'.X (i+1) ⟶ X.X (i+1)) (b' : Y'.X i ⟶ Y.X i)
    (ha : a ≫ a' = c • 𝟙 _) (hb : b ≫ b' = c • 𝟙 _) :
    diagonal u v i a b ≫ diagonal v u i a' b' = c • 𝟙 _ := by
  apply ext_to u i (i+1) rfl
  · rw [Category.assoc, diag_fst, diag_fst_assoc, ha, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, diag_snd, diag_snd_assoc, hb, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp]


private def forward (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) : (mappingCone (NaturalEta.lift c hX hY u)).X i ⟶ (mappingCone u).X i :=
  diagonal (NaturalEta.lift c hX hY u) u i (c • incl c hX (i+1)) (incl c hY i)

private def backward (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) : (mappingCone u).X i ⟶ (mappingCone (NaturalEta.lift c hX hY u)).X i :=
  diagonal u (NaturalEta.lift c hX hY u) i (scale c hX (i+1)) (c • scale c hY i)

private theorem forward_backward (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    forward c hX hY u i ≫ backward c hX hY u i = (c * c) • 𝟙 _ := by
  apply diag_comp
  · rw [Linear.smul_comp, incl_scale, mul_smul]
  · rw [Linear.comp_smul, incl_scale, mul_smul]

private theorem backward_forward (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    backward c hX hY u i ≫ forward c hX hY u i = (c * c) • 𝟙 _ := by
  apply diag_comp
  · rw [Linear.comp_smul, scale_incl, mul_smul]
  · rw [Linear.smul_comp, scale_incl, mul_smul]

private theorem forward_comm (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    forward c hX hY u i ≫ (mappingCone u).d i (i+1) =
      c • ((mappingCone (NaturalEta.lift c hX hY u)).d i (i+1) ≫ forward c hX hY u (i+1)) := by
  apply ext_to u (i+1) (i+1+1) rfl
  · simp only [forward, Category.assoc, d_fst_v _ i _ _ rfl rfl, Preadditive.comp_neg,
      diag_fst_assoc, Linear.smul_comp, Linear.comp_smul, diag_fst,
      d_fst_v_assoc _ i _ _ rfl rfl, Preadditive.neg_comp, incl_d, smul_neg]
  · simp only [forward, Category.assoc, d_snd_v _ i _ rfl, Preadditive.comp_add, diag_snd,
      diag_fst_assoc, diag_snd_assoc, Linear.smul_comp, Linear.comp_smul,
      d_snd_v_assoc _ i _ rfl, Preadditive.add_comp, incl_d, lift_incl, smul_add]

private theorem cone_regular (u : X ⟶ Y) (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (i : ℤ) :
    IsSMulRegular ((mappingCone u).X i) c := by
  let e := (homotopyCofiber.XIsoBiprod u i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
  apply IsSMulRegular.of_injective e e.injective
  exact fun _ _ hxy => Prod.ext (hX _ (congrArg Prod.fst hxy)) (hY _ (congrArg Prod.snd hxy))

private theorem backward_comm (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    (mappingCone u).d i (i+1) ≫ backward c hX hY u (i+1) =
      c • (backward c hX hY u i ≫ (mappingCone (NaturalEta.lift c hX hY u)).d i (i+1)) := by
  let v := NaturalEta.lift c hX hY u
  have hreg := cone_regular c v
    (fun j => IsSMulRegular.submodule (decalageCycles c X j) _ (hX j))
    (fun j => IsSMulRegular.submodule (decalageCycles c Y j) _ (hY j)) (i+1)
  have : Mono ((c * c) • 𝟙 ((mappingCone v).X (i+1))) :=
    (ModuleCat.mono_iff_injective _).mpr (hreg.mul hreg)
  have : Mono (forward c hX hY u (i+1)) := by
    have : Mono (forward c hX hY u (i+1) ≫ backward c hX hY u (i+1)) := by
      rwa [forward_backward]
    exact mono_of_mono _ (backward c hX hY u (i+1))
  rw [← cancel_mono (forward c hX hY u (i+1)), Category.assoc, backward_forward,
    Linear.smul_comp, Category.assoc, ← Linear.comp_smul, ← forward_comm,
    ← Category.assoc, backward_forward, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, Category.id_comp]

-- Only three consecutive degrees are needed to compare homology. The weights
-- 1, c, c² in one direction and c², c, 1 in the other give actual chain maps.
private def forwardSc (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    (mappingCone (NaturalEta.lift c hX hY u)).sc' i (i+1) (i+1+1) ⟶
      (mappingCone u).sc' i (i+1) (i+1+1) where
  τ₁ := forward c hX hY u i
  τ₂ := c • forward c hX hY u (i+1)
  τ₃ := (c * c) • forward c hX hY u (i+1+1)
  comm₁₂ := by
    rw [Linear.comp_smul]
    exact forward_comm c hX hY u i
  comm₂₃ := by
    rw [Linear.comp_smul, Linear.smul_comp, mul_smul]
    exact congrArg (c • ·) (forward_comm c hX hY u (i+1))

private def backwardSc (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    (mappingCone u).sc' i (i+1) (i+1+1) ⟶
      (mappingCone (NaturalEta.lift c hX hY u)).sc' i (i+1) (i+1+1) where
  τ₁ := (c * c) • backward c hX hY u i
  τ₂ := c • backward c hX hY u (i+1)
  τ₃ := backward c hX hY u (i+1+1)
  comm₁₂ := by
    rw [Linear.comp_smul, Linear.smul_comp, mul_smul]
    exact congrArg (c • ·) (backward_comm c hX hY u i).symm
  comm₂₃ := by
    rw [Linear.smul_comp]
    exact (backward_comm c hX hY u (i+1)).symm

private theorem sc_comp (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y) (i : ℤ) :
    forwardSc c hX hY u i ≫ backwardSc c hX hY u i = ((c * c) * (c * c)) • 𝟙 _ := by
  ext : 1 <;> simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
    forwardSc, backwardSc, Linear.smul_comp, Linear.comp_smul, forward_backward,
    ShortComplex.smul_τ₁, ShortComplex.smul_τ₂, ShortComplex.smul_τ₃, ShortComplex.id_τ₁,
    ShortComplex.id_τ₂, ShortComplex.id_τ₃, mul_smul] <;> rfl

end Cones

section Transfer

private theorem scalar_retract {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
    [Category* D] [Balanced D] (F : C ⥤ D) {A B : C} (a : A ⟶ B) (b : B ⟶ A) (d : R)
    (hab : IsIso (F.map (a ≫ b))) (hd : IsIso (F.map (d • 𝟙 B))) :
    IsIso (F.map (d • 𝟙 A)) := by
  let v := F.map (d • 𝟙 A)
  let w := F.map (d • 𝟙 B)
  let i := F.map a
  let j := F.map b
  have hi : v ≫ i = i ≫ w := by
    dsimp only [i, v, w]
    rw [← F.map_comp, ← F.map_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have hj : w ≫ j = j ≫ v := by
    dsimp only [j, v, w]
    rw [← F.map_comp, ← F.map_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have : IsIso (i ≫ j) := by rw [F.map_comp] at hab; exact hab
  have : IsIso w := hd
  have : Mono i := mono_of_mono i j
  have : Epi j := epi_of_epi i j
  have : Mono (v ≫ i) := by rw [hi]; infer_instance
  have : Epi (j ≫ v) := by rw [← hj]; infer_instance
  have : Mono v := mono_of_mono v i
  have : Epi v := epi_of_epi j v
  exact isIso_of_mono_of_epi v

private theorem scalar_mul {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
    [Category* D] (F : C ⥤ D) (X : C) {c d : R}
    (hc : IsIso (F.map (c • 𝟙 X))) (hd : IsIso (F.map (d • 𝟙 X))) :
    IsIso (F.map ((c*d) • 𝟙 X)) := by
  have he : (c*d) • 𝟙 X = (c • 𝟙 X) ≫ (d • 𝟙 X) := by
    rw [Linear.smul_comp, Category.id_comp, mul_smul]
  rw [he, F.map_comp]
  infer_instance

private theorem transfer (g : R →+* L) (c d : R) {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (hX : ∀ i, IsSMulRegular (X.X i) c)
    (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y)
    (hc : QuasiIso (E[g].map (c • 𝟙 (mappingCone (NaturalEta.lift c hX hY u)))))
    (hd : QuasiIso (E[g].map (d • 𝟙 (mappingCone u)))) :
    QuasiIso (E[g].map (d • 𝟙 (mappingCone (NaturalEta.lift c hX hY u)))) := by
  let v := NaturalEta.lift c hX hY u
  let F := (ModuleCat.extendScalars g).mapShortComplex ⋙ ShortComplex.homologyFunctor _
  have aux (Z : CochainComplex (ModuleCat.{0} R) ℤ) (r : R) (i : ℤ) :
      QuasiIsoAt (E[g].map (r • 𝟙 Z)) (i+1) ↔
        IsIso (F.map (r • 𝟙 (Z.sc' i (i+1) (i+1+1)))) := by
    rw [quasiIsoAt_iff' _ i _ (i+1+1) (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]),
      ShortComplex.quasiIso_iff]
    rfl
  rw [quasiIso_iff]
  intro j
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j-1, by omega⟩
  apply (aux _ _ _).mpr
  refine scalar_retract F (forwardSc c hX hY u i) (backwardSc c hX hY u i) d ?_
    ((aux _ _ _).mp ((quasiIso_iff _).mp hd _))
  rw [sc_comp]
  have hc' := (aux (mappingCone v) c i).mp ((quasiIso_iff _).mp hc _)
  have hcc := scalar_mul F _ hc' hc'
  exact scalar_mul F _ hcc hcc

end Transfer

section Reduction
open Pretriangulated
open scoped Pointwise

section Principal

variable (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

/-- The reduction map on modules is surjective with kernel the multiples of the scalar. -/
theorem unit_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((u).app M) ∧ Function.Surjective ((u).app M) := by
  let I : Ideal R := Ideal.span {t}
  let e : ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) := TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((u).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero]
    unfold I
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

end Principal

private theorem quotient_zero (K : CochainComplex (ModuleCat.{0} R) ℤ) (t : R)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsZero (DerivedCategory.Q.obj (E[Ideal.Quotient.mk (Ideal.span {t})].obj K)) ↔
      QuasiIso (t • 𝟙 K) := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let U := (ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℤ)
  let η := (ModuleCat.extendRestrictScalarsAdj q).unit
  let π : K ⟶ U.obj (E[q].obj K) := {
    f := fun i => η.app (K.X i)
    comm' := fun i j _ => (η.naturality (K.d i j)).symm }
  have hex := unit_exact t
  have w : (t • 𝟙 K) ≫ π = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((hex _).1 _).mpr ⟨x, rfl⟩)
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    exact ModuleCat.shortComplex_shortExact _ (hex _).1 (hK i) (hex _).2
  have zero {T : Type} [CommRing T] (Z : CochainComplex (ModuleCat.{0} T) ℤ) :
      IsZero (DerivedCategory.Q.obj Z) ↔ QuasiIso (0 : Z ⟶ Z) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_zero,
      isIsoZero_iff_source_target_isZero, and_self]
  have hz : IsZero (DerivedCategory.Q.obj (E[q].obj K)) ↔
      IsZero (DerivedCategory.Q.obj (U.obj (E[q].obj K))) := by
    rw [zero, zero, ← quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q),
      Functor.map_zero]
  exact hz.trans ((Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished h)).trans
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _))

private theorem cone_zero (X Y : CochainComplex (ModuleCat.{0} R) ℤ) (u : X ⟶ Y) :
    IsZero (DerivedCategory.Q.obj (mappingCone u)) ↔ QuasiIso u :=
  (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished u)).trans
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _)

/-- Extension of scalars sends a scalar multiple of the identity to the
corresponding scalar multiple over the target ring. -/
theorem map_scalar (g : R →+* L) (t : R) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars g).map (t • 𝟙 M) = g t • 𝟙 ((ModuleCat.extendScalars g).obj M) := by
  let _ := g.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1 : L) ⊗ₜ[R] (t • x) = g t • ((1 : L) ⊗ₜ[R] x)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul',
    smul_eq_mul]
  rfl

private theorem quotient_iff (g : R →+* L) (hg : g.Flat) (t : R)
    {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) t) (hY : ∀ i, IsSMulRegular (Y.X i) t) :
    QuasiIso (E[(Ideal.Quotient.mk (Ideal.span {g t})).comp g].map u) ↔
      QuasiIso (E[g].map (t • 𝟙 (mappingCone u))) := by
  let C := mappingCone u
  let q := Ideal.Quotient.mk (Ideal.span {g t})
  let F := q.comp g
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have hreg (i : ℤ) : IsSMulRegular ((E[g].obj C).X i) (g t) := by
    have : Mono (t • 𝟙 (C.X i)) := (ModuleCat.mono_iff_injective _).mpr
      (cone_regular t u hX hY i)
    have hm := (ModuleCat.extendScalars g).map_mono (t • 𝟙 (C.X i))
    rw [map_scalar] at hm
    exact (ModuleCat.mono_iff_injective _).mp hm
  have he : E[g].map (t • 𝟙 C) = g t • 𝟙 (E[g].obj C) :=
    HomologicalComplex.Hom.ext (funext fun i => map_scalar g t (C.X i))
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp g q).symm (.up ℤ)
  have : (ModuleCat.extendScalars F).Additive :=
    (ModuleCat.extendRestrictScalarsAdj F).left_adjoint_additive
  let d : E[q].obj (E[g].obj C) ≅ mappingCone (E[F].map u) :=
    e.app C ≪≫ mappingCone.mapHomologicalComplexIso u (ModuleCat.extendScalars F)
  rw [he, ← cone_zero, ← quotient_zero _ _ hreg]
  exact (DerivedCategory.Q.mapIso d).isZero_iff.symm

end Reduction

section Localization

variable [Algebra R L] (M : Submonoid R) [IsLocalization M L]

local notation "pt[" a "]" => (RingHom.comp (Ideal.Quotient.mk
  (Ideal.map (algebraMap R L) (Ideal.span (Singleton.singleton a)))) (algebraMap R L))

include M in
private theorem reductionTest (t : R) {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) t) (hY : ∀ i, IsSMulRegular (Y.X i) t) :
    QuasiIso (E[pt[t]].map u) ↔ QuasiIso (E[algebraMap R L].map (t • 𝟙 (mappingCone u))) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact quotient_iff _ (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L M)) _ u hX hY

private theorem scalar_dvd {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
    [Category* D] (F : C ⥤ D) (X : C) {c d : R} (h : c ∣ d)
    (hd : IsIso (F.map (d • 𝟙 X))) : IsIso (F.map (c • 𝟙 X)) := by
  obtain ⟨k, rfl⟩ := h
  let f := F.map (c • 𝟙 X)
  let g := F.map (k • 𝟙 X)
  have : IsIso (f ≫ g) := by
    dsimp only [f, g]
    rw [← F.map_comp, Linear.smul_comp, Category.id_comp, ← mul_smul]
    exact hd
  have : IsIso (g ≫ f) := by
    dsimp only [f, g]
    rw [← F.map_comp, Linear.smul_comp, Category.id_comp, ← mul_smul, mul_comm]
    exact hd
  have : Mono f := mono_of_mono f g
  have : IsSplitEpi f := ⟨⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  exact isIso_of_mono_of_isSplitEpi f

include M in
/-- Paper: Complete Proposition I.3.1.5.1, p. 82. Suppose the comparison is an equivalence
after localizing and reducing modulo each of a family of factors and modulo a test scalar
`d`. For a divisor `c` of the product, it suffices to compare décalages modulo `c` to
deduce the comparison modulo `d`. -/
theorem quasiIso_lift (c d : R) {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (hX : ∀ i, IsSMulRegular (X.X i) c) (hY : ∀ i, IsSMulRegular (Y.X i) c) (u : X ⟶ Y)
    (hdX : ∀ i, IsSMulRegular (X.X i) d) (hdY : ∀ i, IsSMulRegular (Y.X i) d)
    (hd : QuasiIso (E[pt[d]].map u)) (s : Finset ℕ) (a : ℕ → R) (hc : c ∣ ∏ i ∈ s, a i)
    (ha : ∀ i ∈ s, (∀ j, IsSMulRegular (X.X j) (a i)) ∧
      (∀ j, IsSMulRegular (Y.X j) (a i)) ∧ QuasiIso (E[pt[a i]].map u))
    (hη : (∃ k : (R ⧸ Ideal.span {c}) →+* (L ⧸ (Ideal.span {c}).map (algebraMap R L)),
      k.Flat ∧ k.comp (Ideal.Quotient.mk _) = pt[c]) →
      QuasiIso (E[pt[c]].map u) → QuasiIso (E[pt[c]].map (NaturalEta.lift c hX hY u))) :
    QuasiIso (E[pt[d]].map (NaturalEta.lift c hX hY u)) := by
  let g := algebraMap R L
  let F := E[g] ⋙ DerivedCategory.Q
  let P (r : R) := IsIso (F.map (r • 𝟙 (mappingCone u)))
  have hp (r : R) (hx : ∀ j, IsSMulRegular (X.X j) r)
      (hy : ∀ j, IsSMulRegular (Y.X j) r) : QuasiIso (E[pt[r]].map u) ↔ P r :=
    (reductionTest (L := L) M r u hx hy).trans (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).symm
  have hprod : P (∏ i ∈ s, a i) := by
    refine Finset.prod_induction a P (fun _ _ => scalar_mul F _) ?_ ?_
    · dsimp only [P]
      rw [one_smul, F.map_id]
      infer_instance
    · intro i hi
      obtain ⟨hx, hy, hi'⟩ := ha i hi
      exact (hp _ hx hy).mp hi'
  have hq := (hp c hX hY).mpr (scalar_dvd F _ hc hprod)
  have he := hη (by
    let I := Ideal.span {c}
    refine ⟨algebraMap (R ⧸ I) (L ⧸ I.map g), RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat _ (Algebra.algebraMapSubmonoid (R ⧸ I) M)), ?_⟩
    exact RingHom.ext fun x => Ideal.Quotient.algebraMap_quotient_map_quotient x) hq
  apply (reductionTest (L := L) M d _ (fun j => IsSMulRegular.submodule (decalageCycles c X j) _ (hdX j))
    (fun j => IsSMulRegular.submodule (decalageCycles c Y j) _ (hdY j))).mpr
  apply transfer g c d hX hY u _ ((reductionTest (L := L) M d u hdX hdY).mp hd)
  exact (reductionTest (L := L) M c _ (fun j => IsSMulRegular.submodule (decalageCycles c X j) _ (hX j))
    (fun j => IsSMulRegular.submodule (decalageCycles c Y j) _ (hY j))).mp he

end Localization

section Transport

variable {T : Type} [CommRing T]

private theorem transport (f : R →+* L) (g : L →+* T) (hg : g.Flat)
    {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y)
    (hu : QuasiIso (E[f].map u)) : QuasiIso (E[g.comp f].map u) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive := Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality u).symm)).mp
    (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

/-- A change of coordinates on the target ring preserves the quasi-isomorphism test. -/
theorem equiv (f : R →+* L) (g : R →+* T) (e : L ≃+* T) (h : e.toRingHom.comp f = g)
    {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (u : X ⟶ Y) :
    QuasiIso (E[f].map u) ↔ QuasiIso (E[g].map u) := by
  subst g
  refine ⟨transport f _ (RingHom.Flat.of_bijective e.bijective) u, fun h => ?_⟩
  have k := transport _ e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective) u h
  rwa [show e.symm.toRingHom.comp (e.toRingHom.comp f) = f from
    RingHom.ext fun x => e.symm_apply_apply (f x)] at k

end Transport

section EtaProjectionHelpers

variable (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "G" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

private theorem sw339_38_eta_unit_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((u).app M) ∧ Function.Surjective ((u).app M) := by
  exact StageDecalage.unit_exact t M

private def sw339_38_eta_reduction (K : CochainComplex (ModuleCat.{0} R) ℤ) : K ⟶ (U).obj ((G).obj K) where
  f i := (u).app (K.X i)
  comm' i j _ := ((u).naturality (K.d i j)).symm

private theorem sw339_38_eta_quotient_iso (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ e : cokernel (t • 𝟙 K) ≅ (U).obj ((G).obj K),
      cokernel.π (t • 𝟙 K) ≫ e.hom = sw339_38_eta_reduction t K := by
  have w : (t • 𝟙 K) ≫ sw339_38_eta_reduction t K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ((sw339_38_eta_unit_exact t (K.X i)).1 _).mpr ⟨x, rfl⟩
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    obtain ⟨hex, hs⟩ := sw339_38_eta_unit_exact t (K.X i)
    exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs
  let a := cokernelIsCokernel (t • 𝟙 K)
  exact ⟨a.coconePointUniqueUpToIso h.gIsCokernel,
    a.comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one⟩

private theorem sw339_38_eta_reduction_iso_of_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i (x : K.X i), t • x = 0) : IsIso (sw339_38_eta_reduction t K) := by
  have hi (i : ℤ) : IsIso ((sw339_38_eta_reduction t K).f i) := by
    obtain ⟨hex, hs⟩ := sw339_38_eta_unit_exact t (K.X i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((u).app (K.X i)).hom).mpr ?_, hs⟩
    intro x hx
    obtain ⟨y, hy⟩ := (hex x).mp hx
    exact hy.symm.trans (hK i y)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sw339_38_eta_bockstein_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : (bockstein t K hK).X i) :
    t • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) x
  apply (Submodule.Quotient.mk_eq_zero (bocksteinRel t K i)).mpr
  exact Submodule.mem_sup_left ⟨y.val, rfl⟩

private theorem sw339_38_eta_reduce_projection {K W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hW : ∀ i (x : W.X i), t • x = 0)
    (π : cokernel (t • 𝟙 K) ⟶ W) (hπ : QuasiIso π) :
    QuasiIso ((G).map (cokernel.π (t • 𝟙 K) ≫ π)) := by
  let f := cokernel.π (t • 𝟙 K) ≫ π
  obtain ⟨e, he⟩ := sw339_38_eta_quotient_iso t K hK
  have hw := sw339_38_eta_reduction_iso_of_annihilated t W hW
  have hnat : sw339_38_eta_reduction t K ≫ (U).map ((G).map f) = f ≫ sw339_38_eta_reduction t W := by
    ext i : 1
    exact ((u).naturality (f.f i)).symm
  have h : (U).map ((G).map f) = e.inv ≫ π ≫ sw339_38_eta_reduction t W := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_epi (cokernel.π (t • 𝟙 K))).mp
    rw [← Category.assoc, he, hnat, ← Category.assoc]
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  rw [h]
  infer_instance

private def sw339_38_eta_class (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) : decalage t K hK ⟶ bockstein t K hK where
  f i := ModuleCat.ofHom (bocksteinRel t K i).mkQ
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [decalage_d]
    ext x
    exact bockstein_d_mk t K hK i x

private theorem sw339_38_eta_class_quasiIso {T : Type} [CommRing T]
    (ht : IsSMulRegular R t) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (f : R →+* T)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp q = f) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (sw339_38_eta_class t K hK)) := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨π, hπ, hclass⟩ := bockstein_projection ht K hK
  have he : sw339_38_eta_class t K hK = cokernel.π (t • 𝟙 (decalage t K hK)) ≫ π := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hclass i x).symm
  have hreg : ∀ i, IsSMulRegular ((decalage t K hK).X i) t :=
    fun i => IsSMulRegular.submodule (decalageCycles t K i) t (hK i)
  have hq : QuasiIso ((G).map (sw339_38_eta_class t K hK)) := by
    rw [he]
    exact sw339_38_eta_reduce_projection t hreg (sw339_38_eta_bockstein_annihilated t K hK) π hπ
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive := Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp q g).symm (.up ℤ)
  let v := sw339_38_eta_class t K hK
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality v).symm)).mp
    (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

/-- Specializing the class map to a flat algebra over the divisor gives a quasi-isomorphism. -/
theorem projection {T : Type} [CommRing T]
    (ht : IsSMulRegular R t) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (f : R →+* T)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp q = f) :
    ∃ π : E[f].obj (decalage t K hK) ⟶ E[f].obj (bockstein t K hK), QuasiIso π :=
  ⟨_, sw339_38_eta_class_quasiIso t ht K hK f hf⟩

end EtaProjectionHelpers

section EtaReduction

local notation "Ext[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

/-- Compare the class projections on the two décalages using the map on Bockstein classes. -/
theorem eta_reduction {R T : Type} [CommRing R] [CommRing T] (t : R)
    (ht : IsSMulRegular R t) {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (r : ∀ i, IsSMulRegular (X.X i) t) (s : ∀ i, IsSMulRegular (Y.X i) t)
    (f : R →+* T) (hflat : ∃ g : (R ⧸ Ideal.span {t}) →+* T,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (u : X ⟶ Y) (hu : QuasiIso (Ext[f].map u)) :
    QuasiIso (Ext[f].map (NaturalEta.lift t r s u)) := by
  let v := NaturalEta.lift t r s u
  let b := bocksteinIsoOfQuasiIso t r s f hflat u hu
  let πX := Ext[f].map (sw339_38_eta_class t X r)
  let πY := Ext[f].map (sw339_38_eta_class t Y s)
  have hx : QuasiIso πX := sw339_38_eta_class_quasiIso t ht X r f hflat
  have hy : QuasiIso πY := sw339_38_eta_class_quasiIso t ht Y s f hflat
  have hcomm : Ext[f].map v ≫ πY = πX ≫ b.hom := by
    ext i : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    let y : decalageCycles t Y i := (v.f i).hom x
    let ext := ModuleCat.extendScalars f
    change (ext.map ((sw339_38_eta_class t Y s).f i))
      (ext.map (v.f i) ((1 : T) ⊗ₜ[R,f] x)) =
      b.hom.f i (ext.map ((sw339_38_eta_class t X r).f i)
        ((1 : T) ⊗ₜ[R,f] x))
    have h₁ := ModuleCat.ExtendScalars.map_tmul f (v.f i) 1 x
    have h₂ := ModuleCat.ExtendScalars.map_tmul f ((sw339_38_eta_class t Y s).f i) 1 y
    have h₃ := ModuleCat.ExtendScalars.map_tmul f ((sw339_38_eta_class t X r).f i) 1 x
    have hb := bocksteinIsoOfQuasiIso_hom_tmul t r s f hflat u hu i 1 x y
      (NaturalEta.lift_val t r s u i x)
    exact (congrArg (ext.map ((sw339_38_eta_class t Y s).f i)) h₁).trans
      (h₂.trans (hb.symm.trans (congrArg (b.hom.f i) h₃.symm)))
  apply (quasiIso_iff_comp_right (Ext[f].map v) πY).mp
  rw [hcomm]
  infer_instance

end EtaReduction

end Masullo.ADII.Hab.PrimePower.StageDecalage
