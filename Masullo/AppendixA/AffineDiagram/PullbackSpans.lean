module

public import Masullo.AppendixA.AffineDiagram.CompletedDiagram
import Masullo.AppendixA.AffineDiagram.PullbackSpans_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.2, pp. 51–53: Definition 4.2.17 (`defn:affcomp-spans`, TeX lines 3263–3305) and
Lemma 4.2.18 (`lem:affcomp-evaluation`, TeX lines 3319–3411), preparing Lemma 4.2.19
(`lem:affcomp-mixed`, TeX lines 3413–3493; stated in `Sec4o2` as `mixed`, after the mixed
coefficient module of Proposition 4.1.10 is exposed in `Sec4o`–`Sec4o2`): the two spans for an
affine pullback and the ordinary evaluation of the graph with its chosen equations.

The reductions `L_{i,m} = L_i ⊗^L_Ŝ S_m` of (4.2.31) are identified with the complexes
`L_m(R_i, g_i)` of (4.2.16) by the canonical comparison `redIso` (derived to termwise reduction,
then `S_m ⊗_Ŝ M̂ = M/hᵐM`); the term comparisons `η_{i,m}` are those of Lemma 4.2.11
(`lastObjectIso`). The evaluation of Lemma 4.2.18 is prescribed (`isEvaluation`): the comparison of
coefficient modules `φ` (`MarkedCoeffComparison`, with `m!`-power bounds for `φ` and `φ⁻¹`), then
inverse Taylor and the augmentation (`coeffEval`), with bounded denominators and continuity after
clearing them; `markedReduction` justifies passing from derived reduction to the termwise model.

Level `m = 0` (the zero ring `S₀`) is an auxiliary extension throughout; printed precisions start
at `m = 1`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings ZeroObject
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Helpers for the termwise reduction `exists_redCochain` -/

section Sec4pRedExtend

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroObject C]
  [HasZeroMorphisms D] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

open scoped Classical in
/-- The termwise identification `ext(F K)ⁿ ≅ F (ext K)ⁿ`. -/
private def sec4p_red_extendMapXIso (i' : ι') :
    (((F.mapHomologicalComplex c).obj K).extend e).X i' ≅
      ((F.mapHomologicalComplex c').obj (K.extend e)).X i' :=
  if h : ∃ i, e.f i = i' then
    (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec) ≪≫
      F.mapIso ((K.extendXIso e h.choose_spec).symm)
  else
    IsZero.iso (HomologicalComplex.isZero_extend_X _ e i' (fun i hi ↦ h ⟨i, hi⟩))
      (F.map_isZero (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩)))

private theorem sec4p_red_extendMapXIso_hom {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapXIso e F K i').hom =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) := by
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  have key : ∀ (j : ι) (hj : e.f j = i'),
      (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom ≫
          F.map ((K.extendXIso e hj).inv) =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
          F.map ((K.extendXIso e hi).inv) := by
    intro j hj
    obtain rfl : j = i := e.injective_f (hj.trans hi.symm)
    rfl
  rw [sec4p_red_extendMapXIso, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _

/-- Extension by zero along an embedding commutes with a termwise functor. -/
private def sec4p_red_extendMapIso :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (sec4p_red_extendMapXIso e F K) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨j, rfl⟩ := hj
        rw [sec4p_red_extendMapXIso_hom e F K rfl, sec4p_red_extendMapXIso_hom e F K rfl,
          HomologicalComplex.extend_d_eq _ e rfl rfl, Functor.mapHomologicalComplex_obj_d,
          Functor.mapHomologicalComplex_obj_d, HomologicalComplex.extend_d_eq K e rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X e j' (fun j hj' ↦ hj ⟨j, hj'⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _)

private theorem sec4p_red_extendMapIso_hom_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapIso e F K).hom.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) :=
  (HomologicalComplex.Hom.isoOfComponents_hom_f _ _ _).trans (sec4p_red_extendMapXIso_hom e F K hi)

private theorem sec4p_red_extendMapIso_inv_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4p_red_extendMapIso e F K).inv.f i' =
      F.map ((K.extendXIso e hi).hom) ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv := by
  have h1 : (sec4p_red_extendMapIso e F K).inv.f i' ≫ (sec4p_red_extendMapIso e F K).hom.f i' =
      𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [sec4p_red_extendMapIso_hom_f e F K hi] at h1
  have h2 := congrArg (fun t ↦ t ≫ F.map ((K.extendXIso e hi).hom) ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv) h1
  simp only [Category.assoc, Category.id_comp] at h2
  rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id] at h2
  exact h2

end Sec4pRedExtend

section Sec4pRed

variable (m : ℕ)

private theorem sec4p_red_unit_le (M : ModuleCat.{0} S) :
    ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Submodule S M) ≤
      LinearMap.ker ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
        (algebraMap S (Sm m))).unit.app M).hom := by
  refine Submodule.smul_le.2 fun a ha y _ ↦ ?_
  have ha0 : algebraMap S (Sm m) a = 0 := by
    have : a ∈ RingHom.ker (algebraMap S (Sm m)) := by
      rw [ker_algebraMap_Sm, ← Ideal.span_singleton_pow]; exact ha
    exact this
  have key : ∀ u : (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M,
      (0 : Sm m) • u = 0 := fun u ↦ zero_smul _ u
  rw [LinearMap.mem_ker, map_smul, ModuleCat.restrictScalars.smul_def, ha0]
  exact key _

/-- `M/hᵐM → S_m ⊗_S M`. -/
private def sec4p_red_q (M : ModuleCat.{0} S) :
    (M ⧸ ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Submodule S M)) →ₗ[S]
      ((ModuleCat.restrictScalars (algebraMap S (Sm m))).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M)) :=
  Submodule.liftQ _ ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
        (algebraMap S (Sm m))).unit.app M).hom (sec4p_red_unit_le m M)

private theorem sec4p_red_q_mk (M : ModuleCat.{0} S) (y : M) :
    sec4p_red_q m M (Submodule.Quotient.mk y) = (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y :=
  rfl

private theorem sec4p_red_eval_smul (M : ModuleCat.{0} S) (a : Sh)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) :
    ∃ (s : S) (y : M), shToSm m a = algebraMap S (Sm m) s ∧
      AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y ∧
      AdicCompletion.eval (Ideal.span (Set.singleton h)) M m (a • x) =
        Submodule.Quotient.mk (s • y) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (a.val m)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val m)
  refine ⟨s, y, ?_, hy.symm, ?_⟩
  · have hle : ((Ideal.span (Set.singleton h)) ^ m • ⊤ : Ideal S) ≤
        (Ideal.span (Set.singleton h)) ^ m := by
      rw [smul_eq_mul, Ideal.mul_top]
    have h1 : AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m a =
        Ideal.Quotient.mk _ s := by
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ a hle, AdicCompletion.eval_apply, ← hs]
      rfl
    change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m) (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m a) = _
    rw [h1]
    rfl
  · change a.val m • x.val m = _
    rw [← hs, ← hy]
    rfl

/-- `M̂ → S_m ⊗_S M`, `x ↦ 1 ⊗ y` for `y` a lift of `x mod hᵐ`, as an `Ŝ`-linear map. -/
private def sec4p_red_piLin (M : ModuleCat.{0} S) :
    AdicCompletion (Ideal.span (Set.singleton h)) M →ₗ[Sh]
      ((ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M)) where
  toFun x := sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)
  map_add' x y := by
    rw [map_add, map_add]
    rfl
  map_smul' a x := by
    obtain ⟨s, y, h1, h2, h3⟩ := sec4p_red_eval_smul m M a x
    have e1 : sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m (a • x)) =
        sec4p_red_q m M (s • Submodule.Quotient.mk y) := by
      rw [h3, Submodule.Quotient.mk_smul]
    have e2 : sec4p_red_q m M (s • Submodule.Quotient.mk y) =
        s • sec4p_red_q m M (Submodule.Quotient.mk y) := map_smul _ _ _
    have e3 : (algebraMap S (Sm m) s) •
          (show (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M from
            sec4p_red_q m M (Submodule.Quotient.mk y)) =
        shToSm m a • (show (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M from
            sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)) := by
      rw [h1, h2]
    exact (e1.trans e2).trans e3

/-- `sec4p_red_piLin` as a morphism of `Ŝ`-modules. -/
private def sec4p_red_pi (M : ModuleCat.{0} S) :
    ADII.ToricPresentation.hCompletion.obj M ⟶
      (ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M) :=
  ModuleCat.ofHom (X := ADII.ToricPresentation.hCompletion.obj M)
    (Y := (ModuleCat.restrictScalars (shToSm m)).obj
        ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M))
    (sec4p_red_piLin m M)

private theorem sec4p_red_pi_apply (M : ModuleCat.{0} S)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) (y : M)
    (hxy : AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y) :
    (sec4p_red_pi m M).hom x = (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y := by
  change sec4p_red_q m M (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x) = _
  rw [hxy]
  rfl

/-- The termwise reduction `S_m ⊗_Ŝ M̂ → S_m ⊗_S M`. -/
private def sec4p_red_map (M : ModuleCat.{0} S) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).obj (ADII.ToricPresentation.hCompletion.obj M) ⟶
      (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (shToSm m)).homEquiv _ _).symm (sec4p_red_pi m M)

private theorem sec4p_red_map_apply (M : ModuleCat.{0} S)
    (x : AdicCompletion (Ideal.span (Set.singleton h)) M) (y : M)
    (hxy : AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x = Submodule.Quotient.mk y) :
    (sec4p_red_map m M).hom ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
      (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y := by
  have h1 := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply.{0, 0, 0} (f := shToSm m)
    (sec4p_red_map m M) x
  rw [sec4p_red_map, Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (sec4p_red_pi_apply m M x y hxy)

private theorem sec4p_red_map_naturality {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map (ADII.ToricPresentation.hCompletion.map f) ≫
        sec4p_red_map m N =
      sec4p_red_map m M ≫ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map f := by
  refine ModuleCat.ExtendScalars.hom_ext fun (x : AdicCompletion (Ideal.span (Set.singleton h)) M) ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span (Set.singleton h)) M m x)
  have hfy : AdicCompletion.eval (Ideal.span (Set.singleton h)) N m
      (AdicCompletion.map (Ideal.span (Set.singleton h)) f.hom x) =
        Submodule.Quotient.mk (f.hom y) := by
    exact (congrArg (LinearMap.reduceModIdeal ((Ideal.span (Set.singleton h)) ^ m) f.hom) hy).symm
  exact (sec4p_red_map_apply m N _ _ hfy).trans
    (congrArg (fun t ↦ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map f t)
      (sec4p_red_map_apply m M x y hy.symm)).symm

/-- The `ℕ`-indexed termwise reduction `S_m ⊗_Ŝ X̂ → S_m ⊗_S X`. -/
private def sec4p_red_psi (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapHomologicalComplex (.up ℕ)).obj
        ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X) ⟶
      (toSmC m).obj X where
  f n := sec4p_red_map m (X.X n)
  comm' i j _ := (sec4p_red_map_naturality m (X.d i j)).symm

end Sec4pRed

/-! ### The canonical reduction `L ⊗^L_Ŝ S_m ≃ L/hᵐL` -/

section Reduction

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.31). The `ℤ`-indexed complex of `Ŝ`-modules
underlying `overHat`: termwise `h`-adic completion, extended by zero. -/
@[expose] def hatZ (X : CochainComplex (ModuleCat.{0} S) ℕ) : CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor _).obj
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)

section Sec4pRedCochain

/-- The `ℤ`-indexed termwise reduction. -/
private def sec4p_red_cochain (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    (extShZ m).obj (hatZ X) ⟶ (extZ m).obj ((toSmC m).obj X) :=
  (sec4p_red_extendMapIso ComplexShape.embeddingUpNat
      (ModuleCat.extendScalars.{0, 0, 0} (shToSm m))
      ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)).inv ≫
    HomologicalComplex.extendMap (sec4p_red_psi m X) ComplexShape.embeddingUpNat

private theorem sec4p_red_cochain_f (X : CochainComplex (ModuleCat.{0} S) ℕ) (n : ℕ) :
    (sec4p_red_cochain m X).f (n : ℤ) =
      (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          ((((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom) ≫
        sec4p_red_map m (X.X n) ≫
          (((toSmC m).obj X).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv := by
  have h1 := sec4p_red_extendMapIso_inv_f ComplexShape.embeddingUpNat
    (ModuleCat.extendScalars.{0, 0, 0} (shToSm m))
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X)
    (rfl : (n : ℤ) = n)
  have h2 := HomologicalComplex.extendMap_f (sec4p_red_psi m X) ComplexShape.embeddingUpNat
    (rfl : (n : ℤ) = n)
  refine (HomologicalComplex.comp_f _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

end Sec4pRedCochain

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.31). The termwise reduction
`S_m ⊗_Ŝ q-Ω^•_{R,g} → q-Ω^•_{R,g}/hᵐ = L_m(R, g)`: in degree `n ≥ 0` it sends `1 ⊗ x` to the
class of any `y` representing `x` modulo `hᵐ`. -/
theorem exists_redCochain {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : (extShZ m).obj (hatZ g.complex) ⟶ (extZ m).obj (lComplex m g),
      ∀ (n : ℕ) (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n))
        (y : g.complex.X n),
        AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x = Submodule.Quotient.mk y →
        φ.f (n : ℤ) ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
            (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
              ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
            ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) =
          ((lComplex m g).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
            ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) := by
  have hspec : ∀ (n : ℕ) (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n))
      (y : g.complex.X n),
      AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x = Submodule.Quotient.mk y →
      (sec4p_red_cochain m g.complex).f (n : ℤ) ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) =
        ((lComplex m g).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y) := by
    intro n x y hxy
    have h1 : ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom)
        ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) = (1 : Sm m) ⊗ₜ[Sh, shToSm m] x := by
      have e : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫
          (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact congrArg (fun t ↦ (ConcreteCategory.hom t) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) e
    have h3 := congrArg (fun t ↦ (ConcreteCategory.hom t)
      ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
          ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x))) (sec4p_red_cochain_f m g.complex n)
    refine h3.trans ?_
    exact (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
        (rfl : (n : ℤ) = n)).inv ((sec4p_red_map m (g.complex.X n)).hom z)) h1).trans
      (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
        (rfl : (n : ℤ) = n)).inv z) (sec4p_red_map_apply m _ x y hxy))
  refine ⟨sec4p_red_cochain m g.complex, hspec, fun φ hφ ↦ ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have key : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫ φ.f (n : ℤ) =
        (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
          (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
            ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫
          (sec4p_red_cochain m g.complex).f (n : ℤ) := by
      refine ModuleCat.ExtendScalars.hom_ext
        fun (x : AdicCompletion (Ideal.span (Set.singleton h)) (g.complex.X n)) ↦ ?_
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
        (AdicCompletion.eval (Ideal.span (Set.singleton h)) _ m x)
      exact (hφ n x y hy.symm).trans (hspec n x y hy.symm).symm
    exact (cancel_epi ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapIso
      ((((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
        ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).symm)).hom).1 key
  · exact (HomologicalComplex.isZero_extend_X _ _ i (fun n hn ↦ hi ⟨n, hn⟩)).eq_of_tgt _ _

/-- Paper: Complete Definition A.4.2.19, p. 521. The termwise reduction `S_m ⊗_Ŝ L → L/hᵐL`. -/
def redCochain {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (extShZ m).obj (hatZ g.complex) ⟶ (extZ m).obj (lComplex m g) :=
  (exists_redCochain m g).exists.choose

/-- Paper: Complete Definition A.4.2.19, p. 521. The comparison `L ⊗^L_Ŝ S_m → L/hᵐL`: the comparison of
derived with termwise extension of scalars, followed by `redCochain`. -/
@[expose] def redMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (derivedReduction m).obj (overHat.obj g.complex) ⟶ DerivedCategory.Q.obj ((extZ m).obj (lComplex m g)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).comparison.app
      (hatZ g.complex) ≫
    DerivedCategory.Q.map (redCochain m g)

section RegularReduction

open scoped Pointwise
open CochainComplex.DerivedExtensionScalars

/-- The completion and extension by zero preserve regularity of the parameter. -/
private theorem sw340_n04_hat_regular (X : CochainComplex (ModuleCat.{0} S) ℕ)
    (hX : ∀ n, IsSMulRegular (X.X n) h) (i : ℤ) :
    IsSMulRegular ((hatZ X).X i) (algebraMap S Sh h) := by
  let K := (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    have hreg : IsSMulRegular (AdicCompletion (Ideal.span {h}) (X.X n)) (algebraMap S Sh h) :=
      (isSMulRegular_algebraMap_iff Sh).mpr (hX n).adicCompletion
    exact IsSMulRegular.of_injective e e.injective hreg
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn ↦ hi ⟨n, hn⟩))
    exact fun _ _ _ ↦ @Subsingleton.elim _ this _ _

/-- For a principal quotient, the adjunction unit is the cokernel of multiplication
by the generator. This also works with a specified target ring of the quotient. -/
private theorem sw340_n04_unit_exact {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) (t : A) (hs : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    (M : ModuleCat.{0} A) :
    Function.Exact (fun x : M => t • x) ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) ∧
      Function.Surjective ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) := by
  let B := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : B ≃ₗ[A] A ⧸ RingHom.ker f :=
    { a.toAddEquiv with
      map_smul' := fun r x => by
        let y : T := x
        change a (f r * y) = r • a y
        rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
        rfl }
  let q := TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)
  let e : ((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).obj M) ≃ₗ[A]
      M ⧸ (RingHom.ker f • (⊤ : Submodule A M)) :=
    (TensorProduct.congr b (LinearEquiv.refl A M)).trans q
  have he (x : M) : e ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) = Submodule.Quotient.mk x := by
    let u : B := (1 : T)
    have hu : b u = 1 := map_one a
    change q (TensorProduct.congr b (LinearEquiv.refl A M) (u ⊗ₜ[A] x)) = _
    rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hk,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

section PrincipalSurjection

-- Adapt the principal reduction argument of FramedSpecialFibre to the precision maps.
open HomologicalComplex
variable {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) (t : A)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj f)
local notation "extF" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation "resF" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)

/-- The quotient unit on complexes, after restricting scalars. -/
private def sw340_n04_reductionUnit (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    K ⟶ (resF).obj ((extF).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem sw340_n04_reduction_shortExact (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t}) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ w : (t • 𝟙 K) ≫ sw340_n04_reductionUnit f K = 0,
      (ShortComplex.mk (t • 𝟙 K) (sw340_n04_reductionUnit f K) w).ShortExact := by
  have w : (t • 𝟙 K) ≫ sw340_n04_reductionUnit f K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((sw340_n04_unit_exact f t hs hk (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hsur⟩ := sw340_n04_unit_exact f t hs hk (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hsur

/-- Compare the multiplication triangles of the two complexes over the source ring.
Restriction of scalars detects quasi-isomorphisms. -/
private theorem sw340_n04_reduction_quasiIso (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t})
    {P K : CochainComplex (ModuleCat.{0} A) ℤ} (q : P ⟶ K) [QuasiIso q]
    (hP : ∀ i, IsSMulRegular (P.X i) t) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    QuasiIso ((extF).map q) := by
  obtain ⟨wP, sP⟩ := sw340_n04_reduction_shortExact f t hs hk P hP
  obtain ⟨wK, sK⟩ := sw340_n04_reduction_shortExact f t hs hk K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := q
      τ₂ := q
      τ₃ := (resF).map ((extF).map q)
      comm₁₂ := by
        change q ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (q.f i)).symm }
  have hq : IsIso (DerivedCategory.Q.map q) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hq hq)

/-- The canonical comparison with ordinary extension is invertible for a
surjection with a regular principal kernel acting regularly in each degree.
Compare the multiplication triangles for a K-flat resolution and its target. -/
private theorem sw340_n04_comparison_of_regular (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t}) (ht : IsRegular t)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K) := by
  let D := totalDerivedExtensionScalars.{0,0,0} f
  obtain ⟨P, q, hP, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) t :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular ht
  have hred := sw340_n04_reduction_quasiIso f t hs hk q hreg hK
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral f).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hred
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    D.functor.map_isIso (DerivedCategory.Q.map q)
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ D.comparison.app K) := by
    rw [D.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

end PrincipalSurjection

/-- On a completed term the kernel of reduction is precisely the kernel of evaluation. -/
private theorem sw340_n04_unit_zero (M : ModuleCat.{0} S)
    (x : AdicCompletion (Ideal.span {h}) M) :
    (ModuleCat.extendRestrictScalarsAdj (shToSm m)).unit.app
        (ADII.ToricPresentation.hCompletion.obj M) x = 0 ↔
      AdicCompletion.eval (Ideal.span {h}) M m x = 0 := by
  have he := (sw340_n04_unit_exact _ _ (shToSm_witness m).1 (shToSm_witness m).2
    (ADII.ToricPresentation.hCompletion.obj M)).1 x
  rw [he, ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
    (Submodule.fg_span_singleton h), Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, ← map_pow]
  have hmul (y : AdicCompletion (Ideal.span {h}) M) :
      algebraMap S Sh (h ^ m) • y = h ^ m • y := algebraMap_smul Sh _ _
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, trivial, (hmul y).symm.trans hy⟩
  · rintro ⟨y, -, hy⟩
    exact ⟨y, (hmul y).trans hy⟩

private theorem sw340_n04_red_map_iso (M : ModuleCat.{0} S) : IsIso (sec4p_red_map m M) := by
  obtain ⟨he, hs⟩ := sw340_n04_unit_exact _ _ (algebraMap_Sm_surjective m) (ker_algebraMap_Sm m) M
  have hs' := (sw340_n04_unit_exact _ _ (shToSm_witness m).1 (shToSm_witness m).2
    (ADII.ToricPresentation.hCompletion.obj M)).2
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · refine (injective_iff_map_eq_zero (sec4p_red_map m M).hom).mpr fun z hz ↦ ?_
    obtain ⟨x, hx⟩ := hs' z
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {h}) M m x)
    have h0 := (sec4p_red_map_apply m M x y hy.symm).symm.trans
      ((congrArg (sec4p_red_map m M).hom hx).trans hz)
    obtain ⟨a, ha⟩ := (he y).mp h0
    refine hx.symm.trans ((sw340_n04_unit_zero m M x).mpr ?_)
    rw [← hy, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul]
    exact ⟨a, trivial, ha⟩
  · intro z
    obtain ⟨y, hy⟩ := hs z
    exact ⟨_, (sec4p_red_map_apply m M (AdicCompletion.of _ _ y) y
      (AdicCompletion.eval_of _ _ _ _)).trans hy⟩

private theorem sw340_n04_reduction_iso (X : CochainComplex (ModuleCat.{0} S) ℕ)
    (hX : ∀ n, IsSMulRegular (X.X n) h) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (shToSm m)).comparison.app (hatZ X) ≫
      DerivedCategory.Q.map (sec4p_red_cochain m X)) := by
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  have hc := sw340_n04_comparison_of_regular _ _ (shToSm_witness m).1 (shToSm_witness m).2
    (hh.adicCompletion.pow m) (hatZ X) (fun i ↦ (sw340_n04_hat_regular X hX i).pow m)
  have (n : ℕ) : IsIso ((sec4p_red_psi m X).f n) := sw340_n04_red_map_iso m (X.X n)
  have := HomologicalComplex.Hom.isIso_of_components (sec4p_red_psi m X)
  have he : IsIso (HomologicalComplex.extendMap (sec4p_red_psi m X) ComplexShape.embeddingUpNat) :=
    inferInstanceAs (IsIso ((ComplexShape.embeddingUpNat.extendFunctor _).map (sec4p_red_psi m X)))
  exact IsIso.comp_isIso' hc (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _
    (IsIso.comp_isIso' (Iso.isIso_inv _) he))

/-- Identify the chosen reduction with the natural termwise map by its defining formula. -/
private theorem sw340_n04_red_eq {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    redCochain m g = sec4p_red_cochain m g.complex := by
  refine (exists_redCochain m g).unique (exists_redCochain m g).exists.choose_spec ?_
  intro n x y hxy
  have h1 : ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
        (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
          ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom)
      ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
        (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
          ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
        ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) = (1 : Sm m) ⊗ₜ[Sh, shToSm m] x := by
    have e : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
        (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
          ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv ≫
        (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
        (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
          ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact congrArg (fun t ↦ (ConcreteCategory.hom t) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x)) e
  have h3 := congrArg (fun t ↦ (ConcreteCategory.hom t)
    ((ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).map
        (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj g.complex).extendXIso
          ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv
        ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x))) (sec4p_red_cochain_f m g.complex n)
  refine h3.trans ?_
  exact (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
      (rfl : (n : ℤ) = n)).inv ((sec4p_red_map m (g.complex.X n)).hom z)) h1).trans
    (congrArg (fun z ↦ ((lComplex m g).extendXIso ComplexShape.embeddingUpNat
      (rfl : (n : ℤ) = n)).inv z) (sec4p_red_map_apply m _ x y hxy))

end RegularReduction

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("reduction of this complex modulo `hᵐ` computes its derived
reduction, using the two-term free resolution of `S_m`"). The comparison is an isomorphism, since
the terms of `q-Ω^•_{R,g}` are `h`-torsion-free and `h`-complete. -/
theorem isIso_redMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    IsIso (redMap m g) := by
  have := g.smooth
  have hr : IsSMulRegular R (h : S) :=
    Module.Flat.isSMulRegular_of_isRegular (Polynomial.monic_X_sub_C 1).isRegular
  have hr' := (isSMulRegular_algebraMap_iff R).mpr hr
  have hc : IsSMulRegular (AdicCompletion (hIdeal R) R) (h : S) :=
    (isSMulRegular_algebraMap_iff R).mp hr'.adicCompletion
  rw [redMap, sw340_n04_red_eq]
  exact sw340_n04_reduction_iso m g.complex (fun _ ↦ IsSMulRegular.pi fun _ ↦ hc)

/-- Paper: Complete Definition A.4.2.19, p. 521, displays (A.4.2.31), with (A.4.2.16) on p. 48. The canonical
identification `L ⊗^L_Ŝ S_m ≃ L_m(R, g)`. -/
def redIso {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (derivedReduction m).obj (overHat.obj g.complex) ≅ DerivedCategory.Q.obj ((extZ m).obj (lComplex m g)) :=
  @asIso _ _ _ _ (redMap m g) (isIso_redMap m g)

end Reduction

/-! ### Definition 4.2.17: the two spans for an affine pullback -/

section Spans

/-- Paper: Complete Definition A.4.2.19, p. 521, display (ADI 4.2.32). The source map of the integral span,
`j^M_1 = k₂ J^•(Φ̂) ℓ₁ : L₁ → K^M`, for framed presentations `T` of `g₁` and `U` of `g₂` and a
parameter lift `l` of `φ` (`K^M` is the complex `U.complex` of the chosen target presentation,
enlarged by the source variables). The target map is `j^M_2 = U.j = k₂ ℓ₂`. -/
@[expose] def jM1 {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
    {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂} {φ : R₁ →ₐ[S] R₂}
    (T : FramedPresentation g₁) (U : FramedPresentation g₂)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    g₁.complex ⟶ U.complex :=
  T.ell ≫ l.map ≫ U.k

/-- Paper: Complete Definition A.4.2.19, p. 521, display (ADI 4.2.32). The integral pullback is
`f*_int = (j^M_2)⁻¹ j^M_1` for every choice of presentations and parameter lift. -/
theorem pullback_eq_span {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    letI := U.isIso_j
    AffineChart.map (X := X) (Y := Y) φ = overHat.map (jM1 T U l) ≫ inv (overHat.map U.j) :=
  AffineChart.map_of_lift φ T U l

variable (m : ℕ) (Ch : Choices)

/-- Paper: Complete Definition A.4.2.19, p. 521. The term comparison
`η_{R,m} : L_R ⊗^L_Ŝ S_m ≃ L_m(R, g) ≃ F_m((R))` of Lemma 4.2.11 on the singleton string. -/
def etaR (R : AffObj) (hR : SpecialNonempty R) :
    (derivedReduction m).obj (overHat.obj (Ch.chart R).complex) ≅ (arithDiagram m Ch).obj (singleton R) :=
  redIso m (Ch.chart R) ≪≫ lastObjectIso m Ch (singleton R) hR ≪≫
    DerivedCategory.Q.mapIso (eqToIso (fiberFunctor_obj m Ch (singleton R) hR).symm)

/-- Paper: Complete Definition A.4.2.19, p. 521, display (A.4.2.33) on p. 52. The arithmetic pullback
`f*_{ar,m} = (u_{2,m} η_{2,m})⁻¹ u_{1,m} η_{1,m} : L_{1,m} → L_{2,m}`, where `u_{i,m}` is induced by
the inclusion of the `i`th endpoint into `(f)`; the inverse exists since the second endpoint
preserves the last algebra. Here `R₂/hR₂ ≠ 0` (otherwise both targets vanish). -/
def arPullback {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : SpecialNonempty R₂) :
    (derivedReduction m).obj (overHat.obj (Ch.chart R₁).complex) ⟶
      (derivedReduction m).obj (overHat.obj (Ch.chart R₂).complex) :=
  letI := isIso_targetFace m Ch f
  (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫ (arithDiagram m Ch).map (sourceFace f) ≫
    inv ((etaR m Ch R₂ h₂).hom ≫ (arithDiagram m Ch).map (targetFace f))

/-- Paper: Complete Definition A.4.2.19, p. 521. Equivalently `f*_{ar,m} = η₂⁻¹ T_{12} η₁` with the edge
pullback of Example 4.2.2. -/
theorem arPullback_eq_edge {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : SpecialNonempty R₂) :
    arPullback m Ch f h₂ = (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫
      edgePullback m Ch f ≫ (etaR m Ch R₂ h₂).inv := by
  have := isIso_targetFace m Ch f
  have hinv : inv ((etaR m Ch R₂ h₂).hom ≫ (arithDiagram m Ch).map (targetFace f)) =
      inv ((arithDiagram m Ch).map (targetFace f)) ≫ (etaR m Ch R₂ h₂).inv := by
    rw [IsIso.inv_comp, IsIso.Iso.inv_hom]
  unfold arPullback edgePullback
  rw [hinv, Category.assoc]

/-- Paper: Complete Definition A.4.2.19, p. 521. "By Proposition 4.2.12, (A.4.2.33) is the morphism `𝒬_m(f)`
under the term identifications", for every strict model `K` with a coherent unit `H`. -/
theorem arPullback_eq_qm (K : KanModel Ch) (H : Coherent K) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂)
    (h₂ : SpecialNonempty R₂) :
    arPullback m Ch f h₂ = (etaR m Ch R₁ (specialNonempty_of_hom f h₂)).hom ≫
      (qmUnit K H m).hom.app (singleton R₁) ≫ (qm K m).map f ≫
        (qmUnit K H m).inv.app (singleton R₂) ≫ (etaR m Ch R₂ h₂).inv := by
  rw [arPullback_eq_edge, edgePullback_eq_qm K H m f, eqToHom_refl, Category.id_comp]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end Spans

/-! ### Helpers for the non-vacuity witness `ordEnvMod_witness` -/

section Sec4pOrdHelpers

/-- A tower limit is nonzero as soon as one of its levels is a proper ideal. -/
private theorem sec4p_ord_limit_nontrivial {R : Type*} [CommRing R] (F : System R)
    (n : ℕ) (hn : F.level n ≠ ⊤) : Nontrivial F.limit := by
  refine ⟨⟨1, 0, fun h10 ↦ hn ?_⟩⟩
  have h1 : (1 : R ⧸ F.level n) = 0 := congrArg (fun x : F.limit ↦ x.val n) h10
  rw [Ideal.eq_top_iff_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

/-- The factorial completion of an ordinary envelope of `J ⊆ B` is nonzero when `B/J` is. -/
private theorem sec4p_ord_env_nontrivial (A : DividedPowerRing.{0}) {B : Type}
    [CommRing B] (f : A →+* B) (J : Ideal B) (hJ : A.ideal.map f ≤ J) [Nontrivial (B ⧸ J)] :
    Nontrivial (pdSystem (ordinaryEnvelope A f J hJ).object.dividedPowers).limit := by
  obtain ⟨-, p, -, -, -, hker, -⟩ :=
    Crystalline.dividedPowerEnvelope_factorization A f J hJ (ordinaryEnvelope A f J hJ)
  refine sec4p_ord_limit_nontrivial _ 1 fun htop ↦ ?_
  have h1 : (1 : (ordinaryEnvelope A f J hJ).object.carrier) ∈
      (pdSystem (ordinaryEnvelope A f J hJ).object.dividedPowers).level 1 :=
    htop ▸ Submodule.mem_top
  obtain ⟨y, hy, hy1⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
  have hy' : y ∈ (ordinaryEnvelope A f J hJ).object.ideal := by
    have := (ordinaryEnvelope A f J hJ).object.dividedPowers.pdFiltration_one
    exact this ▸ hy
  have hpy : p y = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact hy'
  have hp1 : p 1 = 0 := by
    rw [← hy1, smul_eq_mul, map_mul, hpy, mul_zero]
  rw [map_one] at hp1
  exact one_ne_zero hp1

/-- The `h`-adic ideal of the polynomial line is proper (specialize `q ↦ 1`, `x ↦ 0`). -/
private theorem sec4p_ord_hIdeal_line_ne_top : hIdeal P[1] ≠ ⊤ := by
  intro htop
  let φ : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : φ (algebraMap S P[1] h) = 0 := by
    simp [φ, Masullo.ADII.h]
  have h1 : (1 : P[1]) ∈ hIdeal P[1] := htop ▸ Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg φ hc
  rw [map_mul, hφ, zero_mul, map_one] at this
  exact one_ne_zero this

/-- The polynomial line with its identity chart. -/
private def sec4p_ord_X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩

/-- The polynomial line presented by itself, with no equations. -/
private def sec4p_ord_pres : Presentation P[1] sec4p_ord_X.ring where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private instance sec4p_ord_instIsEmptyArity : IsEmpty (Fin sec4p_ord_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private instance sec4p_ord_instIsEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

private def sec4p_ord_T : FramedPresentation sec4p_ord_X.chart where
  toPolynomialPresentation := ⟨1, sec4p_ord_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ sec4p_ord_instIsEmptyArity sec4p_ord_instIsEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private theorem sec4p_ord_quot_nontrivial :
    Nontrivial (Rm P[1] 1 ⧸ (RingHom.ker (AlgHom.id S P[1]).toRingHom).map (rmMk P[1] 1)) := by
  have hker : RingHom.ker (AlgHom.id S P[1]).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [hker, Ideal.map_bot, Ideal.Quotient.nontrivial_iff]
  intro hbt
  have hsub : Subsingleton (Rm P[1] 1) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ (⊥ : Ideal (Rm P[1] 1)) := hbt ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Ideal (Rm P[1] 1)) := hbt ▸ Submodule.mem_top
    rw [Ideal.mem_bot.mp ha, Ideal.mem_bot.mp hb]
  have h1 : (Ideal.Quotient.mk (hIdeal P[1] ^ 1) (1 : P[1])) = 0 :=
    @Subsingleton.elim (Rm P[1] 1) hsub _ _
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one] at h1
  exact sec4p_ord_hIdeal_line_ne_top ((Ideal.eq_top_iff_one _).mpr h1)

end Sec4pOrdHelpers

/-! ### Lemma 4.2.18: ordinary evaluation of the graph with its chosen equations -/

section Evaluation

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.20, p. 522. Inverting `m!` on complexes of `S_m`-modules,
`M ↦ S_m[1/m!] ⊗_{S_m} M` (exact). -/
@[expose] def locCC :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (SmLoc m)) ℕ :=
  (ModuleCat.extendScalars.{0, 0, 0} (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℕ)

section TaylorDescent

-- Use the same integral basis and rationalization test as in ArithmeticFibre.
/-- Reduction modulo `hᵐ` is base change from `S` to `S_m`. -/
private theorem sw340_n04_rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

/-- The exterior powers of differentials at precision `hᵐ` are torsion-free over `ℤ`. -/
private theorem sw340_n04_forms_torsionFree {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) := by
  let P := MvPolynomial (Fin d) S
  let B := Rm R m
  let : Algebra P R := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P R := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P R := g.etale.toAlgebra
  let : Algebra R B := (rmMk R m).toRingHom.toAlgebra
  let : IsScalarTower S R B := IsScalarTower.of_algHom (rmMk R m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) R B := sw340_n04_rm_pushout R m rfl
  let : Algebra.Smooth S R := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) R B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P R)
  let b' := (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) R B)
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b'.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

private theorem sw340_n04_rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

/-- An integral lift exists degreewise and respects differentials by injectivity. -/
private theorem sw340_n04_lift {A : Type} [CommRing A]
    {K L T : CochainComplex (ModuleCat.{0} A) ℕ} (u : L ⟶ T) (f : K ⟶ T)
    (hi : ∀ r, Function.Injective (u.f r))
    (hf : ∀ r (x : K.X r), ∃ y, u.f r y = f.f r x) :
    ∃ p : K ⟶ L, ∀ r (x : K.X r), u.f r (p.f r x) = f.f r x := by
  choose p hp using hf
  let q (r : ℕ) : K.X r ⟶ L.X r := ModuleCat.ofHom
    { toFun := p r
      map_add' := fun x y ↦ hi r (by rw [hp, map_add, map_add, hp, hp])
      map_smul' := fun a x ↦ hi r (by rw [hp, map_smul, map_smul, hp]; rfl) }
  have he (r) (x : K.X r) : u.f r (q r x) = f.f r x := hp r x
  have hc (i j : ℕ) : q i ≫ L.d i j = K.d i j ≫ q j := by
    have : Mono (u.f j) := (ModuleCat.mono_iff_injective _).mpr (hi j)
    have he' (r) : q r ≫ u.f r = f.f r := ModuleCat.hom_ext (LinearMap.ext (he r))
    rw [← cancel_mono (u.f j), Category.assoc, Category.assoc, ← u.comm, ← Category.assoc,
      he', he', f.comm]
  exact ⟨⟨q, fun i j _ ↦ hc i j⟩, he⟩

open scoped Classical

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d)

/-- The reduced single-symbol forms generate additively since the base map is surjective. -/
private theorem sw340_n04_induction (r : ℕ) (p : (lComplex m g).X r → Prop)
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R),
      p ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)))
    (x : (lComplex m g).X r) : p x := by
  let u := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.app (g.complex.X r)
  obtain ⟨y, hy⟩ := (sw340_n04_unit_exact _ _ (algebraMap_Sm_surjective m)
    (ker_algebraMap_Sm m) (g.complex.X r)).2 x
  let z : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R := y
  let b (I : Fin r ↪o Fin d) : g.complex.X r := fun K ↦ if K = I then z I else 0
  have hsum : ∑ I, b I = y := by
    change ∑ I, (fun K ↦ if K = I then z I else 0) = z
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  have h : ∑ I, (u (b I) : (lComplex m g).X r) = x :=
    (map_sum u.hom b Finset.univ).symm.trans ((congrArg u hsum).trans hy)
  rw [← h]
  exact Finset.sum_induction _ p ha hz (fun I _ ↦ hs I (z I))

private theorem sw340_n04_clear {r : ℕ} (I : Fin r ↪o Fin d)
    (b : AdicCompletion (hIdeal R) R) (y : Rm R m)
    (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) *
      taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m))) :
    (ratUnitC m (dComplex m R)).f r
      ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
        (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) :
        (dComplex m R).X r) =
    ((taylorDenom m : ℤ) • taylorEvalQ m g).f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) := by
  have hc (a : (dComplex m R).X r) :
      a ⊗ₜ[ℤ] (1 : ℚ) = (taylorDenom m : ℤ) • (a ⊗ₜ[ℤ] (taylorDenom m : ℚ)⁻¹) := by
    rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (taylorDenom_witness.2 m).ne')]
  exact (hc _).trans (congrArg (fun a : ((ratCC m).obj (dComplex m R)).X r ↦
    (taylorDenom m : ℤ) • a) (taylorEvalQ_spec m g r I b y hy).symm)

include g in
private theorem sw340_n04_rat_inj (r : ℕ) :
    Function.Injective ((ratUnitC m (dComplex m R)).f r) := by
  have : Module.IsTorsionFree ℤ ((dComplex m R).X r) := sw340_n04_forms_torsionFree g m r
  exact (injective_iff_map_eq_zero _).mpr (sw340_n04_rat_unit_injective m _)

private theorem sw340_n04_integral :
    ∃ p : lComplex m g ⟶ dComplex m R, ∀ r (x : (lComplex m g).X r),
      (ratUnitC m (dComplex m R)).f r (p.f r x) =
        ((taylorDenom m : ℤ) • taylorEvalQ m g).f r x := by
  refine sw340_n04_lift _ _ (sw340_n04_rat_inj m g) fun r ↦ ?_
  refine sw340_n04_induction m g r _ ⟨0, (map_zero _).trans (map_zero _).symm⟩ ?_ ?_
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)⟩
  · intro I b
    obtain ⟨y, hy⟩ := (taylorDenom_clears g m I (AdicCompletion.evalₐ (hIdeal R) m b)).2
    exact ⟨_, sw340_n04_clear m g I b y hy.symm⟩

private theorem sw340_n04_denom_unit : IsUnit (taylorDenom m : SmLoc m) := by
  let : IsLocalization.Away (m.factorial : Sm m) (SmLoc m) :=
    inferInstanceAs (IsLocalization.Away _ (Localization.Away (m.factorial : Sm m)))
  have hu := IsLocalization.Away.algebraMap_isUnit («S» := SmLoc m) (m.factorial : Sm m)
  rw [map_natCast] at hu
  rw [taylorDenom, Nat.cast_pow]
  exact hu.pow _

end TaylorDescent

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.35). The inverse Taylor map
`T_g⁻¹ : L_m(R, g)[1/m!] → D_m(R)[1/m!]`: the form `b dx_I` goes to
`T_I⁻¹(b̄) dg(x_{I₁}) ∧ ⋯ ∧ dg(x_{I_r})`; with `T_I⁻¹(b̄) = c_m⁻¹ y` (`taylorDenom_clears`), this is
`c_m · T_g⁻¹(b dx_I) = y dg(x_I)`. -/
theorem exists_taylorEvalLoc {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : (locCC m).obj (lComplex m g) ⟶ (locCC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
            taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) →
          (taylorDenom m : SmLoc m) • φ.f r ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
              ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
                (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R) :
                (lComplex m g).X r)) =
            (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
              ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
                (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) :
                (dComplex m R).X r) := by
  obtain ⟨p, hp⟩ := sw340_n04_integral m g
  have hu := sw340_n04_denom_unit m
  obtain ⟨φ, hφ⟩ := hu.smul_bijective.surjective ((locCC m).map p)
  let u := fun r ↦ (ModuleCat.extendRestrictScalarsAdj
    (algebraMap (Sm m) (SmLoc m))).unit.app ((lComplex m g).X r)
  have hs (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m)
      (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) *
        taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m))) :
      (taylorDenom m : SmLoc m) • φ.f r (u r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R))) =
      (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
        ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
          (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) :
          (dComplex m R).X r) := by
    let x : (lComplex m g).X r := (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)
    have he := sw340_n04_rat_inj m g r ((hp r x).trans (sw340_n04_clear m g I b y hy).symm)
    exact (congrArg (fun a ↦ a.f r (u r x)) hφ).trans
      (congrArg (fun z : (dComplex m R).X r ↦
        (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)] z) he)
  refine ⟨φ, hs, fun ψ hψ ↦ HomologicalComplex.hom_ext _ _ fun r ↦ ?_⟩
  refine ModuleCat.ExtendScalars.hom_ext (M := (lComplex m g).X r) ?_
  refine sw340_n04_induction m g r (fun x ↦ ψ.f r (u r x) = φ.f r (u r x)) ?_ ?_ ?_
  · rw [map_zero]
    exact (map_zero (ψ.f r).hom).trans (map_zero (φ.f r).hom).symm
  · intro x y hx hy
    rw [map_add]
    exact (map_add (ψ.f r).hom _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (φ.f r).hom _ _).symm)
  · intro I b
    obtain ⟨y, hy⟩ := (taylorDenom_clears g m I (AdicCompletion.evalₐ (hIdeal R) m b)).2
    exact hu.smul_left_cancel.mp ((hψ r I b y hy.symm).trans (hs r I b y hy.symm).symm)

/-- Paper: Complete Lemma A.4.2.20, p. 522. The inverse Taylor map after inverting `m!`. -/
def taylorEvalLoc {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (locCC m).obj (lComplex m g) ⟶ (locCC m).obj (dComplex m R) :=
  (exists_taylorEvalLoc m g).exists.choose

/-- Paper: Complete Lemma A.4.2.20, p. 522. Ordinary divided-power envelope of the reduced kernel modulo `hᵐ`,
`ker(ε) · A/hᵐA ⊆ A/hᵐA`, with zero base PD ideal (as in `Presentation.classicalEnvelope` for
`m = 1`). -/
@[expose] def ordEnvMod {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : ADI.Presentation A R) (m : ℕ) :=
  ordinaryEnvelope (Crystalline.botDPRing (Rm A m)) (RingHom.id (Rm A m))
    ((RingHom.ker U.ε.toRingHom).map (rmMk A m))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Lemma A.4.2.20, p. 522. The structure map `A → A/hᵐA → D_ord → D_ord^∧` into the
factorial completion (GB 2.1.4) of the ordinary envelope modulo `hᵐ`. -/
@[expose] def ordEnvModOf {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : ADI.Presentation A R) (m : ℕ) :
    A →+* (pdSystem (ordEnvMod U m).object.dividedPowers).limit :=
  (pdSystem (ordEnvMod U m).object.dividedPowers).of.comp
    ((ordEnvMod U m).algebraMap.toRingHom.comp (rmMk A m).toRingHom)

/-- Paper: Complete Lemma A.4.2.20, p. 522. Non-vacuity of `ordEnvMod`: for the polynomial line presented by
itself (no equations) at precision `h`, the factorial completion of the ordinary envelope is
nonzero. -/
theorem ordEnvMod_witness : ∃ (X : AffineChart) (U : FramedPresentation X.chart),
    Nontrivial (pdSystem (ordEnvMod U.data 1).object.dividedPowers).limit := by
  refine ⟨sec4p_ord_X, sec4p_ord_T, ?_⟩
  have := sec4p_ord_quot_nontrivial
  exact sec4p_ord_env_nontrivial (Crystalline.botDPRing (Rm P[1] 1)) (RingHom.id (Rm P[1] 1))
    ((RingHom.ker (AlgHom.id S P[1]).toRingHom).map (rmMk P[1] 1))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Lemma A.4.2.20, p. 522, final sentence, with the proof, pp. 522–523. An isomorphism
`φ : M[1/d] ≃ L[1/d]` of topological modules with bounded denominators, encoded before inverting `d`.
Here `L` is a `P`-algebra along `ρ : P → L`, `M` is a `P`-module with a distinguished element `u`, and
`VM`, `VL` are the neighbourhoods of `0` in `M` and `L`, indexed by a level `n`. The cleared maps are
`f = dᵃ φ` and `g = dᵇ φ⁻¹`; both are `P`-linear and continuous, and `φ(u) = 1`. -/
structure BoundedComparison (d : ℕ) {P L M : Type} [CommRing P] [CommRing L] [AddCommGroup M]
    [Module P M] (ρ : P →+* L) (u : M) (VM : ℕ → Set M) (VL : ℕ → Set L) where
  /-- The exponent of the power of `d` clearing the denominators of `φ`. -/
  a : ℕ
  /-- The exponent of the power of `d` clearing the denominators of `φ⁻¹`. -/
  b : ℕ
  /-- The cleared comparison `dᵃ φ`. -/
  f : M →ₛₗ[ρ] L
  /-- The cleared inverse comparison `dᵇ φ⁻¹`. -/
  g : L →+ M
  /-- `φ⁻¹` is `P`-linear. -/
  g_smul : ∀ (c : P) (y : L), g (ρ c * y) = c • g y
  /-- `(dᵇ φ⁻¹) ∘ (dᵃ φ) = d^{a+b}`. -/
  g_f : ∀ x, g (f x) = (d ^ (a + b)) • x
  /-- `(dᵃ φ) ∘ (dᵇ φ⁻¹) = d^{a+b}`. -/
  f_g : ∀ y, f (g y) = (d ^ (a + b)) • y
  /-- `φ(u) = 1`. -/
  f_one : f u = ((d ^ a : ℕ) : L)
  /-- `dᵃ φ` is continuous. -/
  f_continuous : ∀ n, ∃ N, ∀ x ∈ VM N, f x ∈ VL n
  /-- `dᵇ φ⁻¹` is continuous. -/
  g_continuous : ∀ n, ∃ N, ∀ y ∈ VL N, g y ∈ VM n

open scoped Pointwise in
/-- Paper: Complete Lemma A.4.2.20, p. 522, display (A.4.2.34) and final sentence, with the proof, displays
(A.4.2.36)–(A.4.2.37). The comparison of coefficient modules `φ` used in (4.2.34), together with the
bounds for its denominators (`BoundedComparison` with `d = m!`). After inverting `m!`, `φ` identifies
the factorially completed `q`-divided power module modulo `hᵐ`, `S_m ⊗_S M̂ = M̂/hᵐM̂`
(`M̂ = U.data.completedModule`), with the factorially completed ordinary divided power envelope
`D_ord^∧` modulo `hᵐ` (`ordEnvMod`).

It is encoded integrally: `f = m!ᵃ φ` and `g = m!ᵇ φ⁻¹`, so `g ∘ f` and `f ∘ g` are multiplication by
`m!^{a+b}` on the entire factorially completed modules. Both are `P`-semilinear along `P → D_ord^∧`,
both are continuous for the factorial topologies ("either substitution multiplied by `c` sends a
factorial neighbourhood of index `N` into the corresponding neighbourhood of index `N - d_m`"), and
`φ` preserves the unit symbol `[1]` (the mixed symbol of index `0`). The change (4.2.36) from mixed
symbols to ordinary divided monomials has these properties, and they determine `φ`: an integer
multiple of a mixed symbol lies in `P · [1]` modulo `hᵐ`, the symbols span a dense submodule, and
`D_ord^∧` modulo `hᵐ` has no `ℤ`-torsion. `isEvaluation` evaluates through this `φ`. -/
@[expose] def MarkedCoeffComparison (m : ℕ) {Y : AffineChart} (U : FramedPresentation Y.chart) :
    Type :=
  BoundedComparison m.factorial
    (M := U.data.completedModule ⧸ (algebraMap S (MvPolynomial (Fin U.vars) S) h ^ m) •
      (⊤ : Submodule (MvPolynomial (Fin U.vars) S) U.data.completedModule))
    (ordEnvModOf U.data m) (Submodule.Quotient.mk (U.data.toCompleted (U.data.generator 0)))
    (fun n ↦ Submodule.Quotient.mk '' {x : U.data.completedModule | x.val n = 0})
    (fun n ↦ {y | y.val n = 0})

/-- Paper: Complete Lemma A.4.2.20, p. 522, final sentence. The comparison of coefficient modules used in
(4.2.34) exists, with the denominators of `φ` and `φ⁻¹` bounded by a power of `m!` on the entire
factorially completed module (`MarkedCoeffComparison`). -/
theorem exists_markedCoeffComparison (m : ℕ) {Y : AffineChart} (U : FramedPresentation Y.chart) :
    Nonempty (MarkedCoeffComparison m U) := by
  sorry

/-- Paper: Complete Lemma A.4.2.20, p. 522, with the proof ("For each exterior symbol of index `I` we apply
`T_I⁻¹` … to its coefficient and then evaluate … under the graph augmentation to `R₂/hᵐR₂`"). The
additive map `v : D_ord^∧ → (R₂/hᵐR₂)[1/m!]` is `ε ∘ T_I⁻¹`: on the image of a polynomial `c ∈ P` it is
inverse Taylor `T_I⁻¹` in the identity chart of `P` followed by the augmentation `ε : P → R₂`, and it is
continuous for the factorial topology. -/
@[expose] def IsCoeffEval {Y : AffineChart} (U : FramedPresentation Y.chart) {r : ℕ}
    (I : Fin r ↪o Fin U.vars)
    (v : (pdSystem (ordEnvMod U.data m).object.dividedPowers).limit →+ RmLoc Y.ring m) : Prop :=
  (∀ c : P[U.vars], v (ordEnvModOf U.data m c) = rmLocMap U.data.ε m
    (taylorSetInv (Graph.identityChart U.vars) m I (rmLocOf P[U.vars] m (rmMk P[U.vars] m c)))) ∧
  ∃ n, ∀ x, x.val n = 0 → v x = 0

section CoeffExtension

open Crystalline ADII.Affine.ClassicalCech.PDVertical

variable {B A C E : Type} [CommRing B] [CommRing A] [Algebra S A] [CommRing C] [CommRing E]
    (F : System E) (j : B →+* E) (ι : B →+* A)

/-- Additive functions on localized coefficients that extend to a finite level of F. -/
private def sw340_n04_good (C : Type) [CommRing C] : AddSubgroup (A →+ C) where
  carrier := {w | ∃ (v : E →+ C) (n : ℕ), (∀ b, v (j b) = w (ι b)) ∧
    ∀ z ∈ F.level n, v z = 0}
  zero_mem' := ⟨0, 0, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  neg_mem' := by
    rintro w ⟨v, n, h, hv⟩
    exact ⟨-v, n, fun b ↦ congrArg Neg.neg (h b), fun z hz ↦
      (congrArg Neg.neg (hv z hz)).trans neg_zero⟩
  add_mem' := by
    rintro w w' ⟨v, n, h, hv⟩ ⟨v', n', h', hv'⟩
    refine ⟨v + v', max n n', fun b ↦ congrArg₂ (· + ·) (h b) (h' b), fun z hz ↦ ?_⟩
    exact (congrArg₂ (· + ·) (hv z (F.anti (le_max_left _ _) hz))
      (hv' z (F.anti (le_max_right _ _) hz))).trans (add_zero _)

/-- Operators preserving finite-level extendibility by precomposition. -/
private def sw340_n04_ops (C : Type) [CommRing C] : Subring (A →ₗ[S] A) where
  carrier := {T | ∀ w ∈ sw340_n04_good F j ι C,
    w.comp T.toAddMonoidHom ∈ sw340_n04_good F j ι C}
  one_mem' := fun _ hw ↦ hw
  mul_mem' := by
    intro T U hT hU w hw
    exact hU _ (hT w hw)
  zero_mem' := by
    intro w _
    have h : w.comp (0 : A →ₗ[S] A).toAddMonoidHom = 0 := AddMonoidHom.ext fun _ ↦ map_zero w
    rw [h]
    exact zero_mem _
  add_mem' := by
    intro T U hT hU w hw
    have h : w.comp (T + U).toAddMonoidHom =
        w.comp T.toAddMonoidHom + w.comp U.toAddMonoidHom := AddMonoidHom.ext fun _ ↦ map_add w _ _
    rw [h]
    exact add_mem (hT _ hw) (hU _ hw)
  neg_mem' := by
    intro T hT w hw
    have h : w.comp (-T).toAddMonoidHom = -(w.comp T.toAddMonoidHom) :=
      AddMonoidHom.ext fun _ ↦ map_neg w _
    rw [h]
    exact neg_mem (hT _ hw)

private theorem sw340_n04_scalar (a : A) (N : ℕ) (b : B)
    (hb : (N : A) * a = ι b) (hu : IsUnit (N : C)) :
    LinearMap.mulLeft S a ∈ sw340_n04_ops F j ι C := by
  rintro w ⟨v, n, hv, hn⟩
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  refine ⟨(AddMonoidHom.mulLeft c).comp (v.comp (AddMonoidHom.mulLeft (j b))), n, ?_, ?_⟩
  · intro x
    change c * v (j b * j x) = w (a * ι x)
    apply hu.mul_left_cancel
    rw [← mul_assoc, hc, one_mul, ← map_mul, hv, map_mul, ← hb, mul_assoc, ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul]
  · intro z hz
    change c * v (j b * z) = 0
    rw [hn _ (Ideal.mul_mem_left _ _ hz), mul_zero]

variable {J : Ideal B} {hJ : (botDPRing B).ideal.map (RingHom.id B) ≤ J}
    (D : DividedPowerEnvelope (botDPRing B) (RingHom.id B) J hJ)
local notation "G" => pdSystem D.object.dividedPowers
local notation "jD" => D.algebraMap.toRingHom

/-- Extend a partial derivation by the PD chain rule. Precomposition costs one level. -/
private theorem sw340_n04_deriv (δ : Derivation S A A)
    (hi : Function.Injective ι) (hδ : ∀ b, ∃ z, ι z = δ (ι b)) :
    δ.toLinearMap ∈ sw340_n04_ops (G) (jD) ι C := by
  choose d hd using hδ
  let f : B →+ B :=
    { toFun := d
      map_zero' := hi (by rw [hd, map_zero, map_zero])
      map_add' := fun x y ↦ hi (by rw [hd, map_add, map_add, map_add, hd, hd]) }
  have hmul (x y : B) : f (x*y) = x * f y + y * f x := by
    apply hi
    change ι (d _) = ι (x * d y + y * d x)
    rw [hd, map_mul, δ.leibniz, map_add, map_mul, map_mul, hd, hd, smul_eq_mul, smul_eq_mul]
  let : Module B D.object := Module.compHom D.object (jD)
  let d' : Derivation ℤ B D.object :=
    Derivation.mk' (((jD).toAddMonoidHom.comp f).toIntLinearMap) (fun x y ↦ by
      change (jD) (f (x*y)) = (jD) x * (jD) (f y) + (jD) y * (jD) (f x)
      rw [hmul, map_add, map_mul, map_mul])
  obtain ⟨Δ, hΔ⟩ := (existsUnique_envelopeDerivation D (M := D.object) d').exists
  rintro w ⟨v, n, hv, hn⟩
  refine ⟨v.comp Δ.toDerivation.toLinearMap.toAddMonoidHom, n+1, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · exact (congrArg v (hΔ x)).trans ((hv (d x)).trans (congrArg w (hd x)))
  · apply hn
    have hmem := pdDerivation_mem_pdSystem_smul Δ n hz
    rw [smul_eq_mul, Ideal.mul_top] at hmem
    exact hmem

private theorem sw340_n04_aug (w : A →+* C) (hw : J ≤ RingHom.ker (w.comp ι)) :
    w.toAddMonoidHom ∈ sw340_n04_good (G) (jD) ι C := by
  obtain ⟨-, p, hp, -, -, hk, -⟩ := dividedPowerEnvelope_factorization _ _ _ _ D
  let q := Ideal.Quotient.lift J (w.comp ι) (fun x hx ↦ RingHom.mem_ker.mp (hw hx))
  refine ⟨(q.comp p).toAddMonoidHom, 1, fun b ↦ congrArg q (RingHom.congr_fun hp b), ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  change y ∈ D.object.dividedPowers.pdFiltration 1 at hy
  rw [DividedPowers.pdFiltration_one] at hy
  have hpy : p y = 0 := RingHom.mem_ker.mp (hk.symm ▸ hy)
  change q (p x) = 0
  rw [← hyx, smul_eq_mul, map_mul, hpy, mul_zero, map_zero]

private theorem sw340_n04_to_limit (v : E →+ C) (n : ℕ) (hv : ∀ z ∈ F.level n, v z = 0) :
    ∃ u : F.limit →+ C, (∀ x, u (F.of x) = v x) ∧ ∀ x, x.val n = 0 → u x = 0 := by
  let q : (E ⧸ F.level n) →+ C :=
    QuotientAddGroup.lift (F.level n).toAddSubgroup v (fun x hx ↦ hv x hx)
  let p : F.limit →+ (E ⧸ F.level n) :=
    { toFun := fun x ↦ x.val n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨q.comp p, fun _ ↦ rfl, fun _ hx ↦ (congrArg q hx).trans (map_zero q)⟩

private theorem sw340_n04_unique [Module.IsTorsionFree ℤ C]
    (v w : (G).limit →+ C) (n k : ℕ)
    (hv : ∀ x, x.val n = 0 → v x = 0) (hw : ∀ x, x.val k = 0 → w x = 0)
    (he : ∀ b, v ((G).of ((jD) b)) = w ((G).of ((jD) b))) : v = w := by
  ext x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (max n k))
  have hap (i) (hi : i ≤ max n k) : (x - (G).of z).val i = 0 := by
    have h := (G).compat x hi
    rw [← hz, Ideal.Quotient.factor_mk] at h
    exact sub_eq_zero.mpr h.symm
  have hv' := hv _ (hap n (le_max_left _ _))
  have hw' := hw _ (hap k (le_max_right _ _))
  rw [map_sub, sub_eq_zero] at hv' hw'
  rw [hv', hw']
  obtain ⟨a, ha, b, hb⟩ := ADIV.PrimeComparison.crystallineEnvelope_multiple D z
  apply smul_right_injective C (Int.natCast_ne_zero.mpr ha)
  have he' := he b
  rw [hb, map_nsmul, map_nsmul, map_nsmul] at he'
  simpa only [natCast_zsmul] using he'

end CoeffExtension

section CoeffTaylor

open Crystalline
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ}

private theorem sw340_n04_rm_flat (g : Chart S R d) : Module.Flat ℤ (Rm R m) := by
  let B := Rm R m
  let : Algebra R B := (rmMk R m).toRingHom.toAlgebra
  let : IsScalarTower S R B := IsScalarTower.of_algHom (rmMk R m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) R B := sw340_n04_rm_pushout R m rfl
  let : Algebra.Smooth S R := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) R B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  exact Module.Flat.trans ℤ (Sm m) B

private theorem sw340_n04_loc_inj (g : Chart S R d) : Function.Injective (rmLocOf R m) := by
  have := sw340_n04_rm_flat m g
  refine IsLocalization.injective (M := Submonoid.powers (m.factorial : Rm R m)) (RmLoc R m)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_))
  apply smul_right_injective (Rm R m) (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))
  simpa only [natCast_zsmul, nsmul_eq_mul, mul_zero] using hx

private theorem sw340_n04_partial (i : Fin d) (b : Rm P[d] m) :
    ∃ z, rmLocOf P[d] m z = ordPartialLoc (Graph.identityChart d) m i (rmLocOf P[d] m b) := by
  let δ := ordPartialLoc (Graph.identityChart d) m i
  let ρ := rmLocOf P[d] m
  let q := rmMk P[d] m
  have hX (k : Fin d) : δ (ρ (q (MvPolynomial.X k))) = if k = i then 1 else 0 := by
    have h := ordPartialLoc_coord (Graph.identityChart d) m i k
    rw [coordLoc, Graph.identityChart_map, AlgHom.id_apply] at h
    exact h
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective S (hIdeal P[d] ^ m) b
  change ∃ z, ρ z = δ (ρ (q p))
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, δ.map_algebraMap]
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, map_add, map_add, map_add]⟩
  | mul_X x k hx =>
    obtain ⟨u, hu⟩ := hx
    refine ⟨q x * (if k = i then 1 else 0) + q (MvPolynomial.X k) * u, ?_⟩
    rw [map_add, map_mul, map_mul, hu, map_mul, map_mul, δ.leibniz, hX, smul_eq_mul,
      smul_eq_mul, apply_ite ρ, map_one, map_zero]

variable {Y : AffineChart} (U : FramedPresentation Y.chart)
local notation "D" => ordEnvMod U.data m
local notation "F" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (D)))
local notation "j" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (D))
local notation "ρ" => AlgHom.toRingHom (rmLocOf P[U.vars] m)
local notation "W" => sw340_n04_ops (F) (j) (ρ) (RmLoc Y.ring m)

private theorem sw340_n04_mul (a : RmLoc P[U.vars] m) : LinearMap.mulLeft S a ∈ W := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (m.factorial : Rm P[U.vars] m) a
  rw [map_natCast, mul_comm] at hb
  refine sw340_n04_scalar _ _ _ a (m.factorial ^ n) b ?_ ?_
  · rw [Nat.cast_pow]
    exact hb
  · rw [Nat.cast_pow]
    exact (isUnit_factorial_rmLoc Y.ring m).pow _

private theorem sw340_n04_taylor_ops {r : ℕ} (I : Fin r ↪o Fin U.vars) :
    taylorSetInv (Graph.identityChart U.vars) m I ∈ W := by
  rw [taylorSetInv]
  apply Subring.list_prod_mem
  intro T hT
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hT
  let g := Graph.identityChart U.vars
  let δ := (ordPartialLoc g m (I k)).toLinearMap
  have hδ : δ ∈ W :=
    sw340_n04_deriv (ρ) (D) _ (sw340_n04_loc_inj m g) (sw340_n04_partial m (I k))
  have ht : taylorChart g m (I k) ∈ W := by
    rw [taylorChart, taylor]
    refine sum_mem fun n _ ↦ ?_
    have hs (a : RmLoc P[U.vars] m) : a • (δ ^ n) ∈ W :=
      (W).mul_mem (sw340_n04_mul m U a) ((W).pow_mem hδ n)
    exact hs _
  rw [taylorChartInv, taylorInv]
  exact sum_mem fun n _ ↦ (W).pow_mem ((W).sub_mem (W).one_mem ht) n

private theorem sw340_n04_good_eval {r : ℕ} (I : Fin r ↪o Fin U.vars) :
    (rmLocMap U.data.ε m).toAddMonoidHom.comp
      (taylorSetInv (Graph.identityChart U.vars) m I).toAddMonoidHom ∈
        sw340_n04_good (F) (j) (ρ) (RmLoc Y.ring m) := by
  apply sw340_n04_taylor_ops m U I
  refine sw340_n04_aug (ρ) (D) (rmLocMap U.data.ε m) (Ideal.map_le_iff_le_comap.mpr ?_)
  intro x hx
  have hε : U.data.ε x = 0 := hx
  change rmLocMap U.data.ε m (rmLocOf P[U.vars] m (rmMk P[U.vars] m x)) = 0
  rw [rmLocMap_of, rmMap_mk, hε, map_zero, map_zero]

end CoeffTaylor

/-- Paper: Complete Lemma A.4.2.20, p. 522, with the proof ("The finite differential operators used here are
continuous for the factorial topology"). There is exactly one continuous extension of `ε ∘ T_I⁻¹` from
the polynomial ring `P` to the completed ordinary divided power envelope. -/
theorem existsUnique_coeffEval {Y : AffineChart} (U : FramedPresentation Y.chart) {r : ℕ}
    (I : Fin r ↪o Fin U.vars) : ∃! v, IsCoeffEval m U I v := by
  let E := ordEnvMod U.data m
  let F := pdSystem E.object.dividedPowers
  obtain ⟨v, n, hv, hn⟩ := sw340_n04_good_eval m U I
  obtain ⟨u, hu, hu0⟩ := sw340_n04_to_limit F v n hn
  have h (c : P[U.vars]) : u (ordEnvModOf U.data m c) = rmLocMap U.data.ε m
      (taylorSetInv (Graph.identityChart U.vars) m I (rmLocOf P[U.vars] m (rmMk P[U.vars] m c))) :=
    (hu _).trans (hv (rmMk P[U.vars] m c))
  refine ⟨u, ⟨h, n, hu0⟩, ?_⟩
  rintro w ⟨hw, k, hk⟩
  have := sw340_n04_rm_flat m Y.chart
  have := IsLocalization.flat (RmLoc Y.ring m) (Submonoid.powers (m.factorial : Rm Y.ring m))
  have := Module.Flat.trans ℤ (Rm Y.ring m) (RmLoc Y.ring m)
  refine sw340_n04_unique E w u k n hk hu0 fun b ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective S (hIdeal P[U.vars] ^ m) b
  exact (hw c).trans (h c).symm

/-- Paper: Complete Lemma A.4.2.20, p. 522. The evaluation `ε ∘ T_I⁻¹ : D_ord^∧ → (R₂/hᵐR₂)[1/m!]` of ordinary
divided power coefficients at the exterior symbol of index `I`. -/
def coeffEval {Y : AffineChart} (U : FramedPresentation Y.chart) {r : ℕ}
    (I : Fin r ↪o Fin U.vars) :
    (pdSystem (ordEnvMod U.data m).object.dividedPowers).limit →+ RmLoc Y.ring m :=
  (existsUnique_coeffEval m U I).exists.choose

/-- Paper: Complete Lemma A.4.2.20, p. 522. The defining property of `coeffEval`. -/
theorem coeffEval_spec {Y : AffineChart} (U : FramedPresentation Y.chart) {r : ℕ}
    (I : Fin r ↪o Fin U.vars) : IsCoeffEval m U I (coeffEval m U I) :=
  (existsUnique_coeffEval m U I).exists.choose_spec

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.20, p. 522, displays (A.4.2.34)–(A.4.2.37). `e` is the ordinary evaluation of the
presentation complex `K^M_m[1/m!] → D_m(R₂)[1/m!]` prescribed on page 52, built from the comparison
of coefficient modules `φ` recorded by `C`:
* on a form `z dx_I` with an arbitrary coefficient `z ∈ M̂`, it is the coefficient
  `(ε ∘ T_I⁻¹)(φ(z))` (`coeffEval`) times `dε(x_{I₁}) ∧ ⋯ ∧ dε(x_{I_r})`. With `C.f = m!ᵃ φ` and
  `y ∈ R₂/hᵐR₂` representing `m!ᵏ · coeffEval (C.f z)`, this says `m!^{k+a} e(z dx_I) = y dε(x_I)`; every
  `z` has such a `k` and `y`, so this clause determines `e`;
* on the polynomial form `b dx_I` (coefficient `b ∈ P` of the presentation entering through the
  unit symbol), it is inverse Taylor `T_I⁻¹` in the identity chart of the polynomial ring
  followed by the augmentation `ε : P → R₂` (so graph equations go to `0`);
* integrally, `m!ᵏ e` is the localization of a cochain map `e'` defined before inverting `m!`,
  continuous in the factorial topology: in each degree, a cochain all of whose coefficients vanish
  at some factorial level `n` is sent to `0`.
(The two endpoint equations alone leave the value on graph equations free.) -/
@[expose] def isEvaluation {Y : AffineChart} (U : FramedPresentation Y.chart)
    (C : MarkedCoeffComparison m U)
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj (dComplex m Y.ring)) : Prop :=
  (∀ (r : ℕ) (I : Fin r ↪o Fin U.vars) (z : U.data.completedModule) (k : ℕ) (y : Rm Y.ring m),
    rmLocOf Y.ring m y = ((m.factorial ^ k : ℕ) : RmLoc Y.ring m) *
        coeffEval m U I (BoundedComparison.f C (Submodule.Quotient.mk z)) →
      let x : U.complex.X r := fun J ↦ if J = I then z else 0
      ((m.factorial ^ (k + BoundedComparison.a C) : ℕ) : SmLoc m) •
          e.f r ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
            ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x : ((toSmC m).obj U.complex).X r)) =
        (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
          ((y • exteriorPower.ιMulti (Rm Y.ring m) r (fun j ↦ KaehlerDifferential.D (Sm m) (Rm Y.ring m)
            (rmMk Y.ring m (U.data.ε (MvPolynomial.X (I j))))) :
              ⋀[Rm Y.ring m]^r (Ω[Rm Y.ring m⁄Sm m])) : (dComplex m Y.ring).X r)) ∧
  (∀ (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : P[U.vars]),
    let g := Graph.identityChart U.vars
    let x : U.complex.X r := fun J ↦ if J = I then U.coeff b else 0
    let y : g.complex.X r := fun J ↦ if J = I then algebraMap P[U.vars] _ b else 0
    e.f r ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x : ((toSmC m).obj U.complex).X r)) =
      (taylorEvalLoc m g ≫ (locCC m).map (dMap m U.data.ε)).f r
        ((1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)]
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y : (lComplex m g).X r))) ∧
  ∃ (k : ℕ) (e' : (toSmC m).obj U.complex ⟶ dComplex m Y.ring),
    (locCC m).map e' = ((m.factorial ^ k : ℕ) : ℤ) • e ∧
    ∀ r, ∃ n, ∀ x : U.complex.X r, (∀ I, (x I).val n = 0) →
      e'.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x) = 0

/-- Paper: Complete Lemma A.4.2.20, p. 522, `lem:affcomp-evaluation`, displays (A.4.2.34)–(A.4.2.35). For
`m ≥ 1`, after inverting `m!` the graph with its chosen equations has the prescribed ordinary
evaluation `e^M_m : K^M_m[1/m!] → D_m(R₂)[1/m!]` through the comparison of coefficient modules `C`
(`isEvaluation`; `C` exists by `exists_markedCoeffComparison`), and it satisfies
`e^M_m j^M_{1,m} = f*_dR T_{g₁}⁻¹` and `e^M_m j^M_{2,m} = T_{g₂}⁻¹`. Here `K^M_m` is the termwise
reduction `S_m ⊗_S K^M`, which computes `K^M ⊗^L_Ŝ S_m` by `markedReduction`. -/
theorem marked (hm : 1 ≤ m) {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ)
    (C : MarkedCoeffComparison m U) :
    ∃ e, isEvaluation m U C e ∧
      (locCC m).map ((toSmC m).map (jM1 T U l)) ≫ e =
        taylorEvalLoc m X.chart ≫ (locCC m).map (dMap m φ) ∧
      (locCC m).map ((toSmC m).map U.j) ≫ e = taylorEvalLoc m Y.chart := by sorry

section ReductionNaturality

/-- Transport a commutative square through the degree identifications for extension by zero. -/
private theorem sw340_n04_transport {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y X' Y' : C} {A B A' B' : D} (i : X' ≅ X) (j : Y' ≅ Y) (k : A' ≅ A) (l : B' ≅ B)
    (f : X ⟶ Y) (g : A ⟶ B) (u : F.obj X ⟶ A) (v : F.obj Y ⟶ B)
    (comm : F.map f ≫ v = u ≫ g) :
    F.map (i.hom ≫ f ≫ j.inv) ≫ (F.map j.hom ≫ v ≫ l.inv) =
      (F.map i.hom ≫ u ≫ k.inv) ≫ (k.hom ≫ g ≫ l.inv) := by
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F.map_comp_assoc j.inv j.hom, Iso.inv_hom_id, F.map_id, Category.id_comp,
    ← Category.assoc (F.map f), comm, Category.assoc]

private theorem sw340_n04_naturality {X Y : CochainComplex (ModuleCat.{0} S) ℕ} (f : X ⟶ Y) :
    (extShZ m).map ((ComplexShape.embeddingUpNat.extendFunctor _).map
        ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).map f)) ≫
      sec4p_red_cochain m Y =
        sec4p_red_cochain m X ≫ (extZ m).map ((toSmC m).map f) := by
  let H := ADII.ToricPresentation.hCompletion
  let F := ModuleCat.extendScalars.{0,0,0} (shToSm m)
  let G := ModuleCat.extendScalars.{0,0,0} (algebraMap S (Sm m))
  let e := ComplexShape.embeddingUpNat
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have hn : e.f n = (n : ℤ) := rfl
    have h₁ := congrArg (fun u ↦ F.map u)
      (HomologicalComplex.extendMap_f ((H.mapHomologicalComplex (.up ℕ)).map f) e hn)
    have h₂ := HomologicalComplex.extendMap_f ((toSmC m).map f) e hn
    refine (HomologicalComplex.comp_f _ _ _).trans
      ((congrArg₂ (· ≫ ·) h₁ (sec4p_red_cochain_f m Y n)).trans ?_)
    refine Eq.trans ?_ (((congrArg₂ (· ≫ ·) (sec4p_red_cochain_f m X n) h₂).symm).trans
      (HomologicalComplex.comp_f _ _ _).symm)
    exact sw340_n04_transport F
      (((H.mapHomologicalComplex (.up ℕ)).obj X).extendXIso e hn)
      (((H.mapHomologicalComplex (.up ℕ)).obj Y).extendXIso e hn)
      (((toSmC m).obj X).extendXIso e hn) (((toSmC m).obj Y).extendXIso e hn)
      (H.map (f.f n)) (G.map (f.f n)) _ _ (sec4p_red_map_naturality m (f.f n))
  · exact (((toSmC m).obj Y).isZero_extend_X e i (fun n hn ↦ hi ⟨n, hn⟩)).eq_of_tgt _ _

end ReductionNaturality

/-- Paper: Complete Lemma A.4.2.20, p. 522 ("we use the termwise model of `K^M ⊗^L_Ŝ S_m`"), with
Proposition 4.2.16, p. 51. Derived reduction of the presentation complex is computed termwise:
there is a cochain map `u : S_m ⊗_Ŝ K̂^M → S_m ⊗_S K^M` compatible, through `U.j`, with the
termwise reduction `redCochain` of the chart complex, and the comparison of derived with
termwise extension of scalars followed by `u` is an isomorphism in `D(S_m)`. (`isIso_redMap`
covers the chart complexes only.) -/
theorem markedReduction (m : ℕ) (hm : 1 ≤ m) {Y : AffineChart} (U : FramedPresentation Y.chart) :
    ∃ u : (extShZ m).obj (hatZ U.complex) ⟶ (extZ m).obj ((toSmC m).obj U.complex),
      (extShZ m).map ((ComplexShape.embeddingUpNat.extendFunctor _).map
          ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).map U.j)) ≫ u =
        redCochain m Y.chart ≫ (extZ m).map ((toSmC m).map U.j) ∧
      IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
          (shToSm m)).comparison.app (hatZ U.complex) ≫ DerivedCategory.Q.map u) := by
  refine ⟨sec4p_red_cochain m U.complex, ?_, ?_⟩
  · rw [sw340_n04_red_eq]
    exact sw340_n04_naturality m U.j
  · have hreg : IsSMulRegular U.data.completedModule (h : S) :=
      (isSMulRegular_algebraMap_iff P[U.vars]).mp ((IsSMulRegular.pow_iff hm).mp
        (U.data.exact_diagonal_sections U.regular ⟨m, hm⟩).1)
    exact sw340_n04_reduction_iso m U.complex (fun _ ↦ IsSMulRegular.pi fun _ ↦ hreg)

section JointWitness

private theorem sw340_n04_nsmul_ne_zero (M : Type) [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    (n : ℕ) (hn : n ≠ 0) (x : M) (hx : x ≠ 0) : n • x ≠ 0 := by
  intro he
  apply hx
  apply smul_right_injective M (Int.natCast_ne_zero.mpr hn)
  simpa only [natCast_zsmul, smul_zero] using he

/-- Localization at the factorial is injective on torsion-free forms. -/
private theorem sw340_n04_local_ne_zero {T : Type} [CommRing T] (s : Sm m →+* T)
    (hl : letI := s.toAlgebra; IsLocalization.Away (m.factorial : Sm m) T)
    (M : ModuleCat.{0} (Sm m)) [Module.IsTorsionFree ℤ M] (x : M) (hx : x ≠ 0) :
    ((1 : T) ⊗ₜ[Sm m, s] x) ≠ 0 := by
  let := s.toAlgebra
  have : IsLocalization.Away (m.factorial : Sm m) T := hl
  let L := Submonoid.powers (m.factorial : Sm m)
  let f := TensorProduct.mk (Sm m) T M 1
  have : IsLocalizedModule L f := IsLocalization.tensorProduct_isLocalizedModule (M := ↥M) L T
  intro h0
  have hf : f x = 0 := h0
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff L f).mp hf
  have he : (m.factorial : Sm m) ^ k • x = 0 := hk
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at he
  exact sw340_n04_nsmul_ne_zero M _ (pow_ne_zero k (Nat.factorial_ne_zero m)) x hx he

open scoped Classical in
/-- In degree zero the empty Taylor product fixes the constant one. -/
private theorem sw340_n04_taylor_ne_zero {R : Type} [CommRing R] [Algebra S R]
    {d : ℕ} (g : Chart S R d) [Nontrivial (Rm R m)] : taylorEvalLoc m g ≠ 0 := by
  intro h0
  let I : Fin 0 ↪o Fin d := OrderEmbedding.ofIsEmpty
  have hy : rmLocOf R m (taylorDenom m) = (taylorDenom m : RmLoc R m) *
      taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m 1 : Rm R m)) := by
    have h1 : (AdicCompletion.evalₐ (hIdeal R) m 1 : Rm R m) = 1 := map_one _
    have h2 : rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m 1 : Rm R m) = 1 :=
      (congrArg (rmLocOf R m) h1).trans (map_one _)
    rw [h2, map_natCast, taylorSetInv, List.ofFn_zero, List.prod_nil, one_apply_eq_self, mul_one]
  have ht := (exists_taylorEvalLoc m g).exists.choose_spec 0 I 1 (taylorDenom m) hy
  have hz : (exists_taylorEvalLoc m g).exists.choose = 0 := h0
  rw [hz, HomologicalComplex.zero_f] at ht
  have : Module.IsTorsionFree ℤ ((dComplex m R).X 0) := sw340_n04_forms_torsionFree g m 0
  let ω := exteriorPower.ιMulti (Rm R m) 0 (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
    (rmMk R m (g.map (MvPolynomial.X (I k)))))
  have hω : ω ≠ 0 := by
    intro he
    have h := congrArg (exteriorPower.zeroEquiv (Rm R m) (Ω[Rm R m⁄Sm m])) he
    dsimp only [ω] at h
    rw [map_zero, exteriorPower.zeroEquiv_ιMulti] at h
    exact one_ne_zero h
  refine sw340_n04_local_ne_zero m (algebraMap (Sm m) (SmLoc m)) ?_ ((dComplex m R).X 0)
    ((taylorDenom m : Rm R m) • ω) ?_
    (ht.symm.trans (smul_zero (taylorDenom m : SmLoc m)))
  · rw [toAlgebra_algebraMap]
    exact inferInstanceAs (IsLocalization.Away _ (Localization.Away (m.factorial : Sm m)))
  · rw [Nat.cast_smul_eq_nsmul]
    exact sw340_n04_nsmul_ne_zero ((dComplex m R).X 0) _ (taylorDenom_witness.2 m).ne' ω hω

end JointWitness

/-- Paper: Complete Lemma A.4.2.20, p. 522. Joint non-vacuity for `isEvaluation` and `marked` at precision
`h²` (where the denominator `2` is genuinely inverted): an affine chart with a framed
presentation having at least one chosen equation, a parameter lift of the identity, a comparison of
coefficient modules, and the evaluation prescribed by it, satisfying both endpoint equations, with
`taylorEvalLoc` nonzero. -/
theorem markedJoint :
    ∃ (X : AffineChart) (T : FramedPresentation X.chart)
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S X.ring))
      (C : MarkedCoeffComparison 2 T)
      (e : (locCC 2).obj ((toSmC 2).obj T.complex) ⟶ (locCC 2).obj (dComplex 2 X.ring)),
      0 < T.data.arity ∧ taylorEvalLoc 2 X.chart ≠ 0 ∧ isEvaluation 2 T C e ∧
      (locCC 2).map ((toSmC 2).map (jM1 T T l)) ≫ e = taylorEvalLoc 2 X.chart ∧
      (locCC 2).map ((toSmC 2).map T.j) ≫ e = taylorEvalLoc 2 X.chart := by
  obtain ⟨T, ha, -⟩ := FramedPresentation.line_witness
  let l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S P[1]) :=
    ⟨Function.Embedding.refl _, by
      rw [show ⇑(Function.Embedding.refl (Fin T.vars)) = id from rfl, MvPolynomial.rename_id,
        AlgHom.comp_id, AlgHom.id_comp]⟩
  obtain ⟨C⟩ := exists_markedCoeffComparison 2 (Y := sec4p_ord_X) T
  obtain ⟨e, he, h₁, h₂⟩ := marked 2 (by decide) (X := sec4p_ord_X) (Y := sec4p_ord_X)
    (AlgHom.id S P[1]) T T l C
  have : Nontrivial (Rm P[1] 2) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    sec4p_ord_hIdeal_line_ne_top (top_unique (htop ▸ Ideal.pow_le_self (by decide : 2 ≠ 0)))
  refine ⟨sec4p_ord_X, T, l, C, e, by rw [ha]; decide,
    sw340_n04_taylor_ne_zero 2 (Graph.identityChart 1), he, ?_, h₂⟩
  have hid : (locCC 2).map (dMap 2 (AlgHom.id S P[1])) = 𝟙 _ :=
    (congrArg (locCC 2).map (dMap_id (A := P[1]) 2)).trans ((locCC 2).map_id _)
  exact h₁.trans ((congrArg (taylorEvalLoc 2 sec4p_ord_X.chart ≫ ·) hid).trans (Category.comp_id _))

end Evaluation

end Masullo.ADI.AffineDiagram
