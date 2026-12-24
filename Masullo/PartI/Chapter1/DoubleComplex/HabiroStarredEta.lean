module

public import Masullo.PartI.Chapter1.DoubleComplex.LocalizedColumn
import Masullo.PartI.Chapter1.DoubleComplex.HabiroStarredEta_Imports

/-! # The starred augmentation over the Habiro ring

Complete, Theorem I.1.7.1.1, pp. 46–48 (`1:thm:double`). The last block receives
the Jackson forms of one copy of the presentation. Folding the first block into
the last contracts the augmented alternating rows. We pass to normalized rows
before applying the first-quadrant comparison to the total complex. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory SimplexCategory Hab Scholze.RelativeNerve Scholze.RelativeTotal
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)
attribute [local instance] affineTensorSigns

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

local notation "I[" b "]" => Fin b ↪o Fin e
local notation "single" => CochainComplex.single₀ (ModuleCat Habiro)
local notation "starred" => U.habiroStarred ⋙ (U₀)
local notation "coeffH" => ModuleCat.of Habiro U.habiroEnvelope

section

-- Apply the exterior construction to operators concentrated in degree zero.
private theorem single_commute {M : ModuleCat.{0} Habiro} (f g : M ⟶ M)
    (hfg : Function.Commute f g) (a : ℕ) :
    Function.Commute (((single).map f).f a) (((single).map g).f a) := by
  have h : g ≫ f = f ≫ g := ModuleCat.hom_ext (LinearMap.ext hfg)
  have h' := congrArg (single).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h' a)

private theorem wedge_square {M : ModuleCat.{0} Habiro} (D : Fin e → (M ⟶ M))
    (hD : ∀ i j, Function.Commute (D i) (D j)) (b : ℕ) :
    Framed.wedge D b ≫ Framed.wedge D (b+1) = 0 := by
  let D' := fun i => (single).map (D i)
  let B := Framed.exterior D' (fun i j => single_commute _ _ (hD i j))
  have hd (p : ℕ) : (B.d p (p+1)).f 0 = Framed.wedge D p := by
    rw [show B.d p (p+1) = Framed.exteriorStep D' p from Framed.exterior_d _ _ p,
      Framed.exteriorStep_f]
    simp only [D', CochainComplex.single₀_map_f_zero]
    rfl
  have h := HomologicalComplex.congr_hom (B.d_comp_d b (b+1) (b+2)) 0
  rwa [HomologicalComplex.comp_f, HomologicalComplex.zero_f, hd, hd] at h

end

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The Jackson complex of the
single distinguished copy, over the h-factorially completed Habiro envelope. -/
@[expose] def habiroAJ : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  CochainComplex.of (fun b => ModuleCat.of Habiro (I[b] → U.habiroEnvelope))
    (Framed.wedge (M := coeffH) (fun i => ModuleCat.ofHom (envelopePartial U i)))
    (by exact wedge_square _ (envelopePartial_commute U))

/-- Paper: Complete Equation (I.1.5.2.1), p. 41. A b-form has one envelope
coefficient for every increasing b-tuple of variables. -/
theorem habiroAJ_X (b : ℕ) :
    U.habiroAJ.X b = ModuleCat.of Habiro (I[b] → U.habiroEnvelope) := rfl

/-- Paper: Complete Equation (I.1.5.2.1), p. 41. The differential applies the
commuting Jackson operators with the alternating signs of exterior insertion. -/
theorem habiroAJ_d (b : ℕ) : U.habiroAJ.d b (b+1) =
    Framed.wedge (M := coeffH) (fun i => ModuleCat.ofHom (envelopePartial U i)) b :=
  CochainComplex.of_d _
    (Framed.wedge (M := coeffH) (fun i => ModuleCat.ofHom (envelopePartial U i))) b

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. Send each variable to the
same variable in the second (starred) block of the two-block envelope. -/
@[expose] def includeStarH : U.habiroEnvelope ⟶ (U.blocks 1).habiroEnvelope :=
  habiroEnvelopeMap (exists_rename (U := U) (U.blocks 1)
    (fun i => finProdFinEquiv (Fin.last 1, i)) (by
      intro i
      simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply])).choose

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. On polynomials the inclusion
renames the variables with block label 1. -/
theorem includeStarH_polynomial (p : MvPolynomial (Fin e) S) :
    U.includeStarH (U.toHabiroEnvelope (algebraMap _ (U.toAmbient.Bf U.J) p)) =
      (U.blocks 1).toHabiroEnvelope
        (algebraMap _ ((U.blocks 1).toAmbient.Bf (U.blocks 1).J)
          (MvPolynomial.rename (fun i => finProdFinEquiv (Fin.last 1, i)) p)) := by
  let f := (exists_rename (U.blocks 1) _ U.starIndex_eval).choose
  refine (habiroEnvelopeMap_apply f _).trans ?_
  rw [fractional_coeff f p]
  exact congrArg ((U.blocks 1).toHabiroEnvelope ∘ algebraMap _ _)
    (RingHom.congr_fun (exists_rename (U.blocks 1) _ U.starIndex_eval).choose_spec p)

section

-- The substitution formula for a singleton fibre has just one summand.
private theorem partial_rename_injective {k : ℕ} (V : ToricPresentation k R)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (v : Fin e → Fin k) (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (hv : Function.Injective v) (i : Fin e) (x : U.habiroEnvelope) :
    habiroEnvelopeMap g (envelopePartial U i x) =
      envelopePartial V (v i) (habiroEnvelopeMap g x) := by
  refine (envelopePartial_residue U i).natural (envelopePartial_residue V (v i))
    (fractionalMap g) (fractionalMap_H g) (fun y => ?_) x
  have hf (l : Fin e) : v l = v i ↔ ∃ j ∈ ({i} : Finset (Fin e)), id j = l := by
    simp only [hv.eq_iff, Finset.mem_singleton, exists_eq_left, id_eq]
    exact eq_comm
  have he := Masullo.Complete.Crystals.fractional_partial_collision U V id g v hg
    Function.injective_id {i} (v i) hf y
  have hs : ({i} : Finset (Fin e)).powerset.filter Finset.Nonempty = {{i}} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun h => h.2.subset_singleton_iff.mp h.1, by rintro rfl; exact ⟨le_rfl, Finset.singleton_nonempty _⟩⟩
  rw [hs, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, pow_zero,
    one_mul, Finset.toList_singleton] at he
  erw [List.map_singleton, List.prod_singleton] at he
  exact he.symm

end

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. Including the starred block
intertwines the Jackson derivatives on the two completed envelopes. -/
theorem includeStarH_partial (i : Fin e) (x : U.habiroEnvelope) :
    U.includeStarH (envelopePartial U i x) = U.habiroStarPartial 0 i (U.includeStarH x) :=
  partial_rename_injective U (U.blocks 1) _ (fun j => finProdFinEquiv (Fin.last 1, j))
    (exists_rename (U.blocks 1) _ U.starIndex_eval).choose_spec
    (fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)) i x

/-! ### Relabelling the blocks and the augmented endpoint -/

section

variable {k l : ℕ} {V : ToricPresentation k R} {W : ToricPresentation l R}

private theorem comp_rename {U : ToricPresentation e R}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    {v : Fin e → Fin k} {w : Fin k → Fin l}
    (hf : f.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (hg : g.toRingHom = (MvPolynomial.rename w (R := S)).toRingHom) :
    (g.comp f).toRingHom = (MvPolynomial.rename (w ∘ v) (R := S)).toRingHom := by
  have he : (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom := by
    apply RingHom.ext
    intro x
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply,
      RingHom.comp_apply]
  rw [he, hf, hg, ← MvPolynomial.rename_comp_rename]
  rfl

private theorem rename_retract {U : ToricPresentation e R}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J U.toAmbient U.J)
    {v : Fin e → Fin k} {w : Fin k → Fin e}
    (hf : f.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (hg : g.toRingHom = (MvPolynomial.rename w (R := S)).toRingHom)
    (h : w ∘ v = id) : habiroEnvelopeMap f ≫ habiroEnvelopeMap g = 𝟙 U.habiroEnvelope := by
  rw [← habiroEnvelopeMap_comp, ← habiroEnvelopeMap_id U]
  apply congrArg habiroEnvelopeMap
  apply Framed.presentationMap_eq U U
  rw [comp_rename f g hf hg, h, MvPolynomial.rename_id]
  apply RingHom.ext
  intro x
  change x = TauCeti.PreLambdaHom.id _ x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

end

section

private theorem blocks_comp {a b c : ℕ} (f : Fin (a+1) → Fin (b+1))
    (g : Fin (b+1) → Fin (c+1)) :
    habiroEnvelopeMap (blockPresentationMap U f) ≫ habiroEnvelopeMap (blockPresentationMap U g) =
      habiroEnvelopeMap (blockPresentationMap U (g ∘ f)) := by
  rw [← habiroEnvelopeMap_comp]
  apply congrArg habiroEnvelopeMap
  apply Framed.presentationMap_eq (U.blocks a) (U.blocks c)
  have he : blockIndex (e := e) (g ∘ f) = blockIndex g ∘ blockIndex f := by
    funext t
    simp only [blockIndex, Function.comp_apply, Equiv.symm_apply_apply]
  rw [comp_rename _ _ (blockPresentationMap_toRingHom U f) (blockPresentationMap_toRingHom U g),
    blockPresentationMap_toRingHom, he]

private theorem blocks_id (a : ℕ) :
    habiroEnvelopeMap (blockPresentationMap U (id : Fin (a+1) → _)) =
      𝟙 (U.blocks a).habiroEnvelope := by
  have hi : blockPresentationMap U (id : Fin (a+1) → _) =
      PresentationMap.id (U.blocks a).toAmbient (U.blocks a).J := blockPresentationMap_id U ⦋a⦌
  rw [hi, habiroEnvelopeMap_id]

private theorem zeroIndex_eval (i : Fin e) :
    (U.blocks 0).ε (MvPolynomial.X (finProdFinEquiv (0, i))) = U.ε (MvPolynomial.X i) := by
  simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

private theorem dropIndex_eval (t : Fin (1*e)) :
    U.ε (MvPolynomial.X (finProdFinEquiv.symm t).2) = (U.blocks 0).ε (MvPolynomial.X t) := by
  simp only [blocks_eval, blockEval, MvPolynomial.aeval_X]

-- At horizontal degree -1 there is a single block. Its variables are
-- indexed by Fin (1 * e), whereas the original variables use Fin e.
private def oneBlock : U.habiroEnvelope ≅ (U.blocks 0).habiroEnvelope where
  hom := habiroEnvelopeMap (exists_rename (U.blocks 0) _ U.zeroIndex_eval).choose
  inv := habiroEnvelopeMap (exists_rename U _ U.dropIndex_eval).choose
  hom_inv_id := rename_retract _ _ (exists_rename (U.blocks 0) _ U.zeroIndex_eval).choose_spec
    (exists_rename U _ U.dropIndex_eval).choose_spec (by
      funext i
      exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (_, i)))
  inv_hom_id := rename_retract _ _ (exists_rename U _ U.dropIndex_eval).choose_spec
    (exists_rename (U.blocks 0) _ U.zeroIndex_eval).choose_spec (by
      funext t
      refine Eq.trans ?_ (finProdFinEquiv.apply_symm_apply t)
      exact congrArg finProdFinEquiv (Prod.ext (Fin.eq_zero _).symm rfl))

private theorem oneBlock_star :
    (oneBlock U).hom ≫ habiroEnvelopeMap (blockPresentationMap U (0 : Fin 2).succAbove) =
      U.includeStarH := by
  let f := (exists_rename (U.blocks 0) _ U.zeroIndex_eval).choose
  let g := blockPresentationMap U (0 : Fin 2).succAbove
  let k := (exists_rename (U.blocks 1) _ U.starIndex_eval).choose
  have he : g.comp f = k := by
    apply Framed.presentationMap_eq U (U.blocks 1)
    rw [comp_rename f g (exists_rename (U.blocks 0) _ U.zeroIndex_eval).choose_spec
        (blockPresentationMap_toRingHom U _),
      show k.toRingHom = _ from (exists_rename (U.blocks 1) _ U.starIndex_eval).choose_spec]
    have hv : blockIndex (e := e) (0 : Fin 2).succAbove ∘ (fun i => finProdFinEquiv (0, i)) =
        fun i => finProdFinEquiv (1, i) := by
      funext i
      simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply]
      rfl
    rw [hv]
  exact (habiroEnvelopeMap_comp f g).symm.trans (congrArg habiroEnvelopeMap he)

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. Fold the first unstarred block
into the star, shifting all other labels one place to the left. This is a
coefficient map for a horizontal contraction only. -/
@[expose] def foldFirst (a : ℕ) :
    (U.blocks (a+1)).habiroEnvelope ⟶ (U.blocks a).habiroEnvelope :=
  habiroEnvelopeMap (blockPresentationMap U (Fin.cases (Fin.last a) id))

section

private def faceH {k : ℕ} (i : Fin (k+1)) :
    (U.blocks k).habiroEnvelope ⟶ (U.blocks (k+1)).habiroEnvelope :=
  habiroEnvelopeMap (blockPresentationMap U i.castSucc.succAbove)

private theorem zero_face_star (x : U.habiroEnvelope) :
    U.faceH (0 : Fin 1) ((oneBlock U).hom x) = U.includeStarH x :=
  ConcreteCategory.congr_hom (oneBlock_star U) x

private theorem fold_zero (k : ℕ) (x : (U.blocks k).habiroEnvelope) :
    U.foldFirst k (U.faceH (0 : Fin (k+1)) x) = x := by
  have hz : Fin.cases (Fin.last k) (id : Fin (k+1) → _) ∘
      (0 : Fin (k+1)).castSucc.succAbove = id := by
    funext j
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.zero_succAbove,
      Fin.cases_succ, id_eq]
  have h := blocks_comp U (0 : Fin (k+1)).castSucc.succAbove (Fin.cases (Fin.last k) id)
  rw [hz, blocks_id] at h
  exact ConcreteCategory.congr_hom h x

private theorem fold_succ {k : ℕ} (i : Fin (k+1)) (x : (U.blocks (k+1)).habiroEnvelope) :
    U.foldFirst (k+1) (U.faceH i.succ x) = U.faceH i (U.foldFirst k x) := by
  let s (a : ℕ) : Fin (a+2) → Fin (a+1) := Fin.cases (Fin.last a) id
  have hs : s (k+1) ∘ i.succ.castSucc.succAbove = i.castSucc.succAbove ∘ s k := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_zero, s,
        Fin.cases_zero, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_succ,
        s, Fin.cases_succ, id_eq]
  have h := blocks_comp U i.succ.castSucc.succAbove (s (k+1))
  rw [hs, ← blocks_comp] at h
  exact ConcreteCategory.congr_hom h x

private theorem star_faces_agree (x : U.habiroEnvelope) :
    U.faceH (0 : Fin 2) (U.includeStarH x) = U.faceH (1 : Fin 2) (U.includeStarH x) := by
  have h : (0 : Fin 2).castSucc.succAbove ∘ (0 : Fin 2).succAbove =
      (1 : Fin 2).castSucc.succAbove ∘ (0 : Fin 2).succAbove := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  have he := blocks_comp U (0 : Fin 2).succAbove (0 : Fin 2).castSucc.succAbove
  rw [h, ← blocks_comp] at he
  rw [← zero_face_star U x]
  exact ConcreteCategory.congr_hom he ((oneBlock U).hom x)

-- The alternating coface sum includes the augmentation at k = 0.
private def rowDiff (k : ℕ) (x : (U.blocks k).habiroEnvelope) :
    (U.blocks (k+1)).habiroEnvelope :=
  ∑ i : Fin (k+1), ((-1 : ℤ) ^ i.val) • U.faceH i x

private theorem rowDiff_zero (x : (U.blocks 0).habiroEnvelope) :
    U.rowDiff 0 x = U.faceH (0 : Fin 1) x := by
  rw [rowDiff, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]

private theorem rowDiff_star (x : U.habiroEnvelope) : U.rowDiff 1 (U.includeStarH x) = 0 := by
  rw [rowDiff, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul,
    star_faces_agree, add_neg_cancel]

private theorem row_contract (k : ℕ) (x : (U.blocks (k+1)).habiroEnvelope) :
    U.foldFirst (k+1) (U.rowDiff (k+1) x) + U.rowDiff k (U.foldFirst k x) = x := by
  simp only [rowDiff, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, fold_zero, fold_succ, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

private theorem row_cycle (k : ℕ) (x : (U.blocks (k+1)).habiroEnvelope)
    (hx : U.rowDiff (k+1) x = 0) : U.rowDiff k (U.foldFirst k x) = x := by
  have he := row_contract U k x
  rwa [hx, map_zero, zero_add] at he

private theorem star_retract (y : U.habiroEnvelope) :
    (oneBlock U).inv (U.foldFirst 0 (U.includeStarH y)) = y := by
  rw [← zero_face_star, fold_zero]
  exact ConcreteCategory.congr_hom (oneBlock U).hom_inv_id y

private theorem star_section (x : (U.blocks 1).habiroEnvelope) (hx : U.rowDiff 1 x = 0) :
    U.includeStarH ((oneBlock U).inv (U.foldFirst 0 x)) = x := by
  have h : (oneBlock U).hom ((oneBlock U).inv (U.foldFirst 0 x)) = U.foldFirst 0 x :=
    ConcreteCategory.congr_hom (oneBlock U).inv_hom_id _
  rw [← zero_face_star, h, ← rowDiff_zero]
  exact row_cycle U 0 x hx

end

/-! ### Exactness before and after normalization -/

section

open AlgebraicTopology
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)

private theorem starred_face {a : ℕ} (i : Fin (a+2)) (x : (starred).obj ⦋a⦌) :
    CosimplicialObject.δ (starred) i x = U.faceH i x := by
  have he : keepStar (δ i).toOrderHom = i.castSucc.succAbove := by
    funext j
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
    · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]
      rfl
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => habiroEnvelopeMap (blockPresentationMap U f)) he) x

private theorem alternating_d (X : CosimplicialObject (ModuleCat.{0} Habiro)) (a : ℕ)
    (x : X.obj ⦋a⦌) :
    ((Alt).obj X).d a (a+1) x = ∑ i : Fin (a+2), (-1 : ℤ)^i.val • X.δ i x := by
  have hd : ((Alt).obj X).d a (a+1) = AlternatingCofaceMapComplex.objD X a :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) a
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X a).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem alt_rowDiff (a : ℕ) (x : (starred).obj ⦋a⦌) :
    ((Alt).obj (starred)).d a (a+1) x = U.rowDiff (a+1) x := by
  erw [alternating_d]
  refine Finset.sum_congr rfl ?_
  exact fun i _ => congrArg (((-1 : ℤ)^i.val) • ·) (starred_face U i x)

private def starCoeff : coeffH ⟶ (normalized (starred)).X 0 :=
  ModuleCat.ofHom (X := coeffH) (Y := (normalized (starred)).X 0)
    (U.includeStarH.hom.toLinearMap.codRestrict (term (starred) 0)
      (fun _ => Submodule.mem_top))

private theorem starCoeff_val (x : U.habiroEnvelope) :
    (U.starCoeff x).val = U.includeStarH x := rfl

private theorem starCoeff_closed : U.starCoeff ≫ (normalized (starred)).d 0 1 = 0 := by
  rw [normalized_d]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (step (starred) 0 (U.starCoeff x)).val = 0
  exact (step_val (starred) 0 (U.starCoeff x)).trans
    ((alternating_d (starred) 0 _).symm.trans ((alt_rowDiff U 0 _).trans (rowDiff_star U x)))

private def starCoeffAug : (single).obj coeffH ⟶ (normalization Habiro).obj (starred) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨U.starCoeff, U.starCoeff_closed⟩

private theorem starCoeffAug_f : U.starCoeffAug.f 0 = U.starCoeff :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem rawAug_val (x : U.habiroEnvelope) :
    (U.starCoeffAug ≫ (inclusion Habiro).app (starred)).f 0 x = U.includeStarH x := by
  erw [HomologicalComplex.comp_f, starCoeffAug_f, ModuleCat.comp_apply, inclusion_val]
  exact starCoeff_val U x

private theorem starCoeffAug_qi : QuasiIso U.starCoeffAug := by
  refine (quasiIso_iff_comp_right U.starCoeffAug ((inclusion Habiro).app (starred))
    (hφ' := inclusion_quasiIso (starred))).mp ?_
  refine (Framed.augmented_iff _).mpr ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hx' := (alt_rowDiff U 0 x).symm.trans hx
    exact ⟨_, (rawAug_val U _).trans (star_section U x hx')⟩
  · intro x y h
    have he := (rawAug_val U x).symm.trans (h.trans (rawAug_val U y))
    exact (Function.LeftInverse.injective (f := U.includeStarH)
      (g := fun z => (oneBlock U).inv (U.foldFirst 0 z)) (star_retract U)) he
  · intro n x hx
    have hx' := (alt_rowDiff U (n+1) x).symm.trans hx
    exact ⟨_, (alt_rowDiff U n _).trans (row_cycle U (n+1) x hx')⟩

end

/-! ### Exterior symbols and the map to the total -/

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. Include a starred form
in bidegree (0,b), acting on coefficients and retaining the wedge. -/
def starWedge (b : ℕ) : U.habiroAJ.X b ⟶ (U.habiroBicomplex.X 0).X b :=
  Framed.copies I[b] U.starCoeff

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The coefficient of each ordered
symbol is included in the distinguished block. -/
theorem starWedge_val (b : ℕ) (x : U.habiroAJ.X b) (I : I[b]) :
    (U.starWedge b x I).val = U.includeStarH (x I) :=
  starCoeff_val U (x I)

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. Augmentation of the normalized
horizontal row in exterior degree b by the starred b-forms in degree zero. -/
def starRowAug (b : ℕ) :
    (single).obj (U.habiroAJ.X b) ⟶ U.habiroBicomplex.flip.X b :=
  Framed.familyMap I[b] U.starCoeffAug

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. In horizontal degree zero the
row augmentation is the inclusion of the starred forms. -/
theorem starRowAug_f (b : ℕ) : (U.starRowAug b).f 0 = U.starWedge b := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => funext fun I => ?_
  exact (Framed.familyMap_apply I[b] U.starCoeffAug x I).trans
    (ConcreteCategory.congr_hom (starCoeffAug_f U) (x I))

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. The fold contracts every
alternating row and normalization preserves the resulting quasi-isomorphism. -/
theorem habiroRow_qi (b : ℕ) : QuasiIso (U.starRowAug b) :=
  Framed.familyMap_quasiIso I[b] U.starCoeffAug (starCoeffAug_qi U)

section

private theorem starCoeff_partial (i : Fin e) :
    ModuleCat.ofHom (R := Habiro) (X := coeffH) (Y := coeffH) (envelopePartial U i) ≫
      U.starCoeff = U.starCoeff ≫ (U.habiroNormalizedPartial i).f 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact (includeStarH_partial U i x).trans (U.habiroNormalizedPartial_val 0 i (U.starCoeff x)).symm

private theorem starWedge_comm (b : ℕ) :
    U.habiroAJ.d b (b+1) ≫ U.starWedge (b+1) =
      U.starWedge b ≫ (U.habiroBicomplex.X 0).d b (b+1) := by
  rw [habiroAJ_d, habiroBicomplex_vertical]
  exact Framed.wedge_natural _ _ U.starCoeff (starCoeff_partial U) b

private def starRows :
    ((single).mapHomologicalComplex upN).obj U.habiroAJ ⟶ U.habiroBicomplex.flip := by
  refine CochainComplex.ofHom U.starRowAug (fun b => ?_)
  apply HomologicalComplex.from_single_hom_ext
  change ((single).map (U.habiroAJ.d b (b+1)) ≫ U.starRowAug (b+1)).f 0 =
    (U.starRowAug b ≫ U.habiroBicomplex.flip.d b (b+1)).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    starRowAug_f, starRowAug_f]
  exact starWedge_comm U b

end

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The cochain map η from the
Jackson complex of the starred copy to the normalized total over ℋ. -/
def habiroEta : U.habiroAJ ⟶ U.habiroTotal :=
  Framed.columnEdge (C := U.habiroBicomplex) U.starRows

/-- Paper: Complete Equation (I.1.7.1.3), p. 47. The degree-b component
lands in the (0,b) summand of the total. -/
theorem habiroEta_f (b : ℕ) :
    U.habiroEta.f b = U.starWedge b ≫ U.habiroBicomplex.ιTotal upN 0 b b (zero_add b) :=
  (Framed.columnEdge_f (C := U.habiroBicomplex) U.starRows b).trans
    (congrArg (· ≫ U.habiroBicomplex.ιTotal upN 0 b b (zero_add b)) (starRowAug_f U b))

/-- Paper: Complete Theorem I.1.7.1.1, pp. 47–48. The starred augmentation
is a quasi-isomorphism over ℋ, by horizontal cohomology in the first quadrant. -/
theorem quasiIso_habiroEta : QuasiIso U.habiroEta :=
  Framed.columnEdge_quasiIso (C := U.habiroBicomplex) U.starRows (habiroRow_qi U)

end Masullo.ADII.ToricPresentation
