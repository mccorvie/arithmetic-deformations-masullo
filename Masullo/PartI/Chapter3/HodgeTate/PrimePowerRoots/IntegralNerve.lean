module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve.Colimit
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralNerve_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. For the empty frame the absolute
and relative nerves have the same moving labels. The reindexing below
identifies their finite stages before passing to the filtered colimit. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
open Masullo.ADII.Scholze
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "B[" A "]" => common habiroData A

namespace IntegralNerve
open RelativeNerve

/-- The empty polynomial frame of the integers. -/
def emptyFrame : ZFrame 0 ℤ where
  x := (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom
  etale := RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).bijective

local notation "F" => emptyFrame

/-- View a smooth ring as a smooth ℤ-algebra. -/
@[expose] def overInt (A : SmoothZ) : (smoothAlgebras ℤ).FullSubcategory :=
  ⟨CommAlgCat.of ℤ A.obj, A.property⟩

section Indices

variable (A : SmoothZ)

private def lists : generatingSets A.obj ≃o generators F (overInt A) where
  toFun V := ⟨V.val, by
    change Algebra.adjoin ℤ (Set.range (baseValue F (overInt A)) ∪ _) = ⊤
    rw [Set.range_eq_empty, Set.empty_union]
    exact V.property⟩
  invFun V := ⟨V.val, by
    have h := V.property
    change Algebra.adjoin ℤ (Set.range (baseValue F (overInt A)) ∪ _) = ⊤ at h
    rwa [Set.range_eq_empty, Set.empty_union] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable (V : generatingSets A.obj) (a : SimplexCategory)

private def idx : Fin ((a.len + 1) * V.val.card) ≃ Fin (0 + (a.len + 1) * (lists A V).val.card) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) V.val.equivFin.symm)).trans
    ((Equiv.emptySum (Fin 0) _).symm.trans (indices F (lists A V) a))

private theorem idx_pair (i : Fin (a.len+1)) (j : Fin V.val.card) :
    idx A V a (finProdFinEquiv (i,j)) =
      indices F (lists A V) a (.inr (i,V.val.equivFin.symm j)) := by
  simp only [idx, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rfl

private theorem evalY {d : ℕ} {R : Type} [CommRing R] (G : ZFrame d R)
    {E : (smoothAlgebras R).FullSubcategory} (W : generators G E) (b : SimplexCategory)
    (i : Fin (b.len+1)) (j : W.val) :
    (toric G W b).ε (MvPolynomial.X (indices G W b (.inr (i,j)))) = (1 : S) ⊗ₜ[ℤ] j.val := by
  rw [toric_eval]
  exact evaluation_Y G W b i j

private theorem idx_eval (i : Fin ((ConstPresentation.stage A V).blocks a.len).e) :
    ((ConstPresentation.stage A V).blocks a.len).U.ε (MvPolynomial.X i) =
      (presentation F (lists A V) a).U.ε (MvPolynomial.X (idx A V a i)) := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (finProdFinEquiv (m := a.len+1) (n := V.val.card)).surjective i
  refine Eq.trans ?_ (evalY F (lists A V) a b (V.val.equivFin.symm j) |>.symm.trans ?_)
  · change ((Affine.stage A V).blocks a.len).ε (MvPolynomial.X (finProdFinEquiv (b,j))) = _
    rw [(Affine.stage A V).blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, Equiv.symm_apply_apply, stage_eval]
    rfl
  · exact congrArg (fun k => (presentation F (lists A V) a).U.ε (MvPolynomial.X k))
      (idx_pair A V a b j).symm

private def forward :
    LabelledMap ((ConstPresentation.stage A V).blocks a.len) (presentation F (lists A V) a) where
  φ := 𝟙 A
  v := idx A V a
  eval_eq i := (tensorMap_id_apply A _).trans (idx_eval A V a i)

private def backward :
    LabelledMap (presentation F (lists A V) a) ((ConstPresentation.stage A V).blocks a.len) where
  φ := 𝟙 A
  v := (idx A V a).symm
  eval_eq i := by
    refine (tensorMap_id_apply A _).trans ?_
    exact (congrArg (fun k => (presentation F (lists A V) a).U.ε (MvPolynomial.X k))
      ((idx A V a).apply_symm_apply i).symm).trans (idx_eval A V a _).symm

end Indices

section Maps

variable {U V W : ConstPresentation}

private def act (g : LabelledMap U V) : U.U.habiroEnvelope ⟶ V.U.habiroEnvelope :=
  ToricPresentation.habiroEnvelopeMap g.toPresentationMap

private theorem act_comp (g : LabelledMap U V) (u : LabelledMap V W) :
    act g ≫ act u = act (u.comp g) := by
  rw [act, act, act, LabelledMap.toPresentationMap_comp, ToricPresentation.habiroEnvelopeMap_comp]

private theorem act_id : act (LabelledMap.id U) = 𝟙 _ := by
  rw [act, LabelledMap.toPresentationMap_id, ToricPresentation.habiroEnvelopeMap_id]

private theorem same {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {D : ToricPresentation e R} {E : ToricPresentation k R'}
    {g u : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = u.toRingHom) : g = u := by
  cases g with
  | mk g _ _ =>
    cases u with
    | mk u _ _ =>
      have h : g = u := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst u
      rfl

end Maps

section Stages
variable (A : SmoothZ) (V W : generatingSets A.obj) (a : SimplexCategory)

private def component :
    ((ConstPresentation.stage A V).blocks a.len).U.habiroEnvelope ≅
      (presentation F (lists A V) a).U.habiroEnvelope where
  hom := act (forward A V a)
  inv := act (backward A V a)
  hom_inv_id := by
    rw [act_comp, show (backward A V a).comp (forward A V a) = LabelledMap.id _ from
      LabelledMap.ext (Category.id_comp _) (funext (idx A V a).symm_apply_apply), act_id]
  inv_hom_id := by
    rw [act_comp, show (forward A V a).comp (backward A V a) = LabelledMap.id _ from
      LabelledMap.ext (Category.id_comp _) (funext (idx A V a).apply_symm_apply), act_id]

private theorem absMap {a b : SimplexCategory} (θ : a ⟶ b) :
    ((Hab.stages habiroData A).obj V).map θ =
      act (LabelledMap.block (ConstPresentation.stage A V) θ.toOrderHom) := by
  let D := Affine.stage A V
  have he : blockPresentationMap D θ.toOrderHom =
      (LabelledMap.block (ConstPresentation.stage A V) θ.toOrderHom).toPresentationMap := by
    apply same
    rw [blockPresentationMap_toRingHom, LabelledMap.toPresentationMap_toRingHom]
    rfl
  exact congrArg (ToricPresentation.habiroEnvelopeMap
    (U := D.blocks a.len) (V := D.blocks b.len)) he

private theorem absTrans (u : V ⟶ W) :
    ((Hab.stages habiroData A).map u).app a =
      act ((LabelledMap.ofAlgHom (𝟙 A) V W (fun _ hx => leOfHom u hx)).onBlocks a.len) := by
  let hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val := fun _ hx => leOfHom u hx
  obtain ⟨g, hg, hrename, hφ⟩ := substitution_app habiroData (Affine.stage A V) (Affine.stage A W)
    (Algebra.TensorProduct.map (AlgHom.id S S) (𝟙 A : A ⟶ A).hom.hom.toIntAlgHom)
    (labelMap (𝟙 A) V W hw) (stage_eval_labelMap (𝟙 A) V W hw) a
  refine hφ.trans ?_
  have he : g = ((LabelledMap.ofAlgHom (𝟙 A) V W hw).onBlocks a.len).toPresentationMap := by
    apply same
    rw [hrename, LabelledMap.toPresentationMap_toRingHom]
    rfl
  exact congrArg (ToricPresentation.habiroEnvelopeMap
    (U := (Affine.stage A V).blocks a.len) (V := (Affine.stage A W).blocks a.len)) he

private theorem square {a b : SimplexCategory} (θ : a ⟶ b) :
    (forward A V b).comp (LabelledMap.block (ConstPresentation.stage A V) θ.toOrderHom) =
      (RelativeNerve.substitution F (𝟙 (overInt A)) (lists A V) (lists A V)
        (fun _ h => h) θ).comp (forward A V a) := by
  refine LabelledMap.ext rfl ?_
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := a.len+1) (n := V.val.card)).surjective t
  change idx A V b (ToricPresentation.blockIndex θ.toOrderHom (finProdFinEquiv (i,j))) =
    reindex F (𝟙 (overInt A)) (lists A V) (lists A V) (fun _ h => h) θ
      (idx A V a (finProdFinEquiv (i,j)))
  simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply, idx_pair]
  exact (reindex_Y F (𝟙 (overInt A)) (lists A V) (lists A V) (fun _ h => h) θ
    i (V.val.equivFin.symm j)).symm

private theorem transSquare (u : V ⟶ W) :
    (forward A W a).comp ((LabelledMap.ofAlgHom (𝟙 A) V W
      (fun _ hx => leOfHom u hx)).onBlocks a.len) =
      (RelativeNerve.substitution F (𝟙 (overInt A)) (lists A V) (lists A W)
        (fun _ h => leOfHom u h) (𝟙 a)).comp (forward A V a) := by
  refine LabelledMap.ext rfl ?_
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := a.len+1) (n := V.val.card)).surjective t
  change idx A W a (blockLabels (labelMap (𝟙 A) V W
    (fun _ hx => leOfHom u hx)) a.len (finProdFinEquiv (i,j))) =
    reindex F (𝟙 (overInt A)) (lists A V) (lists A W) (fun _ h => leOfHom u h) (𝟙 a)
      (idx A V a (finProdFinEquiv (i,j)))
  simp only [blockLabels, Equiv.symm_apply_apply, idx_pair, labelMap]
  exact (reindex_Y F (𝟙 (overInt A)) (lists A V) (lists A W) (fun _ h => leOfHom u h) (𝟙 a)
    i (V.val.equivFin.symm j)).symm

private def stageIso :
    (Hab.stages habiroData A).obj V ≅ RelativeNerve.stage F (lists A V) :=
  NatIso.ofComponents (component A V) (by
    intro a b θ
    rw [absMap]
    exact (act_comp _ _).trans ((congrArg act (square A V θ)).trans (act_comp _ _).symm))

private def stagesIso : Hab.stages habiroData A ≅
    (lists A).equivalence.functor ⋙ RelativeNerve.stages F (overInt A) :=
  NatIso.ofComponents (stageIso A) (by
    intro V W u
    apply NatTrans.ext
    funext a
    rw [NatTrans.comp_app, NatTrans.comp_app, absTrans]
    exact (act_comp _ _).trans
      ((congrArg act (transSquare A V W a u)).trans (act_comp _ _).symm))

/-- Identify the absolute nerve with the relative nerve for the empty frame. -/
def nerveIso : B[A] ≅ RelativeNerve.nerve F (overInt A) :=
  colim.mapIso (stagesIso A) ≪≫ Functor.Final.colimitIso (lists A).equivalence.functor
    (RelativeNerve.stages F (overInt A))

private theorem ι_e : colimit.ι (Hab.stages habiroData A) V ≫ (nerveIso A).hom =
    (stageIso A V).hom ≫ inclusion F (lists A V) := by
  let D := RelativeNerve.stages F (overInt A)
  let L := (lists A).equivalence.functor
  exact (colimit.ι_map_assoc (stagesIso A).hom V (Functor.Final.colimitIso L D).hom).trans
    (congrArg ((stagesIso A).hom.app V ≫ ·) (Functor.Final.ι_colimitIso_hom L D V))

private def coeff (U : ConstPresentation) :
    MvPolynomial (Fin U.e) S →+* U.U.habiroEnvelope :=
  U.U.toHabiroEnvelope.comp (algebraMap _ _)

private theorem act_X {P Q : ConstPresentation} (g : LabelledMap P Q) (i : Fin P.e) :
    act g (coeff P (MvPolynomial.X i)) = coeff Q (MvPolynomial.X (g.v i)) := by
  unfold act coeff
  rw [RingHom.comp_apply, RingHom.comp_apply, ToricPresentation.habiroEnvelopeMap_apply,
    fractional_coeff, LabelledMap.toPresentationMap_toRingHom]
  exact congrArg (fun x => Q.U.toHabiroEnvelope (algebraMap _ _ x))
    (MvPolynomial.rename_X g.v i)

private theorem label (b : Fin (a.len+1)) (i : Fin V.val.card) :
    ((nerveIso A).hom.app a).hom (((colimit.ι (Hab.stages habiroData A) V).app a).hom
      (coeff ((ConstPresentation.stage A V).blocks a.len)
        (MvPolynomial.X (finProdFinEquiv (b,i))))) =
      nerveY F (overInt A) a b (V.val.equivFin.symm i).val := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ι_e A V) a) _).trans ?_
  refine Eq.trans ?_ (inclusion_Y F (lists A V) a b (V.val.equivFin.symm i))
  apply congrArg ((inclusion F (lists A V)).app a).hom
  refine (act_X (forward A V a) (finProdFinEquiv (b,i))).trans ?_
  exact congrArg (fun k => coefficient F (lists A V) a (MvPolynomial.X k)) (idx_pair A V a b i)

-- Degree zero of the numerator formula computes a coordinate power at any finite stage.
private theorem labelZero (p : Nat.Primes) (i : Fin V.val.card) :
    ((nerveIso A).hom.app ⦋0⦌).hom (coord A (m := 0) 0 (V.val.equivFin.symm i).val ^ p.val) =
      (nerveY F (overInt A) ⦋0⦌ 0 (V.val.equivFin.symm i).val) ^ p.val := by
  obtain ⟨u, _, hu⟩ := numerator_fraction p V 0 (fun _ => i)
  dsimp only [numerator] at hu
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_smul] at hu
  rw [← hu, ← label A V ⦋0⦌ 0 i]
  let P := (ConstPresentation.stage A V).blocks 0
  let g : P.U.habiroEnvelope →+* (RelativeNerve.nerve F (overInt A)).obj ⦋0⦌ :=
    ((nerveIso A).hom.app ⦋0⦌).hom.toRingHom.comp
      ((colimit.ι (Hab.stages habiroData A) V).app ⦋0⦌).hom.toRingHom
  exact map_pow (g.comp (coeff P)) (MvPolynomial.X
    (finProdFinEquiv ((0 : Fin 1),i))) p.val

/-- The identification preserves the powers of the labelled coordinates used in the symbols. -/
theorem labelPow (p : Nat.Primes) {m : ℕ} (b : Fin (m+1)) (x : A.obj) :
    ((nerveIso A).hom.app ⦋m⦌).hom (coord A b x ^ p.val) =
      (nerveY F (overInt A) ⦋m⦌ b x) ^ p.val := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let W : generatingSets A.obj := ⟨insert x V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono (Finset.subset_insert _ _)))⟩
  let j := W.val.equivFin ⟨x, Finset.mem_insert_self ..⟩
  have h := labelZero A W p j
  dsimp only [j] at h
  rw [Equiv.symm_apply_apply] at h
  let θ := SimplexCategory.const ⦋0⦌ ⦋m⦌ b
  have he := (nerveIso A).hom.naturality θ
  have hl := ConcreteCategory.congr_hom he (coord A (m := 0) 0 x ^ p.val)
  change ((nerveIso A).hom.app ⦋m⦌).hom (((B[A]).map θ).hom _) =
    ((RelativeNerve.nerve F (overInt A)).map θ).hom (((nerveIso A).hom.app ⦋0⦌).hom _) at hl
  rw [map_pow, coord_map, h, map_pow ((RelativeNerve.nerve F (overInt A)).map θ).hom] at hl
  exact hl.trans (congrArg (· ^ p.val) (simplex_Y F (overInt A) θ 0 x))

end Stages

end IntegralNerve
end Masullo.ADII.Hab.PrimePower.Symbols
