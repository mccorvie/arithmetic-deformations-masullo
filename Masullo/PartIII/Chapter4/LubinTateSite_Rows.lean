module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Descent
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartIII.Chapter4.LubinTateSite_Rows_Imports

/-! Passage from faithfully flat vertex covers at finite precision to
completed augmented rows. The product sequence follows the proof in
`Masullo.GeneralBases.Sec5` for a tower of coefficient complexes. -/

public section
noncomputable section
namespace Masullo.ADIII.LubinTateRows

open CategoryTheory Limits Opposite AlgebraicTopology Masullo.ADII.Scholze
open scoped Simplicial ChangeOfRings

local notation "upN" => ComplexShape.up ℕ
section
variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]
    [HasLimitsOfShape (Discrete ℕ) V]

private def towerTerms : (ℕᵒᵖ ⥤ V) ⥤ Discrete ℕ ⥤ V where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map α := Discrete.natTrans fun n ↦ α.app (op n.as)

private instance towerTermsAdditive : (towerTerms (V := V)).Additive where
  map_add := rfl

private def towerProduct : (ℕᵒᵖ ⥤ V) ⥤ V := towerTerms ⋙ lim

private instance limTowerAdditive {J : Type*} [Category* J] [HasLimitsOfShape J V] : (lim (J := J) (C := V)).Additive := by
  constructor
  intro F G a b
  exact limit.hom_ext fun n ↦ by simp [Preadditive.add_comp, Preadditive.comp_add]

private instance towerProductAdditive : (towerProduct (V := V)).Additive :=
  inferInstanceAs (Functor.Additive (towerTerms ⋙ lim))

private def towerInclusion : (lim (J := ℕᵒᵖ) (C := V)) ⟶ towerProduct where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G α := by
    apply Pi.hom_ext
    intro n
    change (lim.map α ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ α.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π, lim_map, limMap_π]

private def towerDifferenceNat : (towerProduct (V := V)) ⟶ towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def towerSequence (K : CochainComplex (ℕᵒᵖ ⥤ V) ℕ) : ShortComplex (CochainComplex V ℕ) :=
  ShortComplex.mk ((towerInclusion.mapHomologicalComplex upN).app K)
    ((towerDifferenceNat.mapHomologicalComplex upN).app K) (by
      ext i
      exact (K.X i).lift_π_app_towerDifference (limit.cone _))

private theorem towerSequence_exact (K : CochainComplex (ℕᵒᵖ ⥤ V) ℕ)
    (h : ∀ n, Epi (K.X n).towerDifference) : (towerSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := K.X n
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit F)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h n)

private def towerSequenceMap {K L : CochainComplex (ℕᵒᵖ ⥤ V) ℕ} (f : K ⟶ L) :
    towerSequence K ⟶ towerSequence L where
  τ₁ := (lim.mapHomologicalComplex upN).map f
  τ₂ := (towerProduct.mapHomologicalComplex upN).map f
  τ₃ := (towerProduct.mapHomologicalComplex upN).map f
  comm₁₂ := ((towerInclusion.mapHomologicalComplex upN).naturality f)
  comm₂₃ := ((towerDifferenceNat.mapHomologicalComplex upN).naturality f)

private theorem limit_quasiIso [HasExactLimitsOfShape (Discrete ℕ) V]
    {K L : CochainComplex (ℕᵒᵖ ⥤ V) ℕ} (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, Epi (K.X n).towerDifference) (hL : ∀ n, Epi (L.X n).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let G := towerTerms (V := V)
  have hg : QuasiIso ((G.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  have hp : QuasiIso ((towerProduct.mapHomologicalComplex upN).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology ((G.mapHomologicalComplex upN).map f) lim
  let O := HomologicalComplex.opFunctor V upN
  let φ := (O.mapShortComplex).map (ShortComplex.opMap (towerSequenceMap f))
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    ((towerSequence_exact L hL).op.map_of_exact O) ((towerSequence_exact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

variable {A : Type} [CommRing A]
local notation "Mod" => (ModuleCat A : Type 1)
local notation "Cx" => CochainComplex Mod ℕ

private theorem difference_epi_of_surjective (T : ℕᵒᵖ ⥤ ModuleCat.{0} A)
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := ModuleCat.piIsoPi M
  apply (ModuleCat.epi_iff_surjective _).2
  intro z
  obtain ⟨x, hx⟩ := h (e.hom z)
  refine ⟨e.inv x, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  funext n
  have proj (y : (∏ᶜ M : ModuleCat.{0} A)) (k : ℕ) : e.hom y k = Pi.π M k y :=
    congrArg (fun f : ∏ᶜ M ⟶ M k ↦ f y) (ModuleCat.piIsoPi_hom_ker_subtype M k)
  have coords (k : ℕ) : Pi.π M k (e.inv x) = x k :=
    congrArg (fun f : ModuleCat.of A (∀ n, M n) ⟶ M k ↦ f x) (ModuleCat.piIsoPi_inv_kernel_ι M k)
  rw [proj, ← congrFun hx n]
  have hd := congrArg (fun f : ∏ᶜ M ⟶ M n ↦ f (e.inv x)) (T.towerDifference_π n)
  exact hd.trans (congrArg₂ (· - ·) (coords n) (congrArg _ (coords (n+1))))

private theorem difference_epi (T : ℕᵒᵖ ⥤ Mod)
    (hs : ∀ n : ℕ, Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op)) :
    Epi T.towerDifference := by
  apply difference_epi_of_surjective
  intro y
  let x : ∀ n : ℕ, T.obj (op n) :=
    Nat.rec 0 (fun n v ↦ (hs n (v - y n)).choose)
  refine ⟨x, funext (fun n ↦ ?_)⟩
  exact congrArg (x n - ·) ((hs n (x n - y n)).choose_spec) |>.trans (sub_sub_cancel _ _)

/-- A row at one precision is the restriction of a Čech calculation
over the base algebra T. The map on the source compares the degree-zero
complex to the alternating complex of the constant algebra. -/
@[expose] def CechStage (T : CommAlgCat.{0} A) {K L : Cx} (f : K ⟶ L) : Prop :=
  let X := (Functor.const SimplexCategory).obj (CommAlgCat.of T T)
  let Alt := alternatingCofaceMapComplex (ModuleCat.{0} T)
  let G := (ModuleCat.restrictScalars (algebraMap A T)).mapHomologicalComplex upN
  ∃ (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (i : X ⟶ Y) (V : CommAlgCat.{0} T)
    (vertex : ∀ n : SimplexCategory, Fin (n.len + 1) → (V ⟶ Y.obj n)),
    Module.FaithfullyFlat T V ∧
    (∀ n, Nonempty (IsColimit (htVertexCofan i V vertex n))) ∧
    (∀ {n m : SimplexCategory} (g : n ⟶ m) (j : Fin (n.len + 1)),
      vertex n j ≫ Y.map g = vertex m (g.toOrderHom j)) ∧
    ∃ (u : K ⟶ G.obj (Alt.obj (X ⋙ RelativeAlgebra.underlying T)))
      (v : L ≅ G.obj (Alt.obj (Y ⋙ RelativeAlgebra.underlying T))),
      QuasiIso u ∧ f ≫ v.hom = u ≫ G.map (Alt.map (Functor.whiskerRight i (RelativeAlgebra.underlying T)))

private theorem cechStage_quasiIso (T : CommAlgCat.{0} A) {K L : Cx} (f : K ⟶ L)
    (h : CechStage T f) : QuasiIso f := by
  obtain ⟨Y, i, V, w, hf, hc, hn, u, v, hu, e⟩ := h
  have hi := htVertexCoproduct_quasiIso i V w hf hc hn
  rw [← quasiIso_iff_comp_right f v.hom, e, quasiIso_iff_comp_left]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars (algebraMap A T))

/-- The inverse limit of the alternating maps at all precisions, taken
along surjections on every term. -/
@[expose] def CompletedRow (T : ℕ → CommAlgCat.{0} A) {K L : Cx} (f : K ⟶ L) : Prop :=
  ∃ (P Q : CochainComplex (ℕᵒᵖ ⥤ Mod) ℕ) (p : P ⟶ Q),
    (∀ i n, Function.Surjective ((P.X i).map (homOfLE (Nat.le_succ n)).op)) ∧
    (∀ i n, Function.Surjective ((Q.X i).map (homOfLE (Nat.le_succ n)).op)) ∧
    (∀ r, CechStage (T r) ((((evaluation _ _).obj (op r)).mapHomologicalComplex upN).map p)) ∧
    Nonempty (Arrow.mk f ≅ Arrow.mk ((lim.mapHomologicalComplex upN).map p))

/-- Paper: Complete Proposition III.4.2.2.2, p. 315. Faithfully flat Čech
descent at each level gives descent on passing to the inverse limit. -/
theorem completedRow_quasiIso (T : ℕ → CommAlgCat.{0} A) {K L : Cx} (f : K ⟶ L)
    (h : CompletedRow T f) : QuasiIso f := by
  obtain ⟨P, Q, p, hp, hq, he, ⟨e⟩⟩ := h
  have : QuasiIso p := (HomologicalComplex.quasiIso_iff_evaluation p).mpr fun r ↦
    cechStage_quasiIso _ _ (he r.unop)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ e).mpr ?_
  exact limit_quasiIso p (fun i ↦ difference_epi _ (hp i)) (fun i ↦ difference_epi _ (hq i))

end Masullo.ADIII.LubinTateRows
