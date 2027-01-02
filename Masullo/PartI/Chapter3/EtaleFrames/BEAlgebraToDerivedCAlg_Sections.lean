module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgCategoricalFibration

/-!
# Evaluation and operations of coherent commutative algebras

Paper: Complete I.1.6.4.3, p. 46 and HinichRect §4.2, p. 26, (49).
A family of sections gives a natural operation for each pointed map. On
inert maps these are equivalences, so evaluation at the singleton detects
equivalences. This uses the Segal condition in the localized fibres.

The family horn argument adapts Tau Ceti's CoCartesian/Uniqueness.lean
(copyright 2026 The Tau Ceti contributors, Apache 2.0) to arbitrary
parameter spaces and a second lift which need not be coCartesian.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet TauCeti
open scoped Simplicial

section Families

variable {X S Z : SSet.{1}} {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t}
  {a : Z ⟶ (fiber p s : SSet)}

private structure Family (p : X ⟶ S) (e : Edge s t) (a : Z ⟶ (fiber p s : SSet)) where
  target : Z ⟶ (fiber p t : SSet)
  line : Z ⊗ Δ[1] ⟶ X
  start : ι₀ ≫ line = a ≫ (fiber p s).ι
  finish : ι₁ ≫ line = target ≫ (fiber p t).ι
  over : line ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge

private def Family.Cart (T : Family p e a) : Prop :=
  ∀ x : Z _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ T.line))).IsCoCartesian p

private def push (a : Z ⟶ (fiber p s : SSet)) (T : CoCartesianTransport p e) :
    Family p e a where
  target := a ≫ T.functor
  line := a ▷ Δ[1] ≫ T.homotopy
  start := by rw [ι₀_comp_assoc, T.ι₀_homotopy]
  finish := by rw [ι₁_comp_assoc, T.ι₁_homotopy, Category.assoc]
  over := by rw [Category.assoc, T.homotopy_comp, whiskerRight_snd_assoc]

private theorem push_cart (a : Z ⟶ (fiber p s : SSet)) (T : CoCartesianTransport p e) :
    (push a T).Cart := by
  intro x
  refine (T.isCoCartesian (a.app _ x)).of_edge_eq ?_
  dsimp only [push]
  rw [lift_whiskerRight_assoc, const_comp]

private lemma exists_lift_homotopies [InnerFibration p] (T T' : Family p e a) (ht : T.Cart) :
    ∃ l : Z ⊗ Δ[2] ⟶ X, Z ◁ stdSimplex.δ 2 ≫ l = T.line ∧
      Z ◁ stdSimplex.δ 1 ≫ l = T'.line ∧
      l ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (S.σ 1 e.edge) := by
  let σ : (Λ[2, 0] : SSet) ⟶ (ihom Z).obj X :=
    horn₂₀.isPushout.desc (curry T.line) (curry T'.line) (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_stdSimplex_δ_one,
        Category.assoc, Category.assoc, Family.start, Family.start])
  have hσ₀₁ : horn₂₀.ι₀₁ ≫ σ = curry T.line := horn₂₀.isPushout.inl_desc _ _ _
  have hσ₀₂ : horn₂₀.ι₀₂ ≫ σ = curry T'.line := horn₂₀.isPushout.inr_desc _ _ _
  have hσp : σ ≫ (ihom Z).map p =
      curry (snd _ _ ≫ Λ[2, 0].ι ≫ SSet.yonedaEquiv.symm (S.σ 1 e.edge)) := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hσ₀₁, ← curry_natural_right, ← curry_natural_left, Family.over,
        whiskerLeft_snd_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (fun φ ↦ curry (snd _ _ ≫ SSet.yonedaEquiv.symm φ))
        (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · rw [reassoc_of% hσ₀₂, ← curry_natural_right, ← curry_natural_left, Family.over,
        whiskerLeft_snd_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (fun φ ↦ curry (snd _ _ ≫ SSet.yonedaEquiv.symm φ))
        (δ_comp_σ_self_apply (1 : Fin 2) _).symm
  have hface₀₁ : Z ◁ horn₂₀.ι₀₁ ≫ uncurry σ = T.line := by
    rw [← uncurry_natural_left, hσ₀₁, uncurry_curry]
  have hface₀₂ : Z ◁ horn₂₀.ι₀₂ ≫ uncurry σ = T'.line := by
    rw [← uncurry_natural_left, hσ₀₂, uncurry_curry]
  obtain ⟨l, hl, hlp⟩ := exists_lift_tensor_horn_zero p _ (uncurry σ)
    (by rw [← uncurry_natural_right, hσp, uncurry_curry]) fun z ↦ by
      refine (ht z).of_edge_eq ?_
      rw [Edge.mk'_edge, Edge.mk'_edge, horn.edge_two_zero_eq_ι_app,
        ← Category.id_comp (lift (SSet.const z) (𝟙 Δ[1])), Category.assoc, SSet.yonedaEquiv_comp]
      change T.line.app _ ((lift (SSet.const z) (𝟙 Δ[1])).app _ _) =
        (Z ◁ horn₂₀.ι₀₁ ≫ uncurry σ).app _
          (Z.σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1]))
      rw [hface₀₁]
      exact congrArg (T.line.app _) (Prod.ext (const_app_one (W := Δ[1]) z _) rfl)
  refine ⟨l, ?_, ?_, hlp⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), MonoidalCategory.whiskerLeft_comp_assoc, hl,
      hface₀₁]
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), MonoidalCategory.whiskerLeft_comp_assoc, hl,
      hface₀₂]

/-- The components of the face opposite to `0` of a family `l` as in `exists_lift_homotopies`
are equivalences of `X_t`, by uniqueness of coCartesian lifts. -/
private lemma isEquivalence_of_lift (T T' : Family p e a) (ht : T.Cart) (ht' : T'.Cart)
    {l : Z ⊗ Δ[2] ⟶ X} (hl₂ : Z ◁ stdSimplex.δ 2 ≫ l = T.line)
    (hl₁ : Z ◁ stdSimplex.δ 1 ≫ l = T'.line)
    (hlp : l ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (S.σ 1 e.edge)) (x : Z _⦋0⦌)
    {g : Edge (T.target.app _ x) (T'.target.app _ x)}
    (hg : (g.map (fiber p t).ι).edge =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ Z ◁ stdSimplex.δ 0 ≫ l)) :
    g.IsEquivalence := by
  have hlc {n m : ℕ} (v : Δ[m] ⟶ Δ[n]) :
      v ≫ lift (SSet.const x) (𝟙 Δ[n]) = lift (SSet.const x) (𝟙 Δ[m]) ≫ Z ◁ v := by
    rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  have hsrc (U : Family p e a) :
      X.δ 1 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ U.line)) = (a.app _ x).val := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlc, Category.assoc,
      whiskerLeft_stdSimplex_δ_one, Category.assoc, Family.start, lift_fst_assoc, const_comp,
      SSet.yonedaEquiv_const]
    rfl
  have htgt (U : Family p e a) :
      X.δ 0 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ U.line)) = (U.target.app _ x).val := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlc, Category.assoc,
      whiskerLeft_stdSimplex_δ_zero, Category.assoc, Family.finish, lift_fst_assoc,
      ← Category.assoc, const_comp, const_comp,
      SSet.yonedaEquiv_const]
    rfl
  let F : Edge (a.app _ x).val (T.target.app _ x).val := Edge.mk _ (hsrc T) (htgt T)
  let F' : Edge (a.app _ x).val (T'.target.app _ x).val := Edge.mk _ (hsrc T') (htgt T')
  have hc₂ : X.δ 2 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ l)) = F.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlc, Category.assoc, hl₂]
    rfl
  have hc₁ : X.δ 1 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ l)) = F'.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlc, Category.assoc, hl₁]
    rfl
  have hc₀ : X.δ 0 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ l)) = (g.map (fiber p t).ι).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hlc, Category.assoc, hg]
  have hc : p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ l)) = S.σ 1 (p.app _ F.edge) := by
    change _ = S.σ 1 (p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T.line)))
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hlp,
      Family.over, lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hF : F.IsCoCartesian p := (ht x).of_edge_eq rfl
  have hF' : F'.IsCoCartesian p := (ht' x).of_edge_eq rfl
  exact hF.isEquivalence_of_compStruct hF' (Edge.CompStruct.mk _ hc₂ hc₀ hc₁) hc

private theorem factor [InnerFibration p] (T T' : Family p e a) (ht : T.Cart) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm T.target) ((ihomObj₀Equiv _ _).symm T'.target),
      (T'.Cart → α.IsEquivalence) ∧
      ∃ l : Z ⊗ Δ[2] ⟶ X, Z ◁ stdSimplex.δ 2 ≫ l = T.line ∧
        Z ◁ stdSimplex.δ 1 ≫ l = T'.line ∧ l ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (S.σ 1 e.edge) ∧
        ((ihom Z).map (fiber p t).ι).app _ α.edge = SSet.yonedaEquiv (curry (Z ◁ stdSimplex.δ 0 ≫ l)) := by
  obtain ⟨l, hl₂, hl₁, hlp⟩ := exists_lift_homotopies T T' ht
  have hconst : (SSet.yonedaEquiv.symm (S.δ 0 (S.σ 1 e.edge)) : Δ[1] ⟶ S) = SSet.const t := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one, Edge.id_edge]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (S.σ 0) e.tgt_eq)
  have hl₀ : (Z ◁ stdSimplex.δ 0 ≫ l) ≫ p = SSet.const t := by
    rw [Category.assoc, hlp, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hconst,
      comp_const]
  let g' := fiber.lift (Z ◁ stdSimplex.δ 0 ≫ l) p t hl₀
  have hg' : g' ≫ (fiber p t).ι = Z ◁ stdSimplex.δ 0 ≫ l :=
    fiber.lift_ι _ _ _ _
  have hend (U : Family p e a) (j : Fin 3)
      (hj : Z ◁ stdSimplex.δ j ≫ l = U.line) (v : Fin 2)
      (hv : stdSimplex.δ v ≫ stdSimplex.δ 0 = stdSimplex.δ 0 ≫ stdSimplex.δ j) :
      Z ◁ stdSimplex.δ v ≫ g' = fst _ _ ≫ U.target := by
    rw [← cancel_mono (fiber p t).ι, Category.assoc, hg', ← MonoidalCategory.whiskerLeft_comp_assoc,
      hv, MonoidalCategory.whiskerLeft_comp_assoc, hj, whiskerLeft_stdSimplex_δ_zero,
      Category.assoc, Family.finish, Category.assoc]
  let α : Edge ((ihomObj₀Equiv _ _).symm T.target) ((ihomObj₀Equiv _ _).symm T'.target) :=
    Edge.mk (SSet.yonedaEquiv (curry g'))
      (SSet.yonedaEquiv.symm.injective (by
        rw [SSet.yonedaEquiv_symm_δ_yonedaEquiv_curry, SSet.yonedaEquiv_symm_ihomObj₀Equiv_symm,
          hend T 2 hl₂ 1 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 1) (by decide)).symm]))
      (SSet.yonedaEquiv.symm.injective (by
        rw [SSet.yonedaEquiv_symm_δ_yonedaEquiv_curry, SSet.yonedaEquiv_symm_ihomObj₀Equiv_symm,
          hend T' 1 hl₁ 0 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 0) le_rfl).symm]))
  refine ⟨α, ?_, l, hl₂, hl₁, hlp, ?_⟩
  case refine_2 =>
    change ((ihom Z).map _).app _ (SSet.yonedaEquiv (curry g')) = _
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, hg']
  intro ht'
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt α).2 fun x ↦ ?_
  rw [← Edge.isEquivalence_ofEq_iff (evalAt_app_ihomObj₀Equiv_symm x T.target)
    (evalAt_app_ihomObj₀Equiv_symm x T'.target)]
  refine isEquivalence_of_lift T T' ht ht' hl₂ hl₁ hlp x ?_
  change (fiber p t).ι.app _ ((evalAt x _).app _ (SSet.yonedaEquiv (curry g'))) = _
  rw [← SSet.yonedaEquiv_comp, curry_evalAt, ← SSet.yonedaEquiv_comp, Category.assoc, hg']

/-- Paper: Complete I.3.5.5.1, pp. 107–108. Factor a specified coCartesian
family in the total category through the chosen transport. Retain the entire
triangle and the precise last edge in the fibre. -/
theorem transport_triangle [InnerFibration p]
    (T : CoCartesianTransport p e) (b : Z ⟶ (fiber p t : SSet))
    (L : Z ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ L = a ≫ (fiber p s).ι) (h₁ : ι₁ ≫ L = b ≫ (fiber p t).ι)
    (h : L ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hc : ∀ x : Z _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ L))).IsCoCartesian p) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (a ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm b), α.IsEquivalence ∧
      ∃ l : Z ⊗ Δ[2] ⟶ X, Z ◁ stdSimplex.δ 2 ≫ l = a ▷ Δ[1] ≫ T.homotopy ∧
        Z ◁ stdSimplex.δ 1 ≫ l = L ∧
        ((ihom Z).map (fiber p t).ι).app _ α.edge =
          SSet.yonedaEquiv (curry (Z ◁ stdSimplex.δ 0 ≫ l)) := by
  let c : Family p e a := ⟨b, L, h₀, h₁, h⟩
  obtain ⟨α, hα, l, hl, hl', _, h₀'⟩ := factor (push a T) c (push_cart _ _)
  exact ⟨α, hα hc, l, hl, hl', h₀'⟩

end Families

section Evaluation

variable {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})
local notation "B" => nerve (FinPointed : Type 1)
local notation "A" => (inertSections p : SSet)

/-- The evaluation map on all simplices, retaining the arity input. -/
@[expose] def evaluate : B ⊗ A ⟶ X :=
  (ihomOver.homEquiv (inertSections p).ι).val

theorem evaluate_over : evaluate p ≫ p = fst _ _ :=
  (ihomOver.homEquiv (inertSections p).ι).property.trans (Category.comp_id _)

/-- Evaluation in the actual fibre of the arity map. -/
def atArity (n : FinPointed.{1}) : A ⟶ fiber p n.vertex :=
  fiber.lift (lift (SSet.const n.vertex) (𝟙 _) ≫ evaluate p) p n.vertex
    (by rw [Category.assoc, evaluate_over, lift_fst])

theorem atArity_ι (n : FinPointed.{1}) :
    atArity p n ≫ (fiber p n.vertex).ι = lift (SSet.const n.vertex) (𝟙 _) ≫ evaluate p :=
  fiber.lift_ι _ _ _ _

theorem atArity_eval (n : FinPointed.{1}) :
    atArity p n ≫ (fiber p n.vertex).ι =
      (inertSections p).ι ≫ (coherentSections p).ι ≫ evalAt n.vertex X := by
  rw [atArity_ι, ← Category.assoc, ← curry_uncurry ((inertSections p).ι ≫ _), curry_evalAt]
  rw [evaluate, ihomOver.homEquiv_apply_coe]

variable {m n : FinPointed.{1}} (u : m ⟶ n)
local notation "edgeMap" => SSet.yonedaEquiv.symm (Edge.edge (nerve.edgeMk u))
local notation "opLine" => (lift (snd A Δ[1] ≫ edgeMap) (fst A Δ[1]) ≫ evaluate p)

private def along : Family p (nerve.edgeMk u) (atArity p m) where
  target := atArity p n
  line := opLine
  start := by
    have h : (edgeMap).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = m.vertex := by
      erw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
        ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
        Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [atArity_ι, ι₀, comp_lift_assoc, lift_snd_assoc, const_comp, h, lift_fst]
  finish := by
    have h : (edgeMap).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = n.vertex := by
      erw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
        ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
        Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [atArity_ι, ι₁, comp_lift_assoc, lift_snd_assoc, const_comp, h, lift_fst]
  over := by rw [Category.assoc, evaluate_over, lift_fst]

private theorem edge_line {D Y Z : SSet.{1}} (g : D ⊗ Z ⟶ Y) (z : Z _⦋0⦌)
    {v w : D _⦋0⦌} (e : Edge v w) :
    (e.map (lift (𝟙 _) (SSet.const z) ≫ g)).edge =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
        lift (snd Z Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst Z Δ[1]) ≫ g) := by
  rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, Edge.map_edge,
    ← Category.comp_id (SSet.yonedaEquiv.symm e.edge), ← comp_const (SSet.yonedaEquiv.symm e.edge) z,
    ← comp_lift, Category.assoc, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

private theorem along_cart (hu : FinPointed.inert u) : (along p u).Cart := by
  intro x
  have h := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mp x.property (nerve.edgeMk u) hu
  refine h.of_edge_eq ?_
  rw [← show (inertSections p).ι.app _ x = x.val from rfl, ihomOver.obj₀Equiv_app_coe]
  exact edge_line (evaluate p) x (nerve.edgeMk u)

/-- Factor the section at a pointed map through the chosen tensor transport.
The witnessing triangle is a family over all algebras. Its third side is an
equivalence for an inert map. No limit preservation of the tensor is used. -/
theorem operation_exists [InnerFibration p] (T : CoCartesianTransport p (nerve.edgeMk u)) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (atArity p m ≫ T.functor))
      ((ihomObj₀Equiv _ _).symm (atArity p n)),
      (FinPointed.inert u → α.IsEquivalence) ∧
      ∃ l : A ⊗ Δ[2] ⟶ X, A ◁ stdSimplex.δ 2 ≫ l = atArity p m ▷ Δ[1] ≫ T.homotopy ∧
        A ◁ stdSimplex.δ 1 ≫ l = opLine ∧
        l ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm ((B).σ 1 (nerve.edgeMk u).edge) ∧
        ((ihom A).map (fiber p n.vertex).ι).app _ α.edge =
          SSet.yonedaEquiv (curry (A ◁ stdSimplex.δ 0 ≫ l)) := by
  obtain ⟨α, hα, h⟩ := factor (push (atArity p m) T) (along p u) (push_cart _ _)
  exact ⟨α, fun hu ↦ hα (along_cart p u hu), h⟩

/-- The natural transformation in the target fibre induced by a pointed map.
Taking the active maps out of arities zero and two gives unit and product. -/
def operation [InnerFibration p] (T : CoCartesianTransport p (nerve.edgeMk u)) :
    Edge ((ihomObj₀Equiv _ _).symm (atArity p m ≫ T.functor))
      ((ihomObj₀Equiv _ _).symm (atArity p n)) :=
  (operation_exists p u T).choose

/-- The defining triangle of the operation, for every pointed map, as a single
coherent family parametrized by the simplicial set of algebras. -/
theorem operation_triangle [InnerFibration p] (T : CoCartesianTransport p (nerve.edgeMk u)) :
    ∃ l : A ⊗ Δ[2] ⟶ X, A ◁ stdSimplex.δ 2 ≫ l = atArity p m ▷ Δ[1] ≫ T.homotopy ∧
      A ◁ stdSimplex.δ 1 ≫ l = opLine ∧
      l ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm ((B).σ 1 (nerve.edgeMk u).edge) ∧
      ((ihom A).map (fiber p n.vertex).ι).app _ (operation p u T).edge =
        SSet.yonedaEquiv (curry (A ◁ stdSimplex.δ 0 ≫ l)) :=
  (operation_exists p u T).choose_spec.2

theorem operation_inert [InnerFibration p] (T : CoCartesianTransport p (nerve.edgeMk u))
    (hu : FinPointed.inert u) : (operation p u T).IsEquivalence :=
  (operation_exists p u T).choose_spec.1 hu

end Evaluation

section Detection

-- As in DerivedCAlgEndpoint, use the strict fibre of the internal hom
-- to reflect inverses between sections.
private theorem sections_reflect {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})
    [InnerFibration p] {x y : (inertSections p : SSet) _⦋0⦌} (e : Edge x y)
    (he : ((e.map (inertSections p).ι).map (coherentSections p).ι).IsEquivalence) :
    e.IsEquivalence := by
  apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ e).mp
  suffices ∀ {x y : (coherentSections p : SSet) _⦋0⦌} (a : Edge x y),
      (a.map (coherentSections p).ι).IsEquivalence → a.IsEquivalence from this _ he
  have h : coherentSections p = fiber ((ihom (nerve FinPointed.{1})).map p)
      ((ihomObj₀Equiv _ _).symm (𝟙 _)) := by
    ext n z
    have hi : Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ coherentSections p ↔
        Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ fiber ((ihom (nerve FinPointed.{1})).map p)
          ((ihomObj₀Equiv _ _).symm (𝟙 _)) := by
      rw [range_le_ihomOver_iff, range_le_fiber_iff, const_ihomObj₀Equiv_symm,
        eq_curry_iff, uncurry_natural_right]
    rwa [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff,
      Subcomplex.ofSimplex_le_iff] at hi
  rw [h]
  exact fun _ _ a ha ↦ fibre_reflects a ha

/-- Paper: HinichRect §4.2, p. 26, (49). The forgetful functor detects
equivalences. In particular, no assumptions on the active operations of
the morphism are needed beyond it being a morphism of sections. -/
theorem singleton_detects {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})
    [SSet.SymmetricMonoidal p] {x y : (inertSections p : SSet) _⦋0⦌} (e : Edge x y) :
    (e.map (atArity p (FinPointed.mk 1))).IsEquivalence ↔ e.IsEquivalence := by
  refine ⟨fun he ↦ ?_, fun h ↦ h.map _⟩
  have := quasicategory_of_innerFibration p
  apply sections_reflect p
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun z ↦ ?_
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective z
  suffices (e.map (atArity p n)).IsEquivalence by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (this.map (fiber p n.vertex).ι)
    change (atArity p n ≫ (fiber p n.vertex).ι).app _ e.edge = _
    rw [atArity_eval]
    rfl
  obtain ⟨T, ht⟩ := (isSegal_iff p).mp (SSet.SymmetricMonoidal.isSegal (p := p)) n
  apply (ht.isEquivalence_map_iff _).mp
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_π _).2 fun i ↦ ?_
  have h := operation_inert p (FinPointed.ρ i) (T i)
    ((FinPointed.inert_iff _).mpr (FinPointed.isInert_ρ i))
  have hh := (h.isIso_homotopyCategoryHomMk_map_iff e.edge).mpr
    (Edge.IsEquivalence.isIso_homotopyCategoryHomMk
      ((Edge.isEquivalence_iff_of_edge_eq (e := e.map _)
        (e' := (Edge.mk' e.edge).map (atArity p (FinPointed.mk 1))) rfl).mp he))
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr hh)
  change (atArity p n ≫ (T i).functor).app _ e.edge =
    (atArity p n ≫ CoCartesianTransport.piFunctor T ≫ Limits.Pi.π _ i).app _ e.edge
  erw [CoCartesianTransport.piFunctor_π T i]

end Detection

end Masullo.Complete.EInfinity.CAlgEndpoint
