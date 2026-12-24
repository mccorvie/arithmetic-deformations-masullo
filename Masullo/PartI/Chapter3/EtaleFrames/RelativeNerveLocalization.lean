module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Total

/-!
# A coCartesian model for the fibrewise localization of K-flat operators

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46, (I.1.6.4.2).
The input for the derived commutative-algebra comparison is the category
of operators of K-flat cochains.

Paper: HinichDK, Proposition 2.1.4 and §§2.2.4–2.2.5, pp. 16–17, 20.
`totalMap` is over arities, preserves the specified tensor lifts and is a
localization on each strict fibre. `Mapping.map_isLocalization` gives
the localization on the mapping simplex of every chain. The global
comparison with `derivedOp` is essentially surjective. Its categorical
equivalence is the remaining condition in `totalMap_isLocalization_iff`.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet TauCeti
open scoped Simplicial

variable (R : Type) [CommRing R]

section Chains

open CategoryTheory.Limits
variable {B : Type*} [SmallCategory B]

/-- The comparison to the actual base change of the relative nerve. -/
def onChain (F : B ⥤ SSet) {n : ℕ} (b : (nerve B) _⦋n⦌) :
    mappingSimplex F b ⟶ pullback (relNerveProj F) (SSet.yonedaEquiv.symm b) :=
  pullback.lift (mappingComparison F b) (mappingProj F b) (mappingComparison_over F b)

@[simp] theorem onChain_fst (F : B ⥤ SSet) {n : ℕ} (b : (nerve B) _⦋n⦌) :
    onChain F b ≫ pullback.fst _ _ = mappingComparison F b :=
  pullback.lift_fst _ _ _

@[simp] theorem onChain_snd (F : B ⥤ SSet) {n : ℕ} (b : (nerve B) _⦋n⦌) :
    onChain F b ≫ pullback.snd _ _ = mappingProj F b :=
  pullback.lift_snd _ _ _

/-- Naturality over a chain, with base change taken in simplicial sets. -/
theorem onChain_naturality {F G : B ⥤ SSet} (q : F ⟶ G) {n : ℕ} (b : (nerve B) _⦋n⦌) :
    Mapping.map b q ≫ onChain G b = onChain F b ≫
      pullback.map _ _ _ _ (relMap q) (𝟙 _) (𝟙 _)
        (by rw [relMap_over, Category.comp_id]) (by simp) := by
  apply pullback.hom_ext
  · simp [onChain, Mapping.map_comparison]
  · simp [onChain]
    rfl

end Chains

section BaseChange

open Opposite CategoryTheory.Limits

universe u

variable {B : Type u} [Category.{u} B] (F : B ⥤ SSet.{u}) {m n : ℕ}
  (b : (nerve B) _⦋n⦌) (α : ⦋m⦌ ⟶ ⦋n⦌)

namespace Mapping

/-- The map of mapping simplices associated to a map of indexing chains. -/
@[expose] def reindex : mappingSimplex F ((nerve B).map α.op b) ⟶ mappingSimplex F b where
  app k := ↾fun x ↦ ⟨(SSet.stdSimplex.map α).app k x.1, x.2⟩
  naturality _ _ _ := rfl

theorem reindex_comparison :
    reindex F b α ≫ mappingComparison F b =
      mappingComparison F ((nerve B).map α.op b) := rfl

theorem reindex_map {G : B ⥤ SSet.{u}} (q : F ⟶ G) :
    reindex F b α ≫ map b q = map ((nerve B).map α.op b) q ≫ reindex G b α := rfl

/-- Restricting a chain realizes the strict base change, including for degeneracies. -/
theorem reindex_isPullback :
    IsPullback (reindex F b α) (mappingProj F ((nerve B).map α.op b))
      (mappingProj F b) (SSet.stdSimplex.map α) where
  w := rfl
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun k ↦ by
    refine (isLimitMapConePullbackConeEquiv _ _).invFun (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨d,y⟩ ⟨h,ha⟩
      change a = d at ha
      subst d
      exact Sigma.ext rfl (Sigma.mk.inj h).2
    · rintro ⟨a,x⟩ d h
      change a = (SSet.stdSimplex.map α).app k d at h
      subst a
      exact ⟨⟨d,x⟩,rfl,rfl⟩)⟩

end Mapping

private theorem top_injective {k : SimplexCategory} (c : (nerve B).obj (op k))
    (h : ∀ {i j} (e : i ≤ j), Mono (push F c e)) :
    Function.Injective (fun z : Family F c ↦ z.val (𝟙 k)) := by
  intro x y e
  apply Family.ext
  funext l β
  have := h (tip_le (𝟙 k) β)
  have he := (x.compat (𝟙 k) β).symm.trans
    ((congrArg ((F.obj (c.obj (tip (𝟙 k)))).map β.op) e).trans (y.compat (𝟙 k) β))
  have eq := (mono_iff_injective ((push F c (tip_le (𝟙 k) β)).app (op l))).1 inferInstance he
  have H : ∀ γ : l ⟶ k, γ = β → x.val γ = y.val γ → x.val β = y.val β := by
    rintro _ rfl heq
    exact heq
  exact H _ (Category.comp_id β) eq

private theorem fromFirst_bijective {k : SimplexCategory} (c : (nerve B).obj (op k))
    (h : ∀ {i j} (e : i ≤ j), IsIso (push F c e)) :
    Function.Bijective (fromFirst (D := F) c) := by
  have := h (Fin.zero_le (Fin.last k.len))
  have hb := (isIso_iff_bijective ((push F c (Fin.zero_le (Fin.last k.len))).app (op k))).1
    inferInstance
  constructor
  · intro x y e
    exact hb.1 ((fromFirst_top c x).symm.trans (e ▸ fromFirst_top c y))
  · intro y
    obtain ⟨x,hx⟩ := hb.2 (y.val (𝟙 k))
    exact ⟨x, top_injective F c (fun {_ _} e ↦ by have := h e; infer_instance)
      ((fromFirst_top c x).trans hx)⟩

/-- When each transition acts by an isomorphism, the top simplex
determines the compatible family and can be pulled back to the first vertex. -/
theorem mappingComparison_isPullback
    (h : ∀ {i j} (e : i ≤ j), IsIso (push F b e)) :
    IsPullback (mappingComparison F b) (mappingProj F b) (relNerveProj F)
      (SSet.yonedaEquiv.symm b) where
  w := mappingComparison_over F b
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun k ↦ by
    refine (isLimitMapConePullbackConeEquiv _ _).invFun (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    have hf (a : (Δ[n] : SSet.{u}).obj k) := fromFirst_bijective F
      ((nerve B).map (stdSimplex.objEquiv a).op b)
      (fun {_ _} e ↦ h ((stdSimplex.objEquiv a).toOrderHom.monotone e))
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨d,y⟩ ⟨he,ha⟩
      change a = d at ha
      subst d
      exact Sigma.ext rfl (heq_of_eq ((hf a).1 (eq_of_heq (Sigma.mk.inj he).2)))
    · rintro ⟨c,x⟩ d he
      change c = (nerve B).map (stdSimplex.objEquiv d).op b at he
      subst c
      obtain ⟨y,hy⟩ := (hf d).2 x
      exact ⟨⟨d,y⟩,congrArg (Sigma.mk _) hy,rfl⟩)⟩

/-- Over chains whose transitions act by isomorphisms, the comparison
to the base change is itself an isomorphism. -/
theorem onChain_isIso (h : ∀ {i j} (e : i ≤ j), IsIso (push F b e)) :
    IsIso (onChain F b) := by
  let pb := mappingComparison_isPullback F b h
  have e : onChain F b = pb.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [onChain_fst, pb.isoPullback_hom_fst]
    · rw [onChain_snd, pb.isoPullback_hom_snd]
  rw [e]
  infer_instance

/-- In particular, the mapping simplex comparison is exact on every vertex. -/
theorem onChain_vertex_isIso (x : B) :
    IsIso (onChain F (ComposableArrows.mk₀ x)) := by
  apply onChain_isIso
  intro i j e
  obtain rfl : j = i := @Subsingleton.elim (Fin 1) _ j i
  erw [push_self]
  infer_instance

end BaseChange

/-- CoCartesian lifts of equivalences supply the lifts needed for a categorical
fibration over the arity category. -/
theorem totalCategoricalFibration : CategoricalFibration (relNerveProj (D R)) where
  exists_isEquivalence_lift x _ e he := by
    let p := relNerveProj (D R)
    obtain ⟨z,f,hf,h⟩ :=
      CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x) e
    have h' : (f.map p).IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := f.map p) (e' := e) h).2 he
    let q := stdSimplex.isTerminalObj₀.from (nerve FinPointed.{1})
    exact ⟨z,f,(Edge.isEquivalence_iff_isCoCartesian f (p ≫ q) stdSimplex.isTerminalObj₀).2
      (hf.comp ((Edge.isEquivalence_iff_isCoCartesian _ q stdSimplex.isTerminalObj₀).1 h')),h⟩

/-- Hinich's mapping-simplex localization for the split operators, at all chain lengths. -/
theorem operatorChain_isLocalization {n : ℕ} (b : (nerve FinPointed.{1}) _⦋n⦌) :
    IsLocalization (Mapping.map b (localizeFibres R))
      (Mapping.verticalMarking (splitFibres R) b) :=
  Mapping.map_isLocalization (splitFibres R) b

private theorem localization_essSurj {A B : SSet.{1}} [Quasicategory B]
    {f : A ⟶ B} {W : Set (A _⦋1⦌)} (h : IsLocalization f W) :
    (mapHomotopyCategory f).EssSurj := by
  have h' := h.isLocalization_mapHomotopyCategory
  exact @CategoryTheory.Localization.essSurj _ _ _ _ _ _ h'

/-- Every vertex is equivalent, within its arity, to an original tuple. -/
theorem totalMap_essSurj : (mapHomotopyCategory (totalMap R)).EssSurj := by
  apply (essSurj_mapHomotopyCategory_iff _).2
  intro y
  let p := relNerveProj (D R)
  obtain ⟨n,hn⟩ := nerveEquiv.symm.surjective (p.app _ y)
  let z := fiber.basePoint p hn.symm
  have : Quasicategory (fiber p n.vertex : SSet) :=
    quasicategory_of_iso (relNerveFibreIso (D R) n).symm
  obtain ⟨x,e,he⟩ := (essSurj_mapHomotopyCategory_iff (totalOnTuples R n)).1
    (localization_essSurj (totalOnTuples_isLocalization R n)) z
  let a := ((CategoryOfOperators.nerveFiberIso (flatCochains R).FullSubcategory n).hom.app _ x).val
  have hs : (fiber p n.vertex).ι.app _ ((totalOnTuples R n).app _ x) = (totalMap R).app _ a := by
    change (totalOnTuples R n ≫ (fiber p n.vertex).ι).app _ x = _
    unfold totalOnTuples p
    erw [Category.assoc, fiber.map_ι]
    rfl
  exact ⟨a, (e.map (fiber p n.vertex).ι).ofEq hs (fiber.ι_app_basePoint p hn.symm),
    (Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _)⟩

/-- The factorization through the existing total localization. -/
theorem exists_comparison :
    ∃ g : derivedOp R ⟶ relNerve (D R),
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (localizeOp R ≫ g))
        ((ihomObj₀Equiv _ _).symm (totalMap R)), e.IsEquivalence :=
  (localizeOp_isLocalization R).exists_factorization_up_to_equivalence _ (totalMap_inverts R)

/-- A fixed comparison from the localized operator category. -/
def comparison : derivedOp R ⟶ relNerve (D R) := (exists_comparison R).choose

theorem comparison_triangle :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm (localizeOp R ≫ comparison R))
      ((ihomObj₀Equiv _ _).symm (totalMap R)), e.IsEquivalence :=
  (exists_comparison R).choose_spec

/-- Essential surjectivity of the comparison already follows from the strict fibres. -/
theorem comparison_essSurj : (mapHomotopyCategory (comparison R)).EssSurj := by
  apply (essSurj_mapHomotopyCategory_iff _).2
  intro y
  obtain ⟨x,d,hd⟩ := (essSurj_mapHomotopyCategory_iff _).1 (totalMap_essSurj R) y
  obtain ⟨e,he⟩ := comparison_triangle R
  have h := he.map (evalAt x _)
  have a := SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨_,h⟩
  rw [evalAt_app_ihomObj₀Equiv_symm, evalAt_app_ihomObj₀Equiv_symm] at a
  have c := SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨d,hd⟩
  exact ⟨(localizeOp R).app _ x, SSet.HomotopyCategory.nonempty_iso_mk_iff.mp
    ⟨a.some ≪≫ c.some⟩⟩

/-- The comparison commutes with arity up to equivalence of functors. -/
theorem comparison_over :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm (comparison R ≫ relNerveProj (D R)))
      ((ihomObj₀Equiv _ _).symm (derivedArity R)), e.IsEquivalence := by
  apply SSet.HomotopyCategory.nonempty_iso_mk_iff.mp
  apply ((localizeOp_isLocalization R).nonempty_iso_comp_iff _ _).mp
  obtain ⟨e,he⟩ := comparison_triangle R
  let p := relNerveProj (D R)
  have h (f : nerve (KFlatOp R) ⟶ relNerve (D R)) :
      ((ihom _).map p).app _ ((ihomObj₀Equiv _ _).symm f) =
        (ihomObj₀Equiv _ _).symm (f ≫ p) := (Equiv.eq_symm_apply _).2 (by simp)
  have i := (mapHomotopyCategory ((ihom _).map p)).mapIso
    (SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e,he⟩).some
  simp only [mapHomotopyCategory_obj_mk, h, p, totalMap_over, Category.assoc] at i
  rw [localizeOp_over]
  exact ⟨i⟩

/-- The global localization reduces exactly to categorical equivalence of the comparison. -/
theorem totalMap_isLocalization_iff :
    IsLocalization (totalMap R) (operatorMarking R) ↔
      QCat.IsCategoricalEquivalence (X := ⟨derivedOp R, inferInstance⟩)
        (Y := ⟨relNerve (D R), inferInstance⟩) (ObjectProperty.homMk (comparison R)) := by
  obtain ⟨e,he⟩ := comparison_triangle R
  have h := localizeOp_isLocalization R
  exact ⟨fun ht ↦ h.isCategoricalEquivalence_of_isEquivalence ht _ e he,
    fun hg ↦ ((IsLocalization.comp_iff hg).mpr h).of_isEquivalence e he⟩

end Masullo.Complete.EInfinity.RelativeNerve
