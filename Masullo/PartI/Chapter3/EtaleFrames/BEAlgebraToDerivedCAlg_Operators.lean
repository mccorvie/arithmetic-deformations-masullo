module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Folds

/-!
# Actions on the fibres of individual pointed maps

Paper: Complete I.1.6.4.3, p. 46 and HinichRect §4.2, p. 26.
After transport, replace the output tuple of tensors once more, to
represent a map into the tuple of replacements of the algebra. This
works even when the algebra is unbounded and its terms are not flat.
It constructs the operations separately, naturally in the algebra.
It does not assert compatibility on strings of pointed maps.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory MonoidalCategory MonoidalClosed SSet SSet.HomotopyCategory TauCeti
open HomologicalComplex
open scoped Simplicial

section Operators

variable (R : CommRingCat.{0}) {m n : FinPointed.{1}} (u : m ⟶ n)
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => flatReplacement R
local notation "input" => tuple R m ⋙ tensorTransport R u

/-- A common resolution of the ordered tensors, before acting. -/
@[expose] def operatorInput : BEAlgebra R ⥤ (Fin n.len → Flat) where
  obj A j := (P).obj (((input).obj A) j).obj
  map f j := (P).map (((input).map f) j).hom
  map_id _A := by
    funext j
    rw [CategoryTheory.Functor.map_id]
    exact (P).map_id _
  map_comp f g := by
    funext j
    rw [Functor.map_comp]
    exact (P).map_comp _ _

/-- Left leg of the span of tuple diagrams. -/
@[expose] def operatorAugmentation : operatorInput R u ⟶ (input) where
  app A j := ObjectProperty.homMk ((flatAugmentation R).app (((input).obj A) j).obj)
  naturality _ _ f := funext fun j ↦
    ObjectProperty.hom_ext _ ((flatAugmentation R).naturality (((input).map f) j).hom)

/-- Right leg of the span. The empty pointed fibres give units. -/
@[expose] def operatorAction : operatorInput R u ⟶ tuple R n where
  app A j := (P).map (multiply A (u.fiber j))
  naturality A B f := by
    funext j
    have h := congrArg (P).map (multiply_natural f (u.fiber j))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

theorem operatorAction_fold (A : BEAlgebra R) :
    (operatorAction R (FinPointed.fold m)).app A 0 =
      (P).map ((foldChain R m).app A) := rfl

private theorem map_equivalence {F G : BEAlgebra R ⥤ (Fin n.len → Flat)} (a : F ⟶ G)
    (ha : ∀ A, tupleQuasiIso R n (a.app A)) :
    (mapTransformation (onTuples R n) a).IsEquivalence := by
  refine mapTransformation_equivalence _ _ fun A ↦ ?_
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk (a.app A)).edge).map (onTuples R n))
    (e' := (nerve.edgeMk (a.app A)).map (onTuples R n)) rfl).mp
      (onTuples_inverts R n _ ⟨_, _, _, ha A, rfl⟩)

theorem operatorAugmentation_equivalence :
    (mapTransformation (onTuples R n) (operatorAugmentation R u)).IsEquivalence :=
  map_equivalence R _ (fun _ _ ↦ flatAugmentation_quasiIso R _)

-- The singleton-fibre argument is the one used for strict sections in DerivedCAlgEndpoint.
private theorem singleton_fiber (hu : FinPointed.inert u) (j : Fin n.len) :
    ∃ i, u.fiber j = [i] := by
  have h := (FinPointed.inert_iff u).mp hu
  obtain ⟨k,hk,_⟩ := h.existsUnique j.succ_ne_zero
  obtain ⟨i,rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero
    (g := u) (x := k) (hk ▸ j.succ_ne_zero)
  refine ⟨i, List.perm_singleton.mp ((List.perm_ext_iff_of_nodup
    (u.nodup_fiber j) (List.nodup_singleton i)).mpr fun t ↦ ?_)⟩
  rw [FinPointed.Hom.mem_fiber, List.mem_singleton]
  exact ⟨fun ht ↦ h.eq_of_toFun_succ_eq ht hk, fun he ↦ he.symm ▸ hk⟩

theorem operatorAction_inert (hu : FinPointed.inert u) :
    (mapTransformation (onTuples R n) (operatorAction R u)).IsEquivalence := by
  apply map_equivalence
  intro A j
  apply flatReplacement_quasiIso
  obtain ⟨i,hi⟩ := singleton_fiber u hu j
  suffices ∀ l : List (Fin m.len), l = [i] → QuasiIso (multiply A l) from this _ hi
  rintro _ rfl
  rw [multiply_single]
  have := flatAugmentation_quasiIso R A.X
  exact quasiIso_comp _ _

local notation "tuples" k:max => nerveMap (tuple R k) ≫ onTuples R k

/-- The transported inputs are equivalent to the common resolution.
All comparisons take place in the functor quasicategory. -/
theorem operatorInput_transport (h : PreservesOperators R) :
    ∃ T : CoCartesianTransport (derivedArity R) (nerve.edgeMk u),
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm ((tuples m) ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (nerveMap (operatorInput R u) ≫ onTuples R n)),
        e.IsEquivalence := by
  obtain ⟨T, e, he⟩ := tensorTransport_comparison R h.tensor u
  have : IsIso (homMk e) := he.isIso_homotopyCategoryHomMk
  have i := (mapHomotopyCategory ((MonoidalClosed.pre (nerveMap (tuple R m))).app _)).mapIso
    (asIso (homMk e))
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  have j := (nonempty_iso_mk_iff.mpr ⟨_, operatorAugmentation_equivalence R u⟩).some
  refine ⟨T, ?_⟩
  rw [Category.assoc]
  have : Quasicategory (fiber (derivedArity R) (nerveEquiv.symm n) : SSet) :=
    inferInstanceAs (Quasicategory (fiber (derivedArity R) n.vertex : SSet))
  exact nonempty_iso_mk_iff.mp ⟨i ≪≫ j.symm⟩

/-- Every pointed map has an action on the derived tensor inputs, with a
specified factorization through the ordered products. For inert maps this
action is an equivalence of diagrams. -/
theorem beOperator (h : PreservesOperators R) :
    ∃ T : CoCartesianTransport (derivedArity R) (nerve.edgeMk u),
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm ((tuples m) ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (nerveMap (operatorInput R u) ≫ onTuples R n)),
      ∃ a : Edge ((ihomObj₀Equiv _ _).symm ((tuples m) ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (tuples n)),
        e.IsEquivalence ∧ homMk a = homMk e ≫
          homMk (mapTransformation (onTuples R n) (operatorAction R u)) ∧
        (FinPointed.inert u → a.IsEquivalence) := by
  obtain ⟨T,e,he⟩ := operatorInput_transport R u h
  let f := mapTransformation (onTuples R n) (operatorAction R u)
  have : Quasicategory (fiber (derivedArity R) (nerveEquiv.symm n) : SSet) :=
    inferInstanceAs (Quasicategory (fiber (derivedArity R) n.vertex : SSet))
  obtain ⟨a,ha⟩ := homMk_surjective (homMk e ≫ homMk f)
  refine ⟨T,e,a,he,ha,fun hu ↦ ?_⟩
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ha]
  exact IsIso.comp_isIso' he.isIso_homotopyCategoryHomMk
    (operatorAction_inert R u hu).isIso_homotopyCategoryHomMk

end Operators

end Masullo.Complete.EInfinity.CAlgEndpoint
