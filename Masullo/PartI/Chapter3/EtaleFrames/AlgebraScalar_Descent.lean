module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_KFlat
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization
import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Vertical
import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Left

/-!
# Scalar extension over the nerve of pointed arities

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Descend the operator map at vertical quasi-isomorphisms. The comparison is a
vertical natural equivalence so it also applies to families of sections.
The relative descent argument adapts `DerivedCAlgCategoricalFibration`
to a target functor that need only invert the marked edges.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet SSet.HomotopyCategory
open MonoidalClosed CartesianMonoidalCategory OperatorDescent
open scoped Simplicial

section Descent

open OperatorDescent.Rigid

variable {K X : SSet.{1}}
local notation "Base" => nerve (FinPointed : Type 1)

private theorem lift_family (p : X ⟶ Base) [CategoricalFibration p]
    (x : ((ihom K).obj X) _⦋0⦌) {y : ((ihom K).obj Base) _⦋0⦌}
    (e : Edge (((ihom K).map p).app _ x) y) (he : e.IsEquivalence) :
    ∃ z : ((ihom K).obj X) _⦋0⦌, ∃ d : Edge x z, d.IsEquivalence ∧
      ((ihom K).map p).app _ d.edge = e.edge := by
  have := quasicategory_of_innerFibration p
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv K X).symm.surjective x
  have h (v : K _⦋0⦌) := CategoricalFibration.exists_isEquivalence_lift (p := p) (F.app _ v)
    ((e.map (evalAt v Base)).ofEq (by
      rw [← NatTrans.comp_app_apply, post_eval, NatTrans.comp_app_apply,
        evalAt_app_ihomObj₀Equiv_symm]) rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _))
  choose t a ha hp using h
  obtain ⟨z, d, hd, hv⟩ := extend_components F t a ha
  refine ⟨z, d, hd, (eval_ext e (d.map ((ihom K).map p)) he ?_).symm⟩
  intro v
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, post_eval,
    NatTrans.comp_app_apply]
  exact (hp v).symm.trans (congrArg (p.app _) (hv v).symm)

private theorem ho_edge_lift {A B : SSet.{1}} [Quasicategory A] [Quasicategory B]
    (p : A ⟶ B) (hp : (mapHomotopyCategory p).FullyFaithful) {x y : A _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) (he : e.IsEquivalence) :
    ∃ d : Edge x y, d.IsEquivalence ∧ homMk (d.map p) = homMk e := by
  have hi := he.isIso_homotopyCategoryHomMk
  let i := hp.preimageIso (X := .mk x) (Y := .mk y) (@asIso _ _ _ _ (homMk e) hi)
  obtain ⟨d, hd⟩ := homMk_surjective i.hom
  refine ⟨d, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [hd]; infer_instance), ?_⟩
  rw [← mapHomotopyCategory_map_homMk, hd]
  exact hp.map_preimage (X := .mk x) (Y := .mk y) (homMk e)

private theorem relative_descent {Y : SSet.{1}} [Quasicategory Y]
    {W : Set (K _⦋1⦌)} {L : K ⟶ X} (hl : SSet.IsLocalization L W)
    (p : X ⟶ Base) (q : Y ⟶ Base) [CategoricalFibration q]
    (a : K ⟶ Y) (ha : ∀ w ∈ W, ((Edge.mk' w).map a).IsEquivalence)
    (h : a ≫ q = L ≫ p) :
    ∃ g : X ⟶ Y, g ≫ q = p ∧ ∃ e : Edge ((ihomObj₀Equiv _ _).symm (L ≫ g))
      ((ihomObj₀Equiv _ _).symm a), e.IsEquivalence ∧
        ((ihom K).map q).app _ e.edge = (Edge.id ((ihomObj₀Equiv _ _).symm (a ≫ q))).edge := by
  obtain ⟨f, e, he⟩ := hl.exists_factorization_up_to_equivalence a ha
  let r := (MonoidalClosed.pre L).app Base
  let t := (ihom X).map q
  have hs : ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm (L ≫ f)) =
      r.app _ (t.app _ ((ihomObj₀Equiv _ _).symm f)) := by
    simp only [r, t, post_vertex, pre_app_app_ihomObj₀Equiv_symm, Category.assoc]
  have ht : ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm a) =
      r.app _ ((ihomObj₀Equiv _ _).symm p) := by
    rw [post_vertex, h, pre_app_app_ihomObj₀Equiv_symm]
  obtain ⟨b, hb, hbe⟩ := ho_edge_lift r (hl.fullyFaithfulMapHomotopyCategoryPreApp Base)
    ((e.map ((ihom K).map q)).ofEq hs ht) ((Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _))
  obtain ⟨z, d, hd, hdq⟩ := lift_family q _ b hb
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
  have hg := edge_tgt _ d b hdq
  rw [post_vertex] at hg
  refine ⟨g, (ihomObj₀Equiv _ _).symm.injective hg, ?_⟩
  let c := (d.map ((MonoidalClosed.pre L).app Y)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm L f) (pre_app_app_ihomObj₀Equiv_symm L g)
  have hc : c.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).mpr (hd.map _)
  have hq : ((ihom K).map q).app _ c.edge = ((ihom K).map q).app _ e.edge := by
    change ((MonoidalClosed.pre L).app Y ≫ (ihom K).map q).app _ d.edge = _
    rw [pre_comm_ihom_map, NatTrans.comp_app_apply, hdq]
    exact congrArg Edge.edge (homMk_injective hbe)
  rw [← post_vertex q a]
  exact vertical_between _ c e hc he hq


end Descent

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)

/-- The map before deriving, with the target already localized. -/
@[expose] def input : nerve (KFlatOp R) ⟶ derivedOp S :=
  nerveMap (operators (flat φ)) ≫ localizeOp S

theorem input_over : input φ ≫ derivedArity S = localizeOp R ≫ derivedArity R := by
  rw [input, Category.assoc, localizeOp_over, localizeOp_over]
  rfl

theorem input_inverts (w : (nerve (KFlatOp R)) _⦋1⦌) (hw : w ∈ operatorMarking R) :
    ((Edge.mk' w).map (input φ)).IsEquivalence := by
  obtain ⟨m, X, Y, f, hf, rfl⟩ := hw
  let a : (fun i => (flat φ).obj (X i)) ⟶ (fun i => (flat φ).obj (Y i)) :=
    fun i => (flat φ).map (f i)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (OperatorTuples.tuple_equiv S
    (m := m) (X := fun i => (flat φ).obj (X i)) (Y := fun i => (flat φ).obj (Y i)) a
    (fun i => flat_quasiIso φ (f i) (hf i)))
  erw [Edge.map_edge, Edge.mk'_edge, input, NatTrans.comp_app_apply, nerve.edgeMk_edge,
    nerveMap_app_mk₁, Edge.map_edge, nerve.edgeMk_edge]
  exact congrArg (fun g => (localizeOp S).app (.op ⦋1⦌) (ComposableArrows.mk₁ g))
    (applyOp_family (flat φ) f)

/-- A scalar extension of operators with the comparison on every simplex. -/
structure Descent where
  map : derivedOp R ⟶ derivedOp S
  over : map ≫ derivedArity S = derivedArity R
  comparison : Edge ((ihomObj₀Equiv _ _).symm (localizeOp R ≫ map))
    ((ihomObj₀Equiv _ _).symm (input φ))
  equiv : comparison.IsEquivalence
  vertical : ((ihom _).map (derivedArity S)).app _ comparison.edge =
    (Edge.id ((ihomObj₀Equiv _ _).symm (input φ ≫ derivedArity S))).edge

theorem exists_descent : Nonempty (Descent φ) := by
  obtain ⟨g, hg, e, he, hv⟩ := relative_descent (localizeOp_isLocalization R)
    (derivedArity R) (derivedArity S) (input φ) (input_inverts φ) (input_over φ)
  exact ⟨⟨g, hg, e, he, hv⟩⟩

/-- A uniform choice of relative descent for a ring map. -/
@[expose] def descent : Descent φ := (exists_descent φ).some


private theorem input_push (X : KFlatOp R) (m : FinPointed.{1}) (u : X.base ⟶ m) :
    ((nerve.edgeMk (X.toPushforward u)).map (input φ)).IsCoCartesian (derivedArity S) := by
  let f := X.toPushforward u
  refine (OperatorTuples.push_flat S (applyOp (flat φ) f) (fun j => ?_)).of_edge_eq ?_
  · change QuasiIso (((tensor (flat φ) X.obj (u.fiber j)).hom ≫ (flat φ).map (f.app j)).hom)
    rw [show f.app j = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact quasiIso_of_isIso ((flatCochains S).ι.map (tensor (flat φ) X.obj (u.fiber j)).hom)
  · exact congrArg (fun a => (localizeOp S).app (.op ⦋1⦌) a)
      (nerveMap_app_mk₁ (operators (flat φ)) f).symm

open SectionLimit

section
variable {X Y B : SSet.{1}} [Quasicategory B] [Quasicategory Y] {p : X ⟶ B} {q : Y ⟶ B}
  [InnerFibration q] {x y z : X _⦋0⦌}

private theorem transport_push (H : X ⟶ Y) (e : Edge x y) (d : Edge x z)
    (he : e.IsCoCartesian p) (hd : d.IsCoCartesian p) (hb : p.app _ d.edge = p.app _ e.edge)
    (h : (e.map H).IsCoCartesian q) : (d.map H).IsCoCartesian q := by
  obtain ⟨g, c, hc⟩ := he.exists_compStruct d hb
  obtain ⟨a, b, hba⟩ := hd.exists_compStruct e hb.symm
  obtain ⟨v, _⟩ := he.exists_compStruct_id c b hc (hba.trans (congrArg _ hb))
  obtain ⟨w, _⟩ := hd.exists_compStruct_id b c hba (hc.trans (congrArg _ hb.symm))
  have hg : g.IsEquivalence := Edge.InvStruct.isEquivalence ⟨a, v, w⟩
  exact isCoCartesian_of_compStruct (c.map H) h (isCoCartesian_of_isEquivalence q _ (hg.map H))

end

variable {φ}

/-- All coCartesian operators are preserved. The pushforward over a general
pointed map includes each of its possibly empty tensor fibres. -/
theorem Descent.preserves (T : Descent φ) {x y : (derivedOp R) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (derivedArity R)) : (e.map T.map).IsCoCartesian (derivedArity S) := by
  obtain ⟨z, rfl⟩ := localizeOp_surjective R x
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨n, hn⟩ := nerveEquiv.symm.surjective ((derivedArity R).app _ y)
  have hx : (derivedArity R).app (.op ⦋0⦌) ((localizeOp R).app (.op ⦋0⦌) (nerveEquiv.symm X)) =
      nerveEquiv.symm ((arity R).obj X) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (localizeOp_over R) (.op ⦋0⦌))
      (nerveEquiv.symm X)).trans (nerveMap_app_nerveEquiv_symm (arity R) X)
  obtain ⟨u, hu⟩ := nerve.edgeMk_surjective ((e.map (derivedArity R)).ofEq hx hn.symm)
  let a := nerve.edgeMk (X.toPushforward u)
  apply transport_push T.map (a.map (localizeOp R)) e
    ((TotalLoc.endpoint R).1.tensor X n u) he
  · change _ = (localizeOp R ≫ derivedArity R).app (.op ⦋1⦌) (nerve.edgeMk (X.toPushforward u)).edge
    rw [localizeOp_over, nerve.edgeMk_edge, nerveMap_app_mk₁]
    exact (congrArg Edge.edge hu).symm
  · obtain ⟨b, hb⟩ := nonempty_iso_mk_iff.mp
      ⟨(nonempty_iso_mk_iff.mpr ⟨T.comparison, T.equiv⟩).some.symm⟩
    exact cocart_transfer (derivedArity S) hb a (input_push φ X n u)

end Masullo.Complete.EInfinity.AlgebraScalar
