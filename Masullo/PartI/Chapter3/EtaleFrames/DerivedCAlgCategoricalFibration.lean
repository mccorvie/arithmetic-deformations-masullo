module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgCategoricalFibration_Marking
import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgCategoricalFibration_Imports

/-!
# Relative comparisons for the derived operator category

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46, (I.1.6.4.2).
The chosen localization is a categorical fibration over the nerve of finite
pointed sets. Strict fibres and coCartesian edges can be compared using a
vertical equivalence on the input. Strict equality on the input is treated
separately in `derivedOp_strict_comparison` and `localizeOp_mono_of_strict_comparisons`.

The diagram calculations adapt the comparisons in `DerivedCAlgEndpoint_Operators`
and arguments from Tau Ceti's `CategoricalFibration`, `CategoricalFibration.Core`
and `HoFunctorIhom` (The Tau Ceti contributors, 2026, Apache 2.0).
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet
open MonoidalClosed CartesianMonoidalCategory
open Masullo.ADII.Affine.DerivedPilot (marking)
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- Every base equivalence lifts from the prescribed localized vertex. -/
instance derivedArityCategorical : CategoricalFibration (derivedArity R) where
  exists_isEquivalence_lift x t e he := by
    obtain ⟨z, rfl⟩ := localizeOp_surjective R x
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective t
    have hx := (ConcreteCategory.congr_hom (NatTrans.congr_app (localizeOp_over R) (.op ⦋0⦌))
      (nerveEquiv.symm X)).trans (nerveMap_app_nerveEquiv_symm (arity R) X)
    obtain ⟨u, hu⟩ := nerve.edgeMk_surjective (e.ofEq hx rfl)
    have hi : IsIso u := (nerve.isEquivalence_edgeMk_iff u).mp
      (hu ▸ (Edge.isEquivalence_ofEq_iff _ _).mpr he)
    change CategoryOfOperators.{1} Flat at X
    change X.base ⟶ n at u
    have : IsIso u := hi
    refine ⟨_, (nerve.edgeMk (X.toPushforward u)).map (localizeOp R),
      ((nerve.isEquivalence_edgeMk_iff _).mpr
        (Functor.IsStronglyCocartesian.isIso_of_base_isIso (toFinPointed Flat) u
          (X.toPushforward u))).map _, ?_⟩
    change (localizeOp R ≫ derivedArity R).app (.op ⦋1⦌) (nerve.edgeMk (X.toPushforward u)).edge = _
    rw [localizeOp_over, nerve.edgeMk_edge, nerveMap_app_mk₁]
    exact congrArg Edge.edge hu

section Transports

variable {m n : FinPointed.{1}}

private def Joined {A B : SSet.{1}} (f g : A ⟶ B) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

private theorem joined_of_iso {C : Type 1} [Category.{0} C] {F G : C ⥤ C}
    (i : F ≅ G) : Joined (nerveMap F) (nerveMap G) := by
  let H := i.hom.nerveHomotopy
  let e : Edge ((ihomObj₀Equiv _ _).symm (nerveMap F))
      ((ihomObj₀Equiv _ _).symm (nerveMap G)) :=
    Edge.mk (SSet.yonedaEquiv (curry H.h))
      (SSet.yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          whiskerLeft_stdSimplex_δ_one, Category.assoc, H.h₀]))
      (SSet.yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          whiskerLeft_stdSimplex_δ_zero, Category.assoc, H.h₁]))
  refine SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr
    ⟨e, (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt e).mpr fun x ↦ ?_⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk (i.hom.app X)) ?_).mpr
    ((nerve.isEquivalence_edgeMk_iff _).mpr inferInstance)
  change (evalAt _ _).app _ (SSet.yonedaEquiv (curry H.h)) = _
  erw [← SSet.yonedaEquiv_comp, curry_evalAt, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id]
  exact NatTrans.nerveHomotopy_h_app_verticalEdge i.hom X

variable {A B : SSet.{1}} [Quasicategory A] [Quasicategory B]

private theorem Joined.post {A B C : SSet.{1}} {f g : A ⟶ B} (h : Joined f g) (k : B ⟶ C) :
    Joined (f ≫ k) (g ≫ k) := by
  have i := (mapHomotopyCategory ((ihom A).map k)).mapIso h.some
  have hv (l : A ⟶ B) : ((ihom A).map k).app _ ((ihomObj₀Equiv _ _).symm l) =
      (ihomObj₀Equiv _ _).symm (l ≫ k) :=
    (Equiv.eq_symm_apply _).2 (by simp)
  simp only [mapHomotopyCategory_obj_mk, hv] at i
  exact ⟨i⟩

private theorem transport_inverse (u : m ≅ n)
    {a : nerve (Fin m.len → Flat) ⟶ A} {b : nerve (Fin n.len → Flat) ⟶ B}
    (ha : SSet.IsLocalization a (marking (tupleQuasiIso R m))) {g : A ⟶ B} {k : B ⟶ A}
    (h : Joined (a ≫ g) (nerveMap (tensorTransport R u.hom) ≫ b))
    (h' : Joined (b ≫ k) (nerveMap (tensorTransport R u.inv) ≫ a)) :
    Joined (g ≫ k) (𝟙 A) := by
  apply (ha.nonempty_iso_comp_iff _ _).mp
  rw [← Category.assoc, Category.comp_id]
  refine ⟨(h.post k).some ≪≫ ?_⟩
  rw [Category.assoc]
  have i := (mapHomotopyCategory ((MonoidalClosed.pre
    (nerveMap (tensorTransport R u.hom))).app A)).mapIso h'.some
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  exact i ≪≫ ((joined_of_iso (tensorTransport_iso_unit R u).some.symm).post a).some

private theorem cat_inverse (f : A ⟶ B) (g : B ⟶ A)
    (h : Joined (f ≫ g) (𝟙 A)) (h' : Joined (g ≫ f) (𝟙 B)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  let F : (⟨A, inferInstance⟩ : QCat) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let G : (⟨B, inferInstance⟩ : QCat) ⟶ ⟨A, inferInstance⟩ := ObjectProperty.homMk g
  obtain ⟨a, ha⟩ := SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h
  obtain ⟨b, hb⟩ := SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h'
  have i := QCat.nonempty_iso_of_isEquivalence (f := F ≫ G) (g := 𝟙 _) (α := a) ha
  have j := QCat.nonempty_iso_of_isEquivalence (f := G ≫ F) (g := 𝟙 _) (α := b) hb
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit i.some.symm j.some, rfl⟩

/-- Paper: HinichDK, Definition 2.1.1 (4), p. 16. For arbitrary presentations
of the two localized fibres, the induced functor is an equivalence. -/
theorem tensorTransport_localized_equivalence (u : m ≅ n)
    (a : nerve (Fin m.len → Flat) ⟶ A) (b : nerve (Fin n.len → Flat) ⟶ B)
    (ha : SSet.IsLocalization a (marking (tupleQuasiIso R m)))
    (hb : SSet.IsLocalization b (marking (tupleQuasiIso R n))) :
    ∃ g : A ⟶ B, QCat.IsCategoricalEquivalence
      (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) (ObjectProperty.homMk g) ∧
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (a ≫ g))
        ((ihomObj₀Equiv _ _).symm (nerveMap (tensorTransport R u.hom) ≫ b)), e.IsEquivalence := by
  obtain ⟨g, hg⟩ := tensorTransport_descends R u.hom a b ha hb
  obtain ⟨k, hk⟩ := tensorTransport_descends R u.inv b a hb ha
  have i := SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr hg
  have j := SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr hk
  exact ⟨g, cat_inverse g k (transport_inverse R u ha i j)
    (transport_inverse R u.symm hb j i), hg⟩

end Transports

section Relative

open CategoryTheory.Limits

/-- A coCartesian fibration over a quasicategory lifts equivalences, by
composition of coCartesian edges with those over a point. -/
theorem categorical_of_coCartesian {X S : SSet.{1}} [Quasicategory S]
    (p : X ⟶ S) [CoCartesianFibration p] : CategoricalFibration p where
  exists_isEquivalence_lift x t e he := by
    have := quasicategory_of_innerFibration p
    obtain ⟨y, f, hf, h⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e
    have hi := (Edge.isEquivalence_iff_of_edge_eq h).mpr he
    exact ⟨y, f, (Edge.isEquivalence_iff_isCoCartesian f (p ≫ terminal.from S)
      terminalIsTerminal).mpr (hf.comp ((Edge.isEquivalence_iff_isCoCartesian (f.map p)
        (terminal.from S) terminalIsTerminal).mp hi)), h⟩

variable {C X Y S : SSet.{1}} [Quasicategory S] [Quasicategory Y]

/-- Relative localization by freely adjoining coherent inverses followed
by an inner anodyne extension. The comparison commutes on the nose both
over the base and under the input simplicial set. -/
theorem strict_attachment_comparison {W : Set (C _⦋1⦌)}
    (i : C.equivalenceAttachment W ⟶ X) (hi : innerAnodyneExtensions i)
    (p : X ⟶ S) [InnerFibration p] (q : Y ⟶ S) [CategoricalFibration q]
    (L : C ⟶ Y) (hL : SSet.IsLocalization L W)
    (h : L ≫ q = equivalenceAttachment.ι W ≫ i ≫ p) :
    ∃ g : X ⟶ Y, g ≫ q = p ∧ (equivalenceAttachment.ι W ≫ i) ≫ g = L ∧
      QCat.IsCategoricalEquivalence (X := ⟨X, quasicategory_of_innerFibration p⟩)
        (Y := ⟨Y, inferInstance⟩) (ObjectProperty.homMk g) := by
  have := quasicategory_of_innerFibration p
  obtain ⟨l, hl, hlq⟩ := equivalenceAttachment.exists_lift W q L (i ≫ p) h fun w ↦ by
    simpa only [Edge.map_edge, Edge.mk'_edge] using
      (Edge.isEquivalence_mk'_edge_iff _).mpr (hL.isEquivalence_map _ w.property)
  have := hi q (mem_innerFibrations q)
  have sq : CommSq l i q p := ⟨hlq⟩
  have hs : (equivalenceAttachment.ι W ≫ i) ≫ sq.lift = L := by
    rw [Category.assoc, sq.fac_left, hl]
  refine ⟨sq.lift, sq.fac_right, hs, ?_⟩
  have hf := (equivalenceAttachment.isLocalization_ι W).comp_innerAnodyneExtensions hi
  exact hf.isCategoricalEquivalence_of_isEquivalence hL sq.lift
    ((Edge.id _).ofEq (congrArg (ihomObj₀Equiv _ _).symm hs.symm) rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (Edge.isEquivalence_id _))

/-- A single presentation mapping to the chosen endpoint admits strict
comparisons with *every* other coCartesian model. Both legs of this span
are categorical equivalences over the base and commute strictly with the
localization maps. The intermediate presentation is independent of the
second model. -/
theorem derivedOp_strict_span :
    ∃ (D : SSet.{1}) (_ : Quasicategory D) (i : nerve (KFlatOp R) ⟶ D)
      (π : D ⟶ derivedOp R), Mono i ∧ InnerFibration π ∧
      SSet.IsLocalization i (operatorMarking R) ∧ i ≫ π = localizeOp R ∧
      QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩)
        (Y := ⟨derivedOp R, inferInstance⟩) (ObjectProperty.homMk π) ∧
      ∀ (Z : SSet.{1}) [Quasicategory Z] (q : Z ⟶ nerve FinPointed.{1}) [CoCartesianFibration q]
        (L : nerve (KFlatOp R) ⟶ Z), SSet.IsLocalization L (operatorMarking R) →
        L ≫ q = nerveMap.{1,1} (arity R) →
        ∃ g : D ⟶ Z, g ≫ q = π ≫ derivedArity R ∧ i ≫ g = L ∧
          QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩) (Y := ⟨Z, inferInstance⟩)
            (ObjectProperty.homMk g) := by
  let W := operatorMarking R
  have hl := localizeOp_isLocalization R
  obtain ⟨l, h⟩ := (equivalenceAttachment.exists_extension_iff W (localizeOp R)).mpr fun w ↦ by
    simpa only [Edge.map_edge, Edge.mk'_edge] using
      (Edge.isEquivalence_mk'_edge_iff _).mpr (hl.isEquivalence_map _ w.property)
  let f := MorphismProperty.factorizationData innerAnodyneExtensions innerFibrations l
  have : Mono f.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ f.hi)
  have hp : InnerFibration f.p := ⟨f.hp⟩
  have := quasicategory_of_innerFibration f.p
  have hi := (equivalenceAttachment.isLocalization_ι W).comp_innerAnodyneExtensions f.hi
  have e : (equivalenceAttachment.ι W ≫ f.i) ≫ f.p = localizeOp R := by
    rw [Category.assoc, f.fac, h]
  refine ⟨f.Z, inferInstance, _, f.p, inferInstance, hp, hi, e, ?_, ?_⟩
  · exact hi.isCategoricalEquivalence_of_isEquivalence hl f.p
      ((Edge.id _).ofEq (congrArg (ihomObj₀Equiv _ _).symm e.symm) rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).mpr (Edge.isEquivalence_id _))
  · intro Z _ q _ L hL hq
    have := categorical_of_coCartesian q
    have : InnerFibration (f.p ≫ derivedArity R) :=
      ⟨innerFibrations.comp_mem _ _ f.hp (mem_innerFibrations _)⟩
    apply strict_attachment_comparison f.i f.hi _ q L hL
    rw [← Category.assoc, ← Category.assoc, e, localizeOp_over, hq]

end Relative

section Rigidity

open SSet.HomotopyCategory
local notation "Base" => nerve (FinPointed : Type 1)

private theorem target_eq {C D : Type 1} [Category.{1} C] [Category.{1} D]
    {F G H : C ⥤ D} (a : F ⟶ G) (b : F ⟶ H) [IsIso a]
    (h : ∀ x, Arrow.mk (a.app x) = Arrow.mk (b.app x)) : G = H := by
  have he (x) := (Arrow.mk_eq_mk_iff _ _).mp (h x)
  let t (x) : G.obj x = H.obj x := (he x).choose_spec.choose
  have ha (x) : a.app x = b.app x ≫ eqToHom (t x).symm := by
    simpa only [eqToHom_refl, Category.id_comp] using (he x).choose_spec.choose_spec
  refine CategoryTheory.Functor.ext t fun x y f ↦ ?_
  rw [← cancel_epi (a.app x), ← a.naturality, ha, ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, b.naturality_assoc]

variable {K : SSet.{1}}

private theorem ho_injective {f g : K ⟶ Base} (h : mapHomotopyCategory f = mapHomotopyCategory g) :
    f = g := by
  apply (nerveAdjunction.homEquiv _ (Cat.of FinPointed.{1})).symm.injective
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, show hoFunctor.map f =
    hoFunctor.map g from Cat.Hom.ext h]
  rfl

private theorem components {x y : ((ihom K).obj Base) _⦋0⦌} (e : Edge x y) (z : K _⦋0⦌) :
    Arrow.mk (((ihomHoFunctor K Base).map (homMk e)).app (.mk z)) =
      Arrow.mk (homMk (e.map (evalAt z Base))) := by
  rw [ihomHoFunctor_map_homMk_app, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    arrowMk_homMk_eq_arrowMk_homMk_iff]
  simp only [evalAt_eq, Edge.map_edge, Edge.mk_edge, NatTrans.comp_app_apply]
  exact congrArg (((ihom.ev K).app Base).app _) (Prod.ext (const_app_one z e.edge).symm rfl)

-- A natural isomorphism into an ordinary nerve is determined by its
-- source diagram and its components, even with the target left open.
private theorem eval_ext {x y z : ((ihom K).obj Base) _⦋0⦌} (e : Edge x y) (d : Edge x z)
    (he : e.IsEquivalence)
    (h : ∀ v, (e.map (evalAt v Base)).edge = (d.map (evalAt v Base)).edge) :
    e.edge = d.edge := by
  have hh (v) := (components e v).trans
    ((arrowMk_homMk_eq_arrowMk_homMk_iff.mpr (h v)).trans (components d v).symm)
  have := he.isIso_homotopyCategoryHomMk
  have ht : y = z := by
    have ht := target_eq ((ihomHoFunctor K Base).map (homMk e))
      ((ihomHoFunctor K Base).map (homMk d)) (by intro w; exact hh (objEquiv w))
    obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective y
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
    rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm, ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm] at ht
    rw [ho_injective ht]
  subst z
  apply congrArg Edge.edge
  apply homMk_injective
  apply (ihomHoFunctor K Base).map_injective
  refine NatTrans.ext (funext ?_)
  intro w
  obtain ⟨v, rfl⟩ := (objEquiv (X := K)).symm.surjective w
  obtain ⟨_, _, hv⟩ := (Arrow.mk_eq_mk_iff _ _).mp (hh (v))
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using! hv

variable {X : SSet.{1}}

private def vertices (K : SSet.{1}) : SSet.{1} :=
  (CategoryTheory.Functor.const _).obj (K _⦋0⦌)

private def onVertices (f : K _⦋0⦌ → X _⦋0⦌) : vertices K ⟶ X where
  app n := ↾fun x ↦ X.map (n.unop.const _ 0).op (f x)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change X.map _ (f x) = X.map _ (X.map _ (f x))
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp]
    rfl

private theorem onVertices_comp (f : K _⦋0⦌ → X _⦋0⦌) {Y : SSet.{1}} (p : X ⟶ Y) :
    onVertices f ≫ p = onVertices (fun x ↦ p.app _ (f x)) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact ConcreteCategory.congr_hom (p.naturality (n.unop.const ⦋0⦌ 0).op) (f x)

private theorem onVertices_zero (f : K _⦋0⦌ → X _⦋0⦌) (x : K _⦋0⦌) :
    (onVertices f).app (.op ⦋0⦌) x = f x := by
  simp [onVertices, SimplexCategory.const_eq_id]

private instance vertexMono : Mono (onVertices (K := K) (X := K) id) := by
  suffices ∀ n, Mono ((onVertices (K := K) (X := K) id).app n) from NatTrans.mono_of_mono_app _
  intro n
  apply (mono_iff_injective _).mpr
  intro x y h
  have a := congrArg (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
  change K.map _ (K.map _ x) = K.map _ (K.map _ y) at a
  erw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    ← CategoryTheory.Functor.map_comp] at a
  simpa only [← op_comp, SimplexCategory.const_comp, SimplexCategory.const_apply,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply] using! a

private theorem post_eval {Y : SSet.{1}} (p : X ⟶ Y) (v : K _⦋0⦌) :
    (ihom K).map p ≫ evalAt v Y = evalAt v X ≫ p := by
  erw [evalAt_eq, evalAt_eq, Category.assoc, ← (ihom.ev K).naturality p]
  change _ = lift (SSet.const v) (𝟙 _) ≫ K ◁ (ihom K).map p ≫ (ihom.ev K).app Y
  rw [comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]

-- Lift the components first. Extend the resulting family from the
-- discrete vertex set, then use rigidity to recover the given projection.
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
  let b (v : K _⦋0⦌) : (isom X : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ _).symm (SSet.yonedaEquiv.symm (a v).edge), by
      rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply,
        show stdSimplex.edge 1 0 1 (Fin.zero_le _) = SSet.yonedaEquiv (𝟙 Δ[1]) from by
          ext i; fin_cases i <;> rfl, ← SSet.yonedaEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]
      exact ha v⟩
  let i := onVertices (K := K) (X := K) id
  have := isom.rlp_evalAt (C := X) 0 i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (onVertices b) i
      ((isom X).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X) F := by
    constructor
    rw [onVertices_comp, show i = onVertices id from rfl, onVertices_comp]
    apply congrArg onVertices
    funext v
    change (evalAt _ X).app _ ((ihomObj₀Equiv _ _).symm _) = F.app _ v
    rw [evalAt_app_ihomObj₀Equiv_symm, Edge.yonedaEquiv_symm_edge_app_zero]
  let H := (ihomSwapEquiv K Δ[1] X).symm (sq.lift ≫ (isom X).ι)
  have hH : H.app _ (stdSimplex.obj₀Equiv.symm 0) = (ihomObj₀Equiv K X).symm F := by
    apply (ihomObj₀Equiv K X).injective
    rw [← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply, Category.assoc, sq.fac_right,
      Equiv.apply_symm_apply]
  let d : Edge ((ihomObj₀Equiv _ _).symm F) _ := Edge.mk (SSet.yonedaEquiv H) (by
    rw [← hH, ← (Edge.mk' (SSet.yonedaEquiv H)).yonedaEquiv_symm_edge_app_zero,
      Edge.mk'_edge, Equiv.symm_apply_apply]) rfl
  refine ⟨_, d, ?_, (eval_ext e (d.map ((ihom K).map p)) he ?_).symm⟩
  · apply (Edge.isEquivalence_mk'_edge_iff d).mp
    apply (range_ihomSwapEquiv_le_isom_iff H).mp
    rw [Equiv.apply_symm_apply]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  · intro v
    have hb : sq.lift.app _ v = b v := by
      have hh := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (.op ⦋0⦌)) v
      erw [NatTrans.comp_app_apply, onVertices_zero, onVertices_zero] at hh
      exact hh
    have hv : H ≫ evalAt v X = SSet.yonedaEquiv.symm (a v).edge := by
      rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply, NatTrans.comp_app_apply, hb]
      exact Equiv.apply_symm_apply _ _
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, post_eval,
      NatTrans.comp_app_apply]
    change _ = p.app _ ((evalAt v X).app _ (SSet.yonedaEquiv H))
    rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply, hp]
    rfl

private theorem edge_tgt {A B : SSet.{1}} {x y : A _⦋0⦌} {z w : B _⦋0⦌}
    (p : A ⟶ B) (e : Edge x y) (d : Edge z w) (h : p.app _ e.edge = d.edge) :
    p.app _ y = w := by
  rw [← e.tgt_eq, ← d.tgt_eq, ← h, δ_naturality_apply]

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

private theorem post_vertex {Y : SSet.{1}} (q : X ⟶ Y) (F : K ⟶ X) :
    ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm F) =
      (ihomObj₀Equiv _ _).symm (F ≫ q) :=
  (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])

private theorem inv_cancel {B : SSet.{1}} {x y z : B _⦋0⦌} (e : Edge x y) (d : Edge x z)
    [IsIso (homMk e)] (h : e.edge = d.edge) :
    Arrow.mk (inv (homMk e) ≫ homMk d) = Arrow.mk (homMk (Edge.id z)) := by
  obtain rfl : y = z := by rw [← e.tgt_eq, ← d.tgt_eq, h]
  obtain rfl : e = d := Edge.ext h
  rw [IsIso.inv_hom_id, homMk_id]

private theorem vertical_between {A B : SSet.{1}} [Quasicategory A] [B.IsStrictSegal]
    (p : A ⟶ B) {x y z : A _⦋0⦌} (e : Edge x y) (d : Edge x z)
    (he : e.IsEquivalence) (hd : d.IsEquivalence) (h : p.app _ e.edge = p.app _ d.edge) :
    ∃ c : Edge y z, c.IsEquivalence ∧ p.app _ c.edge = (Edge.id (p.app _ z)).edge := by
  have := he.isIso_homotopyCategoryHomMk
  have := hd.isIso_homotopyCategoryHomMk
  obtain ⟨c, hc⟩ := homMk_surjective (inv (homMk e) ≫ homMk d)
  refine ⟨c, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [hc]; infer_instance), ?_⟩
  change (c.map p).edge = _
  apply arrowMk_homMk_eq_arrowMk_homMk_iff.mp
  rw [← mapHomotopyCategory_map_homMk, hc, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_inv]
  have := (he.map p).isIso_homotopyCategoryHomMk
  exact inv_cancel (e.map p) (d.map p) h

-- A map from a localization has a comparison over the identity of the
-- entire base diagram. The restriction to the input is a vertical equivalence.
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

variable {Y : SSet.{1}} [Quasicategory Y]

/-- The two models compare by an equivalence strictly over the base.
The equivalence comparing the localization functors is itself vertical. -/
theorem derivedOp_relative_comparison (q : Y ⟶ Base) [CoCartesianFibration q]
    (L : nerve (KFlatOp R) ⟶ Y) (hl : SSet.IsLocalization L (operatorMarking R))
    (h : L ≫ q = nerveMap.{1,1} (arity R)) :
    ∃ g : derivedOp R ⟶ Y, g ≫ q = derivedArity R ∧
      QCat.IsCategoricalEquivalence (X := ⟨derivedOp R, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (localizeOp R ≫ g)) ((ihomObj₀Equiv _ _).symm L),
        e.IsEquivalence ∧ ((ihom _).map q).app _ e.edge =
          (Edge.id ((ihomObj₀Equiv _ _).symm (L ≫ q))).edge := by
  have := categorical_of_coCartesian q
  obtain ⟨g, hg, e, he, hv⟩ := relative_descent (localizeOp_isLocalization R)
    (derivedArity R) q L hl.isEquivalence_map (h.trans (localizeOp_over R).symm)
  exact ⟨g, hg, (localizeOp_isLocalization R).isCategoricalEquivalence_of_isEquivalence
    hl g e he, e, he, hv⟩

private theorem pre_eval {A : SSet.{1}} (i : A ⟶ K) (x : A _⦋0⦌) :
    (MonoidalClosed.pre i).app X ≫ evalAt x X = evalAt (i.app _ x) X := by
  rw [evalAt_eq, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp ((MonoidalClosed.pre i).app X), ← lift_whiskerLeft_assoc,
    id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]

-- Dual to Tau Ceti's categoricalFibration_pre_app (CategoricalFibration/Core).
-- Extend an equivalence of diagrams while fixing its target.
private theorem extend_target {A : SSet.{1}} (i : A ⟶ K) [Mono i]
    (g : K ⟶ Y) (a : A ⟶ Y)
    (e : Edge ((ihomObj₀Equiv _ _).symm a) ((ihomObj₀Equiv _ _).symm (i ≫ g)))
    (he : e.IsEquivalence) :
    ∃ f : K ⟶ Y, i ≫ f = a ∧
      ∃ d : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
        d.IsEquivalence ∧ ((MonoidalClosed.pre i).app Y).app _ d.edge = e.edge := by
  let u := SSet.yonedaEquiv.symm e.edge
  have hu : Subcomplex.range (ihomSwapEquiv A Δ[1] Y u) ≤ isom Y := by
    rw [range_ihomSwapEquiv_le_isom_iff, Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff _).mpr he
  have := isom.rlp_evalAt (C := Y) 1 i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (Subcomplex.lift _ hu) i
      ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y) g := by
    constructor
    rw [← Category.assoc, Subcomplex.lift_ι, ihomSwapEquiv_evalAt,
      e.yonedaEquiv_symm_edge_app_one, Equiv.apply_symm_apply]
  let H := (ihomSwapEquiv K Δ[1] Y).symm (sq.lift ≫ (isom Y).ι)
  have hH : H ≫ (MonoidalClosed.pre i).app Y = u := by
    apply (ihomSwapEquiv A Δ[1] Y).injective
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, ← Category.assoc, sq.fac_left,
      Subcomplex.lift_ι]
  have ht : H.app _ (stdSimplex.obj₀Equiv.symm 1) = (ihomObj₀Equiv K Y).symm g := by
    apply (ihomObj₀Equiv K Y).injective
    rw [← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply, Category.assoc, sq.fac_right,
      Equiv.apply_symm_apply]
  obtain ⟨f, hf⟩ := (ihomObj₀Equiv K Y).symm.surjective (((ihom K).obj Y).δ 1 (SSet.yonedaEquiv H))
  let d : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g) :=
    Edge.mk (SSet.yonedaEquiv H) hf.symm (by
      rw [← ht, ← (Edge.mk' (SSet.yonedaEquiv H)).yonedaEquiv_symm_edge_app_one,
        Edge.mk'_edge, Equiv.symm_apply_apply])
  have hr : ((MonoidalClosed.pre i).app Y).app _ d.edge = e.edge :=
    (SSet.yonedaEquiv_comp H _).symm.trans (by rw [hH, Equiv.apply_symm_apply])
  refine ⟨f, ?_, d, ?_, hr⟩
  · apply (ihomObj₀Equiv A Y).symm.injective
    rw [← pre_app_app_ihomObj₀Equiv_symm, ← d.src_eq, ← e.src_eq, ← hr, δ_naturality_apply]
  · apply (Edge.isEquivalence_mk'_edge_iff d).mp
    apply (range_ihomSwapEquiv_le_isom_iff H).mp
    rw [Equiv.apply_symm_apply]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

-- If all vertices are present, the extended equivalence has the prescribed
-- projection, since the base is the nerve of an ordinary category.
private theorem rectify_over {A : SSet.{1}} (i : A ⟶ K) [Mono i]
    (hi : Function.Surjective (i.app (.op ⦋0⦌))) (q : Y ⟶ Base)
    (g : K ⟶ Y) (a : A ⟶ Y)
    (e : Edge ((ihomObj₀Equiv _ _).symm (i ≫ g)) ((ihomObj₀Equiv _ _).symm a))
    (he : e.IsEquivalence) (t : K ⟶ Base)
    (c : Edge ((ihomObj₀Equiv _ _).symm (g ≫ q)) ((ihomObj₀Equiv _ _).symm t))
    (hv : ((ihom A).map q).app _ e.edge = ((MonoidalClosed.pre i).app Base).app _ c.edge) :
    ∃ f : K ⟶ Y, f ≫ q = t ∧ i ≫ f = a := by
  let r := (MonoidalClosed.pre i).app Y
  obtain ⟨z, d, hd, hr⟩ := CategoricalFibration.exists_isEquivalence_lift (p := r)
    ((ihomObj₀Equiv _ _).symm g) (e.ofEq (pre_app_app_ihomObj₀Equiv_symm i g).symm rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).mpr he)
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
  have ht := edge_tgt r d e hr
  rw [pre_app_app_ihomObj₀Equiv_symm] at ht
  refine ⟨f, ?_, (ihomObj₀Equiv _ _).symm.injective ht⟩
  let b := d.map ((ihom K).map q)
  have hb : b.edge = c.edge := by
    let d' := c.ofEq (post_vertex q g).symm rfl
    change b.edge = d'.edge
    apply eval_ext b _ (hd.map _)
    intro x
    obtain ⟨v, rfl⟩ := hi x
    simp only [Edge.map_edge, ← pre_eval i v, NatTrans.comp_app_apply]
    apply congrArg
    change ((ihom K).map q ≫ (MonoidalClosed.pre i).app Base).app _ d.edge = _
    change r.app _ d.edge = e.edge at hr
    rw [← pre_comm_ihom_map, NatTrans.comp_app_apply, hr, hv]
    rfl
  have h := edge_tgt ((ihom K).map q) d c hb
  rw [post_vertex] at h
  exact (ihomObj₀Equiv _ _).symm.injective h

private theorem rectify {A : SSet.{1}} (i : A ⟶ K) [Mono i]
    (hi : Function.Surjective (i.app (.op ⦋0⦌))) (q : Y ⟶ Base)
    (g : K ⟶ Y) (a : A ⟶ Y)
    (e : Edge ((ihomObj₀Equiv _ _).symm (i ≫ g)) ((ihomObj₀Equiv _ _).symm a))
    (he : e.IsEquivalence) (hv : ((ihom A).map q).app _ e.edge =
      (Edge.id ((ihomObj₀Equiv _ _).symm (i ≫ g ≫ q))).edge) :
    ∃ f : K ⟶ Y, f ≫ q = g ≫ q ∧ i ≫ f = a := by
  apply rectify_over i hi q g a e he _ (Edge.id _)
  rw [hv, ← pre_app_app_ihomObj₀Equiv_symm i (g ≫ q)]
  exact (congrArg Edge.edge (Edge.map_id _ _)).symm

/-- If the localization map is a monomorphism, one can keep its
restriction strictly fixed in the relative comparison. -/
theorem derivedOp_strict_comparison [Mono (localizeOp R)]
    (q : Y ⟶ Base) [CoCartesianFibration q]
    (L : nerve (KFlatOp R) ⟶ Y) (hl : SSet.IsLocalization L (operatorMarking R))
    (h : L ≫ q = nerveMap.{1,1} (arity R)) :
    ∃ g : derivedOp R ⟶ Y, g ≫ q = derivedArity R ∧ localizeOp R ≫ g = L ∧
      QCat.IsCategoricalEquivalence (X := ⟨derivedOp R, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
        (ObjectProperty.homMk g) := by
  obtain ⟨g, hg, _, e, he, hv⟩ := derivedOp_relative_comparison R q L hl h
  obtain ⟨f, hf, hl'⟩ := rectify (localizeOp R) (localizeOp_surjective R) q g L e he
    (by rw [hg, localizeOp_over, ← h]; exact hv)
  exact ⟨f, hf.trans hg, hl', (localizeOp_isLocalization R).isCategoricalEquivalence_of_isEquivalence
    hl f ((Edge.id _).ofEq (congrArg (ihomObj₀Equiv _ _).symm hl'.symm) rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).mpr (Edge.isEquivalence_id _))⟩

-- A vertical equivalence between diagrams restricts to every parameter.
private def Vertical (q : Y ⟶ Base) (f g : K ⟶ Y) : Prop :=
  ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
    e.IsEquivalence ∧ ((ihom K).map q).app _ e.edge =
      (Edge.id ((ihomObj₀Equiv _ _).symm (g ≫ q))).edge

private theorem Vertical.pre {q : Y ⟶ Base} {f g : K ⟶ Y}
    (h : Vertical q f g) (a : X ⟶ K) : Vertical q (a ≫ f) (a ≫ g) := by
  obtain ⟨e, he, hv⟩ := h
  refine ⟨(e.map ((MonoidalClosed.pre a).app Y)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm a f) (pre_app_app_ihomObj₀Equiv_symm a g),
    (Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _), ?_⟩
  change ((MonoidalClosed.pre a).app Y ≫ (ihom X).map q).app _ e.edge = _
  rw [pre_comm_ihom_map, NatTrans.comp_app_apply, hv, Category.assoc,
    ← pre_app_app_ihomObj₀Equiv_symm a (g ≫ q)]
  exact congrArg Edge.edge (Edge.map_id ((ihomObj₀Equiv _ _).symm (g ≫ q)) ((MonoidalClosed.pre a).app Base))

private theorem horn_surj (n : ℕ) :
    Function.Surjective ((horn.{1} (n + 2) 0).ι.app (.op ⦋0⦌)) := by
  intro v
  refine ⟨⟨v, (mem_horn_iff _ _).mpr ?_⟩, rfl⟩
  intro h
  have hh (i : Fin (n+3)) (hi : i ≠ 0) : i = stdSimplex.asOrderHom v 0 := by
    have hv : i ∈ Set.range (stdSimplex.asOrderHom v) ∪ {(0 : Fin (n+3))} :=
      h.symm ▸ Set.mem_univ i
    obtain ⟨j, rfl⟩ := hv.resolve_right hi
    rw [Fin.fin_one_eq_zero j]
  have h₁ := hh 1 (by simp)
  have h₂ := hh ⟨2, by omega⟩ (by intro he; have : 2 = (0 : ℕ) := congrArg Fin.val he; omega)
  have : (1 : ℕ) = 2 := congrArg Fin.val (h₁.trans h₂.symm)
  omega

variable [Quasicategory X] {p : X ⟶ Base} {q : Y ⟶ Base}

private theorem left_inverse_over [CategoricalFibration p] (g : X ⟶ Y)
    (hg : g ≫ q = p) (he : QCat.IsCategoricalEquivalence
      (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩) (ObjectProperty.homMk g)) :
    ∃ k : Y ⟶ X, k ≫ p = q ∧ Vertical p (g ≫ k) (𝟙 X) :=
  relative_descent ((isLocalization_empty_iff g).mpr he) q p (𝟙 X)
    (by simp) ((Category.id_comp _).trans hg.symm)

/-- A strictly commuting categorical equivalence out of a categorical
fibration over the pointed-set nerve reflects coCartesian edges. -/
theorem reflect_coCartesian [CategoricalFibration p] (g : X ⟶ Y) (hg : g ≫ q = p)
    (he : QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk g)) {x y : X _⦋0⦌} (e : Edge x y)
    (hc : (e.map g).IsCoCartesian q) : e.IsCoCartesian p := by
  obtain ⟨k, hk, h⟩ := left_inverse_over g hg he
  refine Edge.isCoCartesian_of_hornFilling_zero e p fun n a b ha hb ↦ ?_
  obtain ⟨t, ht, htq⟩ := hc.exists_lift_horn_zero (a ≫ g)
    (by rw [NatTrans.comp_app_apply, ha, Edge.map_edge]) b (by rw [Category.assoc, hg, hb])
  have hv := h.pre a
  rw [Category.comp_id, ← Category.assoc, ← ht, Category.assoc] at hv
  obtain ⟨d, hd, hdv⟩ := hv
  obtain ⟨f, hf, ha'⟩ := rectify Λ[n + 2, 0].ι (horn_surj n) p (t ≫ k) a d hd
    (by rw [Category.assoc, hk, htq, ← hb]; exact hdv)
  exact ⟨f, ha', by rw [hf, Category.assoc, hk, htq]⟩

private theorem fibre_joined (b : Base _⦋0⦌) (f g : K ⟶ (fiber p b : SSet))
    (h : Vertical p (f ≫ (fiber p b).ι) (g ≫ (fiber p b).ι)) : Joined f g := by
  obtain ⟨e, he, hv⟩ := h
  let j := (fiber p b).ι
  let H := ihomObjEquiv K X e.edge
  have hH : H ≫ p = SSet.const b := by
    dsimp only [H]
    rw [← ihomObjEquiv_ihom_map_app, hv, Category.assoc, fiber.ι_comp, comp_const,
      ihomObjEquiv_apply, ← yonedaEquiv_const_one, Equiv.symm_apply_apply,
      const_ihomObj₀Equiv_symm, uncurry_curry, comp_const]
  let w := (ihomObjEquiv K (fiber p b)).symm (fiber.lift H p b hH)
  have hw : ((ihom K).map j).app _ w = e.edge := by
    apply (ihomObjEquiv K X).injective
    rw [ihomObjEquiv_ihom_map_app, Equiv.apply_symm_apply]
    exact fiber.lift_ι _ _ _ _
  have hv' (a : K ⟶ (fiber p b : SSet)) (i : Fin 2)
      (ha : ((ihom K).obj X).δ i e.edge = (ihomObj₀Equiv _ _).symm (a ≫ j)) :
      ((ihom K).obj (fiber p b : SSet)).δ i w = (ihomObj₀Equiv _ _).symm a := by
    apply (ihomObj₀Equiv _ _).injective
    apply (cancel_mono j).mp
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_ihom_map_app, post_vertex,
      ← ha, ← hw, δ_naturality_apply]
  let d := Edge.mk w (hv' f 1 e.src_eq) (hv' g 0 e.tgt_eq)
  refine nonempty_iso_mk_iff.mpr ⟨d,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt d).mpr fun v ↦ ?_⟩
  apply fibre_reflects
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e.map (evalAt v X)) ?_).mpr (he.map _)
  change (evalAt v _ ≫ j).app _ w = (evalAt v X).app _ e.edge
  rw [← post_eval, NatTrans.comp_app_apply, hw]

private theorem fibre_unit (g : X ⟶ Y) (hg : g ≫ q = p)
    (k : Y ⟶ X) (hk : k ≫ p = q) (h : Vertical p (g ≫ k) (𝟙 X)) (b : Base _⦋0⦌) :
    Joined (fiber.map g hg b ≫ fiber.map k hk b) (𝟙 _) := by
  apply fibre_joined b
  rw [Category.assoc, fiber.map_ι, fiber.map_ι_assoc, Category.id_comp]
  simpa only [Category.comp_id] using h.pre (fiber p b).ι

private theorem join_pre {A B C : SSet.{1}} {f g : A ⟶ B} (a : C ⟶ A)
    (h : Joined f g) : Joined (a ≫ f) (a ≫ g) := by
  have i := (mapHomotopyCategory ((MonoidalClosed.pre a).app B)).mapIso h.some
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  exact ⟨i⟩

private theorem two_units {A B : SSet.{1}} [Quasicategory A] [Quasicategory B]
    {g l : A ⟶ B} {k : B ⟶ A} (u : Joined (g ≫ k) (𝟙 A)) (v : Joined (k ≫ l) (𝟙 B)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  have gl : Joined g l := by
    have a := join_pre g v
    have c := u.post l
    rw [Category.comp_id] at a
    rw [Category.assoc, Category.id_comp] at c
    exact ⟨a.some.symm ≪≫ c.some⟩
  exact cat_inverse g k u ⟨(join_pre k gl).some ≪≫ v.some⟩

/-- Strict fibres of categorical fibrations over the finite-pointed-set
nerve are invariant under strictly commuting categorical equivalences. -/
theorem strict_fibre_equivalence [CategoricalFibration p] [CategoricalFibration q]
    (g : X ⟶ Y) (hg : g ≫ q = p)
    (he : QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk g)) (b : Base _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩) (ObjectProperty.homMk (fiber.map g hg b)) := by
  obtain ⟨k, hk, h⟩ := left_inverse_over g hg he
  have hu := fibre_unit g hg k hk h b
  obtain ⟨d, hd, _⟩ := h
  have ek := ((isLocalization_empty_iff g).mpr he).isCategoricalEquivalence_of_isEquivalence
    ((isLocalization_empty_iff (𝟙 X)).mpr (QCat.IsCategoricalEquivalence.id _)) k d hd
  obtain ⟨l, hl, h'⟩ := left_inverse_over k hk ek
  exact two_units hu (fibre_unit k hk l hl h' b)

/-- Fibrewise localization for any strictly projected presentation
passes to the chosen endpoint, even if the comparison on input diagrams
is only a vertical equivalence. -/
theorem localizesTuples_of_comparison (q : Y ⟶ Base) [CoCartesianFibration q]
    (L : nerve (KFlatOp R) ⟶ Y) (hl : SSet.IsLocalization L (operatorMarking R))
    (h : L ≫ q = nerveMap.{1,1} (arity R))
    (hb : ∀ n : FinPointed.{1}, SSet.IsLocalization
      ((nerveFiberIso Flat n).hom ≫ fiber.map L h n.vertex) (marking (tupleQuasiIso R n))) :
    LocalizesTuples R := by
  have := categorical_of_coCartesian q
  obtain ⟨g, hg, he, hv⟩ := derivedOp_relative_comparison R q L hl h
  intro n
  have hf := strict_fibre_equivalence g hg he n.vertex
  apply (SSet.IsLocalization.comp_iff hf).mp
  have hh : Joined (onTuples R n ≫ fiber.map g hg n.vertex)
      ((nerveFiberIso Flat n).hom ≫ fiber.map L h n.vertex) := by
    apply fibre_joined n.vertex
    erw [onTuples, Category.assoc, Category.assoc, fiber.map_ι, fiber.map_ι_assoc,
      Category.assoc, fiber.map_ι]
    simpa only [Category.assoc] using! Vertical.pre (q := q) (f := localizeOp R ≫ g) (g := L)
      hv ((nerveFiberIso Flat n).hom ≫ (fiber (nerveMap.{1,1} (arity R)) n.vertex).ι)
  obtain ⟨e, he'⟩ := nonempty_iso_mk_iff.mp hh
  exact (SSet.IsLocalization.iff_of_isEquivalence e he').mpr (hb n)

-- The initial edge of the horn embeds as a copy of Δ[1].
private theorem initial_mono (n : ℕ) :
    Mono (SSet.yonedaEquiv.symm
      (horn.edge.{1} (n + 2) 0 0 1 (Fin.zero_le _) (by simp))) := by
  let j := stdSimplex.objEquiv (stdSimplex.edge.{1} (n + 2) 0 1 (Fin.zero_le _))
  have : Mono j := by
    rw [SimplexCategory.mono_iff_injective]
    intro x y h
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | exact (Fin.zero_ne_one (n := n + 1) h).elim
      | exact (Fin.zero_ne_one (n := n + 1) h.symm).elim
  let i := SSet.yonedaEquiv.symm (horn.edge.{1} (n + 2) 0 0 1 (Fin.zero_le _) (by simp))
  have : Mono (i ≫ Λ[n + 2, 0].ι) := by
    change Mono (SSet.stdSimplex.map j)
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro x y h
    apply stdSimplex.objEquiv.injective
    apply (cancel_mono j).mp
    exact congrArg stdSimplex.objEquiv h
  exact mono_of_mono i Λ[n + 2, 0].ι

-- Move the horn by an equivalence extending the comparison on its first
-- edge. Extend the projected equivalence to the simplex, fill the new
-- horn and transport the filler back over the original base simplex.
private theorem transport_coCartesian {x y x' y' : Y _⦋0⦌}
    (e : Edge x y) (e' : Edge x' y') (he : e'.IsCoCartesian q)
    (h : Joined (SSet.yonedaEquiv.symm e'.edge) (SSet.yonedaEquiv.symm e.edge)) :
    e.IsCoCartesian q := by
  refine Edge.isCoCartesian_of_hornFilling_zero e q fun n a b ha hb ↦ ?_
  let j := SSet.yonedaEquiv.symm (horn.edge.{1} (n + 2) 0 0 1 (Fin.zero_le _) (by simp))
  have : Mono j := initial_mono n
  have hj : j ≫ a = SSet.yonedaEquiv.symm e.edge := by rw [SSet.yonedaEquiv_symm_comp, ha]
  rw [← hj] at h
  obtain ⟨d, hd⟩ := nonempty_iso_mk_iff.mp h
  obtain ⟨a', ha', c, hc, _⟩ := extend_target j a _ d hd
  have ha'' : a'.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = e'.edge :=
    SSet.yonedaEquiv.symm.injective (by rw [← SSet.yonedaEquiv_symm_comp]; exact ha')
  let r := (ihom (Λ[n + 2, 0] : SSet)).map q
  let z := (c.map r).ofEq (post_vertex q a') ((post_vertex q a).trans
    (congrArg (ihomObj₀Equiv _ _).symm hb))
  obtain ⟨b', hb', t, _, ht⟩ := extend_target Λ[n + 2, 0].ι b _ z
    ((Edge.isEquivalence_ofEq_iff _ _).mpr (hc.map _))
  obtain ⟨s, hs, hq⟩ := he.exists_lift_horn_zero a' ha'' b' hb'.symm
  subst a' b'
  obtain ⟨f, hf, hi⟩ := rectify_over Λ[n + 2, 0].ι (horn_surj n) q s a c hc b t ht.symm
  exact ⟨f, hi, hf⟩

/-- Preservation of coCartesian edges transfers to the chosen localization
even when the comparison of localization functors is only an equivalence. -/
theorem preservesOperators_of_comparison (q : Y ⟶ Base) [CoCartesianFibration q]
    (L : nerve (KFlatOp R) ⟶ Y) (hl : SSet.IsLocalization L (operatorMarking R))
    (h : L ≫ q = nerveMap.{1,1} (arity R))
    (hp : ∀ ⦃x y : (nerve (KFlatOp R)) _⦋0⦌⦄ (e : Edge x y),
      e.IsCoCartesian (nerveMap.{1,1} (arity R)) → (e.map L).IsCoCartesian q) :
    PreservesOperators R := by
  obtain ⟨g, hg, he, d, hd, _⟩ := derivedOp_relative_comparison R q L hl h
  intro x y e hc
  apply reflect_coCartesian g hg he
  apply transport_coCartesian _ _ (hp e hc)
  have hi := nonempty_iso_mk_iff.mpr ⟨d, hd⟩
  have hu := join_pre (SSet.yonedaEquiv.symm e.edge) (f := localizeOp R ≫ g) (g := L) hi
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hu
  exact ⟨hu.some.symm⟩

end Rigidity

section Strictness

open MorphismProperty
local notation "Base" => nerve (FinPointed : Type 1)

-- The section through a specified vertex is as in Tau Ceti's
-- CategoricalFibration.of_rlp_monomorphisms. All outer horns lift as well.
private theorem trivial_coCartesian {X Y : SSet.{1}} (p : X ⟶ Y)
    (hp : (monomorphisms SSet.{1}).rlp p) : CoCartesianFibration p where
  toInnerFibration := (CategoricalFibration.of_rlp_monomorphisms hp).toInnerFibration
  exists_isCoCartesian_lift {x t} e := by
    let y : Δ[0] ⟶ Y := SSet.yonedaEquiv.symm (p.app _ x)
    have := stdSimplex.isTerminalObj₀.mono_from y
    have := hp y (monomorphisms.infer_property y)
    have sq : CommSq (SSet.yonedaEquiv.symm x) y p (𝟙 Y) :=
      ⟨by rw [SSet.yonedaEquiv_symm_comp, Category.comp_id]⟩
    have hx := congrArg SSet.yonedaEquiv sq.fac_left
    dsimp only [y] at hx
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hx
    refine ⟨_, (e.map sq.lift).ofEq hx rfl, ?_, ?_⟩
    · refine Edge.isCoCartesian_of_hornFilling_zero _ _ fun n a b _ h ↦ ?_
      have := hp Λ[n + 2, 0].ι (monomorphisms.infer_property _)
      have s : CommSq a Λ[n + 2, 0].ι p b := ⟨h⟩
      exact ⟨s.lift, s.fac_left, s.fac_right⟩
    · change (sq.lift ≫ p).app _ e.edge = e.edge
      rw [sq.fac_right]
      rfl

/-- Given one coCartesian model, even the input triangle of strict
comparisons with every model forces the chosen localization to be monic. -/
theorem localizeOp_mono_of_strict_comparisons {Y : SSet.{1}} [Quasicategory Y]
    (q : Y ⟶ Base) [CoCartesianFibration q]
    (L : nerve (KFlatOp R) ⟶ Y) (hl : SSet.IsLocalization L (operatorMarking R))
    (h : L ≫ q = nerveMap.{1,1} (arity R))
    (strict : ∀ (Z : SSet.{1}) [Quasicategory Z] (r : Z ⟶ Base) [CoCartesianFibration r]
      (i : nerve (KFlatOp R) ⟶ Z), SSet.IsLocalization i (operatorMarking R) →
      i ≫ r = nerveMap.{1,1} (arity R) → ∃ g : derivedOp R ⟶ Z, localizeOp R ≫ g = i) :
    Mono (localizeOp R) := by
  let f := factorizationData (monomorphisms SSet.{1}) modelCategoryQuillen.I.rlp L
  have hp : (monomorphisms SSet.{1}).rlp f.p := by rw [SSet.rlp_monomorphisms]; exact f.hp
  have := trivial_coCartesian f.p hp
  have := quasicategory_of_innerFibration f.p
  have he := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨f.Z, inferInstance⟩) (Y := ⟨Y, inferInstance⟩) (p := ObjectProperty.homMk f.p) hp
  have hi : SSet.IsLocalization f.i (operatorMarking R) :=
    (SSet.IsLocalization.comp_iff he).mp (by rw [f.fac]; exact hl)
  obtain ⟨g, hg⟩ := strict f.Z (f.p ≫ q) f.i hi (by rw [← Category.assoc, f.fac, h])
  have : Mono f.i := f.hi
  exact mono_of_mono_fac hg

end Strictness

end Masullo.Complete.EInfinity
