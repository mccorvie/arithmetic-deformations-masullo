module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Transfer
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Imports

/-!
# Localization of the total category of operators

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46.
For the passage to commutative algebra objects, the comparison with the
relative nerve must respect all coCartesian arrows, including arbitrary
choices of tensor pushforwards.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet
open MonoidalClosed CartesianMonoidalCategory RelativeNerve
open scoped Simplicial

-- The horn transport argument below is the private argument of
-- DerivedCAlgCategoricalFibration, adapted here to transport along an
-- isomorphism in the ordinary arrow category. It uses the prism argument
-- of Tau Ceti's CategoricalFibration.Core (Tau Ceti contributors, Apache 2.0).
section Rigidity

open SSet.HomotopyCategory
local notation "Base" => nerve (FinPointed : Type 1)

private def Joined {A B : SSet.{1}} (f g : A ⟶ B) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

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

private theorem edge_tgt {A B : SSet.{1}} {x y : A _⦋0⦌} {z w : B _⦋0⦌}
    (p : A ⟶ B) (e : Edge x y) (d : Edge z w) (h : p.app _ e.edge = d.edge) :
    p.app _ y = w := by
  rw [← e.tgt_eq, ← d.tgt_eq, ← h, δ_naturality_apply]

private theorem post_vertex {Y : SSet.{1}} (q : X ⟶ Y) (F : K ⟶ X) :
    ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm F) =
      (ihomObj₀Equiv _ _).symm (F ≫ q) :=
  (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])

variable {Y : SSet.{1}} [Quasicategory Y]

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

variable {q : Y ⟶ Base}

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

-- The cylinder of the tautological transformation evaluates an arrow at
-- the time coordinate. This avoids changing the universe of the ordinal [1].
private def arrows (C : Type 1) [Category.{1} C] :
    nerve (Arrow C) ⟶ (ihom Δ[1]).obj (nerve C) :=
  curry ((β_ _ _).hom ≫ (Arrow.leftToRight (C := C)).nerveHomotopy.h)

private theorem arrows_obj {C : Type 1} [Category.{1} C] (a : Arrow C) :
    (arrows C).app (.op ⦋0⦌) (nerveEquiv.symm a) =
      (ihomObj₀Equiv _ _).symm (SSet.yonedaEquiv.symm (nerve.edgeMk a.hom).edge) := by
  apply (Equiv.eq_symm_apply _).mpr
  apply SSet.yonedaEquiv.injective
  erw [ihomObj₀Equiv_app, arrows, uncurry_curry, lift_braiding_hom_assoc,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id,
    NatTrans.nerveHomotopy_h_app_verticalEdge, Equiv.apply_symm_apply]
  rfl

private theorem map_of_arrow_iso {C : Type 1} [Category.{1} C] (L : nerve C ⟶ Y)
    {a b : Arrow C} (e : a ≅ b)
    (ha : ((nerve.edgeMk a.hom).map L).IsCoCartesian q) :
    ((nerve.edgeMk b.hom).map L).IsCoCartesian q := by
  apply transport_coCartesian _ _ ha
  erw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  unfold Joined
  erw [← post_vertex, ← post_vertex, ← arrows_obj, ← arrows_obj]
  exact nonempty_iso_mk_iff.mpr ⟨_, (((nerve.isEquivalence_edgeMk_iff e.hom).mpr
    inferInstance).map (arrows C)).map ((ihom Δ[1]).map L)⟩

end Rigidity

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- A coCartesian operator is a tensor pushforward followed by a vertical isomorphism. -/
theorem factor_operator {X Y : KFlatOp R} (f : X ⟶ Y)
    (hf : (nerve.edgeMk f).IsCoCartesian (nerveMap.{1,1} (arity R))) :
    ∃ i : X.pushforward f.base ≅ Y, i.hom.base = 𝟙 Y.base ∧ X.toPushforward f.base ≫ i.hom = f := by
  let p := toFinPointed.{1} Flat
  have : p.IsHomLift f.base f := isHomLift_base f
  have : p.IsStronglyCocartesian f.base f :=
    nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk p f.base f hf
  let t := X.toPushforward f.base
  refine ⟨Functor.IsCocartesian.codomainUniqueUpToIso p f.base t f, ?_,
    Functor.IsCocartesian.fac p f.base t f⟩
  exact isHomLift_iff.mp (Functor.IsCocartesian.map_isHomLift p f.base t f)

private theorem preserves_of_tensor (L : nerve (KFlatOp R) ⟶ relNerve (D R))
    (ht : ∀ (X : KFlatOp R) (m : FinPointed.{1}) (u : X.base ⟶ m),
      ((nerve.edgeMk (X.toPushforward u)).map L).IsCoCartesian (relNerveProj (D R)))
    {x y : (nerve (KFlatOp R)) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (nerveMap.{1,1} (arity R))) :
    (e.map L).IsCoCartesian (relNerveProj (D R)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨i, _, hi⟩ := factor_operator R f he
  let j : Arrow.mk (X.toPushforward f.base) ≅ Arrow.mk f :=
    Arrow.isoMk (Iso.refl X) i (by exact (Category.id_comp f).trans hi.symm)
  exact map_of_arrow_iso L j (ht X Y.base f.base)

/-- The comparison preserves all coCartesian edges of the operator nerve. -/
theorem totalMap_preserves {x y : (nerve (KFlatOp R)) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (nerveMap.{1,1} (arity R))) :
    (e.map (totalMap R)).IsCoCartesian (relNerveProj (D R)) :=
  preserves_of_tensor R _ (totalMap_tensor R) e he

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. The global localization
hypothesis suffices for both inputs of `derivedCAlg`. -/
theorem endpoint_of_localization (h : SSet.IsLocalization (totalMap R) (operatorMarking R)) :
    PreservesOperators R ∧ LocalizesTuples R :=
  ⟨preservesOperators_of_comparison R _ _ h (totalMap_over R) (fun _ _ ↦ totalMap_preserves R),
    localizesTuples_of_comparison R _ _ h (totalMap_over R) (totalOnTuples_isLocalization R)⟩

open Split

/-- Every coCartesian operator is preserved by the split presentation. -/
theorem splitTotal_preserves {x y : (nerve (KFlatOp R)) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (nerveMap.{1,1} (arity R))) :
    (e.map (splitTotal R)).IsCoCartesian (relNerveProj (D R)) :=
  preserves_of_tensor R _ (splitTotal_tensor R) e he

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. The localization of
operators preserves coCartesian edges and localizes on each tuple fibre.
The split comparison supplies both inputs unconditionally. -/
theorem endpoint : PreservesOperators R ∧ LocalizesTuples R := by
  have hl : SSet.IsLocalization (splitTotal R) (operatorMarking R) := split_isLocalization R
  exact ⟨preservesOperators_of_comparison R _ _ hl (splitTotal_over R)
    (fun _ _ ↦ splitTotal_preserves R),
    localizesTuples_of_comparison R _ _ hl (splitTotal_over R) (fun n ↦ by
      rw [splitTotal_onTuples]
      exact totalOnTuples_isLocalization R n)⟩

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. Commutative algebra
objects of the localized symmetric monoidal category of complexes. -/
@[expose] def derivedAlgebras : QCat.{1} :=
  derivedCAlg R (endpoint R).1 (endpoint R).2

/-- Paper: HinichDK Proposition 2.1.4. The canonical relative-nerve map
`RelativeNerve.totalMap R` is unconditionally an ∞-localization at `operatorMarking R`. -/
theorem exact_total : SSet.IsLocalization (totalMap R) (operatorMarking R) :=
  totalMap_isLocalization R (operatorComparison_arrow R)

end Masullo.Complete.EInfinity.TotalLoc
