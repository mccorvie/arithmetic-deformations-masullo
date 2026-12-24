module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
import Masullo.PartI.Chapter3.Periods.EtaleComparison.SingularSheafComparison_Presheaf_Imports

/-!
# Singular cochains on the classical site

Complete, Theorem I.3.5.3.2, pp. 103–104. We use the integral singular chains
and take morphisms into a ℤ-module. This gives all functions on simplices,
with the alternating differential, in precisely the complex used for Betti cohomology.
-/

noncomputable section

namespace Masullo.Complete.SingularSheafComparison

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Topology
open HomologicalComplex
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "Zc" => ModuleCat.of ℤ ℤ
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "Sh(" X ")" => Sheaf J(X) Ab
local notation "C(" X "," M ")" => TopCat.singularCochainComplex Zc ℤ M X
local notation "A" => forget₂ ModZ Ab
local notation "P(" X ")" => TopCat.Presheaf Ab X
local notation "S(" X ")" => presheafToSheaf J(X) Ab

section Presheaves

variable (X : TopCat.{0}) (M : ModZ) (n : ℕ)

/-- The singular cochain presheaf in degree `n`. -/
@[expose] public def cochains : P(X) where
  obj U := (A).obj (C((Opens.toTopCat X).obj U.unop, M).X n)
  map i := (A).map ((TopCat.singularCochainComplexMap ((Opens.toTopCat X).map i.unop)).f n)
  map_id U := by
    rw [unop_id, CategoryTheory.Functor.map_id, TopCat.singularCochainComplexMap_id,
      id_f, CategoryTheory.Functor.map_id]
  map_comp i j := by
    rw [unop_comp, Functor.map_comp, TopCat.singularCochainComplexMap_comp, comp_f, Functor.map_comp]

/-- The presheaf of singular cocycles. -/
@[expose] public def cocycles : P(X) where
  obj U := (A).obj (C((Opens.toTopCat X).obj U.unop, M).cycles n)
  map i := (A).map (cyclesMap (TopCat.singularCochainComplexMap ((Opens.toTopCat X).map i.unop)) n)
  map_id U := by
    rw [unop_id, CategoryTheory.Functor.map_id, TopCat.singularCochainComplexMap_id,
      cyclesMap_id, CategoryTheory.Functor.map_id]
  map_comp i j := by
    rw [unop_comp, Functor.map_comp, TopCat.singularCochainComplexMap_comp,
      cyclesMap_comp, Functor.map_comp]

/-- Inclusion of closed cochains. -/
@[expose] public def incl : cocycles X M n ⟶ cochains X M n where
  app U := (A).map (C((Opens.toTopCat X).obj U.unop, M).iCycles n)
  naturality _ _ i := by
    dsimp only [cocycles, cochains]
    rw [← Functor.map_comp, cyclesMap_i, Functor.map_comp]

/-- The alternating coboundary with codomain restricted to cocycles. -/
@[expose] public def coboundary : cochains X M n ⟶ cocycles X M (n+1) where
  app U := (A).map (C((Opens.toTopCat X).obj U.unop, M).toCycles n (n+1))
  naturality U V i := by
    dsimp only [cocycles, cochains]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((A).map)
    apply (cancel_mono (C((Opens.toTopCat X).obj V.unop, M).iCycles (n+1))).mp
    rw [Category.assoc, Category.assoc, cyclesMap_i, toCycles_i, toCycles_i_assoc,
      HomologicalComplex.Hom.comm]

/-- Sheafified singular cochains. -/
@[expose] public def cochainSheaf : Sh(X) := S(X).obj (cochains X M n)

/-- Sheafified singular cocycles. -/
@[expose] public def cocycleSheaf : Sh(X) := S(X).obj (cocycles X M n)

end Presheaves

section Evaluation

variable {X : TopCat.{0}} {M : ModZ} {n : ℕ}
local notation "Δ(" X "," n ")" => CategoryTheory.Functor.obj (TopCat.toSSet.obj X) (op ⦋n⦌)

/-- Restriction from the whole space, before sheafification. -/
@[expose] public def res (M : ModZ) (n : ℕ) (U : Opens X) :
    (A).obj (C(X, M).X n) ⟶ (cochains X M n).obj (op U) :=
  (A).map ((TopCat.singularCochainComplexMap U.inclusion').f n)

private lemma res_map {U V : Opens X} (i : U ⟶ V) (c : C(X, M).X n) :
    (cochains X M n).map i.op (res M n V c) = res M n U c := by
  have e : (Opens.toTopCat X).map i ≫ V.inclusion' = U.inclusion' := rfl
  unfold res
  rw [← e, TopCat.singularCochainComplexMap_comp]
  rfl

private def value (c : C(X, M).X n) (σ : Δ(X,n)) : Zc ⟶ M :=
  (TopCat.toSSet.obj X).ιChainComplex σ ≫ c

private def fromValues (v : Δ(X,n) → (Zc ⟶ M)) : C(X, M).X n :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan Zc n) v

private lemma value_fromValues (v : Δ(X,n) → (Zc ⟶ M)) (σ : Δ(X,n)) :
    value (fromValues v) σ = v σ :=
  Cofan.IsColimit.fac _ _ σ

private lemma value_map {Y : TopCat.{0}} (f : Y ⟶ X) (c : C(X, M).X n) (σ : Δ(Y,n)) :
    value ((TopCat.singularCochainComplexMap f).f n c) σ =
      value c ((TopCat.toSSet.map f).app _ σ) := by
  unfold value
  rw [TopCat.singularCochainComplexMap_f_apply, SSet.ι_chainComplexMap_f_assoc]

private lemma simplex_lift (U : Opens X) (σ : Δ(X,n))
    (h : Set.range (X.toSSetObjEquiv _ σ) ⊆ U) :
    ∃ τ : Δ((Opens.toTopCat X).obj U,n), (TopCat.toSSet.map U.inclusion').app _ τ = σ := by
  refine ⟨(((Opens.toTopCat X).obj U).toSSetObjEquiv _).symm
    ⟨fun x ↦ ⟨X.toSSetObjEquiv _ σ x, h ⟨x, rfl⟩⟩,
      (X.toSSetObjEquiv _ σ).continuous.subtype_mk _⟩, ?_⟩
  apply (X.toSSetObjEquiv _).injective
  rfl

private lemma res_eq_iff (U : Opens X) (c d : C(X, M).X n) :
    res M n U c = res M n U d ↔
      ∀ σ : Δ(X,n), Set.range (X.toSSetObjEquiv _ σ) ⊆ U → value c σ = value d σ := by
  constructor
  · intro he σ h
    obtain ⟨τ, rfl⟩ := simplex_lift U σ h
    rw [← value_map, ← value_map]
    exact congrArg (fun b : C((Opens.toTopCat X).obj U, M).X n ↦ value b τ) he
  · intro he
    apply SSet.chainComplex_hom_ext
    intro τ
    exact (value_map U.inclusion' c τ).trans ((he _ (by
      rintro _ ⟨x, rfl⟩
      exact (((Opens.toTopCat X).obj U).toSSetObjEquiv _ τ x).property)).trans
        (value_map U.inclusion' d τ).symm)

private lemma res_surjective (M : ModZ) (n : ℕ) (U : Opens X) :
    Function.Surjective (res M n U) := by
  classical
  intro b
  let j := (TopCat.toSSet.map U.inclusion').app (op ⦋n⦌)
  have hj : Function.Injective j := by
    intro σ τ e
    apply (((Opens.toTopCat X).obj U).toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun t ↦ X.toSSetObjEquiv _ t x) e
  let v := Function.extend j (value (X := (Opens.toTopCat X).obj U) (M := M) (n := n) b)
    (fun _ ↦ 0)
  refine ⟨fromValues v, SSet.chainComplex_hom_ext fun σ ↦ ?_⟩
  exact (value_map U.inclusion' (fromValues v) σ).trans
    ((value_fromValues v (j σ)).trans (hj.extend_apply _ _ σ))

end Evaluation

section Gluing

open TopCat.Presheaf
variable {X : TopCat.{0}} {M : ModZ} {n : ℕ}

/-- The canonical map from ordinary cochains to sections on an open. -/
@[expose] public def sectionMap (M : ModZ) (n : ℕ) (U : Opens X) :
    (A).obj (C(X, M).X n) ⟶ (cochainSheaf X M n).obj.obj (op U) :=
  res M n U ≫ (toSheafify J(X) (cochains X M n)).app (op U)

private lemma sectionMap_res {U V : Opens X} (i : U ⟶ V) (c : C(X, M).X n) :
    (cochainSheaf X M n).obj.map i.op (sectionMap M n V c) = sectionMap M n U c := by
  have e := ConcreteCategory.congr_hom
    ((toSheafify J(X) (cochains X M n)).naturality i.op) (res M n V c)
  rw [ConcreteCategory.comp_apply, res_map] at e
  exact e.symm

private lemma local_eq {U : Opens X} (x : X) (hx : x ∈ U) (c d : C(X, M).X n)
    (he : sectionMap M n U c = sectionMap M n U d) :
    ∃ W : Opens X, x ∈ W ∧ res M n W c = res M n W d := by
  let F := cochains X M n
  let j := toSheafify J(X) F
  have := stalkFunctor_map_unit_toSheafify_isIso x Ab F
  have h : F.germ U x hx (res M n U c) = F.germ U x hx (res M n U d) := by
    apply (ConcreteCategory.bijective_of_isIso ((stalkFunctor Ab x).map j)).injective
    rw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply]
    exact congrArg (fun z ↦ TopCat.Presheaf.germ (sheafify J(X) F) U x hx z) he
  obtain ⟨W, hW, i, k, e⟩ := F.germ_eq x hx hx _ _ h
  exact ⟨W, hW, (res_map i c).symm.trans (e.trans (res_map k d))⟩

private lemma local_rep (V : Opens X) (s : (cochainSheaf X M n).obj.obj (op V)) (x : V) :
    ∃ (U : Opens X) (i : U ⟶ V) (c : C(X, M).X n), x.val ∈ U ∧
      sectionMap M n U c = (cochainSheaf X M n).obj.map i.op s := by
  let F := cochains X M n
  let j := toSheafify J(X) F
  have hj : TopCat.Presheaf.IsLocallySurjective j := by
    apply (locally_surjective_iff_surjective_on_stalks j).2
    intro y
    have := stalkFunctor_map_unit_toSheafify_isIso y Ab F
    exact (ConcreteCategory.bijective_of_isIso ((stalkFunctor Ab y).map j)).surjective
  obtain ⟨U, hi, ⟨b, hb⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff j).1 hj V s x.val x.property
  obtain ⟨c, rfl⟩ := res_surjective M n U b
  exact ⟨U, homOfLE hi, c, hx, hb⟩

/-- Shrink a locally finite refinement so every member meeting a sufficiently
small neighborhood of `x` has its original open containing `x`. -/
private lemma shrink {Y : Type} [TopologicalSpace Y] [ParacompactSpace Y] [NormalSpace Y]
    (U : Y → Set Y) (ho : ∀ i, IsOpen (U i)) (hm : ∀ i, i ∈ U i)
    (Q : Y → Y → Set Y) (hq : ∀ x i, x ∈ U i → Q x i ∈ 𝓝 x) :
    ∃ W : Y → Set Y, ∀ x : Y, ∃ N : Set Y, IsOpen N ∧ x ∈ N ∧
      (∃ i, N ⊆ W i) ∧ ∀ i, (N ∩ W i).Nonempty → N ⊆ Q x i := by
  obtain ⟨B, hB, hc, hf, hs⟩ := precise_refinement U ho
    (Set.iUnion_eq_univ_iff.mpr fun i ↦ ⟨i, hm i⟩)
  obtain ⟨W, hw, hwo, hwB⟩ := exists_iUnion_eq_closure_subset hB hf.point_finite hc
  have hfin := (hf.subset fun i ↦ subset_closure.trans (hwB i)).closure
  refine ⟨W, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp hw x
  have h : ∀ᶠ y in 𝓝 x, y ∈ W j ∧
      {i | y ∈ closure (W i)} ⊆ {i | x ∈ closure (W i)} ∧
      ∀ i ∈ {i | x ∈ closure (W i)}, y ∈ Q x i :=
    ((hwo j).eventually_mem hj).and ((hfin.eventually_subset (fun _ ↦ isClosed_closure) x).and
      (((hfin.point_finite x).eventually_all (p := fun i y ↦ y ∈ Q x i)).2
        fun i hi ↦ hq x i (hs i (hwB i hi))))
  obtain ⟨N, hN, hNo, hx⟩ := mem_nhds_iff.mp h
  refine ⟨N, hNo, hx, ⟨j, fun y hy ↦ (hN hy).1⟩, ?_⟩
  rintro i ⟨z, hz, hi⟩ y hy
  exact (hN hy).2.2 i ((hN hz).2.1 (show z ∈ closure (W i) from subset_closure hi))

private lemma glue (V : Opens X) [ParacompactSpace V] [NormalSpace V]
    (U : V → Opens X) (hu : ∀ x, x.val ∈ U x) (c : V → C(X, M).X n)
    (hc : ∀ x i : V, x.val ∈ U i →
      ∃ O : Opens X, x.val ∈ O ∧ res M n O (c x) = res M n O (c i)) :
    ∃ b : C(X, M).X n, ∀ x : V, ∃ O : Opens X, x.val ∈ O ∧ res M n O b = res M n O (c x) := by
  classical
  choose! Q hQ he using hc
  obtain ⟨W, hw⟩ := shrink (fun i ↦ Subtype.val ⁻¹' (U i : Set X))
    (fun i ↦ (U i).isOpen.preimage continuous_subtypeVal) hu
    (fun x i ↦ Subtype.val ⁻¹' ((Q x i : Set X) ∩ U i))
    (fun x i hi ↦ (((Q x i).isOpen.inter (U i).isOpen).preimage continuous_subtypeVal).mem_nhds ⟨hQ x i hi, hi⟩)
  let small (σ : (TopCat.toSSet.obj X) _⦋n⦌) (i : V) :=
    Set.range (X.toSSetObjEquiv _ σ) ⊆ Subtype.val '' W i
  let v (σ : (TopCat.toSSet.obj X) _⦋n⦌) :=
    if h : ∃ i, small σ i then value (c h.choose) σ else 0
  refine ⟨fromValues v, fun x ↦ ?_⟩
  obtain ⟨N, hNo, hx, ⟨j, hj⟩, hn⟩ := hw x
  let O : Opens X := ⟨Subtype.val '' N, V.isOpen.isOpenMap_subtypeVal _ hNo⟩
  refine ⟨O, ⟨x, hx, rfl⟩, (res_eq_iff _ _ _).2 fun σ hσ ↦ ?_⟩
  have h : ∃ i, small σ i := ⟨j, hσ.trans (Set.image_mono hj)⟩
  rw [value_fromValues, show v σ = value (c h.choose) σ from dite_eq_left h]
  have hmeet : (N ∩ W h.choose).Nonempty := by
    let t := X.toSSetObjEquiv _ σ (Convexity.StdSimplex.single 0)
    have ht : t ∈ Set.range (X.toSSetObjEquiv _ σ) := Set.mem_range_self _
    obtain ⟨y, hy, eq⟩ := hσ ht
    obtain ⟨z, hz, ez⟩ := h.choose_spec ht
    exact ⟨y, hy, (Subtype.ext (eq.trans ez.symm) : y = z).symm ▸ hz⟩
  have hi : x.val ∈ U h.choose := (hn h.choose hmeet hx).2
  apply ((res_eq_iff _ _ _).1 (he x h.choose hi) σ ?_).symm
  rintro t ht
  obtain ⟨z, hz, rfl⟩ := hσ ht
  exact (hn h.choose hmeet hz).1

/-- A section on a paracompact open has a representative on the whole space. -/
public theorem sectionMap_surjective (M : ModZ) (n : ℕ) (V : Opens X)
    [ParacompactSpace V] [NormalSpace V] : Function.Surjective (sectionMap M n V) := by
  intro s
  choose U i c hu hc using local_rep (M := M) (n := n) V s
  have h (x y : V) (hy : x.val ∈ U y) :
      ∃ O : Opens X, x.val ∈ O ∧ res M n O (c x) = res M n O (c y) := by
    let a := Opens.infLELeft (U x) (U y)
    let b := Opens.infLERight (U x) (U y)
    apply local_eq (U := U x ⊓ U y) x.val ⟨hu x, hy⟩
    rw [← sectionMap_res a, ← sectionMap_res b, hc, hc, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
  obtain ⟨d, hd⟩ := glue V U hu c h
  refine ⟨d, section_ext (cochainSheaf X M n) V _ s fun x hx ↦ ?_⟩
  let y : V := ⟨x, hx⟩
  obtain ⟨O, ho, he⟩ := hd y
  let F : P(X) := (cochainSheaf X M n).obj
  have eq : sectionMap M n O d = sectionMap M n O (c y) :=
    congrArg (fun z ↦ (toSheafify J(X) (cochains X M n)).app (op O) z) he
  have eg : F.germ O x ho (sectionMap M n O d) =
      F.germ O x ho (sectionMap M n O (c y)) := congrArg _ eq
  have aux (W : Opens X) (hw : x ∈ W) (b : C(X, M).X n) :
      F.germ O x ho (sectionMap M n O b) = F.germ W x hw (sectionMap M n W b) := by
    have hm : x ∈ O ⊓ W := ⟨ho, hw⟩
    rw [← F.germ_res_apply (Opens.infLELeft O W) x hm,
      ← F.germ_res_apply (Opens.infLERight O W) x hm]
    exact congrArg (fun z ↦ F.germ _ x hm z)
      ((sectionMap_res _ b).trans (sectionMap_res _ b).symm)
  rw [aux V hx, aux (U y) (hu y), hc] at eg
  exact eg.trans (F.germ_res_apply (i y) x (hu y) s)

end Gluing

/-- Topological hypotheses used for the comparison. The paracompactness
condition is required on opens because flasqueness concerns all restrictions. -/
public structure Good (X : TopCat.{0}) : Prop where
  t2 : T2Space X
  para : ∀ U : Opens X, ParacompactSpace U
  lc : LocallyContractibleSpace X

/-- Classical local contractibility suffices. No open contractible basis
is needed for this constructor. -/
public theorem Good.of_metrizable {X : TopCat.{0}} [MetrizableSpace X]
    (h : LocallyContractibleSpace X) : Good X where
  t2 := inferInstance
  para _ := by
    let := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  lc := h

private lemma small_open {X : TopCat.{0}} (hX : Good X)
    (x : X) (U : Opens X) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧ ((Opens.toTopCat X).map i).hom.Nullhomotopic := by
  obtain ⟨S, hs, hm, hn⟩ := hX.lc x U (U.isOpen.mem_nhds hx)
  obtain ⟨V, hv, ho, hxv⟩ := mem_nhds_iff.mp hm
  exact ⟨⟨V, ho⟩, homOfLE (hv.trans hs), hxv, hn.comp_left (ContinuousMap.inclusion hv)⟩

/-- Every restriction of the sheaf of cochains is surjective. -/
public theorem isFlasque {X : TopCat.{0}} (hX : Good X) (M : ModZ) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (X := X) (cochainSheaf X M n) := by
  have := hX.t2
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro s
  have := hX.para V.unop
  obtain ⟨c, rfl⟩ := sectionMap_surjective M n V.unop s
  exact ⟨sectionMap M n U.unop c, sectionMap_res i.unop c⟩

section Small

open TopCat.Presheaf

variable {X : TopCat.{0}} {M : ModZ} {n : ℕ}

private lemma section_zero_iff (c : C(X, M).X n) :
    sectionMap M n ⊤ c = 0 ↔ ∀ x : X, ∃ W : Opens X, x ∈ W ∧ res M n W c = 0 := by
  constructor
  · intro he x
    obtain ⟨W, hw, h⟩ := local_eq x (show x ∈ (⊤ : Opens X) from trivial) c 0
      (he.trans (map_zero _).symm)
    exact ⟨W, hw, h.trans (map_zero _)⟩
  · intro h
    refine section_ext (cochainSheaf X M n) ⊤ _ _ fun x hx ↦ ?_
    obtain ⟨W, hw, he⟩ := h x
    have hs : sectionMap M n W c = 0 := by
      exact (congrArg (fun z ↦ (toSheafify J(X) (cochains X M n)).app (op W) z) he).trans
        (map_zero _)
    let F : P(X) := (cochainSheaf X M n).obj
    rw [← F.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) x hw, map_zero]
    exact (congrArg (fun z ↦ F.germ W x hw z)
      ((sectionMap_res _ c).trans hs)).trans (map_zero _)

private lemma small_zero_iff (c : C(X, M).X n) (U : X → Opens X) :
    (SSet.cochainComplexMap (R := Zc) (k := ℤ) (M := M)
      (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι).f n c = 0 ↔
    ∀ i, res M n (U i) c = 0 := by
  let T := X.smallSingularSubcomplex (fun i ↦ (U i : Set X))
  let f := SSet.cochainComplexMap (R := Zc) (k := ℤ) (M := M) T.ι
  have eval (σ : (T : SSet) _⦋n⦌) :
      (T : SSet).ιChainComplex (R := Zc) σ ≫ f.f n c = value c σ.val := by
    unfold f value
    rw [SSet.cochainComplexMap_f_apply, SSet.ι_chainComplexMap_f_assoc]
    rfl
  have zero (σ : (TopCat.toSSet.obj X) _⦋n⦌) : value (M := M) 0 σ = 0 :=
    Limits.comp_zero
  constructor
  · intro h i
    refine Eq.trans ((res_eq_iff (U i) c 0).2 ?_) (map_zero _)
    intro σ hσ
    have ht : σ ∈ T.obj _ := (X.mem_smallSingularSubcomplex_iff _ _).2 ⟨i, hσ⟩
    have e := eval ⟨σ, ht⟩
    change f.f n c = 0 at h
    rw [h, Limits.comp_zero] at e
    exact e.symm.trans (zero σ).symm
  · intro h
    apply SSet.chainComplex_hom_ext
    intro σ
    obtain ⟨i, hi⟩ := (X.mem_smallSingularSubcomplex_iff _ _).1 σ.property
    have e := (res_eq_iff (U i) c 0).1 ((h i).trans (map_zero _).symm) σ.val hi
    exact (eval σ).trans (e.trans ((zero _).trans (Limits.comp_zero).symm))

/-- A single cover witnessing local vanishing gives a split restriction to
small cochains which is a homotopy equivalence. -/
private lemma small_witness (c : C(X, M).X n) (hc : sectionMap M n ⊤ c = 0) :
    ∃ (D : CochainComplex ModZ ℕ) (e : HomotopyEquiv C(X, M) D),
      e.inv ≫ e.hom = 𝟙 D ∧ e.hom.f n c = 0 ∧
      ∀ (i : ℕ) (b : C(X, M).X i), e.hom.f i b = 0 → sectionMap M i ⊤ b = 0 := by
  choose U hu he using (section_zero_iff c).1 hc
  let V := fun x ↦ (U x : Set X)
  have ho (x : X) : IsOpen (V x) := (U x).isOpen
  have hv : ⋃ x, V x = Set.univ := Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hu x⟩
  let r := TauCeti.smallSingularChainHomotopyEquiv Zc V ho hv
  have hr : r.hom ≫ r.inv = 𝟙 _ := by
    rw [show r.hom = _ from TauCeti.smallSingularChainHomotopyEquiv_hom Zc V ho hv]
    exact TauCeti.chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv Zc V ho hv
  refine ⟨_, r.linearYonedaFunctorMap ℤ M, ?_, ?_, ?_⟩
  · let L := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) ℤ M
    rw [HomotopyEquiv.linearYonedaFunctorMap_inv, HomotopyEquiv.linearYonedaFunctorMap_hom]
    change L.map r.inv.op ≫ L.map r.hom.op = 𝟙 _
    rw [← Functor.map_comp, ← op_comp, hr, op_id, CategoryTheory.Functor.map_id]
  · rw [HomotopyEquiv.linearYonedaFunctorMap_hom,
      show r.hom = _ from TauCeti.smallSingularChainHomotopyEquiv_hom Zc V ho hv]
    exact (small_zero_iff c U).2 he
  · intro i b h
    rw [HomotopyEquiv.linearYonedaFunctorMap_hom,
      show r.hom = _ from TauCeti.smallSingularChainHomotopyEquiv_hom Zc V ho hv] at h
    exact (section_zero_iff b).2 fun x ↦ ⟨U x, hu x, (small_zero_iff b U).1 h x⟩

/-- A singular cocycle with zero germs represents the zero class. -/
public theorem locallyZero_class (z : C(X, M).cycles n)
    (hz : sectionMap M n ⊤ (C(X, M).iCycles n z) = 0) : C(X, M).homologyπ n z = 0 := by
  obtain ⟨D, e, -, h, -⟩ := small_witness _ hz
  have he : cyclesMap e.hom n z = 0 := by
    apply D.moduleCat_iCycles_injective
    rw [moduleCat_iCycles_cyclesMap_apply, h, map_zero]
  apply (ConcreteCategory.bijective_of_isIso (e.toHomologyIso n).hom).injective
  change homologyMap e.hom n _ = homologyMap e.hom n 0
  rw [map_zero, ← ConcreteCategory.comp_apply, homologyπ_naturality,
    ConcreteCategory.comp_apply, he, map_zero]

/-- Acyclicity of the locally zero kernel in positive degrees. After taking
a primitive, subtract its projection to the small cochains for the same cover. -/
public theorem locallyZero_boundary (z : C(X, M).cycles (n+1))
    (hz : sectionMap M (n+1) ⊤ (C(X, M).iCycles (n+1) z) = 0) :
    ∃ b : C(X, M).X n, sectionMap M n ⊤ b = 0 ∧ C(X, M).toCycles n (n+1) b = z := by
  obtain ⟨D, e, hi, h, hzero⟩ := small_witness _ hz
  obtain ⟨a, ha⟩ := (C(X, M).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z).1
    (locallyZero_class z hz)
  refine ⟨a - e.inv.f n (e.hom.f n a), hzero n _ ?_, ?_⟩
  · rw [map_sub, ← ConcreteCategory.comp_apply, ← comp_f, hi, id_f,
      ConcreteCategory.id_apply, sub_self]
  · apply C(X, M).moduleCat_iCycles_injective
    have hd : C(X, M).d n (n+1) a = C(X, M).iCycles (n+1) z := by
      rw [← ha, ← ConcreteCategory.comp_apply, toCycles_i]
    rw [← ConcreteCategory.comp_apply, toCycles_i, map_sub, hd,
      ← ConcreteCategory.comp_apply, e.inv.comm, ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply (f := e.hom.f n), e.hom.comm, ConcreteCategory.comp_apply,
      hd, h, map_zero, sub_zero]

end Small

section Resolution

open TopCat.Presheaf

variable {X : TopCat.{0}} {M : ModZ} {n : ℕ}

private lemma onto_stalk (hX : Good X) {P Q : P(X)} (f : P ⟶ Q)
    (h : ∀ (U V : Opens X) (i : V ⟶ U), ((Opens.toTopCat X).map i).hom.Nullhomotopic →
      ∀ s : Q.obj (op U), ∃ b, f.app (op V) b = Q.map i.op s) (x : X) :
    Function.Surjective ((stalkFunctor Ab x).map f) := by
  intro t
  obtain ⟨U, hx, s, rfl⟩ := Q.exists_germ_eq t
  obtain ⟨V, i, hy, hv⟩ := small_open hX x U hx
  obtain ⟨b, hb⟩ := h U V i hv s
  refine ⟨P.germ V x hy b, ?_⟩
  rw [stalkFunctor_map_germ_apply, hb, germ_res_apply]

private lemma stalk_unit (P : P(X)) (x : X) :
    Function.Bijective ((stalkFunctor Ab x).map (toSheafify J(X) P)) := by
  have := stalkFunctor_map_unit_toSheafify_isIso x Ab P
  exact ConcreteCategory.bijective_of_isIso _

private lemma stalk_sq {P Q : P(X)} (f : P ⟶ Q) (x : X)
    (a : (stalkFunctor Ab x).obj P) :
    (stalkFunctor Ab x).map (sheafifyMap J(X) f)
        ((stalkFunctor Ab x).map (toSheafify J(X) P) a) =
      (stalkFunctor Ab x).map (toSheafify J(X) Q) ((stalkFunctor Ab x).map f a) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, toSheafify_naturality]

private lemma sheaf_epi (hX : Good X) {P Q : P(X)} (f : P ⟶ Q)
    (h : ∀ (U V : Opens X) (i : V ⟶ U), ((Opens.toTopCat X).map i).hom.Nullhomotopic →
      ∀ s : Q.obj (op U), ∃ b, f.app (op V) b = Q.map i.op s) :
    Epi (S(X).map f) := by
  let T : ShortComplex (TopCat.Sheaf Ab X) :=
    ShortComplex.mk (S(X).map f) (0 : _ ⟶ S(X).obj Q) (Limits.comp_zero)
  apply (T.exact_iff_epi rfl).1
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2
  intro x
  apply (ShortComplex.ab_exact_iff _).2
  intro t _
  obtain ⟨b, rfl⟩ := (stalk_unit Q x).surjective t
  obtain ⟨a, rfl⟩ := onto_stalk hX f h x b
  exact ⟨_, stalk_sq f x a⟩

private lemma exact_eval (T : ShortComplex (P(X)))
    (h : ∀ U, (T.map ((evaluation _ _).obj U)).Exact) : T.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  have hz := (ShortComplex.exact_iff_isZero_homology _).1 (h U)
  exact (IsZero.of_iso hz (T.mapHomologyIso ((evaluation _ _).obj U)).symm).eq_of_src _ _

/-- The coboundary kills the included cocycles. -/
public lemma incl_zero (X : TopCat.{0}) (M : ModZ) (n : ℕ) :
    incl X M n ≫ coboundary X M n = 0 := by
  apply NatTrans.ext
  funext U
  let K := C((Opens.toTopCat X).obj U.unop, M)
  have e : K.iCycles n ≫ K.toCycles n (n+1) = 0 := by
    apply (cancel_mono (K.iCycles (n+1))).mp
    rw [Category.assoc, toCycles_i, iCycles_d, Limits.zero_comp]
  exact ((A).map_comp _ _).symm.trans ((congrArg (A).map e).trans ((A).map_zero _ _))

/-- The short sequence of cocycles, cochains and cocycles in the next degree. -/
@[expose] public def sequence (X : TopCat.{0}) (M : ModZ) (n : ℕ) : ShortComplex Sh(X) :=
  (ShortComplex.mk (incl X M n) (coboundary X M n) (incl_zero X M n)).map S(X)

private lemma closed_exact (K : CochainComplex ModZ ℕ) (n : ℕ)
    (a : K.X n) (ha : K.toCycles n (n+1) a = 0) : ∃ z, K.iCycles n z = a := by
  have hd : K.d n (n+1) a = 0 := by
    rw [← toCycles_i, ConcreteCategory.comp_apply, ha, map_zero]
  exact ⟨K.moduleCatCyclesMk a (n+1) (by simp) hd, iCycles_moduleCatCyclesMk ..⟩

/-- Exactness of the resolution. Exactness in the middle already holds
on presheaves. Positive cohomology dies upon shrinking. -/
public theorem shortExact (hX : Good X) (M : ModZ) (n : ℕ) :
    (sequence X M n).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.Exact.map ?_ S(X)) ?_ ?_
  · apply exact_eval
    intro U
    apply (ShortComplex.ab_exact_iff _).2
    exact closed_exact C((Opens.toTopCat X).obj U.unop, M) n
  · have hi (U : (Opens X)ᵒᵖ) : Mono ((incl X M n).app U) :=
      (AddCommGrpCat.mono_iff_injective _).2
        (moduleCat_iCycles_injective C((Opens.toTopCat X).obj U.unop, M) n)
    have := NatTrans.mono_of_mono_app (incl X M n)
    exact (S(X)).map_mono (incl X M n)
  · apply sheaf_epi hX (coboundary X M n)
    intro U V i hi s
    let f := (Opens.toTopCat X).map i
    let g := TopCat.singularCochainComplexMap (R := Zc) (k := ℤ) (M := M) f
    let a : C((Opens.toTopCat X).obj U,M).cycles (n+1) := s
    apply (C((Opens.toTopCat X).obj V,M).moduleCat_homologyπ_eq_zero_iff (m := n)
      (n := n+1) (by simp) (cyclesMap g (n+1) a)).1
    have hz : homologyMap g (n+1) = 0 :=
      TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
        (R := Zc) (k := ℤ) (M := M) (f := f) hi (Nat.succ_ne_zero n)
    rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, hz, Limits.comp_zero]
    rfl

end Resolution

section Augmentation

open TopCat.Presheaf

variable {X : TopCat.{0}}

/-- Evaluation at the generator identifies coefficient morphisms with values. -/
@[expose] public def generator (M : ModZ) : (Zc ⟶ M) ≃+ M :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ M).toAddEquiv

/-- A coefficient considered as a constant singular zero-cocycle. -/
@[expose] public def constant (X : TopCat.{0}) (M : ModZ) :
    (A).obj M ⟶ (A).obj (C(X, M).cycles 0) :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ X.constSingularCocycle ℤ ((generator M).symm a)
      map_zero' := by
        apply C(X, M).moduleCat_iCycles_injective
        rw [TopCat.iCycles_constSingularCocycle, map_zero, map_zero]
        apply SSet.chainComplex_hom_ext
        intro σ
        rw [SSet.ιChainComplex_constCochain, Limits.comp_zero]
      map_add' := by
        intro a b
        apply C(X, M).moduleCat_iCycles_injective
        rw [map_add, TopCat.iCycles_constSingularCocycle, map_add,
          TopCat.iCycles_constSingularCocycle, TopCat.iCycles_constSingularCocycle]
        apply SSet.chainComplex_hom_ext
        intro σ
        rw [Preadditive.comp_add, SSet.ιChainComplex_constCochain,
          SSet.ιChainComplex_constCochain, SSet.ιChainComplex_constCochain] }

private lemma constant_map {Y : TopCat.{0}} (f : X ⟶ Y) (M : ModZ) (a : M) :
    cyclesMap (TopCat.singularCochainComplexMap f) 0 (Y.constSingularCocycle ℤ ((generator M).symm a)) =
      X.constSingularCocycle ℤ ((generator M).symm a) := by
  apply C(X, M).moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, TopCat.iCycles_constSingularCocycle,
    TopCat.iCycles_constSingularCocycle, TopCat.singularCochainComplexMap_f_apply]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_constCochain, SSet.ιChainComplex_constCochain]

/-- The presheaf augmentation, factored through zero-cocycles. -/
@[expose] public def aug (X : TopCat.{0}) (M : ModZ) :
    ((CategoryTheory.Functor.const _).obj ((A).obj M)) ⟶ cocycles X M 0 where
  app U := constant ((Opens.toTopCat X).obj U.unop) M
  naturality _ _ i := by
    apply AddCommGrpCat.ext
    intro a
    exact (constant_map ((Opens.toTopCat X).map i.unop) M a).symm

/-- The augmentation of the constant sheaf into the resolution. -/
@[expose] public def augmentation (X : TopCat.{0}) (M : ModZ) :
    (constantSheaf J(X) Ab).obj ((A).obj M) ⟶ cocycleSheaf X M 0 :=
  S(X).map (aug X M)

/-- Degree zero has no incoming boundaries. -/
public lemma zero_injective (K : CochainComplex ModZ ℕ) :
    Function.Injective (K.homologyπ 0) := by
  have := K.isIso_homologyπ 0 0 (by simp) (K.shape _ _ (by simp))
  exact (ConcreteCategory.bijective_of_isIso _).injective

private lemma constant_bijective (Y : TopCat.{0}) [ContractibleSpace Y] (M : ModZ) :
    Function.Bijective (constant Y M) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  let iso := (TauCeti.singularCohomologyPointZeroIso Zc ℤ M (TopCat.of Unit)).symm ≪≫
    e.singularCohomologyIso Zc ℤ M 0
  let h : (M → Y.singularCohomology Zc ℤ M 0) := iso.hom ∘ (generator M).symm
  have hb : Function.Bijective h :=
    (ConcreteCategory.bijective_of_isIso iso.hom).comp (generator M).symm.bijective
  have he (a : M) : h a = C(Y, M).homologyπ 0 (constant Y M a) := by
    dsimp only [h, iso, Function.comp_apply, Iso.trans_hom, Iso.symm_hom]
    rw [ConcreteCategory.comp_apply, TauCeti.singularCohomologyPointZeroIso_inv_apply,
      ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom,
      TopCat.singularCohomologyMap_homologyπ_constSingularCocycle]
    rfl
  constructor
  · intro a b hab
    apply hb.injective
    rw [he, he, hab]
  · intro z
    obtain ⟨a, ha⟩ := hb.surjective (C(Y, M).homologyπ 0 z)
    exact ⟨a, zero_injective _ ((he a).symm.trans ha)⟩

private lemma constant_injective (Y : TopCat.{0}) (y : Y) (M : ModZ) :
    Function.Injective (constant Y M) := by
  let p : TopCat.of Unit ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  intro a b he
  apply (constant_bijective (TopCat.of Unit) M).injective
  exact (constant_map p M a).symm.trans ((congrArg
    (fun z : C(Y,M).cycles 0 ↦ cyclesMap (TopCat.singularCochainComplexMap p) 0 z)
      he).trans (constant_map p M b))

private lemma constant_restrict {Y : TopCat.{0}} (f : X ⟶ Y) (hf : f.hom.Nullhomotopic)
    (M : ModZ) (s : C(Y,M).cycles 0) :
    ∃ a, constant X M a = cyclesMap (TopCat.singularCochainComplexMap f) 0 s := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let p : X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const _ ())
  let q : TopCat.of Unit ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  let g {Y₁ Y₂ : TopCat.{0}} (j : Y₁ ⟶ Y₂) :=
    TopCat.singularCochainComplexMap (R := Zc) (k := ℤ) (M := M) j
  obtain ⟨a, ha⟩ := (constant_bijective (TopCat.of Unit) M).surjective
    (cyclesMap (g q) 0 s)
  refine ⟨a, ?_⟩
  have e : cyclesMap (g (p ≫ q)) 0 s = cyclesMap (g f) 0 s := by
    apply zero_injective
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← homologyπ_naturality, ← homologyπ_naturality]
    exact congrArg (fun t ↦ (C(Y,M).homologyπ 0 ≫ t) s)
      (TopCat.Homotopy.congr_singularCohomologyMap (f := f) (g := p ≫ q) H Zc ℤ M 0).symm
  refine Eq.trans ?_ e
  unfold g
  rw [TopCat.singularCochainComplexMap_comp, cyclesMap_comp, ConcreteCategory.comp_apply]
  exact (constant_map p M a).symm.trans (congrArg
    (fun z : C(TopCat.of Unit,M).cycles 0 ↦ cyclesMap (TopCat.singularCochainComplexMap p) 0 z) ha)

/-- Local contractibility identifies the constant sheaf with the zero-cocycle sheaf. -/
public theorem augmentation_isIso (hX : Good X) (M : ModZ) : IsIso (augmentation X M) := by
  have hb : Opens.IsBasis (Set.ofPred fun U : Opens X ↦ Nonempty U : Set (Opens X)) := by
    apply Opens.isBasis_iff_nbhd.2
    intro U x hx
    exact ⟨U, ⟨⟨x, hx⟩⟩, hx, le_rfl⟩
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (X := X) _).2
  intro x
  let F : P(X) := (CategoryTheory.Functor.const _).obj ((A).obj M)
  have hi := stalkFunctor_map_injective_of_isBasis hb (α := aug X M)
    (fun U hu ↦ constant_injective (TopCat.of U) (Classical.choice hu) M) x
  have hs := onto_stalk hX (aug X M)
    (fun U V i h ↦ constant_restrict ((Opens.toTopCat X).map i) h M) x
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro s t
    obtain ⟨a, rfl⟩ := (stalk_unit F x).surjective s
    obtain ⟨b, rfl⟩ := (stalk_unit F x).surjective t
    intro ht
    have heq := (stalk_sq (aug X M) x a).symm.trans (ht.trans (stalk_sq (aug X M) x b))
    rw [hi ((stalk_unit _ x).injective heq)]
  · intro s
    obtain ⟨a, rfl⟩ := (stalk_unit (cocycles X M 0) x).surjective s
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨_, stalk_sq (aug X M) x b⟩

end Augmentation

section Global

variable {X : TopCat.{0}} {M : ModZ} {n : ℕ}

/-- The canonical map on global cocycles. -/
@[expose] public def cycleSection (X : TopCat.{0}) (M : ModZ) (n : ℕ) :
    (A).obj (C(X, M).cycles n) ⟶ (cocycleSheaf X M n).obj.obj (op ⊤) :=
  (A).map (cyclesMap (TopCat.singularCochainComplexMap (Opens.inclusionTopIso X).hom) n) ≫
    (toSheafify J(X) (cocycles X M n)).app (op ⊤)

/-- The sheafification map commutes with inclusion of cocycles. -/
public theorem cycleSection_incl (z : C(X, M).cycles n) :
    (sequence X M n).f.hom.app (op ⊤) (cycleSection X M n z) =
      sectionMap M n ⊤ (C(X, M).iCycles n z) := by
  let f := TopCat.singularCochainComplexMap (R := Zc) (k := ℤ) (M := M)
    (Opens.inclusionTopIso X).hom
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J(X) (incl X M n)) (op ⊤)) (cyclesMap f n z)
  refine e.symm.trans ?_
  exact congrArg (fun b ↦ (toSheafify J(X) (cochains X M n)).app (op ⊤) b)
    (moduleCat_iCycles_cyclesMap_apply _ _ f z)

private lemma toCycles_map {K L : CochainComplex ModZ ℕ} (f : K ⟶ L) (a : K.X n) :
    L.toCycles n (n+1) (f.f n a) = cyclesMap f (n+1) (K.toCycles n (n+1) a) := by
  apply L.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, ← ConcreteCategory.comp_apply, toCycles_i,
    ← ConcreteCategory.comp_apply, f.comm, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (f := K.toCycles n (n+1)), toCycles_i]

/-- The sheafification map commutes with the differential. -/
public theorem sectionMap_coboundary (a : C(X, M).X n) :
    (sequence X M n).g.hom.app (op ⊤) (sectionMap M n ⊤ a) =
      cycleSection X M (n+1) (C(X, M).toCycles n (n+1) a) := by
  let f := TopCat.singularCochainComplexMap (R := Zc) (k := ℤ) (M := M)
    (Opens.inclusionTopIso X).hom
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J(X) (coboundary X M n)) (op ⊤)) (f.f n a)
  exact e.symm.trans (congrArg (fun b ↦ (toSheafify J(X) (cocycles X M (n+1))).app (op ⊤) b)
    (toCycles_map f a))

/-- A global section of the cocycle sheaf has a representative which is
closed on all singular simplices, including those crossing the cover. -/
public theorem cycleSection_surjective (hX : Good X) (M : ModZ) (n : ℕ) :
    Function.Surjective (cycleSection X M n) := by
  have := hX.t2
  have := hX.para ⊤
  let T := sequence X M n
  have hf : Mono T.f := (shortExact hX M n).mono_f
  have hfi : Function.Injective (T.f.hom.app (op ⊤)) := by
    apply (AddCommGrpCat.mono_iff_injective _).1
    exact ((sheafSections J(X) Ab).obj (op ⊤)).map_mono T.f
  intro s
  obtain ⟨a, ha⟩ := sectionMap_surjective M n (⊤ : Opens X) (T.f.hom.app (op ⊤) s)
  let K := C(X, M)
  have he : cycleSection X M (n+1) (K.toCycles n (n+1) a) = 0 := by
    rw [← sectionMap_coboundary, ha]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f : T.X₁ ⟶ T.X₃ ↦ f.hom) T.zero)
      (op ⊤)) s
  have hz : sectionMap M (n+1) ⊤ (K.iCycles (n+1) (K.toCycles n (n+1) a)) = 0 := by
    rw [← cycleSection_incl, he]
    exact map_zero (ConcreteCategory.hom ((sequence X M (n+1)).f.hom.app (op ⊤)))
  obtain ⟨b, hb, hba⟩ := locallyZero_boundary _ hz
  obtain ⟨z, hz⟩ := closed_exact K n (a - b) (by rw [map_sub, hba, sub_self])
  refine ⟨z, hfi ?_⟩
  unfold T
  rw [cycleSection_incl, hz, map_sub, hb, sub_zero, ha]

end Global

section Vanishing

open Sheaf

variable {X : TopCat.{0}}

/-- A connecting morphism kills the image from the middle sheaf. -/
public lemma delta_map {T : ShortComplex Sh(X)} (h : T.ShortExact)
    (n : ℕ) (x : H.{0} T.X₂ n) : H.δ h n (n+1) rfl (H.map T.g n x) = 0 := by
  change (Abelian.Ext.comp x (Abelian.Ext.mk₀ T.g) (add_zero n)).comp h.extClass rfl = 0
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, h.comp_extClass, Abelian.Ext.comp_zero]

private lemma shift_flasque (T : ShortComplex Sh(X)) (hs : T.ShortExact)
    (_h₁ : TopCat.Sheaf.IsFlasque (X := X) T.X₁)
    (hi : Injective T.X₂) (n : ℕ)
    (ih : ∀ k, n = k+1 → Subsingleton (H.{0} T.X₃ (k+1))) :
    Subsingleton (H.{0} T.X₁ (n+1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hzero : Subsingleton (H.{0} T.X₂ (n+1)) := inferInstance
  obtain ⟨y, hy⟩ := H.longSequence_exact₁ hs x (hzero.elim _ _) (n₀ := n) rfl
  rw [← hy]
  cases n with
  | zero =>
    have hep := TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := X) (U := ⊤) (S := T) hs
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hep
      (H.equiv₀ T.X₃ isTerminalTop y)
    have e : H.map T.g 0 ((H.equiv₀ T.X₂ isTerminalTop).symm a) = y := by
      rw [H.equiv₀_symm_naturality, ha, AddEquiv.symm_apply_apply]
    rw [← e, delta_map hs]
  | succ k => rw [(ih k rfl).elim y 0, map_zero]

/-- Dimension shifting with an injective presentation. The quotient
is flasque and its sections lift, giving the first step of the induction. -/
private theorem flasque_vanishing (F : Sh(X)) (hf : TopCat.Sheaf.IsFlasque (X := X) F)
    (n : ℕ) : Subsingleton (H.{0} F (n+1)) := by
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    let I : InjectivePresentation F := Classical.arbitrary _
    let T := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hs : T.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have h₁ : TopCat.Sheaf.IsFlasque (X := X) T.X₁ := hf
    have hi : Injective T.X₂ := I.injective
    have h₂ : TopCat.Sheaf.IsFlasque (X := X) T.X₂ :=
      Stacks.Cohomology.AbelianVanishing.isFlasque_of_injective T.X₂
    have h₃ : TopCat.Sheaf.IsFlasque (X := X) T.X₃ :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (S := T) hs
    exact shift_flasque T hs h₁ hi n fun k hk ↦ ih k (hk.symm ▸ Nat.lt_succ_self k) _ h₃

/-- Higher sheaf cohomology of each term of the cochain resolution vanishes. -/
public theorem acyclic (hX : Good X) (M : ModZ) (n k : ℕ) :
    Subsingleton (H.{0} (cochainSheaf X M n) (k+1)) :=
  flasque_vanishing _ (isFlasque hX M n) k

end Vanishing

end Masullo.Complete.SingularSheafComparison
