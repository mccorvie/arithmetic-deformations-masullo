module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Masullo.PartI.Chapter3.Periods.BettiFiniteness_MayerVietoris_Imports

/-!
# Finite generation by shrinking open covers

First fix the degree and work with the image of restriction across an inclusion
whose smaller set has closure in the larger one. For a union of two opens we
shrink the cover twice. The restrictions to the two intermediate opens have
finitely generated image by induction on the cover. The part they miss is
controlled by the connecting map. Naturality lets us apply induction on degree
to the inclusion of the smaller overlap into the intermediate overlap.

The overlap need not be contractible. Degree zero uses injectivity in place of
the connecting map, and the empty cover works in all degrees.
-/

noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits
local notation "Zc" => ModuleCat.of ℤ ℤ

section Linear

/-- Project the joint image of the two maps onto the first factor.
Its kernel is controlled by the image of the original kernel under the second map. -/
private lemma fg_composite {R : Type} [CommRing R] [IsNoetherianRing R]
    {D E F G : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module R D] [Module R E] [Module R F] [Module R G]
    (a : D →ₗ[R] E) (b : E →ₗ[R] F) (c : E →ₗ[R] G)
    (hb : (b.comp a).range.FG) (hc : (b.ker.map c).FG) :
    (c.comp a).range.FG := by
  let s := ((b.comp a).prod (c.comp a)).range
  have hs : s.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst R F G)
    · apply hb.of_le
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · apply (hc.map (LinearMap.inr R F G)).of_le
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      change b (a x) = 0 at hx
      refine ⟨c (a x), ⟨a x, hx, rfl⟩, Prod.ext ?_ rfl⟩
      exact hx.symm
  apply (hs.map (LinearMap.snd R F G)).of_le
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

end Linear

section Maps

private def pull {X Y : TopCat.{0}} (n : ℕ) (f : X ⟶ Y) :
    Y.singularCohomology Zc ℤ Zc n →ₗ[ℤ] X.singularCohomology Zc ℤ Zc n :=
  (TopCat.singularCohomologyMap f n).hom

private lemma pull_comp {X Y Z : TopCat.{0}} (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull n (f ≫ g) = (pull n f).comp (pull n g) := by
  rw [pull, TopCat.singularCohomologyMap_comp]
  rfl

private lemma fg_pull_factor {X Y Z T : TopCat.{0}} {n : ℕ}
    (f : X ⟶ Y) {g : Y ⟶ Z} (h : Z ⟶ T) (hg : (pull n g).range.FG)
    {φ : X ⟶ T} (e : f ≫ g ≫ h = φ) : (pull n φ).range.FG := by
  rw [← e, pull_comp, pull_comp, LinearMap.range_comp]
  exact Submodule.FG.map _ (hg.of_le (LinearMap.range_comp_le_range _ _))

private lemma finite_point (n : ℕ) :
    Module.Finite ℤ ((TopCat.of Unit).singularCohomology Zc ℤ Zc n) := by
  cases n with
  | zero =>
    let e : (Zc ⟶ Zc) ≃ₗ[ℤ] ℤ :=
      ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)
    exact Module.Finite.equiv
      ((TauCeti.singularCohomologyPointZeroIso Zc ℤ Zc
        (TopCat.of Unit)).toLinearEquiv.trans e).symm
  | succ n =>
    have := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularCohomology_point Zc ℤ Zc (TopCat.of Unit) (Nat.succ_ne_zero n))
    infer_instance

private lemma finite_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    Module.Finite ℤ ((TopCat.of X).singularCohomology Zc ℤ Zc n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  have := finite_point n
  exact Module.Finite.equiv (e.singularCohomologyIso Zc ℤ Zc n).toLinearEquiv

end Maps

section MayerVietoris

-- Keep the product action used by the Mayer–Vietoris restriction map.
attribute [local instance high] Prod.instModule

variable {X Y T : TopCat.{0}} {A B : Set X} {U V : Set Y}

private def overlap (f : X ⟶ Y) (hf : Set.MapsTo f A U) (hg : Set.MapsTo f B V) :
    TopCat.of ↥(A ∩ B) ⟶ TopCat.of ↥(U ∩ V) :=
  TopCat.ofHom ⟨(hf.inter_inter hg).restrict, f.hom.continuous.restrict (hf.inter_inter hg)⟩

private lemma fg_kernel (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (f : X ⟶ Y) (hf : Set.MapsTo f A U) (hg : Set.MapsTo f B V) (n : ℕ)
    (h : ∀ k, k + 1 = n → (pull k (overlap f hf hg)).range.FG) :
    ((TopCat.singularCohomologyMayerVietorisToProd Zc ℤ Zc U V n).ker.map (pull n f)).FG := by
  cases n with
  | zero =>
    have hi := TopCat.singularCohomologyMayerVietorisToProd_zero_injective Zc ℤ Zc hU hV hUV
    rw [LinearMap.ker_eq_bot.mpr hi, Submodule.map_bot]
    exact Submodule.fg_bot
  | succ k =>
    let δ := TopCat.singularCohomologyMayerVietorisδ Zc ℤ Zc hA hB hAB k (k + 1)
    have he := TopCat.exact_singularCohomologyMayerVietorisδ_toProd Zc ℤ Zc hU hV hUV k (k + 1)
    have hn := TopCat.singularCohomologyMayerVietorisδ_naturality Zc ℤ Zc hA hB hAB
      hU hV hUV f hf hg k (k + 1)
    apply ((h k rfl).map δ.hom).of_le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (he x).mp hx
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hn.symm) z

private lemma fg_parts (U V : Set Y) (g : Y ⟶ T) (n : ℕ)
    (hU : (pull n (TopCat.ofHom (ContinuousMap.subtypeVal U) ≫ g)).range.FG)
    (hV : (pull n (TopCat.ofHom (ContinuousMap.subtypeVal V) ≫ g)).range.FG) :
    ((TopCat.singularCohomologyMayerVietorisToProd Zc ℤ Zc U V n).comp (pull n g)).range.FG := by
  rw [pull_comp] at hU hV
  apply (hU.prod hV).of_le
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.comp_apply, TopCat.singularCohomologyMayerVietorisToProd_apply]
  exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩

private lemma fg_mv (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (f : X ⟶ Y) (hf : Set.MapsTo f A U) (hg : Set.MapsTo f B V)
    (g : Y ⟶ T) (n : ℕ)
    (hl : (pull n (TopCat.ofHom (ContinuousMap.subtypeVal U) ≫ g)).range.FG)
    (hr : (pull n (TopCat.ofHom (ContinuousMap.subtypeVal V) ≫ g)).range.FG)
    (h : ∀ k, k + 1 = n → (pull k (overlap f hf hg)).range.FG) :
    (pull n (f ≫ g)).range.FG := by
  rw [pull_comp]
  exact fg_composite _ _ _ (fg_parts U V g n hl hr)
    (fg_kernel hA hB hAB hU hV hUV f hf hg n h)

end MayerVietoris

section Shrinking

variable {X : Type} [TopologicalSpace X]

private def FiniteOn (n : ℕ) (W : Set X) : Prop :=
  ∀ (V : Set X) (h : closure V ⊆ W),
    (pull n (TopCat.ofHom (ContinuousMap.inclusion (subset_closure.trans h)))).range.FG

private lemma shrink_pair [NormalSpace X] {K A B : Set X} (hK : IsClosed K)
    (hA : IsOpen A) (hB : IsOpen B) (h : K ⊆ A ∪ B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ closure U ⊆ A ∧ closure V ⊆ B ∧ K ⊆ U ∪ V := by
  obtain ⟨U, hU, hu, hu'⟩ := normal_exists_closure_subset (hK.sdiff hB) hA
    (fun _ hx ↦ (h hx.1).resolve_right hx.2)
  obtain ⟨V, hV, hv, hv'⟩ := normal_exists_closure_subset (hK.sdiff hU) hB
    (fun _ hx ↦ by_contra fun hn ↦ hx.2 (hu ⟨hx.1, hn⟩))
  exact ⟨U, V, hU, hV, hu', hv', fun _ hx ↦ or_iff_not_imp_left.mpr fun hn ↦ hv ⟨hx, hn⟩⟩

private def project {W : Set X} (U : Set X) :
    TopCat.of ↥((Subtype.val : W → X) ⁻¹' U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

private def liftIntersection {W A B : Set X} (h : A ⊆ W) :
    TopCat.of ↥(A ∩ B) ⟶
      TopCat.of ↥(((Subtype.val : W → X) ⁻¹' A) ∩ (Subtype.val ⁻¹' B)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, h x.property.1⟩, x.property⟩,
    (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩

private lemma cover_trace {K A B : Set X} (h : K ⊆ A ∪ B) :
    (Subtype.val : K → X) ⁻¹' A ∪ Subtype.val ⁻¹' B = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ h x.property

/-- For the nested covers by S, T and U, V, apply Mayer–Vietoris to the map
from K to the intermediate union. This allows K to be an arbitrary subset. -/
private lemma union_step {A B U V S T K : Set X} {n : ℕ}
    (hprev : ∀ k, k + 1 = n → ∀ W : Set X, IsOpen W → FiniteOn k W)
    (ha : FiniteOn n A) (hb : FiniteOn n B)
    (hU : IsOpen U) (hV : IsOpen V) (hu : closure U ⊆ A) (hv : closure V ⊆ B)
    (hS : IsOpen S) (hT : IsOpen T) (hs : closure S ⊆ U) (ht : closure T ⊆ V)
    (hK : K ⊆ S ∪ T) (h : K ⊆ A ∪ B) :
    (pull n (TopCat.ofHom (ContinuousMap.inclusion h))).range.FG := by
  have h₁ := Set.union_subset_union (subset_closure.trans hs) (subset_closure.trans ht)
  have h₂ := Set.union_subset_union (subset_closure.trans hu) (subset_closure.trans hv)
  let f := TopCat.ofHom (ContinuousMap.inclusion (hK.trans h₁))
  let g := TopCat.ofHom (ContinuousMap.inclusion h₂)
  have hf : Set.MapsTo f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' U) :=
    fun _ h ↦ hs (subset_closure h)
  have hg : Set.MapsTo f (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' V) :=
    fun _ h ↦ ht (subset_closure h)
  change (pull n (f ≫ g)).range.FG
  apply fg_mv (hS.preimage continuous_subtypeVal) (hT.preimage continuous_subtypeVal)
    (cover_trace hK) (hU.preimage continuous_subtypeVal) (hV.preimage continuous_subtypeVal)
    (cover_trace Set.Subset.rfl) f hf hg g
  · exact fg_pull_factor (project (W := U ∪ V) U)
      (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_union_left (s := A) (t := B))))
      (ha U hu) (by ext; rfl)
  · exact fg_pull_factor (project (W := U ∪ V) V)
      (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_union_right (s := A) (t := B))))
      (hb V hv) (by ext; rfl)
  · intro k hk
    have hi : closure (S ∩ T) ⊆ U ∩ V :=
      Set.Subset.trans closure_inter_subset (Set.inter_subset_inter hs ht)
    exact fg_pull_factor (project (W := K) (S ∩ T))
      (liftIntersection (B := V) Set.subset_union_left) (hprev k hk _ (hU.inter hV) _ hi)
      (by ext; rfl)

private lemma finiteOn_union [NormalSpace X] {n : ℕ}
    (hprev : ∀ k, k + 1 = n → ∀ W : Set X, IsOpen W → FiniteOn k W)
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (ha : FiniteOn n A) (hb : FiniteOn n B) :
    FiniteOn n (A ∪ B) := by
  intro K hK
  obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := shrink_pair isClosed_closure hA hB hK
  obtain ⟨S, T, hS, hT, hs, ht, hST⟩ := shrink_pair isClosed_closure hU hV hUV
  exact union_step hprev ha hb hU hV hu hv hS hT hs ht (subset_closure.trans hST)
    (subset_closure.trans hK)

end Shrinking

section Cover

variable {X : Type} [TopologicalSpace X]

private lemma finiteOn_of_finite {W : Set X} {n : ℕ}
    (h : Module.Finite ℤ ((TopCat.of W).singularCohomology Zc ℤ Zc n)) : FiniteOn n W :=
  fun _ _ ↦ Submodule.fg_range _

private lemma finiteOn_cover [NormalSpace X] {n : ℕ}
    (hprev : ∀ k, k + 1 = n → ∀ W : Set X, IsOpen W → FiniteOn k W)
    {ι : Type} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, ContractibleSpace ↥(U i)) (s : Finset ι) :
    FiniteOn n (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    apply finiteOn_of_finite
    have := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularCohomology_of_isEmpty Zc ℤ Zc (TopCat.of ↥(∅ : Set X)) n)
    infer_instance
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact finiteOn_union hprev (ho i) (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j)
      (finiteOn_of_finite (finite_contractible ↥(U i) n)) ih

private lemma finiteOn_open [CompactSpace X] [T2Space X]
    (basis : ∀ (W : Set X), IsOpen W → ∀ x ∈ W,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ContractibleSpace U)
    (n : ℕ) : ∀ W : Set X, IsOpen W → FiniteOn n W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hW V hV
    have hprev : ∀ k, k + 1 = n → ∀ W : Set X, IsOpen W → FiniteOn k W :=
      fun k hk ↦ ih k (by omega)
    choose U ho hm hs hc using fun x : W ↦ basis W hW x x.property
    obtain ⟨s, hsub⟩ := isClosed_closure.isCompact.elim_finite_subcover U ho
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hV hx⟩, hm _⟩)
    have hle : (⋃ i ∈ s, U i) ⊆ W :=
      Set.iUnion_subset fun i ↦ Set.iUnion_subset fun _ ↦ hs i
    exact fg_pull_factor (𝟙 (TopCat.of V)) (TopCat.ofHom (ContinuousMap.inclusion hle))
      (finiteOn_cover hprev U ho hc s V hsub) (by ext; rfl)

/-- In a compact Hausdorff space with a basis of contractible opens, restriction
from an open set to any subset whose closure it contains has finitely generated
image in integral singular cohomology. -/
public theorem fg_range_singularCohomology_restriction [CompactSpace X] [T2Space X]
    (basis : ∀ (W : Set X), IsOpen W → ∀ x ∈ W,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ContractibleSpace U)
    (n : ℕ) {V W : Set X} (hW : IsOpen W) (h : closure V ⊆ W) :
    (TopCat.singularCohomologyMap (R := Zc) (k := ℤ) (M := Zc)
      (TopCat.ofHom (ContinuousMap.inclusion (subset_closure.trans h))) n).hom.range.FG :=
  finiteOn_open basis n W hW V h

/-- Integral singular cohomology of a compact Hausdorff space with a basis of
contractible open sets is finitely generated in every degree. -/
public theorem finite_singularCohomology_of_contractible_basis [CompactSpace X] [T2Space X]
    (basis : ∀ (W : Set X), IsOpen W → ∀ x ∈ W,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ContractibleSpace U)
    (n : ℕ) : Module.Finite ℤ ((TopCat.of X).singularCohomology Zc ℤ Zc n) := by
  have h := finiteOn_open basis n Set.univ isOpen_univ Set.univ (Set.subset_univ _)
  have hi : (pull n (𝟙 (TopCat.of X))).range.FG :=
    fg_pull_factor (TopCat.ofHom (Homeomorph.Set.univ X).symm.toContinuousMap)
      (TopCat.ofHom (Homeomorph.Set.univ X).toContinuousMap) h (by ext; rfl)
  rw [pull, TopCat.singularCohomologyMap_id, ModuleCat.hom_id, LinearMap.range_id] at hi
  exact ⟨hi⟩

end Cover

end Masullo.ADI.Scholze
