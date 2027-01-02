module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Ordinal
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Transport

/-!
# Scalar extension of totalized algebras

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
For a given levelwise comparison, the reindexed cochain criterion
ensures that extension takes every limit cone for the input diagram
to a limit cone. The induced arrow is formed inside the algebra category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet SSet.HomotopyCategory TauCeti
open Holim Holim.OrdinalResolution SectionLimit CAlgEndpoint AlgebraTotalization DiscreteResolution
open Masullo.ADIV.PrimeComparison
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory modAdditive HasDerivedCategory.standard

section Transport

variable {X Y K : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
  {c d : join Δ[0] K ⟶ X}

private theorem preserve_same (f : X ⟶ Y) (hc : IsLimitCone c) (hd : IsLimitCone d)
    (he : join.inr _ _ ≫ c = join.inr _ _ ≫ d)
    (h : IsLimitCone (c ≫ f)) : IsLimitCone (d ≫ f) := by
  obtain ⟨x, hx, hxv⟩ := (isLimitCone_iff_exists he).mp hc
  obtain ⟨y, hy, hyv⟩ := (isLimitCone_iff_exists rfl).mp hd
  let q := join.inr _ _ ≫ d
  let p := slice.map (𝟙 K) f (Category.id_comp (q ≫ f))
  have hp (u : (slice q) _⦋0⦌) : (slice.objEquiv (p.app _ u)).val = (slice.objEquiv u).val ≫ f := by
    rw [show p = slice.map _ _ _ from rfl, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  have hi : slice.IsLimit (q ≫ f) (p.app _ x) := by
    rw [← isLimitCone_objEquiv, hp, hxv]
    exact h
  have hj : slice.IsLimit (q ≫ f) (p.app _ y) := isLimit_map_of_isLimit f hx hi hy
  rwa [← isLimitCone_objEquiv, hp, hyv] at hj

/-- Transport preservation along a coherent equivalence of diagrams. -/
theorem preserve_of_alike (f : X ⟶ Y) (hc : IsLimitCone c) (hd : IsLimitCone d)
    (he : Alike (join.inr _ _ ≫ c) (join.inr _ _ ≫ d))
    (h : IsLimitCone (c ≫ f)) : IsLimitCone (d ≫ f) := by
  obtain ⟨t, ht⟩ := he.exists_comparison
  obtain ⟨z, hz, s, hl, hs, -⟩ := ht.exists_isLimitCone hc
  obtain ⟨a, ha, -⟩ := comparison_iff.mp hs
  have b : Alike c z := ⟨@asIso _ _ _ _ a ha⟩
  exact preserve_same f hl hd hz ((b.post f).related.isLimitCone_iff.mp h)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

open MonoidalCategory CechLimit

/-- Extension of the given diagram edge to a cylinder on the cone, followed
by an edge in the slice over the target diagram. The composite on apices
is the specified arrow. -/
@[expose] def Induced (c d : join Δ[0] K ⟶ X)
    (e : Edge pt(join.inr _ _ ≫ c) pt(join.inr _ _ ≫ d))
    (a : Edge (c.app _ (joinApex K)) (d.app _ (joinApex K))) : Prop :=
  ∃ (H : Δ[1] ⊗ join Δ[0] K ⟶ X) (h₀ : atEnd 0 _ ≫ H = c),
    Δ[1] ◁ join.inr _ _ ≫ H = cylinder e ∧ Invertible H ∧
    ∃ (τ : join Δ[1] K ⟶ X)
      (b : Edge ((atEnd 1 _ ≫ H).app _ (joinApex K)) (d.app _ (joinApex K))),
      join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ = atEnd 1 _ ≫ H ∧
      join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ = d ∧
      b.edge = SSet.yonedaEquiv (join.inl Δ[1] K ≫ τ) ∧
      homMk a = homMk (trackEdge H h₀ rfl (joinApex K)) ≫ homMk b

/-- An equivalence of cone points obtained by extending the prescribed
base comparison to a limit cone and using terminality over the target. -/
theorem compare_limits (hc : IsLimitCone c) (hd : IsLimitCone d)
    (e : Edge pt(join.inr _ _ ≫ c) pt(join.inr _ _ ≫ d)) (he : e.IsEquivalence) :
    ∃ a : Edge (c.app _ (joinApex K)) (d.app _ (joinApex K)), a.IsEquivalence ∧
      Induced c d e a ∧ ∀ k : K _⦋0⦌, homMk a ≫ homMk ((joinLeg k).map d) =
        homMk ((joinLeg k).map c) ≫ componentsOf (homMk e) k := by
  obtain ⟨H, hH, h₀, hiH, hz⟩ := extend_cone e he c rfl
  let z := atEnd 1 _ ≫ H
  have alike : Alike c z := h₀ ▸ hiH.alike
  have hl := alike.related.isLimitCone_iff.mp hc
  let u : Components c z := fun x => homMk (trackEdge H h₀ rfl x)
  have hu : Comparison c z u := ⟨H, h₀, rfl, hiH, fun _ => rfl⟩
  have ht (k : K _⦋0⦌) : componentsOf (homMk e) k = u ((join.inr _ _).app _ k) ≫
      eqToHom (congrArg (fun g : K ⟶ X => HomotopyCategory.mk (g.app _ k)) hz) := by
    let v := trackEdge (cylinder e) (cylinder_left e) (cylinder_right e) k
    rw [componentsOf_homMk e k v (cylinder_track e k)]
    have hv := congrArg (fun g : K ⟶ X => g.app _ k) hz
    have ha := homMk_cast rfl hv (trackEdge H h₀ rfl ((join.inr _ _).app _ k)) v
      ((track_whisker _ H k).symm.trans (congrArg (track · k) hH))
    rw [eqToHom_refl, Category.id_comp] at ha
    exact ha.symm
  obtain ⟨x, hx, hxv⟩ := (isLimitCone_iff_exists rfl).mp hl
  obtain ⟨y, hy, hyv⟩ := (isLimitCone_iff_exists hz.symm).mp hd
  obtain ⟨s⟩ := hy.nonempty_edge x
  have hiS := hx.isEquivalence hy s
  let τ := (slice.objEquiv s.edge).val
  have h₁ : join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ = z :=
    ((slice.objEquiv_map_coe _ _).symm.trans
      (congrArg (fun w => (slice.objEquiv w).val) s.src_eq)).trans hxv
  have h₂ : join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ = d :=
    ((slice.objEquiv_map_coe _ _).symm.trans
      (congrArg (fun w => (slice.objEquiv w).val) s.tgt_eq)).trans hyv
  obtain ⟨b, hb, hs⟩ := cylinder_leg τ h₁ h₂ hz
  have bi := ((Edge.isEquivalence_iff_of_edge_eq (e := b)
    (e' := s.map (slice.π _)) (hb.trans (slice.π_app s.edge).symm)).mpr
      (hiS.map (slice.π _))).isIso_homotopyCategoryHomMk
  have hi := hu.isIso (joinApex K)
  obtain ⟨a, ha⟩ := homMk_surjective (u (joinApex K) ≫ homMk b)
  refine ⟨a, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [ha]; infer_instance), ⟨H, h₀, hH, hiH, τ, b, h₁, h₂, hb, ha⟩, fun k => ?_⟩
  rw [ha, Category.assoc, ht, ← Category.assoc (homMk ((joinLeg k).map c)), hu.natural (joinLeg k),
    Category.assoc, hs k]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Transport

section Totalization

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "M" R:max => (ModuleCat R : Type 1)
local notation "E" => (ModuleCat.extendScalars φ : (M R) ⥤ (M S))
local notation "U" R:max => DiscreteResolution.underlying (CommRingCat.of R)
local notation "K" => nerve (ULift SimplexCategory : Type 1)
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "AC" R:max => affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (M R)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "A" R:max => TotalLoc.derivedAlgebras R
local notation "D" R:max Z:max => cosimplicialDiagram (CommRingCat.of R) Z

/-- Paper: Complete I.1.6.4.3, p. 46. Interchange for an individual
diagram, with a test on the alternating complexes of its reindexings. -/
theorem preserves_totalization (e : Z ⋙ U R ⋙ E ≅ W ⋙ U S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((reindex Z).obj i))))
    (c : join Δ[0] K ⟶ (A R).obj)
    (hc : join.inr _ _ ≫ c = D R Z) (hl : IsLimitCone c) : IsLimitCone (c ≫ extend φ) := by
  have := (A R).property
  have := (A S).property
  refine preserve_of_alike (extend φ) (algebra_limit Z) hl ?_ (ordinal_limit φ Z W e h)
  rw [hc]
  exact ordinal_base Z

/-- Return the coherent edge *on the given cones*, with the edge on
levels and the commuting square for every projection. -/
theorem compare_totalizations (e : Z ⋙ U R ⋙ E ≅ W ⋙ U S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((reindex Z).obj i))))
    (c : join Δ[0] K ⟶ (A R).obj) (d : join Δ[0] K ⟶ (A S).obj)
    (hc : join.inr _ _ ≫ c = D R Z) (hd : join.inr _ _ ≫ d = D S W)
    (hl : IsLimitCone c) (hm : IsLimitCone d)
    (b : Edge pt((D R Z) ≫ extend φ) pt(D S W)) (hb : b.IsEquivalence) :
    ∃ a : Edge ((extend φ).app _ (c.app _ (joinApex K))) (d.app _ (joinApex K)),
      a.IsEquivalence ∧ ∃ v : Edge pt(join.inr _ _ ≫ c ≫ extend φ) pt(join.inr _ _ ≫ d),
        v.edge = b.edge ∧ Induced (c ≫ extend φ) d v a ∧ ∀ k : (K) _⦋0⦌, homMk a ≫ homMk ((joinLeg k).map d) =
          homMk ((joinLeg k).map (c ≫ extend φ)) ≫ componentsOf (homMk v) k := by
  have := (A S).property
  have hs : join.inr _ _ ≫ c ≫ extend φ = (D R Z) ≫ extend φ := by rw [← Category.assoc, hc]
  let v := b.ofEq (congrArg (ihomObj₀Equiv _ _).symm hs.symm)
    (congrArg (ihomObj₀Equiv _ _).symm hd.symm)
  obtain ⟨a, ha, ht⟩ := compare_limits (preserves_totalization φ Z W e h c hc hl) hm v
    ((Edge.isEquivalence_ofEq_iff _ _).mpr hb)
  exact ⟨a, ha, v, rfl, ht⟩

end Totalization

end Masullo.Complete.EInfinity.AlgebraScalar
