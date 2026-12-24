module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Restriction
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Separable_Imports

/-!
# Étaleness on the locus of a separable equation

Adjoin a root in the finite module topology and then impose the
integrality of the inverse denominator by a rational localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric.Equation

open TauCeti Huber Polynomial CategoryTheory

section

variable {R A : Type} [CommRing R] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [IsHuberRing A] {S : Huber.Pair A}
  {F : R[X]} {i : R →+* S.plus}

private theorem root_presents (hm : F.Monic) (H : A[X]) (hH : H = F.map (S.plus.subtype.comp i))
    [TopologicalSpace (AdjoinRoot H)] [IsTopologicalRing (AdjoinRoot H)]
    [IsHuberRing (AdjoinRoot H)] {V : Huber.Pair (AdjoinRoot H)} (a : S.Hom V)
    (ha : a.IsFiniteEtale) (he : a.toRingHom = AdjoinRoot.of H) :
    ∃ y, Presents F 1 i a y := by
  have heq : F.eval₂ (a.toRingHom.comp (S.plus.subtype.comp i)) (AdjoinRoot.root H) = 0 := by
    rw [← eval₂_map, ← hH, he, AdjoinRoot.eval₂_root]
  have hy : AdjoinRoot.root H ∈ V.plus := by
    apply a.mem_plus_of_isIntegral
    let k := (a.toRingHom.comp (S.plus.subtype.comp i)).codRestrict
      (S.plus.map a.toRingHom) (fun x => ⟨i x, (i x).property, rfl⟩)
    refine ⟨F.map k, hm.map k, ?_⟩
    rw [eval₂_map]
    exact heq
  let y : V.plus := ⟨_, hy⟩
  refine ⟨y, ⟨⟨?_, by rw [eval₂_one]; exact isUnit_one⟩, ?_⟩⟩
  · apply (show Function.Injective V.plus.subtype from fun _ _ h => Subtype.ext h)
    rw [hom_eval₂, map_zero]
    exact heq
  intro E _ _ _ _ _ _ _ U b z hz
  have hr : H.eval₂ b.toRingHom z.val = 0 := by
    have h := congrArg U.plus.subtype hz.1
    rw [hom_eval₂, map_zero] at h
    rw [hH, eval₂_map]
    exact h
  let l := AdjoinRoot.lift b.toRingHom z.val hr
  have hl : l.comp a.toRingHom = b.toRingHom := by
    rw [he]
    exact RingHom.ext fun _ => AdjoinRoot.lift_of hr
  obtain ⟨m, hm'⟩ := ha.exists_hom b l hl
  have hm₁ : m.comp a = b := by
    apply Huber.Pair.Hom.ext
    rw [Huber.Pair.Hom.toRingHom_comp, hm', hl]
  have hm₂ : plus m y = z := by
    apply Subtype.ext
    rw [plus_apply, hm']
    exact AdjoinRoot.lift_root hr
  refine ⟨m, ⟨hm₁, hm₂⟩, fun k hk => Huber.Pair.Hom.ext (AdjoinRoot.ringHom_ext ?_ ?_)⟩
  · rw [← he, ← Huber.Pair.Hom.toRingHom_comp, ← Huber.Pair.Hom.toRingHom_comp, hk.1, hm₁]
  · exact congrArg Subtype.val (hk.2.trans hm₂.symm)

private theorem invert_denominator {W : Type} [CommRing W] [UniformSpace W] [IsUniformAddGroup W]
    [IsTopologicalRing W] [IsTateRing W] (Y : Chart W) {a : S.Hom Y.pair} {y : Y.pair.plus}
    (h : Presents F 1 i a y) (G : R[X]) :
    ∃ (t : W) (z : (Y.localizedPair t).plus),
      Presents F G i ((Y.restrictMap t).comp a) z := by
  let t := G.eval₂ ((plus a).comp i) y
  let r := Y.restrictMap t.val
  refine ⟨t.val, plus r y, ⟨(h.map r).1, ?_⟩, ?_⟩
  · rw [plus_comp, RingHom.comp_assoc, ← hom_eval₂]
    obtain ⟨w, hw, he⟩ := Y.exists_inverse t.val
    exact isUnit_iff_exists_inv'.mpr ⟨⟨w, Y.localized_le_plus _ hw⟩, Subtype.ext he⟩
  intro E _ _ _ _ _ _ _ U b z hz
  obtain ⟨l, ⟨hl, hlz⟩, -⟩ := h.lift b z ⟨hz.1, by rw [eval₂_one]; exact isUnit_one⟩
  have hu : IsUnit (plus l t) := by
    dsimp only [t]
    rw [hom_eval₂, ← RingHom.comp_assoc, ← plus_comp, hl, hlz]
    exact hz.2
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv'.mp hu
  obtain ⟨m, hm⟩ := Y.lift_inverse t.val l ⟨w, w.property, congrArg Subtype.val hw⟩
  refine ⟨m, ⟨?_, ?_⟩, fun k hk => Y.localized_ext t.val (h.hom_ext ?_ ?_)⟩
  · rw [← Huber.Pair.Hom.comp_assoc, hm, hl]
  · rw [← RingHom.comp_apply, ← plus_comp, hm, hlz]
  · rw [Huber.Pair.Hom.comp_assoc, hk.1, hm, hl]
  · rw [hm, hlz, plus_comp]
    exact hk.2

end

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] [IsStronglyNoetherian A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
  [CompleteSpace B] [T2Space B]
  {S : Huber.Pair A} {T : Huber.Pair B}
  {F G : R[X]} {i : R →+* S.plus} {f : S.Hom T} {x : T.plus}

private theorem etale_of_root (h : Presents F G i f x)
    (hs : IsSheafyForEveryPresentation S.plus) (ht : IsSheafyForEveryPresentation T.plus)
    {W : Type} [CommRing W] [UniformSpace W] [IsUniformAddGroup W]
    [IsTopologicalRing W] [IsTateRing W] [CompleteSpace W] [T2Space W]
    {V : Huber.Pair W} (a : S.Hom V) (ha : a.IsFiniteEtale)
    {y : V.plus} (hy : Presents F 1 i a y) :
    AdicSpace.IsEtaleLocalDescription (AdicSpace.comapOfPair hs ht f) := by
  have : IsStronglyNoetherian W :=
    ha.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  have hv := isSheafyForEveryPresentation_of_isStronglyNoetherian V.isRingOfIntegralElements
  obtain ⟨Q, hQ, -⟩ := hv.exists_compatible_isSheaf
  let Y : Chart W := ⟨V, Q, hQ⟩
  obtain ⟨t, z, hz⟩ := invert_denominator Y hy G
  apply h.transfer hz hs ht (Y.localized_sheafy t hv)
  rw [AdicSpace.comapOfPair_comp hs hv]
  have := Y.restrictMap_open t hv
  exact (AdicSpace.IsEtaleLocalDescription.of_isFiniteEtale
    (AdicSpace.isFiniteEtale_comapOfPair hs hv a ha)).isOpenImmersion_comp _

/-- A monic equation separable on the generic fibre gives an étale morphism,
also after imposing a bounded inverse for an arbitrary polynomial. -/
theorem Presents.isEtale_of_separable (h : Presents F G i f x)
    (hs : IsSheafyForEveryPresentation S.plus) (ht : IsSheafyForEveryPresentation T.plus)
    (hm : F.Monic) (hsep : (F.map (S.plus.subtype.comp i)).Separable) :
    AdicSpace.IsEtaleLocalDescription (AdicSpace.comapOfPair hs ht f) := by
  let H := F.map (S.plus.subtype.comp i)
  let W := AdjoinRoot H
  have hm' : H.Monic := hm.map _
  have : Module.Finite A W := hm'.finite_adjoinRoot
  have : Module.Free A W := hm'.free_adjoinRoot
  have : Algebra.Etale A W := hm'.etale_adjoinRoot_iff.mpr hsep
  let _ : TopologicalSpace W := moduleTopology A W
  have : IsModuleTopology A W := ⟨rfl⟩
  have : IsTopologicalRing W := IsModuleTopology.isTopologicalRing A W
  have : IsTateRing W := IsTateRing.of_isModuleTopology (A := A)
  let _ : UniformSpace W := IsTopologicalAddGroup.rightUniformSpace W
  have : IsUniformAddGroup W := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp (IsNaturallyComplete.of_projective (A := A) (M := W))
  let a := Huber.Pair.finiteAlgebra.algebraHom S W
  have ha := Huber.Pair.finiteAlgebra.isFiniteEtale_algebraHom S W
  have he : a.toRingHom = AdjoinRoot.of H :=
    (Huber.Pair.finiteAlgebra.algebraHom_toRingHom S W).trans (AdjoinRoot.algebraMap_eq H)
  obtain ⟨_, hy⟩ := root_presents (i := i) hm H rfl a ha he
  exact etale_of_root h hs ht a ha hy

end

end Masullo.Foundations.PrismaticSite.affineGeneric.Equation
