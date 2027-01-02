module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# Principal atlases as finite affine covers of the spectrum

Paper: Complete I.3.5.3.1, pp. 102–103. The sections on a finite intersection
agree over the base with the localization for any tuple listing its labels.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Opposite AlgebraicGeometry PrimeSpectrum
open Masullo.ADII.Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.ChartSite

variable (X : Atlas)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The principal affine cover of the
spectrum, with the original labels of the marked charts. -/
@[expose] def affineCover : FiniteAffines (smoothSpec.obj (op X.base)).obj where
  separated := inferInstanceAs (Spec X.base.obj).IsSeparated
  ι := X.cover.ι
  opens i := basicOpen (X.cover.piece i).a
  affine i := IsAffineOpen.Spec_basicOpen _
  covers := by
    intro y
    have h := iSup_basicOpen_eq_top_iff.mpr X.cover.spans
    exact TopologicalSpace.Opens.mem_iSup.mp (h.symm ▸
      (show (y : PrimeSpectrum X.base.obj) ∈ (⊤ : (Spec X.base.obj).Opens) from trivial))

section Geometry

private theorem le_inter (W : TopologicalSpace.Opens (PrimeSpectrum X.base.obj))
    (n : ℕ) (x : Fin (n + 1) → X.cover.ι) :
    W ≤ basicOpen (X.cover.inter n x).a ↔ ∀ i, W ≤ X.affineCover.opens (x i) := by
  induction n with
  | zero =>
    exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
  | succ n ih =>
    change W ≤ basicOpen ((X.cover.piece (x 0)).a *
      (X.cover.inter n (fun i => x i.succ)).a) ↔ _
    rw [basicOpen_mul, le_inf_iff, Fin.forall_fin_succ, ih]
    rfl

private theorem meet_eq (j : X.affineCover.intersections) {n : SimplexCategory}
    (x : Tuple.Label (X, n)) (h : j.val = Set.range x) :
    X.affineCover.meet j = basicOpen (Tuple.openPiece x).a := by
  apply le_antisymm
  · exact (X.le_inter _ n.len x).mpr fun i =>
      X.affineCover.meet_le j (h.symm ▸ Set.mem_range_self i)
  · apply X.affineCover.le_meet
    intro i hi
    obtain ⟨k, rfl⟩ := (show i ∈ Set.range x from h ▸ hi)
    exact (X.le_inter _ n.len x).mp le_rfl k

private theorem iso_over {A B C : smoothZ.FullSubcategory} (f : A ⟶ B) (g : A ⟶ C)
    [IsOpenImmersion (Spec.map f.hom)] [IsOpenImmersion (Spec.map g.hom)]
    (h : Set.range (Spec.map g.hom) = Set.range (Spec.map f.hom)) :
    ∃ e : B ≅ C, f ≫ e.hom = g := by
  let i : Scheme.Spec.obj (op C.obj) ≅ Scheme.Spec.obj (op B.obj) :=
    IsOpenImmersion.isoOfRangeEq (Spec.map g.hom) (Spec.map f.hom) h
  refine ⟨smoothZ.isoMk (Scheme.Spec.preimageIso i).unop, ?_⟩
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  change Spec.map (f.hom ≫ (Scheme.Spec.preimage i.hom).unop) = _
  rw [Spec.map_comp, ← Scheme.Spec_map, Functor.map_preimage]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private theorem epi_of_open {A B : smoothZ.FullSubcategory} (f : A ⟶ B)
    [IsOpenImmersion (Spec.map f.hom)] : Epi f where
  left_cancellation u v huv := by
    apply ObjectProperty.hom_ext
    apply Spec.map_injective
    apply (cancel_mono (Spec.map f.hom)).mp
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun k : A ⟶ _ => Spec.map k.hom) huv

private theorem restriction_spec (j : X.affineCover.intersections) :
    Spec.map (periodRestriction X.base X.affineCover j).hom =
      (X.affineCover.affine_meet j).fromSpec :=
  Spec.map_preimage (X.affineCover.affine_meet j).fromSpec

private theorem restriction_open (j : X.affineCover.intersections) :
    IsOpenImmersion (Spec.map (periodRestriction X.base X.affineCover j).hom) := by
  rw [X.restriction_spec]
  exact IsAffineOpen.isOpenImmersion_fromSpec (X.affineCover.affine_meet j)

end Geometry

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Sections on the intersection
identify with the tuple localization compatibly with restriction from the base. -/
theorem piece_exists (j : X.affineCover.intersections) {n : SimplexCategory}
    (x : Tuple.Label (X, n)) (h : j.val = Set.range x) :
    ∃ e : (rings (smoothSpec.obj (op X.base)) X.affineCover).obj j ≅ (Tuple.openPiece x).ring,
      periodRestriction X.base X.affineCover j ≫ e.hom = (Tuple.openPiece x).base := by
  have := X.restriction_open j
  have : IsOpenImmersion (Spec.map (Tuple.openPiece x).base.hom) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (Tuple.openPiece x).a
  apply iso_over
  rw [X.restriction_spec]
  refine Eq.trans ?_ (X.affineCover.affine_meet j).range_fromSpec.symm
  rw [X.meet_eq j x h]
  exact localization_away_comap_range (Localization.Away (Tuple.openPiece x).a)
    (Tuple.openPiece x).a

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Maps from the sections of
an intersection are determined by their composites with the base restriction. -/
theorem restriction_epi (j : X.affineCover.intersections) :
    Epi (periodRestriction X.base X.affineCover j) :=
  @epi_of_open _ _ _ (X.restriction_open j)

section Change

variable {X Y : Atlas}

private theorem piece_le {A B : smoothZ.FullSubcategory} {f : A ⟶ B}
    {P : Piece A} {Q : Piece B} (h : Piece.Over f P Q) :
    basicOpen Q.a ≤ (Spec.map f.hom) ⁻¹ᵁ basicOpen P.a := by
  have sq : Spec.map h.map.hom ≫ Spec.map P.base.hom =
      Spec.map Q.base.hom ≫ Spec.map f.hom := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun k : A ⟶ Q.ring => Spec.map k.hom) h.square
  have hP : Set.range (Spec.map P.base.hom) = (basicOpen P.a : Set (PrimeSpectrum A.obj)) :=
    localization_away_comap_range (Localization.Away P.a) P.a
  have hQ : Set.range (Spec.map Q.base.hom) = (basicOpen Q.a : Set (PrimeSpectrum B.obj)) :=
    localization_away_comap_range (Localization.Away Q.a) Q.a
  intro y hy
  obtain ⟨z, rfl⟩ := (show y ∈ Set.range (Spec.map Q.base.hom) from hQ.symm ▸ hy)
  apply Set.mem_of_mem_of_subset _ hP.le
  exact ⟨(Spec.map h.map.hom) z, congrArg (fun k : Spec Q.ring.obj ⟶ Spec A.obj => k z) sq⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A change of marked charts
refines the inverse image of the corresponding affine cover. -/
@[expose] def affineRefinement (f : X ⟶ Y) :
    Refinement Y.affineCover X.affineCover (Spec.map f.ring.hom) where
  idx := f.pick
  le i := by exact piece_le (f.restricts i)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The pullback on the actual
rings of sections, allowing an arbitrary inclusion over the base map. -/
@[expose] def sectionMap (f : X ⟶ Y) (j : X.affineCover.intersections)
    (k : Y.affineCover.intersections)
    (h : Y.affineCover.meet k ≤ (Spec.map f.ring.hom) ⁻¹ᵁ X.affineCover.meet j) :
    (rings (smoothSpec.obj (op X.base)) X.affineCover).obj j ⟶
      (rings (smoothSpec.obj (op Y.base)) Y.affineCover).obj k :=
  ObjectProperty.homMk ((Spec.map f.ring.hom).appLE _ _ h)

private theorem pullback_square {A B : CommRingCat.{0}} (f : A ⟶ B)
    {U : (Spec A).Opens} {V : (Spec B).Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ (Spec.map f) ⁻¹ᵁ U) :
    Spec.preimage hU.fromSpec ≫ (Spec.map f).appLE U V h = f ≫ Spec.preimage hV.fromSpec := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map f) hU hV h

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Pullback of sections between
any two compatible intersections commutes with restriction from the bases. -/
theorem restriction_square (f : X ⟶ Y) (j : X.affineCover.intersections)
    (k : Y.affineCover.intersections)
    (h : Y.affineCover.meet k ≤ (Spec.map f.ring.hom) ⁻¹ᵁ X.affineCover.meet j) :
    periodRestriction X.base X.affineCover j ≫ sectionMap f j k h =
      f.ring ≫ periodRestriction Y.base Y.affineCover k := by
  apply ObjectProperty.hom_ext
  exact pullback_square f.ring.hom (X.affineCover.affine_meet j) (Y.affineCover.affine_meet k) h

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The refinement map of the
finite affine descent diagram respects the base maps on every intersection. -/
theorem restriction_refinement (f : X ⟶ Y) (k : Y.affineCover.intersections) :
    periodRestriction X.base X.affineCover ((affineRefinement f).reindex.obj k) ≫
      ((affineRefinement f).ringMap (X := smoothSpec.obj (op Y.base))
        (Y := smoothSpec.obj (op X.base)) (smoothSpec.map f.ring.op)).app k =
      f.ring ≫ periodRestriction Y.base Y.affineCover k :=
  restriction_square f _ k ((affineRefinement f).meet_le k)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A restriction of marked tuple
pieces gives an inclusion of the underlying intersections over the base map. -/
theorem piece_inclusion (f : X ⟶ Y) {j : X.affineCover.intersections}
    {k : Y.affineCover.intersections} {n m : SimplexCategory}
    {x : Tuple.Label (X, n)} {y : Tuple.Label (Y, m)}
    (hx : j.val = Set.range x) (hy : k.val = Set.range y)
    (u : Piece.Over f.ring (Tuple.openPiece x) (Tuple.openPiece y)) :
    Y.affineCover.meet k ≤ (Spec.map f.ring.hom) ⁻¹ᵁ X.affineCover.meet j := by
  rw [X.meet_eq j x hx, Y.meet_eq k y hy]
  exact piece_le u

private theorem compare_square {A B C D E F : smoothZ.FullSubcategory}
    (a : A ⟶ C) (b : B ⟶ D) (c : A ⟶ E) (d : B ⟶ F)
    (f : A ⟶ B) (g : C ⟶ D) (u : E ⟶ F) (p : C ⟶ E) (q : D ⟶ F)
    [Epi a] (hg : a ≫ g = f ≫ b) (hu : c ≫ u = f ≫ d)
    (hp : a ≫ p = c) (hq : b ≫ q = d) : g ≫ q = p ≫ u := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, hg, Category.assoc, hq, ← Category.assoc, hp, hu]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Under the comparison isomorphisms,
pullback of sections is the marked localization map. This applies in particular
to the restrictions selected by simplicial operators. -/
theorem piece_square (f : X ⟶ Y) {j : X.affineCover.intersections}
    {k : Y.affineCover.intersections} {n m : SimplexCategory}
    {x : Tuple.Label (X, n)} {y : Tuple.Label (Y, m)}
    (hx : j.val = Set.range x) (hy : k.val = Set.range y)
    (u : Piece.Over f.ring (Tuple.openPiece x) (Tuple.openPiece y)) :
    sectionMap f j k (piece_inclusion f hx hy u) ≫ (Y.piece_exists k y hy).choose.hom =
      (X.piece_exists j x hx).choose.hom ≫ u.map := by
  have := X.restriction_epi j
  exact compare_square (periodRestriction X.base X.affineCover j)
    (periodRestriction Y.base Y.affineCover k) (Tuple.openPiece x).base (Tuple.openPiece y).base
    f.ring _ u.map _ _ (restriction_square f j k (piece_inclusion f hx hy u)) u.square
    (X.piece_exists j x hx).choose_spec (Y.piece_exists k y hy).choose_spec

end Change

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
