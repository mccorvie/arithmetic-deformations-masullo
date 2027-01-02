module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Projection

/-!
# Principal covers over a finite diagram of smooth rings

Paper: Complete I.3.5.3.2, p. 103. A label over a vertex remembers the
choices over all its predecessors. We refine each piece by the already
constructed pieces over strict predecessors. The same construction with
paired labels compares two systems over a map of diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical

variable {I : Type} [PartialOrder I] {R S : I ⥤ smoothZ.FullSubcategory}

/-- Principal covers with strictly composable selections above a diagram. -/
structure CoverDiagram (R : I ⥤ smoothZ.FullSubcategory) where
  cover (i : I) : Cover (R.obj i)
  pick {i j : I} (f : i ⟶ j) : (cover j).ι → (cover i).ι
  ident (i : I) (x : (cover i).ι) : pick (𝟙 i) x = x
  comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (x : (cover k).ι) :
    pick (f ≫ g) x = pick f (pick g x)
  respects {i j : I} (f : i ⟶ j) (x : (cover j).ι) :
    Piece.Over (R.map f) ((cover i).piece (pick f x)) ((cover j).piece x)

namespace CoverDiagram

/-- The actual diagram of marked atlases, for use with tuple incidence. -/
@[expose] def atlas (A : CoverDiagram R) : I ⥤ Atlas where
  obj i := ⟨R.obj i, A.cover i⟩
  map f := ⟨R.map f, A.pick f, A.respects f⟩
  map_id i := Atlas.ext (R.map_id i) (A.ident i)
  map_comp f g := Atlas.ext (R.map_comp f g) (A.comp f g)

theorem underlying (A : CoverDiagram R) : A.atlas ⋙ Atlas.underlying = R := rfl

/-- Selection of parents, commuting with all the internal selections. -/
structure Change (u : R ⟶ S) (A : CoverDiagram R) (B : CoverDiagram S) where
  pick (i : I) : (B.cover i).ι → (A.cover i).ι
  natural {i j : I} (f : i ⟶ j) (x : (B.cover j).ι) :
    A.pick f (pick j x) = pick i (B.pick f x)
  respects (i : I) (x : (B.cover i).ι) :
    Piece.Over (u.app i) ((A.cover i).piece (pick i x)) ((B.cover i).piece x)

/-- The refinement on all vertices and all arrows simultaneously. -/
@[expose] def Change.transformation {u : R ⟶ S} {A : CoverDiagram R} {B : CoverDiagram S}
    (v : Change u A B) : A.atlas ⟶ B.atlas where
  app i := ⟨u.app i, v.pick i, v.respects i⟩
  naturality _ _ f := Atlas.ext (u.naturality f) (v.natural f)

/-- Pull the entire diagram back to a new indexing poset. -/
@[expose] def restrict {J : Type} [PartialOrder J] (A : CoverDiagram R) (k : J ⥤ I) :
    CoverDiagram (k ⋙ R) where
  cover i := A.cover (k.obj i)
  pick f := A.pick (k.map f)
  ident i x := by rw [k.map_id, A.ident]
  comp f g x := by rw [k.map_comp, A.comp]
  respects f := A.respects (k.map f)

section

private theorem avoids {T : smoothZ.FullSubcategory} (C : Cover T)
    (P : Ideal T.obj) (hP : P.IsPrime) : ∃ x, (C.piece x).a ∉ P := by
  by_contra! h
  have e : Ideal.span (Set.range fun x => (C.piece x).a) ≤ P :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  rw [C.spans] at e
  exact hP.ne_top (top_unique e)

private theorem avoids_image {T U : smoothZ.FullSubcategory} {f : T ⟶ U}
    {X : Piece T} {Y : Piece U} (h : Piece.Over f X Y)
    {P : Ideal U.obj} (hP : P.IsPrime) (hy : Y.a ∉ P) : f.hom.hom X.a ∉ P := by
  have hu : IsUnit (algebraMap U.obj (Localization.Away Y.a) (f.hom.hom X.a)) := h.unit
  obtain ⟨_, ⟨n, rfl⟩, hd⟩ := (IsLocalization.algebraMap_isUnit_iff
    (Submonoid.powers Y.a)).mp hu
  exact fun hm => hy (hP.mem_of_pow_mem n (P.mem_of_dvd hd hm))

private theorem combine {T : smoothZ.FullSubcategory} (Y : Piece T)
    {J : Type} (B : J → smoothZ.FullSubcategory) (v : ∀ j, B j ⟶ T)
    (X : ∀ j, Piece (B j)) (s : Finset J) :
    ∃ Z : Piece T, Piece.Over (𝟙 T) Y Z ∧
      (∀ j ∈ s, Piece.Over (v j) (X j) Z) ∧
      ∀ P : Ideal T.obj, P.IsPrime → Y.a ∉ P →
        (∀ j ∈ s, (v j).hom.hom (X j).a ∉ P) → Z.a ∉ P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Y, Y.ident, by simp, fun _ _ h _ => h⟩
  | @insert j s _ ih =>
    obtain ⟨Z, hZ, r, h⟩ := ih
    refine ⟨Piece.change (v j) (X j) Z, hZ.after Piece.change_target, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Piece.change_source
      · exact (r k hk).after Piece.change_target
    · intro P hP hy hu
      rw [Piece.change_denominator]
      exact hP.mul_notMem (h P hP hy (fun k hk => hu k (Finset.mem_insert_of_mem hk)))
        (hu j (Finset.mem_insert_self _ _))

end

section Build

variable [Finite I]

private structure Plan (R : I ⥤ smoothZ.FullSubcategory) where
  labels : I → Type
  finite (i : I) : Finite (labels i)
  piece (i : I) : labels i → Piece (R.obj i)
  pick {i j : I} (f : i ⟶ j) : labels j → labels i
  ident (i : I) (x : labels i) : pick (𝟙 i) x = x
  comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (x : labels k) :
    pick (f ≫ g) x = pick f (pick g x)
  covers (i : I) (P : Ideal (R.obj i).obj) (hP : P.IsPrime) :
    ∃ x : labels i, ∀ (j : I) (f : j ⟶ i),
      (R.map f).hom.hom (piece j (pick f x)).a ∉ P

namespace Plan

private theorem step (A : Plan R) (i : I)
    (F : ∀ j, j < i → A.labels j → Piece (R.obj j)) (x : A.labels i) :
    ∃ Z : Piece (R.obj i), Piece.Over (𝟙 _) (A.piece i x) Z ∧
      (∀ j (h : j < i), Piece.Over (R.map (homOfLE h.le))
        (F j h (A.pick (homOfLE h.le) x)) Z) ∧
      ∀ P : Ideal (R.obj i).obj, P.IsPrime → (A.piece i x).a ∉ P →
        (∀ j (h : j < i), (R.map (homOfLE h.le)).hom.hom
          (F j h (A.pick (homOfLE h.le) x)).a ∉ P) → Z.a ∉ P := by
  let J := {j : I // j < i}
  let _ : Fintype J := Fintype.ofFinite _
  obtain ⟨Z, h, r, e⟩ := combine (A.piece i x) (fun j : J => R.obj j.val)
    (fun j => R.map (homOfLE j.property.le))
    (fun j => F j.val j.property (A.pick (homOfLE j.property.le) x)) Finset.univ
  exact ⟨Z, h, fun j hj => r ⟨j, hj⟩ (Finset.mem_univ _),
    fun P hP hY hu => e P hP hY (fun j _ => hu j.val j.property)⟩

private def refined (A : Plan R) : ∀ i, A.labels i → Piece (R.obj i) :=
  wellFounded_lt.fix (C := fun i => A.labels i → Piece (R.obj i))
    (fun i F x => (A.step i F x).choose)

private theorem refined_eq (A : Plan R) (i : I) (x : A.labels i) :
    A.refined i x = (A.step i (fun j _ => A.refined j) x).choose := by
  exact congrFun (wellFounded_lt.fix_eq (C := fun i => A.labels i → Piece (R.obj i))
    (fun i F x => (A.step i F x).choose) i) x

private theorem refines (A : Plan R) (i : I) (x : A.labels i) :
    Piece.Over (𝟙 _) (A.piece i x) (A.refined i x) := by
  rw [A.refined_eq]
  exact (A.step i (fun j _ => A.refined j) x).choose_spec.1

private theorem compatible (A : Plan R) {i j : I} (f : i ⟶ j) (x : A.labels j) :
    Piece.Over (R.map f) (A.refined i (A.pick f x)) (A.refined j x) := by
  rcases (leOfHom f).eq_or_lt with rfl | h
  · rw [Subsingleton.elim f (𝟙 i), R.map_id, A.ident]
    exact Piece.ident _
  · rw [A.refined_eq j x]
    exact (A.step j (fun k _ => A.refined k) x).choose_spec.2.1 i h

private theorem avoids_refined (A : Plan R) (i : I) (x : A.labels i) (P : Ideal (R.obj i).obj)
    (hP : P.IsPrime) (hx : ∀ (j : I) (f : j ⟶ i),
      (R.map f).hom.hom (A.piece j (A.pick f x)).a ∉ P) : (A.refined i x).a ∉ P := by
  have wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    rw [A.refined_eq]
    refine (A.step i (fun j _ => A.refined j) x).choose_spec.2.2 P hP ?_ ?_
    · have hi := hx i (𝟙 i)
      rw [R.map_id, A.ident] at hi
      exact hi
    · intro j h
      let f := homOfLE h.le
      refine ih j h (A.pick f x) (P.comap (R.map f).hom.hom) (Ideal.IsPrime.comap _) ?_
      intro k g
      have hk := hx k (g ≫ f)
      rw [R.map_comp, A.comp] at hk
      exact hk

private theorem spans (A : Plan R) (i : I) :
    Ideal.span (Set.range fun x => (A.refined i x).a) = ⊤ := by
  by_contra h
  obtain ⟨P, hm, he⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨x, hx⟩ := A.covers i P hm.isPrime
  exact A.avoids_refined i x P hm.isPrime hx (he (Ideal.subset_span ⟨x, rfl⟩))

private def build (A : Plan R) : CoverDiagram R where
  cover i := { ι := A.labels i, finite := A.finite i, piece := A.refined i, spans := A.spans i }
  pick := A.pick
  ident := A.ident
  comp := A.comp
  respects := A.compatible

end Plan

private def records (C : ∀ i, Cover (R.obj i)) : Plan R where
  labels i := ∀ j : Set.Iic i, (C j.val).ι
  finite _ := inferInstance
  piece i x := (C i).piece (x ⟨i, le_rfl⟩)
  pick f x j := x ⟨j.val, j.property.trans (leOfHom f)⟩
  ident _ _ := rfl
  comp _ _ _ := rfl
  covers i P hP := by
    have h (j : Set.Iic i) : ∃ x, (R.map (homOfLE j.property)).hom.hom
        ((C j.val).piece x).a ∉ P :=
      avoids (C j.val) (P.comap (R.map (homOfLE j.property)).hom.hom)
        (Ideal.IsPrime.comap _)
    choose x hx using h
    exact ⟨x, fun j f => hx ⟨j, leOfHom f⟩⟩

/-- Paper: Complete I.3.5.3.2, p. 103. Compatible finite principal covers
exist on a finite poset, including the empty poset and zero rings. -/
theorem exists_diagram (R : I ⥤ smoothZ.FullSubcategory) : Nonempty (CoverDiagram R) :=
  ⟨(records (R := R) (fun i => Cover.initialChoice (R.obj i))).build⟩

/-- Choose one such diagram without imposing a choice on any later refinement. -/
@[expose] def select (R : I ⥤ smoothZ.FullSubcategory) : CoverDiagram R :=
  (exists_diagram R).some

private def paired (u : R ⟶ S) (A : CoverDiagram R) (B : CoverDiagram S) : Plan S where
  labels i := (A.cover i).ι × (B.cover i).ι
  finite _ := inferInstance
  piece i x := Piece.change (u.app i) ((A.cover i).piece x.1) ((B.cover i).piece x.2)
  pick f x := (A.pick f x.1, B.pick f x.2)
  ident i x := Prod.ext (A.ident i x.1) (B.ident i x.2)
  comp f g x := Prod.ext (A.comp f g x.1) (B.comp f g x.2)
  covers i P hP := by
    obtain ⟨a, ha⟩ := avoids (A.cover i) (P.comap (u.app i).hom.hom) (Ideal.IsPrime.comap _)
    obtain ⟨b, hb⟩ := avoids (B.cover i) P hP
    refine ⟨(a, b), fun j f => ?_⟩
    rw [Piece.change_denominator, map_mul]
    refine hP.mul_notMem (avoids_image (B.respects f b) hP hb) ?_
    have h := avoids_image (A.respects f a) (P := P.comap (u.app i).hom.hom)
      (Ideal.IsPrime.comap _) ha
    change (R.map f ≫ u.app i).hom.hom ((A.cover j).piece (A.pick f a)).a ∉ P at h
    rw [u.naturality f] at h
    exact h

/-- Paper: Complete I.3.5.3.2, pp. 103–104. For any map of diagrams,
one refinement of the receiving diagram carries both sets of markings.
Both selections commute with every restriction. -/
theorem common (u : R ⟶ S) (A : CoverDiagram R) (B : CoverDiagram S) :
    ∃ C : CoverDiagram S, Nonempty (Change u A C) ∧ Nonempty (Change (𝟙 S) B C) := by
  let L := paired u A B
  refine ⟨L.build, ⟨⟨fun _ x => x.1, fun _ _ => rfl, ?_⟩⟩,
    ⟨⟨fun _ x => x.2, fun _ _ => rfl, ?_⟩⟩⟩
  · intro i x
    exact Piece.Over.after Piece.change_source (L.refines i x)
  · intro i x
    exact Piece.Over.after Piece.change_target (L.refines i x)

end Build

end CoverDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
