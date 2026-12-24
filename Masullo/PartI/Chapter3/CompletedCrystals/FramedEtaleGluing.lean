module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Geometry
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Restriction

/-! # Ordinary affine étale gluing for framed connections

Complete, Theorem I.3.4.2.1, pp. 92–97. Use the Taylor equivalence on each
member and on the actual geometric intersections. The category on the
right of `familyDescent` is the cartesian presentation of ordinary descent
on the disjoint union. The input to `glueFamily` is indexed by the original
family, including its overlaps. No maps on lifts are supplied by the user.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale.Patch
open CategoryTheory Limits Opposite Masullo.ADII.Site Lifting ListDescent Products

variable {F : Frame} {I : Type} (X : I → Patch F) [Finite I]

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Descent along the family,
using the common-target presentation of the ordinary overlap isomorphism. -/
@[expose] def familyDescent (h : Covers X) :
    F.Connection ≌ (intersections X h).nerve.Data :=
  let c := (intersections X h).nerve
  let P := (exists_extension c.p).some
  letI := c.comparison_isEquivalence P
  (finiteEquiv F).trans (c.comparison P).asEquivalence

/-- Two solutions are uniquely isomorphic over the given identifications. -/
theorem familyUnique (h : Covers X) {L N : F.Connection}
    {Y : (intersections X h).nerve.Data} (a : (familyDescent X h).functor.obj L ≅ Y)
    (b : (familyDescent X h).functor.obj N ≅ Y) :
    ∃! u : L ≅ N, (familyDescent X h).functor.map u.hom ≫ b.hom = a.hom := by
  let G := (familyDescent X h).functor
  refine ⟨G.preimageIso (a ≪≫ b.symm), ?_, ?_⟩
  · change G.map (G.preimage _) ≫ _ = _
    rw [G.map_preimage, Iso.trans_hom, Iso.symm_hom, Category.assoc, b.inv_hom_id,
      Category.comp_id]
  · intro u hu
    apply Iso.ext
    apply G.map_injective
    rw [Functor.preimageIso_hom, G.map_preimage]
    exact (Iso.eq_comp_inv b).mpr hu

local notation "L" i:arg j:arg => changeChart _ (fst_over (X i) (X j))
local notation "R" i:arg j:arg => changeChart _ (snd_over (X i) (X j))
local notation "D" i:arg j:arg => pair (X i) (X j)

/-- The equation on triples, evaluated on generators of the ordinary
Taylor pullbacks of the double-overlap isomorphisms. -/
@[expose] def FamilyTriple (h : Covers X) (M : ∀ i, (X i).frame.Connection)
    (e : ∀ i j, (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j)) :
    Prop :=
  (intersections X h).Triple
    (fun i j => (pullGenerators (L i j) (M i)).post
      ((finiteEquiv (D i j).frame).functor.mapIso (e i j)))
    (fun i j => pullGenerators (R i j) (M j))

/-- Convert the geometric input to descent data on the finite tower. -/
@[expose] def familyDatum (h : Covers X) (M : ∀ i, (X i).frame.Connection)
    (e : ∀ i j, (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j))
    (he : FamilyTriple X h M e) : (intersections X h).nerve.Data :=
  (intersections X h).datum
    (fun i j => (pullGenerators (L i j) (M i)).post
      ((finiteEquiv (D i j).frame).functor.mapIso (e i j)))
    (fun i j => pullGenerators (R i j) (M j)) he

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Glue the individual connections. -/
def glueFamily (h : Covers X) (M : ∀ i, (X i).frame.Connection)
    (e : ∀ i j, (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j))
    (he : FamilyTriple X h M e) : F.Connection :=
  (familyDescent X h).inverse.obj (familyDatum X h M e he)

/-- Recovery with the overlap isomorphisms. -/
def recoverFamily (h : Covers X) (M : ∀ i, (X i).frame.Connection)
    (e : ∀ i j, (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j))
    (he : FamilyTriple X h M e) :
    (familyDescent X h).functor.obj (glueFamily X h M e he) ≅ familyDatum X h M e he :=
  (familyDescent X h).counitIso.app _

/-- Recovery on each original member, in the connection category. -/
def recoverMember (h : Covers X) (M : ∀ i, (X i).frame.Connection)
    (e : ∀ i j, (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j))
    (he : FamilyTriple X h M e) (i : I) :
    (pullConnection (X i).restrict).obj (glueFamily X h M e he) ≅ M i := by
  let c := (intersections X h).nerve
  let P := (exists_extension c.p).some
  let A := glueFamily X h M e he
  let Y (i) := (finiteEquiv (X i).frame).functor.obj (M i)
  let b : P.push.obj ((finiteEquiv F).functor.obj A) ≅ bundle Y :=
    (eqToIso (c.comparison_forget P).symm).app _ ≪≫
      c.forgetOverlap.mapIso (recoverFamily X h M e he)
  let a := (Move.unit P ((finiteEquiv F).functor.obj A)).post b
  exact (finiteEquiv (X i).frame).functor.preimageIso
    ((pullGenerators (X i).restrict A).compare (a.comp (projection Y i) rfl)).choose

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Ordinary descent input on
the indexed cover, with only connections and overlap isomorphisms. -/
structure Ordinary (h : Covers X) where
  obj (i : I) : (X i).frame.Connection
  iso (i j : I) : (pullConnection (L i j)).obj (obj i) ≅ (pullConnection (R i j)).obj (obj j)
  cocycle : FamilyTriple X h obj iso

/-- The morphisms of ordinary data are computed in the Taylor presentation.
They are maps of the local systems commuting with both overlap identifications. -/
@[expose] def present (h : Covers X) (a : Ordinary X h) : (intersections X h).nerve.Data :=
  familyDatum X h a.obj a.iso a.cocycle

private theorem edgeIso (N : F.Connection) (i j : I) :
    let M (k : I) := (pullConnection (X k).restrict).obj N
    ∃ e : (pullConnection (L i j)).obj (M i) ≅ (pullConnection (R i j)).obj (M j),
      ∀ s x, ((pullGenerators (L i j) (M i)).post
        ((finiteEquiv (D i j).frame).functor.mapIso e)).app s
          ((pullGenerators (X i).restrict N).app s x) =
        (pullGenerators (R i j) (M j)).app s ((pullGenerators (X j).restrict N).app s x) := by
  let M (k) := (pullConnection (X k).restrict).obj N
  let d (k) := pullGenerators (X k).restrict N
  let a := pullGenerators (L i j) (M i)
  let b := pullGenerators (R i j) (M j)
  have w : levelMap (X i).restrict ≫ levelMap (L i j) =
      levelMap (X j).restrict ≫ levelMap (R i j) :=
    NatTrans.ext (funext fun s =>
      let t := (s.unop.unop.1,s.unop.unop.2,s.unop.unop.2)
      (restrict_comp _ (fst_over (X i) (X j)) t).trans (restrict_comp _ (snd_over (X i) (X j)) t).symm)
  obtain ⟨e,he⟩ := ((d i).comp a w).compare ((d j).comp b rfl)
  let G := (finiteEquiv (D i j).frame).functor
  refine ⟨G.preimageIso e,?_⟩
  have eq : G.mapIso (G.preimageIso e) = e := by
    apply Iso.ext
    exact G.map_preimage _
  rw [eq]
  exact he

private theorem presentGlobal (h : Covers X) (N : F.Connection) :
    ∃ a : Ordinary X h, Nonempty ((familyDescent X h).functor.obj N ≅ present X h a) := by
  let c := intersections X h
  let M (k) := (pullConnection (X k).restrict).obj N
  let d (k) := pullGenerators (X k).restrict N
  choose e he using fun i j => edgeIso X N i j
  let a (i j) := (pullGenerators (L i j) (M i)).post
    ((finiteEquiv (D i j).frame).functor.mapIso (e i j))
  let b (i j) := pullGenerators (R i j) (M j)
  let E := (exists_extension c.nerve.p).some
  exact ⟨⟨M,e,c.triple_of_match a b d he⟩,c.comparisonDatum a b E d he⟩

/-- Every object of the cartesian presentation comes from ordinary indexed data. -/
theorem present_isEquivalence (h : Covers X) : (inducedFunctor (present X h)).IsEquivalence where
  full := inferInstance
  faithful := inferInstance
  essSurj := ⟨fun Y => by
    let G := familyDescent X h
    obtain ⟨a,⟨e⟩⟩ := presentGlobal X h (G.inverse.obj Y)
    exact ⟨a,⟨e.symm ≪≫ G.counitIso.app Y⟩⟩⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Equivalence with the category
whose objects are the original families, isomorphisms and triple equation. -/
def ordinaryDescent (h : Covers X) :
    F.Connection ≌ InducedCategory _ (present X h) :=
  letI := present_isEquivalence X h
  (familyDescent X h).trans (inducedFunctor (present X h)).asEquivalence.symm

end Masullo.Complete.Crystals.FramedEtale.Patch
