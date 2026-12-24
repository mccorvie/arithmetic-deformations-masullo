module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Cover

/-! # Effective descent of framed connections along a surjective affine étale map

The overlap isomorphism lives in the category of connections. To read
its cocycle, use the tensor generators of the three scalar extensions
on the geometric triple. The only equation compares the path through
the middle vertex with the direct path.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Site Lifting ListDescent
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {K : Type} [SmallCategory K] {A B D T : Kᵒᵖ ⥤ CommRingCat.{0}}
  (c : Cech A B D T) {Y : Cart B} {W : Cart D} (a : Move c.i Y W) (b : Move c.j Y W)

/-- On the triple, use vertex 2 to identify edge 02 with edge 12,
and vertex 1 to identify edge 01 with edge 12. -/
def Cech.tripleEquation : Prop :=
  let z := Move.unit (exists_extension c.m).some W
  let u := (b.factor (a.comp z rfl) c.one).choose
  let v := (b.factor (b.comp z rfl) c.two).choose
  ∀ s x, u.app s (a.app s x) = v.app s (a.app s x)

theorem Cech.cocycle_of_equation (e : c.tripleEquation a b) : c.Cocycle a b := by
  let z := Move.unit (exists_extension c.m).some W
  let u := b.factor (a.comp z rfl) c.one
  let v := b.factor (b.comp z rfl) c.two
  exact ⟨_,u.choose,v.choose,z,e,u.choose_spec,v.choose_spec⟩

end

section
variable {F G : Frame} (f : F.diagonalDiagram ⟶ G.diagonalDiagram)

/-- Canonical generators for the Taylor system after restriction. -/
def pullGenerators (M : F.Connection) :
    Move (levelMap f) ((finiteEquiv F).functor.obj M)
      ((finiteEquiv G).functor.obj ((pullConnection f).obj M)) :=
  let P := (exists_extension (levelMap f)).some
  (Move.unit P _).post ((pullFinite f P).symm.app M)

end

namespace Patch
variable {F : Frame} (X : Patch F)
local notation "D" => X.pair X
local notation "p₀" => changeChart (X.fst X) (X.fst_over X)
local notation "p₁" => changeChart (X.snd X) (X.snd_over X)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The comparison equivalence
in the presentation by cartesian systems on the cover and double. -/
@[expose] def descent (h : X.base.hom.hom.FaithfullyFlat) :
    F.Connection ≌ (X.nerve h).Data :=
  let P := (exists_extension (levelMap X.restrict)).some
  letI := (X.nerve h).comparison_isEquivalence P
  (finiteEquiv F).trans ((X.nerve h).comparison P).asEquivalence

/-- Forgetting the overlap agrees with restriction of connections. -/
def descent_forget (h : X.base.hom.hom.FaithfullyFlat) :
    (X.descent h).functor ⋙ (X.nerve h).forgetOverlap ≅
      pullConnection X.restrict ⋙ (finiteEquiv X.frame).functor := by
  let P := (exists_extension (levelMap X.restrict)).some
  exact Functor.isoWhiskerLeft (finiteEquiv F).functor
    (eqToIso ((X.nerve h).comparison_forget P)) ≪≫ (pullFinite X.restrict P).symm

/-- The ordinary triple equation on the Taylor expansion of the
specified overlap isomorphism. No lifted coefficients are parameters. -/
@[expose] def Triple (M : X.frame.Connection)
  (e : (pullConnection (p₀)).obj M ≅ (pullConnection (p₁)).obj M)
    (h : X.base.hom.hom.FaithfullyFlat) : Prop :=
  (X.nerve h).tripleEquation
    ((pullGenerators (p₀) M).post ((finiteEquiv (D).frame).functor.mapIso e))
    (pullGenerators (p₁) M)

/-- Send one local connection and one ordinary overlap isomorphism
satisfying the triple equation to the diagram descent category. -/
@[expose] def datum (M : X.frame.Connection)
  (e : (pullConnection (p₀)).obj M ≅ (pullConnection (p₁)).obj M)
    (h : X.base.hom.hom.FaithfullyFlat) (he : X.Triple M e h) :
    (X.nerve h).Data :=
  ⟨_,_,(pullGenerators (p₀) M).post ((finiteEquiv (D).frame).functor.mapIso e),
    pullGenerators (p₁) M,(X.nerve h).cocycle_of_equation _ _ he⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Descend the connection. -/
def glue (M : X.frame.Connection)
  (e : (pullConnection (p₀)).obj M ≅ (pullConnection (p₁)).obj M)
    (h : X.base.hom.hom.FaithfullyFlat) (he : X.Triple M e h) : F.Connection :=
  (X.descent h).inverse.obj (X.datum M e h he)

/-- Recovery includes the specified overlap identification. -/
def recover (M : X.frame.Connection)
  (e : (pullConnection (p₀)).obj M ≅ (pullConnection (p₁)).obj M)
    (h : X.base.hom.hom.FaithfullyFlat) (he : X.Triple M e h) :
    (X.descent h).functor.obj (X.glue M e h he) ≅ X.datum M e h he :=
  (X.descent h).counitIso.app _

/-- Recovery on the covering affine in the connection category. -/
def recoverConnection (M : X.frame.Connection)
  (e : (pullConnection (p₀)).obj M ≅ (pullConnection (p₁)).obj M)
    (h : X.base.hom.hom.FaithfullyFlat) (he : X.Triple M e h) :
    (pullConnection X.restrict).obj (X.glue M e h he) ≅ M :=
  (finiteEquiv X.frame).functor.preimageIso
    (((X.descent_forget h).symm.app _) ≪≫
      (X.nerve h).forgetOverlap.mapIso (X.recover M e h he))

/-- The isomorphism between two solutions is unique over the given datum. -/
theorem unique (h : X.base.hom.hom.FaithfullyFlat) {L N : F.Connection}
    {Y : (X.nerve h).Data} (a : (X.descent h).functor.obj L ≅ Y)
    (b : (X.descent h).functor.obj N ≅ Y) :
    ∃! u : L ≅ N, (X.descent h).functor.map u.hom ≫ b.hom = a.hom := by
  let G := (X.descent h).functor
  refine ⟨G.preimageIso (a ≪≫ b.symm), ?_, ?_⟩
  · change G.map (G.preimage _) ≫ _ = _
    rw [G.map_preimage, Iso.trans_hom, Iso.symm_hom, Category.assoc, b.inv_hom_id,
      Category.comp_id]
  · intro u hu
    apply Iso.ext
    apply G.map_injective
    rw [Functor.preimageIso_hom, G.map_preimage]
    exact (Iso.eq_comp_inv b).mpr hu

end Patch
end Masullo.Complete.Crystals.FramedEtale
