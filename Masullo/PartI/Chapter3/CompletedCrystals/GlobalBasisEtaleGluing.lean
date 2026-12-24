module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Comparison
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Full
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Recovery
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Triple
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Overlap

/-! # Étale descent for completed crystals on arbitrary smooth schemes

`ofCocycle` takes the ordinary isomorphisms on double overlaps and the
equation on triple overlaps. `Edges.commutes_iff` describes morphisms
in exactly the same terms. The functor `comparison` restricts by
`GlobalPull.pullHat`. Its equivalence is `ordinaryDescent`.

We use the presentation of a completed crystal on all smooth affine
tests. For each test the étale family gives a covering sieve. On framed
opens we apply the finite Čech descent argument with both precision
indices still present. This retains the scalar extension maps needed to
compare different lists and successive refinements. Descent for maps
then gives unique transitions on every test and proves their composition.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {F : Geometric.Family Y} {U V W : Test Y}
attribute [local instance] chartsEquiv testsEquiv

variable (F : Geometric.Family Y)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–97, clause c3.
Restriction to an arbitrary jointly surjective étale family is an
equivalence with ordinary descent data. The members and the base can
all be nonaffine. -/
theorem comparison_isEquivalence : (comparison F).IsEquivalence :=
  ⟨comparison_faithful F,comparison_full F,⟨effective⟩⟩

/-- The equivalence, with forward functor given by geometric pullback. -/
@[expose] def ordinaryDescent : HatCrys Y ≌ Datum F :=
  letI := comparison_isEquivalence F
  (comparison F).asEquivalence

section
variable {C : Type*} [Category* C] (G : (i : F.I) → C ⥤ HatCrys (F.U i)) (H : C ⥤ Cart (rings Y))
  (r : (c : C) → Reading F (H.obj c) (fun i => (G i).obj c))

private theorem member_eq
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom)
    (i : F.I) : assembleFunctor F G H r h ⋙ Datum.member F i = G i := rfl

private theorem components
    (h : ∀ {c d : C} (m : c ⟶ d) {U : Test Y} (a : Leg F U),
      ((r c).iso a).hom ≫ legMap (M := fun i => (G i).obj c)
        (N := fun i => (G i).obj d) (fun i => (G i).map m) a =
        (row U).map (H.map m) ≫ ((r d).iso a).hom)
    (c : C) (D : Datum F) (e : (assembleFunctor F G H r h).obj c ≅ D) :
    ∃ u : ∀ i, (G i).obj c ≅ D.obj i, (r c).edges.Commutes D.iso (fun i => (u i).hom) :=
  ⟨fun i => (Datum.member F i).mapIso e,
    ((r c).edges.commutes_iff D.iso _).mpr (Datum.Arrow.comm e.hom)⟩

end

/-- Restriction to each cover member is exactly geometric pullback,
on both objects and morphisms. -/
theorem comparison_member (i : F.I) :
    comparison F ⋙ Datum.member F i = GlobalPull.pullHat (F.f i) :=
  member_eq F (fun i => GlobalPull.pullHat (F.f i)) (allTests Y)
    (canonical F) (fun {_ _} m {_} a => canonical_map F m a) i

variable {F}

/-- A global completed crystal obtained from the ordinary overlap data. -/
def glue (D : Datum F) : HatCrys Y := (effective D).choose

/-- Recovery in the category of descent data, including all double overlaps. -/
def recover (D : Datum F) : (comparison F).obj (glue D) ≅ D := by
  unfold glue
  exact (effective D).choose_spec.some

private theorem members (D : Datum F) :
    ∃ u : ∀ i, (GlobalPull.pullHat (F.f i)).obj (glue D) ≅ D.obj i,
      (canonical F (glue D)).edges.Commutes D.iso (fun i => (u i).hom) :=
  components F (fun i => GlobalPull.pullHat (F.f i)) (allTests Y)
    (canonical F) (fun {_ _} m {_} a => canonical_map F m a) (glue D) D (recover D)

/-- The recovery isomorphism on an individual member of the original cover. -/
def recoverMember (D : Datum F) (i : F.I) :
    (GlobalPull.pullHat (F.f i)).obj (glue D) ≅ D.obj i :=
  (members D).choose i

/-- The recovered isomorphisms identify the given transitions with the
canonical comparison through the common restriction from the base. -/
theorem recover_compat (D : Datum F) :
    (canonical F (glue D)).edges.Commutes D.iso (fun i => (recoverMember D i).hom) :=
  (members D).choose_spec

end Masullo.Complete.Crystals.GlobalBasis
