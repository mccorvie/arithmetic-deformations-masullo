module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestRestriction
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestNaturality

/-!
# The identification of the test category may be chosen freely

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. The cohomology of the flat prismatic site is
compared with the total complex on all prisms over `X` by means of an equivalence between the
pointed test category of the site and the tests labelled by `X` itself. Any equivalence which
identifies the δ-rings and the points can be used: two of them are related by a natural
isomorphism, and the two maps on total complexes are homotopic.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)
  [Fact p.val.Prime]

local notation "P₀" => completedBP p N
local notation "B" => CompletedBase G p
local notation "R₀" => deltaRings P₀ (adamsOver p N f)
local notation "Tests" => (Site P₀ (adamsOver p N f))ᵒᵖ
local notation "E" => PrismTest.rings f N p
local notation "L" => FixedSpaceTest.toPrismTest f N p
local notation "D" => FixedSpaceTest.rings f N p
local notation "TC" => total B

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. An identification of the pointed tests of the
Adams pullback with the tests labelled by `X`, compatible with the δ-rings and with the points
at every precision. -/
structure TestIdentification where
  /-- the equivalence of test categories -/
  equivalence : Tests ≌ FixedSpaceTest f N p
  /-- the identification of the coefficient rings -/
  ringIso : R₀ ≅ equivalence.functor ⋙ D
  delta (T : Tests) (s : ((toUnder P₀ (adamsOver p N f)).obj T).right.obj.carrier) :
    (ringIso.hom.app T).hom
        (((toUnder P₀ (adamsOver p N f)).obj T).right.obj.deltaRing.delta s) =
      (equivalence.functor.obj T).delta.delta ((ringIso.hom.app T).hom s)
  point (T : Tests) (n : ℕ) :
    let Q := ((toUnder P₀ (adamsOver p N f)).obj T).right
    let g : Q.obj.carrier →+* (equivalence.functor.obj T).ring :=
      (ringIso.hom.app T).hom.toRingHom
    ∃ h : testIdeal Q n ≤ Ideal.comap g (residueIdeal p (equivalence.functor.obj T).ring n),
      Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap (residueIdeal p (equivalence.functor.obj T).ring n) g h)) ≫
        (testPointToResidue f N p ((toUnder P₀ (adamsOver p N f)).obj T)
          (ULift.down T.unop.unop).2).app n = (equivalence.functor.obj T).point n

/-- The identification used in the comparison. -/
@[expose] def chosenTestIdentification : TestIdentification f N p where
  equivalence := (fixedTests_equiv f N p).choose
  ringIso := (fixedTests_equiv f N p).choose_spec.choose
  delta := (fixedTests_equiv f N p).choose_spec.choose_spec.1
  point := (fixedTests_equiv f N p).choose_spec.choose_spec.2

namespace TestIdentification

variable {f N p} (s t : TestIdentification f N p)

/-- The comparison of coefficient rings for two identifications. -/
@[expose] def change (T : Tests) :
    (s.equivalence.functor.obj T).ring ⟶ (t.equivalence.functor.obj T).ring :=
  s.ringIso.inv.app T ≫ t.ringIso.hom.app T

theorem change_fac (T : Tests) : s.ringIso.hom.app T ≫ change s t T = t.ringIso.hom.app T :=
  Iso.hom_inv_id_app_assoc s.ringIso _ _

/-- The comparison of coefficient rings is a map of δ-rings. -/
theorem change_delta (T : Tests) (z : (s.equivalence.functor.obj T).ring) :
    (change s t T).hom ((s.equivalence.functor.obj T).delta.delta z) =
      (t.equivalence.functor.obj T).delta.delta ((change s t T).hom z) := by
  let m := s.ringIso.hom.app T
  let i := s.ringIso.inv.app T
  let n := t.ringIso.hom.app T
  have hi : m.hom (i.hom z) = z :=
    congrArg (fun u => CommAlgCat.Hom.hom u z) (Iso.inv_hom_id_app s.ringIso T)
  have h (x : (R₀).obj T) : (change s t T).hom (m.hom x) = n.hom x :=
    congrArg (fun u => CommAlgCat.Hom.hom u x) (change_fac s t T)
  rw [← hi]
  refine (congrArg (change s t T).hom (s.delta T (i.hom z)).symm).trans ?_
  exact (h _).trans ((t.delta T (i.hom z)).trans
    (congrArg (t.equivalence.functor.obj T).delta.delta (h _).symm))

private theorem quotient_square {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {I₁ : Ideal R₁} {I₂ : Ideal R₂} {I₃ : Ideal R₃}
    {m : R₁ →+* R₂} {k : R₂ →+* R₃} {n : R₁ →+* R₃}
    (hm : I₁ ≤ Ideal.comap m I₂) (hk : I₂ ≤ Ideal.comap k I₃)
    (hn : I₁ ≤ Ideal.comap n I₃) (h : ∀ z, k (m z) = n z) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ k hk)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ m hm)) =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ n hn)) := by
  have he : (Ideal.quotientMap _ k hk).comp (Ideal.quotientMap _ m hm) =
      Ideal.quotientMap _ n hn :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun x => congrArg (Ideal.Quotient.mk I₃) (h x))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

private theorem point_triangle {U V W Y : Scheme.{u}} {a : U ⟶ V} {b : V ⟶ W} {c : U ⟶ W}
    {y : W ⟶ Y} {v : V ⟶ Y} {w : U ⟶ Y} (h : a ≫ b = c) (hv : b ≫ y = v) (hw : c ≫ y = w) :
    w = a ≫ v := by rw [← hv, ← hw, ← h, Category.assoc]

/-- The comparison of coefficient rings respects the points at every precision. -/
theorem change_point (T : Tests) (n : ℕ) :
    (t.equivalence.functor.obj T).point n =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (change s t T).hom.toRingHom
        (residueIdeal_le_comap p (change s t T) n))) ≫ (s.equivalence.functor.obj T).point n := by
  obtain ⟨hs, qs⟩ := s.point T n
  obtain ⟨ht, qt⟩ := t.point T n
  exact point_triangle (quotient_square hs (residueIdeal_le_comap p (change s t T) n) ht
    fun z => congrArg (fun u => CommAlgCat.Hom.hom u z) (change_fac s t T)) qs qt

/-- Two identifications differ by a natural transformation which fixes the label. -/
@[expose] def changeTests : s.equivalence.functor ⋙ L ⟶ t.equivalence.functor ⋙ L where
  app T :=
    { space := 𝟙 _
      ring := change s t T
      delta := change_delta s t T
      point := fun n => (Category.comp_id _).trans (change_point s t T n) }
  naturality T U g := by
    apply PrismTest.Hom.ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (s.ringIso.symm ≪≫ t.ringIso).hom.naturality g

/-- Evaluation of all test cochains on the pointed tests of the site. -/
@[expose] def read : replacement E ⟶ replacement R₀ :=
  evaluateStrings E L ≫ pullReplacement D t.equivalence.functor ≫
    (replacementMapIso t.ringIso).inv

private theorem cancel_last {C C' : Type*} [Category* C] [Category* C'] (F : C ⥤ C')
    {S T U V : C} {x : S ⟶ U} {y : S ⟶ T} {z : T ⟶ V} (i : U ≅ V)
    (h : F.map (x ≫ i.hom) = F.map (y ≫ z)) : F.map x = F.map (y ≫ z ≫ i.inv) := by
  rw [← Category.assoc, F.map_comp, ← h, ← F.map_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. On total complexes the evaluation on the
pointed tests is the same for all identifications of the test categories. -/
theorem read_total : (TC).map (read s) = (TC).map (read t) :=
  cancel_last (TC) (replacementMapIso t.ringIso)
    (TestNaturality.total_eq E (changeTests s t) _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl))

/-- The chosen comparison of the flat site with all tests is the evaluation on pointed tests. -/
theorem formerSectionsToTotal_inv_eq :
    (formerSectionsToTotal f N p).inv = (TC).map (read t) ≫ (toDelta f N p).hom := by
  rw [← read_total (chosenTestIdentification f N p) t]
  erw [formerSectionsToTotal_inv, read, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc]
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The comparison of the flat prismatic site with
the total complex on all tests, using an arbitrary identification of the test categories. -/
def toTotal : RGammaDelta P₀ (adamsOver p N f) ≅ (TC).obj (replacement E) :=
  haveI : IsIso ((TC).map (read t) ≫ (toDelta f N p).hom) :=
    formerSectionsToTotal_inv_eq t ▸ (formerSectionsToTotal f N p).isIso_inv
  (asIso ((TC).map (read t) ≫ (toDelta f N p).hom)).symm

theorem toTotal_inv : (toTotal t).inv = (TC).map (read t) ≫ (toDelta f N p).hom := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The comparison does not depend on the
identification of the test categories. -/
theorem toTotal_eq : toTotal t = formerSectionsToTotal f N p :=
  Iso.ext_inv ((toTotal_inv t).trans (formerSectionsToTotal_inv_eq t).symm)

end TestIdentification

end Masullo.ADIV.PrimewiseComparisonUncompleted
