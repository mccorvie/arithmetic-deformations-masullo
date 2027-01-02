module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_RestrictionAlgebra
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_NaturalStrings
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Tests

/-!
# The product on the flat prismatic site and the primewise comparison

Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c2; BS Construction 4.4, p. 37. The prism
rings on the flat prismatic site of the Adams pullback `X_p^(1)` form a presheaf of `B`-algebras. Its
cosimplicial replacement computes `RΓ_Δ(X_p^(1)/B)` by the comparison `roosToDelta`, so a small model
gives a commutative algebra in the derived category of `B` with underlying complex `RΓ_Δ(X_p^(1)/B)`.

Evaluation of the cochains on all prism tests at the pointed tests of the site is a homomorphism of
cosimplicial `B`-algebras. It induces an equivalence between the algebra of the flat site and
`prismaticAlgebra`. Composition with `alphaDerived` compares the algebra of the flat site with the
algebra `KpDerivedAlgebra` of the completed Adams envelopes on the marked charts. Everything commutes
with étale restriction.

The algebra of the flat site is the totalization, in commutative algebras in the derived category of
`B`, of a small model of the cosimplicial replacement of the presheaf of prism rings on all tests. The
comparison with derived sections of the structure sheaf is made on underlying complexes. The algebra
on the right is the totalization on the marked charts. A product on `Kₚ(X)` defined from the completed
factorial site itself is not constructed in this file.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Assembly

variable {C D : Type*} [Category* C] [Category* D]

private theorem isIso_of_inv_eq {a b c : C} (e : a ≅ b) (i : c ≅ a) {x : b ⟶ c}
    (h : e.inv = x ≫ i.hom) : IsIso x := by
  have hx : x = e.inv ≫ i.inv := by rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hx]
  infer_instance

private theorem inverse_square (F : C ⥤ D) {a b : C} (e : a ⟶ b) [IsIso e] {x y z : D}
    {m : F.obj a ⟶ x} {n : F.obj b ⟶ y} {t : x ⟶ y} {i : y ⟶ z} {j : x ⟶ z}
    (h : F.map e ≫ n = m ≫ t) (hj : t ≫ i = j) :
    F.map (inv e) ≫ m ≫ j = n ≫ i := by
  rw [← hj, ← Category.assoc m, ← h, Category.assoc, ← Category.assoc, ← F.map_comp,
    IsIso.inv_hom_id, F.map_id, Category.id_comp]

private theorem comp_square (F : C ⥤ D) {a b c : C} {u : a ⟶ b} {v : b ⟶ c} {x y : D}
    {m : F.obj a ⟶ x} {n : F.obj b ⟶ x} {k : F.obj c ⟶ y} {t : x ⟶ y}
    (hu : F.map u ≫ n = m) (hv : F.map v ≫ k = n ≫ t) : F.map (u ≫ v) ≫ k = m ≫ t := by
  rw [F.map_comp, Category.assoc, hv, ← Category.assoc, hu]

private theorem descend_triangle (F : C ⥤ D) [F.Faithful] {a b c : C} {T : D} {u : a ⟶ b}
    {n : b ⟶ c} {m : a ⟶ c} {r : F.obj c ⟶ T} [Mono r] {n' : F.obj b ⟶ T} {m' : F.obj a ⟶ T}
    (hn : F.map n ≫ r = n') (hm : F.map m ≫ r = m') (h : F.map u ≫ n' = m') : u ≫ n = m := by
  apply F.map_injective
  apply (cancel_mono r).mp
  rw [F.map_comp, Category.assoc, hn, hm, h]

private theorem descend_natural (F : C ⥤ D) [F.Faithful] {X Y Z W : C} {T U : D}
    {x : X ⟶ Y} {y : Z ⟶ W} {a : X ⟶ Z} {b : Y ⟶ W}
    {s : F.obj Z ⟶ T} {t : F.obj W ⟶ U} [Mono t]
    {m : F.obj X ⟶ T} {n : F.obj Y ⟶ U} {r : T ⟶ U}
    (ha : F.map a ≫ s = m) (hb : F.map b ≫ t = n)
    (hx : F.map x ≫ n = m ≫ r) (hy : F.map y ≫ t = s ≫ r) : x ≫ b = a ≫ y := by
  apply F.map_injective
  apply (cancel_mono t).mp
  rw [F.map_comp, F.map_comp, Category.assoc, hb, hx, Category.assoc, hy, ← Category.assoc, ha]

private theorem inverse_natural_square {a b c d : C} {x : a ⟶ b} {y : c ⟶ d} [IsIso x] [IsIso y]
    {r : a ⟶ c} {s : b ⟶ d} (h : x ≫ s = r ≫ y) : inv x ≫ r = s ≫ inv y := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem paste_squares {a b c a' b' c' : C} {x : a ⟶ b} {y : b ⟶ c} {x' : a' ⟶ b'}
    {y' : b' ⟶ c'} {r : a ⟶ a'} {s : b ⟶ b'} {t : c ⟶ c'} (h : x ≫ s = r ≫ x')
    (h' : y ≫ t = s ≫ y') : (x ≫ y) ≫ t = r ≫ x' ≫ y' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem map_comp_square (F : C ⥤ D) {a b c e : C} {x : a ⟶ b} {y : b ⟶ c} {z : a ⟶ e}
    {w : e ⟶ c} (h : x ≫ y = z ≫ w) {t : D} (i : F.obj c ⟶ t) :
    F.map x ≫ F.map y ≫ i = F.map z ≫ F.map w ≫ i := by
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc]

private theorem cancel_iso_right {a b c : C} (x : a ⟶ b) (i : b ≅ c) :
    (x ≫ i.hom) ≫ i.inv = x := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem mono_hom_iso {X Y : C} (e : X ≅ Y) : Mono e.hom := inferInstance

private theorem represents_congr {R : Type} [CommRing R]
    {C D : CosimplicialObject (CommAlgCat.{1} R)} {M : Model C} {N : Model D} {f g : C ⟶ D}
    {e : HomotopyCategory.mk (derivedAlgebra M.alg) ⟶ HomotopyCategory.mk (derivedAlgebra N.alg)}
    (h : f = g) (a : Model.Represents M N f e) : Model.Represents M N g e := h ▸ a

end Assembly

section Cochains

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202; BS Construction 4.4, p. 37. The cosimplicial
`B`-algebra of cochains on the flat prismatic site of the Adams pullback, with values in the prism
rings and with their products. -/
@[expose] def flatSiteAlgebra : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (deltaRings (completedBP p J.normalization)
    (adamsOver p J.normalization (J.structureMap f)))

/-- The total complex of the cochains on the flat site is the prismatic cohomology
`RΓ_Δ(X_p^(1)/B)`, by the comparison of the Roos complex with derived sections. -/
def flatSiteTotal : (total B).obj (flatSiteAlgebra f N p J) ≅ D :=
  toDelta (J.structureMap f) J.normalization p

theorem flatSiteTotal_eq :
    flatSiteTotal f N p J = toDelta (J.structureMap f) J.normalization p := by rfl

/-- The identification of the total complex is `roosToDelta` on the Roos complex of the site. -/
theorem flatSiteTotal_roos :
    (roosToTotalIso (J.structureMap f) J.normalization p).hom ≫ (flatSiteTotal f N p J).hom =
      (roosToDelta (completedBP p J.normalization)
        (adamsOver p J.normalization (J.structureMap f))).hom :=
  Iso.hom_inv_id_assoc _ _

/-- The cochains on the flat site have cohomology in the universe of the scheme. -/
theorem flatSiteAlgebra_small [Smooth f] :
    HasSmallCohomology ((total B).obj (flatSiteAlgebra f N p J)) :=
  .of_iso (flatSiteTotal f N p J).symm (RGammaDelta_small f N .primePower p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A small cosimplicial subalgebra of the cochains on
the flat site with the same totalization. -/
def flatSiteModel [Smooth f] : Model (flatSiteAlgebra f N p J) :=
  (model_nonempty (flatSiteAlgebra_small f N p J)).some

/-- Evaluation of the cochains on all prism tests at the pointed tests of the flat site is an
isomorphism on total complexes. -/
theorem readTests_isIso : IsIso ((total B).map (readTests f N p J)) :=
  isIso_of_inv_eq (formerSectionsToTotal (J.structureMap f) J.normalization p)
    (toDelta (J.structureMap f) J.normalization p) (read_delta f N p J)

/-- On total complexes the evaluation at the pointed tests is the inverse of
`formerSectionsToTotal`. -/
theorem readTests_total :
    (total B).map (readTests f N p J) ≫ (flatSiteTotal f N p J).hom =
      (formerSectionsToTotal (J.structureMap f) J.normalization p).inv :=
  (read_delta f N p J).symm

end Cochains

section Algebra

attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of (CompletedBase (JointCompletion.prism J) p)
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "T" => formerSectionsToTotal (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "𝒞" => replacement (PrismTest.rings (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p)
local notation "H(" M ")" => HomotopyCategory.mk (derivedAlgebra (Model.alg M))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202; BS Construction 4.4, p. 37. The commutative algebra in
the derived category of `B` given by the products of cochains on the flat prismatic site of the
Adams pullback. -/
@[expose] def flatSiteDerivedAlgebra [Smooth f] : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (flatSiteModel f N p J).alg

local notation "FM" => HomotopyCategory.mk (flatSiteDerivedAlgebra f N p J)
local notation "PM" => HomotopyCategory.mk (prismaticAlgebra f N p J)
local notation "KM" => HomotopyCategory.mk (KpDerivedAlgebra f N k p J)

/-- The algebra of the flat site is the limit of the discrete algebras of cochains of all levels. -/
theorem flatSiteDerivedAlgebra_isLimit [Smooth f] :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (flatSiteModel f N p J).alg ∧ IsLimitCone c ∧
        apex c = flatSiteDerivedAlgebra f N p J :=
  derivedAlgebra_isLimit _

/-- The complex underlying the algebra of the flat site is `RΓ_Δ(X_p^(1)/B)`. -/
def flatSiteAlgebraUnderlying [Smooth f] :
    (raise B).obj ((algebraToDerived Bc).obj FM) ≅ D :=
  modelUnderlying (flatSiteModel f N p J) ≪≫ flatSiteTotal f N p J

/-- The underlying identification is the inclusion of the small model followed by `roosToDelta`. -/
theorem flatSiteAlgebraUnderlying_roos [Smooth f] :
    (flatSiteAlgebraUnderlying f N p J).hom =
      (modelUnderlying (flatSiteModel f N p J)).hom ≫
        (roosToTotalIso (J.structureMap f) J.normalization p).inv ≫
          (roosToDelta (completedBP p J.normalization)
            (adamsOver p J.normalization (J.structureMap f))).hom := by
  refine congrArg (_ ≫ ·) ?_
  exact ((Iso.inv_comp_eq _).mpr (flatSiteTotal_roos f N p J).symm).symm

/-- The complex underlying the algebra of the flat site, in the universe of the scheme. -/
def flatSiteAlgebraSmall [Smooth f] :
    (algebraToDerived Bc).obj FM ≅ RGammaDeltaSmall f N p J :=
  (raiseFullyFaithful B).preimageIso
    (flatSiteAlgebraUnderlying f N p J ≪≫ (raiseRGammaDelta f N p J).symm)

theorem raise_flatSiteAlgebraSmall [Smooth f] :
    (raise B).map (flatSiteAlgebraSmall f N p J).hom ≫ (raiseRGammaDelta f N p J).hom =
      (flatSiteAlgebraUnderlying f N p J).hom :=
  (Iso.eq_comp_inv _).mp ((raiseFullyFaithful B).map_preimage _)

private theorem evaluation_exists [Smooth f] :
    ∃ e : PM ⟶ FM, IsIso e ∧
      Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) (readTests f N p J) e := by
  obtain ⟨E, hE, hr, -⟩ := exists_equivalence (prismaticModel f N p J) (flatSiteModel f N p J)
    (readTests f N p J) (readTests_isIso f N p J) (flatSiteAlgebra_small f N p J)
  exact ⟨homMk E, hE.isIso_homotopyCategoryHomMk, hr⟩

/-- Evaluation of prismatic cochains at the pointed tests of the flat site, as a map of commutative
algebras in the derived category of `B`. -/
def prismaticToFlatSite [Smooth f] : PM ⟶ FM := (evaluation_exists f N p J).choose

instance instIsIsoPrismaticToFlatSite [Smooth f] : IsIso (prismaticToFlatSite f N p J) :=
  (evaluation_exists f N p J).choose_spec.1

/-- The map is represented by the evaluation homomorphism of cosimplicial `B`-algebras. -/
theorem prismaticToFlatSite_represents [Smooth f] :
    Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) (readTests f N p J)
      (prismaticToFlatSite f N p J) :=
  (evaluation_exists f N p J).choose_spec.2

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The equivalence of commutative algebras in
the derived category of `B` from the flat prismatic site to the algebra of cochains on all prism
tests. It is the inverse of evaluation at the pointed tests. -/
def flatSiteToPrismaticDerived [Smooth f] : FM ⟶ PM := inv (prismaticToFlatSite f N p J)

instance instIsIsoFlatSiteToPrismaticDerived [Smooth f] :
    IsIso (flatSiteToPrismaticDerived f N p J) := by
  unfold flatSiteToPrismaticDerived
  infer_instance

/-- The inverse of `flatSiteToPrismaticDerived` is represented by the strict homomorphism of
cosimplicial `B`-algebras which evaluates cochains at the pointed tests of the flat site. -/
theorem flatSiteToPrismaticDerived_represents [Smooth f] :
    Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) (readTests f N p J)
      (inv (flatSiteToPrismaticDerived f N p J) : PM ⟶ FM) := by
  have h : inv (flatSiteToPrismaticDerived f N p J) = prismaticToFlatSite f N p J :=
    IsIso.inv_inv
  exact h ▸ prismaticToFlatSite_represents f N p J

/-- The equivalence is the only right inverse of a map of algebras represented by evaluation at the
pointed tests. No lift of the map to algebras is chosen. -/
theorem flatSiteToPrismaticDerived_unique [Smooth f] {r : PM ⟶ FM} {e : FM ⟶ PM}
    (hr : Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) (readTests f N p J) r)
    (h : r ≫ e = 𝟙 _) : e = flatSiteToPrismaticDerived f N p J := by
  obtain rfl := hr.unique (prismaticToFlatSite_represents f N p J) (flatSiteAlgebra_small f N p J)
  exact (IsIso.inv_eq_of_hom_inv_id h).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. Every identification of the pointed tests of the
flat site with the tests labelled by `X` gives the same equivalence of algebras. -/
theorem flatSiteToPrismaticDerived_identification [Smooth f]
    (t : TestIdentification (J.structureMap f) J.normalization p) :
    Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) t.read
      (inv (flatSiteToPrismaticDerived f N p J) : PM ⟶ FM) := by
  have hD := flatSiteAlgebra_small f N p J
  obtain ⟨e, he⟩ := Model.represents_exists (prismaticModel f N p J) (flatSiteModel f N p J)
    t.read hD
  let s := chosenTestIdentification (J.structureMap f) J.normalization p
  let i := replacementMapIso t.ringIso
  have a := represents_congr (cancel_iso_right (readTests f N p J) i).symm
    (flatSiteToPrismaticDerived_represents f N p J)
  have h := NaturalStrings.represents_eq (PrismTest.rings (J.structureMap f) J.normalization p)
    (TestIdentification.changeTests s t) (readTests f N p J ≫ i.hom)
    (evaluateStrings (PrismTest.rings (J.structureMap f) J.normalization p)
      (FixedSpaceTest.toPrismTest (J.structureMap f) J.normalization p) ≫
        pullReplacement (FixedSpaceTest.rings (J.structureMap f) J.normalization p)
          t.equivalence.functor)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) i.inv a he hD
  exact h ▸ he

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The complex underlying the equivalence of
algebras is the identity of `RΓ_Δ(X_p^(1)/B)`. -/
theorem flatSiteToPrismaticDerived_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (flatSiteToPrismaticDerived f N p J)) ≫
        (prismaticAlgebraUnderlying f N p J).hom =
      (flatSiteAlgebraUnderlying f N p J).hom := by
  have h := (Iso.eq_comp_inv (T)).mpr (prismaticAlgebraUnderlying_total f N p J)
  refine (congrArg (_ ≫ ·) h).trans ?_
  unfold flatSiteToPrismaticDerived
  exact inverse_square (algebraToDerived Bc ⋙ raise B) (prismaticToFlatSite f N p J)
    (prismaticToFlatSite_represents f N p J).underlying (readTests_total f N p J)

/-- Before the identification with derived sections, the underlying map is `formerSectionsToTotal`
from the flat site to the total complex on all prism tests. -/
theorem flatSiteToPrismaticDerived_total [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (flatSiteToPrismaticDerived f N p J)) ≫
        (modelUnderlying (prismaticModel f N p J)).hom =
      (flatSiteAlgebraUnderlying f N p J).hom ≫ (T).hom := by
  refine (congrArg (_ ≫ ·) (prismaticAlgebraUnderlying_total f N p J)).symm.trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (T).hom) (flatSiteToPrismaticDerived_underlying f N p J))

/-- The same identity in the derived category of `B`-modules in the universe of the scheme. -/
theorem flatSiteToPrismaticDerived_small [Smooth f] :
    (algebraToDerived Bc).map (flatSiteToPrismaticDerived f N p J) ≫
        (prismaticAlgebraSmall f N p J).hom = (flatSiteAlgebraSmall f N p J).hom :=
  let _ := mono_hom_iso (raiseRGammaDelta f N p J)
  descend_triangle (raise B) (raise_prismaticAlgebraSmall f N p J)
    (raise_flatSiteAlgebraSmall f N p J) (flatSiteToPrismaticDerived_underlying f N p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The multiplicative comparison from the flat
prismatic site of the Adams pullback, with the products of prism rings, to the algebra `Kₚ` of the
completed Adams envelopes on the marked charts.

The target is `KpDerivedAlgebra`. Its complex is `Kₚ(X)` by `KpSmallUnderlying`. The product on the
target is not compared here with a product on the cohomology of the factorial site. -/
def flatSiteAlphaDerived [Smooth f] : FM ⟶ KM :=
  flatSiteToPrismaticDerived f N p J ≫ homMk (alphaDerived f N k p J)

theorem flatSiteAlphaDerived_eq [Smooth f] :
    flatSiteAlphaDerived f N k p J =
      flatSiteToPrismaticDerived f N p J ≫ homMk (alphaDerived f N k p J) := by rfl

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The comparison is an equivalence of
commutative algebras. -/
instance instIsIsoFlatSiteAlphaDerived [Smooth f] : IsIso (flatSiteAlphaDerived f N k p J) := by
  have := (alphaDerived_isEquivalence f N k p J).isIso_homotopyCategoryHomMk
  unfold flatSiteAlphaDerived
  infer_instance

/-- The comparison is given by an equivalence in the quasicategory of commutative algebras in the
derived category of `B`. -/
theorem flatSiteAlphaDerived_edge [Smooth f] :
    ∃ E : Edge (flatSiteDerivedAlgebra f N p J) (KpDerivedAlgebra f N k p J),
      E.IsEquivalence ∧ homMk E = flatSiteAlphaDerived f N k p J := by
  have : Quasicategory (TotalLoc.derivedAlgebras Bc).obj := (TotalLoc.derivedAlgebras Bc).property
  obtain ⟨E, hE⟩ := homMk_surjective (flatSiteAlphaDerived f N k p J)
  exact ⟨E, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk E).2 (hE ▸ inferInstance), hE⟩

/-- After evaluation at the pointed tests, the comparison is evaluation on the marked charts. -/
theorem flatSiteAlphaDerived_represents [Smooth f] :
    Model.Represents (prismaticModel f N p J) (KpModel f N k p J) (alphaAlgebra f N k p J)
      ((inv (flatSiteToPrismaticDerived f N p J) : PM ⟶ FM) ≫ flatSiteAlphaDerived f N k p J) := by
  have h : (inv (flatSiteToPrismaticDerived f N p J) : PM ⟶ FM) ≫ flatSiteAlphaDerived f N k p J =
      homMk (alphaDerived f N k p J) := IsIso.inv_hom_id_assoc _ _
  exact h.symm ▸ alphaDerived_represents f N k p J

/-- The comparison is the only map of algebras from the flat site to the marked charts whose composite
with evaluation at the pointed tests is evaluation on the marked charts. -/
theorem flatSiteAlphaDerived_unique [Smooth f] {r : PM ⟶ FM} {e : FM ⟶ KM}
    (hr : Model.Represents (prismaticModel f N p J) (flatSiteModel f N p J) (readTests f N p J) r)
    (he : Model.Represents (prismaticModel f N p J) (KpModel f N k p J) (alphaAlgebra f N k p J)
      (r ≫ e)) : e = flatSiteAlphaDerived f N k p J := by
  obtain rfl := hr.unique (prismaticToFlatSite_represents f N p J) (flatSiteAlgebra_small f N p J)
  have h := he.unique (alphaDerived_represents f N k p J) (KpB_small f N k p J)
  exact (IsIso.eq_inv_comp (prismaticToFlatSite f N p J)).mpr h

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. For arbitrary small models of the cochains
on the flat site and on the marked charts there is exactly one map of algebras whose composite with
evaluation at the pointed tests is evaluation on the marked charts, for all small models of the
cochains on all prism tests. It is an equivalence. -/
theorem flatSiteAlpha_models [Smooth f] (M : Model (flatSiteAlgebra f N p J))
    (K : Model (KpAlgebra f N k p J)) :
    ∃ e : H(M) ⟶ H(K), IsIso e ∧
      (∀ (P : Model 𝒞) (r : H(P) ⟶ H(M)), Model.Represents P M (readTests f N p J) r →
        Model.Represents P K (alphaAlgebra f N k p J) (r ≫ e)) ∧
      ∀ (P : Model 𝒞) (r : H(P) ⟶ H(M)) (e' : H(M) ⟶ H(K)),
        Model.Represents P M (readTests f N p J) r →
          Model.Represents P K (alphaAlgebra f N k p J) (r ≫ e') → e' = e := by
  have hF := flatSiteAlgebra_small f N p J
  have hK := KpB_small f N k p J
  have iso (P : Model 𝒞) (r : H(P) ⟶ H(M))
      (hr : Model.Represents P M (readTests f N p J) r) : IsIso r := by
    obtain ⟨E, hE, hr', -⟩ := exists_equivalence P M _ (readTests_isIso f N p J) hF
    obtain rfl := hr.unique hr' hF
    exact hE.isIso_homotopyCategoryHomMk
  have key (P Q : Model 𝒞) (r : H(P) ⟶ H(M)) (q : H(Q) ⟶ H(M)) (e : H(M) ⟶ H(K))
      (hr : Model.Represents P M (readTests f N p J) r)
      (hq : Model.Represents Q M (readTests f N p J) q)
      (he : Model.Represents P K (alphaAlgebra f N k p J) (r ≫ e)) :
      Model.Represents Q K (alphaAlgebra f N k p J) (q ≫ e) := by
    obtain ⟨c, hc⟩ := Model.represents_exists Q P (𝟙 𝒞) (tests_small f N p J)
    have h₁ := hc.comp hr hF
    have h₂ := hc.comp he hK
    have i₁ : 𝟙 𝒞 ≫ readTests f N p J = readTests f N p J := Category.id_comp _
    have i₂ : 𝟙 𝒞 ≫ alphaAlgebra f N k p J = alphaAlgebra f N k p J := Category.id_comp _
    obtain rfl := (i₁ ▸ h₁).unique hq hF
    exact (Category.assoc c r e).symm ▸ i₂ ▸ h₂
  let P := prismaticModel f N p J
  obtain ⟨r, hr⟩ := Model.represents_exists P M (readTests f N p J) hF
  obtain ⟨E, hE, ha, -⟩ := exists_equivalence P K _ (alphaAlgebra_isIso f N k p J) hK
  have := iso P r hr
  have := hE.isIso_homotopyCategoryHomMk
  have he : r ≫ inv r ≫ homMk E = homMk E := IsIso.hom_inv_id_assoc _ _
  refine ⟨inv r ≫ homMk E, inferInstance, fun Q q hq => key P Q r q _ hr hq (he.symm ▸ ha), ?_⟩
  intro Q q e' hq h
  have h' := (key Q P q r e' hq hr h).unique ha hK
  rw [← h', IsIso.inv_hom_id_assoc]

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. Forgetting the products, the comparison is
`adamsAlphaB` from `RΓ_Δ(X_p^(1)/B)` to the totalization on the marked charts. -/
theorem flatSiteAlphaDerived_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (flatSiteAlphaDerived f N k p J)) ≫
        (KpAlgebraUnderlying f N k p J).hom =
      (flatSiteAlgebraUnderlying f N p J).hom ≫ (adamsAlphaB f N k p J).hom :=
  comp_square (algebraToDerived Bc ⋙ raise B) (flatSiteToPrismaticDerived_underlying f N p J)
    (alphaDerived_underlying f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. In the derived category of
`B`-modules in the universe of the scheme, the underlying map is `alphaSmall`. -/
theorem flatSiteAlphaDerived_small [Smooth f] :
    (algebraToDerived Bc).map (flatSiteAlphaDerived f N k p J) ≫ (KpAlgebraSmall f N k p J).hom =
      (flatSiteAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom :=
  comp_square (algebraToDerived Bc) (flatSiteToPrismaticDerived_small f N p J)
    (alphaDerived_small f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. Over `Â` the underlying map is the
equivalence `adamsAlphaSmall` with the derived `p`-completion `Kₚ` of the cohomology of the
uncompleted site. -/
theorem flatSiteAlphaDerived_restrictSmall [Smooth f] :
    (restrictSmall N p J).map ((algebraToDerived Bc).map (flatSiteAlphaDerived f N k p J)) ≫
        (restrictSmall N p J).map (KpAlgebraSmall f N k p J).hom ≫
          (KpSmallUnderlying f N k p J).hom =
      (restrictSmall N p J).map (flatSiteAlgebraSmall f N p J).hom ≫
        (adamsAlphaSmall f N k p J).hom := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adamsAlphaSmall_hom f N k p J).symm)
  exact map_comp_square (restrictSmall N p J) (flatSiteAlphaDerived_small f N k p J) _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. Through the sections of the
prismatic site of `X` the underlying map is `alpha`, the equivalence which proves
`primewise_comparison_exists`. -/
theorem flatSiteAlphaDerived_sections [Smooth f] :
    (Rs).map ((raise B).map ((algebraToDerived Bc).map (flatSiteAlphaDerived f N k p J))) ≫
        (Rs).map (KpAlgebraUnderlying f N k p J).hom ≫ (KpUnderlying f N k p J).inv =
      (Rs).map (flatSiteAlgebraUnderlying f N p J).hom ≫
        (Rs).map (adamsToSections f N p J).hom ≫ alpha f N k p J := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adamsAlpha_factor f N k p J).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adamsAlpha_hom f N k p J).symm)
  exact map_comp_square (Rs) (flatSiteAlphaDerived_underlying f N k p J) _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. For every smooth `X` there is an
equivalence of commutative algebras in the derived category of `B` from the algebra of the flat
prismatic site of `X_p^(1)` to the algebra `Kₚ` of the marked charts. Its underlying map in `D(B)` is
`alphaSmall` on `RΓ_Δ(X_p^(1)/B)`. Over `Â` it is the equivalence with the derived `p`-completion of
the cohomology of the uncompleted site, and it carries the prismatic unit to the unit of `Kₚ`.

Deviation: the base ring lies in `Type`, since `TotalLoc.derivedAlgebras` is defined there. The
product on the target is that of the completed Adams envelopes on the marked charts. A comparison
with a product defined on the completed factorial site is not part of this statement. -/
theorem flatSite_algebra_comparison [Smooth f] :
    ∃ E : Edge (flatSiteDerivedAlgebra f N p J) (KpDerivedAlgebra f N k p J), E.IsEquivalence ∧
      (algebraToDerived Bc).map (homMk E) ≫ (KpAlgebraSmall f N k p J).hom =
        (flatSiteAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom ∧
      (restrictSmall N p J).map ((algebraToDerived Bc).map (homMk E)) ≫
          (restrictSmall N p J).map (KpAlgebraSmall f N k p J).hom ≫
            (KpSmallUnderlying f N k p J).hom =
        (restrictSmall N p J).map (flatSiteAlgebraSmall f N p J).hom ≫
          (adamsAlphaSmall f N k p J).hom ∧
      prismaticUnitSmall f N p J ≫ (adamsAlphaSmall f N k p J).hom = KpUnit f N k p := by
  obtain ⟨E, hE, h⟩ := flatSiteAlphaDerived_edge f N k p J
  refine ⟨E, hE, ?_, ?_, adamsAlphaSmall_unit f N k p J⟩
  · exact h.symm ▸ flatSiteAlphaDerived_small f N k p J
  · exact h.symm ▸ flatSiteAlphaDerived_restrictSmall f N k p J

end Algebra

section Restriction

attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{0}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of (CompletedBase (JointCompletion.prism J) p)
local notation "P₀" => completedBP p (JointCompletion.normalization J)
local notation "d" => overMap π f N p J
local notation "FM(" g ")" => HomotopyCategory.mk (flatSiteDerivedAlgebra g N p J)

/-- Pullback of cochains on the flat prismatic sites along the map of Adams pullbacks, as a
homomorphism of cosimplicial `B`-algebras. -/
@[expose] def flatSiteRestriction : flatSiteAlgebra f N p J ⟶ flatSiteAlgebra (π ≫ f) N p J :=
  restriction (J.structureMap f) (J.structureMap (π ≫ f)) J.normalization p d

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c4. Étale restriction of the algebra of the
flat prismatic site. -/
def flatSiteAlgebraRestriction [Smooth f] : FM(f) ⟶ FM(π ≫ f) :=
  (Model.represents_exists (flatSiteModel f N p J) (flatSiteModel (π ≫ f) N p J)
    (flatSiteRestriction π f N p J) (flatSiteAlgebra_small (π ≫ f) N p J)).choose

theorem flatSiteAlgebraRestriction_represents [Smooth f] :
    Model.Represents (flatSiteModel f N p J) (flatSiteModel (π ≫ f) N p J)
      (flatSiteRestriction π f N p J) (flatSiteAlgebraRestriction π f N p J) :=
  (Model.represents_exists _ _ _ (flatSiteAlgebra_small (π ≫ f) N p J)).choose_spec

/-- The complex underlying the restriction is the geometric pullback `deltaPullback`. -/
theorem flatSiteAlgebraRestriction_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (flatSiteAlgebraRestriction π f N p J)) ≫
        (flatSiteAlgebraUnderlying (π ≫ f) N p J).hom =
      (flatSiteAlgebraUnderlying f N p J).hom ≫ deltaPullback P₀ d := by
  have h := (flatSiteAlgebraRestriction_represents π f N p J).underlying
  have h' : (total B).map (flatSiteRestriction π f N p J) ≫ (flatSiteTotal (π ≫ f) N p J).hom =
      (flatSiteTotal f N p J).hom ≫ deltaPullback P₀ d :=
    restriction_delta (J.structureMap f) (J.structureMap (π ≫ f)) J.normalization p d
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)
  exact (Category.assoc _ _ _).symm

/-- The same identity in the derived category of `B`-modules in the universe of the scheme. -/
theorem flatSiteAlgebraRestriction_small [Smooth f] :
    (algebraToDerived Bc).map (flatSiteAlgebraRestriction π f N p J) ≫
        (flatSiteAlgebraSmall (π ≫ f) N p J).hom =
      (flatSiteAlgebraSmall f N p J).hom ≫ deltaPullbackSmall π f N p J :=
  let _ := mono_hom_iso (raiseRGammaDelta (π ≫ f) N p J)
  descend_natural (raise B) (raise_flatSiteAlgebraSmall f N p J)
    (raise_flatSiteAlgebraSmall (π ≫ f) N p J)
    (flatSiteAlgebraRestriction_underlying π f N p J) (raise_deltaPullbackSmall π f N p J)

/-- Evaluation at the pointed tests commutes with étale restriction of algebras. The two
homomorphisms of cochains are homotopic through homomorphisms of algebras. -/
theorem prismaticToFlatSite_etale [Smooth f] :
    prismaticToFlatSite f N p J ≫ flatSiteAlgebraRestriction π f N p J =
      prismaticAlgebraRestriction π f N p J ≫ prismaticToFlatSite (π ≫ f) N p J := by
  have hD := flatSiteAlgebra_small (π ≫ f) N p J
  have a := (prismaticToFlatSite_represents f N p J).comp
    (flatSiteAlgebraRestriction_represents π f N p J) hD
  have b := (prismaticAlgebraRestriction_represents π f N p J).comp
    (prismaticToFlatSite_represents (π ≫ f) N p J) hD
  let i := replacementMapIso
    (fixedTests_equiv (J.structureMap (π ≫ f)) J.normalization p).choose_spec.choose
  have h := cancel_iso_right (readTests f N p J ≫ flatSiteRestriction π f N p J) i
  exact NaturalStrings.represents_eq (PrismTest.rings (J.structureMap f) J.normalization p)
    (changeLabel π f N p J) ((readTests f N p J ≫ flatSiteRestriction π f N p J) ≫ i.hom)
    (restrictTests π f N p J ≫ readLabels (π ≫ f) N p J)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) i.inv (h.symm ▸ a) b hD

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c2 and c4. The equivalence from the flat site
to all prism tests commutes with étale restriction of algebras. -/
theorem flatSiteToPrismaticDerived_etale [Smooth f] :
    flatSiteToPrismaticDerived f N p J ≫ prismaticAlgebraRestriction π f N p J =
      flatSiteAlgebraRestriction π f N p J ≫ flatSiteToPrismaticDerived (π ≫ f) N p J :=
  inverse_natural_square (prismaticToFlatSite_etale π f N p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c2 and c4. The multiplicative comparison from
the flat prismatic site to the marked charts commutes with étale restriction of algebras. -/
theorem flatSiteAlphaDerived_etale [Smooth f] :
    flatSiteAlphaDerived f N k p J ≫ KpAlgebraRestriction π f N k p J =
      flatSiteAlgebraRestriction π f N p J ≫ flatSiteAlphaDerived (π ≫ f) N k p J :=
  paste_squares (flatSiteToPrismaticDerived_etale π f N p J) (alphaDerived_etale π f N k p J)

end Restriction

end Masullo.ADIV.PrimewiseComparisonUncompleted
