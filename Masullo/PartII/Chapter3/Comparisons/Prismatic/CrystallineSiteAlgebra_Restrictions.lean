module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Derived

/-!
# Restrictions of the commutative structure sheaf

Paper: Complete II.3.8.2.1, pp. 208–209. The arrows in the tower are
pullbacks along arrows of crystalline thickenings. Record the square
after identifying the rows with the finite structure sheaves.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening CrystallineTower.Marked
open CrystallineTower.Coherent CrystallineTower.Finite
attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
open Masullo.ADIV.CompletedSupplements
open CrystallineTower.SiteTower CrystallineTower.CechClosureAbelian
open CrystallineTower.Marked.MarkedFamily
open Masullo.ADIV.SmallModel CrystallineCoefficientAlgebras
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] uliftCategory
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

section

private theorem transport_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B X Y : C} (a : A ≅ X) (b : B ≅ Y) (g : X ⟶ Y)
    {P Q : D} (u : F.obj A ≅ P) (v : F.obj B ≅ Q) :
    F.map g ≫ F.map b.inv ≫ v.hom =
      (F.map a.inv ≫ u.hom) ≫ u.inv ≫ F.map (a.hom ≫ g ≫ b.inv) ≫ v.hom := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp,
    ← Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc]

end

universe u

section

variable {D : Type u} [CommRing D] (p : Nat.Primes)
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (δ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))
  {I : Type u} [SmallCategory I] (E : AffineFamily p δ g (ℕᵒᵖ × I))

/-- Identify precision maps of an affine family as restriction of sections
on the two finite thickenings included into the small crystalline site. -/
@[expose] def IsRestriction
    (d : ∀ n, I ⥤ (CrystallineThickening (finiteSite p δ g n))ᵒᵖ)
    (e : ∀ n, d n ⋙ (inclusion p δ g n).op ≅ (Functor.curry.obj E.functor).obj (op n))
    {m n : ℕ} (t : op m ⟶ op n) (i : I)
    (a : ((onFamily p δ g E).obj (op m)).obj i ⟶ ((onFamily p δ g E).obj (op n)).obj i) :
    Prop :=
  (forget₂ (CommAlgCat.{u} D) CommRingCat.{u}).map a ≫
        (onFamilyFinite p δ g E n (d n) (e n)).hom.app i =
      (onFamilyFinite p δ g E m (d m) (e m)).hom.app i ≫
        (finiteStructure p δ g m).inv.app ((d m).obj i) ≫
          (structureAlgebras p δ g ⋙ forget₂ _ CommRingCat.{u}).map ((e m).hom.app i ≫
            ((Functor.curry.obj E.functor).map t).app i ≫ (e n).inv.app i) ≫
              (finiteStructure p δ g n).hom.app ((d n).obj i)

/-- The maps of the affine family are the restrictions along the
induced arrows of the included finite diagrams. -/
theorem onFamilyFinite_map
    (d : ∀ n, I ⥤ (CrystallineThickening (finiteSite p δ g n))ᵒᵖ)
    (e : ∀ n, d n ⋙ (inclusion p δ g n).op ≅ (Functor.curry.obj E.functor).obj (op n))
    {m n : ℕ} (t : op m ⟶ op n) (i : I) :
    IsRestriction p δ g E d e t i (((onFamily p δ g E).map t).app i) :=
  transport_square (structureAlgebras p δ g ⋙ forget₂ _ CommRingCat.{u})
    ((e m).app i) ((e n).app i) (((Functor.curry.obj E.functor).map t).app i)
    ((finiteStructure p δ g m).app ((d m).obj i))
    ((finiteStructure p δ g n).app ((d n).obj i))

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "V" => values p N f

/-- A change of precision of the evaluated rings is restriction of
functions along the indicated arrow between the two finite objects
viewed in the small crystalline site. -/
theorem finiteValues_map {m n : ℕ} (t : op m ⟶ op n) (i : Index) :
    @IsRestriction S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _
      (family p N f) (finiteThickenings p N f) (finiteThickeningsIso p N f) m n t i
      (((V).map t).app i) :=
  @onFamilyFinite_map S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _
    (family p N f) (finiteThickenings p N f) (finiteThickeningsIso p N f) m n t i

end

section

variable {D I : Type} [CommRing D] [SmallCategory I] (T : ℕᵒᵖ ⥤ I ⥤ CommAlgCat.{0} D)

/-- The class of an edge is the leg of the coherent cone at a
specified precision, with the canonical identification of vertices. -/
@[expose] def IsTowerLeg (n : ℕᵒᵖ) (e : Edge (derivedAlgebra (strings (limit T)))
    (derivedAlgebra (strings (T.obj n)))) : Prop :=
  eqToHom (congrArg HomotopyCategory.mk (towerCone_tip T).symm) ≫
    Reindex.leg (totalAlgebras D).functor (towerCone T) (towerCone_base T) (ULift.up n) =
      homMk e

private theorem actual_leg (n : ℕᵒᵖ) :
    IsTowerLeg T n (onStrings (limit.π T n)) :=
  towerCone_leg T n

end

variable {A : Type} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "V" => values p N f

/-- The finite projections used for the comparison are the legs of
the coherent limiting algebra cone. -/
theorem siteAlgebra_leg (n : ℕ) : IsTowerLeg (V) (op n) (project p N f n) :=
  actual_leg (V) (op n)

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
