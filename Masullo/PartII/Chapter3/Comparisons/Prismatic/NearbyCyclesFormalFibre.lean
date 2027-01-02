module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFibre_Model

/-!
# Restricting the completed Frobenius fibre along a formal arrow

Complete, Theorem II.3.8.4.1, p. 211. We compare both legs of the integral
recovery diagram before reducing. Only the markings of the tests change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FixedNatural FixedRecovery FiniteFixed Generic HomologicalComplex CochainComplex
attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns

universe u

local notation "N" => ComplexShape.up ℕ

section
private theorem induced_congr {K L : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {v : K ⟶ K} {w : L ⟶ L} {x y : K ⟶ L} (h : v ≫ x = x ≫ w) (k : v ≫ y = y ≫ w)
    (q : x = y) : induced h = induced k := by
  subst y
  rfl
end

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation "J₁" => LiftConstants.testTopology p R
local notation "J₂" => LiftConstants.testTopology p S
local notation "M₁" => FixedRecovery.coefficients p R e
local notation "M₂" => FixedRecovery.coefficients p S e
variable [hcU : Functor.IsContinuous (pullPerfect g).op
    (LiftConstants.testTopology p S) (LiftConstants.testTopology p R)]

local notation "G₁" => ResidueFibre.sections p R
local notation "G₂" => ResidueFibre.sections p S

variable [(formalSheafRestriction g).Additive]
    [(formalSheafRestriction g).PreservesHomology]
    (H : FormalFibreData g (e := e)) (W : Model p R e)

local notation "Z" => formalFibreModel g H W

variable (T : SimplexCategory ⥤ (Reflection.tests p S).FullSubcategoryᵒᵖᵒᵖ)
local notation "T₁" => T ⋙ Functor.op U

/-- The coefficient edges into the common total complex agree. -/
theorem formalFibre_edge :
    FixedNatural.edge J₂ M₂ (Z).I T = FixedNatural.edge J₁ M₁ W.I T₁ := by
  apply HomologicalComplex.hom_ext
  intro n
  erw [FixedNatural.edge_f J₂ M₂ (Z).I T, FixedNatural.edge_f J₁ M₁ W.I T₁, formalFibre_unit]
  rfl

/-- The integral map from Laurent fixed points is unchanged. -/
theorem formalFibre_left : left (Z) T = left W T₁ := by
  unfold left
  exact induced_congr _ _ (formalFibre_edge g H W T)

/-- The cochain map on the actual resolutions. -/
@[expose] def formalFibreFamilies :
    ((G₁).mapHomologicalComplex N).obj W.I.cocomplex ⟶
      ((G₂).mapHomologicalComplex N).obj (Z).I.cocomplex :=
  ((formalFamilyMap g).mapHomologicalComplex N).app W.I.cocomplex

/-- Projection at any target test is projection at the same prism
with its pulled back marking. -/
theorem formalFibreFamilies_proj (n : ℕ) (i : (Reflection.tests p S).FullSubcategoryᵒᵖᵒᵖ) :
    (formalFibreFamilies g H W).f n ≫ limit.π ((Z).I.cocomplex.X n).obj i =
      limit.π (W.I.cocomplex.X n).obj ((U).op.obj i) :=
  limit.pre_π (W.I.cocomplex.X n).obj (U).op i

theorem formalFibreFamilies_comm :
    ((G₁).mapHomologicalComplex N).map W.v.hom ≫ formalFibreFamilies g H W =
      formalFibreFamilies g H W ≫ ((G₂).mapHomologicalComplex N).map (Z).v.hom :=
  ((formalFamilyMap g).mapHomologicalComplex N).naturality W.v.hom

/-- The restriction of integral derived fixed sections on the transported model. -/
@[expose] def formalFibreMap : ResidueFibre.fixed p R e ⟶ ResidueFibre.fixed p S e :=
  (realization W).inv ≫ induced (formalFibreFamilies_comm g H W) ≫ (realization (Z)).hom

/-- Restricting before evaluating a family gives exactly the same cochains. -/
theorem formalFibre_total :
    formalFibreFamilies g H W ≫ totalAugmentation (families T (Z).I.cocomplex) =
      totalAugmentation (families T₁ W.I.cocomplex) := by
  apply HomologicalComplex.hom_ext
  intro n
  erw [comp_f, totalAugmentation_f, totalAugmentation_f, ← assoc]
  exact congrArg (· ≫ _) (formalFibreFamilies_proj g H W n _)

/-- The right leg is evaluation of the same strict family. -/
theorem formalFibre_right :
    formalFibreMap g H W ≫ right (Z) T = right W T₁ := by
  unfold formalFibreMap right
  rw [assoc, assoc, Iso.hom_inv_id_assoc]
  exact congrArg ((realization W).inv ≫ ·)
    (induced_comp _ _ _ (formalFibre_total g H W T))

section
variable {C : Type*} [Category* C] {A B X Y V : C}

private theorem map_evaluation {B₀ : Type*} [Category* B₀] (L : C ⥤ B₀)
    {i : X ⟶ A} {z : A ⟶ B} {b : B ⟶ V} {d : X ⟶ Y} {l : Y ⟶ V}
    (h : i ≫ z ≫ b = d ≫ l) :
    L.map i ≫ L.map z ≫ L.map b = L.map d ≫ L.map l := by
  rw [← L.map_comp z b, ← L.map_comp, h, L.map_comp]

private theorem cancel_evaluation (i : A ≅ X) (j : B ≅ Y)
    {x z : A ⟶ B} {d : X ⟶ Y} {b : B ⟶ V} {l : Y ⟶ V} (hl : IsIso l)
    (hx : x ≫ j.hom = i.hom ≫ d) (hj : j.inv ≫ b = l)
    (hz : i.inv ≫ z ≫ b = d ≫ l) : x = z := by
  rw [← cancel_mono j.hom, ← cancel_mono l, hx, assoc, ← hz, i.hom_inv_id_assoc,
    assoc, ← hj, j.hom_inv_id_assoc]
end

local notation "red" => FiniteFixed.derivedReduction

/-- Paper: Complete II.3.8.4.1, p. 211. For an arbitrary map of formal
targets the finite restriction of fixed points is induced by restriction
of integral families. Both charts may be chosen independently of the model. -/
theorem formalMarked_eq_formalFibreMap (D : RelativeCech p R) (E : RelativeCech p S)
    (he : P.obj.prism.ideal = Ideal.span {e}) (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ) :
    formalMarked g E he hp r = (red (p.val ^ r)).map (formalFibreMap g H W) := by
  let t := simplices he E ⋙ (pullPerfect g).op.op
  let a := formalLift g D E
  have il := isIso_derivedReduction_pow (left W t) p.val (left_iso P.obj.prism W he hp.bijective t) r
  have h₁ : recovery he E ≫ right (Z) (simplices he E) = left W t :=
    (recovery_square he E (Z)).trans (formalFibre_left g H W _)
  have h₂ : recovery he D ≫ formalFibreMap g H W ≫ right (Z) (simplices he E) =
      formalDiagram g a he ≫ left W t := by
    rw [formalFibre_right]
    exact recovery_change he D W (formalTestLift g he a)
  have k₁ := congrArg (red (p.val ^ r)).map h₁
  have k₂ := map_evaluation (red (p.val ^ r)) h₂
  erw [Functor.map_comp] at k₁
  exact cancel_evaluation (FixedNatural.comparison P.obj.prism he D hp.bijective r)
    (FixedNatural.comparison P.obj.prism he E hp.bijective r)
    (l := (red (p.val ^ r)).map (left W t)) il (formalMarked_natural g a he hp r) k₁ k₂

end Masullo.Foundations.PrismaticSite.NearbyAssembly
