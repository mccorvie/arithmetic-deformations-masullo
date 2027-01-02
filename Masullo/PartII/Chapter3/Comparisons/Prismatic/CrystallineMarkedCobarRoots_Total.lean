module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Diagram
public import Masullo.GeneralBases.Sec5
import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Total comparison over the ambient cobar resolution

Paper: Complete Theorem II.3.8.2.1, p. 208. The coefficient degree comes
first, so that the differential in rooted or simplex degree has sign
`(-1)^q` in coefficient degree `q`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

open HomologicalComplex₂ Preadditive
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

section
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

-- Exchange the axes to apply the first-quadrant row comparison, as in
-- NearbyCycles.Descent.TorsionColumns.
private local instance cochainSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change _ * 1 = (-1 : ℤˣ)^q * (-1)^((p+1)*q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change _ = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]
    rfl

/-- Quasi-isomorphisms in each fixed coefficient degree induce a
quasi-isomorphism on first-quadrant total complexes. -/
theorem total_quasiIso {B D : HomologicalComplex₂ C upN upN} (f : B ⟶ D)
    (h : ∀ q, QuasiIso (f.f q)) : QuasiIso (total.map f upN) := by
  let g : B.flip ⟶ D.flip := (flipFunctor C upN upN).map f
  have hu : QuasiIso (total.map g upN) :=
    Masullo.ADII.Descent.quasiIso_totalMap_of_rows g (fun q ↦ h q)
  apply quasiIso_of_arrow_mk_iso (total.map g upN) _
    (Arrow.isoMk (B.totalFlipIso upN) (D.totalFlipIso upN) ?_)
  change (B.totalFlipIso upN).hom ≫ total.map f upN = total.map g upN ≫ (D.totalFlipIso upN).hom
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro q p h
  simp only [HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    ιTotal_map, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
  rfl

end

namespace Placement

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c) {i j : J}
local notation "x₀" i:arg => Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "E" => (Site P X)ᵒᵖ
local notation "R" => P.obj.carrier

instance rootedZero : T.rooted.PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact NatTrans.ext (funext fun i => rfl)

instance alternatingZero : T.alternating.PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact NatTrans.ext (funext fun i => rfl)

instance constantZero (B : Type u) [CommRing B] (I Y : Type (u + 1))
    [SmallCategory I] [SmallCategory Y] :
    ((complexFunctor (J := Y) ⋙ Functor.const I) ⋙ assemble B I).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    exact NatTrans.ext (funext fun i => rfl)

variable (M : (Site P X)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))

/-- Both differentials and every chart transition in a single bicomplex. -/
@[expose] def double :
    HomologicalComplex₂ (J ⥤ ModuleCat.{u + 1} R) upN upN :=
  (T.rooted.mapHomologicalComplex upN).obj (cobar M)

/-- Chart action on all coordinates of the rooted cobar bicomplex. -/
theorem double_apply (a : i ⟶ j) (q n : ℕ) (x : Cochains (T.forget i ⋙ cbObj M q) n)
    (σ : Fin (n + 1) ⥤ Rooted (x₀ j)) (τ : Fin (q + 1) ⥤ E)
    (g : (T.forget j).obj (σ.obj (Fin.last n)) ⟶ τ.obj 0) :
    cbEv M τ g (((((T.double M).X q).X n).map a).hom x σ) =
      cbEv M τ (T.transport a (σ.obj (Fin.last n)).obj ≫ g) (x (σ ⋙ reindex F a)) :=
  pull_cobar M (reindex F a) (T.forget_eq a) q n x σ τ g

/-- Restriction on both degrees of the global bicomplex. -/
@[expose] def doubleRestriction :
    (((complexFunctor ⋙ Functor.const J) ⋙ assemble R J).mapHomologicalComplex upN).obj
      (cobar M) ⟶ T.double M :=
  (T.restriction.mapHomologicalComplex upN).app (cobar M)

/-- Comparison from alternating complexes for a complex of ambient coefficients. -/
@[expose] def totalNerve (K : CochainComplex (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ) :
    total ((T.alternating.mapHomologicalComplex upN).obj K) upN ⟶
      total ((T.rooted.mapHomologicalComplex upN).obj K) upN :=
  total.map ((T.nerve.mapHomologicalComplex upN).app K) upN

/-- The comparison remains a quasi-isomorphism on total complexes,
in particular when the ambient complex is the cobar resolution. -/
theorem totalNerve_quasiIso (K : CochainComplex (E ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ℕ) :
    QuasiIso (T.totalNerve K) :=
  total_quasiIso ((T.nerve.mapHomologicalComplex upN).app K) fun q => T.nerve_quasiIso (K.X q)

end Placement

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
