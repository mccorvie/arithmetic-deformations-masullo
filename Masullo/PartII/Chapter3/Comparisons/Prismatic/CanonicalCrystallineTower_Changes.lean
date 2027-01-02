module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Levels
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal

/-!
# Change of the marked family

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204.

Let `M` and `M'` be two choices of marked Adams diagonals on all charts of `f`. There is one map
`M.change M'` of diagrams of algebras over the completed base which keeps the labels of the unraised
variables. We reduce it modulo `IB` and modulo `pᵐ`. The resulting maps commute with the changes of
precision and with the identifications of `M` and `M'` with the ordinary PD envelopes.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "step" h:arg => Ideal.Quotient.factorPow (pI S) h

private theorem restriction_one (C : DiagonalChart f) (x : Finite.sections C) :
    restriction (𝟙 C) x = x := by
  change X.presheaf.map (𝟙 (Opposite.op C.U)) x = x
  rw [X.presheaf.map_id]
  rfl

/-- The identity arrow does not change the labels. -/
theorem movedVariable_id (i : DiagonalChart f × SimplexCategory)
    (v : Fin (i.2.len+1) × i.1.V) : movedVariable (𝟙 i) v = v :=
  Prod.ext rfl (Subtype.ext (restriction_one i.1 v.2.val))

namespace MarkedFamily

variable (M M' M'' : MarkedFamily p N f)

section Algebras

variable {M M'} in
/-- A map between the diagrams of two marked families keeps the labels if it sends every unraised
variable to the unraised variable with the same label. -/
@[expose] def KeepsLabels (a : M.algebras ⟶ M'.algebras) : Prop :=
  ∀ (i : DiagonalChart f × SimplexCategory) (v : Fin (i.2.len+1) × i.1.V),
    (a.app i).hom ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 (MvPolynomial.X v)) =
      (M'.diagram i.1).polynomialMap (M'.adams i.1) i.2 (MvPolynomial.X v)

private theorem change_exists (C : DiagonalChart f) :
    ∃ d : (M.diagram C).algebras ⟶ (M'.diagram C).algebras,
      ∀ (a : SimplexCategory) (v : Fin (a.len+1) × C.V),
        (d.app a).hom ((M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X v)) =
          (M'.diagram C).polynomialMap (M'.adams C) a (MvPolynomial.X v) := by
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N (Finite.chart N C) p
  obtain ⟨α, hα, _⟩ := evaluation_existsUnique F (M.diagram C) hF
  obtain ⟨β, hβ, _⟩ := evaluation_existsUnique F (M'.diagram C) hF
  obtain ⟨r, _, d, hr, _, hd, hx, _⟩ := evaluation_restriction (restriction (𝟙 C))
    (restriction_generators (𝟙 C)) F (M.diagram C) F (M'.diagram C) hF (M.adams C) hF (M'.adams C)
    α hα β hβ
  refine ⟨d, fun a v => (hx a v).trans ?_⟩
  exact congrArg (fun z => (M'.diagram C).polynomialMap (M'.adams C) a (MvPolynomial.X z))
    (Prod.ext rfl (Subtype.ext (restriction_one C v.2.val)))

private theorem term_ext {i j : DiagonalChart f × SimplexCategory}
    {k l : M.algebras.obj i ⟶ M'.algebras.obj j}
    (h : ∀ v, k.hom ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 (MvPolynomial.X v)) =
      l.hom ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 (MvPolynomial.X v))) : k = l :=
  Interpolation.HodgeTateSpectral.adams_ext (M.diagram i.1) (M'.diagram j.1)
    (M.adams i.1) (M'.adams j.1) i.2 j.2 (j.1.envelope_flat j.2.len N) h

/-- A map which keeps the labels is unique. -/
theorem keepsLabels_unique {a b : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    (hb : KeepsLabels b) : a = b :=
  NatTrans.ext (funext fun i => term_ext M M' fun v => (ha i v).trans (hb i v).symm)

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. The map between the diagrams of two marked families
which keeps the labels of the unraised variables. -/
def change : M.algebras ⟶ M'.algebras where
  app i := (M.change_exists M' i.1).choose.app i.2
  naturality i j g := by
    refine term_ext M M' fun v => ?_
    have h (k : DiagonalChart f × SimplexCategory) := (M.change_exists M' k.1).choose_spec k.2
    exact (congrArg ((M.change_exists M' j.1).choose.app j.2).hom
      (M.algebras_substitution g v)).trans ((h j _).trans
        ((congrArg (M'.algebras.map g).hom (h i v)).trans (M'.algebras_substitution g v)).symm)

/-- The change of family keeps the labels. -/
theorem change_keepsLabels : KeepsLabels (M.change M') := fun i =>
  (M.change_exists M' i.1).choose_spec i.2

/-- The change from a family to itself is the identity. -/
theorem change_refl : M.change M = 𝟙 _ :=
  M.keepsLabels_unique M (M.change_keepsLabels M) fun _ _ => rfl

/-- Changes of family compose. -/
theorem change_trans : M.change M' ≫ M'.change M'' = M.change M'' :=
  M.keepsLabels_unique M'' (fun i v =>
    (congrArg ((M'.change M'').app i).hom (M.change_keepsLabels M' i v)).trans
      (M'.change_keepsLabels M'' i v)) (M.change_keepsLabels M'')

end Algebras

section Fibres

variable {M M'} (a : M.algebras ⟶ M'.algebras)

/-- The reduction modulo `IB` of a map between the diagrams of two families. -/
@[expose] def fibreMap : M.fibre ⟶ M'.fibre := Functor.whiskerRight a (cartierFibre IB)

/-- The reduction modulo `IB`, as a map of diagrams of `S`-modules. -/
@[expose] def fibreModuleMap : M.fibreModules ⟶ M'.fibreModules :=
  Functor.whiskerRight (fibreMap a) (forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ _ (ModuleCat S))

/-- The reduction modulo `IB` and `pᵐ`, as a map of diagrams of modules over `S/pᵐ`. -/
@[expose] def quotientModuleMap (m : ℕ) : M.quotientModules m ⟶ M'.quotientModules m :=
  Functor.whiskerRight (Functor.whiskerRight (fibreMap a) (primePowerReduction G p m))
    (forget₂ (CommAlgCat (R m)) (AlgCat (R m)) ⋙ forget₂ _ (ModuleCat (R m)))

/-- The reductions of a map commute with the changes of precision. -/
theorem quotientModuleMap_reduction {m n : ℕ} (h : n ≤ m) :
    M.quotientReduction h ≫ Functor.whiskerRight (quotientModuleMap a n)
        (ModuleCat.restrictScalars (step h)) =
      quotientModuleMap a m ≫ M'.quotientReduction h := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The reduction from `S` to `S/pᵐ` commutes with a map of families. -/
theorem fibreReduction_map (m : ℕ) :
    M.fibreReduction m ≫ Functor.whiskerRight (quotientModuleMap a m)
        (ModuleCat.restrictScalars (red m)) =
      fibreModuleMap a ≫ M'.fibreReduction m :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => by rfl))

/-- The map of towers of diagrams of `S`-modules induced by a map of families. -/
@[expose] def towerMap : M.tower ⟶ M'.tower where
  app m := Functor.whiskerRight (quotientModuleMap a m.unop)
    (ModuleCat.restrictScalars (red m.unop))
  naturality m n h := by
    have k := congrArg (fun t => Functor.whiskerRight t
      (ModuleCat.restrictScalars.{u} (red m.unop))) (quotientModuleMap_reduction a (leOfHom h.unop))
    exact k

variable {a}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identification with the completed PD envelopes
does not depend on the marked family. -/
theorem fibreMap_iso (ha : KeepsLabels a) : fibreMap a ≫ M'.fibreIso.hom = M.fibreIso.hom := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (markedTermEquiv_square _ (M.adams i.1) _ (M'.adams i.1) (𝟙 i) (a.app i) fun v =>
    (ha i v).trans ?_).trans ?_
  · exact congrArg (fun w => (M'.diagram i.1).polynomialMap (M'.adams i.1) i.2 (MvPolynomial.X w))
      (movedVariable_id i v).symm
  · exact (congrArg (_ ≫ ·) ((completedPDAlgebras p N f).map_id i)).trans (Category.comp_id _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At precision `m` a change of family commutes with
the identifications with the ordinary PD quotients. -/
theorem quotientModuleMap_iso (ha : KeepsLabels a) (m : ℕ) :
    quotientModuleMap a m ≫ (M'.quotientModuleIso m).hom = (M.quotientModuleIso m).hom := by
  have h : Functor.whiskerRight (fibreMap a) (primePowerReduction G p m) ≫ (M'.quotientIso m).hom =
      (M.quotientIso m).hom := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (precisionIso p N f m).hom) ?_)
    exact (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg (fun t => Functor.whiskerRight t (primePowerReduction G p m)) (fibreMap_iso ha))
  exact (Functor.whiskerRight_comp _ _ _).symm.trans (congrArg (fun t => Functor.whiskerRight t
    (forget₂ (CommAlgCat (R m)) (AlgCat (R m)) ⋙ forget₂ _ (ModuleCat (R m)))) h)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A change of family commutes with the isomorphisms
of towers to the ordinary PD quotients. -/
theorem towerMap_iso (ha : KeepsLabels a) : towerMap a ≫ M'.towerIso.hom = M.towerIso.hom :=
  NatTrans.ext (funext fun m => congrArg (fun t => Functor.whiskerRight t
    (ModuleCat.restrictScalars.{u} (red m.unop))) (quotientModuleMap_iso ha m.unop))

end Fibres

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
