module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_SpecialFibre
public import Masullo.PartII.Chapter2.Globalisation.CupProducts
public import Masullo.PartII.Chapter2.Globalisation.Forms
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Products
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison

/-!
# A multiplicative comparison of complexes

Paper: Complete I.3.5.5.1, pp. 107–108. The inclusion of the normalization and the
specified comparison to the de Rham complex are multiplicative quasi-isomorphisms.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Ordered

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open KaehlerDifferential
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "D₀" n:max => CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z" => Functor.obj (diagonalAlgebras F) E
local notation "V" n:max => (Functor.obj Z ⦋n⦌ : CommAlgCat R)
local notation "A" => (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
local notation "Ω" n:max => ⋀[A]^n (KaehlerDifferential R A)
local notation "ω" => KaehlerDifferential R A
local notation "W" => ExteriorAlgebra A ω
local notation "φ" n:max => forms F E n
local notation "v" n:max => vertex F E ⦋n⦌ (Fin.last n)
local notation "ℓ" n:max => readLevel (D₀ n)
local notation "δ" n:max => CosimplicialObject.δ Z (Fin.last (n+1))
local notation "σ" n:max => CosimplicialObject.σ Z (Fin.last n)

open Masullo.ADIV.PrimeComparison.HodgeTateCup
local notation "S" => Functor.obj (specialNerve F) E
local notation "X" => Functor.obj (specialModules F) E
local notation "Y" => Functor.obj (diagonalModules F) E
local notation "π" => NatTrans.app (SpecialComparison.comparison F) E
local notation "β" => NatTrans.app (specialToForms F) E
local notation "T" n:max => RelativeTotal.term X n

open Masullo.PartII.Chapter2
open Masullo.PartII.Chapter2.FactorialNerve (Multiplicative)
open AlgebraicTopology
local notation "K" => RelativeTotal.normalized X
local notation "L" => Functor.obj algebraCochains S
local notation "ι₀" => NatTrans.app (RelativeTotal.inclusion R) X

theorem normalized_cup_val {i j n : ℕ} (h : i+j=n) (x : T i) (y : T j) :
    ((ι₀).f n).hom (specialCup F E h x y) =
      (alternatingProduct S).mul h (((ι₀).f i).hom x) (((ι₀).f j).hom y) := by
  change (ι₀).f n (specialCup F E h x y) = frontBack S h ((ι₀).f i x) ((ι₀).f j y)
  rw [inclusion_val, inclusion_val, inclusion_val]
  rfl

private theorem incl_d (n : ℕ) (x : T n) :
    ((ι₀).f (n+1)).hom (((K).d n (n+1)).hom x) =
      ((L).d n (n+1)).hom (((ι₀).f n).hom x) :=
  ConcreteCategory.congr_hom ((ι₀).comm n (n+1)).symm x

theorem special_leibniz {i j n : ℕ} (h : i+j=n) (x : T i) (y : T j) :
    ((K).d n (n+1)).hom (specialCup F E h x y) =
      specialCup F E (show i+1+j=n+1 by omega) (((K).d i (i+1)).hom x) y +
        (-1 : ℤ)^i • specialCup F E (show i+(j+1)=n+1 by omega) x (((K).d j (j+1)).hom y) := by
  have hi : Function.Injective ((ι₀).f (n+1)).hom := by
    intro a b e
    apply Subtype.ext
    exact (inclusion_val X (n+1) a).symm.trans (e.trans (inclusion_val X (n+1) b))
  apply hi
  erw [map_add, map_zsmul, incl_d, normalized_cup_val, normalized_cup_val, normalized_cup_val,
    incl_d, incl_d]
  exact (alternatingProduct S).leibniz h _ _

/-- The cochain product on the normalization of the actual termwise special fibre. -/
@[expose] def normalizedCup : CochainProduct K where
  mul h := specialCup F E h
  leibniz h := special_leibniz F E h

theorem inclusion_mul :
    Multiplicative ι₀ (normalizedCup F E) (alternatingProduct S) :=
  fun i j x y => normalized_cup_val F E rfl x y

theorem inclusion_unit :
    (ι₀).f 0 (specialUnit F E) = (1 : (S).obj ⦋0⦌) :=
  inclusion_val X 0 (specialUnit F E)

theorem to_forms_mul :
    Multiplicative β (normalizedCup F E) (wedgeProduct E.obj) := by
  intro i j x y
  refine (special_wedge F E i j x y).trans ?_
  apply Subtype.ext
  exact (exteriorPower.coe_degCongr rfl _).symm

theorem multiplicative_comparison :
    QuasiIso ι₀ ∧ Multiplicative ι₀ (normalizedCup F E) (alternatingProduct S) ∧
    (ι₀).f 0 (specialUnit F E) = (1 : (S).obj ⦋0⦌) ∧
    QuasiIso β ∧ Multiplicative β (normalizedCup F E) (wedgeProduct E.obj) ∧
    ((β).f 0 (specialUnit F E) : Ω 0).val = (1 : W) :=
  ⟨inclusion_quasiIso X, inclusion_mul F E, inclusion_unit F E, specialToForms_quasiIso F E,
    to_forms_mul F E, special_unit F E⟩

end Masullo.ADII.Scholze.SpecialComparison.Ordered
