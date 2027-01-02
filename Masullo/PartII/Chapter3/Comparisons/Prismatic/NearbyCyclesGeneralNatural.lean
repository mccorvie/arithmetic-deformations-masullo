module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralClosed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.LaurentUnit

/-!
# Naturality and the constant section in the closed-fibre formula
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits Opposite CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison Masullo.ADIV.Interpolation.NearbyCycles.Descent
open NearbyRoof LiftConstants

universe u
variable (p : Nat.Primes) [Fact p.val.Prime] (R : CommRingCat.{u})

local notation "S" => CochainComplex.singleFunctor AddCommGrpCat 0

section Squares

variable {C : Type*} [Category* C] [Abelian C]
  {A B D E : CochainComplex C ℤ} {a : A ⟶ A} {b : B ⟶ B}

private theorem section_square (m : ℕ) {f : A ⟶ B} {g : D ⟶ E}
    {i : D ⟶ A} {j : E ⟶ B} (h : a ≫ f = f ≫ b)
    (hi : i ≫ a = 0) (hj : j ≫ b = 0) (he : i ≫ f = g ≫ j) :
    finiteSection m i a hi ≫ fibreSquare m f f h = reduceMap m g ≫ finiteSection m j b hj := by
  have hz : (g ≫ j) ≫ b = 0 := by rw [assoc, hj, comp_zero]
  exact (finiteSection_square m i hi f f h _ hz he).trans
    (finiteSection_precomp m g j b hj hz).symm

end Squares

/-- Integer-valued locally constant functions on the closed fibre. -/
@[expose] def sections : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  Sharp.modFunctor p.val ⋙ Sharp.functions (ULift.{u+1} (ZMod 0))

/-- Constants inside the functions on the closed fibre. -/
@[expose] def constant : AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ (sections p).obj R :=
  AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
    (X := PrimeSpectrum ((Sharp.modFunctor p.val).obj R)))

/-- Integral constants in the uncompleted coefficients. -/
@[expose] def one : AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ additive.obj R :=
  sendOne (G := additive.obj R) (ULift.up (1 : R))

theorem constant_lift :
    one R ≫ (complete p).app R = constant p R ≫ (lift p.val).app R := by
  apply AddCommGrpCat.ext
  intro z
  let h := first_lifting p.val R
  let ι := scalar ((completion p.val).obj R)
  let f := LocallyConstant.const (PrimeSpectrum (ModP R p.val)) (show ULift.{u+1} (ZMod 0) from z)
  have e : evaluate h ι f = ι z := by
    refine (specification h ι f).unique (fun x => ?_) h.surj h.radical
    exact ⟨1, by rw [map_one]; exact x.isPrime.one_notMem, rfl⟩
  apply ULift.ext
  change ((LiftConstants.unit p.val).app R).hom (z.down • (1 : R)) = evaluate h ι f
  rw [e, zsmul_one, map_intCast]
  rfl

variable (φ : R ⟶ R)

/-- The fixed section defined by one in the uncompleted ring. -/
theorem one_fixed : (S).map (one R) ≫ (𝟙 _ - (S).map (additive.map φ)) = 0 := by
  have h : one R ≫ additive.map φ = one R :=
    (sendOne_comp _ _).trans (congrArg (sendOne (G := additive.obj R)) (congrArg ULift.up (map_one φ.hom)))
  rw [Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp, h, sub_self]

/-- The canonical scalar map before completion. -/
@[expose] def rawUnit (m : ℕ) :
    mappingCone (m • 𝟙 ((S).obj (AddCommGrpCat.of (ULift.{u+1} ℤ)))) ⟶ raw R φ m :=
  finiteSection m _ _ (one_fixed R φ)

theorem rawUnit_square (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val) (m : ℕ) :
    rawUnit R φ m ≫ toComplete p R φ m =
      reduceMap m ((S).map (constant p R)) ≫ fromFunctions p R φ hφ m := by
  refine section_square m (complete_square p R φ) (one_fixed R φ) (fixed_single p R φ hφ) ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (S).map (constant_lift p R)).trans
    (Functor.map_comp _ _ _))

section Restrict

variable {R} {D : CommRingCat.{u}} {φ} {ψ : D ⟶ D} (g : R ⟶ D)

theorem square (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}) (h : φ ≫ g = g ≫ ψ) :
    (𝟙 _ - (S).map (F.map φ)) ≫ (S).map (F.map g) =
    (S).map (F.map g) ≫ (𝟙 _ - (S).map (F.map ψ)) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id, ← (S).map_comp,
    ← (S).map_comp, ← F.map_comp, ← F.map_comp, h]

/-- Change of uncompleted coefficients along an equivariant ring map. -/
@[expose] def rawMap (h : φ ≫ g = g ≫ ψ) (m : ℕ) : raw R φ m ⟶ raw D ψ m :=
  fibreSquare m _ _ (square g additive h)

/-- Change of completed coefficients along an equivariant ring map. -/
@[expose] def completedMap (h : φ ≫ g = g ≫ ψ) (m : ℕ) :
    completed p R φ m ⟶ completed p D ψ m :=
  fibreSquare m _ _ (square g (groups p.val) h)

theorem complete_natural (h : φ ≫ g = g ≫ ψ) (m : ℕ) :
    rawMap g h m ≫ toComplete p D ψ m =
      toComplete p R φ m ≫ completedMap p g h m := by
  have e := congrArg (S).map ((complete p).naturality g)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact fibreSquare_comm m _ _ _ _ e e

theorem functions_natural (h : φ ≫ g = g ≫ ψ)
    (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val)
    (hψ : ∀ x, Sharp.modMap p.val ψ.hom x = x ^ p.val) (m : ℕ) :
    fromFunctions p R φ hφ m ≫ completedMap p g h m =
      reduceMap m ((S).map ((sections p).map g)) ≫ fromFunctions p D ψ hψ m := by
  refine section_square m (square g _ h) (fixed_single p R φ hφ) (fixed_single p D ψ hψ) ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (S).map
    ((lift p.val).naturality g).symm).trans (Functor.map_comp _ _ _))

end Restrict

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
