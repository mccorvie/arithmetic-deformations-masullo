module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Laws
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Differential
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge

/-! # A functorial Barratt–Eccles algebra on the injection bar -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex Equiv
open Masullo.ADII.Higher BarrattEccles InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}

/-- Every law of the multilinear action, including the homogeneous substitution signs. -/
theorem laws (A : ChainAlgebra R) : (ops A).Laws where
  unit := unit_run A
  equivariant := equivariant A
  substitute := substitution A
  differential := differential A
  nullary := nullary_run A
  binary := binary_run A

end RealizationBE

variable {R : CommRingCat.{0}}

/-- Paper: Complete I.1.6.4.3, p. 46. The full dg action on the realization
of an injection algebra, over the original coefficient ring. -/
@[expose] def realizationBEAlgebra (A : ChainAlgebra R) : BEAlgebra R :=
  ⟨RealizationBE.ops A, RealizationBE.laws A⟩

/-- The operad action on each homogeneous tuple is the given chain map. -/
theorem realizationBEAlgebra_run (A : ChainAlgebra R) {r : ℕ}
    (a : Homogeneous ((EInfinity.BE R).obj r))
    (x : Fin r → (Σ i : ℤ, ↥(((realization R).obj A).X i))) :
    RealizationBE.elem (K := (realization R).obj A) ((realizationBEAlgebra A).run a x) =
      ((RealizationBE.parameter a).pair
        (Element.pack fun i ↦ RealizationBE.elem (K := (realization R).obj A) (x i))).map
        (dgAction A r) :=
  (RealizationBE.run A a x).trans (evaluate_eq A a _)

/-- Realization sends all strict maps to strict dg algebra maps. -/
@[expose] def realizationBEFunctor (R : CommRingCat.{0}) :
    ChainAlgebra R ⥤ BEAlgebra R where
  obj := realizationBEAlgebra
  map {A B} f := {
    map := (realization R).map f
    action := by
      intro r n p a x
      have h := RealizationBE.natural f (r := r) ⟨n,a⟩ (fun i ↦ ⟨p i,x i⟩)
      exact eq_of_heq (Element.mk.inj h).2 }
  map_id A := BEAlgebra.Hom.ext ((realization R).map_id A)
  map_comp f g := BEAlgebra.Hom.ext ((realization R).map_comp f g)

theorem realizationBEFunctor_forget (R : CommRingCat.{0}) :
    realizationBEFunctor R ⋙ BEAlgebra.forget R = realization R := rfl

/-- The singleton test for strict algebra equivalences on realizations. -/
theorem realizationBEFunctor_weak_iff {A B : ChainAlgebra R} (f : A ⟶ B) :
    BEQuasiIso R ((realizationBEFunctor R).map f) ↔
      QuasiIso (f.app (FintypeCat.of (Fin 1))) := by
  have := singletonToRealization_quasiIso A
  have := singletonToRealization_quasiIso B
  change QuasiIso ((realization R).map f) ↔ _
  rw [← quasiIso_iff_comp_left (singletonToRealization A), singletonToRealization_natural,
    quasiIso_iff_comp_right]

/-- Any singleton quasi-isomorphism gives a strict one-arrow zigzag. -/
theorem realizationBEZigzag {A B : ChainAlgebra R} (f : A ⟶ B)
    (hf : QuasiIso (f.app (FintypeCat.of (Fin 1)))) :
    BEZigzag (realizationBEAlgebra A) (realizationBEAlgebra B) :=
  Relation.EqvGen.rel _ _ ⟨(realizationBEFunctor R).map f, (realizationBEFunctor_weak_iff f).mpr hf⟩

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite.Comparison
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "RH" => CommRingCat.of Habiro

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The contravariant global dg algebra
functor with its operations already defined over the uncompleted Habiro ring. -/
@[expose] def globalBEFunctor : SmSchᵒᵖ ⥤ BEAlgebra RH :=
  Descent.smoothSchemes.ι.op ⋙ globalAlgebra ⋙ realizationBEFunctor RH

theorem globalBEFunctor_forget :
    globalBEFunctor ⋙ BEAlgebra.forget RH = Descent.smoothSchemes.ι.op ⋙ globalRealization := rfl

end Masullo.Complete.EInfinity
