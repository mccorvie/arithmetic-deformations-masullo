module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Pairing

/-!
# Bilinear maps of presheaves with line factors

Used for Complete, Theorem II.3.8.3.1, pp. 209–210. A bilinear map `F × G → H` of presheaves of
modules and a bilinear map `L × K → T` of modules give a bilinear map
`(F ⊗ L) × (G ⊗ K) → H ⊗ T`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory Opposite
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u

/-- Bilinear maps on two tensor products agree if they agree on pure tensors. -/
theorem tensor_ext₂ {S M M' K K' T : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup M'] [Module S M'] [AddCommGroup K] [Module S K] [AddCommGroup K'] [Module S K']
    [AddCommGroup T] [Module S T] {b b' : (M ⊗[S] K) →ₗ[S] (M' ⊗[S] K') →ₗ[S] T}
    (h : ∀ x l y m, b (x ⊗ₜ l) (y ⊗ₜ m) = b' (x ⊗ₜ l) (y ⊗ₜ m)) : b = b' :=
  TensorProduct.ext' fun x l => TensorProduct.ext' fun y m => h x l y m

variable {D : Type*} [Category* D] {R : Type u} [CommRing R]
  {F G H : Dᵒᵖ ⥤ ModuleCat.{u + 1} R} {L K T : ModuleCat.{u} R}

/-- The tensor product of a bilinear map of presheaves with a bilinear map of modules. -/
@[expose] def twistPairing (b : pairs F G ⟶ H) (m : L →ₗ[R] K →ₗ[R] T) :
    pairs (F ⋙ tensorFunctor L) (G ⋙ tensorFunctor K) ⟶ H ⋙ tensorFunctor T :=
  ofBilinear (F := F ⋙ tensorFunctor L) (G := G ⋙ tensorFunctor K) (H := H ⋙ tensorFunctor T)
    (fun V => TensorProduct.map₂ (pairing b V) m) (fun V W r x y => by
      let a : (F.obj (op W) ⊗[R] L) →ₗ[R] (F.obj (op V) ⊗[R] L) := (F.map r.op).hom.rTensor L
      let c : (G.obj (op W) ⊗[R] K) →ₗ[R] (G.obj (op V) ⊗[R] K) := (G.map r.op).hom.rTensor K
      let d : (H.obj (op W) ⊗[R] T) →ₗ[R] (H.obj (op V) ⊗[R] T) := (H.map r.op).hom.rTensor T
      have e : (TensorProduct.map₂ (pairing b W) m).compr₂ d =
          (TensorProduct.map₂ (pairing b V) m).compl₁₂ a c :=
        tensor_ext₂ fun x l y k => congrArg (· ⊗ₜ[R] m l k) (pairing_restrict b r x y)
      exact LinearMap.congr_fun (LinearMap.congr_fun e x) y)

/-- On pure tensors the two bilinear maps are applied separately. -/
theorem twistPairing_tmul (b : pairs F G ⟶ H) (m : L →ₗ[R] K →ₗ[R] T) (V : D)
    (x : F.obj (op V)) (l : L) (y : G.obj (op V)) (k : K) :
    pairing (twistPairing b m) V (x ⊗ₜ[R] l) (y ⊗ₜ[R] k) = pairing b V x y ⊗ₜ[R] m l k := by rfl

end Masullo.ADIV.PrimeComparison.HodgeTateChart
