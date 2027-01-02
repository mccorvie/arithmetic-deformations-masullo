module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal

/-! Complete II.3.8.4.1. Inclusion of degree-zero cycles on the
generic side, compatible with all perfect tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory HomologicalComplex CochainComplex TauCeti Reflection
universe u

section

local notation "upN" => ComplexShape.up ℕ
variable {V : Type*} [Category* V] [Abelian V]

private def inject (K : CochainComplex V ℕ) : K.homology 0 ⟶ K.X 0 :=
  (isoHomologyπ₀ K).inv ≫ K.iCycles 0

private def cycles (K : CochainComplex V ℕ) :
    (single₀ V).obj (K.homology 0) ⟶ K :=
  (fromSingle₀Equiv _ _).symm ⟨inject K, by
    rw [inject, Category.assoc, iCycles_d, Limits.comp_zero]⟩

private theorem cycles_zero (K : CochainComplex V ℕ) : (cycles K).f 0 = inject K :=
  fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The inclusion of zeroth cohomology of a nonnegative complex is
natural already on cochain maps. -/
public def fromZero (V : Type*) [Category* V] [Abelian V] :
    homologyFunctor V upN 0 ⋙ single₀ V ⟶ 𝟭 (CochainComplex V ℕ) where
  app K := cycles K
  naturality K L f := by
    apply from_single_hom_ext
    change ((single₀ V).map (homologyMap f 0) ≫ cycles L).f 0 = (cycles K ≫ f).f 0
    rw [comp_f, comp_f, cycles_zero, cycles_zero, single₀_map_f_zero, inject, inject,
      ← Category.assoc, isoHomologyπ₀_inv_naturality, Category.assoc, cyclesMap_i, Category.assoc]

private theorem quasi_cycles (K : CochainComplex V ℕ) : QuasiIsoAt (cycles K) 0 := by
  let A := (single₀ V).obj (K.homology 0)
  have hi : IsIso (A.iCycles 0) := A.isIso_iCycles 0 _ rfl (by simp [A, single₀])
  have hid : cyclesMap (cycles K) 0 = A.iCycles 0 ≫ (isoHomologyπ₀ K).inv := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [cyclesMap_i, cycles_zero, inject, Category.assoc]
  rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_right_iff _ (isoHomologyπ₀ K).inv,
    isoHomologyπ₀_inv_naturality, hid]
  infer_instance

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- The map from tilted locally constant integers to generic cochains,
defined simultaneously on all perfect marked prisms. -/
public def genericLift (he : H = Ideal.span {e}) :
    (Sharp.tilt p R e ⋙ Sharp.functions (ULift.{u+1} (ZMod 0))) ⋙ single₀ _ ⟶
      Generic.onTests p R :=
  Functor.whiskerRight (Sharp.integralZero he).inv (single₀ _) ≫
    Functor.whiskerLeft (Generic.onTests p R) (fromZero _)

/-- The integral map on each test identifies the full zeroth cohomology group. -/
public theorem genericLift_zero (he : H = Ideal.span {e})
    (X : (tests p R).FullSubcategory) :
    QuasiIsoAt ((genericLift he).app X) 0 := by
  change QuasiIsoAt ((single₀ _).map ((Sharp.integralZero he).inv.app X) ≫
    cycles ((Generic.onTests p R).obj X)) 0
  have := quasi_cycles ((Generic.onTests p R).obj X)
  infer_instance

/-- On each marked test the lift of a constant integer is the corresponding
big étale section, included as a zero cycle. -/
public theorem genericLift_const (he : H = Ideal.span {e})
    (X : (tests p R).FullSubcategory) :
    (single₀ _).map (AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
      (X := PrimeSpectrum ((Sharp.tilt p R e).obj X)))) ≫ (genericLift he).app X =
      (single₀ _).map ((toSheafify AlgebraicGeometry.Scheme.etaleTopology.{u}
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod 0))))).app
        (Opposite.op (AlgebraicGeometry.Spec ((Sharp.untilt p R).obj X))) ≫
          (Big.valueZeroIso Generic.integers).hom.app _) ≫
        (fromZero _).app ((Generic.onTests p R).obj X) := by
  erw [← Sharp.integralZero_const he X, Functor.map_comp, Category.assoc]
  rfl

section

/-- The generic lift on each perfect test is the chosen inclusion of zero cycles. -/
public theorem genericLift_app (he : H = Ideal.span {e})
    (X : (tests p R).FullSubcategory) :
    (genericLift he).app X = (single₀ _).map ((Sharp.integralZero he).inv.app X) ≫
      (fromZero _).app ((Generic.onTests p R).obj X) := by rfl

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
