module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Degree zero of the ordinary de Rham diagram

Tensoring with the zeroth exterior power recovers the coefficient module,
naturally in the chart, simplex and precision.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

variable (F : (IsFacCrystal f N k).FullSubcategory)

section
variable {R : DividedPowerRing.{u}} {S : CrisBase R} [Algebra.FiniteType R S.R]

private theorem empty (B : Cris S) (M : Crystal S) :
    ∃ e : (M.value B ⊗[B.B] B.forms 0) ≃ₗ[B.B] M.value B,
      ∀ m (b : Fin 0 → B.B), e (Slot.word M B m b) = m := by
  obtain ⟨t,ht⟩ := Slot.formsEquivExteriorPower B 0
  let u := t.trans (exteriorPower.zeroEquiv B.B B.Omega)
  let e := (TensorProduct.congr (LinearEquiv.refl B.B (M.value B)) u).trans
    (TensorProduct.rid B.B (M.value B))
  refine ⟨e, fun m b => ?_⟩
  have hu (v : Fin 0 → B.Omega) : u (B.wedge v) = 1 :=
    (congrArg (exteriorPower.zeroEquiv B.B B.Omega) (ht v)).trans
      (exteriorPower.zeroEquiv_ιMulti v)
  change (TensorProduct.rid B.B (M.value B)) (m ⊗ₜ[B.B] u (B.wedge _)) = m
  rw [hu]
  exact (TensorProduct.rid_tmul m (1 : B.B)).trans (one_smul B.B _)

end

private def model (i : Grid) :
    (PDCoefficients.diagram f N k F).obj i ≅ (forms f N k F i).X 0 := by
  let X := T f i
  let L := E F i.1.1
  let p := point f N k i
  let a := (isoAt (realization F i.1.1) p).toLinearEquiv
  let t := a.trans (empty X L).choose.symm
  let u : (PDCoefficients.diagram f N k F).obj i ≃ₗ[S₀] (forms f N k F i).X 0 :=
    { toAddEquiv := t.toAddEquiv
      map_smul' := fun r m => by
        have hs : PDCoefficients.scalar f i r = sc i.1.1 i.1.2 (ofDual i.2) r :=
          congrArg (project i.1.1 i.1.2 (ofDual i.2))
            (RingHom.congr_fun (D i.1.1 i.1.2).algebraMap_comp.symm r)
        exact (t.map_smul (PDCoefficients.scalar f i r) m).trans
          (congrArg (fun b : (T f i).B => b • t m) hs) }
  exact u.toModuleIso

private theorem model_apply (i : Grid) (x : testModule F (point f N k i)) :
    (model f N k F i).hom (PDCoefficients.project f N k F i x) =
      word f N k F i (ev F (point f N k i) x) (Fin.elim0 : Fin 0 → _) := by
  let t := empty (T f i) (E F i.1.1)
  refine t.choose.symm_apply_eq.mpr ?_
  exact (isoAt_gen (realization F i.1.1) (point f N k i) x).trans (t.choose_spec _ _).symm

private theorem project_onto (i : Grid) :
    Function.Surjective (PDCoefficients.project f N k F i) := by
  let e := (isoAt (realization F i.1.1) (point f N k i)).toLinearEquiv
  intro y
  obtain ⟨z,hz⟩ := onto f N k F i (e y)
  exact ⟨z,e.injective ((isoAt_gen (realization F i.1.1) (point f N k i) z).trans hz)⟩

public def degreeZero : PDCoefficients.diagram f N k F ≅
    diagram f N k F ⋙ HomologicalComplex.eval _ _ 0 :=
  NatIso.ofComponents (model f N k F) (by
    intro i j g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := project_onto f N k F i y
    let p := point f N k i
    let t := point f N k j
    let w := along F p t g.1.1 g.1.2 (step f N k g) z
    have hw : (PDCoefficients.diagram f N k F).map g (PDCoefficients.project f N k F i z) =
        PDCoefficients.project f N k F j w :=
      ADIV.AdicComparison.changeSystem_gen (PDCoefficients.wholePD f N k)
        (PDCoefficients.projection f N k) ⟨F.obj, F.property.2⟩ g.op.op z
    refine ((congrArg (model f N k F j).hom hw).trans (model_apply f N k F j w)).trans ?_
    symm
    refine (congrArg (((diagram f N k F).map g).f 0) (model_apply f N k F i z)).trans ?_
    exact (map_word f N k F g 0 _ _).trans (congrArg₂ (word f N k F j)
      (sections_ev f N k F g z) (Subsingleton.elim _ _)))

end Masullo.PartII.Chapter2.PDNerve
