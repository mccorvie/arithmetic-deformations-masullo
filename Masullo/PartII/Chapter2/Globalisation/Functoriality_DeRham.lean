module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Wedge
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Products
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! # The natural multiplicative comparison with forms after ordinary reduction -/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory AlgebraicTopology HomologicalComplex Foundations.ChartSite
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard extendScalars_additive
universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "B" => A ⧸ G.I
local notation "q" => Ideal.Quotient.mk G.I
local notation "F" => Presentation.completedAlgebras N k
private def liftComplex (R : Type u) [CommRing R] :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℕ)
local notation "L" => liftComplex B


/-- Ordinary comparison with forms, with the crystalline universe convention. -/
def deRham (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) : (reduced N k).obj V ⟶ liftedForms.obj V.R.ring :=
  comparison N k hc V ≫ (L).map (toForms V)

theorem deRham_quasiIso (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) : QuasiIso (deRham N k hc V) :=
  quasiIso_comp _ _ (hφ := comparison_quasiIso N k hc V)
    (hφ' := HomologicalComplex.quasiIso_map_of_preservesHomology _ (ModuleCat.uliftFunctor.{u+1,u} B)
      (hφ := toForms_quasiIso V))

theorem deRham_natural (hc : G.IsICrystalline) {V W : Presentation (A ⧸ G.I)} (g : V ⟶ W) :
    representedBy.map ((reduced N k).map g) ≫ representedBy.map (deRham N k hc W) =
      representedBy.map (deRham N k hc V) ≫ (formsDiagram B).map g.base := by
  let t := (SmoothAlgebra.toAlgebra B).map g.base
  have h : (cochains G).map g ≫ (L).map (toForms W) =
      (L).map (toForms V) ≫ liftedForms.map t :=
    ((L).map_comp _ _).symm.trans (((L).congr_map (toForms_natural g)).trans ((L).map_comp _ _))
  have he : (reduced N k).map g ≫ deRham N k hc W =
      deRham N k hc V ≫ liftedForms.map t := by
    erw [deRham, deRham, ← Category.assoc, comparison_natural, Category.assoc, h, Category.assoc]
    rfl
  exact (representedBy.map_comp _ _).symm.trans
    ((representedBy.congr_map he).trans (representedBy.map_comp _ _))

private theorem normalized (V : Presentation (A ⧸ G.I)) (n : ℕ) (x : ((presentationCochains N k).asFunctor.obj V).X n) :
    IsNormal V n (coordinates V n (specialize N k V ⦋n⦌ x.val)) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [IsNormal]
    intro j
    let X := cosimplicialModule.obj ((F).obj V)
    have hx : ((((F).obj V).map (SimplexCategory.σ j)).hom x.val) = 0 :=
      (mem_cosimplicialNormSubmodule_succ X n x.val).mp x.property j
    refine (simplex_coord V (SimplexCategory.σ j) _).symm.trans ?_
    erw [← specialize_simplex N k V, hx, map_zero, map_zero]

private theorem comparison_normal (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) (n : ℕ) (x : ((reduced N k).obj V).X n) :
    IsNormal V n (coordinates V n ((comparison N k hc V).f n x).down) := by
  let M := (ModuleCat.uliftFunctor.{u+1,u} A).obj (((presentationCochains N k).asFunctor.obj V).X n)
  have h : Function.Surjective (extendOne q M) := fun z => TensorProduct.exists_one_tmul_eq G.I z
  obtain ⟨x,rfl⟩ := h x
  have e := comparison_one N k hc V n x.down
  exact (congrArg (fun a => IsNormal V n (coordinates V n (ULift.down a))) e).mpr
    (normalized N k V n x.down)

theorem deRham_mul (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) :
    Multiplicative (deRham N k hc V) ((normalizedProduct (F) V).lift.extend q)
      (wedgeProduct V.R.ring).lift := by
  intro i j x y
  exact (congrArg (((L).map (toForms V)).f (i+j)).hom (comparison_mul N k hc V i j x y)).trans
    (congrArg ULift.up (toForms_mul V i j ((comparison N k hc V).f i x).down
      ((comparison N k hc V).f j y).down (comparison_normal N k hc V i x)))

/-- Formula for the cochain map in degree zero. -/
theorem deRham_zero (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) (x : ((presentationCochains N k).asFunctor.obj V).X 0) :
    ((deRham N k hc V).f 0 ≫ zeroForms V.R.ring) (extendOne q
      ((ModuleCat.uliftFunctor.{u+1,u} A).obj (((presentationCochains N k).asFunctor.obj V).X 0))
      (ULift.up x)) =
    ULift.up (aug V (coordinates V 0 (specialize N k V ⦋0⦌ x.val))) := by
  refine (congrArg ((((L).map (toForms V)).f 0 ≫ zeroForms V.R.ring).hom)
    (comparison_one N k hc V 0 x)).trans ?_
  let y := specialize N k V ⦋0⦌ x.val
  have h := congrArg (exteriorPower.zeroEquiv V.R.ring Ω[V.R.ring⁄B]) (toForms_apply V 0 y)
  exact congrArg ULift.up (h.trans (value_zero V (coordinates V 0 y)))

end Masullo.PartII.Chapter2.FactorialNerve
