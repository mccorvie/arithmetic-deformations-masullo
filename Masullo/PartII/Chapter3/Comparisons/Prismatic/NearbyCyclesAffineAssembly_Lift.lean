module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNatural

/-!
# Fixed sections under formal restriction

Complete, Theorem II.3.8.4.1, p. 211. Evaluate the fixed family on the target
Čech terms with their new markings. The arguments of FixedNatural apply since
restriction changes neither the underlying prisms nor their localizations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Coherent FixedNatural FixedRecovery FiniteFixed
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {D : RelativeCech p R} {E : RelativeCech p S} {F : RelativeCech p T}
    (g : target P S ⟶ target P R)
    (a : chart D ⟶ chart E ⋙ pullTests g)

local notation "red" => FiniteFixed.derivedReduction

/-- Any vertex over the formally restricted test supplies a lift. -/
def formalLift (D : RelativeCech p R) (E : RelativeCech p S) :
    chart D ⟶ chart E ⋙ pullTests g :=
  extendVertex D _ (Classical.choice (nonempty_vertices D _))

section

open Reflection

variable {e : P.obj.carrier}
/-- Apply the universal property of reflection after restricting the marking. -/
def formalPerfectLift (he : P.obj.prism.ideal = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ pullTests g) :
    chart D ⋙ reflect (p := p) R he ⟶ chart E ⋙ reflect (p := p) S he ⋙ pullPerfect g :=
  let adj := adjunction (p := p) R he
  let q : chart D ⟶ (chart E ⋙ reflect (p := p) S he ⋙ pullPerfect g) ⋙ (tests p R).ι :=
    a ≫ Functor.whiskerRight (Reflection.unit he E) (pullTests g)
  { app := fun i => (adj.homEquiv _ _).symm (q.app i)
    naturality := fun i j θ => by
      erw [Functor.comp_map, ← adj.homEquiv_naturality_left_symm,
        ← adj.homEquiv_naturality_right_symm, q.naturality]
      rfl }

/-- A lift on the actual presheaf indices. -/
def formalTestLift (he : P.obj.prism.ideal = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ pullTests g) :
    simplices he D ⟶ simplices he E ⋙ (pullPerfect g).op.op :=
  Functor.whiskerRight (formalPerfectLift g he a) (opOp _)

theorem formalPerfectLift_square (he : P.obj.prism.ideal = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ pullTests g) :
    Reflection.unit he D ≫ Functor.whiskerRight (formalPerfectLift g he a) (tests p R).ι =
      a ≫ Functor.whiskerRight (Reflection.unit he E) (pullTests g) := by
  apply NatTrans.ext
  funext i
  let adj := adjunction (p := p) R he
  exact (adj.homEquiv ((chart D).obj i)
    ((chart E ⋙ reflect (p := p) S he ⋙ pullPerfect g).obj i)).apply_symm_apply
    ((a ≫ Functor.whiskerRight (Reflection.unit he E) (pullTests g)).app i)

end

section

variable {e : P.obj.carrier}
/-- Change the universal chart before passing to perfect terms. -/
@[expose] def formalLaurent (L : RelativeLaurent D e) (K : RelativeLaurent E e) : L.rings ⟶ K.rings :=
  (Global.orbitIso L).hom ≫ Functor.whiskerRight a (Coherent.coefficients p R e) ≫
    (Global.orbitIso K).inv

theorem formalLaurent_comm (L : RelativeLaurent D e) (K : RelativeLaurent E e) : L.frob ≫ formalLaurent g a L K = formalLaurent g a L K ≫ K.frob := by
  have h : Functor.whiskerLeft (chart D) (operation p R e) ≫
      Functor.whiskerRight a (Coherent.coefficients p R e) =
    Functor.whiskerRight a (Coherent.coefficients p R e) ≫
      Functor.whiskerLeft (chart E) (operation p S e) :=
    NatTrans.ext (funext fun i => ((operation p R e).naturality (a.app i)).symm)
  unfold formalLaurent
  apply (cancel_mono (Global.orbitIso K).hom).mp
  erw [assoc, assoc, assoc, Iso.inv_hom_id, comp_id, assoc, assoc, assoc,
    Global.orbitIso_comm, Iso.inv_hom_id_assoc, ← assoc, Global.orbitIso_comm,
    assoc, h]

/-- The same change on the perfected chart. -/
def formalPerfectMap (he : P.obj.prism.ideal = Ideal.span {e}) : Reflection.rings he D ⟶ Reflection.rings he E :=
  Functor.whiskerRight (formalTestLift g he a) (LiftConstants.laurentDiagram p R e)

theorem formalPerfect_comm (he : P.obj.prism.ideal = Ideal.span {e}) :
    Reflection.action he D ≫ formalPerfectMap g a he =
      formalPerfectMap g a he ≫ Reflection.action he E :=
  NatTrans.ext (funext fun i =>
    ((LiftConstants.testAction p R e).naturality ((formalTestLift g he a).app i)).symm)

theorem formalLaurent_square (he : P.obj.prism.ideal = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    formalLaurent g a L K ≫ Reflection.comparison he K =
      Reflection.comparison he L ≫ formalPerfectMap g a he := by
  unfold formalLaurent Reflection.comparison
  erw [assoc, assoc, Iso.inv_hom_id_assoc, assoc]
  congr 1
  have h := congrArg (fun t => Functor.whiskerRight t (Coherent.coefficients p R e))
    (formalPerfectLift_square g he a)
  erw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at h
  exact h.symm

/-- Restriction of the original integral fixed points. -/
@[expose] def formalIntegral (L : RelativeLaurent D e) (K : RelativeLaurent E e) : Choices.fixedObject L.frob ⟶ Choices.fixedObject K.frob :=
  Choices.induced _ _ _ (formalLaurent_comm g a L K)

theorem formalIntegral_square (he : P.obj.prism.ideal = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    formalIntegral g a L K ≫ Reflection.toPerfect he K =
      Reflection.toPerfect he L ≫ Choices.induced _ _ _ (formalPerfect_comm g a he) := by
  unfold formalIntegral Reflection.toPerfect
  rw [Choices.induced_comp, Choices.induced_comp]
  congr 1
  exact formalLaurent_square g a he L K

open LiftConstants
section
variable {X Y : CosimplicialObject CommRingCat.{u}} (p : Nat.Primes) [Fact p.val.Prime]
    (v : X ⟶ X) (w : Y ⟶ Y) (t : X ⟶ Y)

private theorem completion_square (h : v ≫ t = t ≫ w) :
    Choices.induced _ _ _ h ≫ toCompleted p w =
      toCompleted p v ≫ Choices.induced (action p v) (action p w)
        (Functor.whiskerRight t (completion p.val)) (by
          unfold action
          rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]) := by
  unfold toCompleted
  rw [Choices.induced_comp, Choices.induced_comp]
  congr 1
  exact NatTrans.ext (funext fun i => (LiftConstants.unit p.val).naturality (t.app i))
end

private theorem pasteSquare {C : Type*} [Category* C] {A B X Y U V : C}
    {x : A ⟶ B} {y : X ⟶ Y} {z : U ⟶ V} {a : A ⟶ X} {b : B ⟶ Y} {c : X ⟶ U}
    {d : Y ⟶ V} (h : x ≫ b = a ≫ y) (k : y ≫ d = c ≫ z) :
    x ≫ b ≫ d = (a ≫ c) ≫ z := by
  rw [← assoc, h, assoc, k, assoc]

/-- The integral restriction on the completed fibres with both endpoints specified. -/
@[expose] def formalDiagram (he : P.obj.prism.ideal = Ideal.span {e}) :
    diagramFixed e (simplices he D) ⟶ diagramFixed e (simplices he E) :=
  FixedNatural.restrict (formalTestLift g he a) e

private theorem final_square (he : P.obj.prism.ideal = Ideal.span {e}) :
    Choices.induced _ _ _ (diagram_comm e (formalTestLift g he a)) ≫
      (diagramIso e (simplices he E)).hom =
        (diagramIso e (simplices he D)).hom ≫ formalDiagram g a he :=
  diagramIso_natural e (formalTestLift g he a)

theorem formalDirect_square (he : P.obj.prism.ideal = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    formalIntegral g a L K ≫ direct he K =
      direct he L ≫ formalDiagram g a he := by
  exact pasteSquare (formalIntegral_square g a he L K)
    (pasteSquare (completion_square p _ _ _ (formalPerfect_comm g a he)) (final_square g a he))

end

end Masullo.Foundations.PrismaticSite.NearbyAssembly
