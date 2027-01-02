module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_VDescent_Imports

/-!
# Descent of étale cochains for all valuation covers

Paper: Complete Theorem I.3.5.3.2, p. 103. Every algebra is a directed colimit of finitely
presented ones, and a finitely presented algebra through which a valuation cover factors is
again a valuation cover. Descent for finitely presented valuation covers and compatibility of
étale cohomology with directed colimits therefore give descent for every valuation cover.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport ArcHigher
universe u

section System
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {I : Type u} [PartialOrder I]
    {G : I → Type u} [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
    (g : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G fun i j h ↦ ⇑(g i j h)]
    (t : ∀ i, G i →ₐ[R] S)

private def system : I ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (G i)
  map h := CommRingCat.ofHom (g _ _ (leOfHom h)).toRingHom
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x ↦
    DirectedSystem.map_self' (f := fun i j h ↦ g i j h) x)
  map_comp h k := CommRingCat.hom_ext (RingHom.ext fun x ↦
    (DirectedSystem.map_map' (f := fun i j h ↦ g i j h) (leOfHom h) (leOfHom k) x).symm)

private def source : (Functor.const I).obj (CommRingCat.of R) ⟶ system g where
  app i := CommRingCat.ofHom (algebraMap R (G i))
  naturality i j h := CommRingCat.hom_ext (RingHom.ext fun (x : R) ↦
    ((g i j (leOfHom h)).commutes x).symm)

private def target (ht : ∀ i j h x, t j (g i j h x) = t i x) : Cocone (system g) where
  pt := CommRingCat.of S
  ι := { app := fun i ↦ CommRingCat.ofHom (t i).toRingHom
         naturality := fun i j h ↦ CommRingCat.hom_ext
          (RingHom.ext fun (x : G i) ↦ ht i j (leOfHom h) x) }

private theorem target_colimit (ht : ∀ i j h x, t j (g i j h x) = t i x) [Nonempty I]
    [IsDirectedOrder I]
    (hb : Function.Bijective (DirectLimit.Algebra.lift G g S t ht)) :
    Nonempty (IsColimit (target g t ht)) := by
  refine ⟨isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ (fun (y : S) ↦ ?_)
      (fun i (x y : G i) (h : t i x = t i y) ↦ ?_))⟩
  · obtain ⟨z, hz⟩ := hb.surjective y
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ g i j h) z
    exact ⟨i, x, hz.symm⟩
  · have h' : (⟦⟨i, x⟩⟧ : DirectLimit G fun i j h ↦ g i j h) = ⟦⟨i, y⟩⟧ := hb.injective h
    obtain ⟨j, hi, hj, e⟩ := Quotient.exact h'
    exact ⟨j, homOfLE hi, e⟩

end System

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every map of rings is a directed colimit of
finitely presented maps with the same source. -/
public theorem presented_colimit {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ∃ (I : Type u) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (G : I ⥤ CommRingCat.{u}) (a : (Functor.const I).obj R ⟶ G)
      (t : G ⟶ (Functor.const I).obj S),
      (∀ i, a.app i ≫ t.app i = f) ∧ (∀ i, (a.app i).hom.FinitePresentation) ∧
      Nonempty (IsColimit (Cocone.mk S t)) := by
  let := f.hom.toAlgebra
  obtain ⟨I, _, _, _, G, _, _, g, _, t, ht, hp, -, hb⟩ :=
    Algebra.exists_directedSystem_finitePresentation_lift_bijective R S
  exact ⟨I, inferInstance, inferInstance, inferInstance, system g, source g, (target g t ht).ι,
    fun i ↦ CommRingCat.hom_ext (RingHom.ext fun (x : R) ↦ (t i).commutes x),
    fun i ↦ show (algebraMap R (G i)).FinitePresentation from
      RingHom.finitePresentation_algebraMap.mpr (hp i), target_colimit g t ht hb⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Descent for finitely presented valuation covers
implies descent for all valuation covers. -/
public theorem descentAll_of_presented (m : ℕ) [NeZero m]
    (h : ∀ a : Arrow CommRingCat.{u}, a.hom.hom.IsVCover → a.hom.hom.FinitePresentation →
      Descends (etale.{u} m) a) :
    ValuativeUnder.DescentAll (etale.{u} m) := by
  intro a ha
  obtain ⟨I, _, _, _, G, b, t, hf, hp, ⟨hc⟩⟩ := presented_colimit a.hom
  have hv (i : I) : (b.app i).hom.IsVCover := by
    refine RingHom.IsVCover.of_comp (g := (t.app i).hom) ?_
    rw [← CommRingCat.hom_comp]
    exact (congrArg (fun q ↦ q.hom.IsVCover) (hf i)).mpr ha
  have key : Descends (etale.{u} m) (Arrow.mk a.hom) :=
    descends_colimit b (Cocone.mk a.right t) a.hom hf hc (etale.{u} m)
      (fun c hc n ↦ etale_continuity c hc m n) fun i ↦ h (Arrow.mk (b.app i)) (hv i) (hp i)
  exact (Arrow.mk_eq a) ▸ key

end Masullo.Complete.BettiLattices.FormalGluing.Support
