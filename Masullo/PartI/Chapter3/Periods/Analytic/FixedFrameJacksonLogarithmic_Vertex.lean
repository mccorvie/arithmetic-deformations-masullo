module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Nerve
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Vertex_Imports

/-!
# The integral chart at a vertex of the small q-envelope

Complete I.3.5.3.1, p. 102. Take completion at the actual q-PD ideal
when lifting the étale algebra. There is no finite generation hypothesis
on this ideal and no separatedness assumption on the small envelope.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory PeriodChart

section Completion

variable {D T : Type} [CommRing D] [CommRing T] (J : Ideal D) (K : Ideal T)
  [IsAdicComplete K T] (f : D →+* T)

/-- Continuous extension, with explicit control of the first projection. -/
def extendPoint (hf : J ≤ K.comap f) : AdicCompletion J D →+* T :=
  (AdicCompletion.ofAlgEquiv K).symm.toAlgHom.toRingHom.comp
    (AdicCompletion.mapₐ f.toIntAlgHom hf).toRingHom

theorem extendPoint_of (hf : J ≤ K.comap f) (x : D) :
    extendPoint J K f hf (algebraMap D _ x) = f x := by
  change (AdicCompletion.ofAlgEquiv K).symm
    (AdicCompletion.mapₐ f.toIntAlgHom hf (AdicCompletion.of J D x)) = _
  erw [AdicCompletion.mapₐ_of, AdicCompletion.ofAlgEquiv_symm_of]
  rfl

theorem extendPoint_reduce (hf : J ≤ K.comap f) (x : AdicCompletion J D) :
    Ideal.Quotient.mk K (extendPoint J K f hf x) =
      Ideal.quotientMap K f hf (AdicCompletion.evalOneₐ J x) := by
  change Ideal.Quotient.mk K ((AdicCompletion.ofAlgEquiv K).symm
    (AdicCompletion.mapₐ f.toIntAlgHom hf x)) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm_eq_evalOneₐ]
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J 1 x)
  rw [AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hy.symm, Ideal.quotientMap_mk]
  apply AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one
  erw [AdicCompletion.evalₐ_mapₐ, ← hy, Ideal.quotientMap_mk]

theorem liftCoordinates {A : Type} [CommRing A] (F : VerySmallFrame A)
    (r : A →+* D ⧸ J) (y : Fin F.d → D)
    (hy : ∀ i, Ideal.Quotient.mk J (y i) = r (F.x (MvPolynomial.X i))) :
    ∃ u : A →+* AdicCompletion J D,
      (∀ i, u (F.x (MvPolynomial.X i)) = algebraMap D _ (y i)) ∧
      ∀ a, AdicCompletion.evalOneₐ J (u a) = r a := by
  let t := MvPolynomial.eval₂Hom (Int.castRingHom D) y
  let := F.x.toAlgebra
  let := t.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin F.d) ℤ) A := F.etale
  have ht (i : Fin F.d) : t (MvPolynomial.X i) = y i := MvPolynomial.eval₂_X _ _ _
  have hr : r.comp F.x = (Ideal.Quotient.mk J).comp t := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [show MvPolynomial.C b = (b : MvPolynomial (Fin F.d) ℤ) from map_intCast
        (MvPolynomial.C : ℤ →+* MvPolynomial (Fin F.d) ℤ) b, map_intCast, map_intCast]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, ht, hy]
  let s : A →ₐ[MvPolynomial (Fin F.d) ℤ] D ⧸ J :=
    { r with commutes' := DFunLike.congr_fun hr }
  obtain ⟨u, hu⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq s
  refine ⟨u.toRingHom, fun i => ?_, fun a => AlgHom.congr_fun hu a⟩
  exact (u.commutes (MvPolynomial.X i)).trans
    ((IsScalarTower.algebraMap_apply _ D _ _).trans (congrArg (algebraMap D _) (ht i)))

end Completion

variable {p : Nat.Primes} [Fact p.val.Prime] (B : QBase p)
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  {m : SimplexCategory} (D : SmallEnvelope B R (framePolynomial B F) m) (k : Fin (m.len + 1))

/-- The integral label of each frame coordinate among the ordinary generators. -/
def label (i : Fin F.d) : Fin F.units.card :=
  F.units.equivFin ⟨_, (F.coord_mem i).choose_spec.1⟩

theorem label_coord (i : Fin F.d) :
    (framePolynomial B F).coord B R (label F i) = integralInput B R (F.x (MvPolynomial.X i)) := by
  rw [framePolynomial_coord, label, Equiv.symm_apply_apply]
  exact congrArg (integralInput B R) (F.coord_mem i).choose_spec.2


/-- The map to the q-PD ideal completion at one vertex of a simplex. -/
theorem vertex_exists :
    ∃ u : R.obj →+* AdicCompletion D.test.obj.J D.test.obj.U.right.obj.carrier,
      (∀ i, u (F.x (MvPolynomial.X i)) =
        algebraMap D.test.obj.U.right.obj.carrier _ (D.lift.x k (label F i))) ∧
      ∀ a, AdicCompletion.evalOneₐ D.test.obj.J (u a) =
        qPointHom B (R := R) («E» := D.test.obj) D.test.val (integralInput B R a) := by
  let r := (qPointHom B (R := R) («E» := D.test.obj) D.test.val).toRingHom.comp
    (integralInput B R)
  apply liftCoordinates D.test.obj.J F r
  intro i
  exact (D.lift.reduce k (label F i)).trans
    (congrArg (qPointHom B (R := R) («E» := D.test.obj) D.test.val) (label_coord B F i))

/-- Integral functions in the completed q-envelope at vertex k. -/
def vertex : R.obj →+* AdicCompletion D.test.obj.J D.test.obj.U.right.obj.carrier :=
  (vertex_exists B F D k).choose

theorem vertex_X (i : Fin F.d) :
    vertex B F D k (F.x (MvPolynomial.X i)) =
      algebraMap D.test.obj.U.right.obj.carrier _ (D.lift.x k (label F i)) :=
  (vertex_exists B F D k).choose_spec.1 i

theorem vertex_reduce (a : R.obj) :
    AdicCompletion.evalOneₐ D.test.obj.J (vertex B F D k a) =
      qPointHom B (R := R) («E» := D.test.obj) D.test.val (integralInput B R a) :=
  (vertex_exists B F D k).choose_spec.2 a

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
