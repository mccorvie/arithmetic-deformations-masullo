module

public import Masullo.PartI.Chapter3.Relative.FramedComplex
public import Masullo.PartI.Chapter3.PrimeComparison.PrimeJackson_PhBridge
public import Masullo.PartI.Chapter3.Periods.Analytic.VerySmallCover

/-!
# The constant lift of a very small chart

Complete I.3.2.3, pp. 85–86, and Corollary I.3.3.2.1, p. 90.
Use the polynomial restriction of the torus chart for the book's comparison.
The two completion maps are retained, both in the derived category and on elements.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S

variable {A : Type} [CommRing A] (F : VerySmallFrame A)

/-- Paper: Complete §I.3.2.3, p. 85. Base change of the polynomial chart
underlying the split torus along ℤ → ℤ[q]. -/
@[expose] def frame : EtaleFrame F.d (S ⊗[ℤ] A) :=
  ZFrame.lift ⟨F.x.toIntAlgHom, F.etale⟩

theorem frame_X (i : Fin F.d) :
    (frame F).g (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X i) :=
  ZFrame.lift_g_X _ i

/-- This coordinate is the image of the Laurent generator under the actual torus map. -/
theorem frame_torus (i : Fin F.d) :
    (frame F).g (MvPolynomial.X i) =
      (1 : S) ⊗ₜ[ℤ] F.torus (algebraMap (MvPolynomial (Fin F.d) ℤ) _ (MvPolynomial.X i)) := by
  rw [F.torus_apply, frame_X]

theorem frame_unit (i : Fin F.d) : IsUnit ((frame F).t i) := by
  obtain ⟨u, _, hu⟩ := F.coord_mem i
  rw [EtaleFrame.t, frame_X, ← hu]
  exact (u.isUnit.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := S))).map
    (algebraMap (S ⊗[ℤ] A) _)

variable {R : smoothRings.FullSubcategory} (G : VerySmallFrame R.obj) (p : Nat.Primes)

/-- Evaluation at q = 1, with the canonical pure tensor formula. -/
def fibre (X : smoothRings.FullSubcategory) :
    (S ⊗[ℤ] X.obj) ⧸ Ideal.span {algebraMap S (S ⊗[ℤ] X.obj) h} ≃+* X.obj :=
  (exists_fiberEquiv X).exists.choose

/-- Specialization of the constant lift, on pure tensors. -/
theorem fibre_tmul (w : S) (z : R.obj) :
    fibre R (Ideal.Quotient.mk _ (w ⊗ₜ[ℤ] z)) = w.eval 1 • z :=
  (exists_fiberEquiv R).exists.choose_spec w z

/-- The specified identification at q = 1 carries the coordinates back to the given ones. -/
theorem fibre_X (i : Fin G.d) :
    fibre R (Ideal.Quotient.mk _ ((frame G).g (MvPolynomial.X i))) =
      G.x (MvPolynomial.X i) := by
  rw [frame_X, fibre, (exists_fiberEquiv R).exists.choose_spec]
  simp

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The common Taylor complex
maps to the completed Jackson complex by its derived completion map.
Precomposition with the framed identification gives the canonical unit. -/
theorem common_completion :
    IsDerivedCompletionMap (Ideal.span {(p.val : Sh)})
        (commonToPrimeFrame p (frame G) R (fibre R)) ∧
      (frameEquiv (frame G) R (fibre R)).hom ≫
        commonToPrimeFrame p (frame G) R (fibre R) = primeJacksonUnit p (frame G) :=
  ⟨commonToPrimeFrame_isDerivedCompletion p (frame G) R (fibre R),
    commonToPrimeFrame_fac p (frame G) R (fibre R)⟩

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Direct completion of the
constant frame, viewed over S, identifies with the iterated model. -/
theorem completionIso :
    let E := frame F
    let Ap := AdicCompletion (phIdeal p S) S
    let direct := ((ModuleCat.restrictScalars (algebraMap S Ap)).mapHomologicalComplex (.up ℕ)).obj
      (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj E.L)
    let iter := ((ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex (.up ℕ)).obj
      (primeJackson p E)
    ∃ e : direct ≅ iter, ∀ (n : ℕ) (x : E.L.X n),
      (e.hom.f n) (AdicCompletion.of (Ideal.span {(p.val : S), h}) (E.L.X n) x) =
        AdicCompletion.of (Ideal.span {(p.val : Sh)})
          (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X n)
          (AdicCompletion.of Ih (E.L.X n) x) :=
  primeJackson_iso_phCompletion p (frame F)

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
