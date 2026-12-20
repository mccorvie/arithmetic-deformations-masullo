module

public import Masullo.AppendixA.CoordinateChange.OrderedFamilies
public import Masullo.AppendixA.SmallEtale.AugmentedRoofs

/-! Complete, Appendix A. The chart comparison at each singleton of the small étale face diagram. -/

public section
noncomputable section
namespace Masullo.ADI

open CategoryTheory AlgebraicGeometry
open Masullo.ADII (h)
open scoped Classical

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Faces[" n "]" => {E : Finset (Fin (n + 1)) // E.Nonempty}

/-- Paper: Complete Proposition A.3.6.2, p. 500. Regard the family of framed presentations
as a constant flag, keeping the original indices, equations and auxiliary lifts. -/
@[expose] def FrameFamily.flagOnIndices {n : ℕ} (A : FrameFamily (Fin (n + 1))) :
    PresentationFlag n where
  rings := (Functor.const _).obj A.ring
  etale _ := A.id_etale
  nonzero _ := A.nonzero
  vertex i := (A.vertex i).toPolynomialPresentation
  regular i := (A.vertex i).regular
  dim := A.size
  aux := A.auxiliary
  lift := A.lift
  lift_spec := A.lifts

namespace EtaleSite

/-- Paper: Complete Proposition A.3.6.2, p. 500. On every affine étale object the chart
section lifts coefficients over the common residue marking, sends each chart parameter
to its specified ambient variable, and carries the exterior symbols to those same slots. -/
@[expose] def IsLiftedChartSection {X : AffineChart} {d : ℕ} {g : Chart S X.ring d}
    {Ω : OrdinaryForms (fibre X)} (L : NaturalChart ⟨X.ring, d, g⟩ Ω)
    (T : PolynomialPresentation X.ring) (hr : T.data.RegularEquations)
    {K : Over Ω.complex} (affine : EnvelopeComparisons (X := X) T hr K)
    (w : Fin d → Fin T.vars) (j : L.object ⟶ K) : Prop :=
  ∀ (V : (fibre X).AffineEtale),
    let W := (Scheme.AffineEtale.Spec _).obj V
    ∀ (D : FormalLift ⟨X.ring, d, g⟩ W) (B : AmbientLift (X := X) T W),
      ∃ σ : D.A →ₐ[S] B.B,
        (∀ k, σ (D.fromRing (g.map (MvPolynomial.X k))) = B.polynomial (MvPolynomial.X (w k))) ∧
        (∀ b, AmbientLift.residue (X := X) V B (σ b) =
          FormalLift.residue (X := ⟨X.ring, d, g⟩) V D b) ∧
        ∀ r (J : Fin r ↪o Fin d) (b : D.A),
          ((L.affine V D).hom ≫ (eval W).map j.left).f r
              (AdicCompletion.of Ih (D.complex.X r) (fun I ↦ if I = J then b else 0)) =
            (affine V B).hom.f r (AdicCompletion.of Ih ((B.complex hr).X r)
              (wedgeForm (w ∘ J) (B.elementary (σ b) (T.data.generator 0))))

/-- Paper: Complete Proposition A.3.6.2, p. 500. At every singleton of the sheafified face
diagram the chart section into that face is a quasi-isomorphism. The diagram uses the
extended mixed coefficients and recovers the polynomial factor diagram on global sections. -/
theorem sheafified_faces_singleton {n : ℕ} (A : FrameFamily (Fin (n + 1)))
    (s : A.flagOnIndices.Selectors)
    (Ω : OrdinaryForms (fibre ⟨A.ring, A.dim 0, A.frame 0⟩))
    (L : ∀ i, NaturalChart ⟨A.ring, A.dim i, A.frame i⟩ Ω) :
    let F := A.flagOnIndices
    let X : AffineChart := ⟨A.ring, A.dim 0, A.frame 0⟩
    let T := fun E : Faces[n] ↦ constantFace (R := A.ring) F s rfl E
    let hr := fun E : Faces[n] ↦ constantFace_regular (R := A.ring) F s rfl E
    let hat := ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)
    let global := eval (Scheme.Etale.mk (𝟙 (fibre X)))
    ∃ (K : Faces[n] ⥤ Over Ω.complex)
        (affine : ∀ E, EnvelopeComparisons (X := X) (T E) (hr E) (K.obj E)),
      (∀ E, AgreesOnEnvelopeRestrictions (T E) (hr E) (K.obj E) (affine E) ∧
        ReducesEnvelopeToForms (T E) (hr E) (K.obj E) (affine E)) ∧
      (∀ (E G : Faces[n]) (a : E ⟶ G), QuasiIso (K.map a).left) ∧
      (∃ e : ∀ E, global.obj (K.obj E).left ≅ hat.obj (F.face s E.val E.property).complex,
        ∀ (E G : Faces[n]) (a : E ⟶ G), global.map (K.map a).left ≫ (e G).hom =
          (e E).hom ≫ hat.map (F.map s E.property G.property (leOfHom a))) ∧
      ∀ i,
        let E : Faces[n] := ⟨{i}, Finset.singleton_nonempty i⟩
        let w : Fin (A.dim i) → Fin (T E).vars :=
          fun k ↦ F.faceIndex E.val (Sum.inl ⟨⟨i, Finset.mem_singleton_self i⟩, (A.vertex i).coord k⟩)
        ∃ j : (L i).object ⟶ K.obj E,
          IsLiftedChartSection (X := X) (L i) (T E) (hr E) (affine E) w j ∧ QuasiIso j.left := by
  sorry

/-- Paper: Complete Proposition A.3.6.2, p. 500. The standard and translated frames of
the affine line give presentations with positive-length regular lists and two singleton
comparisons with nonzero cochain maps and nonzero ordinary de Rham differential. -/
theorem sheafified_faces_singleton_line_witness :
    let P := MvPolynomial (Fin 1) S
    ∃ (A : FrameFamily (Fin 2)) (e : A.ring ≃ₐ[S] P) (s : A.flagOnIndices.Selectors)
        (Ω : OrdinaryForms (fibre ⟨A.ring, A.dim 0, A.frame 0⟩))
        (L : ∀ i, NaturalChart ⟨A.ring, A.dim i, A.frame i⟩ Ω),
      (∀ i, ∃ k, e ((A.frame i).map (MvPolynomial.X k)) = MvPolynomial.X 0 + (i.val : P)) ∧
      (∀ i, 0 < (A.vertex i).data.arity) ∧
      (∀ i, (L i).object.hom ≠ 0) ∧ Ω.complex.d 0 1 ≠ 0 ∧
      let F := A.flagOnIndices
      let X : AffineChart := ⟨A.ring, A.dim 0, A.frame 0⟩
      let T := fun E : Faces[1] ↦ constantFace (R := A.ring) F s rfl E
      let hr := fun E : Faces[1] ↦ constantFace_regular (R := A.ring) F s rfl E
      ∃ (K : Faces[1] ⥤ Over Ω.complex)
          (affine : ∀ E, EnvelopeComparisons (X := X) (T E) (hr E) (K.obj E)),
        ∀ i,
          let E : Faces[1] := ⟨{i}, Finset.singleton_nonempty i⟩
          let w : Fin (A.dim i) → Fin (T E).vars :=
            fun k ↦ F.faceIndex E.val (Sum.inl ⟨⟨i, Finset.mem_singleton_self i⟩, (A.vertex i).coord k⟩)
          ∃ j : (L i).object ⟶ K.obj E,
            IsLiftedChartSection (X := X) (L i) (T E) (hr E) (affine E) w j ∧
              QuasiIso j.left ∧ j.left ≠ 0 := by
  intro P
  let R := CommAlgCat.of S P
  obtain ⟨g₀, g₁, Ω, L₀, L₁, hg₀, hg₁, hL₀, hL₁, hd, -⟩ :=
    sheafChange_line_witness
  let frames : Fin 2 → Chart S R 1 := Fin.cases g₀ (fun _ ↦ g₁)
  let charts : ∀ i, NaturalChart ⟨R, 1, frames i⟩ Ω :=
    Fin.cases (motive := fun i ↦ NaturalChart ⟨R, 1, frames i⟩ Ω) L₀ (fun _ ↦ L₁)
  have hframe (i : Fin 2) (k : Fin 1) :
      (frames i).map (MvPolynomial.X k) = MvPolynomial.X 0 + (i.val : P) := by
    rw [Subsingleton.elim k 0]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change g₀.map (MvPolynomial.X 0) = MvPolynomial.X 0 + ((0 : Fin 2).val : P)
      simpa only [Fin.val_zero, Nat.cast_zero, add_zero] using hg₀
    · have hj : (j.succ : Fin 2).val = 1 := congrArg (fun t : Fin 1 ↦ t.succ.val) (Subsingleton.elim j 0)
      rw [hj, Nat.cast_one]
      exact hg₁
  have hchart (i : Fin 2) : (charts i).object.hom ≠ 0 :=
    Fin.cases (motive := fun j ↦ (charts j).object.hom ≠ 0) hL₀ (fun _ ↦ hL₁) i
  let : Nontrivial R := inferInstanceAs (Nontrivial P)
  let vertex (i : Fin 2) : FramedPresentation (frames i) :=
    (FramedPresentation.exists_of_chart (frames i)).choose
  let A : FrameFamily (Fin 2) :=
    { ring := R
      nonzero := inferInstance
      dim := fun _ ↦ 1
      frame := frames
      vertex := vertex
      size := 1
      auxiliary := g₀
      lift := fun i _ ↦ MvPolynomial.X ((vertex i).coord 0) - (i.val : MvPolynomial (Fin (vertex i).vars) S)
      lifts := by
        intro i k
        have hc := AlgHom.congr_fun (vertex i).extendsChart (MvPolynomial.X 0)
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at hc
        rw [map_sub, map_natCast, hc, hframe, add_sub_cancel_right, Subsingleton.elim k 0, hg₀] }
  obtain ⟨s⟩ := A.flagOnIndices.exists_selectors
  obtain ⟨K, affine, -, -, -, hsingle⟩ := sheafified_faces_singleton A s Ω charts
  refine ⟨A, AlgEquiv.refl, s, Ω, charts, fun i ↦ ⟨0, hframe i 0⟩, ?_, hchart, hd, K, affine, ?_⟩
  · exact fun i ↦ (FramedPresentation.exists_of_chart (frames i)).choose_spec
  · intro i
    obtain ⟨j, hsection, hq⟩ := hsingle i
    refine ⟨j, hsection, hq, fun hz ↦ hchart i ?_⟩
    simpa only [hz, Limits.zero_comp] using (Over.w j).symm

end EtaleSite
end Masullo.ADI
