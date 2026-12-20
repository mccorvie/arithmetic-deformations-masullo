module

public import Masullo.AppendixA.SmallEtale.OverlapDiagrams
import Masullo.AppendixA.SmallEtale.AugmentedRoofs_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Augmentation on affine étale objects and common comparison roofs. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite Limits CochainComplex
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)

/-- Paper: Complete Proposition A.3.5.3, p. 498. Comparison of the framed complex with
ordinary sections of its sheaf model on the whole affine chart. -/
@[expose] def GlobalComparison (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) :=
  ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex) ≅
    (eval (Scheme.Etale.mk (𝟙 (fibre X)))).obj object.left

/-- Paper: Complete Proposition A.3.5.3, p. 498. Local identifications on the affine basis
with the cochain complexes of the marked formal lifts. -/
@[expose] def AffineComparisons (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)),
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj T.complex) ≅
      (eval ((Scheme.AffineEtale.Spec _).obj V)).obj object.left

/-- Paper: Complete Proposition A.3.5.3, p. 498. Restriction of global polynomial coefficients
agrees with the marked affine map on each exterior component. -/
@[expose] def AgreesOnRestrictions (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex)
    (atGlobal : GlobalComparison X object) (affine : AffineComparisons X object) : Prop :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V))
      (v : (Scheme.AffineEtale.Spec _).obj V ⟶ Scheme.Etale.mk (𝟙 (fibre X)))
      (r : ℕ) (J : Fin r ↪o Fin X.dim) (b : X.ring),
    (object.left.X r).obj.map v.op (atGlobal.hom.f r (AdicCompletion.of Ih (X.chart.complex.X r)
      (fun K ↦ if K = J then algebraMap X.ring _ b else 0))) =
      (affine V T).hom.f r (AdicCompletion.of Ih (T.complex.X r) (fun K ↦ if K = J then T.fromRing b else 0))

/-- Paper: Complete Definition A.3.6.7, p. 503. On the affine basis the specified map to
ordinary forms reduces the coefficient and differentiates the residual parameters. -/
@[expose] def ReducesToForms (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) (affine : AffineComparisons X object) : Prop :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)),
    ∃ e : (T.A ⧸ hIdeal T.A) ≃+* V.left.unop,
      Spec.map (CommRingCat.ofHom e.toRingHom) = T.mark.hom ∧
      ∀ r (J : Fin r ↪o Fin X.dim) (b : T.A),
        let red := fun x ↦ e (Ideal.Quotient.mk (hIdeal T.A) x)
        let a := (affine V T).hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map object.hom ≫
          (Ω.atAffine V).hom
        a.f r (AdicCompletion.of Ih (T.complex.X r) (fun K ↦ if K = J then b else 0)) =
          red b • exteriorPower.ιMulti V.left.unop r (fun j ↦ KaehlerDifferential.D ℤ V.left.unop
            (red (T.fromRing (X.chart.map (MvPolynomial.X (J j))))))

/-- Paper: Complete Definition A.3.6.7, p. 503. The chart sheaf with its ordinary de Rham
augmentation. On the affine basis the cochain comparison uses the actual étale lift.
Restriction sends b dx_J to its residue times the wedge of the ordinary differentials
of the residual parameters. The marked ring identification comes from the same lift. -/
structure AugmentedChart (X : AffineChart) (Ω : OrdinaryForms (fibre X)) where
  object : Over Ω.complex
  atGlobal : GlobalComparison X object
  affine : AffineComparisons X object
  restricts : AgreesOnRestrictions X object atGlobal affine
  reduces : ReducesToForms X object affine

/-- Paper: Complete Definition A.3.6.7, p. 503. The local augmentation formulas glue on the
small étale site. -/
theorem augmentedChart_nonempty (X : AffineChart) (Ω : OrdinaryForms (fibre X)) :
    Nonempty (AugmentedChart X Ω) := by sorry

/-- Paper: Complete Proposition A.3.5.3, p. 498. The h endomorphism of a sheaf complex acts
by q−1 on every section in every degree. -/
@[expose] def IsHAction {Z : Scheme.{0}} (K : CochainComplex (Sheaf Z.smallEtaleTopology
    (ModuleCat.{0} (AdicCompletion Ih S))) ℤ) (u : K ⟶ K) : Prop :=
  ∀ r (V : Z.Etale) x, ((u.f r).hom.app (op V)) x = algebraMap S (AdicCompletion Ih S) h • x

/-- Paper: Complete Proposition A.3.5.3, p. 498. On the small site the chart object is derived
h-complete, expressed by right orthogonality to complexes on which h is invertible.
The cone of h maps quasi-isomorphically to ordinary forms on this same site, and the
canonical map into that cone gives the de Rham augmentation. -/
theorem sheaf_derived_fibre (X : AffineChart) (Ω : OrdinaryForms (fibre X)) :
    let emb := ComplexShape.embeddingUpNat
    let Q := DerivedCategory.Q (C := Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} (AdicCompletion Ih S)))
    ∃ L : AugmentedChart X Ω,
      let K := L.object.left.extend emb
      (∀ (E : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} (AdicCompletion Ih S))) ℤ)
        (t : E ⟶ E), IsHAction E t → IsIso (Q.map t) → ∀ f : Q.obj E ⟶ Q.obj K, f = 0) ∧
      ∃ (t : K ⟶ K) (p : mappingCone t ⟶ Ω.complex.extend emb),
        IsHAction K t ∧ QuasiIso p ∧ mappingCone.inr t ≫ p = HomologicalComplex.extendMap L.object.hom emb := by sorry

/-- Paper: Complete Definition A.3.6.7, p. 503. On an affine object the envelope augmentation
kills positive divided powers and restricts the ordinary polynomial and exterior
parameters to their residues in the marked affine algebra. -/
@[expose] def IsEnvelopeAugmentation {X : AffineChart} (T : PolynomialPresentation X.ring)
    (hr : T.data.RegularEquations) {Ω : OrdinaryForms (fibre X)} (K : Over Ω.complex)
    (V : (fibre X).AffineEtale) (L : AmbientLift T ((Scheme.AffineEtale.Spec _).obj V))
    (θ : ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj (L.complex hr)) ≅
      (eval ((Scheme.AffineEtale.Spec _).obj V)).obj K.left) : Prop :=
  ∃ e : (L.B ⧸ T.ordinaryIdeal.map L.polynomial) ≃+* V.left.unop,
    Spec.map (CommRingCat.ofHom e.toRingHom) = L.mark.hom ∧
    ∀ r (J : Fin r ↪o Fin T.vars) (b : L.B) (ν : Fin T.data.arity → ℕ),
      let red := fun z ↦ e (Ideal.Quotient.mk (T.ordinaryIdeal.map L.polynomial) z)
      let f := θ.hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map K.hom ≫ (Ω.atAffine V).hom
      f.f r (AdicCompletion.of Ih ((L.complex hr).X r)
        (fun I ↦ if I = J then L.elementary b (T.data.generator ν) else 0)) =
        if ν = 0 then red b • exteriorPower.ιMulti V.left.unop r (fun j ↦
          KaehlerDifferential.D ℤ V.left.unop (red (L.polynomial (MvPolynomial.X (J j))))) else 0

/-- Paper: Complete Proposition A.3.5.3, p. 498. Reduce a coefficient of a formal lift modulo `h` and
read it, through the marking, in the ring of the given affine étale object. -/
@[expose] def FormalLift.residue {X : AffineChart} (V : (fibre X).AffineEtale)
    (D : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)) : D.A →+* V.left.unop :=
  (@Spec.preimage _ V.left.unop D.mark.hom).hom.comp (Ideal.Quotient.mk (hIdeal D.A))

/-- Paper: Complete Definition A.3.6.1, p. 500. Reduce a coefficient of an ambient lift modulo the
ordinary ideal and read it, through the marking, in the ring of the given affine étale object. -/
@[expose] def AmbientLift.residue {X : AffineChart} {T : PolynomialPresentation X.ring}
    (V : (fibre X).AffineEtale) (A : AmbientLift T ((Scheme.AffineEtale.Spec _).obj V)) :
    A.B →+* V.left.unop :=
  (@Spec.preimage _ V.left.unop A.mark.hom).hom.comp
    (Ideal.Quotient.mk (T.ordinaryIdeal.map A.polynomial))

/-- Paper: Complete Proposition A.3.5.3, p. 498. The restriction law of the chart sheaf on the whole affine
basis, for all coefficients: for `V → W` and marked lifts over `W` and `V`, restriction applies to
every exterior coefficient the map of lifts over the chart which induces the given map on residues.
(The case `V = W` compares two marked lifts of one affine object.) -/
@[expose] def AgreesOnAffineRestrictions (X : AffineChart) {Ω : OrdinaryForms (fibre X)}
    (object : Over Ω.complex) (affine : AffineComparisons X object) : Prop :=
  ∀ (V W : (fibre X).AffineEtale) (u : V ⟶ W)
      (D : FormalLift X ((Scheme.AffineEtale.Spec _).obj W))
      (D' : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)),
    ∃ φ : D.A →ₐ[S] D'.A,
      (∀ x, φ (D.fromRing x) = D'.fromRing x) ∧
      (∀ b, FormalLift.residue V D' (φ b) = u.left.unop.hom (FormalLift.residue W D b)) ∧
      ∀ r (x : D.complex.X r),
        (object.left.X r).obj.map ((Scheme.AffineEtale.Spec _).map u).op
            ((affine W D).hom.f r (AdicCompletion.of Ih _ x)) =
          (affine V D').hom.f r (AdicCompletion.of Ih (D'.complex.X r) (fun J ↦ φ (x J)))

/-- Paper: Complete Proposition A.3.5.3, p. 498, and Definition A.3.6.7, p. 503. The augmented chart sheaf
`q-Ω_{R,g}` together with its restriction maps on all sections over the affine basis. The affine
identifications of an `AugmentedChart` are natural only for coefficients coming from `R`; the changes
of frames below are defined by formulas over every affine étale object, so they need the full
restriction law. -/
structure NaturalChart (X : AffineChart) (Ω : OrdinaryForms (fibre X)) extends AugmentedChart X Ω where
  natural : AgreesOnAffineRestrictions X object affine

/-- Paper: Complete Proposition A.3.5.3, p. 498. The chart sheaf with its restriction maps exists over any
model of the ordinary forms. -/
theorem naturalChart_nonempty (X : AffineChart) (Ω : OrdinaryForms (fibre X)) :
    Nonempty (NaturalChart X Ω) := by sorry

section SheafEnvelope
variable {X : AffineChart} (T : PolynomialPresentation X.ring) (hr : T.data.RegularEquations)
  {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex)

/-- Paper: Complete Proposition A.3.6.2, p. 500. Identifications, over the affine basis, of the sections of
a sheaf complex with the completed envelope complexes of the marked ambient lifts. -/
@[expose] def EnvelopeComparisons :=
  ∀ (V : (fibre X).AffineEtale) (A : AmbientLift T ((Scheme.AffineEtale.Spec _).obj V)),
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj (A.complex hr)) ≅
      (eval ((Scheme.AffineEtale.Spec _).obj V)).obj object.left

variable {T} in
/-- Paper: Complete Proposition A.3.6.2, p. 500. A map of extended mixed coefficients over the map `φ` of
ambient lifts: it sends an elementary coefficient `b ⊗ v` to `φ(b) ⊗ v` and is continuous for the
two-precision neighbourhoods. These two conditions determine it. -/
@[expose] def IsCoefficientRestriction {W W' : (fibre X).Etale} (A : AmbientLift T W)
    (A' : AmbientLift T W') (φ : A.B →ₐ[S] A'.B) (Φ : A.coefficients →ₗ[S] A'.coefficients) : Prop :=
  (∀ b v, Φ (A.elementary b v) = A'.elementary (φ b) v) ∧
    ∀ n, ∃ k, ∀ z : A.coefficients, z.val k = 0 → (Φ z).val n = 0

/-- Paper: Complete Proposition A.3.6.2, p. 500. The restriction law of the envelope sheaf on the affine
basis: for `V → W` and marked ambient lifts over `W` and `V`, restriction applies to every exterior
coefficient the coefficient map over the map of ambient lifts which fixes the parameters and
induces the given map on residues. -/
@[expose] def AgreesOnEnvelopeRestrictions (affine : EnvelopeComparisons T hr object) : Prop :=
  ∀ (V W : (fibre X).AffineEtale) (u : V ⟶ W)
      (A : AmbientLift T ((Scheme.AffineEtale.Spec _).obj W))
      (A' : AmbientLift T ((Scheme.AffineEtale.Spec _).obj V)),
    ∃ (φ : A.B →ₐ[S] A'.B) (Φ : A.coefficients →ₗ[S] A'.coefficients),
      (∀ p, φ (A.polynomial p) = A'.polynomial p) ∧
      (∀ b, AmbientLift.residue V A' (φ b) = u.left.unop.hom (AmbientLift.residue W A b)) ∧
      IsCoefficientRestriction A A' φ Φ ∧
      ∀ r (x : (A.complex hr).X r),
        (object.left.X r).obj.map ((Scheme.AffineEtale.Spec _).map u).op
            ((affine W A).hom.f r (AdicCompletion.of Ih _ x)) =
          (affine V A').hom.f r (AdicCompletion.of Ih ((A'.complex hr).X r) (fun J ↦ Φ (x J)))

/-- Paper: Complete Definition A.3.6.7, p. 503. Over every affine object the map to ordinary forms is the
augmentation of the envelope: it has the values of `IsEnvelopeAugmentation` on elementary
coefficients and is continuous for the two-precision neighbourhoods. -/
@[expose] def ReducesEnvelopeToForms (affine : EnvelopeComparisons T hr object) : Prop :=
  ∀ (V : (fibre X).AffineEtale) (A : AmbientLift T ((Scheme.AffineEtale.Spec _).obj V)),
    IsEnvelopeAugmentation T hr object V A (affine V A) ∧
    ∀ r, ∃ k, ∀ x : (A.complex hr).X r, (∀ J, (x J).val k = 0) →
      ((affine V A).hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map object.hom ≫
        (Ω.atAffine V).hom).f r (AdicCompletion.of Ih _ x) = 0

end SheafEnvelope

/-- Paper: Complete Proposition A.3.6.2, p. 500, and Definition A.3.6.7, p. 503. The completed envelope
complex `K` of a regular polynomial presentation as a sheaf complex on the small étale site, with its
ordinary de Rham augmentation. Over an affine object its sections are the extended mixed coefficients
of any marked ambient lift; restriction acts on elementary coefficients through the map of ambient
lifts, and the augmentation is the continuous map of Definition A.3.6.7. -/
structure SheafEnvelope {X : AffineChart} (T : PolynomialPresentation X.ring)
    (hr : T.data.RegularEquations) (Ω : OrdinaryForms (fibre X)) where
  object : Over Ω.complex
  affine : EnvelopeComparisons T hr object
  natural : AgreesOnEnvelopeRestrictions T hr object affine
  reduces : ReducesEnvelopeToForms T hr object affine

/-- Paper: Complete Proposition A.3.6.2, p. 500. The sheaf envelope of a regular presentation exists. -/
theorem sheafEnvelope_nonempty {X : AffineChart} (T : PolynomialPresentation X.ring)
    (hr : T.data.RegularEquations) (Ω : OrdinaryForms (fibre X)) :
    Nonempty (SheafEnvelope T hr Ω) := by sorry

section ChangeOfFrame
variable {R : CommAlgCat.{0} S} {d e : ℕ} {g : Chart S R d} {g' : Chart S R e}

/-- Paper: Complete Proposition A.3.6.9, p. 503, and (A.3.4.14), p. 488. The arrow from the chart sheaf of a
frame `g` to the sheaf envelope of a presentation `T`, given by a choice `w` of parameters of `T`
whose residues are the coordinates of `g`. On every affine étale object it is the map of lifts
`s` with `s(t_i) = X_{w i}` which induces the identity on residues ("the canonical map over `Φ`"),
followed by the coefficient map into the envelope: `b·dt_J ↦ s(b)·dX_{w∘J}`. -/
@[expose] def IsChartSection {Ω : OrdinaryForms (fibre ⟨R,d,g⟩)} (L : NaturalChart ⟨R,d,g⟩ Ω)
    {T : FramedPresentation g'}
    (K : SheafEnvelope (X := ⟨R,e,g'⟩) T.toPolynomialPresentation T.regular Ω)
    (w : Fin d → Fin T.vars) (u : L.object ⟶ K.object) : Prop :=
  ∀ (V : (fibre ⟨R,d,g⟩).AffineEtale)
      (D : FormalLift ⟨R,d,g⟩ ((Scheme.AffineEtale.Spec _).obj V))
      (A : AmbientLift (X := ⟨R,e,g'⟩) T.toPolynomialPresentation ((Scheme.AffineEtale.Spec _).obj V)),
    ∃ s : D.A →ₐ[S] A.B,
      (∀ i, s (D.fromRing (g.map (MvPolynomial.X i))) = A.polynomial (MvPolynomial.X (w i))) ∧
      (∀ b, AmbientLift.residue (X := ⟨R,e,g'⟩) V A (s b) = FormalLift.residue V D b) ∧
      ∀ r (J : Fin r ↪o Fin d) (b : D.A),
        ((L.affine V D).hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map u.left).f r
            (AdicCompletion.of Ih (D.complex.X r) (fun I ↦ if I = J then b else 0)) =
          (K.affine V A).hom.f r (AdicCompletion.of Ih ((A.complex T.regular).X r)
            (wedgeForm (w ∘ J) (A.elementary (s b) (T.data.generator (fun _ ↦ 0)))))

/-- Paper: Complete Proposition A.3.6.9, p. 503 (proof: "we sheafify the construction of
Proposition A.3.4.6"), and (A.3.4.14), p. 488. The sheafified span of the pullback of the identity of `R`,
from the frame `g` to the frame `g'`: for framed presentations of the two frames and a lift `Φ` of the
identity between them, the arrow `left = k₂ J(Φ) ℓ₁` from the first chart sheaf and the arrow
`right = j₂` from the second one, both into the sheaf envelope of the second presentation. -/
structure ChangeRoof {Ω : OrdinaryForms (fibre ⟨R,d,g⟩)} (L : NaturalChart ⟨R,d,g⟩ Ω)
    (L' : NaturalChart ⟨R,e,g'⟩ Ω) where
  source : FramedPresentation g
  target : FramedPresentation g'
  lift : ParameterLift source.toPolynomialPresentation target.toPolynomialPresentation (AlgHom.id S R)
  envelope : SheafEnvelope (X := ⟨R,e,g'⟩) target.toPolynomialPresentation target.regular Ω
  left : L.object ⟶ envelope.object
  right : L'.object ⟶ envelope.object
  left_section : IsChartSection L envelope (lift.vars ∘ source.coord) left
  right_section : IsChartSection L' envelope target.coord right

variable {Ω : OrdinaryForms (fibre ⟨R,d,g⟩)} (L : NaturalChart ⟨R,d,g⟩ Ω) (L' : NaturalChart ⟨R,e,g'⟩ Ω)

/-- Paper: Complete Proposition A.3.6.9, p. 503. The sheafified span exists for any two frames of a nonzero
algebra. (The zero algebra has no framed presentation.) -/
theorem changeRoof_nonempty [Nontrivial R] : Nonempty (ChangeRoof L L') := by sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503 ("the quasi-isomorphisms proved by contracting the normal
directions on the special fibre remain quasi-isomorphisms"). Both arrows of the span are weak
equivalences over the ordinary de Rham augmentation. -/
theorem ChangeRoof.equivalences (E : ChangeRoof L L') :
    augmentedEquivalences Ω E.left ∧ augmentedEquivalences Ω E.right := by sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503. There is exactly one morphism in the category localized over
the ordinary de Rham augmentation which is represented by every sheafified span of the identity:
the presentations and the lift may be chosen freely. -/
theorem existsUnique_sheafChange :
    ∃! T : (localize Ω).obj L.object ⟶ (localize Ω).obj L'.object,
      ∀ E : ChangeRoof L L', T ≫ (localize Ω).map E.right = (localize Ω).map E.left := by sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503. The change `T_{g,g'}` between the chart sheaves of two
systems of étale coordinates, in the category localized over the ordinary de Rham augmentation. It is
the class `right⁻¹ ∘ left` of the sheafified pullback of the identity of `R`. -/
def sheafChange : (localize Ω).obj L.object ⟶ (localize Ω).obj L'.object :=
  (existsUnique_sheafChange L L').exists.choose

/-- Paper: Complete Proposition A.3.6.9, p. 503. The change is computed by any sheafified span of the
identity: `T_{g,g'} ≫ [right] = [left]`. -/
theorem sheafChange_comp (E : ChangeRoof L L') :
    sheafChange L L' ≫ (localize Ω).map E.right = (localize Ω).map E.left :=
  (existsUnique_sheafChange L L').exists.choose_spec E

end ChangeOfFrame

/-- Paper: Complete Proposition A.3.6.9, p. 503, and (A.3.4.5), p. 486. On an affine carrying three frames
there is a common augmented sheaf complex (the envelope of the union of the presentations). Its three
arrows `b_i` are quasi-isomorphisms over the augmentation, they represent the changes `T_{g_i,g_j}`
of `sheafChange`, and on global sections they give the affine frame changes
`AffineChart.change`. This holds for every model of the ordinary forms and of the three chart
sheaves. -/
theorem overlap_common_roof (R : CommAlgCat.{0} S) (d : Fin 3 → ℕ) (g : ∀ i, Chart S R (d i))
    (Ω : OrdinaryForms (fibre ⟨R,d 0,g 0⟩)) (L : ∀ i, NaturalChart ⟨R,d i,g i⟩ Ω) :
    let global := eval (Scheme.Etale.mk (𝟙 (fibre ⟨R,d 0,g 0⟩)))
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} (AdicCompletion Ih S)) ⋙ DerivedCategory.Q
    ∃ (B : Over Ω.complex) (b : ∀ i, (L i).object ⟶ B),
      (∀ i, augmentedEquivalences Ω (b i)) ∧
      (∀ i j, sheafChange (L i) (L j) ≫ (localize Ω).map (b j) = (localize Ω).map (b i)) ∧
      ∀ i j, AffineChart.change (g i) (g j) ≫ Q.map (L j).atGlobal.hom ≫ Q.map (global.map (b j).left) =
          Q.map (L i).atGlobal.hom ≫ Q.map (global.map (b i).left) := by sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503 (second and third sentences). For three systems of étale
coordinates on one affine, the changes `T_{ij}` of `sheafChange` satisfy `T₂₃ T₁₂ = T₁₃` in the
category localized over the ordinary de Rham augmentation (written here in diagrammatic order).
The `T_{ij}` are the classes of the sheafified pullbacks of the identity, so the equation is not a
consequence of how they are chosen.
Deviation: the common affine étale neighbourhood of three charts is taken as the chart itself; the
restrictions of the three charts to it are charts by `restrict_change`. -/
theorem overlap_roofs (R : CommAlgCat.{0} S) (d : Fin 3 → ℕ) (g : ∀ i, Chart S R (d i))
    (Ω : OrdinaryForms (fibre ⟨R,d 0,g 0⟩)) (L : ∀ i, NaturalChart ⟨R,d i,g i⟩ Ω) (i j k : Fin 3) :
    sheafChange (L i) (L j) ≫ sheafChange (L j) (L k) = sheafChange (L i) (L k) := by
  obtain ⟨B, b, hb, hT, -⟩ := overlap_common_roof R d g Ω L
  have hk : IsIso ((localize Ω).map (b k)) :=
    Localization.inverts (augmentedEquivalences Ω).Q (augmentedEquivalences Ω) (b k) (hb k)
  exact (cancel_mono ((localize Ω).map (b k))).mp ((Category.assoc _ _ _).trans
    ((congrArg (sheafChange (L i) (L j) ≫ ·) (hT j k)).trans ((hT i j).trans (hT i k).symm)))

section ChangeOfFrame
variable {R : CommAlgCat.{0} S} {d e : ℕ} {g : Chart S R d} {g' : Chart S R e}
  {Ω : OrdinaryForms (fibre ⟨R,d,g⟩)} (L : NaturalChart ⟨R,d,g⟩ Ω) (L' : NaturalChart ⟨R,e,g'⟩ Ω)

/-- Paper: Complete Proposition A.3.6.9, p. 503. The change between two systems of étale coordinates is
invertible in the localized category. -/
theorem sheafChange_isIso : IsIso (sheafChange L L') := by
  obtain ⟨B, b, hb, hT, -⟩ := overlap_common_roof R (fun i ↦ match i with | 0 => d | 1 => e | 2 => e)
    (fun i ↦ match i with | 0 => g | 1 => g' | 2 => g') Ω
    (fun i ↦ match i with | 0 => L | 1 => L' | 2 => L')
  have h (i) : IsIso ((localize Ω).map (b i)) :=
    Localization.inverts (augmentedEquivalences Ω).Q (augmentedEquivalences Ω) (b i) (hb i)
  have h0 := h 0
  have h1 := h 1
  have hc := hT 0 1
  exact IsIso.of_isIso_fac_right hc

end ChangeOfFrame

section LineWitnessHelpers

private theorem translate_bijective :
    Function.Bijective (MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) S))) := by
  let f := MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) S))
  let g := MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) S))
  have hfg : f.comp g = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [Fin.isValue, Subsingleton.elim i 0, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      map_sub, map_one, add_sub_cancel_right, AlgHom.coe_id, id_eq, f, g]
  have hgf : g.comp f = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [Fin.isValue, Subsingleton.elim i 0, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      map_add, map_one, sub_add_cancel, AlgHom.coe_id, id_eq, g, f]
  refine Function.bijective_iff_has_inverse.mpr ⟨g, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun φ : MvPolynomial (Fin 1) S →ₐ[S] _ ↦ φ x) hgf
  · exact congrArg (fun φ : MvPolynomial (Fin 1) S →ₐ[S] _ ↦ φ x) hfg

private def translateChart : Chart S (CommAlgCat.of S (MvPolynomial (Fin 1) S)) 1 where
  tower := inferInstance
  flatBase := inferInstance
  smooth := inferInstanceAs (Algebra.Smooth S (MvPolynomial (Fin 1) S))
  map := MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)
  etale := RingHom.Etale.of_bijective translate_bijective

private theorem hIdeal_line_ne_top : hIdeal (MvPolynomial (Fin 1) S) ≠ ⊤ := by
  let ψ : MvPolynomial (Fin 1) S →+* ℤ :=
    (Polynomial.evalRingHom 1).comp (MvPolynomial.eval (fun _ ↦ 0))
  have hle : hIdeal (MvPolynomial (Fin 1) S) ≤ RingHom.ker ψ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [MvPolynomial.eval_zero', MvPolynomial.algebraMap_eq, h, RingHom.coe_comp,
      Polynomial.coe_evalRingHom, Function.comp_apply, map_sub, MvPolynomial.constantCoeff_C, map_one,
      Polynomial.eval_X, sub_self, ψ]
  intro htop
  rw [htop, top_le_iff] at hle
  exact RingHom.ker_ne_top ψ hle

private theorem ιMulti_zero_ne {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] (f : Fin 0 → M) : exteriorPower.ιMulti R 0 f ≠ 0 := by
  intro hf
  have := congrArg Subtype.val hf
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] at this
  exact one_ne_zero this

/-- The augmentation of a chart sheaf over a nonzero special fibre is nonzero. -/
private theorem rf2A_hom_ne_zero (X : AffineChart) (hX : hIdeal X.ring ≠ ⊤)
    (Ω : OrdinaryForms (fibre X)) (L : AugmentedChart X Ω) : L.object.hom ≠ 0 := by
  intro h0
  have : AlgebraicGeometry.Etale (𝟙 (fibre X)) := inferInstance
  let V : (fibre X).AffineEtale :=
    @Scheme.AffineEtale.mk _ (CommRingCat.of (X.ring ⧸ hIdeal X.ring)) (𝟙 (fibre X)) this
  obtain ⟨T⟩ := exists_formalLift X V
  obtain ⟨e, -, he⟩ := L.reduces V T
  have := he 0 ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩ 1
  have hnt : Nontrivial ↑(unop V.left) := Ideal.Quotient.nontrivial_iff.mpr hX
  have hz : (eval ((Scheme.AffineEtale.Spec (fibre X)).obj V)).map L.object.hom = 0 := by
    ext r : 1
    simp only [eval, Functor.mapHomologicalComplex_obj_X, Functor.flip_obj_obj, ObjectProperty.ι_obj, h0,
      Functor.map_zero, HomologicalComplex.zero_f]
    rfl
  simp only [hz, Limits.zero_comp, Limits.comp_zero, HomologicalComplex.zero_f, map_one, one_smul] at this
  exact ιMulti_zero_ne _ (this.symm.trans rfl)

end LineWitnessHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. On the line the sheaf carrying the translated
frame has a nonzero augmentation, and its affine de Rham differential is nonzero. -/
theorem augmented_line_witness :
    let A := MvPolynomial (Fin 1) S
    let R := CommAlgCat.of S A
    ∃ (g : Chart S R 1) (Ω : OrdinaryForms (fibre ⟨R,1,g⟩)) (L : AugmentedChart ⟨R,1,g⟩ Ω),
      g.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧ L.object.hom ≠ 0 ∧ Ω.complex.d 0 1 ≠ 0 :=
  by
  intro A R
  obtain ⟨Ω, hd, -⟩ := ordinary_line_witness
  obtain ⟨L⟩ := augmentedChart_nonempty ⟨R, 1, translateChart⟩ Ω
  exact ⟨translateChart, Ω, L, by simp only [translateChart, Fin.isValue, MvPolynomial.aeval_X],
    rf2A_hom_ne_zero ⟨R, 1, translateChart⟩ hIdeal_line_ne_top Ω L, hd⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503. On the line the standard frame and its translate by one
are two different systems of coordinates. Their chart sheaves over one model of the ordinary forms
have nonzero augmentations, the sheafified span of the identity between them exists, and the change
of `sheafChange` is the isomorphism it represents. -/
theorem sheafChange_line_witness :
    let R := CommAlgCat.of S (MvPolynomial (Fin 1) S)
    ∃ (g g' : Chart S R 1) (Ω : OrdinaryForms (fibre ⟨R,1,g⟩)) (L : NaturalChart ⟨R,1,g⟩ Ω)
      (L' : NaturalChart ⟨R,1,g'⟩ Ω),
      g.map (MvPolynomial.X 0) = MvPolynomial.X 0 ∧ g'.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      L.object.hom ≠ 0 ∧ L'.object.hom ≠ 0 ∧ Ω.complex.d 0 1 ≠ 0 ∧ IsIso (sheafChange L L') ∧
      ∃ E : ChangeRoof L L', sheafChange L L' ≫ (localize Ω).map E.right = (localize Ω).map E.left := by
  intro R
  obtain ⟨Ω, hd, -⟩ := ordinary_line_witness
  obtain ⟨L⟩ := naturalChart_nonempty ⟨R, 1, Graph.identityChart 1⟩ Ω
  obtain ⟨L'⟩ := naturalChart_nonempty ⟨R, 1, translateChart⟩ Ω
  have : Nontrivial R := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) S))
  obtain ⟨E⟩ := changeRoof_nonempty L L'
  refine ⟨Graph.identityChart 1, translateChart, Ω, L, L', ?_,
    by simp only [translateChart, Fin.isValue, MvPolynomial.aeval_X],
    rf2A_hom_ne_zero ⟨R, 1, Graph.identityChart 1⟩ hIdeal_line_ne_top Ω L.toAugmentedChart,
    rf2A_hom_ne_zero ⟨R, 1, translateChart⟩ hIdeal_line_ne_top Ω L'.toAugmentedChart,
    hd, sheafChange_isIso L L', E, sheafChange_comp L L' E⟩
  rw [Graph.identityChart_map]
  rfl

end Masullo.ADI.EtaleSite
