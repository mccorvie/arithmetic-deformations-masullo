module

public import Masullo.AppendixA.SmallEtale.RoofRestriction
import Masullo.AppendixA.SmallEtale.NonaffineDescent_Imports

/-! Complete, Appendix A.

ADI v1, §3.5. An open equipped with an étale map to affine space can itself
be nonaffine. Its closed fibre has the ordinary small étale topology. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory Limits CochainComplex AlgebraicGeometry
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hat" => Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ)
local notation "siteObj" => Functor.obj (Scheme.AffineEtale.Spec _)

/-- Paper: Complete Proposition A.3.5.3, p. 498. An affine neighborhood of the chart open's
special fibre is étale over the framed base by composition. -/
@[expose] def affineOverChart {X : AffineChart} (B : (fibre X).Etale) (V : B.left.AffineEtale) :=
  (composeEtale B.hom B.prop).obj (siteObj V)

/-- Paper: Complete Proposition A.3.5.3, p. 498. Reduce a lifted coefficient modulo h and
use the marking of the formal lift to read it in the ring of the given affine object. -/
@[expose] def FormalLift.markedReduction {X : AffineChart} {B : (fibre X).Etale}
    (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V)) : T.A →+* V.left.unop :=
  (@Spec.preimage _ V.left.unop T.mark.hom).hom.comp (Ideal.Quotient.mk (hIdeal T.A))

/-- Paper: Complete Proposition A.3.5.3, p. 498. On each affine object, a marked lift gives
a cochain identification of its completed Jackson complex with ordinary sections. -/
@[expose] def AffineComparisonsOver {X : AffineChart} (B : (fibre X).Etale) {Ω : OrdinaryForms B.left}
    (K : Over Ω.complex) :=
  ∀ (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V)),
    (hat).obj T.complex ≅ (eval (siteObj V)).obj K.left

section
variable {X : AffineChart} (B : (fibre X).Etale) {Ω : OrdinaryForms B.left}

/-- Paper: Complete Proposition A.3.5.3, p. 498. For every affine restriction, the map over
the framed base lifting its marked residue map acts on every exterior coefficient. -/
@[expose] def AgreesOnRestrictionsOver (K : Over Ω.complex) (affine : AffineComparisonsOver B K) : Prop :=
  ∀ {V W : B.left.AffineEtale} (u : V ⟶ W)
      (T : FormalLift X (affineOverChart B W)) (T' : FormalLift X (affineOverChart B V)),
    ∃ φ : T.A →ₐ[S] T'.A,
      (∀ x, φ (T.fromRing x) = T'.fromRing x) ∧
      (∀ b, FormalLift.markedReduction (B := B) V T' (φ b) =
        u.left.unop.hom (FormalLift.markedReduction (B := B) W T b)) ∧
      ∀ r (x : T.complex.X r),
        (K.left.X r).obj.map ((Scheme.AffineEtale.Spec _).map u).op
          ((affine W T).hom.f r (AdicCompletion.of Ih _ x)) =
        (affine V T').hom.f r (AdicCompletion.of Ih (T'.complex.X r) (fun J ↦ φ (x J)))

/-- Paper: Complete Proposition A.3.5.3, p. 498. The augmentation on each affine lift reduces
a coefficient in its marking and wedges the ordinary differentials of the residual parameters. -/
@[expose] def ReducesToFormsOver (K : Over Ω.complex) (affine : AffineComparisonsOver B K) : Prop :=
  ∀ (V : B.left.AffineEtale) (T : FormalLift X (affineOverChart B V))
      (r : ℕ) (J : Fin r ↪o Fin X.dim) (b : T.A),
    let red := FormalLift.markedReduction (B := B) V T
    let aug := (affine V T).hom ≫ (eval (siteObj V)).map K.hom ≫ (Ω.atAffine V).hom
    aug.f r (AdicCompletion.of Ih (T.complex.X r) (fun I ↦ if I = J then b else 0)) =
      red b • exteriorPower.ιMulti V.left.unop r (fun j ↦
        KaehlerDifferential.D ℤ V.left.unop (red (T.fromRing (X.chart.map (MvPolynomial.X (J j))))))

end

section Restriction

variable {X : AffineChart} (B : (fibre X).Etale)

private def rel345_26_restrictOrdinary (Ω : OrdinaryForms (fibre X)) : OrdinaryForms B.left :=
  ⟨(restrictComplex B.hom B.prop).obj Ω.complex,
    fun V ↦ Ω.atAffine ((affineCompose B.hom B.prop).obj V),
    fun _ _ u r ↦ Ω.natural _ _ ((affineCompose B.hom B.prop).map u) r⟩

/-- The affine comparison and its coefficient formulas restrict along an étale arrow. -/
private theorem rel345_26_restrictNatural {Ω : OrdinaryForms (fibre X)}
    (L : NaturalChart X Ω) :
    let Ω' := rel345_26_restrictOrdinary B Ω
    let K : Over Ω'.complex := Over.mk ((restrictComplex B.hom B.prop).map L.object.hom)
    ∃ affine : AffineComparisonsOver B K,
      AgreesOnRestrictionsOver B K affine ∧ ReducesToFormsOver B K affine := by
  intro Ω' K
  let comparison : AffineComparisonsOver B K :=
    fun V T ↦ L.affine ((affineCompose B.hom B.prop).obj V) T
  refine ⟨comparison, ?_, ?_⟩
  · intro V W u T T'
    exact L.natural _ _ ((affineCompose B.hom B.prop).map u) T T'
  · intro V T r J b
    let W := (affineCompose B.hom B.prop).obj V
    obtain ⟨e, he, heval⟩ := L.reduces W T
    have hpre : Spec.preimage T.mark.hom = CommRingCat.ofHom e.toRingHom :=
      Spec.map_injective ((Spec.map_preimage _).trans he.symm)
    have hred : T.markedReduction (B := B) V = e.toRingHom.comp (Ideal.Quotient.mk (hIdeal T.A)) :=
      congrArg (fun f : CommRingCat.of (T.A ⧸ hIdeal T.A) ⟶ V.left.unop ↦
        f.hom.comp (Ideal.Quotient.mk (hIdeal T.A))) hpre
    dsimp only
    rw [hred]
    exact heval r J b

end Restriction

section DescentProof
open Opposite
open DerivedCategory (Q)
local notation "emb" => ComplexShape.embeddingUpNat

private theorem residueBase {X : AffineChart} (V : (fibre X).AffineEtale)
    (T : FormalLift X (siteObj V)) (x : X.ring) :
    T.residue V (T.fromRing x) =
      (Spec.preimage V.hom).hom (Ideal.Quotient.mk (hIdeal X.ring) x) := by
  let e : CommRingCat.of (T.A ⧸ hIdeal T.A) ⟶ V.left.unop := Spec.preimage T.mark.hom
  have he : Spec.map e = T.mark.hom := Spec.map_preimage _
  have hcomp : CommRingCat.ofHom T.reduction ≫ e = Spec.preimage V.hom := Spec.map_injective (by
    rw [Spec.map_comp, he]
    exact T.mark_over.trans (Spec.map_preimage _).symm)
  calc
    _ = e.hom (T.reduction (Ideal.Quotient.mk _ x)) :=
      congrArg e.hom (T.reduction_spec x).symm
    _ = _ := congrArg (fun m ↦ m.hom (Ideal.Quotient.mk (hIdeal X.ring) x)) hcomp

/-- The marked reduction on base coefficients is the ring map of the affine étale object. -/
private theorem rel345_26_markedReduction_fromRing {X : AffineChart}
    {B : (fibre X).Etale} {V : B.left.AffineEtale} (T : FormalLift X (affineOverChart B V))
    (f : CommRingCat.of (X.ring ⧸ hIdeal X.ring) ⟶ V.left.unop)
    (hf : Spec.map f = (affineOverChart B V).hom) (x : X.ring) :
    T.markedReduction (B := B) V (T.fromRing x) = f.hom (Ideal.Quotient.mk (hIdeal X.ring) x) := by
  let W := (affineCompose B.hom B.prop).obj V
  have hpre : Spec.preimage W.hom = f := Spec.map_injective
    ((Spec.map_preimage _).trans hf.symm)
  exact (residueBase W T x).trans
    (congrArg (fun m ↦ m.hom (Ideal.Quotient.mk (hIdeal X.ring) x)) hpre)

/-! ### Descent detected on the affine basis

Here `F` will take an étale sheaf to its presheaf of affine sections and `G` will
sheafify on the basis. We work in the derived category of presheaves, where
products and completeness can be checked objectwise. The comparison with a
K-injective resolution becomes an isomorphism after applying `G`. To show that
it was already an isomorphism, we show that both sides are right orthogonal
to the kernel of `G`. -/

section DerivedLocalization
open Pretriangulated

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (G : B ⥤ A) (F : A ⥤ B) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
local notation "cm" => ComplexShape.up ℤ
local notation "Qh" => DerivedCategory.Qh
local notation "Hq" => HomotopyCategory.quotient _ cm
local notation "Fc" => F.mapHomologicalComplex cm
local notation "Gc" => G.mapHomologicalComplex cm

private theorem liftToInjective {K I : CochainComplex A ℤ} [I.IsKInjective]
    (u : Q.obj K ⟶ Q.obj I) : ∃ f : K ⟶ I, Q.map f = u := by
  let e := DerivedCategory.quotientCompQhIso A
  obtain ⟨v, hv⟩ := (IsKInjective.Qh_map_bijective ((Hq).obj K) I).surjective
    (e.hom.app K ≫ u ≫ e.inv.app I)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient A cm).map_surjective v
  refine ⟨f, (cancel_epi (e.hom.app K)).mp ?_⟩
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality, hv]
  simp only [Category.assoc, e, Iso.inv_hom_id_app, Category.comp_id]

private theorem nullToInjective {K I : CochainComplex A ℤ} [I.IsKInjective]
    (f : K ⟶ I) (hf : Q.map f = 0) : Nonempty (Homotopy f 0) := by
  rw [← HomotopyCategory.quotient_map_eq_zero_iff]
  apply (IsKInjective.Qh_map_bijective ((Hq).obj K) I).injective
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app I),
    DerivedCategory.quotientCompQhIso_hom_naturality, hf, zero_comp, comp_zero]

private theorem localInjective (adj : G ⊣ F) (I : CochainComplex A ℤ) [I.IsKInjective]
    (M : DerivedCategory B) (hM : IsZero (G.mapDerivedCategory.obj M)) :
    ∀ u : M ⟶ Q.obj ((Fc).obj I), u = 0 := by
  have : IsKInjective ((Fc).obj I) :=
    isKInjective_mapHomologicalComplex_of_exact F G adj I
  let T := (Q (C := B)).objPreimage M
  let e : Q.obj T ≅ M := Q.objObjPreimageIso M
  intro u
  obtain ⟨f, hf⟩ := liftToInjective (e.hom ≫ u)
  let a := adj.mapHomologicalComplex cm
  let g := (a.homEquiv T I).symm f
  have hz : IsZero (Q.obj ((Gc).obj T)) :=
    hM.of_iso ((G.mapDerivedCategoryFactors.app T).symm ≪≫ G.mapDerivedCategory.mapIso e)
  obtain ⟨h⟩ := nullToInjective g (hz.eq_of_src _ _)
  have hfg : f = a.unit.app T ≫ (Fc).map g :=
    ((a.homEquiv T I).apply_symm_apply f).symm.trans (a.homEquiv_unit _ _ g)
  rw [← cancel_epi e.hom, ← hf, hfg, Functor.map_comp, comp_zero]
  have hm : Q.map ((Fc).map g) = 0 := by
    rw [DerivedCategory.Q_map_eq_of_homotopy _ (F.mapHomotopy h), Functor.map_zero, Functor.map_zero]
  rw [hm, comp_zero]

/-- Right orthogonality to complexes killed by sheafification. -/
private def onBasis (N : DerivedCategory B) : Prop :=
  ∀ M, IsZero (G.mapDerivedCategory.obj M) → ∀ f : M ⟶ N, f = 0

private theorem onBasisIso {N N' : DerivedCategory B} (e : N ≅ N') (h : onBasis G N') :
    onBasis G N := by
  intro M hM f
  rw [← cancel_mono e.hom, h M hM (f ≫ e.hom), zero_comp]

private theorem onBasisPre {N : DerivedCategory B} (hn : onBasis G N)
    {X Y : DerivedCategory B} (f : X ⟶ Y) (hf : IsIso (G.mapDerivedCategory.map f)) :
    Function.Bijective fun g : Y ⟶ N ↦ f ≫ g := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g k
  have hz : IsZero (G.mapDerivedCategory.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.mapDerivedCategory.map_distinguished T ht)).2 hf
  constructor
  · intro u v huv
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ T ht (u - v)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact huv)
    exact sub_eq_zero.mp (hw.trans (by rw [hn Z hz w, comp_zero]))
  · intro u
    have hz' : IsZero (G.mapDerivedCategory.obj (Z⟦(-1 : ℤ)⟧)) :=
      ((CategoryTheory.shiftFunctor (DerivedCategory A) (-1 : ℤ)).map_isZero hz).of_iso
        ((G.mapDerivedCategory.commShiftIso (-1 : ℤ)).app Z)
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang T ht) u
      (hn _ hz' _)
    exact ⟨v, hv.symm⟩

variable {R : Type} [CommRing R] [Linear R B] [HasProductsOfShape ℕ (DerivedCategory B)]

/-- Against any object of the kernel, locality modulo `r` makes multiplication by
`r` bijective on maps into `X`. Derived completeness then forces those maps to vanish. -/
private theorem onBasisOfReduction (r : R) {X Y : DerivedCategory B} {p : X ⟶ Y}
    {δ : Y ⟶ X⟦(1 : ℤ)⟧} (ht : Triangle.mk (r • 𝟙 X) p δ ∈ distTriang _)
    (hc : IsDerivedCompleteAt X r) (hy : onBasis G Y) : onBasis G X := by
  intro M hM
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc
  let T := Triangle.mk (r • 𝟙 X) p δ
  have hh (u : M ⟶ X) : (r • 𝟙 M) ≫ u = u ≫ (r • 𝟙 X) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  constructor
  · intro u v huv
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang T ht) (u - v)
      (by change (u - v) ≫ (r • 𝟙 X) = 0
          rw [← hh, Preadditive.comp_sub, sub_eq_zero]; exact huv)
    have hz : IsZero (G.mapDerivedCategory.obj (M⟦(1 : ℤ)⟧)) :=
      ((CategoryTheory.shiftFunctor (DerivedCategory A) (1 : ℤ)).map_isZero hM).of_iso
        ((G.mapDerivedCategory.commShiftIso (1 : ℤ)).app M)
    have hw' : w = 0 := by
      apply (CategoryTheory.shiftFunctor (DerivedCategory B) (1 : ℤ)).map_injective
      let e := (shiftFunctorCompIsoId (DerivedCategory B) (-1 : ℤ) 1 (by decide)).app Y
      rw [Functor.map_zero, ← cancel_mono e.hom, hy _ hz (_ ≫ e.hom), zero_comp]
    exact sub_eq_zero.mp (hw.trans (by rw [hw', zero_comp]))
  · intro u
    obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ T ht u (hy M hM _)
    exact ⟨v, (hh _).trans hv.symm⟩

variable [F.Full] [F.Faithful]

private theorem sectionsMap (adj : G ⊣ F) {K I : CochainComplex A ℤ} (j : K ⟶ I) [QuasiIso j] :
    IsIso (G.mapDerivedCategory.map (Q.map ((Fc).map j))) := by
  let a := adj.mapHomologicalComplex cm
  have hi (X : CochainComplex A ℤ) : IsIso (a.counit.app X) := by
    infer_instance
  have hq : IsIso (Q.map ((Gc).map ((Fc).map j))) := by
    have h := a.counit.naturality j
    change (Gc).map ((Fc).map j) ≫ a.counit.app I = a.counit.app K ≫ j at h
    rw [← isIso_comp_right_iff _ (Q.map (a.counit.app I))]
    rw [← Functor.map_comp, h, Functor.map_comp]
    infer_instance
  rw [← isIso_comp_right_iff _ (G.mapDerivedCategoryFactors.hom.app ((Fc).obj I))]
  rw [Functor.mapDerivedCategoryFactors_hom_naturality]
  infer_instance

private theorem resolvedSections (adj : G ⊣ F) {K I : CochainComplex A ℤ} [I.IsKInjective]
    (j : K ⟶ I) [QuasiIso j] (hl : onBasis G (Q.obj ((Fc).obj K))) :
    QuasiIso ((Fc).map j) := by
  let f := Q.map ((Fc).map j)
  have hf := sectionsMap G F adj j
  obtain ⟨g, hg⟩ := (onBasisPre G hl f hf).surjective (𝟙 _)
  change f ≫ g = 𝟙 _ at hg
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 ⟨g, hg, ?_⟩
  apply (onBasisPre G (localInjective G F adj I) f hf).injective
  change f ≫ g ≫ f = f ≫ 𝟙 _
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- Lift a derived map to a chain map into the resolution. Its affine restriction
vanishes by completeness, and the counit recovers the original map. -/
private theorem resolvedOrthogonal (adj : G ⊣ F) (r : R) {K I : CochainComplex A ℤ}
    [I.IsKInjective] (j : K ⟶ I) [QuasiIso j] (hl : onBasis G (Q.obj ((Fc).obj K)))
    (hc : IsDerivedCompleteAt (Q.obj ((Fc).obj K)) r)
    {E : CochainComplex A ℤ} (t : E ⟶ E) (ht : (Fc).map t = r • 𝟙 _) [QuasiIso t]
    (u : Q.obj E ⟶ Q.obj K) : u = 0 := by
  have := resolvedSections G F adj j hl
  have hc' := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (asIso (Q.map ((Fc).map j))) r).mp hc
  obtain ⟨g, hg⟩ := liftToInjective (u ≫ Q.map j)
  have hb := onBasisPre G (localInjective G F adj I) _ (sectionsMap G F adj t)
  rw [ht, Functor.map_smul, CategoryTheory.Functor.map_id] at hb
  have hz := DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc' hb (Q.map ((Fc).map g))
  have hx := G.mapDerivedCategoryFactors_hom_naturality ((Fc).map g)
  rw [hz, Functor.map_zero, zero_comp] at hx
  let a := adj.mapHomologicalComplex cm
  have hi (X : CochainComplex A ℤ) : IsIso (a.counit.app X) := by
    infer_instance
  have h := a.counit.naturality g
  change (Gc).map ((Fc).map g) ≫ a.counit.app I = a.counit.app E ≫ g at h
  rw [← cancel_mono (Q.map j), ← hg, zero_comp, ← cancel_epi (Q.map (a.counit.app E)),
    ← Functor.map_comp, ← h, Functor.map_comp, comp_zero,
    ← cancel_epi (G.mapDerivedCategoryFactors.hom.app ((Fc).obj E)), ← Category.assoc, ← hx, zero_comp, comp_zero]

end DerivedLocalization

section PresheafProducts

open DerivedCompleteRecurrence
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R : Type} [CommRing R] {J : Type 1} [Category.{0} J]
local notation "Mod" => (ModuleCat R : Type 1)
local notation "Ps" => J ⥤ Mod

private theorem completeEval {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] (X : C) (r : R)
    [PreservesLimit (Discrete.functor (fun _ : ℕ ↦ X)) F]
    (hx : IsDerivedCompleteAt (F.obj X) r) : IsIso (F.map (oneSubSmulShift X r)) := by
  let e := piComparison F (fun _ : ℕ ↦ X)
  have he : e ≫ oneSubSmulShift (F.obj X) r = F.map (oneSubSmulShift X r) ≫ e := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul]
    dsimp only [e]
    rw [piComparison_comp_π, piComparison_comp_π, Category.assoc, piComparison_comp_π,
      ← F.map_comp, oneSubSmulShift_π, F.map_sub, F.map_smul]
  have : IsIso (oneSubSmulShift (F.obj X) r) := hx
  rw [← isIso_comp_right_iff _ e, ← he]
  infer_instance

/-- On presheaves of modules, the countable product used to test completeness
can be formed before localization and evaluated term by term. -/
private theorem completeDiagram (K : CochainComplex (Ps) ℤ) (r : R)
    (hc : ∀ n j, IsDerivedCompleteAt ((K.X n).obj j) r) :
    IsDerivedCompleteAt (Q.obj K) r := by
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := Ps)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  apply isDerivedCompleteAt_map Q
  have hi (n : ℤ) : IsIso ((oneSubSmulShift K r).f n) := by
    have : (HomologicalComplex.eval (Ps) (.up ℤ) n).Linear R := ⟨by intros; rfl⟩
    refine completeEval (HomologicalComplex.eval (Ps) (.up ℤ) n) K r ?_
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro j
    have : ((evaluation J Mod).obj j).Linear R := ⟨by intros; rfl⟩
    exact completeEval ((evaluation J Mod).obj j) (K.X n) r (hc n j)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem completeDiagramExt (K : CochainComplex (Ps) ℕ) (r : R)
    (hc : ∀ n j, IsDerivedCompleteAt ((K.X n).obj j) r) :
    IsDerivedCompleteAt (Q.obj (K.extend emb)) r := by
  apply completeDiagram
  intro n j
  let E := (evaluation J Mod).obj j
  by_cases hh : ∃ i, (emb).f i = n
  · obtain ⟨i, hi⟩ := hh
    exact (isDerivedCompleteAt_iff_of_iso (E.mapIso (K.extendXIso emb hi)) r).mpr (hc i j)
  · have hz := E.map_isZero (K.isZero_extend_X emb n (not_exists.mp hh))
    apply isDerivedCompleteAt_of_isNilpotent
    exact ⟨1, by rw [pow_one]; exact End.ext (hz.eq_of_src _ _)⟩

private theorem shortExactDiagram (s : ShortComplex (Ps))
    (hs : ∀ j, (s.map ((evaluation J Mod).obj j)).ShortExact) : s.ShortExact := by
  have : ∀ j, Mono (s.f.app j) := fun j ↦ (hs j).mono_f
  have : ∀ j, Epi (s.g.app j) := fun j ↦ (hs j).epi_g
  refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j ↦ ?_
  have hj := (ShortComplex.exact_iff_isZero_homology _).mp (hs j).exact
  exact hj.of_iso (s.mapHomologyIso ((evaluation J Mod).obj j)).symm

end PresheafProducts

section Resolution

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private theorem resolveNonnegative [EnoughInjectives A] (K : CochainComplex A ℕ) :
    ∃ (I : CochainComplex A ℤ) (j : K.extend emb ⟶ I), QuasiIso j ∧ I.IsKInjective ∧
      I.IsStrictlyGE 0 ∧ ∀ n, Injective (I.X n) := by
  let L : CochainComplex.Plus A := ⟨K.extend emb, 0, inferInstance⟩
  obtain ⟨J, _, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective L 0
  let I := ((InjectiveObject.ι A).mapHomologicalComplex (.up ℤ)).obj J.obj
  exact ⟨I, j.hom, hj, inferInstanceAs (IsKInjective I), inferInstanceAs
    (CochainComplex.IsStrictlyGE I 0), fun n ↦ (J.obj.X n).property⟩

private theorem acyclicExtend [EnoughInjectives A] (T : A ⥤ B) [T.Additive]
    (K : CochainComplex A ℕ) (ha : ∀ n, T.rightAcyclic (K.X n))
    (i : ℤ) : T.rightAcyclic ((K.extend emb).X i) := by
  by_cases hh : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hh
    exact T.rightAcyclic.prop_of_iso (K.extendXIso emb hn).symm (ha n)
  · have := (K.isZero_extend_X emb i (not_exists.mp hh)).injective
    exact T.rightAcyclic_of_injective _

private theorem restrictAcyclic [EnoughInjectives A] {J : Type 1} [Category.{0} J]
    (F : A ⥤ J ⥤ B) [F.Additive]
    (K : CochainComplex A ℕ)
    (ha : ∀ j n, (F ⋙ (evaluation J B).obj j).rightAcyclic (K.X n))
    (I : CochainComplex A ℤ) (ι : K.extend emb ⟶ I) [QuasiIso ι] [I.IsStrictlyGE 0]
    (hi : ∀ n, Injective (I.X n)) : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map ι) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).2
  intro j
  let T := F ⋙ (evaluation J B).obj j
  exact T.quasiIso_mapHomologicalComplex_of_rightAcyclic ι
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ (acyclicExtend T K (ha j))
    (fun n ↦ T.rightAcyclic_of_injective _)

private theorem extendExact (s : ShortComplex (CochainComplex A ℕ))
    (F : A ⥤ B) [F.Additive]
    (hf : (s.map (F.mapHomologicalComplex (.up ℕ))).ShortExact) :
    ((s.map ((emb).extendFunctor A)).map (F.mapHomologicalComplex (.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (F.mapIso (s.X₁.extendXIso emb hn)).symm (F.mapIso (s.X₂.extendXIso emb hn)).symm
      (F.mapIso (s.X₃.extendXIso emb hn)).symm ?_ ?_)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hf n)
    · change F.map _ ≫ F.map ((HomologicalComplex.extendMap s.f emb).f i) = F.map (s.f.f n) ≫ F.map _
      rw [← F.map_comp, ← F.map_comp, HomologicalComplex.extendMap_f _ _ hn, Iso.inv_hom_id_assoc]
    · change F.map _ ≫ F.map ((HomologicalComplex.extendMap s.g emb).f i) = F.map (s.g.f n) ≫ F.map _
      rw [← F.map_comp, ← F.map_comp, HomologicalComplex.extendMap_f _ _ hn, Iso.inv_hom_id_assoc]
  · have hz (K : CochainComplex A ℕ) := F.map_isZero (K.isZero_extend_X emb i (not_exists.mp hi))
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz s.X₂))
      ((hz s.X₁).mono _) ((hz s.X₃).epi _)

end Resolution

/-! ### Ordinary forms on the small étale site

The comparison on the affine basis identifies the underlying abelian sheaves
with the forms from Part I. Forgetting scalars is exact and takes injective
module sheaves to sheaves acyclic for sections. -/

section Forms

open Masullo.ADII.Descent Masullo.ADII.Affine
open Stacks.ConstantRingModules Stacks.Cohomology
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] IsGrothendieckAbelian.enoughInjectives
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "forgetM" => forget₂ Mod Ab
local notation "forgetZ" => forget₂ (ModuleCat ℤ : Type 1) Ab

variable {Z : Scheme.{0}}
local notation "Jt" => Z.smallEtaleTopology

private local instance descentForgetCompose (X : Scheme.{0}) : X.smallEtaleTopology.HasSheafCompose (forgetM) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab)
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget Mod) P hP)

private theorem ordinaryMap_eq {A B : smoothRings.FullSubcategory}
    (f : A ⟶ B) : ordinaryMap f.hom.hom = deRhamMap f :=
  (exists_ordinaryMap f.hom.hom).unique (ordinaryMap_apply _) (deRhamMap_smul_ιMulti_D f)

private def ordinaryIso (Y : smoothSchemes.FullSubcategory) (Ω : OrdinaryForms Y.obj) (n : ℕ) :
    (sheafCompose Y.obj.smallEtaleTopology forgetM).obj (Ω.complex.X n) ≅
    (sheafCompose Y.obj.smallEtaleTopology forgetZ).obj (etaleFormsSheaf Y n) := by
  let F := (Scheme.AffineEtale.sheafEquiv Y.obj Ab).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology Y.obj) Ab
  apply F.preimageIso
  refine Iso.trans (Y := (chartComplex Y deRham).X n ⋙ forgetZ) ?_
    (Functor.isoWhiskerRight (etaleFormsSheafIso Y n).symm (forgetZ))
  exact NatIso.ofComponents (fun V ↦ (forgetM).mapIso
    ((HomologicalComplex.eval _ _ n).mapIso (Ω.atAffine V.unop))) (fun {V W} f ↦ by
      have hw := Ω.natural W.unop V.unop f.unop n
      dsimp only at hw
      have hmap : ordinaryMap f.unop.left.unop.hom = deRhamMap ((chartRings Y).map f) :=
        ordinaryMap_eq ((chartRings Y).map f)
      rw [hmap] at hw
      exact congrArg (forgetM).map hw.symm)

private theorem forgetExact :
    let F := sheafCompose Jt forgetM
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let e := constantModuleSheafEquivalence.{0} Sh Jt
  let H := SheafOfModules.toSheaf.{0} (constantRingSheaf Sh Jt)
  let F := sheafCompose Jt forgetM
  have h : e.inverse ⋙ H ≅ F := Functor.isoWhiskerRight e.counitIso F
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits Jt (constantRingSheaf Sh Jt)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

private theorem injEquiv {B C : Type*} [Category* B] [Category* C] (e : B ≌ C) (X : B)
    (hX : Injective X) : Injective (e.functor.obj X) := e.symm.toAdjunction.map_injective X hX

private theorem forgetAcyclic (U : Z.Etale) (X : Sheaf Jt Mod) (hX : Injective X) :
    (sheafToPresheaf Jt Ab ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose Jt forgetM).obj X) := by
  let e := constantModuleSheafEquivalence.{0} Sh Jt
  let F := sheafCompose Jt forgetM
  have : Injective (e.inverse.obj X) := injEquiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{0}
      Jt (constantRingSheaf Sh Jt) (e.inverse.obj X) U q)
    (((sheafSections Jt Ab).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

private theorem ordinaryAcyclic (Y : smoothSchemes.FullSubcategory)
    (Ω : OrdinaryForms Y.obj) (n : ℕ) (U : Y.obj.AffineEtale) :
    (sheafToPresheaf Y.obj.smallEtaleTopology Mod ⋙
      (evaluation _ _).obj (op (siteObj U))).rightAcyclic (Ω.complex.X n) := by
  let T := sheafToPresheaf Y.obj.smallEtaleTopology Mod ⋙ (evaluation _ _).obj (op (siteObj U))
  let F := sheafCompose Y.obj.smallEtaleTopology forgetM
  let G := sheafToPresheaf Y.obj.smallEtaleTopology Ab ⋙ (evaluation _ _).obj (op (siteObj U))
  have := (forgetExact (Z := Y.obj)).1
  have := (forgetExact (Z := Y.obj)).2
  refine T.le_rightAcyclic (fun M ↦ G.rightAcyclic (F.obj M)) (fun M ↦
    ⟨Injective.under M, forgetAcyclic _ _ inferInstance, Injective.ι M, inferInstance⟩) ?_ _ ?_
  · intro s hs h₁ h₂
    obtain ⟨h₃, hmap⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (s.map F)
      (hs.map_of_exact F)).2.1 h₁ h₂
    exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful (forgetM) hmap⟩
  · refine G.rightAcyclic.prop_of_iso (ordinaryIso Y Ω n).symm ?_
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
    intro p hp
    exact (FormsSlice.isZero_forms_H' Y U n p hp).of_iso
      (FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology _ _ _ _)

end Forms

section Basis
open Masullo.ADII.Descent
attribute [local instance] IsGrothendieckAbelian.enoughInjectives
  Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {Z : Scheme.{0}}
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "A" => Sheaf Z.smallEtaleTopology Mod
local notation "F" => Equivalence.inverse (Scheme.AffineEtale.sheafEquiv Z Mod) ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology Z) Mod
local notation "G" => presheafToSheaf (Scheme.AffineEtale.topology Z) Mod ⋙
    Equivalence.functor (Scheme.AffineEtale.sheafEquiv Z Mod)
local notation "Fc" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "η" => algebraMap S Sh h

private local instance descentAddF : (F).Additive := ⟨by intros; rfl⟩
private local instance descentZeroF : (F).PreservesZeroMorphisms := ⟨by intros; rfl⟩
private local instance descentAddG : (G).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ (G) (inferInstanceAs (PreservesFiniteLimits (G)))

private theorem ordinaryLocal (hs : smoothSchemes Z) (Ω : OrdinaryForms Z) :
    onBasis (G) (Q.obj ((Fc).obj (Ω.complex.extend emb))) := by
  have adj : (G) ⊣ (F) := (sheafificationAdjunction _ _).comp
    (Scheme.AffineEtale.sheafEquiv Z Mod).toAdjunction
  obtain ⟨I, j, hq, hI, hge, hi⟩ := resolveNonnegative Ω.complex
  have := restrictAcyclic (F) Ω.complex
    (fun V n ↦ ordinaryAcyclic ⟨Z, hs⟩ Ω n V.unop) I j hi
  exact onBasisIso (G) (asIso (Q.map ((Fc).map j))) (localInjective (G) (F) adj I)

private theorem actionOnBasis {E : CochainComplex (A) ℤ} {t : E ⟶ E} (ht : IsHAction E t) :
    (Fc).map t = η • 𝟙 _ := by
  ext n V x
  exact ht n (siteObj V.unop) x

/-- The section module is derived complete and the map is the quotient by
multiplication by the regular parameter `h`. -/
private def regularReduction {M N : Mod} (p : M ⟶ N) : Prop :=
  Function.Injective (fun x : M ↦ η • x) ∧
    (∀ x, p x = 0 ↔ ∃ y, η • y = x) ∧
    Function.Surjective p ∧ IsDerivedCompleteAt M η

private theorem exactReduction {K L : CochainComplex (A) ℕ} (p : K ⟶ L)
    (hp : ∀ n (V : Z.AffineEtale), regularReduction ((p.f n).hom.app (op (siteObj V)))) :
    ∃ w : (η • 𝟙 K) ≫ p = 0,
      ((ShortComplex.mk (η • 𝟙 K) p w).map ((F).mapHomologicalComplex (.up ℕ))).ShortExact := by
  have w : (η • 𝟙 K) ≫ p = 0 := by
    ext n : 1
    apply (F).map_injective
    ext V x
    exact ((hp n V.unop).2.1 _).mpr ⟨x, rfl⟩
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_⟩
  apply shortExactDiagram
  intro V
  obtain ⟨hin, hex, hsur, _⟩ := hp n V.unop
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex)
    ((ModuleCat.mono_iff_injective _).mpr hin)
    ((ModuleCat.epi_iff_surjective _).mpr hsur)

private theorem extendAction {C : Type*} [Category* C] [Abelian C] [Linear Sh C]
    (K : CochainComplex C ℕ) :
    HomologicalComplex.extendMap (η • 𝟙 K) emb = η • 𝟙 (K.extend emb) := by
  ext i : 1
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [HomologicalComplex.extendMap_f _ _ hn]
    change _ ≫ (η • 𝟙 _) ≫ _ = η • 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  · exact (K.isZero_extend_X emb i (not_exists.mp hi)).eq_of_src _ _

open Pretriangulated in
private theorem localExtension {K L : CochainComplex (A) ℤ}
    {t : K ⟶ K} {p : K ⟶ L} {w : t ≫ p = 0}
    (hs : ((ShortComplex.mk t p w).map (Fc)).ShortExact) (ht : IsHAction K t)
    (hc : IsDerivedCompleteAt (Q.obj ((Fc).obj K)) η)
    (hl : onBasis (G) (Q.obj ((Fc).obj L))) :
    onBasis (G) (Q.obj ((Fc).obj K)) := by
  apply onBasisOfReduction (G) η (p := Q.map ((Fc).map p))
    (δ := DerivedCategory.triangleOfSESδ hs) _ hc hl
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, ← actionOnBasis ht]
  exact DerivedCategory.triangleOfSES_distinguished hs

/-- Combine the affine tests with the short exact sequence of complexes.
Its canonical cone map realizes the given augmentation. -/
private theorem descentResolution (hs : smoothSchemes Z) (Ω : OrdinaryForms Z)
    (K : Over Ω.complex)
    (hp : ∀ n (V : Z.AffineEtale), regularReduction ((K.hom.f n).hom.app (op (siteObj V)))) :
    ∃ (I : CochainComplex (A) ℤ) (j : K.left.extend emb ⟶ I), QuasiIso j ∧ I.IsKInjective ∧
      (∀ (E : CochainComplex (A) ℤ) (t : E ⟶ E),
        IsHAction E t → IsIso (Q.map t) → ∀ u : Q.obj E ⟶ Q.obj (K.left.extend emb), u = 0) ∧
      (∃ (t : K.left.extend emb ⟶ K.left.extend emb)
          (p : mappingCone t ⟶ Ω.complex.extend emb),
        IsHAction _ t ∧ QuasiIso p ∧
          mappingCone.inr t ≫ p = HomologicalComplex.extendMap K.hom emb) ∧
      ∀ V : Z.AffineEtale,
        let Γ := (sheafSections Z.smallEtaleTopology Mod).obj (op (siteObj V))
        QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map j) := by
  have adj : (G) ⊣ (F) := (sheafificationAdjunction _ _).comp
    (Scheme.AffineEtale.sheafEquiv Z Mod).toAdjunction
  obtain ⟨w, hw⟩ := exactReduction K.hom hp
  let s := ShortComplex.mk (η • 𝟙 K.left) K.hom w
  let s' := s.map ((emb).extendFunctor (A))
  have he : (s'.map (Fc)).ShortExact := extendExact s (F) hw
  have ht : IsHAction (K.left.extend emb) s'.f := by
    change IsHAction _ (HomologicalComplex.extendMap (η • 𝟙 K.left) emb)
    rw [extendAction]
    intro n V x
    rfl
  have hc : IsDerivedCompleteAt (Q.obj ((Fc).obj (K.left.extend emb))) η :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso (F) K.left emb)) η).mp
      (completeDiagramExt _ η fun n V ↦ (hp n V.unop).2.2.2)
  have hl := localExtension (t := s'.f) (p := s'.g) (w := s'.zero) he ht hc (ordinaryLocal hs Ω)
  obtain ⟨I, j, hq, hI, _, _⟩ := resolveNonnegative K.left
  refine ⟨I, j, hq, hI, ?_, ⟨s'.f, mappingCone.descShortComplex s', ht,
    mappingCone.quasiIso_descShortComplex (ShortExact.reflects_shortExact_of_faithful (Fc) he),
    mappingCone.inr_descShortComplex s'⟩, ?_⟩
  · intro E t ha hi
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ t).mp hi
    exact resolvedOrthogonal (G) (F) adj η j hl hc t (actionOnBasis ha)
  · intro V
    exact (HomologicalComplex.quasiIso_iff_evaluation _).mp
      (resolvedSections (G) (F) adj j hl) (op V)

end Basis
/-! ### The special fibre and its coordinates -/

section FibreSquares

private theorem baseIdeal_le (R : Type) [CommRing R] [Algebra S R] :
    (hIdeal S) ^ (0 + 1) ≤ (hIdeal R).comap (algebraMap S R) := by
  rw [zero_add, pow_one, hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    Ideal.mem_comap, Algebra.algebraMap_self, RingHom.id_apply]
  exact Ideal.subset_span rfl

/-- `R/hR` is the pushout of `R` and `S/(h)` over `S`. -/
private theorem fibrePushout (R : Type) [CommRing R] [Algebra S R] :
    IsPushout (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))))
      (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)))
      (CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R)
        (baseIdeal_le R))) := by
  have hw : CommRingCat.ofHom (algebraMap S R) ≫ CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)) =
      CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))) ≫
        CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R)
          (baseIdeal_le R)) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk]
  have hk : ∀ s : PushoutCocone (CommRingCat.ofHom (algebraMap S R))
      (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1)))),
      ∀ a ∈ hIdeal R, s.inl.hom a = 0 := by
    intro s
    have hle : hIdeal R ≤ RingHom.ker s.inl.hom := by
      rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      have h1 := congrArg (fun k ↦ k.hom h) s.condition
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
      rw [h1]
      have h0 : Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1)) h = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one, hIdeal, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact Ideal.subset_span rfl
      rw [h0, map_zero]
    exact fun a ha ↦ hle ha
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift (hIdeal R) s.inl.hom (hk s))) ?_ ?_ ?_⟩⟩
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.Quotient.lift_mk]
  · intro s
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    have h1 := congrArg (fun k ↦ k.hom x) s.condition
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
    exact h1
  · intro s m hm _
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    have h1 := congrArg (fun k ↦ k.hom x) hm
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    exact h1

private theorem factorSquare {C : Type*} [Category C] {A B D E X Y : C}
    {i : A ⟶ B} {u : A ⟶ X} {f : B ⟶ Y} {b : X ⟶ Y}
    {j : D ⟶ E} {v : D ⟶ X} {g : E ⟶ Y}
    (t : IsPullback j v g b) (s : IsPullback i u f b) (a : B ⟶ E) (ha : a ≫ g = f) :
    ∃ a₀ : A ⟶ D, IsPullback i a₀ a j := by
  subst f
  have hw : (i ≫ a) ≫ g = u ≫ b := (Category.assoc _ _ _).trans s.w
  let a₀ := t.lift (i ≫ a) u hw
  have h₁ : a₀ ≫ j = i ≫ a := t.lift_fst _ _ _
  have h₂ : a₀ ≫ v = u := t.lift_snd _ _ _
  exact ⟨a₀, IsPullback.of_bot (by rw [h₂]; exact s) h₁.symm t⟩

private theorem affineSquare (R : Type) [CommRing R] [Algebra S R] :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R))))
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal R) (algebraMap S R) (baseIdeal_le R))))
      (Spec.map (CommRingCat.ofHom (algebraMap S R))) (base 0) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (fibrePushout R)

end FibreSquares

section PolynomialFibre
open Masullo.ADII.Descent
local notation "space" d => (AffineChart.mk (CommAlgCat.of S P[d]) d (Graph.identityChart d))
local notation "Pz[" d "]" => MvPolynomial (Fin d) ℤ

/-- Specializing the base parameter to one identifies the closed fibre of
polynomial space with polynomial space over the integers. -/
private theorem polynomialFibre (d : ℕ) :
    ∃ ψ : Pz[d] →+* (P[d] ⧸ hIdeal P[d]), ψ.Etale ∧
      ∀ j, ψ (MvPolynomial.X j) = Ideal.Quotient.mk _ (MvPolynomial.X j) := by
  let π := Ideal.Quotient.mk (hIdeal P[d])
  let ψ : Pz[d] →ₐ[ℤ] (P[d] ⧸ hIdeal P[d]) := MvPolynomial.aeval (fun j ↦ π (MvPolynomial.X j))
  have hx (j : Fin d) : ψ (MvPolynomial.X j) = π (MvPolynomial.X j) := MvPolynomial.aeval_X _ _
  let ev : P[d] →+* Pz[d] := MvPolynomial.map (Polynomial.evalRingHom 1)
  have hker : hIdeal P[d] ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, h, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  let σ : (P[d] ⧸ hIdeal P[d]) →+* Pz[d] := Ideal.Quotient.lift _ ev fun _ hx ↦ hker hx
  have hσ (j : Fin d) : σ (π (MvPolynomial.X j)) = MvPolynomial.X j := MvPolynomial.map_X _ _
  refine ⟨ψ.toRingHom, RingHom.Etale.of_bijective ?_, hx⟩
  have h₁ : σ.comp ψ.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (RingHom.ext_int
        (σ.comp ψ.toRingHom |>.comp MvPolynomial.C) MvPolynomial.C) z
    · intro j
      exact (congrArg σ (hx j)).trans (hσ j)
  have h₂ : ψ.toRingHom.comp ev = π := by
    apply MvPolynomial.ringHom_ext
    · suffices (ψ.toRingHom.comp ev).comp MvPolynomial.C = π.comp MvPolynomial.C from
        DFunLike.congr_fun this
      apply Polynomial.ringHom_ext
      · intro z
        exact DFunLike.congr_fun (RingHom.ext_int
          (((ψ.toRingHom.comp ev).comp MvPolynomial.C).comp Polynomial.C)
          ((π.comp MvPolynomial.C).comp Polynomial.C)) z
      · have hq : π (MvPolynomial.C Polynomial.X) = 1 := by
          apply sub_eq_zero.mp
          rw [← map_one π, ← map_sub, ← map_one (MvPolynomial.C : S →+* P[d]), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        change ψ (MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ)) (MvPolynomial.C Polynomial.X)) = _
        rw [MvPolynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, map_one]
        exact hq.symm
    · intro j
      exact (congrArg ψ (MvPolynomial.map_X _ _)).trans (hx j)
  constructor
  · exact Function.LeftInverse.injective (g := σ) (DFunLike.congr_fun h₁)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨ev x, DFunLike.congr_fun h₂ x⟩

private theorem smoothFibre {d : ℕ} (B : (fibre (space d)).Etale) : smoothSchemes B.left := by
  obtain ⟨ψ, hψ, _⟩ := polynomialFibre d
  let p := Spec.map (CommRingCat.ofHom ψ)
  let q := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Pz[d])))
  have : Etale p := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hψ
  have : Smooth q := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have hb : Etale B.hom := B.prop
  change Smooth (specZIsTerminal.from B.left)
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from B.left) (B.hom ≫ p ≫ q)]
  exact MorphismProperty.comp_mem @Smooth B.hom (p ≫ q) inferInstance
    (MorphismProperty.comp_mem @Smooth p q inferInstance inferInstance)

private theorem coordinateBasis {d : ℕ} {R : Type} [CommRing R] (φ : Pz[d] →+* R)
    (hφ : φ.Etale) :
    ∃ b : Module.Basis (Fin d) R (KaehlerDifferential ℤ R),
      ∀ j, b j = KaehlerDifferential.D ℤ R (φ (MvPolynomial.X j)) := by
  let : Algebra (Pz[d]) R := φ.toAlgebra
  let : Algebra.Etale (Pz[d]) R := hφ.toAlgebra
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ (Pz[d]) R
  let b := ((KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)).baseChange R).map e
  refine ⟨b, fun j ↦ e.symm.injective ?_⟩
  simp only [b, Module.Basis.map_apply, e.symm_apply_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, e]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
    ℤ (Pz[d]) R (MvPolynomial.X j)).symm

end PolynomialFibre

private local instance descentTupleFintype (d r : ℕ) : Fintype (Fin r ↪o Fin d) :=
  letI := Finite.of_injective (fun J : Fin r ↪o Fin d ↦ (J : Fin r → Fin d))
    (fun _ _ h ↦ RelEmbedding.ext (congrFun h))
  Fintype.ofFinite _

section Coefficients
open DerivedCompleteRecurrence
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "η" => algebraMap S Sh h

private theorem complete_pi_of {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)] (hm : ∀ i, IsAdicComplete Ih (M i)) : IsAdicComplete Ih (∀ i, M i) := by
  let := Fintype.ofFinite ι
  let E := AdicCompletion.piEquivOfFintype Ih M
  have he (x : ∀ i, M i) (i : ι) : E (AdicCompletion.of Ih (∀ i, M i) x) i =
      AdicCompletion.of Ih (M i) (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of Ih (LinearMap.proj i : (∀ i, M i) →ₗ[S] M i) x
  apply (AdicCompletion.of_bijective_iff (I := Ih) (M := ∀ i, M i)).1
  constructor
  · intro x y hxy
    funext i
    apply ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦
      ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).2 (E y i)
    exact ⟨x, E.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private theorem complete_hIdeal (A : Type) [CommRing A] [Algebra S A] (M : Type) [AddCommGroup M]
    [Module A M] [Module S M] [IsScalarTower S A M] (hM : IsAdicComplete (hIdeal A) M) :
    IsAdicComplete Ih M := by
  have hI : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).1 (hI ▸ hM)

private theorem recurrence_complete (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (hc : IsAdicComplete (Ideal.span {r}) M) :
    Function.Bijective (recurrence (M := M) r) := by
  let I : Ideal R := Ideal.span {r}
  have hD := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective R I M).1 hc
  exact (isDerivedCompleteModule_iff_forall_bijective_recurrence I (ModuleCat.of R M)).mp hD r
    (Ideal.subset_span rfl)

private theorem completeHat (M : Type) [AddCommGroup M] [Module S M] :
    IsDerivedCompleteAt (ModuleCat.of Sh (AdicCompletion Ih M)) η := by
  apply (isIso_oneSubSmulShift_moduleCat_iff _ _).mpr
  apply recurrence_complete Sh (AdicCompletion Ih M)
  have hc := (IsAdicComplete.map_algebraMap_iff («S» := Sh) Ih (AdicCompletion Ih M)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton h))
  have he : Ideal.map (algebraMap S Sh) Ih = Ideal.span {η} := by
    rw [Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  rw [he] at hc
  exact hc

private theorem sumSingles {ι A : Type} [Fintype ι] [AddCommGroup A] (x : ι → A) :
    x = ∑ i, (fun j ↦ if j = i then x i else 0) := by
  ext j
  simp only [Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A marked augmentation is coordinatewise reduction. Expand a tuple into
single components, then use the exterior basis to read the kernel and image. -/
private theorem coefficientReduction {ι A R D : Type} [Fintype ι] [CommRing A] [Algebra S A]
    [CommRing R] [AddCommGroup D] [Module R D] {M N : Mod}
    (p : M ⟶ N) (e : ModuleCat.of Sh (AdicCompletion Ih (ι → A)) ≅ M)
    (g : N ≃+ D) (b : Module.Basis ι R D) (red : A →+* R)
    (hc : IsAdicComplete (hIdeal A) A) (hr : IsSMulRegular A (algebraMap S A h))
    (hs : Function.Surjective red) (hk : ∀ x, red x = 0 ↔ ∃ y, h • y = x)
    (hp : ∀ i a, g (p (e.hom (AdicCompletion.of Ih (ι → A)
      (fun j ↦ if j = i then a else 0)))) = red a • b i) :
    regularReduction p := by
  have : IsAdicComplete Ih (ι → A) :=
    complete_pi_of (fun _ : ι ↦ A) (fun _ ↦ complete_hIdeal A A hc)
  let f := (AdicCompletion.of Ih (ι → A)).toAddMonoidHom
  let l : (ι → A) ≃+ M := (AddEquiv.ofBijective f (AdicCompletion.of_bijective Ih _)).trans
    e.toLinearEquiv.toAddEquiv
  have hl (x : ι → A) : l (h • x) = η • l x := by
    change e.hom (AdicCompletion.of Ih _ (h • x)) = η • e.hom (AdicCompletion.of Ih _ x)
    rw [← map_smul, IsScalarTower.algebraMap_smul Sh, map_smul]
  have he (x : ι → A) : g (p (l x)) = b.equivFun.symm (red ∘ x) := by
    rw [Module.Basis.equivFun_symm_apply]
    conv_lhs => rw [sumSingles x, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hp i (x i)
  refine ⟨?_, ?_, ?_, (isDerivedCompleteAt_iff_of_iso e η).mp (completeHat _)⟩
  · intro x y hxy
    obtain ⟨u, rfl⟩ := l.surjective x
    obtain ⟨v, rfl⟩ := l.surjective y
    have huv : h • u = h • v := l.injective ((hl u).trans (hxy.trans (hl v).symm))
    apply congrArg l
    funext i
    apply hr
    dsimp only
    rw [IsScalarTower.algebraMap_smul A, IsScalarTower.algebraMap_smul A]
    exact congrFun huv i
  · intro x
    obtain ⟨u, rfl⟩ := l.surjective x
    rw [← g.map_eq_zero_iff, he, map_eq_zero_iff _ b.equivFun.symm.injective]
    constructor
    · intro hu
      choose v hv using fun i ↦ (hk (u i)).mp (congrFun hu i)
      exact ⟨l v, (hl v).symm.trans (congrArg l (funext hv))⟩
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := l.surjective y
      exact funext fun i ↦ (hk _).mpr ⟨v i, congrFun (l.injective ((hl v).trans hy)) i⟩
  · intro y
    choose x hx using fun i ↦ hs (b.equivFun (g y) i)
    exact ⟨l x, g.injective ((he x).trans
      (by rw [show red ∘ x = b.equivFun (g y) from funext hx, LinearEquiv.symm_apply_apply]))⟩

private theorem residueProperties {X : AffineChart} (V : (fibre X).AffineEtale)
    (T : FormalLift X (siteObj V)) :
    Function.Surjective (T.residue V) ∧
      ∀ x, T.residue V x = 0 ↔ ∃ y, h • y = x := by
  let e : CommRingCat.of (T.A ⧸ hIdeal T.A) ⟶ V.left.unop := Spec.preimage T.mark.hom
  have : IsIso e := by
    have he : Spec.map e = T.mark.hom := Spec.map_preimage _
    let f : V.left.unop ⟶ CommRingCat.of (T.A ⧸ hIdeal T.A) := Spec.preimage T.mark.inv
    have hf : Spec.map f = T.mark.inv := Spec.map_preimage _
    refine ⟨f, Spec.map_injective ?_, Spec.map_injective ?_⟩ <;>
      rw [Spec.map_comp, he, hf, Spec.map_id]
    · exact T.mark.inv_hom_id
    · exact T.mark.hom_inv_id
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e
  refine ⟨he.surjective.comp (Ideal.Quotient.mk_surjective (I := hIdeal T.A)), fun x ↦ ?_⟩
  change e.hom (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ he.injective, Ideal.Quotient.eq_zero_iff_mem, hIdeal,
    Ideal.mem_span_singleton]
  exact exists_congr fun y ↦ by rw [eq_comm, Algebra.smul_def]

end Coefficients

section SpecialFibre
local notation "space" d => (AffineChart.mk (CommAlgCat.of S P[d]) d (Graph.identityChart d))
variable {d : ℕ} (B : (fibre (space d)).Etale)

/-- The reduced parameters give coordinates on each affine étale object. -/
private theorem markedBasis (V : B.left.AffineEtale) (T : FormalLift (space d) (affineOverChart B V)) :
    ∃ b : Module.Basis (Fin d) V.left.unop (KaehlerDifferential ℤ V.left.unop),
      ∀ j, b j = KaehlerDifferential.D ℤ V.left.unop
        (T.markedReduction (B := B) V (T.fromRing (MvPolynomial.X j))) := by
  obtain ⟨ψ, hψ, hx⟩ := polynomialFibre d
  let f : CommRingCat.of (P[d] ⧸ hIdeal P[d]) ⟶ V.left.unop :=
    Spec.preimage (affineOverChart B V).hom
  have hf : Spec.map f = (affineOverChart B V).hom := Spec.map_preimage _
  have hφ : f.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (hf.symm ▸ (show Etale (affineOverChart B V).hom from (affineOverChart B V).prop))
  obtain ⟨b, hb⟩ := coordinateBasis (f.hom.comp ψ)
    (RingHom.Etale.stableUnderComposition _ _ hψ hφ)
  refine ⟨b, fun j ↦ ?_⟩
  rw [hb, RingHom.comp_apply, hx, rel345_26_markedReduction_fromRing T f hf]

private theorem regularAtAffine {Ω : OrdinaryForms B.left} {K : Over Ω.complex}
    {affine : AffineComparisonsOver B K} (hr : ReducesToFormsOver B K affine)
    (n : ℕ) (V : B.left.AffineEtale) :
    regularReduction ((K.hom.f n).hom.app (op (siteObj V))) := by
  let W := (affineCompose B.hom B.prop).obj V
  obtain ⟨T⟩ := exists_formalLift (space d) W
  obtain ⟨b, hb⟩ := markedBasis B V T
  let w := (b.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have hw (J : Fin n ↪o Fin d) : w J = exteriorPower.ιMulti V.left.unop n (b ∘ J) := by
    unfold w
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
    change exteriorPower.ιMulti V.left.unop n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv J)) = _
    rw [Equiv.symm_apply_apply]
  let e := (HomologicalComplex.eval _ _ n).mapIso (affine V T)
  let g := (HomologicalComplex.eval _ _ n).mapIso (Ω.atAffine V)
  obtain ⟨hs, hk⟩ := residueProperties W T
  refine coefficientReduction (D := ⋀[V.left.unop]^n (KaehlerDifferential ℤ V.left.unop))
    _ e g.toLinearEquiv.toAddEquiv w (T.markedReduction (B := B) V)
    T.complete T.regular hs hk ?_
  intro J a
  rw [hw]
  have hred := hr V T n J a
  simp only [Graph.identityChart_map, AlgHom.coe_id, id_eq] at hred
  simp only [Function.comp_def, hb]
  exact hred

end SpecialFibre

/-! ### Compatibility with charts already lifted over the base

Compare a lift over the polynomial frame and a lift over the given chart
using the restriction law on the identity affine object. The two lifts
have the same marked reduction. Completeness upgrades the coefficient
comparison to an isomorphism on the whole completion. -/

section CompleteLifts
open DerivedCompleteRecurrence

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra S A] [Algebra S B]

/-- A subset in which one can divide indefinitely by h vanishes in a complete module. -/
private theorem infiniteDivision {M : Type} [AddCommGroup M] [Module S M]
    (hc : IsAdicComplete Ih M) (P : M → Prop)
    (hs : ∀ x, P x → ∃ y, P y ∧ h • y = x) (x : M) (hx : P x) : x = 0 := by
  have ht (z : Subtype P) : ∃ y : Subtype P, h • y.val = z.val := by
    obtain ⟨y, hy, he⟩ := hs z z.property
    exact ⟨⟨y, hy⟩, he⟩
  choose f hf using ht
  let a : ℕ → M := fun n ↦ (f^[n] ⟨x, hx⟩).val
  have hz : recurrence h a = 0 := by
    funext n
    rw [recurrence_apply, Pi.zero_apply, sub_eq_zero]
    exact (by unfold a; rw [Function.iterate_succ_apply', hf])
  have h0 := (recurrence_complete S M h hc).injective (hz.trans (map_zero _).symm)
  exact congrFun h0 0

/-- A map of complete rings inducing the identity in common residue coordinates is invertible
if h is regular in the target. -/
private theorem liftBijective (φ : A →ₐ[S] B) (p : A →+* R) (q : B →+* R)
    (hc : IsAdicComplete (hIdeal A) A) (hc' : IsAdicComplete (hIdeal B) B)
    (hr : IsSMulRegular B (algebraMap S B h))
    (hp : Function.Surjective p) (hk : ∀ x, p x = 0 ↔ ∃ y, h • y = x)
    (hk' : ∀ x, q x = 0 ↔ ∃ y, h • y = x) (he : ∀ x, q (φ x) = p x) :
    Function.Bijective φ := by
  have ha := complete_hIdeal A A hc
  have hb := complete_hIdeal B B hc'
  constructor
  · apply (injective_iff_map_eq_zero φ).mpr
    apply infiniteDivision ha (fun x ↦ φ x = 0)
    intro x hx
    obtain ⟨y, rfl⟩ := (hk x).mp (by rw [← he, hx, map_zero])
    refine ⟨y, hr ?_, rfl⟩
    dsimp only
    rw [smul_zero, IsScalarTower.algebraMap_smul B, ← map_smul]
    exact hx
  · intro x
    have hs (b : B) : ∃ a : A, ∃ c : B, b - h • c = φ a := by
      obtain ⟨a, ha'⟩ := hp (q b)
      obtain ⟨c, hc⟩ := (hk' (b - φ a)).mp (by rw [map_sub, he, ha', sub_self])
      exact ⟨a, c, by rw [hc, sub_sub_cancel]⟩
    choose f g hg using hs
    let a : ℕ → B := fun n ↦ g^[n] x
    obtain ⟨u, hu⟩ := (recurrence_complete S A h ha).surjective (f ∘ a)
    have heq : (fun n ↦ φ (u n)) = a := by
      apply (recurrence_complete S B h hb).injective
      funext n
      refine (recurrence_map_apply h φ.toLinearMap u n).trans ?_
      rw [hu, recurrence_apply]
      exact (hg (a n)).symm.trans (by unfold a; rw [Function.iterate_succ_apply'])
    exact ⟨u 0, congrFun heq 0⟩

local notation "C[" R "]" => AdicCompletion (hIdeal R) R

private theorem completionResidue (A : Type) [CommRing A] [Algebra S A] :
    IsAdicComplete (hIdeal C[A]) C[A] ∧
      ∀ x, AdicCompletion.evalOneₐ (hIdeal A) x = 0 ↔ ∃ y, h • y = x := by
  have hi : (hIdeal A).map (algebraMap A C[A]) = hIdeal C[A] := by
    rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have hfg : (hIdeal A).FG := Submodule.fg_span_singleton _
  refine ⟨by rw [← hi, IsAdicComplete.map_algebraMap_iff]; exact AdicCompletion.isAdicComplete hfg,
    fun x ↦ ?_⟩
  change (AdicCompletion.evalOneₐ (hIdeal A)).toRingHom x = 0 ↔ _
  rw [← RingHom.mem_ker, AdicCompletion.ker_evalOneₐ_eq_map _ hfg, hi]
  change x ∈ Ideal.span {algebraMap S C[A] h} ↔ _
  rw [Ideal.mem_span_singleton]
  exact exists_congr fun y ↦ by rw [eq_comm, Algebra.smul_def]

private theorem approximate (x : C[A]) : ∃ a : A, ∃ y, h • y = x - algebraMap A C[A] a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (hIdeal A) x)
  refine ⟨a, ((completionResidue A).2 _).mp ?_⟩
  rw [map_sub, AlgHom.commutes]
  exact sub_eq_zero.mpr ha.symm

private theorem completionIso (φ : A →ₐ[S] B) (q : B →+* (A ⧸ hIdeal A))
    (hc : IsAdicComplete (hIdeal B) B) (hr : IsSMulRegular B (algebraMap S B h))
    (hk : ∀ x, q x = 0 ↔ ∃ y, h • y = x)
    (he : ∀ x, q (φ x) = Ideal.Quotient.mk _ x) :
    ∃ e : C[A] ≃ₐ[S] B, ∀ x, e (algebraMap A C[A] x) = φ x := by
  have hi : hIdeal A ≤ Ideal.comap φ (hIdeal B) := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      AlgHom.commutes]
    exact Ideal.subset_span rfl
  let g := AdicCompletion.mapₐ φ hi
  let E := AdicCompletion.ofAlgEquiv (hIdeal B)
  let f := (E.symm.restrictScalars S).toAlgHom.comp g
  have hf (x : A) : f (algebraMap A C[A] x) = φ x := by
    change E.symm ((AdicCompletion.mapₐ φ hi) (AdicCompletion.of _ _ x)) = _
    rw [AdicCompletion.mapₐ_of]
    exact E.symm_apply_apply _
  let p := AdicCompletion.evalOneₐ (hIdeal A)
  suffices Function.Bijective f from ⟨AlgEquiv.ofBijective f this, hf⟩
  refine liftBijective f p.toRingHom q (completionResidue A).1 hc hr
    (AdicCompletion.evalOneₐ_surjective _) (completionResidue A).2 hk ?_
  intro x
  obtain ⟨a, y, hy⟩ := approximate x
  have h₁ : p (x - algebraMap A C[A] a) = 0 := ((completionResidue A).2 _).mpr ⟨y, hy⟩
  have h₂ : q (f (x - algebraMap A C[A] a)) = 0 :=
    (hk _).mpr ⟨f y, by rw [← map_smul, hy]⟩
  rw [map_sub, AlgHom.commutes] at h₁
  rw [map_sub, hf, map_sub, he] at h₂
  exact (sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁).symm

/-- Equality on the coefficient generators extends to arbitrary completed tuples. -/
private theorem extendCoefficients {ι : Type} [Fintype ι] {M : ModuleCat.{0} Sh}
    (e : C[A] ≃ₐ[S] B)
    (f : ModuleCat.of Sh (AdicCompletion Ih (ι → C[A])) ⟶ M)
    (g : ModuleCat.of Sh (AdicCompletion Ih (ι → B)) ≅ M)
    (he : ∀ (i : ι) (a : A),
      f (AdicCompletion.of Ih (ι → C[A]) (fun j ↦ if j = i then algebraMap A C[A] a else 0)) =
        g.hom (AdicCompletion.of Ih (ι → B) (fun j ↦ if j = i then e (algebraMap A C[A] a) else 0))) :
    ∀ x : ι → C[A], f (AdicCompletion.of Ih _ x) =
      g.hom (AdicCompletion.of Ih (ι → B) (fun i ↦ e (x i))) := by
  let L : (ι → C[A]) →ₗ[S] (ι → B) := LinearMap.pi fun i ↦
    e.toAlgHom.toLinearMap.comp (LinearMap.proj i)
  let F := (f ≫ g.inv).hom.restrictScalars S
  let diff : (ι → C[A]) →ₗ[S] AdicCompletion Ih (ι → B) :=
    F.comp (AdicCompletion.of Ih _) - (AdicCompletion.of Ih _).comp L
  have hz (a : ι → A) : diff (fun i ↦ algebraMap A C[A] (a i)) = 0 := by
    rw [sumSingles (fun i ↦ algebraMap A C[A] (a i)), map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply sub_eq_zero.mpr
    change g.inv (f (AdicCompletion.of Ih (ι → C[A])
      (fun j ↦ if j = i then algebraMap A C[A] (a i) else 0))) =
      AdicCompletion.of Ih (ι → B) (fun j ↦ e (if j = i then algebraMap A C[A] (a i) else 0))
    rw [he, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
    congr 1
    funext j
    split <;> simp only [map_zero]
  have hzero (x : ι → C[A]) : diff x = 0 := by
    refine infiniteDivision (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton h))
      (fun y ↦ y ∈ Set.range diff) ?_ (diff x) (Set.mem_range_self _)
    rintro _ ⟨u, rfl⟩
    choose a v hv using fun i ↦ approximate (u i)
    refine ⟨diff v, Set.mem_range_self _, ?_⟩
    have hv' : h • v = u - (fun i ↦ algebraMap A C[A] (a i)) := funext hv
    rw [← map_smul, hv', map_sub, hz, sub_zero]
  intro x
  apply g.toLinearEquiv.symm.injective
  exact (sub_eq_zero.mp (hzero x)).trans (g.toLinearEquiv.symm_apply_apply _).symm

end CompleteLifts

section LiftedCharts
local notation "C[" R "]" => AdicCompletion (hIdeal R) R
private def whole (X : AffineChart) := (@Scheme.AffineEtale.mk (fibre X)
    (CommRingCat.of ((AffineChart.ring X) ⧸ hIdeal (AffineChart.ring X))) (𝟙 (fibre X)) ((Scheme.Etale.mk (𝟙 (fibre X))).prop))
local notation "space" d => (AffineChart.mk (CommAlgCat.of S P[d]) d (Graph.identityChart d))

private theorem residueWhole (X : AffineChart) (D : FormalLift X (siteObj (whole X))) (b : X.ring) :
    D.residue (whole X) (D.fromRing b) = Ideal.Quotient.mk (hIdeal X.ring) b := by
  have he : Spec.preimage (whole X).hom = 𝟙 (CommRingCat.of (X.ring ⧸ hIdeal X.ring)) :=
    Spec.map_injective ((Spec.map_preimage _).trans (Spec.map_id _).symm)
  rw [residueBase, he]
  rfl

private theorem globalCoefficients {X : AffineChart} {Ω : OrdinaryForms (fibre X)}
    (M : NaturalChart X Ω) (D : FormalLift X (siteObj (whole X))) :
    ∃ e : C[X.ring] ≃ₐ[S] D.A,
      (∀ x, e (algebraMap X.ring _ x) = D.fromRing x) ∧
      ∀ r (x : X.chart.complex.X r), M.atGlobal.hom.f r (AdicCompletion.of Ih _ x) =
        (M.affine (whole X) D).hom.f r (AdicCompletion.of Ih (D.complex.X r) (fun J ↦ e (x J))) := by
  obtain ⟨e, he⟩ := completionIso D.fromRing (D.residue (whole X)) D.complete D.regular
    (residueProperties (whole X) D).2 (residueWhole X D)
  refine ⟨e, he, ?_⟩
  intro r
  refine extendCoefficients (ι := Fin r ↪o Fin X.dim) e (M.atGlobal.hom.f r)
    ((HomologicalComplex.eval _ _ r).mapIso (M.affine (whole X) D)) ?_
  intro J b
  rw [he]
  have hm := M.restricts (whole X) D (𝟙 _) r J b
  have hmap : (M.object.left.X r).obj.map (𝟙 (siteObj (whole X))).op = 𝟙 _ :=
    (M.object.left.X r).obj.map_id (op (siteObj (whole X)))
  erw [hmap] at hm
  exact hm

variable {d : ℕ} {Ω : OrdinaryForms (fibre (space d))}
    (L : NaturalChart (space d) Ω) {R : CommAlgCat.{0} S} (c : Chart S R d)
local notation "Xc" => (AffineChart.mk R d c)

private def comparesAt (a : fibre Xc ⟶ fibre (space d)) (ha : Etale a) : Prop :=
  let W := @Scheme.AffineEtale.mk _ (.of (R ⧸ hIdeal R)) a ha
  ∃ (T : FormalLift (space d) (siteObj W)) (e : C[R] ≃ₐ[S] T.A)
    (k : (hat).obj c.complex ≅ (eval (siteObj W)).obj L.object.left),
    (∀ x, e (algebraMap R _ (c.map x)) = T.fromRing x) ∧
    (∀ b : R, T.residue W (e (algebraMap R _ b)) = Ideal.Quotient.mk (hIdeal R) b) ∧
    ∀ r (x : c.complex.X r), k.hom.f r (AdicCompletion.of Ih _ x) =
      (L.affine W T).hom.f r (AdicCompletion.of Ih (T.complex.X r) (fun J ↦ e (x J)))

/-- Transport the global chart comparison along the restriction isomorphism
and identify the coefficient map using both markings. -/
private theorem comparisonExists : ∃ (a : fibre Xc ⟶ fibre (space d)) (ha : Etale a),
    comparesAt L c a ha := by
  have hi : Inherited (space d) Xc c.map := by
    refine ⟨c.etale, rfl, fun i ↦ ?_⟩
    simp only [Graph.identityChart_map, AlgHom.coe_id, id_eq, Fin.cast_refl]
  let a := fibreMap (X := space d) (Y := Xc) c.map
  have ha : Etale a := etale_fibreMap (X := space d) (Y := Xc) c.map hi
  obtain ⟨Ω', e, he⟩ := exists_formsRestriction a ha Ω
  obtain ⟨M⟩ := naturalChart_nonempty Xc Ω'
  obtain ⟨u, hu, _⟩ := existsUnique_chartRestriction (R := CommAlgCat.of S P[d]) (R' := R)
    c.map (Graph.identityChart d) c (Graph.identityChart d) c hi hi Ω Ω' e he L M
  let W := whole Xc
  let V := (affineCompose a ha).obj W
  obtain ⟨T⟩ := exists_formalLift (space d) V
  obtain ⟨D⟩ := exists_formalLift Xc W
  obtain ⟨ρ, hρ, hred, hcoef⟩ := hu W T D
  obtain ⟨α, hα, hm⟩ := globalCoefficients M D
  have hbij := liftBijective ρ (T.residue V) (D.residue W) T.complete D.complete D.regular
    (residueProperties V T).1 (residueProperties V T).2 (residueProperties W D).2 hred
  let β := AlgEquiv.ofBijective ρ hbij
  let γ := α.trans β.symm
  have hγ (x : C[R]) : ρ (γ x) = α x := β.apply_symm_apply _
  let l := (eval (siteObj W)).mapIso ((Over.forget _).mapIso u)
  let k := M.atGlobal ≪≫ l.symm
  refine ⟨V.hom, V.prop, T, γ, k, ?_, ?_, ?_⟩
  · intro x
    exact hbij.1 ((hγ _).trans ((hα _).trans (hρ x).symm))
  · intro b
    exact (hred _).symm.trans ((congrArg (D.residue W) ((hγ _).trans (hα b))).trans
      (residueWhole Xc D b))
  · intro r x
    apply ((HomologicalComplex.eval _ _ r).mapIso l).toLinearEquiv.injective
    refine Eq.trans ?_ (hcoef r (fun J ↦ γ (x J))).symm
    have hxx : (fun J ↦ ρ (γ (x J))) = fun J ↦ α (x J) := funext fun J ↦ hγ (x J)
    rw [hxx, ← hm]
    exact ((HomologicalComplex.eval _ _ r).mapIso l).toLinearEquiv.apply_symm_apply _

/-- The marking determines the arrow of special fibres. This identifies the restriction
comparison with the one on the given geometric pullback. -/
private theorem comparisonOn (a : fibre Xc ⟶ fibre (space d)) (ha : Etale a)
    (hw : a ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P[d]))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R))) ≫
        Spec.map (CommRingCat.ofHom c.map.toRingHom)) : comparesAt L c a ha := by
  obtain ⟨b, hb, hc⟩ := comparisonExists L c
  suffices b = a by subst a; exact hc
  obtain ⟨T, e, _, he, hr, _⟩ := hc
  let W := @Scheme.AffineEtale.mk _ (.of (R ⧸ hIdeal R)) b hb
  let f : CommRingCat.of (P[d] ⧸ hIdeal P[d]) ⟶ CommRingCat.of (R ⧸ hIdeal R) := Spec.preimage a
  have hf : Spec.map f = a := Spec.map_preimage _
  have hcomp : CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P[d])) ≫ f =
      CommRingCat.ofHom c.map.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)) :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, hf]; exact hw)
  have hbf : Spec.preimage W.hom = f := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    exact (residueBase W T x).symm.trans
      (((congrArg (T.residue W) (he x).symm).trans (hr (c.map x))).trans
        (congrArg (fun m ↦ m.hom x) hcomp.symm))
  exact (Spec.map_preimage W.hom).symm.trans ((congrArg Spec.map hbf).trans hf)

end LiftedCharts

end DescentProof

/-- Paper: Complete Proposition A.3.5.3, p. 498. Descent on a possibly nonaffine chart open.
The map from the cone of h realizes the specified de Rham augmentation. On affine
étale objects the resolution computes derived sections through the marked cochain
comparisons. For a neighborhood already lifted over S, its chart comparison
agrees with the formal-lift comparison after applying the marked coefficient
identification in every exterior component. -/
theorem open_descent {U : Scheme.{0}} (d : ℕ) (g : U ⟶ Spec (CommRingCat.of P[d])) (_hg : Etale g) :
    let space : AffineChart := ⟨CommAlgCat.of S P[d],d,Graph.identityChart d⟩
    let f := g ≫ Spec.map (CommRingCat.ofHom (algebraMap S P[d]))
    let Z := thickening f 0
    let iU := pullback.fst f (base 0)
    let iP := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal P[d])))
    let emb := ComplexShape.embeddingUpNat
    let Q := DerivedCategory.Q (C := Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh))
    ∃ (g₀ : Z ⟶ fibre space) (hg₀ : Etale g₀),
      let B := @Scheme.Etale.mk _ _ g₀ hg₀
      ∃ (Ω : OrdinaryForms Z) (K : Over Ω.complex) (affine : AffineComparisonsOver B K)
        (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
        (j : K.left.extend emb ⟶ I),
        IsPullback iU g₀ g iP ∧ QuasiIso j ∧ I.IsKInjective ∧
        AgreesOnRestrictionsOver B K affine ∧ ReducesToFormsOver B K affine ∧
        (∀ (E : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) (t : E ⟶ E),
          IsHAction E t → IsIso (Q.map t) → ∀ u : Q.obj E ⟶ Q.obj (K.left.extend emb), u = 0) ∧
        (∃ (t : K.left.extend emb ⟶ K.left.extend emb)
            (p : mappingCone t ⟶ Ω.complex.extend emb),
          IsHAction _ t ∧ QuasiIso p ∧
            mappingCone.inr t ≫ p = HomologicalComplex.extendMap K.hom emb) ∧
        (∀ V : Z.AffineEtale,
          let Γ := (sheafSections Z.smallEtaleTopology (ModuleCat.{0} Sh)).obj (Opposite.op (siteObj V))
          Nonempty (FormalLift space (affineOverChart B V)) ∧ QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map j)) ∧
        ∀ (R : CommAlgCat.{0} S) (c : Chart S R d) (a : Spec (CommRingCat.of R) ⟶ U),
          Etale a → a ≫ g = Spec.map (CommRingCat.ofHom c.map.toRingHom) →
          let X : AffineChart := ⟨R,d,c⟩
          let iX := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal R)))
          ∃ (a₀ : fibre X ⟶ Z) (ha₀ : Etale a₀), IsPullback iX a₀ a iU ∧
            let V := @Scheme.AffineEtale.mk _ (CommRingCat.of (R ⧸ hIdeal R)) a₀ ha₀
            ∃ (T : FormalLift space (affineOverChart B V))
              (e : AdicCompletion (hIdeal R) R ≃ₐ[S] T.A)
              (k : (hat).obj c.complex ≅ (eval (siteObj V)).obj K.left),
              (∀ x, e (algebraMap R _ (c.map x)) = T.fromRing x) ∧
              (∀ b : R, FormalLift.markedReduction (B := B) V T (e (algebraMap R _ b)) =
                Ideal.Quotient.mk (hIdeal R) b) ∧
              ∀ r (x : c.complex.X r), k.hom.f r (AdicCompletion.of Ih _ x) =
                (affine V T).hom.f r (AdicCompletion.of Ih (T.complex.X r) (fun J ↦ e (x J))) := by
  intro space f Z iU iP emb Q
  obtain ⟨g₀, hpb⟩ := factorSquare (affineSquare P[d]) (IsPullback.of_hasPullback f (base 0)) g rfl
  have hg₀ : Etale g₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale) hpb _hg
  refine ⟨g₀, hg₀, ?_⟩
  intro B
  obtain ⟨Ω⟩ := ordinaryForms_nonempty (fibre space)
  obtain ⟨L⟩ := naturalChart_nonempty space Ω
  let Ω' := rel345_26_restrictOrdinary B Ω
  let K : Over Ω'.complex := Over.mk ((restrictComplex B.hom B.prop).map L.object.hom)
  obtain ⟨affine, hrestr, hred⟩ := rel345_26_restrictNatural B L
  obtain ⟨I, j, hj, hI, ho, hcone, hΓ⟩ := descentResolution (smoothFibre B) Ω' K
    (regularAtAffine B hred)
  refine ⟨Ω', K, affine, I, j, hpb, hj, hI, hrestr, hred, ho, hcone, ?_, ?_⟩
  · intro V
    exact ⟨exists_formalLift space ((affineCompose B.hom B.prop).obj V), hΓ V⟩
  · intro R c a ha hw X iX
    have haf : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
      unfold f
      rw [← Category.assoc, hw, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun m : S →+* R ↦ Spec.map (CommRingCat.ofHom m))
        (RingHom.ext c.map.commutes)
    obtain ⟨a₀, hpa⟩ := factorSquare (IsPullback.of_hasPullback f (base 0)) (affineSquare R) a haf
    have ha₀ : Etale a₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @Etale) hpa ha
    refine ⟨a₀, ha₀, hpa, ?_⟩
    intro V
    let W := (affineCompose B.hom B.prop).obj V
    have hs : W.hom ≫ iP = iX ≫ Spec.map (CommRingCat.ofHom c.map.toRingHom) := by
      change (a₀ ≫ g₀) ≫ iP = _
      rw [Category.assoc, ← hpb.w, ← Category.assoc, ← hpa.w, Category.assoc, hw]
    obtain ⟨T, e, k, he, hr, hk⟩ := comparisonOn L c W.hom W.prop hs
    refine ⟨T, e, k ≪≫ (L.affine W T).symm ≪≫ affine V T, he, hr, ?_⟩
    intro r x
    let l := (HomologicalComplex.eval _ _ r).mapIso (L.affine W T)
    refine congrArg (fun y ↦ (affine V T).hom.f r y) ?_
    exact (congrArg l.toLinearEquiv.symm (hk r x)).trans (l.toLinearEquiv.symm_apply_apply _)

section LineWitness

/-- Specialization at `q = 1` detects the coordinate differential in `ℤ[X]`. -/
private theorem rel345_26_coordinate_d_ne_zero :
    KaehlerDifferential.D ℤ (P[1] ⧸ hIdeal P[1])
      (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ≠ 0 := by
  let A := P[1]
  let R := MvPolynomial (Fin 1) ℤ
  let evalOne : A →+* R := MvPolynomial.map (Polynomial.evalRingHom 1)
  have hker : hIdeal A ≤ RingHom.ker evalOne := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, h, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  let specialization : A ⧸ hIdeal A →+* R := Ideal.Quotient.lift _ evalOne fun _ hx ↦ hker hx
  let _ : Algebra (A ⧸ hIdeal A) R := specialization.toAlgebra
  intro hzero
  have hd := congrArg (KaehlerDifferential.map ℤ ℤ (A ⧸ hIdeal A) R) hzero
  have hx : algebraMap (A ⧸ hIdeal A) R (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      MvPolynomial.X 0 := MvPolynomial.map_X _ _
  rw [KaehlerDifferential.map_D, map_zero, hx, ← KaehlerDifferential.mvPolynomialBasis_apply] at hd
  exact (KaehlerDifferential.mvPolynomialBasis ℤ (Fin 1)).ne_zero 0 hd

/-- A nonzero exact differential of a residual parameter detects the augmentation in degree one. -/
private theorem rel345_26_augmentation_ne_zero {X : AffineChart} {B : (fibre X).Etale}
    {Ω : OrdinaryForms B.left} {K : Over Ω.complex} {affine : AffineComparisonsOver B K}
    (hred : ReducesToFormsOver B K affine) (V : B.left.AffineEtale)
    (T : FormalLift X (affineOverChart B V)) (J : Fin 1 ↪o Fin X.dim)
    (hd : KaehlerDifferential.D ℤ V.left.unop
      (T.markedReduction (B := B) V (T.fromRing (X.chart.map (MvPolynomial.X (J 0))))) ≠ 0) :
    K.hom ≠ 0 := by
  intro hzero
  let F := eval ((Scheme.AffineEtale.Spec B.left).obj V)
  have hmap : F.map K.hom = 0 :=
    (congrArg F.map hzero).trans (by ext r : 1; rfl)
  have haug := hred V T 1 J 1
  dsimp only [F] at hmap
  dsimp only at haug
  rw [hmap, zero_comp, comp_zero, HomologicalComplex.zero_f, map_one, one_smul] at haug
  apply hd
  have hform : exteriorPower.ιMulti V.left.unop 1 (fun j ↦ KaehlerDifferential.D ℤ V.left.unop
      (T.markedReduction (B := B) V (T.fromRing (X.chart.map (MvPolynomial.X (J j)))))) = 0 :=
    haug.symm.trans (by rfl)
  have he := congrArg (exteriorPower.oneEquiv V.left.unop _) hform
  simpa only [exteriorPower.oneEquiv_ιMulti, map_zero] using he

end LineWitness

/-- Paper: Complete Proposition A.3.5.3, p. 498. For the identity chart of the polynomial
line the affine comparisons and their restriction and reduction laws coexist
with a nonzero augmentation. The marked coordinate reduces to X and has
nonzero ordinary differential. -/
theorem open_affine_line_witness :
    let X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩
    let B := Scheme.Etale.mk (𝟙 (fibre X))
    let V := @Scheme.AffineEtale.mk (fibre X) (.of (P[1] ⧸ hIdeal P[1])) (𝟙 (fibre X)) B.prop
    ∃ (Ω : OrdinaryForms B.left) (K : Over Ω.complex) (affine : AffineComparisonsOver B K)
      (T : FormalLift X (affineOverChart B V)),
      let x : P[1] := MvPolynomial.X 0
      let x₀ := FormalLift.markedReduction (B := B) V T (T.fromRing x)
      AgreesOnRestrictionsOver B K affine ∧ ReducesToFormsOver B K affine ∧ K.hom ≠ 0 ∧
        x₀ = Ideal.Quotient.mk (hIdeal P[1]) x ∧
        KaehlerDifferential.D ℤ V.left.unop x₀ ≠ 0 := by
  intro X B V
  obtain ⟨Ω⟩ := ordinaryForms_nonempty (fibre X)
  obtain ⟨L⟩ := naturalChart_nonempty X Ω
  obtain ⟨affine, hrestr, hred⟩ := rel345_26_restrictNatural B L
  obtain ⟨T⟩ := exists_formalLift X ((affineCompose B.hom B.prop).obj V)
  let x : P[1] := MvPolynomial.X 0
  let A₀ := CommRingCat.of (P[1] ⧸ hIdeal P[1])
  have hV : Spec.map (𝟙 A₀) = (affineOverChart B V).hom :=
    (Spec.map_id A₀).trans (Category.id_comp (𝟙 (Spec A₀))).symm
  have hx : T.markedReduction (B := B) V (T.fromRing x) = Ideal.Quotient.mk (hIdeal P[1]) x :=
    rel345_26_markedReduction_fromRing (B := B) (V := V) T (𝟙 A₀) hV x
  have hd : KaehlerDifferential.D ℤ V.left.unop (T.markedReduction (B := B) V (T.fromRing x)) ≠ 0 := by
    rw [hx]
    exact rel345_26_coordinate_d_ne_zero
  refine ⟨_, _, affine, T, hrestr, hred, ?_, hx, hd⟩
  refine rel345_26_augmentation_ne_zero hred V T (OrderEmbedding.id (Fin 1)) ?_
  simpa only [X, Graph.identityChart_map, AlgHom.coe_id, id_eq, x,
    show (OrderEmbedding.id (Fin 1)) 0 = 0 from rfl] using hd

end Masullo.ADI.EtaleSite
