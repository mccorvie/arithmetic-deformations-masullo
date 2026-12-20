module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups
public import Masullo.PartIV.Chapter1.LocalGlobalFull
import Masullo.PartIV.Chapter1.IntermediateQuotientProjections_Imports

/-! Complete §IV.1.8 (2026-12-13), images and kernels of the two projections, p. 400. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Ehat" => Hat Eˣ
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

variable {A : ClosureData D} (w : Reduction D) (p : Points M A) (i : Locus)

/-- Paper: Complete IV.1.8.4, p. 400. On the coefficient part of P(Y)
take the actual action on constants, then δ_w for the chosen reduction. -/
@[expose] def coefficient : Aut (point p i).fiber →ₜ* ΠB :=
  (delta w).comp (p.integralProjection.comp (toIntegral p i))

/-- Paper: Complete IV.1.8.4, p. 400. Coefficient covers become trivial over C. -/
theorem coefficient_geom (γ : Aut p.pc.fiber) :
    coefficient w p .geom γ = 1 := by
  calc
    coefficient w p .geom γ = delta w (p.integralProjection (p.fromη (p.fromC γ))) := rfl
    _ = 1 := by rw [p.coefficient_residue, p.geometric_coefficients, map_one, map_one]

/-- Paper: Complete IV.1.8.4, p. 400. Specialize the coefficient before applying δ_w. -/
theorem coefficient_arith (e : Coordinates p) (γ : Aut p.η) :
    coefficient w p .arith γ = delta w (res A (e.overK γ).2) := by
  calc
    coefficient w p .arith γ = delta w (p.integralProjection (p.fromη γ)) := rfl
    _ = delta w (res A (e.overK γ).2) := by rw [p.coefficient_residue, e.coefficientsK]

/-- Paper: Complete IV.1.8.4, p. 400. The coefficient action is δ_w on the second factor. -/
theorem coefficient_disc (e : Coordinates p) (γ : Aut p.integralFiber) :
    coefficient w p .disc γ = delta w (e.overV γ).2 := by
  calc
    coefficient w p .disc γ = delta w (p.integralProjection γ) := rfl
    _ = delta w (e.overV γ).2 := congrArg (delta w) (e.coefficientsV γ).symm

/-- Paper: Complete IV.1.8.4, p. 400. The same coefficient action on S. -/
theorem coefficient_closed (e : Coordinates p) (γ : Aut p.s) :
    coefficient w p .closed γ = delta w (e.overSpecial γ).2 := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  calc
    coefficient w p .closed γ = delta w (p.integralProjection (p.fromS γ)) := rfl
    _ = delta w (e.overSpecial γ).2 := by
      rw [Coordinates.overSpecial, ContinuousMulEquiv.trans_apply, h, e.coefficientsV]

/-- Paper: Complete IV.1.8.4, p. 400. Coefficient action over the algebraic closure of k. -/
theorem coefficient_bar (γ : Aut p.pb.fiber) :
    coefficient w p .bar γ = 1 := by
  obtain ⟨e⟩ := localComparison p
  calc
    coefficient w p .bar γ = coefficient w p .closed (p.fromBar γ) := rfl
    _ = 1 := by rw [coefficient_closed w p e, e.horizontal, map_one]

/-- Paper: Complete (IV.1.8.4.1) (iv:interarrows), p. 400. The left
homomorphism to the global product in discrete monodromy coordinates. -/
@[expose] def leftPi : Aut (fiber (point p i)) →ₜ* ΠB × Dhat :=
  ((coefficient w p i).comp (rightPi (point p i))).prod (scalar (point p i))

section IntermapsProof

open scoped TensorProduct

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

section

private theorem inter_arrow_ext {Q : Presentation D} {U T : X M Q.base}
    {f g : LocalCompletion.Arrow Q U T} (ha : f.a = g.a) (hφ : f.φ = g.φ) : f = g := by
  cases f
  cases g
  cases ha
  cases hφ
  rfl

private theorem completed_pull_restrict {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D))
    (Y : EquivariantFiniteEtaleCover M) {U T : X M B}
    (a : LocalCompletion.Arrow (Zv B) U T) (x : (Y.cover.alg U.toTestOverX).obj) :
    (completedFamily (integral D) Y).pull
      ((⟨j.coeff, le_rfl⟩ : Map (Zv B) (Zv (integral D))).onArrow a) x =
      (completedFamily B Y).pull a x := by
  let k : Map (Zv B) (Zv (integral D)) := ⟨j.coeff, le_rfl⟩
  obtain ⟨h, hh⟩ := (discreteArrow_unique a).exists
  let h' : DiscreteArrow (k.onTest U) (k.onTest T) :=
    ⟨h.d, h.φ, congrArg (fun f ↦ f.comp j.coeff.hom) h.coeff, h.point⟩
  have hh' : h'.right = (denseMap (integral D)).onArrow (k.onArrow a) := by
    have h1 := congrArg LocalCompletion.Arrow.a hh
    have h2 := congrArg LocalCompletion.Arrow.φ hh
    exact inter_arrow_ext h1 h2
  exact (completedFamily_pull Y (k.onArrow a) h' hh' x).trans
    (completedFamily_pull Y a h hh x).symm

private theorem completed_cover_restrict {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D)) :
    Nonempty (extendCovers M D ⋙ j.restrict M ⋙ right M B ≅
      (continuousAtPlace M D).ι ⋙ left M B) := by
  obtain ⟨t⟩ := extendCovers_spec M D
  let k : Map (Zv B) (Zv (integral D)) := ⟨j.coeff, le_rfl⟩
  refine ⟨NatIso.ofComponents (fun Y ↦ ?_) ?_⟩
  · let a := t.app Y
    refine
      { hom := ⟨fun U ↦ a.hom.app (k.onTest U), ?_⟩
        inv := ⟨fun U ↦ a.inv.app (k.onTest U), ?_⟩
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · intro U T f x
      exact (congrArg (a.hom.app (k.onTest T)) (completed_pull_restrict j Y.obj f x).symm).trans
        (a.hom.natural (k.onArrow f) x)
    · intro U T f x
      exact (a.inv.natural (k.onArrow f) x).trans (completed_pull_restrict j Y.obj f _)
    · apply W.Hom.ext
      funext U
      exact congrArg (fun f ↦ f.app (k.onTest U)) a.hom_inv_id
    · apply W.Hom.ext
      funext U
      exact congrArg (fun f ↦ f.app (k.onTest U)) a.inv_hom_id
  · intro Y T f
    apply W.Hom.ext
    funext U
    exact congrArg (fun h ↦ h.app (k.onTest U)) (t.hom.naturality f)
end

section
private theorem inter_induced_app {J L : Type 1} [Category.{1} J] [Category.{1} L]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : L ⥤ FintypeCat.{0}} (T : J ⥤ L)
    (α : Φ ≅ T ⋙ Ψ) (γ : Aut Ψ) (Y : J) (x : Φ.obj Y) :
    α.hom.app Y ((induced T α γ).asIso.hom.app Y x) =
      γ.asIso.hom.app (T.obj Y) (α.hom.app Y x) := by
  have he : (induced T α γ).asIso.hom ≫ α.hom =
      α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom := by
    rw [induced_apply]
    change (α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom ≫ α.inv) ≫ α.hom = _
    simp only [Category.assoc, α.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ => f.app Y x) he

private theorem inter_induced_comp {J L C : Type 1} [Category.{1} J] [Category.{1} L]
    [Category.{1} C] {Φ : J ⥤ FintypeCat.{0}} {Ψ : L ⥤ FintypeCat.{0}}
    {Ξ : C ⥤ FintypeCat.{0}} (T : J ⥤ L) (U : L ⥤ C)
    (a : Φ ≅ T ⋙ Ψ) (b : Ψ ≅ U ⋙ Ξ) (γ : Aut Ξ) :
    induced (T ⋙ U) (a ≪≫ Functor.isoWhiskerLeft T b) γ =
      induced T a (induced U b γ) := by
  let v := a ≪≫ Functor.isoWhiskerLeft T b
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply FintypeCat.hom_ext
  intro x
  apply (FintypeCat.equivEquivIso.symm (v.app Y)).injective
  refine (inter_induced_app (T ⋙ U) v γ Y x).trans ?_
  change γ.asIso.hom.app (U.obj (T.obj Y)) (b.hom.app _ (a.hom.app Y x)) =
    b.hom.app (T.obj Y) (a.hom.app Y ((induced T a (induced U b γ)).asIso.hom.app Y x))
  rw [inter_induced_app T a, inter_induced_app U b]

private theorem inter_induced_iso {J L : Type 1} [Category.{1} J] [Category.{1} L]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : L ⥤ FintypeCat.{0}} {T U : J ⥤ L}
    (a : Φ ≅ T ⋙ Ψ) (e : T ≅ U) (γ : Aut Ψ) :
    induced U (a ≪≫ Functor.isoWhiskerRight e Ψ) γ = induced T a γ := by
  let v := a ≪≫ Functor.isoWhiskerRight e Ψ
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply FintypeCat.hom_ext
  intro x
  apply (FintypeCat.equivEquivIso.symm (v.app Y)).injective
  refine (inter_induced_app U v γ Y x).trans ?_
  change γ.asIso.hom.app (U.obj Y) (Ψ.map (e.hom.app Y) (a.hom.app Y x)) =
    Ψ.map (e.hom.app Y) (a.hom.app Y ((induced T a γ).asIso.hom.app Y x))
  rw [inter_induced_app T a]
  exact γ.asIso.hom.naturality_apply (e.hom.app Y) (a.hom.app Y x)

private theorem inter_induced_comp_refl {J L C : Type 1} [Category.{1} J] [Category.{1} L]
    [Category.{1} C] {Φ : J ⥤ FintypeCat.{0}} {Ξ : C ⥤ FintypeCat.{0}}
    (T : J ⥤ L) (U : L ⥤ C) (a : Φ ≅ T ⋙ U ⋙ Ξ) (γ : Aut Ξ) :
    induced (T ⋙ U) a γ = induced T a (induced U (Iso.refl (U ⋙ Ξ)) γ) := by
  have h := inter_induced_comp T U a (Iso.refl (U ⋙ Ξ)) γ
  rw [Functor.isoWhiskerLeft_refl, Iso.trans_refl] at h
  exact h
end

section
variable {B : Base D} (z : Point M ⟨B, ⊤⟩) (j : Map ⟨B, ⊤⟩ (Z D))
-- The compatible path on continuous global covers comes from IV.1.7.1.
private theorem continuous_comparison_path (w : Reduction D)
    (e : p.integralFiber ≅ j.restrict M ⋙ z.fiber) :
    ∃ path : vFiber M Ω D ≅ (continuousAtPlace M D).ι ⋙ left M B ⋙ fiber z,
      ∀ γ, vCoordinates M Ω D
        (induced ((continuousAtPlace M D).ι ⋙ left M B) path γ) =
          comparison w p (induced (j.restrict M) e (rightPi z γ)) := by
  obtain ⟨s, hs⟩ := comparison_pullback Ω w p
  obtain ⟨t⟩ := completed_cover_restrict (M := M) j
  let e' : p.integralFiber ≅ (j.restrict M ⋙ right M B) ⋙ fiber z := e
  let b : vFiber M Ω D ≅ (extendCovers M D ⋙ j.restrict M ⋙ right M B) ⋙ fiber z :=
    s ≪≫ Functor.isoWhiskerLeft (extendCovers M D) e'
  refine ⟨b ≪≫ Functor.isoWhiskerRight t (fiber z), fun γ ↦ ?_⟩
  have h1 := inter_induced_iso b t γ
  have h2 := inter_induced_comp (extendCovers M D) (j.restrict M ⋙ right M B) s e' γ
  have h3 := inter_induced_comp_refl (j.restrict M) (right M B) e' γ
  exact (congrArg (vCoordinates M Ω D) (h1.trans h2)).trans
    ((hs _).trans (congrArg (comparison w p) h3))

-- On the classifying category, evaluation ignores the scalar action. Replacing
-- that action by the trivial one provides a fibre path on all objects.
private theorem global_path_of_continuous_path
    (s : vFiber M Ω D ≅ (continuousAtPlace M D).ι ⋙ left M B ⋙ fiber z) :
    Nonempty (globalFiber M Ω ≅ left M B ⋙ fiber z) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let C := Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ
  let L := pullbackToQuotient M
  let U : C ⥤ C :=
    { obj P := Action.trivial Fˣ P.V
      map f := ⟨f.hom, fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm⟩ }
  have h (P : C) : continuousAtPlace M D ((U ⋙ L).obj P) := by
    apply (continuous_iff_sheets M D Ω (U.obj P)).2
    intro x
    let _ : TopologicalSpace Fˣ := .induced
      (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom) inferInstance
    let _ : TopologicalSpace ((baseFiberFunctor H Ω).obj (U.obj P).V) := ⊥
    have he (a : Fˣ) : (baseFiberFunctor H Ω).map ((U.obj P).ρ a).asHom x = x := by
      have h := (baseFiberFunctor H Ω).map_id (U.obj P).V
      exact ConcreteCategory.congr_hom h x
    exact continuous_const.congr fun a ↦ (he a).symm
  let T := (continuousAtPlace M D).lift (U ⋙ L) h
  let E₀ : L ⋙ globalFiber M Ω ≅ L ⋙ left M B ⋙ fiber z :=
    Functor.isoWhiskerLeft T s
  let _ : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  let W := (Functor.whiskeringLeft _ _ FintypeCat.{0}).obj L
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful W).preimageIso E₀⟩

-- Lift the difference of two paths through the surjective continuous quotient.
private theorem extend_compatible_path
    (a : globalFiber M Ω ≅ left M B ⋙ fiber z)
    (b : vFiber M Ω D ≅ (continuousAtPlace M D).ι ⋙ left M B ⋙ fiber z) :
    ∃ a' : globalFiber M Ω ≅ left M B ⋙ fiber z,
      Functor.isoWhiskerLeft (continuousAtPlace M D).ι a' = b := by
  let k := (continuousAtPlace M D).ι
  let y := b ≪≫ (Functor.isoWhiskerLeft k a).symm
  obtain ⟨σ, hσ⟩ := quotient_surjective M Ω D (Aut.of y)
  have h : Functor.isoWhiskerLeft k σ.asIso = y := by
    have hσ' : induced k (Iso.refl (k ⋙ globalFiber M Ω)) σ = Aut.of y := hσ
    rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] at hσ'
    exact congrArg Aut.asIso hσ'
  refine ⟨σ.asIso ≪≫ a, ?_⟩
  apply Iso.ext
  change Functor.whiskerLeft k (σ.asIso.hom ≫ a.hom) = b.hom
  rw [Functor.whiskerLeft_comp]
  have hh := congrArg Iso.hom h
  change Functor.whiskerLeft k σ.asIso.hom = b.hom ≫ (Functor.isoWhiskerLeft k a).inv at hh
  rw [hh]
  change (b.hom ≫ (Functor.isoWhiskerLeft k a).inv) ≫ (Functor.isoWhiskerLeft k a).hom = b.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem coefficient_path (w : Reduction D)
    (e : p.integralFiber ≅ j.restrict M ⋙ z.fiber) :
    ∃ a : globalFiber M Ω ≅ left M B ⋙ fiber z,
      ∀ γ, (globalCoordinates M Ω (induced (left M B) a γ)).1 =
        delta w (p.integralProjection (induced (j.restrict M) e (rightPi z γ))) := by
  obtain ⟨b, hb⟩ := continuous_comparison_path p Ω z j w e
  obtain ⟨a⟩ := global_path_of_continuous_path Ω z b
  obtain ⟨a', ha'⟩ := extend_compatible_path Ω z a b
  refine ⟨a', fun γ ↦ ?_⟩
  let k := (continuousAtPlace M D).ι
  have h : quotient M Ω D (induced (left M B) a' γ) =
      induced (k ⋙ left M B) b γ := by
    change induced k (Iso.refl (k ⋙ globalFiber M Ω)) (induced (left M B) a' γ) = _
    rw [← inter_induced_comp k (left M B) (Iso.refl (k ⋙ globalFiber M Ω)) a',
      Iso.refl_trans, ha']
    rfl
  exact (congrArg Prod.fst (vCoordinates_apply M Ω D _)).symm.trans
    ((congrArg (fun t ↦ (vCoordinates M Ω D t).1) h).trans (congrArg Prod.fst (hb γ)))
end

private def composeBaseMap {P Q R : Presentation D} (j : Map P Q) (l : Map Q R) :
    Map P R where
  coeff :=
    { hom := j.coeff.hom.comp l.coeff.hom
      cont := j.coeff.cont.comp l.coeff.cont
      bounded := fun b hb ↦ j.coeff.bounded _ (l.coeff.bounded b hb)
      comm := by rw [RingHom.comp_assoc, l.coeff.comm, j.coeff.comm] }
  le := j.le.trans l.le

private theorem coefficient_path_at (w : Reduction D) (i : Locus) :
    ∃ a : globalFiber M Ω ≅ left M (base A i) ⋙ fiber (point p i),
      ∀ γ, (globalCoordinates M Ω (induced (left M (base A i)) a γ)).1 =
        (leftPi w p i γ).1 := by
  cases i
  · obtain ⟨a, ha⟩ := coefficient_path p Ω p.pc
      (composeBaseMap (cToη A) (ηToV D)) w p.integralPath
    refine ⟨a, fun γ ↦ (ha γ).trans ?_⟩
    exact congrArg (fun τ ↦ delta w (p.integralProjection τ))
      (inter_induced_comp_refl ((ηToV D).restrict M) ((cToη A).restrict M)
        p.integralPath (rightPi p.pc γ))
  · exact coefficient_path p Ω (p.pc.over (cToη A)) (ηToV D) w p.integralPath
  · obtain ⟨a, ha⟩ := coefficient_path p Ω (closedPoint p)
      (⟨Change.refl _, le_rfl⟩ : Map (Z D) (Z D)) w (Iso.refl _)
    refine ⟨a, fun γ ↦ (ha γ).trans ?_⟩
    let j : Map (Z D) (Z D) := ⟨Change.refl _, le_rfl⟩
    have h (σ : Aut p.integralFiber) :
        induced (j.restrict M) (Iso.refl p.integralFiber) σ = σ := by
      apply Aut.ext
      apply Iso.ext
      apply NatTrans.ext
      funext Y
      exact FintypeCat.hom_ext _ _ (inter_induced_app (j.restrict M)
        (Iso.refl p.integralFiber) σ Y)
    exact congrArg (fun τ ↦ delta w (p.integralProjection τ)) (h (rightPi (closedPoint p) γ))
  · exact coefficient_path p Ω (p.pb.over (barToS D)) (sToV D) w (Iso.refl _)
  · obtain ⟨a, ha⟩ := coefficient_path p Ω p.pb
      (composeBaseMap (barToS D) (sToV D)) w (Iso.refl _)
    refine ⟨a, fun γ ↦ (ha γ).trans ?_⟩
    exact congrArg (fun τ ↦ delta w (p.integralProjection τ))
      (inter_induced_comp_refl ((sToV D).restrict M) ((barToS D).restrict M)
        (Iso.refl p.integralFiber) (rightPi p.pb γ))

section
open Opposite
-- Realize each finite discrete scalar torsor as a global coefficient algebra.
private def regularAction (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
    Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ := by
  let Q := Fˣ ⧸ N.toSubgroup
  let R := 𝓞 H
  let B := CommAlgCat.FiniteEtale.of R (Q → R)
  let shift (a : Fˣ) : B.obj →ₐ[R] B.obj :=
    AlgHom.pi fun q ↦ Pi.evalAlgHom R (fun _ ↦ R) (QuotientGroup.mk a * q)
  let μ (f : B.obj →ₐ[R] B.obj) : End (op B) :=
    End.of (CommAlgCat.FiniteEtale.ofHom f).op
  refine ⟨op B, { toFun := fun a ↦ μ (shift a), map_one' := ?_, map_mul' := ?_ }⟩
  · apply congrArg μ
    exact AlgHom.ext fun f ↦ funext fun q ↦ congrArg f (one_mul q)
  · intro a b
    exact congrArg μ (show shift (a * b) = (shift b).comp (shift a) from
      AlgHom.ext fun f ↦ funext fun q ↦ congrArg f (by rw [← QuotientGroup.mk'_apply, map_mul, mul_assoc]; rfl))

private def regularLeft (B : Base D) (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
    Regular M B N := by
  classical
  let Q := Fˣ ⧸ N.toSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  let P := regularAction (H := H) N
  let Y := (pullbackToQuotient M).obj P
  let S := (left M B).obj Y
  let spl (U : X M B) : (S.alg U).obj ≃ₐ[U.test.carrier] (Q → U.test.carrier) :=
    letI := U.test.algebraMapB.toAlgebra
    Algebra.TensorProduct.piScalarRight (𝓞 H) U.test.carrier U.test.carrier Q
  refine ⟨S, spl, ?_⟩
  intro U T a d hd t r
  let _ := U.test.algebraMapB.toAlgebra
  let _ := T.test.algebraMapB.toAlgebra
  have hφ : d.φ = a.φ := congrArg LocalCompletion.Arrow.φ hd
  induction t using TensorProduct.inductionOn with
  | tmul b x =>
    have he : S.pull a (b ⊗ₜ[𝓞 H] x) =
        a.φ.toRingHom b ⊗ₜ[𝓞 H] (fun q : Q ↦ x (QuotientGroup.mk d.d * q)) := by
      refine (completedFamily_pull Y a d hd _).trans ?_
      rw [← hφ]
      rfl
    refine (congrArg (fun t ↦ spl T t r) he).trans ?_
    calc
      _ = algebraMap (𝓞 H) T.test.carrier (x (QuotientGroup.mk d.d * r)) *
          a.φ.toRingHom b := rfl
      _ = a.φ.toRingHom (algebraMap (𝓞 H) U.test.carrier (x (QuotientGroup.mk d.d * r)) * b) :=
        (congrArg (· * a.φ.toRingHom b)
          (RingHom.congr_fun a.φ.commutes (x (QuotientGroup.mk d.d * r))).symm).trans
          (map_mul a.φ.toRingHom _ _).symm
      _ = _ := rfl
  | add x y hx hy =>
    calc
      _ = spl T (S.pull a x + S.pull a y) r :=
        congrArg (fun t ↦ spl T t r) (map_add (S.pull a) x y)
      _ = spl T (S.pull a x) r + spl T (S.pull a y) r :=
        congrFun (map_add (spl T) _ _) r
      _ = a.φ.toRingHom (spl U x (QuotientGroup.mk d.d * r)) +
          a.φ.toRingHom (spl U y (QuotientGroup.mk d.d * r)) := congrArg₂ (· + ·) hx hy
      _ = a.φ.toRingHom ((spl U x + spl U y) (QuotientGroup.mk d.d * r)) :=
        (map_add a.φ.toRingHom _ _).symm
      _ = _ := congrArg (fun t ↦ a.φ.toRingHom (t (QuotientGroup.mk d.d * r)))
        (map_add (spl U) x y).symm
end


section
open scoped TensorProduct
open Algebra.TensorProduct

section
variable {K : Type} [Field K] [Algebra F K] [Algebra H K] [IsScalarTower F H K]
  [Algebra K (AlgebraicClosure H)] [IsScalarTower H K (AlgebraicClosure H)]

-- Compare evaluation after generic base change, using the tensor-product lift.
private theorem scalar_baseChange_eval
    (γ : Aut (genericFiberFunctor F H K Ω))
    (E₀ : EquivariantGenericCover F H) (C : EquivariantGenericCover F K)
    (w : E₀.alg.obj →+* C.alg.obj)
    (hw : ∀ x, w (algebraMap (HorizontalField H) _ x) =
      algebraMap (HorizontalField K) _ (HorizontalField.map (algebraMap H K) x))
    (ha : ∀ a x, C.act a (w x) = w (E₀.act a x)) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∀ (φ : E₀.alg.obj →ₐ[HorizontalField H] Ω) (ψ : C.alg.obj →ₐ[HorizontalField K] Ω),
      (∀ x, ψ (w x) = φ x) → ∀ x,
        (show E₀.alg.obj →ₐ[HorizontalField H] Ω from
          (genericPiMap F H H K Ω γ).asIso.hom.app E₀ φ) x =
        (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (w x) := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let i := HorizontalField.map (algebraMap H K)
  let _ := i.toAlgebra
  let _ := ((algebraMap (HorizontalField K) C.alg.obj).comp i).toAlgebra
  have : IsScalarTower (HorizontalField H) (HorizontalField K) C.alg.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := Algebra.TensorProduct.liftEquivRight (HorizontalField H) (HorizontalField K)
    E₀.alg.obj C.alg.obj ({ w with commutes' := hw } : E₀.alg.obj →ₐ[HorizontalField H] C.alg.obj)
  have hf (r x) : f (r ⊗ₜ[HorizontalField H] x) = algebraMap (HorizontalField K) _ r * w x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  have hf1 (x) : f (1 ⊗ₜ[HorizontalField H] x) = w x := by rw [hf, map_one, one_mul]
  have hact (a x) : C.act a (f x) = f (genericBaseChangeAct F E₀ a x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r x => rw [genericBaseChangeAct_tmul, hf, hf, map_mul, C.act_algebraMap, ha]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  let v : C ⟶ (genericCoverBaseChange F H K).obj E₀ := ⟨f, hact⟩
  let T := genericFiberFunctor F H K Ω
  let α := genericFiberBaseChangeIso F H H K Ω
  intro φ ψ h x
  have hφ : α.hom.app E₀ φ = T.map v ψ :=
    (FintypeCat.equivEquivIso.symm (α.app E₀)).eq_symm_apply.mp
      (AlgHom.ext fun y ↦ ((congrArg ψ (hf1 y)).trans (h y)).symm)
  change (show ((genericCoverBaseChange F H K).obj E₀).alg.obj →ₐ[HorizontalField K] Ω from
    γ.asIso.hom.app _ (α.hom.app E₀ φ)) (1 ⊗ₜ[HorizontalField H] x) = _
  rw [hφ]
  have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality v) ψ
  exact (AlgHom.congr_fun hn (1 ⊗ₜ[HorizontalField H] x)).trans
    (congrArg (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (hf1 x))

end

private theorem generic_self (γ : Aut (genericFiberFunctor F H H Ω)) :
    genericPiMap F H H H Ω γ = γ := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  have hi (x : HorizontalField H) : HorizontalField.map (algebraMap H H) x = x := by
    apply (HorizontalField.toLaurentSeries H).injective
    ext n
    exact Algebra.algebraMap_self_apply ((HorizontalField.toLaurentSeries H x).coeff n)
  ext E₀ φ
  exact AlgHom.ext fun x ↦ scalar_baseChange_eval Ω γ E₀ E₀ (RingHom.id _)
    (fun t ↦ congrArg (algebraMap (HorizontalField H) E₀.alg.obj) (hi t).symm)
    (fun _ _ ↦ rfl) φ φ (fun _ ↦ rfl) x

local notation "I" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)
private def regularGlobal (M : IntegralModel c) (N : I) : EquivariantFiniteEtaleCover M :=
  (pullbackToQuotient M).obj (regularAction (H := H) N)

private theorem horizontal_regular_action (N : I) (a : Fˣ) (b : HorizontalField H)
    (t : (Fˣ ⧸ N.toSubgroup) → 𝓞 H) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    ((restrictToHorizontal M).obj (regularGlobal M N)).act a (b ⊗ₜ[𝓞 H] t) =
      horizontalActionEquiv c a b ⊗ₜ[𝓞 H] (fun q ↦ t (QuotientGroup.mk a * q)) := by
  let U := horizontalTestObj M
  let _ := U.test.algebraMapB.toAlgebra
  let Z := regularGlobal M N
  let φ := horizontalActionTestHom M a
  let ψ : U.test.carrier →ₐ[𝓞 H] U.test.carrier :=
    { φ.hom.toRingHom with commutes' := fun r ↦ RingHom.congr_fun φ.hom.commutes r }
  have hp : Z.cover.pullbackMap φ (b ⊗ₜ[𝓞 H] t) = ψ b ⊗ₜ[𝓞 H] t :=
    Algebra.TensorProduct.map_tmul ψ (AlgHom.id (𝓞 H) _) b t
  have he : ψ b = horizontalActionEquiv c a b :=
    (congrArg (fun f : horizontalTest H ⟶ horizontalTest H ↦ f.toRingHom b)
      (horizontalActionTestHom_hom M a)).trans
      (RingHom.congr_fun (horizontalActionHom_toRingHom c a) b)
  exact (restrictToHorizontal_obj_act M Z a _).trans ((congrArg (Z.act a U) hp).trans
    (congrArg (fun v ↦ v ⊗ₜ[𝓞 H] (fun q ↦ t (QuotientGroup.mk a * q))) he))

-- Under the logarithmic parameter change, the split coefficient algebra
-- becomes the generic scalar quotient cover.
private def genericRegularRingHom (M : IntegralModel c) (N : I) :
    ((horizontalToArithmeticGeneric c).obj ((restrictToHorizontal M).obj
      (regularGlobal M N))).alg.obj →+* ((Fˣ ⧸ N.toSubgroup) → HorizontalField H) := by
  classical
  let Q := Fˣ ⧸ N.toSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  let E₀ := (restrictToHorizontal M).obj (regularGlobal M N)
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let e := horizontalLogEquiv c
  let spl := Algebra.TensorProduct.piScalarRight (𝓞 H) (HorizontalField H) (HorizontalField H) Q
  exact (RingHom.pi fun q ↦ e.symm.toRingHom.comp (Pi.evalRingHom _ q)).comp
    (spl.toRingHom.comp (LogCoordAlg.ringEquiv c E₀).toRingHom)

private theorem genericRegularRingHom_tmul (N : I) (b : HorizontalField H)
    (t : Fˣ ⧸ N.toSubgroup → 𝓞 H) (q : Fˣ ⧸ N.toSubgroup) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    genericRegularRingHom M N ⟨b ⊗ₜ[𝓞 H] t⟩ q =
      (show HorizontalField H from (horizontalTestObj M).test.algebraMapB (t q)) *
        (horizontalLogEquiv c).symm b := by
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let e := horizontalLogEquiv c
  change e.symm (algebraMap (𝓞 H) (HorizontalField H) (t q) * b) = _
  rw [map_mul]
  exact congrArg (· * e.symm b) (e.symm.commutes (algebraMap (𝓞 H) H (t q)))

private theorem genericRegularRingHom_comm (N : I) (a : Fˣ)
    (x : ((horizontalToArithmeticGeneric c).obj
      ((restrictToHorizontal M).obj (regularGlobal M N))).alg.obj) :
    (scalarQuotientCover F H N).act a (genericRegularRingHom M N x) =
      genericRegularRingHom M N (((horizontalToArithmeticGeneric c).obj
        ((restrictToHorizontal M).obj (regularGlobal M N))).act a x) := by
  let Q := Fˣ ⧸ N.toSubgroup
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let E₀ := (restrictToHorizontal M).obj (regularGlobal M N)
  let e := horizontalLogEquiv c
  let u := Units.map (algebraMap F H).toMonoidHom a
  let S := scalarQuotientCover F H N
  let j := genericRegularRingHom M N
  let k : (HorizontalField H ⊗[𝓞 H] (Q → 𝓞 H)) →+* LogCoordAlg c E₀ :=
    (LogCoordAlg.ringEquiv c E₀).symm.toRingHom
  let f := (S.act a).toRingHom.comp (j.comp k)
  let h := (j.comp k).comp (E₀.act a).toRingHom
  have ht (b : HorizontalField H) (t : Q → 𝓞 H) : f (b ⊗ₜ[𝓞 H] t) = h (b ⊗ₜ[𝓞 H] t) := by
    funext q
    let r : Q := QuotientGroup.mk a * q
    let v : Q → 𝓞 H := fun i ↦ t (QuotientGroup.mk a * i)
    have hact : E₀.act a (b ⊗ₜ[𝓞 H] t) = horizontalActionEquiv c a b ⊗ₜ[𝓞 H] v :=
      horizontal_regular_action (M := M) N a b t
    have hes : zScaleEquiv u (e.symm b) = e.symm (horizontalActionEquiv c a b) := by
      apply e.injective
      rw [horizontalLogEquiv_intertwines_zScale, e.apply_symm_apply, e.apply_symm_apply]
    change zScaleEquiv u (j ⟨b ⊗ₜ[𝓞 H] t⟩ r) = j ⟨E₀.act a (b ⊗ₜ[𝓞 H] t)⟩ q
    refine (congrArg (zScaleEquiv u) (genericRegularRingHom_tmul (M := M) N b t r)).trans ?_
    refine (map_mul (zScaleEquiv u) _ _).trans ?_
    refine (congrArg₂ (· * ·) ((zScaleEquiv u).commutes (algebraMap (𝓞 H) H (t r))) hes).trans ?_
    exact (genericRegularRingHom_tmul (M := M) N _ v q).symm.trans
      (congrArg (fun w ↦ j ⟨w⟩ q) hact.symm)
  have eq : f = h := Algebra.TensorProduct.ringHom_ext
    (RingHom.ext fun b ↦ ht b 1) (RingHom.ext fun t ↦ ht 1 t)
  exact RingHom.congr_fun eq x.val

private def genericRegularMap (N : I) :
    scalarQuotientCover F H N ⟶
      (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c).obj (regularGlobal M N) where
  toAlgHom :=
    { toRingHom := genericRegularRingHom M N
      commutes' := fun b ↦ by
        funext q
        let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
        let e := horizontalLogEquiv c
        change genericRegularRingHom M N ⟨(e b) ⊗ₜ[𝓞 H] (1 : Fˣ ⧸ N.toSubgroup → 𝓞 H)⟩ q = b
        refine (genericRegularRingHom_tmul (M := M) N (e b) 1 q).trans ?_
        exact (congrArg (fun t : HorizontalField H ↦ t * e.symm (e b))
          (map_one (horizontalTestObj M).test.algebraMapB)).trans
          ((one_mul _).trans (e.symm_apply_apply b)) }
  comm := genericRegularRingHom_comm (M := M) N

private def genericRegularPoint (N : I) (q : Fˣ ⧸ N.toSubgroup) :
    (genericFiberFunctor F H H Ω).obj (scalarQuotientCover F H N) :=
  letI : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  (Algebra.ofId (HorizontalField H) Ω).comp (Pi.evalAlgHom _ _ q)

private def globalRegularPoint (N : I) (q : Fˣ ⧸ N.toSubgroup) :
    (globalFiber M Ω).obj (regularGlobal M N) :=
  (horizontalToGenericFiberIso M Ω).inv.app (regularGlobal M N)
    ((genericFiberFunctor F H H Ω).map (genericRegularMap (M := M) N)
      (genericRegularPoint Ω N q))

private theorem globalRegularPoint_apply (N : I) (q : Fˣ ⧸ N.toSubgroup)
    (t : Fˣ ⧸ N.toSubgroup → 𝓞 H) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    letI := (horizontalRingHomFromGeneric c Ω).toAlgebra
    (show (HorizontalField H ⊗[𝓞 H] (Fˣ ⧸ N.toSubgroup → 𝓞 H)) →ₐ[HorizontalField H] Ω
      from globalRegularPoint (M := M) Ω N q) (1 ⊗ₜ[𝓞 H] t) =
      horizontalRingHomFromGeneric c Ω ((horizontalTestObj M).test.algebraMapB (t q)) := by
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let j := HorizontalField.map (algebraMap H (AlgebraicClosure H))
  change algebraMap (HorizontalField (AlgebraicClosure H)) Ω
    (j ((horizontalLogEquiv c).symm (algebraMap (𝓞 H) (HorizontalField H) (t q) * 1))) =
    horizontalRingHomFromGeneric c Ω ((horizontalTestObj M).test.algebraMapB (t q))
  rw [mul_one]
  rfl

private theorem globalRegularPoint_action (N : I) (β : Aut (globalFiber M Ω)) :
    β.asIso.hom.app (regularGlobal M N) (globalRegularPoint (M := M) Ω N 1) =
      globalRegularPoint (M := M) Ω N ((globalCoordinates M Ω β).2.val N) := by
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  have : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
  obtain ⟨δ, hδ⟩ := arithToIntegralPi_H_surjective M Ω β
  let T := restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c
  let a : globalFiber M Ω ≅ T ⋙ genericFiberFunctor F H H Ω := horizontalToGenericFiberIso M Ω
  have hb : β = Aut.of (a ≪≫ Functor.isoWhiskerLeft T δ.asIso ≪≫ a.symm) :=
    hδ.symm.trans (congrArg (fun u : Aut (genericFiberFunctor F H H Ω) ↦
      Aut.of (a ≪≫ Functor.isoWhiskerLeft T u.asIso ≪≫ a.symm)) (generic_self Ω δ))
  have hc : (globalCoordinates M Ω β).2 = genericPiToScalar F H H Ω δ :=
    (congrArg (fun x ↦ (globalCoordinates M Ω x).2) hδ.symm).trans
      (congrArg Prod.snd ((integralPiToProd_spec M Ω).2.2 δ))
  rw [hc]
  let Z := regularGlobal M N
  let G := genericFiberFunctor F H H Ω
  let v := genericRegularMap (M := M) N
  let x := genericRegularPoint (H := H) Ω N 1
  let y := genericRegularPoint (H := H) Ω N ((genericPiToScalar F H H Ω δ).val N)
  have hs : δ.asIso.hom.app (scalarQuotientCover F H N) x = y :=
    genericPiToScalar_spec F H H Ω δ N
  apply (FintypeCat.equivEquivIso.symm (a.app Z)).injective
  have hi (t : G.obj (T.obj Z)) : a.hom.app Z (a.inv.app Z t) = t :=
    (FintypeCat.equivEquivIso.symm (a.app Z)).apply_symm_apply t
  change a.hom.app Z (β.asIso.hom.app Z (a.inv.app Z (G.map v x))) =
    a.hom.app Z (a.inv.app Z (G.map v y))
  rw [hb]
  change a.hom.app Z (a.inv.app Z (δ.asIso.hom.app (T.obj Z)
    (a.hom.app Z (a.inv.app Z (G.map v x))))) = _
  rw [hi, hi, hi]
  exact (δ.asIso.hom.naturality_apply v x).trans (congrArg (G.map v) hs)

private def regularTranslate (N : I) (q : Fˣ ⧸ N.toSubgroup) :
    regularAction (H := H) N ⟶ regularAction (H := H) N where
  hom := (CommAlgCat.FiniteEtale.ofHom
    (AlgHom.pi fun r ↦ Pi.evalAlgHom (𝓞 H) (fun _ : Fˣ ⧸ N.toSubgroup ↦ 𝓞 H) (r * q))).op
  comm a := by
    apply Quiver.Hom.unop_inj
    ext t
    funext r
    change t ((QuotientGroup.mk a * r) * q) = t (QuotientGroup.mk a * (r * q))
    exact congrArg t (mul_assoc _ _ _)

private theorem globalRegularPoint_translate (N : I) (q : Fˣ ⧸ N.toSubgroup) :
    (globalFiber M Ω).map ((pullbackToQuotient M).map (regularTranslate (H := H) N q))
      (globalRegularPoint (M := M) Ω N 1) = globalRegularPoint (M := M) Ω N q := by
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let Z := regularGlobal M N
  let v := (pullbackToQuotient M).map (regularTranslate (H := H) N q)
  let x : (globalFiber M Ω).obj Z := globalRegularPoint Ω N 1
  let y : (globalFiber M Ω).obj Z := globalRegularPoint Ω N q
  let x' : (HorizontalField H ⊗[𝓞 H] (Fˣ ⧸ N.toSubgroup → 𝓞 H)) →ₐ[HorizontalField H] Ω :=
    (globalFiber M Ω).map v x
  let y' : (HorizontalField H ⊗[𝓞 H] (Fˣ ⧸ N.toSubgroup → 𝓞 H)) →ₐ[HorizontalField H] Ω := y
  refine AlgHom.toRingHom_injective (Algebra.TensorProduct.ringHom_ext
    (x'.comp_algebraMap.trans y'.comp_algebraMap.symm) (RingHom.ext fun t ↦ ?_))
  change (show (HorizontalField H ⊗[𝓞 H] (Fˣ ⧸ N.toSubgroup → 𝓞 H)) →ₐ[HorizontalField H] Ω
    from x) (1 ⊗ₜ[𝓞 H] (fun r ↦ t (r * q))) = y' (1 ⊗ₜ[𝓞 H] t)
  exact (globalRegularPoint_apply (M := M) Ω N 1 _).trans
    ((congrArg (horizontalRingHomFromGeneric c Ω)
      (congrArg (horizontalTestObj M).test.algebraMapB (congrArg t (one_mul q)))).trans
      (globalRegularPoint_apply (M := M) Ω N q t).symm)

private theorem regular_sheet_exists {B : Base D} (z : Point M ⟨B, ⊤⟩)
    {N : I} (R : Regular M B N) (x : (fiber z).obj R.Y) :
    ∃ r, Sheet z R x r := by
  let f : (Fˣ ⧸ N.toSubgroup → z.x.test.carrier) →ₐ[z.x.test.carrier] z.Ω :=
    (show (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω from x).comp (R.split z.x).symm.toAlgHom
  let P : PrimeSpectrum (Fˣ ⧸ N.toSubgroup → z.x.test.carrier) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  let b := R.split z.x t
  have hmem : b - algebraMap z.x.test.carrier _ (b r) ∈ P.asIdeal := by
    rw [← hQ]
    change Pi.evalRingHom (fun _ : Fˣ ⧸ N.toSubgroup ↦ z.x.test.carrier) r
      (b - algebraMap z.x.test.carrier _ (b r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (b r)).symm ▸ Q.asIdeal.zero_mem
  change f (b - algebraMap z.x.test.carrier _ (b r)) = 0 at hmem
  rw [map_sub, f.commutes, sub_eq_zero] at hmem
  exact (congrArg (show (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω from x)
    ((R.split z.x).symm_apply_apply t).symm).trans hmem

private theorem regularLeft_evaluate {B : Base D} (z : Point M ⟨B, ⊤⟩) {N : I}
    (x : (fiber z).obj (regularLeft (M := M) B N).Y) {r : Fˣ ⧸ N.toSubgroup}
    (h : Sheet z (regularLeft (M := M) B N) x r)
    (t : Fˣ ⧸ N.toSubgroup → 𝓞 H) :
    letI := z.x.test.algebraMapB.toAlgebra
    (show (z.x.test.carrier ⊗[𝓞 H] (Fˣ ⧸ N.toSubgroup → 𝓞 H)) →ₐ[z.x.test.carrier] z.Ω
      from x) (1 ⊗ₜ[𝓞 H] t) = algebraMap z.x.test.carrier z.Ω (z.x.test.algebraMapB (t r)) := by
  let _ := z.x.test.algebraMapB.toAlgebra
  refine (h (1 ⊗ₜ[𝓞 H] t)).trans ?_
  change algebraMap z.x.test.carrier z.Ω (z.x.test.algebraMapB (t r) * 1) = _
  rw [mul_one]

-- A path may move the identity sheet, but naturality for right translations
-- fixes the translation relating the two scalar coordinates.
private theorem discrete_scalar_path {B : Base D} (z : Point M ⟨B, ⊤⟩)
    (a : globalFiber M Ω ≅ left M B ⋙ fiber z) (γ : Aut (fiber z)) :
    (globalCoordinates M Ω (induced (left M B) a γ)).2 = scalar z γ := by
  classical
  apply Subtype.ext
  funext N
  let R := regularLeft (M := M) B N
  let Z := regularGlobal M N
  let β := induced (left M B) a γ
  let d : Fˣ ⧸ N.toSubgroup := (globalCoordinates M Ω β).2.val N
  let s : Fˣ ⧸ N.toSubgroup := (scalar z γ).val N
  let x := globalRegularPoint (M := M) Ω N 1
  let y := a.hom.app Z x
  obtain ⟨r, hr⟩ := regular_sheet_exists z R y
  have hγ := scalar_apply z R γ y r hr
  have h1 : γ.asIso.hom.app R.Y y = a.hom.app Z (globalRegularPoint (M := M) Ω N d) :=
    (inter_induced_app (left M B) a γ Z x).symm.trans
      (congrArg (a.hom.app Z) (globalRegularPoint_action (M := M) Ω N β))
  let v := (pullbackToQuotient M).map (regularTranslate (H := H) N d)
  have h2 : a.hom.app Z (globalRegularPoint (M := M) Ω N d) =
      (fiber z).map ((left M B).map v) y :=
    (congrArg (a.hom.app Z) (globalRegularPoint_translate (M := M) Ω N d).symm).trans
      (a.hom.naturality_apply v x)
  have h3 : γ.asIso.hom.app R.Y y = (fiber z).map ((left M B).map v) y := h1.trans h2
  let _ := z.x.test.algebraMapB.toAlgebra
  have he (t : Fˣ ⧸ N.toSubgroup → 𝓞 H) :
      algebraMap z.x.test.carrier z.Ω (z.x.test.algebraMapB (t (s * r))) =
        algebraMap z.x.test.carrier z.Ω (z.x.test.algebraMapB (t (r * d))) := by
    refine (regularLeft_evaluate z _ hγ t).symm.trans ?_
    have hval := AlgHom.congr_fun h3 (1 ⊗ₜ[𝓞 H] t)
    refine hval.trans ?_
    exact regularLeft_evaluate z y hr (fun i ↦ t (i * d))
  have h : s * r = r * d := by
    by_contra hne
    have hn := he (Pi.single (s * r) 1)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), map_one, map_zero] at hn
    exact one_ne_zero hn
  exact (mul_right_cancel (h.trans (mul_comm r d))).symm

end

end IntermapsProof

/-- Paper: Complete Corollary IV.1.8.4.1 (iv:intermaps), p. 400.
The left homomorphism is induced by pulling back all global covers,
with the path chosen compatibly with the reduction above w. -/
theorem intermaps (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    ∃ path : globalFiber M Ω ≅ left M (base A i) ⋙ fiber (point p i),
      ∀ γ, globalCoordinates M Ω (induced (left M (base A i)) path γ) = leftPi w p i γ := by
  obtain ⟨a, ha⟩ := coefficient_path_at p Ω w i
  exact ⟨a, fun γ ↦ Prod.ext (ha γ) (discrete_scalar_path Ω (point p i) a γ)⟩

/-- Paper: Complete (IV.1.8.4.1), p. 400. The right arrow sends (g,d) to g. -/
theorem interarrows_right (x : middle p i) :
    rightPi (point p i) ((intergroup p i).symm x) = x.val.1 := by
  have h := intergroup_apply p i ((intergroup p i).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

/-- Paper: Complete (IV.1.8.4.1), p. 400. The left arrow sends (g,d) to (c_Y(g),d). -/
theorem interarrows_left (x : middle p i) :
    leftPi w p i ((intergroup p i).symm x) = (coefficient w p i x.val.1, x.val.2) := by
  have h := intergroup_apply p i ((intergroup p i).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact Prod.ext (congrArg (coefficient w p i) (congrArg Prod.fst h).symm)
    (congrArg Prod.snd h).symm

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. Surjectivity of the scalar-change arrow. -/
theorem right_surjective : Function.Surjective (rightPi (point p i)) := by
  intro g
  obtain ⟨d, hd⟩ := lambdaV_surjective D.v (thetaY p i g)
  let x : middle p i := ⟨(g, d), (mem_middle p i (g, d)).2 hd.symm⟩
  exact ⟨(intergroup p i).symm x, interarrows_right p i x⟩

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The right kernel is
the entire kernel of λ_v, embedded in the second factor. -/
theorem right_kernel :
    Set.range (fun γ : (rightPi (point p i)).toMonoidHom.ker ↦
      (intergroup p i γ.val).val) =
      ({1} : Set (Aut (point p i).fiber)) ×ˢ ((lambdaV F D.v).toMonoidHom.ker : Set Dhat) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨γ, rfl⟩ := hx
    have hγ : rightPi (point p i) γ.val = 1 := γ.property
    dsimp only
    rw [intergroup_apply]
    refine ⟨hγ, ?_⟩
    show lambdaV F D.v (scalar (point p i) γ.val) = 1
    rw [← compatibility p i, hγ, map_one]
  · rintro ⟨g, d⟩ ⟨hg, hd⟩
    have hg' : g = 1 := hg
    subst g
    have hd' : lambdaV F D.v d = 1 := hd
    let x : middle p i := ⟨(1, d), (mem_middle p i (1, d)).2
      ((map_one (thetaY p i)).trans hd'.symm)⟩
    refine ⟨⟨(intergroup p i).symm x, interarrows_right p i x⟩, ?_⟩
    exact congrArg Subtype.val ((intergroup p i).apply_symm_apply x)

section

private theorem lift_geometric_loop (γ : Aut p.pc.fiber) :
    ∃ ζ : Aut (point p i).fiber, toIntegral p i ζ = p.fromη (p.fromC γ) := by
  cases i with
  | geom => exact ⟨γ, rfl⟩
  | arith => exact ⟨p.fromC γ, rfl⟩
  | disc => exact ⟨p.fromη (p.fromC γ), rfl⟩
  | closed => exact ⟨p.specialize (p.fromC γ), p.specialize_spec _⟩
  | bar =>
    refine ⟨p.geometricSpecialize γ, ?_⟩
    have h : p.specialize (p.fromC γ) = p.fromBar (p.geometricSpecialize γ) :=
      DFunLike.congr_fun p.specialization_square γ
    calc
      toIntegral p .bar (p.geometricSpecialize γ) =
          p.fromS (p.fromBar (p.geometricSpecialize γ)) := rfl
      _ = p.fromS (p.specialize (p.fromC γ)) := congrArg p.fromS h.symm
      _ = p.fromη (p.fromC γ) := p.specialize_spec _

end

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The two entries in
the image of the left arrow can be prescribed independently. -/
theorem left_image : Set.range (leftPi w p i) =
    Set.range (coefficient w p i) ×ˢ (Set.univ : Set Dhat) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, rfl⟩
    exact ⟨⟨rightPi (point p i) γ, rfl⟩, Set.mem_univ _⟩
  · rintro ⟨a, d⟩ ⟨⟨g, hg⟩, _⟩
    obtain ⟨γ, hγ⟩ := thetaC_surjective p ((thetaY p i g)⁻¹ * lambdaV F D.v d)
    obtain ⟨ζ, hζ⟩ := lift_geometric_loop p i γ
    have hc : coefficient w p i ζ = 1 :=
      (congrArg (fun u ↦ delta w (p.integralProjection u)) hζ).trans (coefficient_geom w p γ)
    have ht : thetaY p i (g * ζ) = lambdaV F D.v d := by
      have h : thetaY p i ζ = (thetaY p i g)⁻¹ * lambdaV F D.v d :=
        (congrArg (theta p) hζ).trans hγ
      rw [map_mul, h, mul_inv_cancel_left]
    let x : middle p i := ⟨(g * ζ, d), (mem_middle p i _).2 ht⟩
    refine ⟨(intergroup p i).symm x, (interarrows_left w p i x).trans (Prod.ext ?_ rfl)⟩
    calc
      coefficient w p i (g * ζ) = coefficient w p i g := by rw [map_mul, hc, mul_one]
      _ = a := hg

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The left kernel is
the intersection of coefficient and scalar kernels in the first factor. -/
theorem left_kernel :
    Set.range (fun γ : (leftPi w p i).toMonoidHom.ker ↦ (intergroup p i γ.val).val) =
      (((coefficient w p i).toMonoidHom.ker ⊓ (thetaY p i).toMonoidHom.ker :
        Subgroup (Aut (point p i).fiber)) : Set _) ×ˢ ({1} : Set Dhat) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨γ, rfl⟩ := hx
    have hγ : (coefficient w p i (rightPi (point p i) γ.val), scalar (point p i) γ.val) =
        (1, 1) := γ.property
    have hd : scalar (point p i) γ.val = 1 := congrArg Prod.snd hγ
    dsimp only
    rw [intergroup_apply]
    refine ⟨⟨congrArg Prod.fst hγ, ?_⟩, hd⟩
    show thetaY p i (rightPi (point p i) γ.val) = 1
    rw [compatibility p i, hd, map_one]
  · rintro ⟨g, d⟩ ⟨⟨hc, ht⟩, hd⟩
    have hd' : d = 1 := hd
    subst d
    have hc' : coefficient w p i g = 1 := hc
    have ht' : thetaY p i g = 1 := ht
    let x : middle p i := ⟨(g, 1), (mem_middle p i (g, 1)).2
      (ht'.trans (map_one (lambdaV F D.v)).symm)⟩
    refine ⟨⟨(intergroup p i).symm x, ?_⟩, ?_⟩
    · exact (interarrows_left w p i x).trans (Prod.ext hc' rfl)
    · exact congrArg Subtype.val ((intergroup p i).apply_symm_apply x)

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. Over C the geometric
kernel is precisely the closed commutator, with trivial discrete scalar. -/
theorem geometric_kernel (e : Coordinates p) :
    Set.range (fun γ : (leftPi w p .geom).toMonoidHom.ker ↦
      (e.overC (rightPi p.pc γ.val), scalar p.pc γ.val)) =
      ((commutator GE).topologicalClosure : Set GE) ×ˢ ({1} : Set Dhat) := by
  obtain ⟨t, ht, _⟩ := intergeom e
  have hcomm (σ : GE) :
      (σ, (1 : Dhat)) ∈ geometricGroup e ↔ σ ∈ (commutator GE).topologicalClosure := by
    rw [mem_geometricGroup]
    dsimp only
    rw [map_one, ← map_one (thetaAb e), (thetaAb e).injective.eq_iff]
    exact @QuotientGroup.eq_one_iff (Field.absoluteGaloisGroup E) _ _
      (Field.absoluteGaloisGroup.commutator_closure_isNormal E) σ
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, rfl⟩
    have hd : scalar p.pc γ.val = 1 :=
      congrArg Prod.snd (MonoidHom.mem_ker.mp γ.property)
    have hm := ht γ.val
    rw [hd] at hm
    exact ⟨(hcomm _).1 (hm ▸ (t γ.val).property), hd⟩
  · rintro ⟨σ, d⟩ ⟨hσ, hd⟩
    have hd' : d = 1 := hd
    subst d
    let x : geometricGroup e := ⟨(σ, 1), (hcomm σ).2 hσ⟩
    have hx : (e.overC (rightPi p.pc (t.symm x)), scalar p.pc (t.symm x)) = (σ, 1) :=
      (ht _).symm.trans (congrArg Subtype.val (t.apply_symm_apply x))
    refine ⟨⟨t.symm x, ?_⟩, hx⟩
    have hs := congrArg Prod.snd hx
    exact Prod.ext (coefficient_geom w p (rightPi p.pc (t.symm x))) hs

/-- Paper: Complete IV.1.8.4, p. 400. The global quotient π₁(𝒳) → Π⁽ᵛ⁾ in product coordinates. -/
@[expose] def globalAtV (D : Place g) :
    ΠB × Dhat →ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ :=
  (ContinuousMonoidHom.fst ΠB Dhat).prod
    ((lambdaV F D.v).comp (ContinuousMonoidHom.snd ΠB Dhat))

/-- Paper: Complete IV.1.8.4, p. 400. The corresponding local map (c_Y, θ_Y). -/
@[expose] def localAtV : Aut (point p i).fiber →ₜ* ΠB × Ehat :=
  (coefficient w p i).prod (thetaY p i)

section

variable {P Q R S : Type*} [Group P] [Group Q] [Group R] [Group S]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]

private def matching_graph (a : P →ₜ* S) (b : P →ₜ* R) (d : Q →ₜ* R) :
    matching b.toMonoidHom d.toMonoidHom ≃ₜ*
      matching ((ContinuousMonoidHom.fst S Q).prod
        (d.comp (ContinuousMonoidHom.snd S Q))).toMonoidHom (a.prod b).toMonoidHom where
  toFun x := ⟨((a x.val.1, x.val.2), x.val.1),
    (mem_matching _ _ _).2 (Prod.ext rfl ((mem_matching _ _ _).1 x.property).symm)⟩
  invFun y := ⟨(y.val.2, y.val.1.2),
    (mem_matching _ _ _).2 (congrArg Prod.snd ((mem_matching _ _ _).1 y.property)).symm⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext
    (Prod.ext (congrArg Prod.fst ((mem_matching _ _ _).1 y.property)).symm rfl) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (Prod.ext (map_mul a x.val.1 y.val.1) rfl) rfl)
  continuous_toFun :=
    let hp := continuous_fst.comp continuous_subtypeVal
    let hq := continuous_snd.comp continuous_subtypeVal
    (((a.continuous.comp hp).prodMk hq).prodMk hp).subtype_mk _
  continuous_invFun :=
    (continuous_snd.comp continuous_subtypeVal |>.prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtypeVal))).subtype_mk _

end

/-- Paper: Complete IV.1.8.4, p. 400. The pullback over Π⁽ᵛ⁾ has the
actual two projections of the correspondence. -/
theorem over_v :
    ∃! e : Aut (fiber (point p i)) ≃ₜ*
      matching (globalAtV D).toMonoidHom (localAtV w p i).toMonoidHom,
      ∀ γ, (e γ).val = (leftPi w p i γ, rightPi (point p i) γ) := by
  let f := matching_graph (coefficient w p i) (thetaY p i) (lambdaV F D.v)
  let e := (intergroup p i).trans f
  have h (γ : Aut (fiber (point p i))) :
      (e γ).val = (leftPi w p i γ, rightPi (point p i) γ) := by
    calc
      (e γ).val = ((coefficient w p i ((intergroup p i γ).val.1),
          (intergroup p i γ).val.2), (intergroup p i γ).val.1) := rfl
      _ = _ := by rw [intergroup_apply]; rfl
  refine ⟨e, h, ?_⟩
  intro e' h'
  exact DFunLike.ext _ _ fun γ ↦ Subtype.ext ((h' γ).trans (h γ).symm)

end Masullo.PartIV.Chapter1.IntermediateQuotient
