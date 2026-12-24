module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletionsWaveExact
public import Masullo.PartI.Chapter2.Crystals
import Masullo.PartI.Chapter2.Globalisation.PrimePowerConnectionChange_Imports

/-!
# Change of envelope for connections

Complete Theorem I.2.3.5.1, pp. 68–69. We use the isomorphisms of chart rings
to give the two descriptions common additive coordinates. The stratification
and all the transition maps are stored in these coordinates. Scalars on the
prime-power side act through the inverse isomorphisms. In particular the
Taylor law there uses the residues of the fractions in F.

The functor on sheaves `changeCrystal` is contravariant in the site map.
We compare the two descriptions after restricting to whole charts.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
  Masullo.ADII.Scholze.RelativeNerve Masullo.ADII.Site.ChartLabels
  Masullo.Complete.Crystals
open Masullo.ADII.Site (finiteCartesian)
open scoped Simplicial

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Scalars

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplication on a single
chart at its specified precision. -/
@[expose] def quotEquiv (i : Index R) : i.ring ≃+* ringF i :=
  (CommAlgCat.algEquivOfIso ((chartAlgebrasChange R).app i.toTower)).toRingEquiv

theorem quotEquiv_apply (i : Index R) (x : i.ring) :
    quotEquiv i x = ringChange i x := rfl

/-- The diagram of prime-power quotient rings, indexed as in `chartRings`. -/
@[expose] def chartRingsF (R : C ⥤ smoothRings.FullSubcategory) :
    (Index R)ᵒᵖ ⥤ CommRingCat.{0} :=
  indexAlgebrasF R ⋙ forget₂ _ _

/-- The inverse quotient isomorphisms used for restriction of scalars. -/
@[expose] def backScalars (R : C ⥤ smoothRings.FullSubcategory) :
    chartRingsF R ⋙ forget₂ _ RingCat ⟶ chartRings R ⋙ forget₂ _ RingCat :=
  haveI := isIso_indexAlgebrasChange R
  Functor.whiskerRight (asIso (indexAlgebrasChange R)).inv
    (forget₂ _ CommRingCat ⋙ forget₂ CommRingCat RingCat)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The system of modules over
the degree zero rings of F. Restriction along the inverse scalar maps
retains all the transition maps on elements. -/
@[expose] def systemFChange (R : C ⥤ smoothRings.FullSubcategory) :
    PresheafOfModulesOfCommRing.{0} (chartRings0 R) ⥤
      PresheafOfModulesOfCommRing.{0} ((chartIncl R).op ⋙ chartRingsF R) :=
  PresheafOfModules.restrictScalars (Functor.whiskerLeft (chartIncl R).op (backScalars R))

variable (ℓ : Label R)

/-- Paper: Complete §I.2.2.2, p. 59. The coefficient algebra on the F side. -/
@[expose] def coeffAF : CommAlgCat.{0} Habiro := envelopeF ((labelPresentation ℓ).blocks 0)

/-- Multiplication on the coefficient algebra, before any further completion. -/
@[expose] def coeffChange : coeffA ℓ ≃ₐ[Habiro] coeffAF ℓ :=
  let U := (labelPresentation ℓ).blocks 0
  CommAlgCat.algEquivOfIso (@asIso _ _ _ _ _ (isIso_envelopeComparison U))

/-- Projection to the degree zero quotient of F at precision r. -/
@[expose] def coeffProjF (r : ℕ+) : coeffAF ℓ →+* ringF (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) :=
  (ringChange _).comp ((coeffProj ℓ r).comp (coeffChange ℓ).symm.toRingHom)

theorem coeffProjF_change (r : ℕ+) (a : coeffA ℓ) :
    coeffProjF ℓ r (coeffChange ℓ a) =
      quotEquiv (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) (coeffProj ℓ r a) :=
  congrArg (fun b => ringChange (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) (coeffProj ℓ r b))
    ((coeffChange ℓ).symm_apply_apply a)

/-- On a fraction, projection to precision r is the quotient map for GᵣF. -/
theorem coeffProjF_of (r : ℕ+) (z : FV ((labelPresentation ℓ).blocks 0)) :
    coeffProjF ℓ r (toEnvelopeF _ z) = resF (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) z := by
  let U := (labelPresentation ℓ).blocks 0
  let i : Index R := ⟨⟨ℓ, r⟩, ⦋0⦌⟩
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  let T := U.fractional
  have h : T.GHEquiv.symm (T.HSystem.of b) = T.GSystem.of b :=
    T.HSystem.map_of T.GSystem (RingHom.id _) (fun n => 3 * n)
      (fun _ _ hle => Nat.mul_le_mul_left 3 hle) T.H_three_le_G b
  have hb : coeffProj ℓ r (U.toHabiroEnvelope b) = i.res b :=
    congrArg (fun x : T.GSystem.limit => x.val r.val) h
  exact (congrArg (coeffProjF ℓ r) (envelopeComparison_apply U b).symm).trans
    ((coeffProjF_change ℓ r (U.toHabiroEnvelope b)).trans
      ((congrArg (quotEquiv i) hb).trans (ringChange_res i b)))

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The continuous extension
of the Jackson operator to the F coefficient ring. -/
@[expose] def coeffPartialF (i : Fin ℓ.generators.val.card) : coeffAF ℓ →ₗ[Habiro] coeffAF ℓ :=
  (coeffChange ℓ).toLinearMap.comp
    ((coeffPartial ℓ i).comp (coeffChange ℓ).symm.toLinearMap)

theorem coeffPartialF_change (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) :
    coeffPartialF ℓ i (coeffChange ℓ a) = coeffChange ℓ (coeffPartial ℓ i a) :=
  congrArg (fun b => coeffChange ℓ (coeffPartial ℓ i b)) ((coeffChange ℓ).symm_apply_apply a)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. On the dense fractional
algebra this is the Jackson difference in the common localization. -/
theorem coeffPartialF_of (i : Fin ℓ.generators.val.card)
    (z : FV ((labelPresentation ℓ).blocks 0)) :
    let U := (labelPresentation ℓ).blocks 0
    coeffPartialF ℓ i (toEnvelopeF U z) =
      toEnvelopeF U (partialF U (finProdFinEquiv ((0 : Fin 1), i)) z) := by
  let U := (labelPresentation ℓ).blocks 0
  let j := finProdFinEquiv ((0 : Fin 1), i)
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  have hb (x : U.toAmbient.Bf U.J) :
      toEnvelopeF U (toF U x) = coeffChange ℓ (U.toHabiroEnvelope x) :=
    (envelopeComparison_apply U x).symm
  change coeffPartialF ℓ i (toEnvelopeF U (toF U b)) = toEnvelopeF U (partialF U j (toF U b))
  exact (congrArg (coeffPartialF ℓ i) (hb b)).trans
    ((coeffPartialF_change ℓ i _).trans ((congrArg (coeffChange ℓ) (envelopePartial_of U j b)).trans
      ((hb _).symm.trans (congrArg (toEnvelopeF U) (toF_fractionPartial U j b)))))

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. For a general completed
coefficient the residue of its derivative is calculated by applying
`partialF` to any representative at the indicated finer precision. -/
theorem coeffPartialF_residue (i : Fin ℓ.generators.val.card) (r : ℕ) (a : coeffAF ℓ)
    (z : FV ((labelPresentation ℓ).blocks 0))
    (hz : (show (systemF ((labelPresentation ℓ).blocks 0)).limit from a).val (3 * (r + 1)) =
      Ideal.Quotient.mk _ z) :
    (show (systemF ((labelPresentation ℓ).blocks 0)).limit from coeffPartialF ℓ i a).val r =
      Ideal.Quotient.mk _
        (partialF ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) z) := by
  let U := (labelPresentation ℓ).blocks 0
  let j := finProdFinEquiv ((0 : Fin 1), i)
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  obtain ⟨x, rfl⟩ := (coeffChange ℓ).surjective a
  have hx : (show U.fractional.HSystem.limit from x).val (3 * (r + 1)) =
      Ideal.Quotient.mk _ b :=
    (quotH_bijective U (3 * (r + 1))).injective (hz.trans (quotH_mk U (3 * (r + 1)) b).symm)
  have hd := envelopePartial_residue U j r x b hx
  rw [coeffPartialF_change]
  exact (congrArg (quotH U r) hd).trans ((quotH_mk U _ _).trans
    (congrArg (Ideal.Quotient.mk (HF U r)) (toF_fractionPartial U j b)))

/-- The Jackson denominator on the prime-power side. -/
@[expose] def coeffHXF (i : Fin ℓ.generators.val.card) : coeffAF ℓ :=
  let U := (labelPresentation ℓ).blocks 0
  toEnvelopeF U (algebraMap _ (FV U)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)) :
      MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) S))

theorem coeffHXF_change (i : Fin ℓ.generators.val.card) :
    coeffHXF ℓ i = coeffChange ℓ (coeffHX ℓ i) := by
  let U := (labelPresentation ℓ).blocks 0
  exact (congrArg (toEnvelopeF U) ((toF U).commutes _).symm).trans
    (envelopeComparison_apply U _).symm

/-- The substitution on F in the form of the twisted product rule. -/
@[expose] def coeffSigmaF (i : Fin ℓ.generators.val.card) (a : coeffAF ℓ) : coeffAF ℓ :=
  a + coeffHXF ℓ i * coeffPartialF ℓ i a

theorem coeffSigmaF_change (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) :
    coeffSigmaF ℓ i (coeffChange ℓ a) = coeffChange ℓ (coeffSigma ℓ i a) := by
  rw [coeffSigmaF, coeffHXF_change, coeffPartialF_change, coeffSigma_def, map_add, map_mul]

/-- The scalar from ℤ[q] through the Habiro algebra structure of F. -/
@[expose] def coeffScalarF (s : S) : coeffAF ℓ :=
  algebraMap Habiro (coeffAF ℓ) (algebraMap S Habiro s)

theorem coeffScalarF_change (s : S) : coeffScalarF ℓ s = coeffChange ℓ (coeffScalar ℓ s) :=
  ((coeffChange ℓ).commutes _).symm

end Scalars

section Connections

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
  (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)

/-- The module at level r of the system over the prime-power quotients. -/
@[expose] def systemModuleF (r : ℕ+) : ModuleCat.{0} (ringF (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R)) :=
  ((systemFChange R).obj M).obj (op ⟨ℓ, r⟩)

/-- Paper: Complete §I.2.2.2, p. 59. The same compatible families with the
F action. In particular there is no completion of the modules at q = 1. -/
@[expose] def MlimF : ModuleCat.{0} (coeffAF ℓ) :=
  (ModuleCat.restrictScalars (coeffChange ℓ).symm.toRingHom).obj (ModuleCat.of _ (Mlim M ℓ))

variable {M ℓ}

/-- Change of coefficients on compatible families. -/
@[expose] def transfer : Mlim M ℓ ≃+ MlimF M ℓ := AddEquiv.refl _

/-- The projection of a compatible family to its r-th F-module. -/
@[expose] def projF (r : ℕ+) (v : MlimF M ℓ) : systemModuleF M ℓ r :=
  (transfer.symm v).1 r

theorem transfer_smul (a : coeffA ℓ) (v : Mlim M ℓ) :
    coeffChange ℓ a • transfer v = transfer (a • v) :=
  congrArg (fun b : coeffA ℓ => transfer (b • v)) ((coeffChange ℓ).symm_apply_apply a)

theorem level_smul (r : ℕ+) (a : coeffA ℓ) (v : systemModuleF M ℓ r) :
    coeffProjF ℓ r (coeffChange ℓ a) • v =
      coeffProj ℓ r a • (show systemModule M ℓ r from v) := by
  rw [coeffProjF_change]
  let i : Index R := ⟨⟨ℓ, r⟩, ⦋0⦌⟩
  exact congrArg (fun x : (chartRings0 R).obj (op ⟨ℓ, r⟩) => x • (show systemModule M ℓ r from v))
    ((quotEquiv i).symm_apply_apply _)

theorem projF_smul (r : ℕ+) (a : coeffAF ℓ) (v : MlimF M ℓ) :
    projF r (a • v) = coeffProjF ℓ r a • projF r v := by
  obtain ⟨b, rfl⟩ := (coeffChange ℓ).surjective a
  obtain ⟨w, rfl⟩ := transfer.surjective v
  rw [transfer_smul, level_smul]
  rfl

variable (M ℓ) in
/-- Paper: Complete Definition I.2.2.3.1, p. 60, and Theorem I.2.3.5.1, p. 69.
Flat continuous connections with the prime-power Jackson and shift operators. -/
structure QConnectionF where
  D : Fin ℓ.generators.val.card → (MlimF M ℓ →+ MlimF M ℓ)
  habiro_linear : ∀ i (c : Habiro) (v : MlimF M ℓ),
    D i (algebraMap Habiro (coeffAF ℓ) c • v) = algebraMap Habiro (coeffAF ℓ) c • D i v
  continuous : ∀ i (r : ℕ+), ∃ s : ℕ+, ∀ v : MlimF M ℓ, projF s v = 0 → projF r (D i v) = 0
  commute : ∀ i j v, D i (D j v) = D j (D i v)
  leibniz : ∀ i (f : coeffAF ℓ) (v : MlimF M ℓ),
    D i (f • v) = coeffPartialF ℓ i f • v + coeffSigmaF ℓ i f • D i v

section

private theorem smul_change (a : coeffA ℓ) (v : MlimF M ℓ) :
    coeffChange ℓ a • v = a • (show Mlim M ℓ from v) :=
  transfer_smul a (transfer.symm v)

private theorem smul_habiro (a : Habiro) (v : MlimF M ℓ) :
    algebraMap Habiro (coeffAF ℓ) a • v =
      algebraMap Habiro (coeffA ℓ) a • (show Mlim M ℓ from v) := by
  rw [← (coeffChange ℓ).commutes, smul_change]

private theorem habiro_iff (D : MlimF M ℓ →+ MlimF M ℓ) (a : Habiro) (v : MlimF M ℓ) :
    D (algebraMap Habiro (coeffAF ℓ) a • v) = algebraMap Habiro (coeffAF ℓ) a • D v ↔
      D (algebraMap Habiro (coeffA ℓ) a • (show Mlim M ℓ from v)) =
        algebraMap Habiro (coeffA ℓ) a • (show Mlim M ℓ from D v) := by
  rw [smul_habiro, smul_habiro]

private theorem leibniz_iff (D : MlimF M ℓ →+ MlimF M ℓ) (i : Fin ℓ.generators.val.card)
    (f : coeffA ℓ) (v : MlimF M ℓ) :
    D (coeffChange ℓ f • v) =
      coeffPartialF ℓ i (coeffChange ℓ f) • v + coeffSigmaF ℓ i (coeffChange ℓ f) • D v ↔
    D (f • (show Mlim M ℓ from v)) = coeffPartial ℓ i f • (show Mlim M ℓ from v) +
      coeffSigma ℓ i f • (show Mlim M ℓ from D v) := by
  rw [coeffPartialF_change, coeffSigmaF_change, smul_change, smul_change, smul_change]
  rfl

end

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Change from B to F on a flat connection. -/
@[expose] def transportConn (nab : QConnection M ℓ) : QConnectionF M ℓ where
  D := nab.D
  habiro_linear i a v := by exact (habiro_iff _ a v).mpr (nab.habiro_linear i a v)
  continuous := nab.continuous
  commute := nab.commute
  leibniz i f v := by
    obtain ⟨a, rfl⟩ := (coeffChange ℓ).surjective f
    exact (leibniz_iff _ i a v).mpr (nab.leibniz i a v)

/-- The inverse change on the connection. -/
@[expose] def QConnectionF.toB (nab : QConnectionF M ℓ) : QConnection M ℓ where
  D := nab.D
  habiro_linear i a v := by exact (habiro_iff (nab.D i) a v).mp (nab.habiro_linear i a v)
  continuous := nab.continuous
  commute := nab.commute
  leibniz i f v := by exact (leibniz_iff (nab.D i) i f v).mp (nab.leibniz i _ v)

/-- A single F-operator in the monoid of additive endomorphisms. -/
@[expose] def QConnectionF.op (nab : QConnectionF M ℓ) (i : Fin ℓ.generators.val.card) :
    AddMonoid.End (MlimF M ℓ) := nab.D i

/-- Iterated F-operators in the same coordinate order as on B. -/
@[expose] def QConnectionF.pow (nab : QConnectionF M ℓ) (ν : Exps ℓ.generators.val.card) :
    AddMonoid.End (MlimF M ℓ) :=
  (List.ofFn fun i => nab.op i ^ ν i).prod

/-- Paper: Complete Definition I.2.2.3.1, p. 60. Divisibility in the limit
and eventual vanishing of the quotients in each Mᵣ / dᵣ Mᵣ on the F side. -/
structure QConnectionF.IsFactorialQN (nab : QConnectionF M ℓ) : Prop where
  divisible : ∀ (ν : Exps ℓ.generators.val.card) (v : MlimF M ℓ),
    ∃ w : MlimF M ℓ, coeffScalarF ℓ ν.b • w = nab.pow ν v
  eventually_zero : ∀ (v : MlimF M ℓ) (r : ℕ+), ∃ N : ℕ,
    ∀ (ν : Exps ℓ.generators.val.card), N ≤ ν.deg → ∀ w : MlimF M ℓ,
      coeffScalarF ℓ ν.b • w = nab.pow ν v →
        ∃ y : systemModuleF M ℓ r,
          projF r w = coeffProjF ℓ r (coeffScalarF ℓ (dScalar r.val)) • y

theorem divided_eq_iff (nab : QConnection M ℓ) (ν : Exps ℓ.generators.val.card)
    (v w : Mlim M ℓ) :
    coeffScalarF ℓ ν.b • transfer w = (transportConn nab).pow ν (transfer v) ↔
      coeffScalar ℓ ν.b • w = nab.pow ν v := by
  rw [coeffScalarF_change, transfer_smul]
  exact Iff.rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Both clauses of factorial
quasi-nilpotence hold on exactly the same flat connections. -/
theorem factorialQN_change (nab : QConnection M ℓ) :
    (transportConn nab).IsFactorialQN ↔ nab.IsFactorialQN := by
  constructor
  · intro h
    refine ⟨fun ν v => ?_, fun v r => ?_⟩
    · obtain ⟨w, hw⟩ := h.divisible ν (transfer v)
      exact ⟨w, (divided_eq_iff nab ν v w).mp hw⟩
    · obtain ⟨N, hN⟩ := h.eventually_zero (transfer v) r
      refine ⟨N, fun ν hν w hw => ?_⟩
      obtain ⟨y, hy⟩ := hN ν hν (transfer w) ((divided_eq_iff nab ν v w).mpr hw)
      rw [coeffScalarF_change, level_smul] at hy
      exact ⟨y, hy⟩
  · intro h
    refine ⟨fun ν v => ?_, fun v r => ?_⟩
    · obtain ⟨w, hw⟩ := h.divisible ν v
      exact ⟨transfer w, (divided_eq_iff nab ν v w).mpr hw⟩
    · obtain ⟨N, hN⟩ := h.eventually_zero v r
      refine ⟨N, fun ν hν w hw => ?_⟩
      obtain ⟨y, hy⟩ := hN ν hν w ((divided_eq_iff nab ν v w).mp hw)
      refine ⟨y, ?_⟩
      rw [coeffScalarF_change]
      exact hy.trans (level_smul (M := M) (ℓ := ℓ) r _ y).symm

/-- Paper: Complete Proposition I.2.2.3.2, p. 60. On the F tower the
eventual vanishing of divided iterates has the same integral criterion. -/
theorem factorialQN_iffF (hM : TowerAt M ℓ) (nab : QConnectionF M ℓ) :
    nab.IsFactorialQN ↔
      (∀ (ν : Exps ℓ.generators.val.card) (v : MlimF M ℓ),
        ∃ w : MlimF M ℓ, coeffScalarF ℓ ν.b • w = nab.pow ν v) ∧
      ∀ (v : MlimF M ℓ) (r : ℕ+), ∃ N : ℕ, ∀ ν : Exps ℓ.generators.val.card, N ≤ ν.deg →
        ∃ w : MlimF M ℓ, nab.pow ν v = coeffScalarF ℓ (ν.b * dScalar r.val) • w := by
  simp only [coeffScalarF_change, smul_change]
  exact (factorialQN_change nab.toB).trans (factorialQN_iff hM nab.toB)

/-- The quotient of the iterated operator on B by the mixed cyclotomic factors. -/
@[expose] def divIter (nab : QConnection M ℓ) (hn : nab.IsFactorialQN)
    (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ) : Mlim M ℓ :=
  (hn.divisible ν v).choose

/-- The quotient of the iterated operator on F by the mixed cyclotomic factors. -/
@[expose] def divIterF (nab : QConnectionF M ℓ) (hn : nab.IsFactorialQN)
    (ν : Exps ℓ.generators.val.card) (v : MlimF M ℓ) : MlimF M ℓ :=
  (hn.divisible ν v).choose

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Multiplication identifies
the actual divided iterates. Uniqueness uses cancellation in the tower,
without cancelling a scalar in a finite quotient. -/
theorem divided_change (hM : TowerAt M ℓ) (nab : QConnection M ℓ) (hn : nab.IsFactorialQN)
    (ν : Exps ℓ.generators.val.card) (v : Mlim M ℓ) :
    transfer (divIter nab hn ν v) =
      divIterF (transportConn nab) ((factorialQN_change nab).mpr hn) ν (transfer v) := by
  let hn' := (factorialQN_change nab).mpr hn
  let w := divIterF (transportConn nab) hn' ν (transfer v)
  have hw := (divided_eq_iff nab ν v (transfer.symm w)).mp
    (hn'.divisible ν (transfer v)).choose_spec
  exact congrArg transfer (localTaylor_b_cancel hM ν ((hn.divisible ν v).choose_spec.trans hw.symm))

end Connections

section Newton

local notation "S" => Polynomial ℤ

variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)

local notation "P" => MvPolynomial (Fin ((1 + 1) * e)) S

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The defining equation
for a divided difference on the first prime-power diagonal. -/
@[expose] def IsNewtonF (ν : Exps e) (z : FV (U.blocks 1)) : Prop :=
  algebraMap P (FV (U.blocks 1)) (algebraMap S P ν.c) * z =
    ∏ v, ∏ l ∈ Finset.range (ν v), algebraMap P (FV (U.blocks 1))
      (MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), v)) -
        algebraMap S P (Polynomial.X ^ l) * MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), v)))

theorem existsUnique_newtonF (ν : Exps e) : ∃! z, IsNewtonF U ν z := by
  have h := newton_fraction U 1 0 1 (by decide) ν
  exact ⟨_, (h _).mpr rfl, fun z hz => (h z).mp hz⟩

/-- The unique solution in F of the divided difference equation. -/
@[expose] def newtonF (ν : Exps e) : FV (U.blocks 1) :=
  (existsUnique_newtonF U ν).exists.choose

theorem newtonF_change (ν : Exps e) : newtonF U ν = toF (U.blocks 1) (newtonB U ν) :=
  (newton_fraction U 1 0 1 (by decide) ν _).mp (existsUnique_newtonF U ν).exists.choose_spec

end Newton

section Taylor

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
  {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ ℓ' : Label R}

/-- The map on F-families along a change of labels. -/
@[expose] def MmapF (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (g : ℓ ⟶ ℓ')
    (v : MlimF M ℓ) : MlimF M ℓ' :=
  transfer (Mmap M g (transfer.symm v))

theorem projF_MmapF (g : ℓ ⟶ ℓ') (v : MlimF M ℓ) (r : ℕ+) :
    projF r (MmapF M g v) =
      (((systemFChange R).obj M).map (labelChartHom g r).op).hom (projF r v) := rfl

open scoped Classical in
/-- Paper: Complete Equation (I.2.2.3.4), p. 61. The collision sum over F. -/
@[expose] def collisionSumF (nab : QConnectionF M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : MlimF M ℓ) : MlimF M ℓ' :=
  ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u),
    coeffHXF ℓ' u ^ (E.card - 1) • MmapF M g ((E.toList.map nab.op).prod v)

theorem collision_change (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : Mlim M ℓ) :
    collisionSumF (transportConn nab) g u (transfer v) = transfer (collisionSum nab g u v) := by
  classical
  rw [collisionSumF, collisionSum, map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [coeffHXF_change, ← map_pow]
  exact transfer_smul _ (Mmap M g ((E.toList.map nab.op).prod v))

variable (M ℓ) in
/-- The two pullback modules in the common additive coordinates, with
their first-diagonal F action via the inverse of multiplication. -/
@[expose] def pullF (r : ℕ+) (i : Fin 2) :
    ModuleCat.{0} (ringF (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R)) :=
  (ModuleCat.restrictScalars (quotEquiv (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R)).symm.toRingHom).obj
    (pull (cosimp R ⟨ℓ, r⟩) i (systemModule M ℓ r))

/-- Paper: Complete Equation (I.2.2.3.5), p. 61. The Taylor isomorphism
with F scalars on the two pullbacks. -/
@[expose] def epsilonF (Y : Stratified R) (ℓ : Label R) (r : ℕ+) :
    pullF Y.M ℓ r 1 ≅ pullF Y.M ℓ r 0 :=
  (ModuleCat.restrictScalars (quotEquiv (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R)).symm.toRingHom).mapIso
    (Y.strat ⟨ℓ, r⟩).ε

variable (ℓ) in
/-- A summand of the Taylor expansion, using the residue of the fraction in F. -/
@[expose] def newtonTermF (ν : Exps ℓ.generators.val.card) (r : ℕ+) (v : systemModuleF M ℓ r) :
    pullF M ℓ r 0 :=
  resF (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonF (labelPresentation ℓ) ν) •
    (show pullF M ℓ r 0 from powUnit M ℓ 1 r v)

variable (ℓ) in
/-- The series at finite precision over F. -/
@[expose] def seriesAtF (w : Exps ℓ.generators.val.card → MlimF M ℓ) (r : ℕ+) :
    pullF M ℓ r 0 :=
  ∑ᶠ ν, newtonTermF ℓ ν r (projF r (w ν))

theorem newtonTermF_change (ν : Exps ℓ.generators.val.card) (r : ℕ+) (v : systemModuleF M ℓ r) :
    newtonTermF ℓ ν r v = newtonTerm (M := M) ℓ ν r v := by
  rw [newtonTermF, newtonF_change]
  let i : Index R := ⟨⟨ℓ, r⟩, ⦋1⦌⟩
  exact congrArg (fun a : (cosimp R ⟨ℓ, r⟩).obj ⦋1⦌ => a • powUnit M ℓ 1 r v)
    ((quotEquiv i).symm_apply_apply (i.res (newtonB (labelPresentation ℓ) ν)))

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The Taylor series agree at
each precision, term by term. -/
theorem seriesAtF_change (w : Exps ℓ.generators.val.card → Mlim M ℓ) (r : ℕ+) :
    seriesAtF ℓ (fun ν => transfer (w ν)) r = seriesAt ℓ w r := by
  exact congrArg (fun f : Exps ℓ.generators.val.card → pullF M ℓ r 0 => ∑ᶠ ν, f ν)
    (funext fun ν => newtonTermF_change (M := M) (ℓ := ℓ) ν r (projF r (transfer (w ν))))

/-- Paper: Complete Lemma I.2.2.2.2, p. 59, and Theorem I.2.3.5.1, p. 69.
The Taylor sum of the F divided iterates has finite support at each precision. -/
theorem seriesAtF_finite (nab : QConnectionF M ℓ) (hn : nab.IsFactorialQN)
    (v : MlimF M ℓ) (r : ℕ+) :
    (Function.support (fun ν => newtonTermF ℓ ν r (projF r (divIterF nab hn ν v)))).Finite := by
  let w := fun ν => divIterF nab hn ν v
  have hw : SeriesCondition ℓ (fun ν => transfer.symm (w ν)) := by
    intro s
    obtain ⟨N, hN⟩ := hn.eventually_zero v s
    refine ⟨N, fun ν hν => ?_⟩
    obtain ⟨y, hy⟩ := hN ν hν (w ν) (hn.divisible ν v).choose_spec
    rw [coeffScalarF_change, level_smul] at hy
    exact ⟨y, hy⟩
  refine (seriesAt_finite ℓ _ hw r).subset ?_
  intro ν hν hzero
  exact hν ((newtonTermF_change (M := M) (ℓ := ℓ) ν r (projF r (w ν))).trans hzero)

end Taylor

section Tensor

open ModuleCat

section

private def extensionChange {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] (f : A →+* B) (g : A' →+* B')
    (a : A ≃+* A') (b : B ≃+* B') (h : b.toRingHom.comp f = g.comp a.toRingHom) :
    extendScalars.{0} f ⋙ restrictScalars b.symm.toRingHom ≅
      restrictScalars a.symm.toRingHom ⋙ extendScalars g := by
  let L := (extendRestrictScalarsAdj.{0} f).comp
    (restrictScalarsEquivalenceOfRingEquiv b).symm.toAdjunction
  let L' := (restrictScalarsEquivalenceOfRingEquiv a).symm.toAdjunction.comp
    (extendRestrictScalarsAdj.{0} g)
  let e := (restrictScalarsComp.{0} f b.toRingHom).symm ≪≫
    restrictScalarsComp' a.toRingHom g _ h
  exact Adjunction.leftAdjointUniq (L.ofNatIsoRight e) L'

end

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
  (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)

/-- On either vertex the first-diagonal module with transported scalar
action is the extension of the degree zero F module along the F vertex map. -/
def pullFTensor (r : ℕ+) (i : Fin 2) :
    pullF M ℓ r i ≅
      (extendScalars (ringMapF (Index.degMap R ⟨ℓ, r⟩ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).hom).obj
        (systemModuleF M ℓ r) :=
  let f := Index.degMap R ⟨ℓ, r⟩ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  (extensionChange (Index.ringMap f).hom (ringMapF f).hom (quotEquiv _) (quotEquiv _)
    (RingHom.ext (ringChange_ringMap f))).app (systemModule M ℓ r)

end Tensor

section Pairs

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- The map on F-families of a horizontal arrow's underlying system map. -/
@[expose] def MlimMapF {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (f : M ⟶ N) (ℓ : Label R) (v : MlimF M ℓ) : MlimF N ℓ :=
  transfer (MlimMap f ℓ (transfer.symm v))

theorem projF_MlimMapF {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (f : M ⟶ N) (ℓ : Label R) (v : MlimF M ℓ) (r : ℕ+) :
    projF r (MlimMapF f ℓ v) =
      (((systemFChange R).map f).app (op ⟨ℓ, r⟩)).hom (projF r v) := rfl

/-- The F-linear Taylor isomorphism evaluated on the section from the second vertex. -/
@[expose] def taylorValueF (Y : Stratified R) (ℓ : Label R) (r : ℕ+) (v : MlimF Y.M ℓ) :
    pullF Y.M ℓ r 0 :=
  (epsilonF Y ℓ r).hom.hom (pullUnitOne Y.M ℓ r (projF r v))

section

private theorem taylor_divided (P : ConnPair R) (ℓ : Label R) (r : ℕ+) (v : Mlim P.X.M ℓ) :
    taylorValueF P.X ℓ r (transfer v) =
      seriesAtF ℓ (fun ν => divIterF (transportConn (P.nab ℓ))
        ((factorialQN_change _).mpr (P.quasiNilpotent ℓ)) ν (transfer v)) r := by
  obtain ⟨w, hw, ht⟩ := P.taylor ℓ r v
  have hM := TowerAt.of_finiteCartesian P.X.cart ℓ
  have he (ν : Exps ℓ.generators.val.card) :
      divIterF (transportConn (P.nab ℓ)) ((factorialQN_change _).mpr (P.quasiNilpotent ℓ))
        ν (transfer v) = transfer (w ν) := by
    rw [← divided_change hM _ (P.quasiNilpotent ℓ)]
    exact congrArg transfer (localTaylor_b_cancel hM ν
      (((P.quasiNilpotent ℓ).divisible ν v).choose_spec.trans (hw ν).symm))
  exact ht.trans ((seriesAtF_change w r).symm.trans
    (congrArg (fun f => seriesAtF ℓ f r) (funext he).symm))

end

variable (X : SmSch)
local notation "RX" => etaleRings X

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. A stratification with a
flat factorially quasi-nilpotent F connection. The chart data are stored in
B coordinates via the quotient isomorphisms, with F system `systemFChange`
and first-diagonal isomorphism `epsilonF`. The Taylor law uses the divided
iterates of the F operators and the fractions computed inside F. -/
structure ConnPairF where
  Y : Stratified RX
  nab : ∀ ℓ : Label RX, QConnectionF Y.M ℓ
  quasiNilpotent : ∀ ℓ, (nab ℓ).IsFactorialQN
  collision : ∀ {ℓ ℓ' : Label RX} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : MlimF Y.M ℓ),
    (nab ℓ').D u (MmapF Y.M g v) = collisionSumF (nab ℓ) g u v
  taylor : ∀ (ℓ : Label RX) (r : ℕ+) (v : MlimF Y.M ℓ),
    taylorValueF Y ℓ r v =
      seriesAtF ℓ (fun ν => divIterF (nab ℓ) (quasiNilpotent ℓ) ν v) r

variable {X}

/-- Horizontal morphisms preserving the stratification. -/
@[ext] structure ConnPairF.Hom (P Q : ConnPairF X) where
  hom : P.Y ⟶ Q.Y
  comm : ∀ (ℓ : Label RX) i (v : MlimF P.Y.M ℓ),
    MlimMapF hom.hom ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMapF hom.hom ℓ v)

/-- Recover the stratified module with B connection from an F pair. -/
@[expose] def ConnPairF.toB (P : ConnPairF X) : ConnPair RX where
  X := P.Y
  nab ℓ := (P.nab ℓ).toB
  quasiNilpotent ℓ := (factorialQN_change _).mp (P.quasiNilpotent ℓ)
  collision g u v := (P.collision g u (transfer v)).trans
    (collision_change (P.nab _).toB g u v)
  taylor ℓ r v := by
    let w := fun ν => divIterF (P.nab ℓ) (P.quasiNilpotent ℓ) ν (transfer v)
    refine ⟨fun ν => transfer.symm (w ν), fun ν => ?_, ?_⟩
    · exact (divided_eq_iff (P.nab ℓ).toB ν v (transfer.symm (w ν))).mp
        (((P.quasiNilpotent ℓ).divisible ν (transfer v)).choose_spec)
    · exact (P.taylor ℓ r (transfer v)).trans
        (seriesAtF_change (fun ν => transfer.symm (w ν)) r)

/-- Change each connection and its Taylor formula to F. -/
@[expose] def transportPair (P : ConnPair RX) : ConnPairF X where
  Y := P.X
  nab ℓ := transportConn (P.nab ℓ)
  quasiNilpotent ℓ := (factorialQN_change _).mpr (P.quasiNilpotent ℓ)
  collision g u v := (congrArg transfer (P.collision g u (transfer.symm v))).trans
    (collision_change (P.nab _) g u (transfer.symm v)).symm
  taylor ℓ r v := by exact taylor_divided P ℓ r (transfer.symm v)

instance instCategoryConnPairF : Category (ConnPairF X) where
  Hom := ConnPairF.Hom
  id P := ⟨𝟙 P.Y, ConnPair.comm_id P.toB⟩
  comp {P Q T} f g := ⟨f.hom ≫ g.hom,
    ConnPair.comm_comp (P := P.toB) (Q := Q.toB) (T := T.toB) ⟨f.hom, f.comm⟩ ⟨g.hom, g.comm⟩⟩
  id_comp f := ConnPairF.Hom.ext (Category.id_comp f.hom)
  comp_id f := ConnPairF.Hom.ext (Category.comp_id f.hom)
  assoc f g h := ConnPairF.Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (X)

/-- Forget the connection, retaining the stratification in common chart coordinates. -/
@[expose] def ConnPairF.toStratified : ConnPairF X ⥤ Stratified RX where
  obj P := P.Y
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplication identifies
the two categories of stratified modules with connections. Both round
trips preserve the operators and the horizontal maps on the nose. -/
@[expose] def connChange : ConnPair RX ≌ ConnPairF X where
  functor := {
    obj := transportPair
    map f := ⟨f.hom, f.comm⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  inverse := {
    obj P := P.toB
    map f := ⟨f.hom, f.comm⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := ConnPairF.Hom.ext (Category.id_comp _)

/-- Write the Taylor value in the pullback coordinates used by the last-variable operators. -/
@[expose] def taylorCoordinates (Y : Stratified R) (ℓ : Label R) (r : ℕ+) (v : MlimF Y.M ℓ) :
    powModule Y.M ℓ 1 r := taylorValueF Y ℓ r v

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The Jackson extraction
at both vertices for F pairs, in the common pullback coordinates. -/
theorem taylor_derivativesF (P : ConnPairF X) (ℓ : Label RX)
    (L : LastOps P.Y.M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (v : MlimF P.Y.M ℓ) (r : ℕ+) :
    let w := (P.nab ℓ).D i v
    let z := L.diff i r (taylorCoordinates P.Y ℓ (r + 1) v)
    L.ev r z = powUnit P.Y.M ℓ 0 r ((transfer.symm w).1 r) ∧ z = taylorCoordinates P.Y ℓ r w :=
  taylor_derivatives P.toB ℓ L i (transfer.symm v) r

end Pairs

open AlgebraicGeometry Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.EtaleChart
open Masullo.Complete.CrystallineSite (diagram)

section Restriction

variable {A : Type} [CommRing A] {I : Type*} [Category.{0} I] (D : I ⥤ CommAlgCat.{0} A)
  {K : Type} [SmallCategory K] (V : K ⥤ EtaleChart D)

/-- Restrict a module sheaf to a family of charts, keeping Cartesianity. -/
@[expose] def readCharts :
    (finiteLocallyFreeCrystal D).FullSubcategory ⥤
      (finiteCartesian (V.op ⋙ sections D)).FullSubcategory :=
  (finiteCartesian _).lift ((finiteLocallyFreeCrystal D).ι ⋙ SheafOfModules.forget _ ⋙
    PresheafOfModules.pushforward₀OfCommRingCat V (sections D)) (fun M =>
      ⟨fun _ _ f => ((finiteLocallyFreeCrystal_def D M.obj).mp M.property).1 (V.op.map f),
        fun i => ((finiteLocallyFreeCrystal_def D M.obj).mp M.property).2 (V.op.obj i)⟩)

section

private theorem finite_iff {L : Type*} [Category* L] (B : Lᵒᵖ ⥤ CommRingCat.{0})
    (M : PresheafOfModulesOfCommRing.{0} B) :
    finiteCartesian B M ↔ Masullo.ADIV.FiniteCartesian B M := by
  constructor
  · intro h
    exact ⟨h.2, fun {_ _} f => by rw [Masullo.ADIV.chartPullback_eq]; exact h.1 f⟩
  · intro h
    refine ⟨fun _ _ f => ?_, h.1⟩
    have hf := h.2 f
    rw [Masullo.ADIV.chartPullback_eq] at hf
    exact hf

private theorem cartesian_isSheaf (M : PresheafOfModulesOfCommRing.{0} (sections D))
    (hM : Masullo.ADIV.FiniteCartesian (sections D) M) :
    Presheaf.IsSheaf (topology D) M.presheaf := by
  have hs : Presieve.IsSheaf (topology D) (sections D ⋙ forget CommRingCat) :=
    isSheaf_of_atIndex (fun _ => affineEtaleRings_isSheaf _)
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun _ s hs' => Masullo.ADIV.projective_sheafFor M hM s (hs s hs')

open Limits in
private theorem readCharts_equivalence (U : EtaleChart D ⥤ K) (adj : U ⊣ V) :
    (readCharts D V).IsEquivalence := by
  let O := sections D
  have : V.op.Initial := Functor.initial_of_adjunction adj.op
  have hb (M N : (finiteLocallyFreeCrystal D).FullSubcategory) :
      Function.Bijective ((PresheafOfModules.pushforward₀OfCommRingCat V O).map
        (X := M.obj.val) (Y := N.obj.val)) :=
    Masullo.ADIV.restriction_bijective V O ((finite_iff O _).mp
      ((finiteLocallyFreeCrystal_def D M.obj).mp M.property))
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro M N f g h
    exact ObjectProperty.hom_ext _ (SheafOfModules.hom_ext
      ((hb M N).1 (congrArg (fun k => k.hom) h)))
  · intro M N f
    obtain ⟨g, hg⟩ := (hb M N).2 f.hom
    exact ⟨ObjectProperty.homMk ⟨g⟩, ObjectProperty.hom_ext _ hg⟩
  · intro M
    have ht : ∀ (Y : (EtaleChart D)ᵒᵖ)
        (F : CostructuredArrow V.op Y ⥤ ModuleCat.{0} (O.obj Y))
        [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
        ∃ (B : ModuleCat.{0} (O.obj Y)) (e : ∀ i, F.obj i ≅ B),
          ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
      intro Y F _
      let t := mkTerminalOfRightAdjoint U.op adj.op Y
      exact ⟨_, fun i => asIso (F.map (t.from i)), fun {_ _} g =>
        (F.map_comp g _).symm.trans (congrArg F.map (t.hom_ext _ _))⟩
    obtain ⟨E, hE, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial V O
      (M := M.obj) ((finite_iff _ _).mp M.property) ht
    let N : SheafOfModules.{0} (ringSheaf D) := ⟨E, cartesian_isSheaf D E hE⟩
    exact ⟨⟨N, (finiteLocallyFreeCrystal_def D N).mpr ((finite_iff O _).mpr hE)⟩,
      ⟨ObjectProperty.isoMk _ e⟩⟩

end

end Restriction

section Whole

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)
  (D : (Label R × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The whole affine thickenings
as objects of the étale chart site in every simplicial degree. -/
@[expose] def wholeCharts : Index R ⥤ EtaleChart D where
  obj i := whole D i.toTower
  map f := wholeMap D (Index.toTowerMap f)
  map_id _ := by
    exact hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) rfl
  map_comp _ _ := by
    exact hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) rfl

section

private def forgetChart : EtaleChart D ⥤ Index R where
  obj W := ((towerIndex R).obj W.index).unop
  map f := Index.ofTowerMap f.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private def wholeAdj : forgetChart R D ⊣ wholeCharts R D where
  unit := {
    app W := W.toWhole
    naturality := by
      intro W Z f
      apply hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
      exact (Category.id_comp f.indices).trans (Category.comp_id f.indices).symm }
  counit := {
    app i := 𝟙 i
    naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components _ := Category.id_comp _
  right_triangle_components _ := by
    apply hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
    exact Category.id_comp _

end

/-- Restriction to whole charts is an equivalence. The inverse extends
the modules by base change to each affine étale W. -/
theorem wholeCharts_equivalence : (readCharts D (wholeCharts R D)).IsEquivalence :=
  readCharts_equivalence D _ _ (wholeAdj R D)

/-- The scalar extension identifying a crystal on an affine étale W with
its value on the whole thickening tensored up to the ring of W. -/
@[expose] def chartTensorIso (M : (finiteLocallyFreeCrystal D).FullSubcategory) (W : EtaleChart D) :
    (ModuleCat.extendScalars ((sections D).map W.toWhole.op).hom).obj
      (M.obj.val.obj (op (whole D W.index))) ≅ M.obj.val.obj (op W) :=
  cartIso ((finiteLocallyFreeCrystal_def D M.obj).mp M.property).1 W.toWhole.op

end Whole

section Sites

variable (X : SmSch)
local notation "RX" => etaleRings X
local notation "SiteB" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagram X))
local notation "SiteF" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagramF X))

/-- Restriction to whole B charts. -/
@[expose] def readB : SiteB ⥤ Crys RX :=
  readCharts (diagram X) (wholeCharts RX (diagram X))

/-- Restriction to the images of the whole B charts. These are whole
F charts presented by isomorphisms, with their rings in B coordinates. -/
@[expose] def readF : SiteF ⥤ Crys RX :=
  readCharts (diagramF X) (wholeCharts RX (diagram X) ⋙ change (diagramChange X))

theorem readB_equivalence : (readB X).IsEquivalence :=
  wholeCharts_equivalence RX (diagram X)

theorem readF_equivalence : (readF X).IsEquivalence := by
  let E := (change (diagramChange X)).asEquivalence
  exact readCharts_equivalence (diagramF X) _ _
    (E.symm.toAdjunction.comp (wholeAdj RX (diagram X)))

section

private def readAlongChange {A : Type} [CommRing A] {I : Type*} [Category.{0} I]
    {D D' : I ⥤ CommAlgCat.{0} A} (e : D ≅ D') {K : Type} [SmallCategory K]
    (V : K ⥤ EtaleChart D) :
    ((finiteLocallyFreeCrystal D').ι ⋙ SheafOfModules.pushforward (F := change e)
      (R := ringSheaf D') (S := ringSheaf D)
      ⟨Functor.whiskerRight (changeSections e).hom
        (forget₂ _ CommRingCat ⋙ forget₂ CommRingCat RingCat)⟩) ⋙
      (SheafOfModules.forget (ringSheaf D) ⋙
        PresheafOfModules.pushforward₀OfCommRingCat V (sections D)) ≅
    readCharts D' (V ⋙ change e) ⋙ (finiteCartesian (V.op ⋙ sections D)).ι :=
  Iso.refl _

private def liftReadIso {K L : Type*} [Category* K] [Category* L] (P : ObjectProperty L)
    (F G : K ⥤ P.FullSubcategory) (e : F ⋙ P.ι ≅ G ⋙ P.ι) : F ≅ G :=
  NatIso.ofComponents (fun M => P.isoMk (e.app M))
    (fun f => P.hom_ext (e.hom.naturality f))

end

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Restricting a changed crystal
to whole charts agrees with reading the F crystal in the common coordinates.
The comparison uses the given pushforward of module sheaves. -/
def readChange : changeCrystal X ⋙ readB X ≅ readF X := by
  refine liftReadIso (finiteCartesian (chartRings RX)) _ _ ?_
  let V := wholeCharts RX (diagram X)
  let T := SheafOfModules.forget (ringSheaf (diagram X)) ⋙
    PresheafOfModules.pushforward₀OfCommRingCat.{0} V (sections (diagram X))
  change (changeCrystal X ⋙ (finiteLocallyFreeCrystal (diagram X)).ι) ⋙ T ≅ _
  rw [changeCrystal_def]
  exact readAlongChange (diagramChange X) V

end Sites

section ChartChange

section

variable {K L : Type*} [Category* K] [Category* L] {V W : K ⥤ L}
  (e : V ≅ W) (O : Lᵒᵖ ⥤ RingCat.{0})

private def restrictComponent (M : PresheafOfModules.{0} O) (i : Kᵒᵖ) :
    M.obj (W.op.obj i) ≅
      (ModuleCat.restrictScalars (O.map (e.hom.app i.unop).op).hom).obj (M.obj (V.op.obj i)) := by
  let f := (e.hom.app i.unop).op
  haveI : IsIso (M.map f) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ((ConcreteCategory.isIso_iff_bijective (M.presheaf.map f)).mp inferInstance)
  exact asIso (M.map f)

private def restrictCongr :
    PresheafOfModules.pushforward₀.{0} W O ≅ PresheafOfModules.pushforward₀ V O ⋙
      PresheafOfModules.restrictScalars (Functor.whiskerRight (NatTrans.op e.hom) O) := by
  refine NatIso.ofComponents (fun M => PresheafOfModules.isoMk (restrictComponent e O M) ?_) ?_
  · intro i j f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := congrArg M.presheaf.map ((NatTrans.op e.hom).naturality f)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact ConcreteCategory.congr_hom h x
  · intro M N f
    apply PresheafOfModules.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (PresheafOfModules.naturality_apply f (e.hom.app i.unop).op x).symm

end

section

variable {A : Type} [CommRing A] {I : Type*} [Category.{0} I]
  {D D' : I ⥤ CommAlgCat.{0} A} (e : D ≅ D')

private def changedWhole (i : I) : (change e).obj (whole D i) ≅ whole D' i where
  hom := ⟨𝟙 i, CommRingCat.ofHom (e.inv.app i).hom.toRingHom, by
    change chartChange e.inv i ≫ 𝟙 _ = (𝟙 _ ≫ chartChange e.inv i) ≫ chartSchemeMap D' (𝟙 i)
    rw [chartSchemeMap_id, Category.id_comp]⟩
  inv := ⟨𝟙 i, CommRingCat.ofHom (e.hom.app i).hom.toRingHom, by
    change chartChange e.hom i ≫ 𝟙 _ ≫ chartChange e.inv i = 𝟙 _ ≫ chartSchemeMap D' (𝟙 i)
    rw [chartSchemeMap_id, Category.id_comp, Category.id_comp, chartChange_inv_comp]⟩
  hom_inv_id := Hom.ext (Category.id_comp _) (CommRingCat.hom_ext
    (RingHom.ext fun x => ConcreteCategory.congr_hom (e.hom_inv_id_app i) x))
  inv_hom_id := Hom.ext (Category.id_comp _) (CommRingCat.hom_ext
    (RingHom.ext fun x => ConcreteCategory.congr_hom (e.inv_hom_id_app i) x))

end

variable (X : SmSch)
local notation "RX" => etaleRings X

/-- The image of each whole B chart and the corresponding whole F chart
are isomorphic. The pullback of the forward map is the inverse of `quotG`. -/
def wholeChange : wholeCharts RX (diagram X) ⋙ change (diagramChange X) ≅
    wholeCharts RX (diagramF X) :=
  NatIso.ofComponents (fun i => changedWhole (diagramChange X) i.toTower) (by
    intro i j f
    apply hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
    exact (Category.id_comp (Index.toTowerMap f)).trans (Category.comp_id _).symm)

section

private def readAlongIso {A : Type} [CommRing A] {I : Type*} [Category.{0} I]
    (D : I ⥤ CommAlgCat.{0} A) {K : Type} [SmallCategory K]
    {V W : K ⥤ EtaleChart D} (e : V ≅ W)
    (φ : W.op ⋙ (ringSheaf D).obj ⟶ V.op ⋙ (ringSheaf D).obj)
    (h : φ = Functor.whiskerRight (NatTrans.op e.hom) (ringSheaf D).obj) :
    readCharts D W ⋙ (finiteCartesian (W.op ⋙ sections D)).ι ≅
      readCharts D V ⋙ (finiteCartesian (V.op ⋙ sections D)).ι ⋙
        PresheafOfModules.restrictScalars φ := by
  subst φ
  exact Functor.isoWhiskerLeft ((finiteLocallyFreeCrystal D).ι ⋙ SheafOfModules.forget _)
    (restrictCongr e (ringSheaf D).obj)

end

/-- On rings of sections the isomorphism of whole charts gives exactly
the inverse quotient maps used for the scalar action on families. -/
theorem wholeChange_scalars :
    Functor.whiskerRight (NatTrans.op (wholeChange X).hom) (ringSheaf (diagramF X)).obj =
      backScalars RX := by
  apply NatTrans.ext
  funext i
  rfl

/-- Reading on the actual F charts gives precisely the system obtained
by applying the inverse ring maps to the common coordinates. The indexing
functors on the two sides are the two legs of `wholeChange`. -/
def readFScalars :=
  readAlongIso (diagramF X) (wholeChange X) (backScalars RX) (wholeChange_scalars X).symm

end ChartChange

section Comparison

variable (X : SmSch)
local notation "RX" => etaleRings X
local notation "SiteB" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagram X))
local notation "SiteF" => ObjectProperty.FullSubcategory (finiteLocallyFreeCrystal (diagramF X))

/-- The equivalence of Proposition I.2.2.1.1, with its prescribed degree
zero and two-vertex comparisons. Both descriptions use the same choice. -/
@[expose] def stratificationEquiv : Crys RX ≌ Stratified RX :=
  (crystals_stratifications RX).choose

/-- The whole-chart equivalence for B. -/
@[expose] def chartsB : SiteB ≌ Crys RX :=
  @Functor.asEquivalence _ _ _ _ (readB X) (readB_equivalence X)

/-- The whole-chart equivalence for F, in common coordinates. -/
@[expose] def chartsF : SiteF ≌ Crys RX :=
  @Functor.asEquivalence _ _ _ _ (readF X) (readF_equivalence X)

/-- The equivalence with the previously constructed pushforward from F to B. -/
@[expose] def crystalChangeEquiv : SiteF ≌ SiteB :=
  @Functor.asEquivalence _ _ _ _ (changeCrystal X) (change_finite_locally_free_crystals X)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. Extend the B stratification
first to all diagonal degrees and then to affine étale charts. -/
@[expose] def toCrystalB : ConnPair RX ⥤ SiteB :=
  (ConnPair.toStratified RX ⋙ (stratificationEquiv X).inverse) ⋙ (chartsB X).inverse

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The F crystal obtained by
extending its stratification to the F site. -/
@[expose] def toCrystalF : ConnPairF X ⥤ SiteF :=
  (ConnPairF.toStratified X ⋙ (stratificationEquiv X).inverse) ⋙ (chartsF X).inverse

theorem toCrystalB_equivalence : (toCrystalB X).IsEquivalence := by
  have := (crystals_connections (R := RX)).1
  exact Functor.isEquivalence_trans (ConnPair.toStratified RX ⋙ (stratificationEquiv X).inverse)
    (chartsB X).inverse

theorem toCrystalF_equivalence : (toCrystalF X).IsEquivalence := by
  have := (crystals_connections (R := RX)).1
  have : (ConnPairF.toStratified X).IsEquivalence :=
    Functor.isEquivalence_trans (connChange X).inverse (ConnPair.toStratified RX)
  exact Functor.isEquivalence_trans (ConnPairF.toStratified X ⋙ (stratificationEquiv X).inverse)
    (chartsF X).inverse

section

private def inverseStratificationSystem :
    (stratificationEquiv X).inverse ⋙ Crys.toPresheaf RX ⋙ degZero RX ≅
      Stratified.forgetM (R := RX) :=
  let E := stratificationEquiv X
  let e := (crystals_stratifications RX).choose_spec.2.choose
  Functor.isoWhiskerLeft E.inverse e.symm ≪≫ E.invFunIdAssoc Stratified.forgetM

private def wholeSystem {K L : Type*} [Category* K] [Category* L]
    (F : K ⥤ Stratified RX) (E : L ≌ Crys RX) :
    ((F ⋙ (stratificationEquiv X).inverse) ⋙ E.inverse) ⋙
        E.functor ⋙ Crys.toPresheaf RX ⋙ degZero RX ≅ F ⋙ Stratified.forgetM :=
  Functor.isoWhiskerLeft (F ⋙ (stratificationEquiv X).inverse)
    (E.invFunIdAssoc (Crys.toPresheaf RX ⋙ degZero RX)) ≪≫
      Functor.isoWhiskerLeft F (inverseStratificationSystem X)

end

/-- The B crystal on degree zero whole charts gives back its original system. -/
def toCrystalB_system :
    toCrystalB X ⋙ readB X ⋙ Crys.toPresheaf RX ⋙ degZero RX ≅
      ConnPair.toStratified RX ⋙ Stratified.forgetM :=
  wholeSystem X (ConnPair.toStratified RX) (chartsB X)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Read the F crystal on the
whole charts in common coordinates and restore the F action in degree
zero. This recovers the given F system naturally in all chart maps,
precision changes and horizontal morphisms. The comparison with the
identity charts of F in every degree is `readFScalars`. -/
def toCrystalF_system :
    (toCrystalF X ⋙ readF X ⋙ Crys.toPresheaf RX ⋙ degZero RX) ⋙ systemFChange RX ≅
      (ConnPairF.toStratified X ⋙ Stratified.forgetM) ⋙ systemFChange RX :=
  Functor.isoWhiskerRight (wholeSystem X (ConnPairF.toStratified X) (chartsF X)) (systemFChange RX)

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. Change of connection
commutes with extension to crystals. The site pushforward `changeCrystal`
goes from F to B, so the B to F direction uses its inverse. -/
def changeSquare :
    (connChange X).functor ⋙ toCrystalF X ≅
      toCrystalB X ⋙ (crystalChangeEquiv X).inverse := by
  let L := ConnPair.toStratified RX ⋙ (stratificationEquiv X).inverse
  let e := Iso.isoInverseOfIsoFunctor (G := chartsF X)
    (G' := (crystalChangeEquiv X).trans (chartsB X)) (readChange X).symm
  exact Functor.isoWhiskerLeft L e ≪≫
    (Functor.associator L (chartsB X).inverse (crystalChangeEquiv X).inverse).symm

/-- The square in the direction of the given functor on module sheaves. -/
def changeSquare_pushforward :
    ((connChange X).functor ⋙ toCrystalF X) ⋙ changeCrystal X ≅ toCrystalB X :=
  Iso.compInverseIso (H := (crystalChangeEquiv X).symm) (changeSquare X)

end Comparison

end Masullo.Complete.Globalisation
