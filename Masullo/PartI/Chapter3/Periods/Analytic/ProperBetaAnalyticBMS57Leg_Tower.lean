module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Sections
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Tower_Imports

/-!
# The Milnor calculation on injective complexes of towers of modules

The inverse limit is computed degreewise. The split surjectivity of the
transition maps makes this strict limit a derived limit with its prescribed
projections. Finiteness in the preceding degree kills the Milnor kernel.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
attribute [local instance] HasDerivedCategory.standard

-- The injective tower argument of CrystalCohomologyFunctor_Limit.
/-- An injective inverse system has split surjective transition maps. -/
theorem towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

variable {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)
local notation "L" => (lim : (ℕᵒᵖ ⥤ M) ⥤ M)
local notation "H(" i ")" => DerivedCategory.homologyFunctor M i

local instance additiveTowerLimit : (L).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Degreewise limit of a complex of towers, viewed as a cone of complexes. -/
@[expose] def projectionsCone (K : CochainComplex (ℕᵒᵖ ⥤ M) ℤ) : Cone K.asFunctor where
  pt := ((L).mapHomologicalComplex (.up ℤ)).obj K
  π :=
    { app := fun j => { f := fun i => limit.π (K.X i) j
                        comm' := fun i i' _ => (limMap_π (K.d i i') j).symm }
      naturality := fun _ _ f => (Category.id_comp _).trans
        (HomologicalComplex.hom_ext _ _ fun i => (limit.w (K.X i) f).symm) }

/-- The componentwise projections exhibit the limit in complexes. -/
def projectionsIsLimit (K : CochainComplex (ℕᵒᵖ ⥤ M) ℤ) :
    IsLimit (projectionsCone K) :=
  HomologicalComplex.isLimitOfEval _ _ fun i =>
    IsLimit.ofIsoLimit (limit.isLimit (K.X i)) (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)

private def elem (X : M) : (ModuleCat.of A A ⟶ X) ≃ X where
  toFun f := f 1
  invFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton A _ x)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x • f (1 : A) = f x
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv x := one_smul A x

local notation "freeA" => ModuleCat.of A A
local notation "src(" i ")" => Functor.obj (singleFunctor M i) freeA

private def corep (i : ℤ) (Y : DerivedCategory M) :
    (src(i) ⟶ Y) ≃ (H(i)).obj Y :=
  (homologyFromSingleAddEquiv freeA Y i).toEquiv.trans (elem _)

private theorem corep_comp (i : ℤ) {X Y : DerivedCategory M} (f : src(i) ⟶ X) (g : X ⟶ Y) :
    corep i Y (f ≫ g) = (H(i)).map g (corep i X f) := by
  change elem _ (homologyFromSingleAddEquiv freeA Y i (f ≫ g)) = _
  rw [homologyFromSingleAddEquiv_comp]
  rfl

private theorem milnorLift (X : ℕ → DerivedCategory M) (t : ∀ k, X (k+1) ⟶ X k)
    (m : ProperBeta.Milnor t) (i : ℤ) (hf : ∀ k, Finite ((H(i-1)).obj (X k)))
    (y : ∀ k, (H(i)).obj (X k)) (hy : ∀ k, (H(i)).map (t k) (y (k+1)) = y k) :
    ∃! x, ∀ k, (H(i)).map (m.π k) x = y k := by
  let z (k : ℕ) := (corep i (X k)).symm (y k)
  have hz (k : ℕ) : z (k+1) ≫ t k = z k := by
    apply (corep i _).injective
    rw [corep_comp]
    simp only [z, Equiv.apply_symm_apply, hy]
  have fin (k : ℕ) : Finite ((src(i))⟦(1 : ℤ)⟧ ⟶ X k) := by
    let e := ((singleFunctors M).shiftIso 1 (i-1) i (by omega)).app freeA
    exact Finite.of_injective _ ((e.homCongr (Iso.refl (X k))).trans
      (corep (i-1) (X k))).injective
  obtain ⟨x,hx⟩ := m.lift z hz
  refine ⟨corep i m.obj x, fun k => ?_, fun w hw => ?_⟩
  · rw [← corep_comp, hx]
    exact Equiv.apply_symm_apply _ _
  · apply (corep i m.obj).symm.injective
    rw [Equiv.symm_apply_apply]
    refine m.ext fin ?_
    intro k
    apply (corep i _).injective
    rw [corep_comp, Equiv.apply_symm_apply, hw, hx]
    exact (Equiv.apply_symm_apply _ _).symm

open CountableMilnorTower
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- A compatible sequence at the finite stages of an injective tower
complex has a unique preimage in cohomology of the strict limit. -/
theorem injectiveTowerLift (K : CochainComplex (ℕᵒᵖ ⥤ M) ℤ)
    (hK : ∀ i, Injective (K.X i)) (i : ℤ)
    (h : ∀ k : ℕ, Finite ((H(i-1)).obj (Q.obj (K.asFunctor.obj (op k)))))
    (y : ∀ n : ℕ, (H(i)).obj (Q.obj (K.asFunctor.obj (op n))))
    (hy : ∀ n, (H(i)).map (Q.map (K.asFunctor.map (homOfLE (Nat.le_succ n)).op))
      (y (n+1)) = y n) :
    ∃! x : (H(i)).obj (Q.obj (projectionsCone K).pt), ∀ n : ℕ, (H(i)).map (Q.map ((projectionsCone K).π.app (op n))) x = y n := by
  have : ∀ n : ℕ, Epi (K.asFunctor.map (homOfLE (Nat.le_succ n)).op) := by
    intro n
    apply HomologicalComplex.epi_of_epi_f
    intro j
    have := towerInjectiveTransition (K.X j) n
    exact inferInstanceAs (Epi ((K.X j).map (homOfLE (Nat.le_succ n)).op))
  let F := K.asFunctor
  let X := fun n : ℕ => Q.obj (F.obj (op n))
  let t := fun n : ℕ => Q.map (F.map (homOfLE (Nat.le_succ n)).op)
  obtain ⟨δ,hδ⟩ := map_quasiIso_and_milnor_triangle.2 F
  let m : ProperBeta.Milnor (X := X) t :=
    { obj := Q.obj (countableMilnorFunctor.obj F)
      proj := Pi.lift fun n => Q.map ((CountableMilnorTower.projection n).app F)
      δ := δ
      distinguished := hδ }
  let a := TowerAugmentation.ofCone (projectionsCone K)
  have hqa : QuasiIso a.augmentationMap := quasiIso_augmentationMap_ofCone _ (projectionsIsLimit K)
  have : IsIso (Q.map a.augmentationMap) := (isIso_Q_map_iff_quasiIso _ _).mpr hqa
  let e' := asIso (Q.map a.augmentationMap)
  let e : Q.obj (projectionsCone K).pt ≅ m.obj := e'
  have he (n : ℕ) : e.hom ≫ m.π n = Q.map ((projectionsCone K).π.app (op n)) := by
    change Q.map a.augmentationMap ≫ (Pi.lift fun j =>
      Q.map ((CountableMilnorTower.projection j).app F)) ≫ Pi.π X n = _
    erw [Pi.lift_comp_π, ← Q.map_comp, TowerAugmentation.augmentationMap_projection]
    rfl
  obtain ⟨x,hx,huniq⟩ := milnorLift X t m i h y hy
  refine ⟨(H(i)).map e.inv x, fun n => ?_, fun z hz => ?_⟩
  · erw [← he, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id_assoc]
    exact hx n
  · have hn : (H(i)).map e.hom z = x := by
      refine huniq _ fun n => ?_
      erw [← ConcreteCategory.comp_apply, ← Functor.map_comp, he]
      exact hz n
    erw [← hn, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.hom_inv_id,
      (H(i)).map_id, ConcreteCategory.id_apply]

end Masullo.Complete.BettiLattices.ProperBetaBMS57
