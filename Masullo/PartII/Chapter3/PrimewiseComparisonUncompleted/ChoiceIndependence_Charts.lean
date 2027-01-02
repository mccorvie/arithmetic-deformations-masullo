module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.Adams
public import Mathlib.CategoryTheory.Category.ULift
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestNaturality

/-!
# Independence of the charts, the generators and the fractions

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. The map (II.3.7.1.8) evaluates prismatic
cochains on marked Adams envelopes. We compare two systems of marked envelopes, for either
choice of fractions, and the evaluations on two presentations of étale charts. The comparisons
are induced by maps of cosimplicial commutative algebras.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section

private theorem symm_trans_eq {C : Type*} [Category* C] {S T U : C} {a : S ≅ T} {b : S ≅ U}
    {t : T ≅ U} (h : a.hom ≫ t.hom = b.hom) : a.symm ≪≫ b = t :=
  Iso.ext ((Iso.inv_comp_eq a).mpr h.symm)

private theorem symm_trans_trans {C : Type*} [Category* C] {S T U V : C} (a : S ≅ T) (b : S ≅ U)
    (c : S ≅ V) : (a.symm ≪≫ b) ≪≫ b.symm ≪≫ c = a.symm ≪≫ c := by
  rw [Iso.trans_assoc, Iso.self_symm_id_assoc]

private theorem comp_square {C : Type*} [Category* C] {S T U V : C} (a : S ⟶ T) {b : T ⟶ U}
    {c : U ⟶ V} {d : T ⟶ V} (h : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d := by
  rw [Category.assoc, h]

private theorem cancel_middle {C : Type*} [Category* C] {S T U V : C} (a : S ≅ T) (e : U ≅ T)
    (b : T ⟶ V) : (a ≪≫ e.symm).hom ≫ e.hom ≫ b = a.hom ≫ b := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end

section Systems

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : AllOrders.Normalized G}
  {k k₁ k₂ k₃ : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N}

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)
local notation "E" => PrismTest.rings (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The cosimplicial `B`-algebra of cochains on an
arbitrary system of marked envelopes. -/
@[expose] def chartAlgebra (M : MarkedCharts f N k p J) : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (M.test ⋙ E)

/-- Evaluation of test cochains on a system of marked envelopes. -/
@[expose] def evaluateCharts (M : MarkedCharts f N k p J) : replacement E ⟶ chartAlgebra M :=
  evaluateStrings E M.test

/-- The map on cochains induced by an isomorphism of systems of marked envelopes. -/
@[expose] def chartAlgebraIso {M : MarkedCharts f N k₁ p J} {M' : MarkedCharts f N k₂ p J}
    (ρ : M.test ≅ M'.test) : chartAlgebra M ≅ chartAlgebra M' :=
  (replacement_change (Functor.isoWhiskerRight ρ E)).choose

/-- The isomorphism acts on the coefficient at the last vertex of a string of charts. -/
theorem chartAlgebraIso_apply {M : MarkedCharts f N k₁ p J} {M' : MarkedCharts f N k₂ p J}
    (ρ : M.test ≅ M'.test) (a : SimplexCategory) (x : (chartAlgebra M).obj a)
    (s : Fin (a.len + 1) ⥤ Masullo.PartII.Chapter2.Chart f × SimplexCategory) :
    ((chartAlgebraIso ρ).hom.app a).hom x s =
      (PrismTest.Hom.ring (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x s) :=
  (replacement_change (Functor.isoWhiskerRight ρ E)).choose_spec a x s

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation on two systems of marked envelopes
agrees after any identification of the systems. -/
theorem evaluateCharts_change {M : MarkedCharts f N k₁ p J} {M' : MarkedCharts f N k₂ p J}
    (ρ : M.test ≅ M'.test) :
    (TC).map (evaluateCharts M) ≫ (TC).map (chartAlgebraIso ρ).hom =
      (TC).map (evaluateCharts M') := by
  rw [← Functor.map_comp]
  exact evaluateStrings_iso E M.test M'.test ρ _ fun a x s =>
    chartAlgebraIso_apply ρ a (((evaluateCharts M).app a).hom x) s

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation on any system of marked envelopes is
an equivalence. -/
theorem evaluateCharts_isIso [Smooth f] (M : MarkedCharts f N k p J) :
    IsIso ((TC).map (evaluateCharts M)) := by
  obtain ⟨ρ⟩ := marked_choices_iso f N k p J (markedCharts f N k p J) k M
  have h : IsIso ((TC).map (evaluateCharts (markedCharts f N k p J))) :=
    alphaAlgebra_isIso f N k p J
  rw [← evaluateCharts_change ρ]
  exact IsIso.comp_isIso' h ((TC).mapIso (chartAlgebraIso ρ)).isIso_hom

variable [Fact p.val.Prime]

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.6), p. 202. The comparison over `B`
computed with an arbitrary system of marked envelopes. -/
@[expose] def alphaCharts [Smooth f] (M : MarkedCharts f N k p J) :
    RGammaDelta (completedBP p J.normalization)
      (adamsOver p J.normalization (J.structureMap f)) ≅ (TC).obj (chartAlgebra M) :=
  formerSectionsToTotal (J.structureMap f) J.normalization p ≪≫
    @asIso _ _ _ _ ((TC).map (evaluateCharts M)) (evaluateCharts_isIso M)

variable (f N k p J) in
/-- The comparison `adamsAlphaB` is the one computed with the chosen system. -/
theorem alphaCharts_markedCharts [Smooth f] :
    alphaCharts (markedCharts f N k p J) = adamsAlphaB f N k p J :=
  Iso.ext ((cancel_middle _ (testTotal_exists f N p J).choose _).symm.trans
    (adamsAlphaB_via_total f N k p J (testTotal_exists f N p J).choose))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identification of the targets for
two systems of marked envelopes, possibly with different fractions. -/
@[expose] def chartTransition [Smooth f] (M : MarkedCharts f N k₁ p J)
    (M' : MarkedCharts f N k₂ p J) :
    (TC).obj (chartAlgebra M) ≅ (TC).obj (chartAlgebra M') :=
  (alphaCharts M).symm ≪≫ alphaCharts M'

/-- The comparisons for two systems correspond under the canonical identification. -/
theorem alphaCharts_transition [Smooth f] (M : MarkedCharts f N k₁ p J)
    (M' : MarkedCharts f N k₂ p J) :
    alphaCharts M ≪≫ chartTransition M M' = alphaCharts M' :=
  Iso.self_symm_id_assoc _ _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Every isomorphism of the systems of marked
envelopes induces the canonical identification. In particular the latter is induced by an
isomorphism of cosimplicial commutative `B`-algebras. -/
theorem chartTransition_eq [Smooth f] {M : MarkedCharts f N k₁ p J}
    {M' : MarkedCharts f N k₂ p J} (ρ : M.test ≅ M'.test) :
    chartTransition M M' = (TC).mapIso (chartAlgebraIso ρ) :=
  symm_trans_eq (comp_square _ (evaluateCharts_change ρ))

theorem chartTransition_refl [Smooth f] (M : MarkedCharts f N k p J) :
    chartTransition M M = Iso.refl _ :=
  Iso.symm_self_id _

theorem chartTransition_trans [Smooth f] (M₁ : MarkedCharts f N k₁ p J)
    (M₂ : MarkedCharts f N k₂ p J) (M₃ : MarkedCharts f N k₃ p J) :
    chartTransition M₁ M₂ ≪≫ chartTransition M₂ M₃ = chartTransition M₁ M₃ :=
  symm_trans_trans _ _ _

/-- The canonical identification preserves the units over `B`. -/
theorem chartTransition_unit [Smooth f] (M : MarkedCharts f N k₁ p J)
    (M' : MarkedCharts f N k₂ p J) :
    totalUnit (chartAlgebra M) ≫ (chartTransition M M').hom = totalUnit (chartAlgebra M') := by
  obtain ⟨ρ⟩ := marked_choices_iso f N k₁ p J M k₂ M'
  rw [chartTransition_eq ρ]
  exact totalUnit_map _

end Systems

section SingleChart

variable {R : Type u} [CommRing R] {I J : Type (u + 1)} [SmallCategory I] [SmallCategory J]

/-- Evaluation of cochains on the strings coming from a functor of small categories. -/
@[expose] def evaluateAlong (F : J ⥤ CommAlgCat.{u} R) (v : I ⥤ J) :
    replacement F ⟶ replacement (v ⋙ F) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ v)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- A natural transformation of coefficients acts on the value at the last vertex. -/
@[expose] def changeCoefficients {F F' : I ⥤ CommAlgCat.{u} R} (η : F ⟶ F') :
    replacement F ⟶ replacement F' where
  app a := CommAlgCat.ofHom
    { toFun := fun x s => (η.app (s.obj (Fin.last a.len))).hom (x s)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    let h := s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))
    exact congrArg (fun g => CommAlgCat.Hom.hom g (x (θ.toOrderHom.toFunctor ⋙ s)))
      (η.naturality h)

/-- Evaluation along two functors related by a natural transformation. -/
theorem evaluateAlong_change (F : J ⥤ CommAlgCat.{u} R) {v w : I ⥤ J} (η : v ⟶ w) :
    (total R).map (evaluateAlong F v) ≫
        (total R).map (changeCoefficients (Functor.whiskerRight η F)) =
      (total R).map (evaluateAlong F w) := by
  rw [← Functor.map_comp]
  exact TestNaturality.total_eq F η _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end SingleChart

section Generators

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N}
  (M : MarkedCharts f N k p J)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)
local notation "E" => PrismTest.rings (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f

/-- The simplicial degrees on a fixed presentation `(U, V)` of an étale chart. -/
@[expose] def degreesOf (C : ℭ) : AsSmall.{u + 1} SimplexCategory ⥤ ℭ × SimplexCategory :=
  AsSmall.down ⋙ Prod.sectR C SimplexCategory

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The cosimplicial bounded prism `B^•` of one
presentation `(U, V)`, with its marked points (II.3.7.1.7). -/
@[expose] def singleChart (C : ℭ) :
    AsSmall.{u + 1} SimplexCategory ⥤ PrismTest (J.structureMap f) J.normalization p :=
  degreesOf C ⋙ M.test

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A morphism of presentations, which may enlarge the
set of generators and restrict the étale chart, acts on the marked prisms by the substitutions
on the variables. -/
@[expose] def singleChartMap {C C₁ : ℭ} (g : C ⟶ C₁) : singleChart M C ⟶ singleChart M C₁ where
  app a := M.test.map ((g, 𝟙 _) : (C, AsSmall.down.obj a) ⟶ (C₁, AsSmall.down.obj a))
  naturality a b θ := by
    refine (M.test.map_comp _ _).symm.trans ((congrArg M.test.map ?_).trans (M.test.map_comp _ _))
    exact Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The cochains on the cosimplicial prism of one presentation. -/
@[expose] def singleChartAlgebra (C : ℭ) : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (singleChart M C ⋙ E)

/-- The map of cochains induced by a morphism of presentations. -/
@[expose] def singleChartAlgebraMap {C C₁ : ℭ} (g : C ⟶ C₁) :
    singleChartAlgebra M C ⟶ singleChartAlgebra M C₁ :=
  changeCoefficients (Functor.whiskerRight (singleChartMap M g) E)

/-- Restriction of the cochains on all charts to one presentation. -/
@[expose] def restrictToChart (C : ℭ) : chartAlgebra M ⟶ singleChartAlgebra M C where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ degreesOf C)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

variable [Fact p.val.Prime]

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.8), p. 202. The evaluation map
`α_{U,V}` on one presentation. -/
@[expose] def alphaChart (C : ℭ) :
    RGammaDelta (completedBP p J.normalization)
      (adamsOver p J.normalization (J.structureMap f)) ⟶ (TC).obj (singleChartAlgebra M C) :=
  (formerSectionsToTotal (J.structureMap f) J.normalization p).hom ≫
    (TC).map (evaluateAlong E (singleChart M C))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The comparison induces `α_{U,V}` on every
presentation of an étale chart. -/
theorem alphaCharts_restrict [Smooth f] (C : ℭ) :
    (alphaCharts M).hom ≫ (TC).map (restrictToChart M C) = alphaChart M C :=
  comp_square _ ((TC).map_comp (evaluateCharts M) (restrictToChart M C)).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The maps `α_{U,V}` commute with the
substitutions on changing `V` and with étale restriction of `U`. -/
theorem alphaChart_natural {C C₁ : ℭ} (g : C ⟶ C₁) :
    alphaChart M C ≫ (TC).map (singleChartAlgebraMap M g) = alphaChart M C₁ :=
  comp_square _ (evaluateAlong_change E (singleChartMap M g))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. Two presentations give the same map after
passing to any common refinement. In particular the generators and the substitutions do not
affect the comparison. -/
theorem alphaChart_independent {C C₁ C₂ : ℭ} (g : C ⟶ C₂) (h : C₁ ⟶ C₂) :
    alphaChart M C ≫ (TC).map (singleChartAlgebraMap M g) =
      alphaChart M C₁ ≫ (TC).map (singleChartAlgebraMap M h) :=
  (alphaChart_natural M g).trans (alphaChart_natural M h).symm

omit [Fact p.val.Prime] in
/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.7), p. 202. The marked point is
determined by the substitutions. A ring map with values `φₚ(x)` on polynomial lifts `x` is the
residue map of the system, so the choice of the lifts does not matter. -/
theorem mark_unique (i : ℭ × SimplexCategory)
    (φ : i.1.U.left.unop →+* (M.test.obj i).ring ⧸ cartierIdeal J.prism p (M.test.obj i).ring)
    (h : ∀ x, φ (i.1.evaluation i.2.len x) =
      Ideal.Quotient.mk _ (M.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x))) :
    φ = M.mark i := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := chart_evaluation_surjective f i y
  exact (h x).trans (M.residue i x).symm

end Generators

end Masullo.ADIV.PrimewiseComparisonUncompleted
