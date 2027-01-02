module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Evaluate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Charts

/-!
# The functorial value of the sheaf-level fixed points on charts with nerves

Complete, Theorem II.3.8.4.1, p. 211. On a model `V` over `X` whose tests have a nerve `N`, the value
of `fixedPresheaf P X r` is the fibre of `1 - ψ` on the localized alternating complex of `N`. Here
this is an explicit isomorphism `chartComparison`, given by a roof of maps of complexes. It is
natural for all maps of charts with nerves, and compatible with reduction of the coefficients.

The base prism is bounded with bijective Frobenius and is otherwise arbitrary.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex
open ComplexShape (embeddingUpNat)

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal NearbyCech
open TauCeti

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

local notation "A" => P.obj.carrier
local notation "𝒥" => flatTopology P X
local notation "𝒪" => deltaO P X
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)

/-- The twist of sheaves of modules by the lifted Frobenius. -/
@[expose] def frobTwist : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A)) ⥤
    Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A)) :=
  sheafCompose 𝒥 (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P))

local notation "𝒯" => frobTwist P X

instance instFrobTwistAdditive : (frobTwist P X).Additive := instTwistNearbyAdd 𝒥 (liftedFrobenius P)

instance instFrobTwistLim : PreservesFiniteLimits (frobTwist P X) :=
  instTwistNearbyLim 𝒥 (liftedFrobenius P)

instance instFrobTwistColim : PreservesFiniteColimits (frobTwist P X) :=
  instTwistNearbyColim 𝒥 (liftedFrobenius P)

/-- Evaluation of presheaves on a model over `X`. -/
@[expose] def evalAt (V : AsSmall.{u+1} (Over X)) :
    ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤ AddCommGrpCat.{u+1} :=
  (evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj (op V)

instance instEvalAtAdditive (V : AsSmall.{u+1} (Over X)) : (evalAt P X V).Additive where
  map_add := by intros; rfl

section Chart

variable (V : AsSmall.{u+1} (Over X)) (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ)

/-- The alternating complexes of sheaves on the nerve, with Laurent coefficients. -/
@[expose] def chartModel : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A)) ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ :=
  chartCochains 𝒥 (modelTests P X V) N ℒ

instance instChartModelAdditive : (chartModel P X V N).Additive :=
  inferInstanceAs (chartCochains 𝒥 (modelTests P X V) N ℒ).Additive

/-- The semilinear action on the alternating complexes. -/
@[expose] def chartAction : 𝒯 ⋙ chartModel P X V N ⟶ chartModel P X V N :=
  chartCochainUntwist 𝒥 (modelTests P X V) N (liftedFrobenius P) (laurentUntwist P)

/-- The augmentation by the value of the Laurent presheaf. -/
@[expose] def chartUnit : (𝒢 ⋙ evalAt P X V) ⋙ single _ (.up ℤ) 0 ⟶ chartModel P X V N :=
  nerveAugmentation 𝒥 (modelTests P X V) N ℒ

theorem chartUnit_action (M : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) :
    (chartUnit P X V N).app ((𝒯).obj M) ≫ (chartAction P X V N).app M =
      (single _ (.up ℤ) 0).map ((evalUntwist (evalAt P X V) 𝓊).app M) ≫ (chartUnit P X V N).app M :=
  nerveAugmentation_untwist 𝒥 (modelTests P X V) N (liftedFrobenius P) (laurentUntwist P) M

theorem semilinearEnd_chart : semilinearEnd (chartModel P X V N) (chartAction P X V N) (deltaOFrob P X) =
    laurentCechFrobenius P X V N := rfl

/-- The structure sheaf, its Frobenius and the two injective resolutions in `fixedPresheaf`. -/
theorem fixedPresheaf_eq (r : ℕ+) : fixedPresheaf P X r = finiteFibre (p ^ r.val)
    (extendMap (fixedDifferential 𝒯 (InjectiveResolution.of 𝒪) (InjectiveResolution.of ((𝒯).obj 𝒪))
      𝒢 𝓊 (deltaOFrob P X)) embeddingUpNat) := rfl

end Chart

section Acyclic

variable (V : AsSmall.{u+1} (Over X)) {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}

local notation "I₀" => InjectiveResolution.of 𝒪
local notation "I₁" => InjectiveResolution.of (Functor.obj 𝒯 𝒪)

private theorem injective_twist (hp : DeltaRing.IsPerfect p A)
    (Y : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) (hY : Injective Y) : Injective ((𝒯).obj Y) := by
  have hσ : Function.Bijective (liftedFrobenius P) :=
    ULift.ringEquiv.symm.bijective.comp (hp.bijective.comp ULift.ringEquiv.bijective)
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u+1} (RingEquiv.ofBijective _ hσ)
  exact (Sheaf.adjunction 𝒥 e.symm.toAdjunction).map_injective Y hY

private theorem quasiIso_twisted (c : (Site P (ULift.down V).left)ᵒᵖ) :
    QuasiIso (((NearbyCech.chartValue 𝒥 (modelTests P X V) c).mapHomologicalComplex (.up ℕ)).map
      (twistedAugmentation 𝒯 (I₀).ι)) := by
  let E := NearbyCech.chartValue (R := ULift.{u+1} A) 𝒥 (modelTests P X V) c
  let U := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
  have h₁ := quasiIso_structure_value P X V I₀ c
  have h₂ : QuasiIso ((U.mapHomologicalComplex (.up ℕ)).map
      ((E.mapHomologicalComplex (.up ℕ)).map (I₀).ι)) := quasiIso_map_of_preservesHomology _ _
  have h₃ : QuasiIso ((E.mapHomologicalComplex (.up ℕ)).map
      (((𝒯).mapHomologicalComplex (.up ℕ)).map (I₀).ι)) := h₂
  unfold twistedAugmentation
  rw [Functor.map_comp]
  exact (quasiIso_iff_comp_left _ _).mpr h₃

private theorem quasiIso_twist_resolution (hp : DeltaRing.IsPerfect p A)
    (c : (Site P (ULift.down V).left)ᵒᵖ) :
    QuasiIso (((NearbyCech.chartValue 𝒥 (modelTests P X V) c).mapHomologicalComplex (.up ℕ)).map (I₁).ι) := by
  have h₁ := quasiIso_twisted P X V c
  have h₂ := quasiIso_twistComparison 𝒯 (injective_twist P X hp) I₀ I₁
    (NearbyCech.chartValue 𝒥 (modelTests P X V) c)
  have e : twistedAugmentation 𝒯 (I₀).ι ≫ twistComparison 𝒯 I₀ I₁ = (I₁).ι :=
    twistComparison_comm 𝒯 I₀ I₁
  rw [← e, Functor.map_comp]
  exact quasiIso_comp _ _

private theorem quasiIso_rows (hN : IsNerve N)
    (K : CochainComplex (Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) ℕ)
    (hK : ∀ n, Injective (K.X n)) : QuasiIso (rowComparison (chartUnit P X V N) K) :=
  quasiIso_rowComparison (chartCochains_neg 𝒥 (modelTests P X V) N ℒ) _ K fun n =>
    quasiIso_nerveAugmentation 𝒥 (modelTests P X V) ℒ hN _ (injective_chartDiagram P X V _ _ (hK n))

private theorem quasiIso_columns {M : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))}
    {K : CochainComplex (Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) ℕ}
    (ι : (CochainComplex.single₀ _).obj M ⟶ K)
    (hι : ∀ c, QuasiIso (((NearbyCech.chartValue 𝒥 (modelTests P X V) c).mapHomologicalComplex (.up ℕ)).map ι)) :
    QuasiIso (columnComparison (chartModel P X V N) ι) :=
  quasiIso_columnComparison (chartCochains_neg 𝒥 (modelTests P X V) N ℒ) _
    (quasiIso_chartColumn 𝒥 (modelTests P X V) N ℒ _ hι)

/-- The value of the presheaf of fixed points on a model over `X`. -/
@[expose] def presheafValue (V : AsSmall.{u+1} (Over X)) (r : ℕ+) :
    CochainComplex AddCommGrpCat.{u+1} ℤ :=
  ((evalAt P X V).mapHomologicalComplex (.up ℤ)).obj (fixedPresheaf P X r)

/-- The fibre of `1 - ψ` modulo `pʳ` on the localized alternating complex of a nerve. -/
@[expose] def cechFibre (V : AsSmall.{u+1} (Over X))
    (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ) (r : ℕ+) :
    CochainComplex AddCommGrpCat.{u+1} ℤ :=
  finiteFibre (p ^ r.val) (𝟙 _ - laurentCechFrobenius P X V N)

/-- The middle term of the roof on a chart. -/
@[expose] def chartMiddle (V : AsSmall.{u+1} (Over X))
    (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ) (r : ℕ+) :
    CochainComplex AddCommGrpCat.{u+1} ℤ :=
  finiteFibre (p ^ r.val) (totalDifferential (chartModel P X V N) (chartAction P X V N)
    (deltaOFrob P X) I₀ I₁)

variable (N) in
/-- The left leg of the roof on a chart, from the value of the fixed points. -/
@[expose] def chartLeft (r : ℕ+) : presheafValue P X V r ⟶ chartMiddle P X V N r :=
  fixedValue (evalAt P X V) 𝓊 (deltaOFrob P X) I₀ I₁ (p ^ r.val) ≫
    roofLeft (chartUnit P X V N) (evalUntwist (evalAt P X V) 𝓊) (chartAction P X V N)
      (deltaOFrob P X) I₀ I₁ (chartUnit_action P X V N) (p ^ r.val)

variable (N) in
/-- The right leg of the roof on a chart, from the fibre of `1 - ψ` on the alternating complex. -/
@[expose] def chartRight (r : ℕ+) : cechFibre P X V N r ⟶ chartMiddle P X V N r :=
  roofRight (chartAction P X V N) (deltaOFrob P X) I₀ I₁ (p ^ r.val)

theorem quasiIso_chartLeft (hp : DeltaRing.IsPerfect p A) (hN : IsNerve N) (r : ℕ+) :
    QuasiIso (chartLeft P X V N r) := by
  have h₁ := quasiIso_fixedValue (evalAt P X V) 𝓊 (deltaOFrob P X) I₀ I₁ (p ^ r.val)
  have h₂ := quasiIso_roofLeft (chartUnit P X V N) (evalUntwist (evalAt P X V) 𝓊)
    (chartAction P X V N) (deltaOFrob P X) I₀ I₁ (chartUnit_action P X V N) (p ^ r.val)
    (quasiIso_rows P X V hN _ (I₀).injective)
    (quasiIso_rows P X V hN _ fun n => injective_twist P X hp _ ((I₀).injective n))
    (quasiIso_rows P X V hN _ (I₁).injective)
  exact quasiIso_comp (hφ := h₁) (hφ' := h₂) _ _

theorem quasiIso_chartRight (hp : DeltaRing.IsPerfect p A) (r : ℕ+) :
    QuasiIso (chartRight P X V N r) :=
  quasiIso_roofRight (chartAction P X V N) (deltaOFrob P X) I₀ I₁ (p ^ r.val)
    (quasiIso_columns P X V _ (quasiIso_structure_value P X V I₀))
    (quasiIso_columns P X V _ (quasiIso_twisted P X V))
    (quasiIso_columns P X V _ (quasiIso_twist_resolution P X V hp))

end Acyclic

section Comparison

/-- Restriction of the value of the presheaf of fixed points. -/
@[expose] def presheafRestriction {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V) (r : ℕ+) :
    presheafValue P X V r ⟶ presheafValue P X V' r :=
  (NatTrans.mapHomologicalComplex ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ
    AddCommGrpCat.{u+1}).map f.op) (.up ℤ)).app (fixedPresheaf P X r)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The value of the sheaf-level fixed points on a chart
with a nerve, by an explicit roof. This refines `nonempty_fixedPresheaf_value`. -/
def chartComparison (hp : DeltaRing.IsPerfect p A) (V : AsSmall.{u+1} (Over X))
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ} (hN : IsNerve N) (r : ℕ+) :
    DerivedCategory.Q.obj (presheafValue P X V r) ≅
      DerivedCategory.Q.obj (cechFibre P X V N r) :=
  have h₁ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_chartLeft P X V hp hN r)
  have h₂ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_chartRight P X V (N := N) hp r)
  @asIso _ _ _ _ (DerivedCategory.Q.map (chartLeft P X V N r)) h₁ ≪≫
    (@asIso _ _ _ _ (DerivedCategory.Q.map (chartRight P X V N r)) h₂).symm

/-- The comparison is determined by the two legs of the roof. -/
theorem chartComparison_roof (hp : DeltaRing.IsPerfect p A) (V : AsSmall.{u+1} (Over X))
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ} (hN : IsNerve N) (r : ℕ+) :
    (chartComparison P X hp V hN r).hom ≫ DerivedCategory.Q.map (chartRight P X V N r) =
      DerivedCategory.Q.map (chartLeft P X V N r) := by
  have h₂ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_chartRight P X V (N := N) hp r)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- Two roofs with a commutative middle induce a commutative square of comparisons. -/
theorem roof_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X₁ M₁ Y₁ X₂ M₂ Y₂ : C}
    {l₁ : X₁ ⟶ M₁} {r₁ : Y₁ ⟶ M₁} {l₂ : X₂ ⟶ M₂} {r₂ : Y₂ ⟶ M₂} {x : X₁ ⟶ X₂} {m : M₁ ⟶ M₂}
    {y : Y₁ ⟶ Y₂} {c₁ : F.obj X₁ ⟶ F.obj Y₁} {c₂ : F.obj X₂ ⟶ F.obj Y₂} (h₁ : c₁ ≫ F.map r₁ = F.map l₁)
    (h₂ : c₂ ≫ F.map r₂ = F.map l₂) (hl : x ≫ l₂ = l₁ ≫ m) (hr : y ≫ r₂ = r₁ ≫ m)
    (hi : IsIso (F.map r₂)) : F.map x ≫ c₂ = c₁ ≫ F.map y := by
  rw [← cancel_mono (F.map r₂), Category.assoc, Category.assoc, h₂, ← F.map_comp, ← F.map_comp, hl, hr,
    F.map_comp, F.map_comp, reassoc_of% h₁]

section Restriction

variable {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
  {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
  {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ} (α : N ⟶ N' ⋙ (siteMap f.down.left).op)

/-- Restriction of the alternating complexes of sheaves between charts with nerves. -/
@[expose] def chartRestriction : chartModel P X V N ⟶ chartModel P X V' N' :=
  cochainsRestriction 𝒥 (modelTests P X V) (modelTests P X V') ℒ (siteMap f.down.left).op α
    (modelTriangle X f)

theorem chartRestriction_action (M : Sheaf 𝒥 (ModuleCat.{u+1} (ULift.{u+1} A))) :
    (chartAction P X V N).app M ≫ (chartRestriction P X f α).app M =
      (chartRestriction P X f α).app ((𝒯).obj M) ≫ (chartAction P X V' N').app M :=
  cochainsRestriction_untwist 𝒥 (modelTests P X V) (modelTests P X V') (siteMap f.down.left).op α
    (modelTriangle X f) (liftedFrobenius P) (laurentUntwist P) M

/-- Restriction of the localized alternating complex of the structure sheaf. -/
@[expose] def cechRestriction : laurentCechComplex P X V N ⟶ laurentCechComplex P X V' N' :=
  (chartRestriction P X f α).app 𝒪

theorem cechRestriction_square :
    (𝟙 _ - laurentCechFrobenius P X V N) ≫ cechRestriction P X f α =
      cechRestriction P X f α ≫ (𝟙 _ - laurentCechFrobenius P X V' N') :=
  semilinearEnd_change (chartRestriction P X f α) (chartAction P X V N) (chartAction P X V' N')
    (deltaOFrob P X) (chartRestriction_action P X f α)

/-- Restriction of the fibres of `1 - ψ`. -/
@[expose] def cechFibreRestriction (r : ℕ+) : cechFibre P X V N r ⟶ cechFibre P X V' N' r :=
  fibreSquare (p ^ r.val) _ _ (cechRestriction_square P X f α)

/-- Restriction of the middle terms of the roofs. -/
@[expose] def middleRestriction (r : ℕ+) : chartMiddle P X V N r ⟶ chartMiddle P X V' N' r :=
  middleChange (chartRestriction P X f α) (chartAction P X V N) (chartAction P X V' N')
    (deltaOFrob P X) _ _ (chartRestriction_action P X f α) (p ^ r.val)

theorem chartLeft_natural (r : ℕ+) : presheafRestriction P X f r ≫ chartLeft P X V' N' r =
    chartLeft P X V N r ≫ middleRestriction P X f α r := by
  let η : evalAt P X V ⟶ evalAt P X V' := (evaluation (AsSmall.{u+1} (Over X))ᵒᵖ
    AddCommGrpCat.{u+1}).map f.op
  have hu := evalUntwist_change (P := 𝒢) 𝓊 η
  have e₁ := fixedValue_functor 𝓊 (deltaOFrob P X) (InjectiveResolution.of 𝒪)
    (InjectiveResolution.of ((𝒯).obj 𝒪)) η hu (p ^ r.val)
  have e₂ := roofLeft_change (Functor.whiskerLeft 𝒢 η) (chartRestriction P X f α)
    (chartUnit P X V N) (chartUnit P X V' N') (evalUntwist (evalAt P X V) 𝓊)
    (evalUntwist (evalAt P X V') 𝓊) (chartAction P X V N) (chartAction P X V' N')
    (deltaOFrob P X) (InjectiveResolution.of 𝒪) (InjectiveResolution.of ((𝒯).obj 𝒪)) hu
    (chartRestriction_action P X f α) (chartUnit_action P X V N) (chartUnit_action P X V' N')
    (nerveAugmentation_restriction 𝒥 (modelTests P X V) (modelTests P X V') ℒ
      (siteMap f.down.left).op α (modelTriangle X f)) (p ^ r.val)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) e₂

theorem chartRight_natural (r : ℕ+) : cechFibreRestriction P X f α r ≫ chartRight P X V' N' r =
    chartRight P X V N r ≫ middleRestriction P X f α r :=
  roofRight_change (chartRestriction P X f α) (chartAction P X V N) (chartAction P X V' N')
    (deltaOFrob P X) _ _ (chartRestriction_action P X f α) (p ^ r.val)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison on charts commutes with restriction
along every map of charts with nerves. -/
theorem chartComparison_natural (hp : DeltaRing.IsPerfect p A) (hN : IsNerve N) (hN' : IsNerve N') (r : ℕ+) :
    DerivedCategory.Q.map (presheafRestriction P X f r) ≫ (chartComparison P X hp V' hN' r).hom =
      (chartComparison P X hp V hN r).hom ≫ DerivedCategory.Q.map (cechFibreRestriction P X f α r) :=
  roof_square DerivedCategory.Q (chartComparison_roof P X hp V hN r) (chartComparison_roof P X hp V' hN' r)
    (chartLeft_natural P X f α r) (chartRight_natural P X f α r)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_chartRight P X V' (N := N') hp r))

end Restriction

end Comparison

end Masullo.Foundations.PrismaticSite.NearbyRoof
