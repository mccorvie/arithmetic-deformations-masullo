module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms
public import StacksFrontier.CategoryTheory.Sites.Continuous.CoveringPullbacks
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic_Imports

/-!
# Acyclicity for sections under continuous change of base
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open CategoryTheory.Abelian Stacks.CechSite Stacks.Cohomology Stacks.Cohomology.ModuleSheaf
attribute [local instance] enoughSheaves enoughTowers

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
  [u.IsContinuous J K] [Stacks.Sites.PreservesCoveringPullbacks J u]

local instance grpGroth :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local instance grpLex (U : C) :
    PreservesFiniteLimits ((sheafSections J AddCommGrpCat.{1}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J AddCommGrpCat.{1}).symm

/-- Stacks 0D6X in the analytic site universes. Apply the Čech criterion
of StacksFrontier to the cofinal covers having preserved fibre products,
as in its VanishingAlongAContinuousFunctor argument. -/
private theorem groupAcyclic (I : Sheaf K AddCommGrpCat.{1}) [Injective I] (U : C) :
    ((sheafSections J AddCommGrpCat.{1}).obj (op U)).rightAcyclic
      ((u.sheafPushforwardContinuous AddCommGrpCat.{1} J K).obj I) := by
  have : HasExt.{1} (Sheaf J AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
  refine (rightAcyclic_iff_isZero_rightDerived _ _).mpr fun n hn => ?_
  obtain ⟨e⟩ :=
    FreeYonedaUnivLE.nonempty_extFunctorObj_iso_rightDerived_sections_of_enoughInjectives.{1} J U n
  refine IsZero.of_iso ?_ (e.app _).symm
  let B (X : C) : Set { E : PreZeroHypercover.{1} X // E.sieve₀ ∈ J X } :=
    {E | (∀ (j : E.val.I₀) ⦃Y : C⦄ (g : Y ⟶ X), HasPullback (E.val.f j) g) ∧
      (∀ (j : E.val.I₀) ⦃Y : C⦄ (g : Y ⟶ X), PreservesLimit (cospan (E.val.f j) g) u)}
  have src {X : C} {E : { E : PreZeroHypercover.{1} X // E.sieve₀ ∈ J X }} (hE : E ∈ B X)
      (q : ℕ) (i : Fin (q+1) → E.val.I₀) : HasProduct (fun j => Over.mk (E.val.f (i j))) :=
    Stacks.Sites.hasProduct_fibreProducts E.val hE.1 q i
  have tgt {X : C} {E : { E : PreZeroHypercover.{1} X // E.sieve₀ ∈ J X }} (hE : E ∈ B X)
      (q : ℕ) (i : Fin (q+1) → (E.val.map u).I₀) :
      HasProduct (fun j => Over.mk ((E.val.map u).f (i j))) := by
    have := src hE q i
    have := Stacks.Sites.preservesLimit_fibreProducts_overPost u E.val hE.1 hE.2 q i
    let L := Discrete.functor (fun j => Over.mk (E.val.f (i j)))
    have : HasLimit (L ⋙ Over.post u) :=
      HasLimit.mk ⟨_, isLimitOfPreserves (Over.post u) (limit.isLimit _)⟩
    exact hasLimit_of_iso (F := L ⋙ Over.post u)
      (G := Discrete.functor (fun j => Over.mk ((E.val.map u).f (i j))))
      (Discrete.natIso fun _ => Iso.refl _)
  let M := (u.sheafPushforwardContinuous AddCommGrpCat.{1} J K).obj I
  have : Subsingleton (Ext.{1} ((FreeYonedaUnivLE.freeYoneda.{1} J).obj U) M n) := by
    refine injective_sheaf_subsingleton_ext_of_functor.{1,1} J K u Set.univ B
      (fun _ h => src h) (fun _ h => tgt h)
      (fun _ _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩)
      ?_ ?_ I U (Set.mem_univ _) n hn
    · intro X _ R hR
      obtain ⟨E, h, he, hp, hq⟩ := Stacks.Sites.exists_preZeroHypercover_le J u R hR
      exact ⟨⟨E, h⟩, ⟨hp, hq⟩, he⟩
    · intro X E hE q i
      have := src hE
      have := tgt hE
      have := Stacks.Sites.preservesLimit_fibreProducts_overPost u E.val hE.1 hE.2 q i
      exact isIso_cechProductMapOfFunctor u E.val q i
  exact AddCommGrpCat.isZero_of_subsingleton
    (AddCommGrpCat.of (Ext.{1} ((FreeYonedaUnivLE.freeYoneda.{1} J).obj U) M n))

variable (A : Type 1) [CommRing A]

private theorem forgetInj [Module.Flat ℤ A] :
    (moduleForget J A).PreservesInjectiveObjects := by
  let L := Sheaf.composeAndSheafify J (ModuleCat.extendScalarsFromInt.{1} A)
  let adj : L ⊣ moduleForget J A := sheafExtendScalarsFromIntAdj J A
  have : L.PreservesMonomorphisms := by
    let E := ModuleCat.extendScalarsFromInt.{1} A
    have : E.PreservesMonomorphisms := by
      constructor
      intro X Y f hf
      exact (ModuleCat.mono_iff_injective _).mpr
        (Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.hom.toIntLinearMap
          ((AddCommGrpCat.mono_iff_injective f).mp hf))
    constructor
    intro X Y f hf
    have (i : Cᵒᵖ) : Mono ((Functor.whiskerRight f.hom E).app i) :=
      E.map_mono (((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation Cᵒᵖ _).obj i)).map f)
    have : Mono (Functor.whiskerRight f.hom E) := NatTrans.mono_of_mono_app _
    exact (presheafToSheaf J (ModuleCat.{1} A)).map_mono (Functor.whiskerRight f.hom E)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

/-- Acyclicity under change of site for modules over a torsion-free ring. -/
theorem changeAcyclic [Module.Flat ℤ A] (U : C) :
    AcyclicImage (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      ((sheafSections J (ModuleCat.{1} A)).obj (op U)) := by
  intro I hI
  have := forgetInj J A
  have := forgetInj K A
  let G := (sheafSections J AddCommGrpCat.{1}).obj (op U)
  let V := sheafCompose J (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1})
  let W := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  have := preservesFiniteLimits_sheafCompose_forget₂.{1} J A
  have := preservesFiniteColimits_sheafCompose_forget₂.{1} J A
  refine ((sheafSections J (ModuleCat.{1} A)).obj (op U)).le_rightAcyclic
    (fun N => G.rightAcyclic (V.obj N)) (fun N => ⟨Injective.under N, ?_, Injective.ι N,
      inferInstance⟩) (fun T hT h₁ h₂ => ?_) _ (groupAcyclic J K u ((moduleForget K A).obj I) U)
  · exact G.rightAcyclic_of_injective ((moduleForget J A).obj _)
  · obtain ⟨h₃, hm⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (T.map V)
      (hT.map_of_exact V)).2.1 h₁ h₂
    exact ⟨h₃, CategoryTheory.ShortExact.reflects_shortExact_of_faithful W hm⟩

end


section

variable
  {C : Type 2} {D : Type 2} {M : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
  [EnoughInjectives (ℕᵒᵖ ⥤ D)] [IsGrothendieckAbelian.{1} C] [IsGrothendieckAbelian.{1} D]

private theorem evalInj (i : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ C).obj i).PreservesInjectiveObjects := by
  let : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts
  have : (evaluationLeftAdjoint C i).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint C i).map f).app j) := by
      let J := Discrete (i ⟶ j)
      let g := (Functor.const J).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := J) (C := C)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight C i)

/-- Levelwise acyclicity suffices for the right derived functor in the
category of towers. -/
theorem towerAcyclic (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
    [PreservesFiniteLimits G] (h : AcyclicImage P G) :
    AcyclicImage (levelwise P) (levelwise G) := by
  intro I hI
  refine (levelwise G).le_rightAcyclic (fun N => ∀ i, G.rightAcyclic (N.obj i))
    (fun N => ⟨Injective.under N, ?_, Injective.ι N, inferInstance⟩)
    (fun T hT h₁ h₂ => ?_) _ ?_
  · intro i
    have := evalInj (C := C) i
    exact G.rightAcyclic_of_injective (((evaluation ℕᵒᵖ C).obj i).obj _)
  · have he (i : ℕᵒᵖ) := (G.rightAcyclic_and_shortExact_map_of_shortExact
      (T.map ((evaluation ℕᵒᵖ C).obj i)) (hT.map_of_exact _)).2.1 (h₁ i) (h₂ i)
    exact ⟨fun i => (he i).1, ShortComplex.shortExact_of_app _ (fun i => (he i).2)⟩
  · intro i
    have := evalInj (C := D) i
    exact h (((evaluation ℕᵒᵖ D).obj i).obj I) inferInstance

end


section

open TauCeti Analytification AnalyticSite AnalyticEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

private theorem coveringSquare (G : FibreProducts S) {X Y Z : (objects S).FullSubcategory}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : arrows S f) :
    HasPullback f g ∧ PreservesLimit (cospan f g) (objects S).ι := by
  obtain ⟨h, _⟩ := arrows_pullback S G.closure f g hf
  let W : (objects S).FullSubcategory := ⟨_, h⟩
  let a : W ⟶ X := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let b : W ⟶ Y := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have sq : IsPullback ((objects S).ι.map a) ((objects S).ι.map b)
      ((objects S).ι.map f) ((objects S).ι.map g) := IsPullback.of_hasPullback f.hom g.hom
  have t : IsPullback a b f g := IsPullback.of_map (objects S).ι ((objects S).hom_ext sq.w) sq
  exact ⟨t.hasPullback, preservesLimit_of_preserves_limit_cone t.isLimit
    ((isLimitMapConePullbackConeEquiv _ t.w).symm sq.isLimit)⟩

private theorem coveringPreservation {B : Type 1} [Category.{0} B] [HasFiniteLimits B]
    (D : Data B) (G : FibreProducts S)
    (u : (objects S).FullSubcategory ⥤ (objects D).FullSubcategory)
    (v : Pro C ⥤ Pro B) [PreservesFiniteLimits v] (e : u ⋙ (objects D).ι = (objects S).ι ⋙ v) :
    Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite S) u := by
  constructor
  intro U R hR
  let T : Presieve U := fun _ f => R f ∧ IsProEtale S f.hom
  refine ⟨T, ?_, fun _ _ hf => hf.1, ?_⟩
  · apply (refinement S G _).mpr
    intro x
    obtain ⟨Z, f, hf, hp, hy⟩ := (refinement S G R).mp hR x
    exact ⟨Z, f, Sieve.le_generate T _ _ ⟨hf, hp⟩, hp, hy⟩
  · intro V f hf W g
    obtain ⟨hp, hq⟩ := coveringSquare S G f g ((arrows_iff S G.closure _).mpr hf.2)
    have : PreservesLimit (cospan f g) (u ⋙ (objects D).ι) := by
      rw [e]
      infer_instance
    exact ⟨hp, preservesLimit_of_reflects_of_preserves u (objects D).ι⟩

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

/-- On the cofinal pro-étale families, base change preserves pullbacks. -/
theorem proPullbacks (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    Stacks.Sites.PreservesCoveringPullbacks (ProEtale.analyticTopology X hX) (proChange m hX hY) := by
  have := finiteLimits hX
  have := finiteLimits hY
  have := baseChange_preservesFiniteLimits m hX hY
  exact coveringPreservation (ProEtale.analyticData X hX) (ProEtale.analyticData Y hY)
    (analyticFibreProducts X hX) (proChange m hX hY) (Pro.map (baseChange m hY)) rfl

/-- The étale topology used by the constant-diagram functor. -/
theorem chartTopology (hX : X.IsLocallyNoetherianAnalytic) : EtaleSite (ProEtale.analyticData X hX) = topology X := by
  change ((adicEtale (toAdic X)).precoverage ⊓ precoverage X).toGrothendieck = _
  rw [allEtale hX, MorphismProperty.precoverage_top, top_inf_eq]
  rfl

theorem chartContinuous (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    (baseChange m hY).IsContinuous (EtaleSite (ProEtale.analyticData X hX))
      (EtaleSite (ProEtale.analyticData Y hY)) := by
  rw [chartTopology, chartTopology]
  exact baseChange_continuous m hX hY

end

section Exposure

/-- The forgetful functor from sheaves of modules over a `ℤ`-flat ring to abelian sheaves
preserves injective objects. -/
theorem forget_preservesInjectiveObjects {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] [Module.Flat ℤ A] :
    (sheafCompose J (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1})).PreservesInjectiveObjects :=
  forgetInj J A

/-- Evaluation at any stage `i : ℕᵒᵖ` of a Grothendieck abelian tower preserves injective
objects. -/
theorem evaluation_preservesInjectiveObjects {C : Type 2} [Category.{1} C] [Abelian C]
    [IsGrothendieckAbelian.{1} C] [EnoughInjectives (ℕᵒᵖ ⥤ C)] (i : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ C).obj i).PreservesInjectiveObjects :=
  evalInj (C := C) i

end Exposure

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
