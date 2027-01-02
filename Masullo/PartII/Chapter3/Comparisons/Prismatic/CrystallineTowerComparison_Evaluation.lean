module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Acyclic
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Lift
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Values
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Evaluation of a resolution on a diagram of affine thickenings

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `T` be a diagram of thickenings in the small crystalline site over `D`, indexed by the
precisions `n` and by a small category `C`. In the application `C` consists of the diagonal charts
and the simplices.

* `evaluate T` evaluates sheaves of modules on `T`. On the structure sheaf it gives the tower
  `functionTower T` of rings of functions, in the next module universe (`evaluateUnit`).
* If all thickenings in `T` are affine, then the evaluation of an injective resolution of the
  structure sheaf resolves `functionTower T` (`evaluate_quasiIso`). The proof uses Stacks, Tag 07JJ.
* If every thickening of `T` at the precision `n` has an arrow to an object of the finite site `Tₙ`,
  then sections over the finite sites have values on `T`. They give a natural map of towers
  `sectionMap` from the sections over the finite sites to the limit over `C` of the values.

Scope: `T` is an argument. Its construction from the charts is not made here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
open Stacks.SheafOfModules (uliftUnit)

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Pointwise

variable {I A : Type*} [Category* I] [Category* A] [Abelian A]

private theorem exact_of_levels (X : ShortComplex (I ⥤ A))
    (h : ∀ i, (X.map ((evaluation I A).obj i)).Exact) : X.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  exact Functor.isZero _ fun i => (((ShortComplex.exact_iff_isZero_homology _).mp (h i)).of_iso
    (X.mapHomologyIso ((evaluation I A).obj i)).symm)

private theorem shortExact_of_levels (X : ShortComplex (I ⥤ A))
    (h : ∀ i, (X.map ((evaluation I A).obj i)).ShortExact) : X.ShortExact where
  exact := exact_of_levels X fun i => (h i).exact
  mono_f := have (i : I) : Mono (X.f.app i) := (h i).mono_f
    NatTrans.mono_of_mono_app _
  epi_g := have (i : I) : Epi (X.g.app i) := (h i).epi_g
    NatTrans.epi_of_epi_app _

end Pointwise

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance evaluationFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] largeModules_limits

section Exact

-- Sections over one thickening, as abelian groups.
private def groupAt (V : (CrystallineThickening (site p γ g))ᵒᵖ) :
    ModuleSheaf (site p γ g) ⥤ AddCommGrpCat.{u+1} :=
  toAbelianSheaf (site p γ g) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V

private theorem values_shortExact (V : (CrystallineThickening (site p γ g))ᵒᵖ)
    {X : ShortComplex (ModuleSheaf (site p γ g))} (hX : X.ShortExact)
    (h₁ : SectionAcyclic V.unop X.X₁) :
    (X.map (values p γ g ⋙ (evaluation _ (ModuleCat.{u+1} D)).obj V)).ShortExact := by
  have : (groupAt V).Additive := inferInstanceAs
    (toAbelianSheaf (site p γ g) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V).Additive
  have : PreservesFiniteLimits (groupAt V) := inferInstanceAs (PreservesFiniteLimits
    (toAbelianSheaf (site p γ g) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V))
  have := hX.mono_f
  have e : (X.map (groupAt V)).Exact :=
    hX.exact.map_of_mono_of_preservesKernel (groupAt V) hX.mono_f inferInstance
  have m : Mono ((groupAt V).map X.f) := inferInstance
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.exact_iff_exact_map_forget₂ _).mpr e
  · exact (ModuleCat.mono_iff_injective _).mpr ((AddCommGrpCat.mono_iff_injective _).mp m)
  · exact (ModuleCat.epi_iff_surjective _).mpr fun s =>
      sectionAcyclic_surjective V.unop hX h₁ s

end Exact

variable {C : Type u} [SmallCategory C]
  (T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ)

section Towers

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation of sheaves of modules on the diagram `T`
of thickenings, as towers of diagrams of modules over the base. -/
@[expose] def evaluate : ModuleSheaf (site p γ g) ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} D :=
  values p γ g ⋙ (Functor.whiskeringLeft _ _ _).obj T ⋙ Functor.curry

/-- The functions on the thickenings of `T`, as a tower of diagrams of modules over the base. -/
@[expose] def functionTower : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} D :=
  Functor.curry.obj (T ⋙ functions p γ g)

/-- Evaluation on `T` is additive. -/
instance evaluate_additive : (evaluate T).Additive where
  map_add := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- On the structure sheaf the evaluation is the tower of functions. -/
@[expose] def evaluateUnit :
    (evaluate T).obj (uliftUnit.{u+1} (SmallSite.structureSheaf (site p γ g))) ≅
      (towerLift C D).obj (functionTower T) := Iso.refl _

end Towers

section Resolution

private theorem evaluate_shortExact {X : ShortComplex (ModuleSheaf (site p γ g))}
    (hX : X.ShortExact) (h₁ : ∀ x, SectionAcyclic (T.obj x).unop X.X₁) :
    (X.map (evaluate T)).ShortExact :=
  shortExact_of_levels _ fun n => shortExact_of_levels _ fun c =>
    values_shortExact (T.obj (n, c)) hX (h₁ (n, c))

private theorem single_acyclic {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A)
    (hP : ∀ (N : A) [Injective N], P N) (hi : ∀ {N N' : A} (_ : N ≅ N'), P N → P N') {M : A}
    (hM : P M) (n : ℤ) : P (((CochainComplex.singleFunctor A 0).obj M).X n) := by
  by_cases h : n = 0
  · subst h
    exact hi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm hM
  · have z : IsZero (((CochainComplex.singleFunctor A 0).obj M).X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n h
    exact @hP _ (Injective.of_iso ((isZero_zero A).iso z) inferInstance)

private theorem sectionAcyclic_iso (V : CrystallineThickening (site p γ g))
    {N N' : ModuleSheaf (site p γ g)} (e : N ≅ N') (h : SectionAcyclic V N) :
    SectionAcyclic V N' := fun q =>
  (h q).of_iso (Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ e.symm)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. If all thickenings of `T` are affine, then the
evaluation on `T` of an injective resolution of the structure sheaf is a resolution of the tower of
functions. This is the vanishing of Stacks, Tag 07JJ. -/
theorem evaluate_quasiIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (R : SiteResolution p γ g) :
    QuasiIso ((mc (evaluate T)).map R.ι) := by
  let P : ObjectProperty (ModuleSheaf (site p γ g)) :=
    fun N => ∀ x, SectionAcyclic (T.obj x).unop N
  have hP (N : ModuleSheaf (site p γ g)) [Injective N] : P N :=
    fun x => sectionAcyclic_injective (T.obj x).unop N
  have hq : QuasiIso R.ι := R.quasiIso
  refine Functor.RightAcyclicCriterion.map_quasiIso (evaluate T) P
    (fun N => ⟨Injective.under N, hP _, Injective.ι N, inferInstance⟩)
    (fun X hX h₁ h₂ => ⟨fun x => sectionAcyclic_quotient _ hX (h₁ x) (h₂ x),
      evaluate_shortExact T hX h₁⟩) R.ι ⟨0, inferInstance⟩ R.boundedBelow (fun n => ?_)
      (fun n => @hP _ (R.injective n))
  exact single_acyclic P hP (fun e h x => sectionAcyclic_iso _ e (h x))
    (fun x => sectionAcyclic_unit _ (hT x)) n

end Resolution

section Sections

/-- Every thickening of `T` at the precision `n` has an arrow to an object of the finite
site `Tₙ`. -/
@[expose] def Reaches : Prop :=
  ∀ (n : ℕ) (c : C), ∃ A, Nonempty ((T.obj (op n, c)).unop ⟶ (inclusion p γ g n).obj A)

variable {T}

/-- The values of the sections over `Tₙ`, as a cone over the values on the thickenings of `T` at the
precision `n`. -/
@[expose] def sectionCone (hT : Reaches T) (N : ModuleSheaf (site p γ g)) (n : ℕ) :
    Cone (((evaluate T).obj N).obj (op n)) where
  pt := (levelSections p γ g n).obj N
  π :=
    { app := fun c => show _ ⟶ valueModule p γ g N (T.obj (op n, c)) from
        levelValue n N (T.obj (op n, c)) (hT n c)
      naturality := fun c c' t => (Category.id_comp _).trans
        (levelValue_restrict (T.map (𝟙 (op n), t)) (hT n c) (hT n c')).symm }

/-- The values of the sections over `Tₙ` on the thickenings of `T` at the precision `n`. -/
@[expose] def sectionLevel (hT : Reaches T) (n : ℕ) : levelSections p γ g n ⟶
    evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n) ⋙ lim where
  app N := limit.lift (((evaluate T).obj N).obj (op n)) (sectionCone hT N n)
  naturality N N' k := limit.hom_ext fun c => by
    have h₁ := (Category.assoc ((levelSections p γ g n).map k) _ _).trans
      (congrArg (_ ≫ ·) (limit.lift_π (sectionCone hT N' n) c))
    have h₂ := (Category.assoc (limit.lift _ (sectionCone hT N n)) _ _).trans ((congrArg (_ ≫ ·)
      (limMap_π (((evaluate T).map k).app (op n)) c)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (limit.lift_π (sectionCone hT N n) c))))
    exact h₁.trans ((levelValue_natural k (T.obj (op n, c)) (hT n c)).trans h₂.symm)

private theorem step_value (hT : Reaches T) (N : ModuleSheaf (site p γ g)) (n : ℕ) (c : C) :
    (SiteTower.restrictStep p γ g n).app N ≫ levelValue n N (T.obj (op n, c)) (hT n c) =
      levelValue (n+1) N (T.obj (op (n+1), c)) (hT (n+1) c) ≫
        valueRestrict p γ g N (T.map (stepDown n, 𝟙 c)) := by
  have hV : ∃ A, Nonempty ((T.obj (op n, c)).unop ⟶ (inclusion p γ g (n+1)).obj A) := by
    obtain ⟨A, ⟨a⟩⟩ := hT n c
    exact ⟨_, ⟨a ≫ stepComparison p γ g n A⟩⟩
  exact (levelValue_step (T.obj (op n, c)) (hT n c) hV).trans
    (levelValue_restrict (T.map (stepDown n, 𝟙 c)) (hT (n+1) c) hV).symm

private theorem lift_step {E : Type*} [Category* E] [HasLimitsOfShape C E] {F G : C ⥤ E}
    (a : F ⟶ G) (k : Cone F) (k' : Cone G) (s : k.pt ⟶ k'.pt)
    (h : ∀ c, s ≫ k'.π.app c = k.π.app c ≫ a.app c) :
    s ≫ limit.lift G k' = limit.lift F k ≫ limMap a :=
  limit.hom_ext fun c => by
    rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc, h]

private theorem sectionLevel_step (hT : Reaches T) (N : ModuleSheaf (site p γ g)) (n : ℕ) :
    ((sectionTower p γ g).obj N).map (stepDown n) ≫ (sectionLevel hT n).app N =
      (sectionLevel hT (n+1)).app N ≫ limMap (((evaluate T).obj N).map (stepDown n)) :=
  (congrArg (· ≫ (sectionLevel hT n).app N) (sectionTower_step p γ g N n)).trans
    (lift_step (((evaluate T).obj N).map (stepDown n)) (sectionCone hT N (n+1))
      (sectionCone hT N n) ((SiteTower.restrictStep p γ g n).app N) fun c => step_value hT N n c)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The natural map of towers from the sections over the
finite sites `Tₙ` to the limits over `C` of the values on the thickenings of `T`. -/
@[expose] def sectionMap (hT : Reaches T) : sectionTower p γ g ⟶
    evaluate T ⋙ (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D) _).obj lim where
  app N := NatTrans.ofOpSequence (F := (sectionTower p γ g).obj N)
    (G := (evaluate T).obj N ⋙ lim) (fun n => (sectionLevel hT n).app N)
    (fun n => by exact sectionLevel_step hT N n)
  naturality _ _ k := NatTrans.ext (funext fun n => (sectionLevel hT n.unop).naturality k)

/-- The level `n` of this map. -/
theorem sectionMap_app (hT : Reaches T) (N : ModuleSheaf (site p γ g)) (n : ℕ) :
    ((sectionMap hT).app N).app (op n) = (sectionLevel hT n).app N := rfl

/-- The component of this map at an object `c` of `C` is the value at the thickening of `T`. -/
theorem sectionMap_projection (hT : Reaches T) (N : ModuleSheaf (site p γ g)) (n : ℕ)
    (c : C) :
    ((sectionMap hT).app N).app (op n) ≫ limit.π (((evaluate T).obj N).obj (op n)) c =
      levelValue n N (T.obj (op n, c)) (hT n c) :=
  limit.lift_π (sectionCone hT N n) c

end Sections

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
