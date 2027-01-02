module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Tower
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Resolution
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Forget
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Identifying the strict comparison at one precision

Paper: Complete Theorem II.3.8.2.1, p. 208. For a lift of the diagram to the finite
site, forgetting scalars identifies the level cone with ordinary restriction followed
by transport along the specified isomorphism of thickenings.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open OpenDescent Evaluation SiteTower Coherent

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive largeModules_limits
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section EvaluationCone

variable (U : GlobalCrystallineSituation.{u})
local notation "A" => toAbelianSheaf U
local notation "G" => baseModuleGlobalSections U
-- The underlying abelian group of sections has the universal property
-- of the limit over the small crystalline site.
private def evaluationCone (M : ModuleSheaf U) : Cone ((A).obj M).obj where
  pt := (G ⋙ (forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat.{u+1})).obj M
  π :=
    { app W := AddCommGrpCat.ofHom
        { toFun := fun s : M.sections => s.eval W
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      naturality := by
        intro W Z f
        exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
          (M.val.sections_property s f).symm) }

private def evaluationLimit (M : ModuleSheaf U) : IsLimit (evaluationCone U M) where
  lift c := AddCommGrpCat.ofHom
    { toFun := fun x => M.val.sectionsMk (fun W => c.π.app W x)
        (fun _ _ f => ConcreteCategory.congr_hom (c.w f) x)
      map_add' := fun _ _ => PresheafOfModules.sections_ext _ _ fun W => (c.π.app W).hom.map_add _ _
      map_zero' := PresheafOfModules.sections_ext _ _ fun W => (c.π.app W).hom.map_zero }
  fac _ _ := rfl
  uniq _ _ he := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    PresheafOfModules.sections_ext _ _ fun W => ConcreteCategory.congr_hom (he W) x)


end EvaluationCone

section Level

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance levelPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ}
  {n : ℕ} {V : C ⥤ (CrystallineThickening (finiteSite p γ g n))ᵒᵖ}
  (s : V ⋙ (inclusion p γ g n).op ≅ (Functor.curry.obj T).obj (op n))

local notation "forgetD" => forget₂ (ModuleCat D) AddCommGrpCat
local notation "F" => finiteSite p γ g n
local notation "B" => site p γ g

private def valuesIso (M : ModuleSheaf B) :
    V ⋙ ((toAbelianSheaf F).obj ((restrict p γ g n).obj M)).obj ≅
      ((evaluate T).obj M).obj (op n) ⋙ forgetD :=
  Functor.isoWhiskerRight s M.val.presheaf

include s in
private theorem level_iso (hr : Reaches T) (M : ModuleSheaf B)
    (h : IsIso ((restriction V).app ((toAbelianSheaf F).obj ((restrict p γ g n).obj M)))) :
    IsIso ((sectionLevel hr n).app M) := by
  let N := (restrict p γ g n).obj M
  let I := (toAbelianSheaf F).obj N
  let W := ((evaluate T).obj M).obj (op n)
  let G := forget₂ (ModuleCat.{u+1} D) AddCommGrpCat.{u+1}
  let e := (evaluationLimit F N).conePointUniqueUpToIso (limit.isLimit I.obj)
  have hi : IsIso (limit.pre I.obj V) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ ((Sheaf.ΓNatIsoLim _ _).hom.app I)
      (limit.pre I.obj V) _ h
  let a := (sectionLevel hr n).app M
  have w : G.map a ≫ (preservesLimitIso G W).hom =
      e.hom ≫ limit.pre I.obj V ≫ limMap (valuesIso s M).hom := by
    apply limit.hom_ext
    intro c
    have ha : a ≫ limit.π W c = levelValue n M (T.obj (op n,c)) (hr n c) :=
      sectionMap_projection hr M n c
    have he : e.hom ≫ limit.π I.obj (V.obj c) = (evaluationCone F N).π.app (V.obj c) :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
    erw [Category.assoc, preservesLimitIso_hom_π, ← G.map_comp, ha,
      Category.assoc, Category.assoc, limMap_π, limit.pre_π_assoc, ← Category.assoc, he]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      levelValue_eq (V := T.obj (op n,c)) (A := (V.obj c).unop) x
        (s.hom.app c).unop (hr n c))
  have : IsIso (G.map a ≫ (preservesLimitIso G W).hom) := by
    rw [w]
    exact (e ≪≫ asIso (limit.pre I.obj V) ≪≫ lim.mapIso (valuesIso s M)).isIso_hom
  have := IsIso.of_isIso_comp_right (G.map a) (preservesLimitIso G W).hom
  exact isIso_of_reflects_iso a G

local notation:max "mc" E:arg => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation:max "tr" a:arg => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)

private theorem extension_quasi {A H K : Type*} [Category* A] [Abelian A] [Category* H]
    [Abelian H] [Category* K] [Abelian K] {E : A ⥤ K} [E.Additive] {L : H ⥤ K} [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] {M : A} {N : H}
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M))
    (e : E.obj M ⟶ L.obj N) (he : IsIso e) (J : InjectiveResolution N)
    (a : (mc E).obj R.cocomplex ⟶ (mc L).obj J.cochainComplex)
    (ha : Extends R e J a) (hr : QuasiIso ((mc E).map R.ι)) : QuasiIso a := by
  have : QuasiIso (evaluatedUnit E L e J) := by unfold evaluatedUnit; infer_instance
  apply (quasiIso_iff_comp_left ((mc E).map R.ι) a).mp
  rw [← isIso_Q_map_iff_quasiIso, Q_map_eq_of_homotopy _ ha.some]
  infer_instance

include s in
/-- The strict level comparison for a finite-site diagram satisfying abelian descent. -/
theorem level_quasi {Z : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} D}
    (e : functionTower T ⟶ Z) [IsIso e] (R : SiteResolution p γ g)
    (L : InjectiveResolution (Z.obj (op n)))
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (h : ∀ I, IsIso ((restriction V).app I))
    (hc : ∀ N : ModuleSheaf F, Injective N →
      lim.rightAcyclic (V ⋙ ((toAbelianSheaf F).obj N).obj))
    (a : (mc (evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))).obj R.cocomplex ⟶
      (mc (diagramLift C D)).obj L.cochainComplex)
    (ha : Extends (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
      (U := diagramLift C D) R ((unitMap e).app (op n)) L a) :
    QuasiIso (levelStrict R n L hr a) := by
  let E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n)
  have : IsIso (unitMap e) := by unfold unitMap; infer_instance
  have he : IsIso ((unitMap e).app (op n)) := NatIso.isIso_app_of_isIso _ _
  have := extension_quasi (E := E) (L := diagramLift C D) R ((unitMap e).app (op n)) he L a ha
    (level_quasiIso R (evaluate_quasiIso T hT R) (op n))
  obtain ⟨i, hi⟩ := R.boundedBelow
  have hl : QuasiIso ((mc lim).map a) := by
    refine limit_quasiIso a ⟨i, inferInstance⟩ ⟨0, inferInstance⟩ (fun j => ?_)
      (fun j => (diagramLift C D).injective_obj (L.cochainComplex.X j))
    exact lim.rightAcyclic.prop_of_iso (valuesIso s (R.cocomplex.X j))
      (hc _ (@injective_finite _ _ p _ γ _ g n _ (R.injective j)))
  have hs (j : ℤ) : IsIso (((tr (sectionLevel hr n)).app R.cocomplex).f j) :=
    level_iso s hr _ (h _)
  have := HomologicalComplex.Hom.isIso_of_components ((tr (sectionLevel hr n)).app R.cocomplex)
  unfold levelStrict strictMap
  have : IsIso (((tr (largeLimitLift C D).hom).app L.cochainComplex)) :=
    ((NatIso.mapHomologicalComplex (largeLimitLift C D) (.up ℤ)).app L.cochainComplex).isIso_hom
  exact quasiIso_comp ((tr (sectionLevel hr n)).app R.cocomplex)
    ((mc lim).map a ≫ (tr (largeLimitLift C D).hom).app L.cochainComplex)

end Level
end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
