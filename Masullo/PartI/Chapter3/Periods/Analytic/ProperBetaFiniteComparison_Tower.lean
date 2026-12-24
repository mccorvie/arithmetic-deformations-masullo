module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Cycles
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Sheaves
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Naturality
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Tower_Imports

/-!
# Finite levels of the tower of constant modules

The same resolution is used at all precisions. We evaluate it, forget the
module structure and change its augmentation to the abelian constant sheaf.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite HomologicalComplex
open Masullo.Foundations.PrismaticSite ProEtale AOmega ConstantsAssembly ConstantsArrow
open ProperBeta DerivedCategory.Plus Stacks.Cohomology.CompositeRightDerived

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers levelLex levelRex
attribute [local instance] inverseLimits inverseColimits inverseAdditive

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)
local notation "M(" R ")" => (ModuleCat R : Type 2)
local notation "U(" R ")" => forget₂ M(R) Ab₁
local notation "V(" J "," R ")" => sheafCompose J U(R)
local notation "E(" C "," k ")" => Functor.obj (evaluation ℕᵒᵖ C) (op k)

section
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (R : Type 1) [CommRing R]

local instance groupForgetAdd : (V(J,R)).Additive := ⟨by intros; rfl⟩

local instance groupForgetLex : PreservesFiniteLimits V(J,R) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{1} J R

local instance groupForgetRex : PreservesFiniteColimits V(J,R) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{1} J R

local instance evalInjective (k : ℕ) :
    (E(Sheaf J M(R),k)).PreservesInjectiveObjects :=
  have : IsGrothendieckAbelian.{1} (Sheaf J M(R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  evaluation_preservesInjectiveObjects _

end

section
variable {C D : Type 2} [Category.{1} C] [Abelian C] [Category.{1} D] [Abelian D]
    (V : C ⥤ D) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [V.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X)

private theorem augmentation : (mapInjRes V I).ι.f 0 = V.map (I.ι.f 0) := by
  dsimp [mapInjRes]
  simp
end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [HasFiniteLimits C] [HasFiniteLimits D]
  (S : Data C) (T : Data D) (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "J(" S ")" => EtaleSite S
local notation "A(" S ")" => constantSheaf J(S) Ab₁
local notation "B(" S ")" => Sheaf J(S) M(R)
local notation "X(" S ")" => constantTower S p
local notation "G(" S ")" => levelwise (global S R)
local notation "t(" Cat ")" => terminalIsTerminal (C := Cat)
local notation "m(" k ")" => via (modPower p k)
local notation "z(" k ")" => Functor.obj U(R) m(k)
local notation "ev(" S "," k ")" => E(B(S),k) ⋙ V(J(S),R)
local notation "π(" k ")" => E(M(R),k)
local notation "H(" n ")" => ι ⋙ DerivedCategory.homologyFunctor M(R) (n : ℤ)

local instance flatPadic : Module.Flat ℤ R := by infer_instance
attribute [local instance] forget_preservesInjectiveObjects

variable (I : InjectiveResolution (constantTower S p)) (L : InjectiveResolution (constantTower T p))

attribute [local instance] evalInjective groupForgetAdd groupForgetLex groupForgetRex
@[expose] def abelian (k : ℕ) : InjectiveResolution ((A(S)).obj z(k)) :=
  reindex ((forgetIso J(S) R).app m(k)) (mapInjRes (E(B(S),k) ⋙ V(J(S),R)) I)

theorem abelian_zero (k : ℕ) :
    (abelian S p I k).ι.f 0 =
      (forgetIso J(S) R).hom.app m(k) ≫ (E(B(S),k) ⋙ V(J(S),R)).map (I.ι.f 0) := by
  unfold abelian
  erw [reindex_zero, augmentation]
  rfl

local notation "terms(" S "," I "," k ")" =>
  Functor.obj (Functor.mapHomologicalComplex (G(S) ⋙ π(k)) (ComplexShape.up ℕ))
    (InjectiveResolution.cocomplex I)

/-- A cocycle of the abelian resolution is evaluated at one. -/
@[expose] def reading (k : ℕ) :
    Reading (Z := (A(S)).obj Z₁) (abelian S p I k) terms(S,I,k) where
  ev i := evaluate J(S) t(C) ((E(B(S),k) ⋙ V(J(S),R)).obj (I.cocomplex.X i))
  diff _ _ _ := evaluate_comp _ _ _ _

local notation "value(" S "," k "," n ")" =>
  Functor.obj (H(n)) (Functor.obj (Functor.rightDerivedFunctorPlus π(k))
    (Functor.obj (derivedSections G(S)) X(S)))

/-- The comparison before transport along the isomorphism of spaces. -/
def towerEquiv (k n : ℕ) : (value(S,k,n) : M(R)) ≃+ ((siteH J(S) n).obj z(k) : AddCommGrpCat.{2}) :=
  (compute I (G(S)) (π(k)) n).toLinearEquiv.symm.toAddEquiv.trans
    ((reading S p I k).equiv n)

theorem towerEquiv_hom (k n : ℕ) (x : (terms(S,I,k)).homology n) :
    towerEquiv S p I k n ((compute I (G(S)) (π(k)) n).hom x) = (reading S p I k).equiv n x :=
  congrArg ((reading S p I k).equiv n)
    ((compute I (G(S)) (π(k)) n).toLinearEquiv.symm_apply_apply x)


local notation "a(" k ")" => Quiver.Hom.op (homOfLE (Nat.le_succ k))
local notation "δ(" k ")" => CategoryTheory.Functor.map (evaluation ℕᵒᵖ M(R)) a(k)

private def abReduce (k : ℕ) : (abelian S p I (k+1)).Hom (abelian S p I k)
    ((A(S)).map ((U(R)).map (ConstantsArrow.reduce p k))) where
  hom := ((Functor.whiskerRight ((evaluation ℕᵒᵖ B(S)).map a(k))
    V(J(S),R)).mapHomologicalComplex (.up ℕ)).app I.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    rw [CochainComplex.single₀_map_f_zero, abelian_zero, abelian_zero]
    have w := (I.ι.f 0).naturality a(k)
    change (X(S)).map a(k) ≫ (I.ι.f 0).app (op k) = _ at w
    simp only [constantTower, Functor.ofOpSequence_map_homOfLE_succ] at w
    have h := (forgetIso J(S) R).hom.naturality (ConstantsArrow.reduce p k)
    dsimp only [Functor.comp_map] at h
    change ((forgetIso J(S) R).hom.app m(k+1) ≫ (V(J(S),R)).map ((I.ι.f 0).app (op (k+1)))) ≫
      (V(J(S),R)).map ((I.cocomplex.X 0).map a(k)) = _
    erw [Category.assoc, ← Functor.map_comp, ← w, Functor.map_comp, ← Category.assoc, ← h,
      Category.assoc]

theorem towerEquiv_reduce (k n : ℕ) (x : (value(S,k+1,n) : M(R))) :
    (siteH J(S) n).map ((U(R)).map (ConstantsArrow.reduce p k)) (towerEquiv S p I (k+1) n x) =
      towerEquiv S p I k n ((H(n)).map ((δ(k)).rightDerivedFunctorPlus.app
        ((derivedSections G(S)).obj X(S))) x) := by
  obtain ⟨y,rfl⟩ := (compute I (G(S)) (π(k+1)) n).toLinearEquiv.surjective x
  have hw := ConcreteCategory.congr_hom (compute_change I (G(S)) (π(k+1)) (π(k)) δ(k) n) y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hw
  erw [hw, towerEquiv_hom, towerEquiv_hom]
  exact ((reading S p I (k+1)).equiv_change (reading S p I k) _ (abReduce S p I k)
    (((Functor.whiskerLeft G(S) δ(k)).mapHomologicalComplex (.up ℕ)).app I.cocomplex)
    (fun i f => (evaluate_comp J(S) t(C) f
      ((V(J(S),R)).map ((I.cocomplex.X i).map a(k)))).symm) n y).symm


section
variable {B W : Type 2} [Category.{1} B] [Category.{1} W]
  {F : B ⥤ W} {P : W ⥤ B} (adj : F ⊣ P)
  {X X' : B} {Y Y' : W} (x : X ⟶ X') (y : Y ⟶ Y')
  (g : X ⟶ P.obj Y) (h : X' ⟶ P.obj Y')

private theorem adj_square (w : g ≫ P.map y = x ≫ h) :
    (adj.homEquiv _ _).symm g ≫ y = F.map x ≫ (adj.homEquiv _ _).symm h := by
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm, w]

private theorem adj_aug {A : B} {D : W} (i : A ⟶ X) (j : D ⟶ Y) (b : F.obj A ⟶ D)
    (w : x ≫ h = g ≫ P.map y)
    (v : F.map i ≫ (adj.homEquiv _ _).symm g = b ≫ j) :
    F.map (i ≫ x) ≫ (adj.homEquiv _ _).symm h = b ≫ j ≫ y := by
  rw [Functor.map_comp, Category.assoc, ← adj_square adj x y g h w.symm,
    ← Category.assoc, v, Category.assoc]
end

variable (u : C ⥤ D) [u.IsContinuous J(S) J(T)] [PreservesFiniteLimits u] [RepresentablyFlat u]
local notation "F" => CategoryTheory.Functor.sheafPullback u Ab₁ J(S) J(T)
local notation "P" => levelwise (CategoryTheory.Functor.sheafPushforwardContinuous u M(R) J(S) J(T))
local notation "adj" => CategoryTheory.Functor.sheafAdjunctionContinuous u Ab₁ J(S) J(T)
local notation "isoC" => constantIso J(S) J(T) u t(C) t(D)
local notation "V₁" => V(J(S),R)
local notation "V₂" => V(J(T),R)
local notation "W(" i "," k ")" => Functor.obj V₂ (Functor.obj (L.cocomplex.X i) (op k))

private theorem exists_tower_lift :
    ∃ ψ : I.cocomplex ⟶ ((P).mapHomologicalComplex (.up ℕ)).obj L.cocomplex,
      I.ι.f 0 ≫ ψ.f 0 = constantsChange S T u p ≫ (P).map (L.ι.f 0) := by
  have := AOmega.inverseImageLex J(S) J(T) R u
  have := (u.sheafAdjunctionContinuous M(R) J(S) J(T)).isLeftAdjoint
  have : (u.sheafPullback M(R) J(S) J(T)).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (u.sheafPullback M(R) J(S) J(T))
    Functor.additive_of_preservesBinaryBiproducts _
  exact exists_lift I L (P) (levelwise (u.sheafPullback M(R) J(S) J(T)))
    ((u.sheafAdjunctionContinuous M(R) J(S) J(T)).whiskerRight ℕᵒᵖ)
    (constantsChange S T u p)

variable (ψ : I.cocomplex ⟶
  ((levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} (ULift ℤ_[p]))
    (EtaleSite S) (EtaleSite T))).mapHomologicalComplex (.up ℕ)).obj L.cocomplex)

private def abPull (k : ℕ) :
    ((F).mapHomologicalComplex (.up ℕ)).obj (abelian S p I k).cocomplex ⟶
      (abelian T p L k).cocomplex where
  f i := ((adj).homEquiv _ W(i,k)).symm ((V₁).map ((ψ.f i).app (op k)))
  comm' i j _ := by
    refine adj_square (adj) ((V₁).map ((I.cocomplex.d i j).app (op k)))
      ((V₂).map ((L.cocomplex.d i j).app (op k))) _ _ ?_
    exact (V₁).map_comp _ _ |>.symm.trans ((congrArg (V₁).map (congr_app (ψ.comm i j)
      (op k))).trans ((V₁).map_comp _ _))

private theorem abPull_zero (k : ℕ)
    (hψ : I.ι.f 0 ≫ ψ.f 0 = constantsChange S T u p ≫ (P).map (L.ι.f 0)) :
    (F).map ((abelian S p I k).ι.f 0) ≫ (abPull S T p I L u ψ k).f 0 =
      (isoC).hom.app z(k) ≫ (abelian T p L k).ι.f 0 := by
  rw [abelian_zero, abelian_zero]
  refine adj_aug (adj) ((V₁).map ((I.ι.f 0).app (op k)))
    ((V₂).map ((L.ι.f 0).app (op k))) ((V₁).map (constantChange S T u p m(k)))
    ((V₁).map ((ψ.f 0).app (op k))) _ _ _ ?_ ?_
  · exact (V₁).map_comp _ _ |>.symm.trans ((congrArg (V₁).map (congr_app hψ
      (op k))).trans ((V₁).map_comp _ _))
  refine constant_pull J(S) J(T) t(C) t(D) R u m(k) (constantChange S T u p m(k)) ?_
  unfold constantChange
  erw [Equiv.apply_symm_apply, Category.assoc, ← Functor.map_comp, ← op_comp,
    terminal.hom_ext (((t(C)).isTerminalObj u _).from (⊤_ D) ≫ terminal.from (u.obj (⊤_ C)))
      (𝟙 _), op_id, CategoryTheory.Functor.map_id, Category.comp_id]


variable (a : (⊤_ D) ⟶ u.obj (⊤_ C))

private theorem read_pull (k n : ℕ)
    (hψ : I.ι.f 0 ≫ ψ.f 0 = constantsChange S T u p ≫ (P).map (L.ι.f 0))
    (x : (terms(S,I,k)).homology n) :
    (reading T p L k).equiv n (homologyMap
      (sectionMap I L (P) G(S) G(T) π(k) (etaleSectionsChange S T u a R) ψ) n x) =
    (ProperBeta.siteMap J(S) J(T) u t(C) t(D) n).app z(k) ((reading S p I k).equiv n x) := by
  refine Eq.trans ?_ (ProperBeta.siteMap_apply J(S) J(T) u t(C) t(D) n z(k)
    ((reading S p I k).equiv n x)).symm
  refine Reading.equiv_pull (abelian S p I k) (F) ((isoC).app z(k)) (abelian T p L k)
    (abPull S T p I L u ψ k) (reading S p I k) (reading T p L k)
    (abPull_zero S T p I L u ψ k hψ) ((isoC).inv.app Z₁)
    (sectionMap I L (P) G(S) G(T) π(k) (etaleSectionsChange S T u a R) ψ) ?_ n x
  intro i f
  exact (evaluate_pull J(S) J(T) t(C) t(D) u (Y' := W(i,k)) f
    ((V₁).map ((ψ.f i).app (op k))) a).symm

/-- Site transfer agrees with the inverse image of the abelian cohomology class. -/
theorem towerEquiv_pull (k n : ℕ) (x : (value(S,k,n) : M(R))) :
    towerEquiv T p L k n ((H(n)).map ((π(k)).rightDerivedFunctorPlus.map
      (etalePull S T u p a)) x) =
    (ProperBeta.siteMap J(S) J(T) u t(C) t(D) n).app z(k) (towerEquiv S p I k n x) := by
  have := lexImage J(S) J(T) u R
  obtain ⟨ψ,hψ⟩ := exists_tower_lift S T p I L u
  obtain ⟨y,rfl⟩ := (compute I (G(S)) (π(k)) n).toLinearEquiv.surjective x
  have hw := ConcreteCategory.congr_hom (compute_site I L (P) G(S) G(T) π(k)
    (etaleSectionsChange S T u a R) (acyclicImage_inj _ _) (constantsChange S T u p) ψ hψ n) y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hw
  erw [hw, towerEquiv_hom, towerEquiv_hom]
  exact read_pull S T p I L u ψ a k n hψ y

local notation "sections(" S "," C "," k ")" =>
  Functor.obj (Functor.obj (sheafSections J(S) Ab₁) (op (⊤_ C))) (Functor.obj A(S) z(k))

/-- The ordinary section, viewed as a degree-zero class via the augmentation
of the evaluated resolution. -/
def sectionClass (k : ℕ) (x : (sections(S,C,k) : Ab₁)) : (value(S,k,0) : M(R)) :=
  (compute I G(S) π(k) 0).hom (cls terms(S,I,k) 0 _
    ((reading S p I k).closed_aug ((evaluate J(S) t(C) _).symm x)))

theorem towerEquiv_sectionClass (k : ℕ) (x : (sections(S,C,k) : Ab₁)) :
    towerEquiv S p I k 0 (sectionClass S p I k x) =
      Ext.mk₀.{2} ((evaluate J(S) t(C) ((A(S)).obj z(k))).symm x) := by
  unfold sectionClass
  rw [towerEquiv_hom]
  exact (reading S p I k).equiv_aug _

end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage
