module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleSheafSideConditions
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Sheaves_Imports

/-!
# Evaluation at one and pullback of constant sheaves

Both changes of coefficients and pullback are computed by transposing
morphisms along the ordinary constant sheaf adjunction.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

open CategoryTheory CategoryTheory.Limits Opposite ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section
variable {A B D : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} D]
  {L : A ⥤ B} {R : B ⥤ A} {F : B ⥤ D} {P : D ⥤ B} {L' : A ⥤ D} {R' : D ⥤ A}

private theorem transpose (a : L ⊣ R) (b : F ⊣ P) (c : L' ⊣ R') (i : P ⋙ R ≅ R')
    {X : A} {Y : D} (f : F.obj (L.obj X) ⟶ Y) :
    c.homEquiv _ _ ((Adjunction.leftAdjointCompIso a b c i).inv.app X ≫ f) =
      a.homEquiv _ _ (b.homEquiv _ _ f) ≫ i.hom.app Y := by
  let t := (Adjunction.leftAdjointCompIso a b c i).inv
  have h := unit_conjugateEquiv (a.comp b) c t X
  rw [show conjugateEquiv (a.comp b) c t = i.hom from
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv a b c i] at h
  have w : a.homEquiv _ _ (b.homEquiv _ _ f) = (a.comp b).homEquiv _ _ f := by
    rw [Adjunction.comp_homEquiv]; rfl
  rw [w, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    Category.assoc, i.hom.naturality, ← Category.assoc ((a.comp b).unit.app X), h, Category.assoc]
end

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)
local notation "M(" R ")" => (ModuleCat R : Type 2)
local notation "U(" R ")" => forget₂ M(R) Ab₁
local notation "V(" J "," R ")" => sheafCompose J U(R)
local notation "A(" J ")" => constantSheaf J Ab₁
local notation "Cst(" J "," R ")" => constantSheaf J M(R)
local notation "ad(" J "," t ")" => constantSheafAdj J Ab₁ t

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    {T : C} {W : D} (t : IsTerminal T) (v : IsTerminal W)
    (R : Type 1) [CommRing R]

/-- Evaluation of a map from the constant integers at the generator. -/
@[expose] def evaluate (Y : Sheaf J Ab₁) :
    ((A(J)).obj Z₁ ⟶ Y) ≃+ Y.obj.obj (op T) :=
  ((ad(J,t)).homAddEquiv _ Y).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem evaluate_comp {Y Y' : Sheaf J Ab₁} (f : (A(J)).obj Z₁ ⟶ Y) (g : Y ⟶ Y') :
    evaluate J t Y' (f ≫ g) = g.hom.app (op T) (evaluate J t Y f) := by
  change ((ad(J,t)).homEquiv _ _ (f ≫ g)) (ULift.up 1) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

section
variable [HasSheafify J M(R)] [J.HasSheafCompose U(R)]

/-- The underlying abelian sheaf of a constant module is constant. -/
@[expose] def forgetIso :
    U(R) ⋙ A(J) ≅ Cst(J,R) ⋙ V(J,R) :=
  have := Stacks.ModuleSheaf.preservesSheafification_forget₂.{1} R J
  (constantCommuteCompose J U(R)).symm

private theorem transpose_forget {X : M(R)} {Y : Sheaf J M(R)} (f : (Cst(J,R)).obj X ⟶ Y) :
    (ad(J,t)).homEquiv _ _ ((forgetIso J R).hom.app X ≫ (V(J,R)).map f) =
      (U(R)).map ((constantSheafAdj J M(R) t).homEquiv _ _ f) := by
  have := Stacks.ModuleSheaf.preservesSheafification_forget₂.{1} R J
  let a := constantSheafAdj J M(R) t
  let g := a.homEquiv _ _ f
  have h : (Cst(J,R)).map g ≫ a.counit.app Y = f :=
    (a.homEquiv_counit _ _ g).symm.trans ((a.homEquiv _ _).symm_apply_apply f)
  rw [← Equiv.eq_symm_apply]
  rw [Adjunction.homEquiv_counit]
  change _ = (A(J)).map ((U(R)).map g) ≫ _
  have e := constantSheafAdj_counit_w J U(R) Y t
  have w := (forgetIso J R).hom.naturality g
  dsimp only [Functor.comp_map] at w
  rw [← h, Functor.map_comp, ← Category.assoc, ← w, Category.assoc]
  erw [← e, Iso.inv_hom_id_app_assoc]
end

variable (u : C ⥤ D) [u.IsContinuous J K] [PreservesFiniteLimits u]
local notation "F" => u.sheafPullback Ab₁ J K
local notation "P" => u.sheafPushforwardContinuous Ab₁ J K
local notation "adj" => u.sheafAdjunctionContinuous Ab₁ J K
local notation "e₀" => constantIso J K u t v

theorem evaluate_pull {Y : Sheaf J Ab₁} {Y' : Sheaf K Ab₁}
    (f : (A(J)).obj Z₁ ⟶ Y) (g : Y ⟶ (P).obj Y') (a : W ⟶ u.obj T) :
    evaluate K v Y' ((e₀).inv.app Z₁ ≫ (F).map f ≫ ((adj).homEquiv _ _).symm g) =
      Y'.obj.map a.op (g.hom.app (op T) (evaluate J t Y f)) := by
  have h := transpose (ad(J,t)) (adj) (ad(K,v)) (sectionsIso J K u t v)
    ((F).map f ≫ ((adj).homEquiv _ _).symm g)
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    (ad(J,t)).homEquiv_naturality_right f g] at h
  rw [(t.isTerminalObj u _).hom_ext a ((t.isTerminalObj u _).from W)]
  change ((ad(K,v)).homEquiv _ _ ((e₀).inv.app Z₁ ≫ (F).map f ≫ ((adj).homEquiv _ _).symm g))
    (ULift.up 1) = _
  erw [h, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]

section
variable [HasSheafify J M(R)] [J.HasSheafCompose U(R)]
  [HasSheafify K M(R)] [K.HasSheafCompose U(R)]

local notation "adM(" J "," t ")" => constantSheafAdj J M(R) t
local notation "pM" => u.sheafPushforwardContinuous M(R) J K

theorem constant_pull (X : M(R))
    (m : (Cst(J,R)).obj X ⟶ (pM).obj ((Cst(K,R)).obj X))
    (hm : (adM(J,t)).homEquiv _ _ m ≫
      ((Cst(K,R)).obj X).obj.map ((t.isTerminalObj u _).from W).op =
        (adM(K,v)).unit.app X) :
    (F).map ((forgetIso J R).hom.app X) ≫
        ((adj).homEquiv _ ((V(K,R)).obj ((Cst(K,R)).obj X))).symm ((V(J,R)).map m) =
      (e₀).hom.app ((U(R)).obj X) ≫ (forgetIso K R).hom.app X := by
  apply (Iso.inv_comp_eq ((e₀).app ((U(R)).obj X))).mp
  apply ((ad(K,v)).homEquiv _ _).injective
  erw [Iso.app_inv, constantIso, transpose, Adjunction.homEquiv_naturality_left,
    Equiv.apply_symm_apply]
  erw [transpose_forget J t R m]
  have h := transpose_forget K v R (𝟙 ((Cst(K,R)).obj X))
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Adjunction.homEquiv_id] at h
  erw [h, ← hm, Functor.map_comp]
  rfl
end

end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage
