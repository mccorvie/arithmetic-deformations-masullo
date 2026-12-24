module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Witt
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Sections_Imports

/-!
# The constants map on cohomology and on derived inverse limits

Paper: Complete I.3.5.3.2, p. 103 and BMS Theorem 5.7. Global sections on
the pro-étale site are evaluated on the image of the terminal étale object.
The pushforward of the Witt sheaf there receives the finite constants by
adjunction. The second construction takes place in towers throughout.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
attribute [local instance] HasDerivedCategory.standard

section

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]

/-- Apply a functor to each level and transition map of an inverse system. -/
@[expose] def levelwise (P : D ⥤ C) : (ℕᵒᵖ ⥤ D) ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.whiskeringRight _ _ _).obj P

instance levelwiseAdditive (P : D ⥤ C) [P.Additive] : (levelwise P).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun i => P.map_add (f := f.app i) (g := g.app i))

private theorem levelwiseInjective {L : C ⥤ D} {P : D ⥤ C} (a : L ⊣ P)
    [L.PreservesMonomorphisms] : (levelwise P).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (a.whiskerRight ℕᵒᵖ)

end

section Sites

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (A : Type 1) [CommRing A]

/-- Restriction along the functor of constant systems. -/
@[expose] def directImage : Sheaf (ProEtaleSite S) (ModuleCat.{1} A) ⥤
    Sheaf (EtaleSite S) (ModuleCat.{1} A) :=
  (ν S).sheafPushforwardContinuous _ _ _

/-- Sections on the terminal étale object. -/
@[expose] def global : Sheaf (EtaleSite S) (ModuleCat.{1} A) ⥤ ModuleCat.{1} A :=
  (sheafSections (EtaleSite S) _).obj (op (⊤_ C))

instance globalAdditive : (global S A).Additive := ⟨by intros; rfl⟩

instance directImageAdditive : (directImage S A).Additive := ⟨by intros; rfl⟩

instance directImageInjective : (directImage S A).PreservesInjectiveObjects := by
  have := AOmega.inverseImageLex (EtaleSite S) (ProEtaleSite S) A (ν S)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((ν S).sheafAdjunctionContinuous (ModuleCat.{1} A) _ _)

instance towerImageInjective : (levelwise (directImage S A)).PreservesInjectiveObjects := by
  have := AOmega.inverseImageLex (EtaleSite S) (ProEtaleSite S) A (ν S)
  exact levelwiseInjective ((ν S).sheafAdjunctionContinuous (ModuleCat.{1} A) _ _)

/-- The evaluation defining global pro-étale sections is indeed at a terminal object. -/
def terminal_image : IsTerminal ((ν S).obj (⊤_ C)) :=
  IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))

end Sites

section Injectives

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (R : Type 1) [CommRing R]

local instance sheafGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} R)

theorem enoughSheaves : EnoughInjectives (Sheaf J (ModuleCat.{1} R)) :=
  IsGrothendieckAbelian.enoughInjectives.{1}

theorem enoughTowers : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) := by
  have := enoughSheaves J R
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} R)) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

theorem enoughModuleTowers : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{1} R) := by
  let : HasProducts.{0} (ModuleCat.{1} R) := has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

end Injectives

attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "U" => op (Functor.obj (ν S) (⊤_ C))
local notation "P" => directImage S R
local notation "G" => global S R

/-- Paper: BMS Theorem 5.7, finite level. The adjoint to the inclusion of
finite constants in the Witt sections on the terminal pro-étale object. -/
@[expose] def sheafArrow (k : ℕ) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).obj (via (modPower p k)) ⟶ (P).obj (truncSheaf p F a k) :=
  ((constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))).homEquiv _ _).symm
    (constantSections p F a k U)

theorem sheafArrow_reduce (k : ℕ) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).map (reduce p k) ≫ sheafArrow S p F a k =
      sheafArrow S p F a (k+1) ≫ (P).map (truncation p F a k) :=
  (constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))).homEquiv_naturality_right_square
    (Y := (P).obj (truncSheaf p F a (k+1))) (Y' := (P).obj (truncSheaf p F a k))
    (reduce p k) (constantSections p F a k U) (constantSections p F a (k+1) U)
    ((P).map (truncation p F a k)) (constantSections_reduce p F a k U)

/-- The map from derived étale cohomology with coefficients in ℤ/pᵏ to
derived pro-étale cohomology with coefficients in the truncated Witt sheaf. -/
@[expose] def finiteArrow (k : ℕ) :
    (derivedSections G).obj ((constantSheaf (EtaleSite S) (ModuleCat.{1} R)).obj (via (modPower p k))) ⟶
      (derivedSections (P ⋙ G)).obj (truncSheaf p F a k) :=
  onSections P G (sheafArrow S p F a k)

/-- The square in the derived category for the actual reduction maps. -/
theorem finiteArrow_reduce (k : ℕ) :
    (derivedSections G).map ((constantSheaf (EtaleSite S) (ModuleCat.{1} R)).map (reduce p k)) ≫ finiteArrow S p F a k =
      finiteArrow S p F a (k+1) ≫ (derivedSections (P ⋙ G)).map (truncation p F a k) :=
  onSections_naturality P G _ _ _ _ (sheafArrow_reduce S p F a k)

/-- The inverse system of constant sheaves, before deriving sections. -/
@[expose] def constantTower : ℕᵒᵖ ⥤ Sheaf (EtaleSite S) (ModuleCat.{1} R) :=
  Functor.ofOpSequence (X := fun k => (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).obj (via (modPower p k)))
    (fun k => (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).map (reduce p k))

/-- The inverse system of Witt sheaves with truncation maps. -/
@[expose] def wittTower : ℕᵒᵖ ⥤ Sheaf (ProEtaleSite S) (ModuleCat.{1} R) :=
  Functor.ofOpSequence (X := fun k => truncSheaf p F a k) (truncation p F a)

/-- The compatible maps form one arrow in the category of towers. -/
@[expose] def towerArrow : constantTower S p ⟶ (levelwise P).obj (wittTower S p F a) :=
  NatTrans.ofOpSequence (fun k => sheafArrow S p F a k) (by
    intro k
    change (constantTower S p).map _ ≫ _ = _ ≫
      (P).map ((wittTower S p F a).map (homOfLE (k.le_add_right 1)).op)
    simp only [constantTower, wittTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact sheafArrow_reduce S p F a k)

/-- Apply derived sections in the abelian categories of towers. -/
@[expose] def sectionsTowerArrow :
    (derivedSections (levelwise G)).obj (constantTower S p) ⟶
      (derivedSections (levelwise P ⋙ levelwise G)).obj (wittTower S p F a) :=
  onSections (levelwise P) (levelwise G) (towerArrow S p F a)

/-- Right derived inverse limit on module towers. -/
@[expose] def RlimModules (A : Type 1) [CommRing A] :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ DerivedCategory.Plus (ModuleCat.{1} A) := by
  let : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact lim.rightDerivedFunctorPlus

/-- Paper: BMS Theorem 5.7. The constants map after the derived inverse limit
of the finite-coefficient cohomology diagrams, before extending scalars. -/
@[expose] def limitArrow :
    (RlimModules R).obj ((derivedSections (levelwise G)).obj (constantTower S p)) ⟶
      (RlimModules R).obj
        ((derivedSections (levelwise P ⋙ levelwise G)).obj (wittTower S p F a)) :=
  (RlimModules R).map (sectionsTowerArrow S p F a)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
