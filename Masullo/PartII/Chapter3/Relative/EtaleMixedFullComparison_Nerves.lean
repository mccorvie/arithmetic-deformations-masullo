module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Windows
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Cech
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Global

/-!
# The actual polynomial nerves as a single diagram on the crystalline site
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open DiagramRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

open PolynomialChange
open AmbientForms (polynomial)
open CrisRoof Opposite DividedPowers

attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "Faces(" ι ")" => {j : Finset ι // j.Nonempty}

variable (C a n) {ι : Type u} (U : ι → (pullback f C.U.hom).Opens)
  (Z : Faces(ι) ⥤ Chart (fibreStructure f C))

local notation "M(" j ")" => Functor.obj (fibreInclusion f C) (Functor.obj Z j)
local notation "P(" j ")" => polynomial M(j) a n
local notation "e(" t ")" => CategoryTheory.Functor.map (fibreInclusion f C) (CategoryTheory.Functor.map Z t)
local notation "p(" t ")" => block e(t) (𝟙 a) (le_refl n)
local notation "W(" h "," hr "," j ")" => crystallineWindow f C a n U Z h hr j

theorem window_finite (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (j : Faces(ι)) :
    Algebra.FiniteType Dn (W(h,hr,j)).base.R :=
  CrisNerve.finiteType M(j) a n

attribute [local instance] window_finite

theorem base_identity {i j : Faces(ι)} (t : i ⟶ j) :
    (PolynomialChange.baseMap e(t) (𝟙 a) (le_refl n)).σ = RingHom.id Dn :=
  congrArg DPMorphism.toRingHom (baseTruncationMap_id (C := C) (a := a) (n := n))

theorem open_square (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) {i j : Faces(ι)} (t : i ⟶ j) :
    Spec.map (CommRingCat.ofHom (PolynomialChange.baseMap e(t) (𝟙 a) (le_refl n)).closed) ≫
      (W(h,hr,i)).j = (W(h,hr,j)).j :=
  Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w (Z.map t).base

/-- Paper: Complete II.3.5.2.2, p. 189. The polynomial presentation
nerves with the prescribed substitution maps on each overlap. -/
@[expose] def siteNerves (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    Faces(ι) ⥤ Idx ⥤ (Object (A := Dn) (crystallineBase f C a n) U)ᵒᵖ where
  obj j := onBasis W(h,hr,j) P(j)
  map {i j} t := onBasisMap (W := W(h,hr,i)) (V := W(h,hr,j)) p(t)
    (base_identity f C a n Z t) (open_square f C a n U Z h hr t)
  map_id i := by
    apply onBasisMap_id
    have e₀ : e(𝟙 i) = 𝟙 M(i) := (Z ⋙ fibreInclusion f C).map_id i
    erw [e₀]
    exact RingHom.congr_fun (block_id M(i) a n)
  map_comp {i j k} t s := by
    symm
    apply onBasisMap_comp
    have e₁ : e(t) ≫ e(s) = e(t ≫ s) := ((Z ⋙ fibreInclusion f C).map_comp t s).symm
    have m := block_comp e(t) (𝟙 a) (le_refl n) e(s) (𝟙 a) (le_refl n)
    erw [e₁, Category.id_comp] at m
    exact RingHom.congr_fun m

/-- The prescribed polynomial presentation on every intersection. -/
theorem siteNerves_presented [Finite ι] (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (j : Faces(ι)) :
    (crystallineAtlas f C a n U Z h hr).Presented j
      ((siteNerves f C a n U Z h hr).obj j) :=
  ⟨CrisNerve.finiteType M(j) a n, P(j), rfl⟩

/-- The substitution square before passing to the derived limit. -/
theorem siteNerves_square (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) {i j : Faces(ι)} (t : i ⟶ j) :
    ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex (.up ℕ)).map
        ((AlternatingRoof.diagram f C a n).map (Z.map t)) ≫
      (chartNerveIso f C a n (Z.obj j)).hom =
    (chartNerveIso f C a n (Z.obj i)).hom ≫
      (functions (A := Dn) (crystallineBase f C a n) U).map
        ((siteNerves f C a n U Z h hr).map t) := by
  dsimp only [AlternatingRoof.diagram, PolynomialRoof.Action.diagram, PolynomialRoof.cochains,
    siteNerves, chartNerveIso, AlternatingRoof.fibreNerve, AlternatingRoof.nerve]
  exact lift_square (W := W(h,hr,i)) (V := W(h,hr,j)) (P := P(i)) (Q := P(j))
    (c := PolynomialChange.baseMap e(t) (𝟙 a) (le_refl n)) p(t)
    (base_identity f C a n Z t) (open_square f C a n U Z h hr t)

/-- The lifted diagram is precisely the Čech–Alexander diagram of sections. -/
@[expose] def siteNervesIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    (Z ⋙ AlternatingRoof.diagram f C a n) ⋙
      (ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex (.up ℕ) ≅
    siteNerves f C a n U Z h hr ⋙ functions (A := Dn) (crystallineBase f C a n) U :=
  NatIso.ofComponents (fun i ↦ chartNerveIso f C a n (Z.obj i))
    (fun t ↦ siteNerves_square f C a n U Z h hr t)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
