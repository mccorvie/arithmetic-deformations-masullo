module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFlatAlgebra_Cochains
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize

/-!
# Change of prism on flat prismatic cochains

Paper: Complete Theorem II.3.8.2.1, p. 208, display (II.3.8.2.3).
Precomposition of strings gives a homomorphism of cosimplicial algebras.
We compare its total with restriction of sections using the canonical
commutation of scalar restriction with cofaces, extension by zero and localization.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra

open CategoryTheory CategoryTheory.Limits Opposite TauCeti AlgebraicTopology
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open HomologicalComplex
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation "C(" P "," Y ")" => replacement (deltaRings P Y)

section Realization

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "mc" => F.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "mz" => F.mapHomologicalComplex (ComplexShape.up ℤ)

open DerivedCategory

private theorem act_post {K : CochainComplex B ℕ} {L M : CochainComplex A ℕ}
    (f : K ⟶ (mc).obj L) (g : L ⟶ M) :
    act F f ≫ F.mapDerivedCategory.map (Q.map (extendMap g emb)) = act F (f ≫ (mc).map g) := by
  have h : extendAfter F f ≫ (mz).map (extendMap g emb) =
      extendAfter F (f ≫ (mc).map g) := by
    apply SectionModels.ext_nat
    intro n
    erw [← cancel_mono (F.map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f,
      comp_f (extendAfter F f), Category.assoc ((extendAfter F f).f _),
      Functor.mapHomologicalComplex_map_f, ← F.map_comp,
      extendMap_f g emb (i := n) rfl, Category.assoc _ _ (M.extendXIso emb (i := n) rfl).hom,
      Category.assoc (g.f _),
      Iso.inv_hom_id, Category.comp_id, F.map_comp, ← Category.assoc, extendAfter_f, Category.assoc]
    rfl
  have hf := F.mapDerivedCategoryFactors.inv.naturality (extendMap g emb)
  dsimp only [Functor.comp_map] at hf
  rw [act, act, Category.assoc, ← hf, ← Q.map_comp_assoc, h]

private theorem act_square {K L : CochainComplex B ℕ} {M N : CochainComplex A ℕ}
    (i : K ⟶ L) (j : M ⟶ N) (f : K ⟶ (mc).obj M) (g : L ⟶ (mc).obj N)
    (h : i ≫ g = f ≫ (mc).map j) :
    Q.map (extendMap i emb) ≫ act F g =
      act F f ≫ F.mapDerivedCategory.map (Q.map (extendMap j emb)) := by
  rw [act_pre, h, act_post]

end Realization

section Scalars

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Restrict a commutative algebra along the ring map, retaining its product. -/
@[expose] def restrictAlgebras : CommAlgCat.{u+1} S ⥤ CommAlgCat.{u+1} R where
  obj X := @CommAlgCat.of R _ X _ (Algebra.compHom X φ)
  map g := ConcreteCategory.ofHom (C := CommAlgCat R)
    { g.hom.toRingHom with commutes' := fun r => g.hom.commutes (φ r) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The totalization of the restricted algebra is the restricted totalization. -/
def restrictTotal (D : CosimplicialObject (CommAlgCat.{u+1} S)) :
    (total R).obj (D ⋙ restrictAlgebras φ) ≅
      (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.obj ((total S).obj D) :=
  let F := ModuleCat.restrictScalars.{u+1} φ
  let e := cofaceIso F (D ⋙ modules S)
  DerivedCategory.Q.mapIso (((emb).extendFunctor _).mapIso e ≪≫
    (mapExtendIso F ((alternatingCofaceMapComplex _).obj (D ⋙ modules S)) emb).symm) ≪≫
    (F.mapDerivedCategoryFactors.app _).symm

theorem restrictTotal_natural {D E : CosimplicialObject (CommAlgCat.{u+1} S)} (v : D ⟶ E) :
    (total R).map (Functor.whiskerRight v (restrictAlgebras φ)) ≫ (restrictTotal φ E).hom =
      (restrictTotal φ D).hom ≫ (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map
        ((total S).map v) := by
  let F := ModuleCat.restrictScalars.{u+1} φ
  refine act_square F
    ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (Functor.whiskerRight v (modules S)) F))
    ((alternatingCofaceMapComplex _).map (Functor.whiskerRight v (modules S)))
    (cofaceIso F (D ⋙ modules S)).hom (cofaceIso F (E ⋙ modules S)).hom ?_
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end Scalars

section Change

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q) (Y : PadicFormalTarget P)

local notation "ρ" => a.hom.toRingHom

/-- Restriction of pointed tests is multiplicative in every degree. -/
@[expose] def changeTests : C(P,Y) ⟶ C(Q,bc a Y) ⋙ restrictAlgebras ρ where
  app b := ConcreteCategory.ofHom (C := CommAlgCat P.obj.carrier)
    { toFun := fun x s => x (s ⋙ changeTestsSite a Y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => funext fun s => Prism.Hom.comp_apply
        ((toUnder Q (bc a Y)).obj (s.obj (Fin.last b.len))).hom.hom a.hom r }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem changeTests_apply (b : SimplexCategory) (x : (C(P,Y)).obj b)
    (s : Fin (b.len + 1) ⥤ (Site Q (bc a Y))ᵒᵖ) :
    ((changeTests a Y).app b).hom x s = x (s ⋙ changeTestsSite a Y) := rfl

/-- The square on nonnegative complexes, before extension by zero. -/
theorem changeTests_roos :
    (roosToTotalComplexIso P Y).hom ≫
        (alternatingCofaceMapComplex _).map
          (Functor.whiskerRight (changeTests a Y) (modules P.obj.carrier)) ≫
        (cofaceIso (ModuleCat.restrictScalars.{u+1} ρ) (C(Q,bc a Y) ⋙ modules Q.obj.carrier)).hom =
      changeTestsAt a Y ≫ ((ModuleCat.restrictScalars.{u+1} ρ).mapHomologicalComplex (.up ℕ)).map
        (roosToTotalComplexIso Q (bc a Y)).hom := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- On total complexes we obtain precisely the change of tests in the Roos model. -/
theorem changeTests_total :
    (roosToTotalIso P Y).hom ≫ (total P.obj.carrier).map (changeTests a Y) ≫
        (restrictTotal ρ (C(Q,bc a Y))).hom =
      act (ModuleCat.restrictScalars.{u+1} ρ) (changeTestsAt a Y) ≫
        (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (roosToTotalIso Q (bc a Y)).hom := by
  let F := ModuleCat.restrictScalars.{u+1} ρ
  let i := (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight (changeTests a Y) (modules P.obj.carrier))
  let e := cofaceIso F (C(Q,bc a Y) ⋙ modules Q.obj.carrier)
  refine (congrArg ((roosToTotalIso P Y).hom ≫ ·) (act_pre F i e.hom)).trans ?_
  exact act_square F _ _ _ _ (changeTests_roos a Y)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The total of restriction on
algebras gives the canonical semilinear map of prismatic sections. -/
theorem changeTests_delta :
    (total P.obj.carrier).map (changeTests a Y) ≫ (restrictTotal ρ (C(Q,bc a Y))).hom ≫
        (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (toDelta Q (bc a Y)).hom =
      (toDelta P Y).hom ≫ restrictDelta a Y := by
  apply (cancel_epi (roosToTotalIso P Y).hom).mp
  rw [← Category.assoc _ _ (restrictDelta a Y), toDelta_roos,
    ← Category.assoc _ _ ((ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map _), ← Category.assoc,
    changeTests_total, Category.assoc, ← Functor.map_comp, toDelta_roos,
    act, extendAfter, Functor.map_comp, Category.assoc, Category.assoc]
  exact roosToDelta_changeTests a Y

end Change

section Composite

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q) (Y : PadicFormalTarget P)
  {Z : PadicFormalTarget Q} (v : Z ⟶ bc a Y)

local notation "ρ" => a.hom.toRingHom

/-- Change the prism and then pull back to a target over the new prism. -/
@[expose] def changePull : C(P,Y) ⟶ C(Q,Z) ⋙ restrictAlgebras ρ :=
  changeTests a Y ≫ Functor.whiskerRight (pull v) (restrictAlgebras ρ)

theorem changePull_apply (b : SimplexCategory) (x : (C(P,Y)).obj b)
    (s : Fin (b.len + 1) ⥤ (Site Q Z)ᵒᵖ) :
    ((changePull a Y v).app b).hom x s =
      x ((s ⋙ (onPoints (pointMap v)).op) ⋙ changeTestsSite a Y) := rfl

/-- The tensor adjoint of base change followed by geometric pullback is
computed by the homomorphism of cosimplicial algebras on test strings. -/
theorem changePull_adj :
    (total P.obj.carrier).map (changePull a Y v) ≫ (restrictTotal ρ (C(Q,Z))).hom ≫
        (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (toDelta Q Z).hom =
      (extAdj a).homEquiv _ _ ((ext a).map (toDelta P Y).hom ≫
        rawBC a Y ≫ deltaPullback Q v) := by
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    rawBC_adj, changePull, Functor.map_comp, Category.assoc,
    reassoc_of% (restrictTotal_natural ρ (pull v)), ← Functor.map_comp,
    pull_delta, Functor.map_comp, ← Category.assoc (toDelta P Y).hom, ← changeTests_delta,
    Category.assoc, Category.assoc]

end Composite

section
/-- The underlying scalar exchange on the total complex, in the same
coordinates as the section models. -/
theorem restrictTotal_hom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (D : CosimplicialObject (CommAlgCat.{u+1} S)) :
    (restrictTotal φ D).hom =
      act (ModuleCat.restrictScalars.{u+1} φ)
        (cofaceIso (ModuleCat.restrictScalars.{u+1} φ) (D ⋙ modules S)).hom := by rfl

end
end Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra
