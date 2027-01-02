module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Refinement

/-!
# From alternating sections to a complex of sections on the entire family

Paper: Complete I.3.5.3.1, pp. 102–103. The degree-zero identification and the passage to the total complex are natural in the cover and in both coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

variable (M : Cᵒᵖ ⥤ ModuleCat.{1} A)

/-- Alternating Witt (or other presheaf) cochains in the common category of labelled modules. -/
@[expose] def cochains (P : SimplicialObject (D ⥤ C)) : Ch (Dᵒᵖ ⥤ V) :=
  ((alternatingCofaceMapComplex _).obj (nerveModules M P)).extend emb

/-- Restrict cochains to a finer nerve diagram. -/
@[expose] def along (u : P' ⟶ P) : cochains M P ⟶ cochains M P' :=
  HomologicalComplex.extendMap ((alternatingCofaceMapComplex _).map (onModules M u)) emb

variable {M} {N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ}

variable (P) in
/-- Evaluate a strict representative on a cover. -/
@[expose] def toNerve (g : (sing _).obj M ⟶ N) :
    cochains M P ⟶ cechTotal.obj (nerveSections N P) :=
  (degreeZeroTotal (nerveModules M P)).hom ≫ cechTotal.map
    ((nerveSingle M P).hom ≫ nerveSectionsMap P g)

private theorem pasted {Y Z : Type*} [Category* Y] [Category* Z] (F : Y ⥤ Z)
    {a b c x y z : Y} {l m : Z} {d : l ⟶ F.obj a} {d' : m ⟶ F.obj x}
    {v : l ⟶ m} {u : a ⟶ x} {i : a ⟶ b} {j : x ⟶ y} {f : b ⟶ c}
    {g : y ⟶ z} {r : b ⟶ y} {s : c ⟶ z}
    (e : v ≫ d' = d ≫ F.map u) (h : u ≫ j = i ≫ r) (k : f ≫ s = r ≫ g) :
    v ≫ d' ≫ F.map (j ≫ g) = (d ≫ F.map (i ≫ f)) ≫ F.map s := by
  rw [← Category.assoc, e, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
    ← Category.assoc, h, Category.assoc, Category.assoc, k]

theorem toNerve_change (g : (sing _).obj M ⟶ N) (u : P' ⟶ P) :
    along M u ≫ toNerve P' g = toNerve P g ≫ cechTotal.map (onComplex N u) := by
  exact pasted cechTotal (degreeZeroTotal_naturality (onModules M u))
    (single_onModules M u) (onComplex_natural g u)

theorem toNerve_post {N' : Ch (Cᵒᵖ ⥤ ModuleCat.{1} A)} (g : (sing _).obj M ⟶ N)
    (k : N ⟶ N') (P : SimplicialObject (D ⥤ C)) :
    toNerve P (g ≫ k) = toNerve P g ≫ cechTotal.map (nerveSectionsMap P k) := by
  unfold toNerve
  erw [nerveSectionsMap_comp, Category.assoc, ← cechTotal.map_comp, Category.assoc]

theorem toNerve_pre {M' : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (sing _).obj M' ⟶ N)
    (k : M ⟶ M') (P : SimplicialObject (D ⥤ C)) :
    toNerve P ((sing _).map k ≫ g) =
      HomologicalComplex.extendMap ((alternatingCofaceMapComplex _).map (nerveModulesMap k P)) emb ≫
        toNerve P g := by
  unfold toNerve
  erw [← Category.assoc, degreeZeroTotal_naturality, Category.assoc, ← cechTotal.map_comp,
    ← Category.assoc, nerveSingle_naturality, Category.assoc, nerveSectionsMap_comp]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
