module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Cochains

/-!
# Selection and change of coefficients on alternating complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Change of coefficients for the
alternating complex extended by zero is compatible with transformations of
coefficient functors, maps of cosimplicial objects and composition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "emb" => ComplexShape.embeddingUpNat
local notation "alt" B:max => alternatingCofaceMapComplex B
local notation "K" B:max => (alt B ⋙ ComplexShape.embeddingUpNat.extendFunctor B)
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ _) i

section

open HomologicalComplex
variable {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    [Abelian X] [Abelian Y] [Abelian Z] (F : X ⥤ Y) [F.Additive]

private theorem test {T : CochainComplex X ℕ} {L : CochainComplex X ℤ}
    {a b : T.extend emb ⟶ L} (h : ∀ n : ℕ, a.f (n : ℤ) = b.f (n : ℤ)) : a = b := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases e : ∃ n, (emb).f n = i
  · obtain ⟨n,rfl⟩ := e
    exact h n
  · exact (T.isZero_extend_X emb i (fun n hn => e ⟨n,hn⟩)).eq_of_src _ _

local notation "E" T:max n:max =>
  extendXIso (Functor.obj (alt _) T) emb (i := n) (i' := (n : ℤ)) rfl

private theorem ext_f {U T : CosimplicialObject X} (u : U ⟶ T) (n : ℕ) :
    ((K X).map u).f (n : ℤ) = (E U n).hom ≫ u.app ⦋n⦌ ≫ (E T n).inv :=
  extendMap_f ((alt X).map u) emb (i := n) (i' := (n : ℤ)) rfl

theorem mapChains_coeff {G : X ⥤ Y} [G.Additive] (a : F ⟶ G) (T : CosimplicialObject X) :
    (K Y).map (Functor.whiskerLeft T a) ≫ (mapChains G T).hom =
      (mapChains F T).hom ≫ (NatTrans.mapHomologicalComplex a (.up ℤ)).app ((K X).obj T) := by
  apply test
  intro n
  change ((K Y).map (Functor.whiskerLeft T a)).f (n : ℤ) ≫ (mapChains G T).hom.f (n : ℤ) =
    (mapChains F T).hom.f (n : ℤ) ≫ a.app _
  erw [ext_f, mapChains_f, mapChains_f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, a.naturality (E T n).inv]
  rfl

theorem mapChains_diagram {U T : CosimplicialObject X} (a : U ⟶ T) :
    (K Y).map (Functor.whiskerRight a F) ≫ (mapChains F T).hom =
      (mapChains F U).hom ≫ (H F).map ((K X).map a) := by
  apply test
  intro n
  change ((K Y).map _).f (n : ℤ) ≫ (mapChains F T).hom.f (n : ℤ) =
    (mapChains F U).hom.f (n : ℤ) ≫ F.map (((K X).map a).f (n : ℤ))
  erw [ext_f, mapChains_f, mapChains_f, ext_f, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, Category.assoc, ← F.map_comp (E U n).inv,
    Iso.inv_hom_id_assoc, F.map_comp]
  rfl

theorem mapChains_composite (G : Y ⥤ Z) [G.Additive] (T : CosimplicialObject X) :
    (mapChains (F ⋙ G) T).hom =
      (mapChains G (T ⋙ F)).hom ≫ (H G).map (mapChains F T).hom := by
  apply test
  intro n
  change (mapChains (F ⋙ G) T).hom.f (n : ℤ) =
    (mapChains G (T ⋙ F)).hom.f (n : ℤ) ≫ G.map ((mapChains F T).hom.f (n : ℤ))
  erw [mapChains_f, mapChains_f, mapChains_f, Category.assoc, ← G.map_comp, Iso.inv_hom_id_assoc]
  rfl

end

section

variable {B : Type*} [Category* B] [Abelian B] {J I : Type*} [Category* J] [Category* I]
  (T : CosimplicialObject (J ⥤ B)) (v : I ⥤ J)

local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ B) t

/-- Interchange the cochain degree and the diagram index, selecting the rows along v. -/
@[expose] def selectedChains :
    collectQ.obj (v ⋙ T.flip ⋙ K B) ≅ (H (ρ v)).obj ((K (J ⥤ B)).obj T) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents (fun i =>
      (HomologicalComplex.eval B (.up ℤ) n).mapIso (mapChains (ev (v.obj i)) T)) (by
        intro i j f
        exact congrArg (fun u => HomologicalComplex.Hom.f u n)
          (mapChains_coeff (ev (v.obj i)) ((CategoryTheory.evaluation J B).map (v.map f)) T)))
    (fun n m _ => NatTrans.ext (funext fun i => ((mapChains (ev (v.obj i)) T).hom.comm n m)))

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
