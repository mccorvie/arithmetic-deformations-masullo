module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalUnit
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

/-! Complete II.3.8.4.1, p. 211. A natural comparison between the two coefficient universes. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open ArtinSchreier AlgebraicTopology Coherent
open Stacks.Cohomology.HigherDirectImagePresheaf

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (V : C ⥤ D) [V.Additive]
local notation "H" => V.mapHomologicalComplex (ComplexShape.up ℤ)

private def rows : alternate C ⋙ H ≅
    (Functor.whiskeringRight _ _ _).obj V ⋙ alternate D := by
  let t := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso V
  let G := ComplexShape.embeddingUpNat.extendFunctor D
  refine NatIso.ofComponents (fun X ↦
    derivedMapExtendIso V ComplexShape.embeddingUpNat ((alternatingCofaceMapComplex C).obj X) ≪≫
    G.mapIso (t.app X)) ?_
  intro X Y f
  have h := congrArg G.map (t.hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  have a := derivedMapExtendIso_naturality V ((alternatingCofaceMapComplex C).map f)
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
    ((assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (assoc _ _ _).symm)))

private def conjugate {K L : CochainComplex D ℤ} (a : K ⟶ K) (b : L ⟶ L)
    (i : K ≅ L) (h : a ≫ i.hom = i.hom ≫ b) : mappingCocone a ≅ mappingCocone b :=
  (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
    { hom := mappingCone.map a b i.hom i.hom h
      inv := mappingCone.map b a i.inv i.inv (by
        rw [Iso.comp_inv_eq, assoc, h, i.inv_hom_id_assoc])
      hom_inv_id := by rw [← mappingCone.map_comp]; simp only [i.hom_inv_id, mappingCone.map_id]
      inv_hom_id := by rw [← mappingCone.map_comp]; simp only [i.inv_hom_id, mappingCone.map_id] }

variable {K L : CochainComplex C ℤ} {M N : CochainComplex D ℤ}
    {a : K ⟶ K} {b : L ⟶ L} {c : M ⟶ M} {d : N ⟶ N}

private theorem transport_natural {i : (H).obj K ≅ M} {j : (H).obj L ≅ N}
    (hi : (H).map a ≫ i.hom = i.hom ≫ c)
    (hj : (H).map b ≫ j.hom = j.hom ≫ d) {x : K ⟶ L} {y : M ⟶ N}
    (hx : a ≫ x = x ≫ b) (hy : c ≫ y = y ≫ d) (h : (H).map x ≫ j.hom = i.hom ≫ y) :
    (H).map ((mappingCone.map a b x x hx)⟦(-1 : ℤ)⟧') ≫
      (mapCone V b ≪≫ conjugate ((H).map b) d j hj).hom =
      (mapCone V a ≪≫ conjugate ((H).map a) c i hi).hom ≫ (mappingCone.map c d y y hy)⟦(-1 : ℤ)⟧' := by
  have k : (H).map a ≫ (H).map x = (H).map x ≫ (H).map b := by
    rw [← Functor.map_comp, hx, Functor.map_comp]
  simp only [Iso.trans_hom]
  erw [← assoc, mapCone_natural V a b x hx k, assoc (mapCone V a).hom,
    assoc (mapCone V a).hom]
  refine congrArg ((mapCone V a).hom ≫ ·) ?_
  dsimp only [conjugate, Functor.mapIso_hom]
  erw [← Functor.map_comp, ← Functor.map_comp, ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [h]
  rfl
end

local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
variable {X Y : CosimplicialObject CommRingCat.{u}} (a : X ⟶ X) (b : Y ⟶ Y)

private def rowIso (X : CosimplicialObject CommRingCat.{u}) :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochains.obj X) ≅ cochains.obj (X ⋙ upper) :=
  (rows AddCommGrpCat.uliftFunctor.{u+1,u}).app (X ⋙ (U))

private theorem row_nat (f : X ⟶ Y) :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (ComplexShape.up ℤ)).map (cochains.map f) ≫ (rowIso Y).hom =
      (rowIso X).hom ≫ cochains.map (Functor.whiskerRight f upper) :=
  (rows AddCommGrpCat.uliftFunctor.{u+1,u}).hom.naturality (Functor.whiskerRight f (U))

private theorem row_comm :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (ComplexShape.up ℤ)).map (𝟙 _ - cochains.map a) ≫ (rowIso X).hom =
      (rowIso X).hom ≫ (𝟙 _ - cochains.map (Functor.whiskerRight a upper)) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, id_comp,
    row_nat, Preadditive.comp_sub, comp_id]

/-- Move the universe lift through the cochains and the shifted cone. -/
def universeIso :
    Choices.fixedObject a ≅ FixedRecovery.fixed
      ((alternatingCofaceMapComplex _).map (Functor.whiskerRight a (upper ⋙ (U)))) :=
  Q.mapIso (mapCone AddCommGrpCat.uliftFunctor.{u+1,u} _ ≪≫ conjugate _ _ _ (row_comm a))


variable (f : X ⟶ Y)

theorem square (hf : a ≫ f = f ≫ b) :
    (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (Functor.whiskerRight a (upper ⋙ (U))) ≫
      (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (Functor.whiskerRight f (upper ⋙ (U))) =
    (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (Functor.whiskerRight f (upper ⋙ (U))) ≫
      (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (Functor.whiskerRight b (upper ⋙ (U))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.whiskerRight_comp,
    ← Functor.whiskerRight_comp, hf]

theorem universe_natural (hf : a ≫ f = f ≫ b) :
    Choices.induced a b f hf ≫ (universeIso b).hom =
      (universeIso a).hom ≫ induced (square a b f hf) := by
  have k : cochains.map a ≫ cochains.map f = cochains.map f ≫ cochains.map b := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  rw [Choices.induced_eq a b f hf k]
  have t := square a b f hf
  have j := congrArg (ComplexShape.embeddingUpNat.extendFunctor _).map t
  rw [Functor.map_comp, Functor.map_comp] at j
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
    (transport_natural AddCommGrpCat.uliftFunctor.{u+1,u} (row_comm a) (row_comm b) (sub_comm _ _ _ k)
      (sub_comm _ _ _ j) (row_nat f))).trans (Q.map_comp _ _))


/-- Insert the degree-zero integer cocycle in the Laurent fixed fibre. -/
def fixedOne : scalar.{u} ⟶ Choices.fixedObject a :=
  sectionOf (cocycle_map a) ≫ (universeIso a).inv

theorem fixedOne_eq : fixedOne a ≫ (universeIso a).hom = sectionOf (cocycle_map a) := by
  unfold fixedOne
  erw [assoc, Iso.inv_hom_id, comp_id]

theorem fixedOne_natural (hf : a ≫ f = f ≫ b) :
    fixedOne a ≫ Choices.induced a b f hf = fixedOne b := by
  apply (cancel_mono (universeIso b).hom).mp
  rw [assoc, universe_natural]
  erw [← assoc, fixedOne_eq, fixedOne_eq]
  exact sectionOf_map (cocycle_map a) (cocycle_map b) (square a b f hf) (cocycle_map f)

/-- The comparison on the fibre uses the same row map twice. Its
component at the vertex is just the universe lift, in extension coordinates. -/
theorem universeIso_eq :
    let G := AddCommGrpCat.uliftFunctor.{u+1,u}
    let H := G.mapHomologicalComplex (.up ℤ)
    let E := ComplexShape.embeddingUpNat
    let K := (alternatingCofaceMapComplex _).obj (X ⋙ (U))
    let L := (alternatingCofaceMapComplex _).obj (X ⋙ upper ⋙ (U))
    ∃ i : H.obj (cochains.obj X) ⟶ cochains.obj (X ⋙ upper),
      i.f 0 ≫ (L.extendXIso E (show E.f 0 = (0 : ℤ) from rfl)).hom =
        G.map (K.extendXIso E (show E.f 0 = (0 : ℤ) from rfl)).hom ∧
      ∃ h : H.map (𝟙 _ - cochains.map a) ≫ i =
          i ≫ (𝟙 (cochains.obj (X ⋙ upper)) - cochains.map (Functor.whiskerRight a upper)),
        (universeIso a).hom = Q.map ((mapCone G _).hom ≫
          (mappingCone.map _ _ i i h)⟦(-1 : ℤ)⟧') := by
  intro G H E K L
  refine ⟨(rowIso X).hom, ?_, row_comm a, rfl⟩
  let t := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G).app
    (X ⋙ (U))
  have e : E.f 0 = (0 : ℤ) := rfl
  have aux (o : Option ℕ) (ho : o = some 0) :
      (derivedMapExtendXIso G K o).hom ≫
        (extend.XIso ((G.mapHomologicalComplex (.up ℕ)).obj K) ho).hom =
      G.map (extend.XIso K ho).hom := by
    subst o
    exact (id_comp _).trans (G.map_id _).symm
  change ((derivedMapExtendIso G E K).hom.f 0 ≫ (extendMap t.hom E).f 0) ≫ _ = _
  erw [extendMap_f t.hom E e, assoc, assoc, assoc, Iso.inv_hom_id, comp_id]
  exact aux _ (E.r_eq_some e)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
