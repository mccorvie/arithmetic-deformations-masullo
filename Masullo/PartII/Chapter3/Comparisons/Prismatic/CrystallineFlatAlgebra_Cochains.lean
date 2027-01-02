module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestRestriction

/-!
# Flat prismatic cochains over a bounded prism

Paper: Complete Theorem II.3.8.2.1, p. 208, display (II.3.8.2.3).
To change the prism we need the same algebra of cochains on both sides of the
projection. The comparison with the Roos model removes a universe lift at the
last vertex of each string. We check agreement with the completed Adams case.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra

open CategoryTheory AlgebraicGeometry Opposite TauCeti AlgebraicTopology
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

/-- Forget the product on the cochains in each cosimplicial degree. -/
@[expose] def modules (R : Type u) [CommRing R] : CommAlgCat.{u+1} R ⥤ ModuleCat.{u+1} R :=
  forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
  forget₂ (AlgCat.{u+1} R) (ModuleCat.{u+1} R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "C(" P "," Y ")" => replacement (deltaRings P Y)

section Differential

private theorem altCoface_replacement_d_apply {R : Type u} [CommRing R]
    {I : Type (u + 1)} [SmallCategory I] (D : I ⥤ CommAlgCat.{u} R) (n : ℕ)
    (y : ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj
      (replacement D ⋙
        (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
          forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R)))).X n)
    (σ : Fin (n + 2) ⥤ I) :
    (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj
      (replacement D ⋙
        (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
          forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R)))).d n (n + 1)).hom y σ =
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (D.map (σ.map (homOfLE (Fin.le_last ((SimplexCategory.δ j).toOrderHom (Fin.last n)))))).hom
        (y ((SimplexCategory.δ j).toOrderHom.toFunctor ⋙ σ)) := by
  let F := replacement D ⋙
    (forget₂ (CommAlgCat.{u + 1} R) (AlgCat.{u + 1} R) ⋙
      forget₂ (AlgCat.{u + 1} R) (ModuleCat.{u + 1} R))
  have hd0 : ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj F).d
      n (n + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD F n :=
    CochainComplex.of_d (fun k => F.obj (SimplexCategory.mk k))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD F) n
  have hd : (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u + 1} R)).obj F).d
      n (n + 1)).hom y =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (F.map (SimplexCategory.δ j)).hom y := by
    refine (congrArg
      (fun f : F.obj (SimplexCategory.mk n) ⟶ F.obj (SimplexCategory.mk (n + 1)) => f.hom y)
      hd0).trans ?_
    refine (congrArg (fun f => f y)
      (ModuleCat.hom_sum (fun j : Fin (n + 2) => (-1 : ℤ) ^ (j : ℕ) • F.map (SimplexCategory.δ j))
        Finset.univ)).trans ?_
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (congrArg (fun f => f y)
      (ModuleCat.hom_zsmul ((-1 : ℤ) ^ (j : ℕ)) (F.map (SimplexCategory.δ j)))).trans
      (LinearMap.smul_apply _ _ _)
  let eval : (F.obj (SimplexCategory.mk (n + 1)) : Type (u + 1)) →+
      D.obj (σ.obj (Fin.last (n + 1))) :=
    { toFun := fun z => z σ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (congrArg eval hd).trans ?_
  refine (map_sum eval _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_zsmul eval _ _).trans rfl

end Differential

section Comparison

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (Y : PadicFormalTarget P)

/-- The Roos complex of lifted modules identifies with the alternating coface
complex of the cosimplicial algebra of prism rings. -/
@[expose] def roosToTotalComplexIso :
    sectionObjC P Y ≅ (alternatingCofaceMapComplex _).obj (C(P,Y) ⋙ modules P.obj.carrier) :=
  let C₁ := sectionObjC P Y
  let C₂ := (alternatingCofaceMapComplex _).obj (C(P,Y) ⋙ modules P.obj.carrier)
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := @ModuleCat.ofHom P.obj.carrier _ (C₁.X n) (C₂.X n)
          (C₁.X n).isAddCommGroup (C₁.X n).isModule (C₂.X n).isAddCommGroup (C₂.X n).isModule
          { toFun := fun x σ => (x σ).down
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        inv := @ModuleCat.ofHom P.obj.carrier _ (C₂.X n) (C₁.X n)
          (C₂.X n).isAddCommGroup (C₂.X n).isModule (C₁.X n).isAddCommGroup (C₁.X n).isModule
          { toFun := fun y σ => ULift.up (y σ)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
    (fun n m h => by
      obtain rfl : n + 1 = m := h
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
      have hL := altCoface_replacement_d_apply
        (deltaRings P Y) n (fun τ => (x τ).down) σ
      let downHom : ULift.{u + 1} ((deltaRings P Y).obj
            (σ.obj (Fin.last (n + 1)))) →+
          ((deltaRings P Y).obj (σ.obj (Fin.last (n + 1)))) :=
        { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hR :
          downHom ((Masullo.Roos.dₗ (deltaPre P Y) n x) σ) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            (((deltaRings P Y).map
              (σ.map (homOfLE (Fin.le_last ((SimplexCategory.δ j).toOrderHom (Fin.last n)))))).hom
              (x ((SimplexCategory.δ j).toOrderHom.toFunctor ⋙ σ)).down) := by
        refine (congrArg downHom
          (Masullo.Roos.dₗ_apply (deltaPre P Y) n x σ)).trans ?_
        refine (map_sum downHom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
        exact (map_zsmul downHom _ _).trans rfl
      exact hL.trans hR.symm)

/-- At a string the comparison removes the lift of its last ring. -/
theorem roosToTotalComplexIso_apply (n : ℕ) (x : (sectionObjC P Y).X n)
    (s : Fin (n + 1) ⥤ (Site P Y)ᵒᵖ) :
    ((roosToTotalComplexIso P Y).hom.f n).hom x s = (x s).down := rfl

/-- The inverse lifts the value at the same string. -/
theorem roosToTotalComplexIso_inv_apply (n : ℕ) (x : (C(P,Y)).obj (.mk n))
    (s : Fin (n + 1) ⥤ (Site P Y)ᵒᵖ) :
    ((roosToTotalComplexIso P Y).inv.f n).hom x s = ULift.up (x s) := rfl

/-- The comparison after extension by zero and localization. -/
@[expose] def roosToTotalIso :
    DerivedCategory.Q.obj ((sectionObjC P Y).extend emb) ≅
      (total P.obj.carrier).obj (C(P,Y)) :=
  DerivedCategory.Q.mapIso (((emb).extendFunctor _).mapIso (roosToTotalComplexIso P Y))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Totalization of the prism rings
on pointed tests computes the flat prismatic sections. -/
@[expose] def toDelta : (total P.obj.carrier).obj (C(P,Y)) ≅ RGammaDelta P Y :=
  (roosToTotalIso P Y).symm ≪≫ roosToDelta P Y

theorem toDelta_roos :
    (roosToTotalIso P Y).hom ≫ (toDelta P Y).hom = (roosToDelta P Y).hom :=
  Iso.hom_inv_id_assoc _ _

end Comparison

section Pull

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {X Y : PadicFormalTarget P} (v : X ⟶ Y)

/-- Pullback by changing the point on each prism test. -/
@[expose] def pull : C(P,Y) ⟶ C(P,X) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ (onPoints (pointMap v)).op)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem pull_apply (b : SimplexCategory) (x : (C(P,Y)).obj b)
    (s : Fin (b.len + 1) ⥤ (Site P X)ᵒᵖ) :
    ((pull v).app b).hom x s = x (s ⋙ (onPoints (pointMap v)).op) := rfl

theorem pull_roos :
    (roosToTotalComplexIso P Y).hom ≫
        (alternatingCofaceMapComplex _).map (Functor.whiskerRight (pull v) (modules P.obj.carrier)) =
      sectionMapC P v ≫ (roosToTotalComplexIso P X).hom := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem pull_total :
    (roosToTotalIso P Y).hom ≫ (total P.obj.carrier).map (pull v) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap (sectionMapC P v) emb) ≫
        (roosToTotalIso P X).hom := by
  let F := (emb).extendFunctor (ModuleCat.{u+1} P.obj.carrier) ⋙ DerivedCategory.Q
  exact (F.map_comp _ _).symm.trans
    ((congrArg F.map (pull_roos v)).trans (F.map_comp _ _))

/-- Pullback of algebras induces geometric pullback on derived sections. -/
theorem pull_delta :
    (total P.obj.carrier).map (pull v) ≫ (toDelta P X).hom =
      (toDelta P Y).hom ≫ deltaPullback P v := by
  apply (cancel_epi (roosToTotalIso P Y).hom).mp
  rw [← Category.assoc, pull_total, Category.assoc, toDelta_roos, ← Category.assoc,
    toDelta_roos, roosToDelta_natural]

end Pull

section Completed

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Z : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
  (p : Nat.Primes) [Fact p.val.Prime]

theorem roosToTotalComplexIso_completed :
    roosToTotalComplexIso (completedBP p N) (adamsOver p N f) =
      Prismatic.roosToTotalComplexIso f N p := rfl

theorem roosToTotalIso_completed :
    roosToTotalIso (completedBP p N) (adamsOver p N f) =
      Prismatic.roosToTotalIso f N p := rfl

theorem toDelta_completed :
    toDelta (completedBP p N) (adamsOver p N f) = AdamsPullback.toDelta f N p := rfl

theorem pull_completed (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (v : adamsOver p N g ⟶ adamsOver p N f) :
    pull v = AdamsPullback.restriction f g N p v := rfl

end Completed

end Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra
