module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Rings
import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Tower_Imports

/-! # Descent and completion of the framed tower
Complete, Theorem I.3.4.2.1, pp. 96–97. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Site Masullo.ADII.Site.Lifting
open Frame Frame.TaylorEquivalence ListDescent
local notation "J" => (ℕ+)ᵒᵖ
local notation "Δ" => SimplexCategory
local notation "Shape" => Δ × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable (F : Frame)

/-- Simultaneous reduction in factorial and parameter order. -/
@[expose] def tower : J ⥤ Δ ⥤ CommRingCat.{0} :=
  Functor.diag J ⋙ (Functor.curry.obj F.diagonalDiagram).flip

theorem tower_surj : SurjSteps (tower F) := by
  intro n a y
  let p := (op (n+1), op (n+1))
  let q := (op n, op n)
  let f : p ⟶ q := (orderStep n, orderStep n)
  let u := F.simplexMap (t := (a,p)) (u := (a,q)) (𝟙 a, f)
  change ∃ x, u x = y
  induction y using F.diagonalRing_induction (a,q) with
  | tmul r b =>
    obtain ⟨z, rfl⟩ := polyResidue_surjective F.dim (a,q) b
    refine ⟨F.fromChart (a,p) r * F.fromPoly (a,p) (polyResidue F.dim (a,p) z), ?_⟩
    exact (map_mul u _ _).trans (congrArg₂ (· * ·) (F.simplexMap_precision_chart a f r)
      (F.simplexMap_precision_poly a f z))
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add u _ _).trans (congrArg₂ (· + ·) ha hb)⟩

theorem tower_nil : NilKernels (tower F) := by
  intro n a x hx
  apply F.diagonalAugmentation_nil (a, op (n+1), op (n+1)) x
  exact (F.simplexMap_augmentation (t := (a, op (n+1), op (n+1))) (u := (a, op n, op n))
    (𝟙 a, orderStep n, orderStep n) x).symm.trans
      ((congrArg (F.diagonalAugmentation (a, op n, op n)) hx).trans (map_zero _))

attribute [local instance] diagonal_initial

private def component (a : Δ) : F.completedDiagonal.obj a ≅ (limit (tower F)).obj a :=
  let D := (Functor.curry.obj F.diagonalDiagram).obj a
  (limitIsoLimitCurryCompLim D).symm ≪≫ (Functor.Initial.limitIso (Functor.diag J) D).symm ≪≫
    (limitObjIsoLimitCompEvaluation (tower F) a).symm

private theorem component_proj (a : Δ) (n : ℕ+) :
    (component F a).hom ≫ (limit.π (tower F) (op n)).app a =
      CommRingCat.ofHom (F.completedProj a n n) := by
  let D := (Functor.curry.obj F.diagonalDiagram).obj a
  change ((limitIsoLimitCurryCompLim D).inv ≫ ((Functor.Initial.limitIso (Functor.diag J) D).inv ≫
    (limitObjIsoLimitCompEvaluation (tower F) a).inv)) ≫ _ = _
  rw [Category.assoc]
  erw [Category.assoc (Functor.Initial.limitIso (Functor.diag J) D).inv,
    limitObjIsoLimitCompEvaluation_inv_π_app (tower F)]
  erw [completedProj_def]
  exact (congrArg ((limitIsoLimitCurryCompLim D).inv ≫ ·)
    (limit.pre_π D (Functor.diag J) (op n))).trans
    (limitIsoLimitCurryCompLim_inv_π D (j := op n) (k := op n))

private theorem proj_ext {X : CommRingCat.{0}} {a : Δ}
    {f g : X ⟶ (limit (tower F)).obj a}
    (h : ∀ n : ℕ+, f ≫ (limit.π (tower F) (op n)).app a =
      g ≫ (limit.π (tower F) (op n)).app a) : f = g := by
  apply (cancel_mono (limitObjIsoLimitCompEvaluation (tower F) a).hom).mp
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [Category.assoc, Category.assoc, limitObjIsoLimitCompEvaluation_hom_π]
  exact h n

/-- The iterated completed diagonal compared to the cofinal tower. -/
def completion : F.completedDiagonal ≅ limit (tower F) :=
  NatIso.ofComponents (component F) (by
    intro a b f
    refine proj_ext F fun n => ?_
    rw [Category.assoc, Category.assoc (component F a).hom,
      (limit.π (tower F) (op n)).naturality, ← Category.assoc (component F a).hom]
    erw [component_proj, component_proj]
    exact ConcreteCategory.hom_ext _ _ (F.completedDiagonal_map_proj f n n))

theorem completion_proj (a : Δ) (n : ℕ+) :
    (completion F).hom.app a ≫ (limit.π (tower F) (op n)).app a =
      CommRingCat.ofHom (F.completedProj a n n) :=
  component_proj F a n

/-- The finite rings with all simplex and order operators. -/
@[expose] def levels := systemRings (tower F)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Taylor expansion and
reduction, with inverse given by reconstruction and differentiation. -/
def finiteEquiv : F.Connection ≌ Cart (levels F) :=
  letI := FrameChange.bc_iso (completion F)
  (taylorEquiv F).symm.trans ((bc (completion F).hom).asEquivalence.trans
    (reduceTo _ (tower_surj F) (tower_nil F)))

end
section
variable {F G : Frame} (f : F.diagonalDiagram ⟶ G.diagonalDiagram)

/-- Restriction at equal orders. -/
@[expose] def towerMap : tower F ⟶ tower G :=
  Functor.whiskerLeft (Functor.diag J) ((flipFunctor _ _ _).map (Functor.curry.map f))

@[expose] def levelMap : levels F ⟶ levels G :=
  Functor.whiskerLeft (opOpEquivalence _).functor
    (Functor.uncurry.map ((flipFunctor _ _ _).map (towerMap f)))

/-- The restriction on completed cosimplicial rings. -/
def completedMap : F.completedDiagonal ⟶ G.completedDiagonal :=
  (completion F).hom ≫ lim.map (towerMap f) ≫ (completion G).inv

theorem completedMap_proj (a : Δ) (n : ℕ+) :
    (completedMap f).app a ≫ CommRingCat.ofHom (G.completedProj a n n) =
      CommRingCat.ofHom (F.completedProj a n n) ≫ f.app (a, op n, op n) := by
  have he : completedMap f ≫ (completion G).hom = (completion F).hom ≫ lim.map (towerMap f) := by
    rw [completedMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hh := NatTrans.congr_app ((Category.assoc (completedMap f) (completion G).hom
    (limit.π (tower G) (op n))).symm.trans ((congrArg (· ≫ limit.π (tower G) (op n)) he).trans
      ((Category.assoc _ _ _).trans (congrArg ((completion F).hom ≫ ·) (limMap_π _ _))))) a
  simp only [NatTrans.comp_app, ← Category.assoc] at hh
  erw [← completion_proj G, ← completion_proj F, ← Category.assoc]
  exact hh


/-- Restriction of connections via the genuine map of completed diagonals. -/
@[expose] def pullConnection : F.Connection ⥤ G.Connection :=
  (taylorEquiv F).inverse ⋙ bc (completedMap f) ⋙ (taylorEquiv G).functor

/-- Taylor expansion of the restricted connection is scalar extension
at every order. The comparison includes all transition maps. -/
def pullFinite (P : Extension (levelMap f)) :
    pullConnection f ⋙ (finiteEquiv G).functor ≅ (finiteEquiv F).functor ⋙ P.push := by
  let v := lim.map (towerMap f)
  let e := towerChange v (tower_surj F) (tower_nil F) (tower_surj G) (tower_nil G) P
    (fun a n => NatTrans.congr_app (limMap_π (towerMap f) n) a)
  let r := (reduceTo _ (tower_surj G) (tower_nil G)).functor
  let k := (completion F).hom ≫ v
  let w := FrameChange.compIso (completedMap f) (completion G).hom k
    (by rw [completedMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact Functor.isoWhiskerLeft ((taylorEquiv F).inverse ⋙ bc (completedMap f))
    (Functor.isoWhiskerRight (taylorEquiv G).unitIso.symm (bc (completion G).hom ⋙ r)) ≪≫
    Functor.isoWhiskerLeft (taylorEquiv F).inverse
      (Functor.isoWhiskerRight (w ≪≫ (FrameChange.compIso (completion F).hom v k rfl).symm) r ≪≫
       Functor.isoWhiskerLeft (bc (completion F).hom) e)

end
end Masullo.Complete.Crystals.FramedEtale
