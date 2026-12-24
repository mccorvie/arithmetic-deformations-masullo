module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
public import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Milnor_Imports

/-! # Testing a family of cones by its Milnor augmentations

The prefix resolution from `SinglePresentation` works for arbitrary towers.
Here the input is a comparison to the Milnor fibre, so the criterion also
applies to the realized cone, which need not be a strict inverse limit. -/

public section
noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory Limits Opposite CountableMilnorTower Masullo.ADII.Higher.IAlgebra

namespace Milnor

section Prefixes

-- The Milnor fibers of the eventually constant prefixes give a resolution of the
-- whole diagram. Their augmentations are quasi-isomorphisms because each prefix
-- has a split difference map and limit equal to its last term.
private def truncateAt (n : ℕᵒᵖ) : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj k := op (min n.unop k.unop)
  map f := (homOfLE (min_le_min_left _ (leOfHom f.unop))).op

private def prefixMap {n m : ℕᵒᵖ} (f : n ⟶ m) :
    truncateAt n ⟶ truncateAt m where
  app k := (homOfLE (min_le_min_right _ (leOfHom f.unop))).op

private def prefixFrom (n : ℕᵒᵖ) : (Functor.const ℕᵒᵖ).obj n ⟶
    truncateAt n where
  app k := (homOfLE (min_le_left n.unop k.unop)).op

private def prefixTo (n : ℕᵒᵖ) : 𝟭 ℕᵒᵖ ⟶ truncateAt n where
  app k := (homOfLE (min_le_right n.unop k.unop)).op

variable {A : Type} [CommRing A]

private def resolve : (Tower.{0, 0} (A := A)) ⥤ (ℕᵒᵖ ⥤ (Tower.{0, 0} (A := A))) where
  obj F :=
    { obj := fun n ↦ truncateAt n ⋙ F
      map := fun f ↦ Functor.whiskerRight (prefixMap f) F
      map_id := fun n ↦ NatTrans.ext (funext fun k ↦ by
        exact (congrArg F.map (Subsingleton.elim _ (𝟙 _))).trans (F.map_id _))
      map_comp := fun f g ↦ NatTrans.ext (funext fun k ↦ by
        exact (congrArg F.map (Subsingleton.elim _ (_ ≫ _))).trans (F.map_comp _ _)) }
  map φ :=
    { app := fun n ↦ Functor.whiskerLeft (truncateAt n) φ
      naturality := fun _ _ f ↦ NatTrans.ext (funext fun k ↦
        φ.naturality ((prefixMap f).app k)) }
  map_id _ := rfl
  map_comp _ _ := rfl

private def constCone (B : CochainComplex (ModuleCat.{0} A) ℤ) :
    Cone ((Functor.const ℕᵒᵖ).obj B) :=
  ⟨B, 𝟙 _⟩

private def comparison :
    𝟭 (CochainComplex (ModuleCat.{0} A) ℤ) ⟶ Functor.const ℕᵒᵖ ⋙
      countableMilnorFunctor.{0, 0} (A := A) :=
  augmentationNatTrans _ _ (fun _ ↦ 𝟙 _) (fun _ _ ↦ Category.comp_id _)

private def restrict :
    countableMilnorFunctor.{0, 0} (A := A) ⋙ Functor.const ℕᵒᵖ ⟶
      resolve ⋙ (Functor.whiskeringRight _ _ _).obj
        (countableMilnorFunctor.{0, 0} (A := A)) where
  app F :=
    { app := fun n ↦ (countableMilnorFunctor.{0, 0} (A := A)).map (Functor.whiskerRight (prefixTo n) F)
      naturality := fun n m f ↦ by
        let M := countableMilnorFunctor.{0, 0} (A := A)
        change 𝟙 _ ≫ M.map (Functor.whiskerRight (prefixTo m) F) =
          M.map (Functor.whiskerRight (prefixTo n) F) ≫
            M.map (Functor.whiskerRight (prefixMap f) F)
        rw [Category.id_comp, ← M.map_comp]
        apply congrArg M.map
        apply NatTrans.ext
        funext k
        exact (congrArg F.map (Subsingleton.elim _ _)).trans
          (F.map_comp ((prefixTo n).app k) ((prefixMap f).app k)) }
  naturality F G φ := NatTrans.ext (funext fun n ↦ by
    let M := countableMilnorFunctor.{0, 0} (A := A)
    change M.map φ ≫ M.map (Functor.whiskerRight (prefixTo n) G) =
      M.map (Functor.whiskerRight (prefixTo n) F) ≫
        M.map (Functor.whiskerLeft (truncateAt n) φ)
    rw [← M.map_comp, ← M.map_comp]
    apply congrArg M.map
    exact NatTrans.ext (funext fun k ↦ (φ.naturality ((prefixTo n).app k)).symm))

private def prefixCone (F : Tower.{0, 0} (A := A)) (n : ℕᵒᵖ) :
    Cone (truncateAt n ⋙ F) :=
  { pt := F.obj n
    π :=
      { app := fun k ↦ F.map ((prefixFrom n).app k)
        naturality := fun _ _ _ ↦ (Category.id_comp _).trans
          ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)) } }

private def prefixLimit (F : Tower.{0, 0} (A := A)) (n : ℕᵒᵖ) :
    IsLimit (prefixCone F n) := by
  let e : (truncateAt n).obj n = n := congrArg op (min_self n.unop)
  refine
    { lift := fun s ↦ s.π.app n ≫ F.map (eqToHom e)
      fac := ?_
      uniq := ?_ }
  · intro s k
    let j := op (max n.unop k.unop)
    let f : j ⟶ n := (homOfLE (le_max_left _ _)).op
    let g : j ⟶ k := (homOfLE (le_max_right _ _)).op
    calc
      (s.π.app n ≫ F.map (eqToHom e)) ≫ (prefixCone F n).π.app k =
          s.π.app j ≫ F.map
            ((truncateAt n).map f ≫ eqToHom e ≫ (prefixFrom n).app k) := by
        rw [← s.w f, Functor.comp_map]
        simp only [prefixCone, Functor.map_comp,
          Category.assoc]
      _ = s.π.app j ≫ (truncateAt n ⋙ F).map g :=
        congrArg (s.π.app j ≫ ·) (congrArg F.map (Subsingleton.elim _ _))
      _ = s.π.app k := s.w g
  · intro s
    change ∀ m : s.pt ⟶ F.obj n, _ → m = s.π.app n ≫ F.map (eqToHom e)
    intro m hm
    have h := congrArg (· ≫ F.map (eqToHom e)) (hm n)
    have h' : F.map ((prefixFrom n).app n) ≫ F.map (eqToHom e) = 𝟙 (F.obj n) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))
    exact ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) h').trans (Category.comp_id _))).symm.trans h

private def unitApp (F : Tower.{0, 0} (A := A)) (n : ℕᵒᵖ) :
    F.obj n ⟶ (countableMilnorFunctor.{0, 0} (A := A)).obj (truncateAt n ⋙ F) :=
  (TowerAugmentation.ofCone (prefixCone F n)).augmentationMap

private def unit :
    𝟭 (Tower.{0, 0} (A := A)) ⟶
      resolve ⋙ (Functor.whiskeringRight _ _ _).obj
        (countableMilnorFunctor.{0, 0} (A := A)) where
  app F :=
    { app := unitApp F
      naturality := fun n m f ↦
        TowerAugmentation.augmentationMap_naturality
          (TowerAugmentation.ofCone (prefixCone F n))
          (TowerAugmentation.ofCone (prefixCone F m)) (F.map f)
          (Functor.whiskerRight (prefixMap f) F) (fun _ ↦
            (F.map_comp _ _).symm.trans ((congrArg F.map (Subsingleton.elim _ _)).trans
              (F.map_comp _ _))) }
  naturality F G φ := NatTrans.ext (funext fun n ↦
    TowerAugmentation.augmentationMap_naturality
      (TowerAugmentation.ofCone (prefixCone F n))
      (TowerAugmentation.ofCone (prefixCone G n))
      (φ.app n) (Functor.whiskerLeft (truncateAt n) φ) (fun k ↦
        (φ.naturality ((prefixFrom n).app (op k))).symm))

private theorem unit_quasiIso (F : Tower.{0, 0} (A := A)) (n : ℕᵒᵖ) :
    QuasiIso (unitApp F n) := by
  let s := prefixCone F n
  have he : Epi (oneMinusShift (truncateAt n ⋙ F)) :=
    (Stacks.InverseSystem.isSplitEpi_milnorDifference_functor _ n.unop (fun k hk ↦ by
      let f := (homOfLE (Nat.le_succ k)).op
      have h : (truncateAt n).obj (op (k + 1)) =
          (truncateAt n).obj (op k) := congrArg op
        ((min_eq_left (hk.trans (Nat.le_succ k))).trans (min_eq_left hk).symm)
      have : IsIso ((truncateAt n).map f) := by
        rw [show (truncateAt n).map f = eqToHom h from Subsingleton.elim _ _]
        infer_instance
      exact F.map_isIso _)).epi
  have hl := prefixLimit F n
  have hker := isLimitKernelForkOfCone s hl
  let B := ShortComplex.mk (TowerAugmentation.ofCone s).productLift
    (oneMinusShift (truncateAt n ⋙ F)) (TowerAugmentation.productLift_oneMinusShift _)
  have hB : B.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel B hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := he }
  have h := CochainComplex.mappingCocone.quasiIso_lift_of_shortExact hB
  unfold CochainComplex.mappingCocone.liftShortComplex at h
  unfold unitApp TowerAugmentation.augmentationMap
  exact h

local notation "Ch" => CochainComplex (ModuleCat A : Type 1) ℤ
local notation "W" => HomologicalComplex.quasiIso (ModuleCat A : Type 1) (ComplexShape.up ℤ)
local notation "V" => diagramEquivalences (W) ℕᵒᵖ
local notation "M" => (countableMilnorFunctor (A := A) : (ℕᵒᵖ ⥤ Ch) ⥤ Ch)
local notation "P" => resolve ⋙ Functor.obj (Functor.whiskeringRight _ _ _) (M)

private theorem invariant : V ≤ (W).inverseImage (M) :=
  fun _ _ φ hφ ↦ map_quasiIso_and_milnor_triangle.1 φ (fun n ↦ hφ (op n))

private theorem prefix_invariant : V ≤ (V).inverseImage (P) :=
  fun _ _ φ hφ n ↦ map_quasiIso_and_milnor_triangle.1
    (Functor.whiskerLeft (truncateAt n) φ) (fun _ ↦ hφ _)

private theorem factors (B : Ch) :
    (Functor.const ℕᵒᵖ).map (comparison.app B) ≫
      restrict.app ((Functor.const ℕᵒᵖ).obj B) = unit.app ((Functor.const ℕᵒᵖ).obj B) := by
  apply NatTrans.ext
  funext n
  let D := (Functor.const ℕᵒᵖ).obj B
  let a := TowerAugmentation.ofCone (constCone B)
  let b := TowerAugmentation.ofCone (prefixCone D n)
  let f := Functor.whiskerRight (prefixTo n) D
  have h := TowerAugmentation.augmentationMap_naturality a b (𝟙 B) f
    (fun k ↦ (Category.comp_id (𝟙 B)).trans (Category.id_comp (𝟙 B)).symm)
  exact h.symm.trans (Category.id_comp b.augmentationMap)

private theorem comparison_eq {T : Tower.{0, 0} (A := A)} (s : Cone T) :
    comparison.app s.pt ≫ (M).map s.π = (TowerAugmentation.ofCone s).augmentationMap := by
  let a := TowerAugmentation.ofCone (constCone s.pt)
  let b := TowerAugmentation.ofCone s
  have h := TowerAugmentation.augmentationMap_naturality a b (𝟙 s.pt) s.π
    (fun k ↦ (Category.id_comp (s.π.app (op k))).trans
      (Category.id_comp (s.π.app (op k))).symm)
  exact h.symm.trans (Category.id_comp b.augmentationMap)

/-- A quasi-isomorphism to the Milnor fibre via the given legs represents
all coherent cones in the localized category of diagrams. -/
theorem universal {T : Tower.{0, 0} (A := A)} (s : Cone T)
    (h : QuasiIso (TowerAugmentation.ofCone s).augmentationMap) :
    IsHomotopyLimitCone (W) s.π :=
  Precision.criterion (W) (M) (P) comparison restrict unit s.π invariant prefix_invariant
    factors (unit_quasiIso T) (by rw [comparison_eq]; exact h)

/-- The same test with arbitrary parameters, localizing the whole diagram
category at pointwise quasi-isomorphisms. -/
theorem family {J : Type*} [Category* J] {T : ℕᵒᵖ ⥤ J ⥤ Ch} (s : Cone T)
    (h : ∀ j, QuasiIso (TowerAugmentation.ofCone
      (((evaluation J _).obj j).mapCone s)).augmentationMap) :
    IsHomotopyLimitCone (diagramEquivalences (W) J) s.π := by
  refine Precision.resolve_family (W) (M) (P) comparison restrict unit invariant
    prefix_invariant factors s.π (fun j ↦ unit_quasiIso _) ?_
  intro j
  exact (comparison_eq (((evaluation J _).obj j).mapCone s)).symm ▸ h j

end Prefixes
end Milnor
end Masullo.Complete.Relative.BERealization
