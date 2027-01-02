module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Reindex

/-!
# Reduction of the derived Witt tower

Paper: BMS §5. The sequence from the tower to its tail gives a distinguished
triangle after taking derived sections. The tail projection and the comparison
of a constant tower with its value are isomorphisms on derived sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory Pretriangulated

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {C : Type 2} [Category.{1} C] [Abelian C] (G : C ⥤ AddCommGrpCat.{1}) [G.Additive]

private def predecessor : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj n := op (n.unop - 1)
  map f := (homOfLE (Nat.sub_le_sub_right (leOfHom f.unop) 1)).op

private def succAdj : successor ⊣ predecessor where
  unit := { app := fun n => (homOfLE (Nat.le_of_eq (Nat.add_sub_cancel n.unop 1))).op }
  counit := { app := fun n => (homOfLE (show n.unop ≤ n.unop - 1 + 1 by omega)).op }

private def constAdj :
    (evaluation ℕᵒᵖ C).obj (op 0) ⊣ Functor.const ℕᵒᵖ where
  unit :=
    { app := fun T =>
        { app := fun n => T.map (homOfLE (Nat.zero_le n.unop)).op
          naturality := by
            intro n m f
            erw [Functor.const_obj_map, Category.comp_id, ← T.map_comp]
            congr 1 }
      naturality := fun _ _ f => NatTrans.ext <| funext fun n =>
        (f.naturality (homOfLE (Nat.zero_le n.unop)).op).symm }
  counit := { app := fun _ => 𝟙 _ }
  left_triangle_components T := by
    change T.map _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (congrArg T.map (Subsingleton.elim _ (𝟙 (op 0)))).trans (T.map_id _)
  right_triangle_components X := by ext; exact Category.id_comp _

private theorem restriction_iso {D : Type 2} [Category.{1} D] [HasLimitsOfShape ℕᵒᵖ D]
    (V : ℕᵒᵖ ⥤ D) :
    IsIso (limMap (transition V)) := by
  refine ⟨limit.pre V successor, ?_, ?_⟩
  · apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.pre_π, limMap_π, Category.id_comp]
    exact limit.w (successor ⋙ V) (homOfLE (Nat.le_succ n.unop)).op
  · apply limit.hom_ext
    intro n
    rw [Category.assoc, limMap_π, limit.pre_π_assoc, Category.id_comp]
    exact limit.w V (homOfLE (Nat.le_succ n.unop)).op

private def constantIso : Functor.const ℕᵒᵖ ⋙ towerSections G ≅ G := by
  let e (X : C) : limit ((Functor.const ℕᵒᵖ).obj X ⋙ G) ≅ G.obj X :=
    { hom := limit.π _ (op 0)
      inv := limit.lift ((Functor.const ℕᵒᵖ).obj X ⋙ G) { pt := G.obj X, π :=
        { app := fun _ => 𝟙 _
          naturality := by intros; simp } }
      hom_inv_id := by
        apply limit.hom_ext
        intro n
        rw [Category.assoc, limit.lift_π]
        change limit.π ((Functor.const ℕᵒᵖ).obj X ⋙ G) (op 0) ≫ 𝟙 _ = 𝟙 _ ≫ limit.π ((Functor.const ℕᵒᵖ).obj X ⋙ G) n
        rw [Category.id_comp]
        have h := limit.w ((Functor.const ℕᵒᵖ).obj X ⋙ G) (homOfLE (Nat.zero_le n.unop)).op
        dsimp only [Functor.comp_map, Functor.const_obj_map] at h
        erw [G.map_id, Category.comp_id] at h
        exact h.symm.trans (Category.comp_id _).symm
      inv_hom_id := limit.lift_π _ _ }
  exact NatIso.ofComponents e (fun {X Y} f =>
    limMap_π (Functor.whiskerRight ((Functor.const ℕᵒᵖ).map f) G) (op 0))

variable [EnoughInjectives C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]

local notation "R" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0 ⋙ Functor.rightDerivedFunctorPlus (towerSections G) ⋙ Plus.ι
local notation "P" => Functor.obj (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C) successor


/-- A constant inverse system of injectives is injective, by evaluation at zero. -/
theorem const_preserves_injectives (D : Type 2) [Category.{1} D] [Abelian D] :
    (Functor.const ℕᵒᵖ : D ⥤ _).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constAdj

section

variable [HasLimitsOfShape ℕᵒᵖ C]
local notation "L" => (lim : (ℕᵒᵖ ⥤ C) ⥤ C)

/-- Passing to the tail by the transition maps preserves the derived limit,
also when products in the coefficient category need not be exact. -/
theorem derived_limit_transition_isIso [(L).Additive] (T : ℕᵒᵖ ⥤ C) :
    IsIso (Plus.ι.map ((L).rightDerivedFunctorPlus.map
      ((Plus.singleFunctor _ 0).map (transition T)))) := by
  have : (P).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (succAdj.whiskerLeft C)
  have : PreservesFiniteLimits P := ⟨by intros; infer_instance⟩
  have : PreservesFiniteColimits P := ⟨by intros; infer_instance⟩
  let τ : P ⟶ 𝟭 _ :=
    { app := transition
      naturality := fun X Y f => NatTrans.ext <| funext fun n =>
        (f.naturality (homOfLE (Nat.le_succ n.unop)).op).symm }
  exact derived_reindex L P (𝟭 _) τ (fun X => restriction_iso X) T

end

private theorem restriction_derived (T : ℕᵒᵖ ⥤ C) :
    IsIso ((R).map (transition T)) := by
  have : (P).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (succAdj.whiskerLeft C)
  have : PreservesFiniteLimits P := ⟨by intros; infer_instance⟩
  have : PreservesFiniteColimits P := ⟨by intros; infer_instance⟩
  let τ : P ⟶ 𝟭 _ :=
    { app := transition
      naturality := fun X Y f => NatTrans.ext <| funext fun n =>
        (f.naturality (homOfLE (Nat.le_succ n.unop)).op).symm }
  exact derived_reindex (towerSections G) P (𝟭 _) τ (fun X => restriction_iso (X ⋙ G)) T

private def constantDerived (X : C) :
    (R).obj ((Functor.const ℕᵒᵖ).obj X) ≅
      Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)) := by
  have : (Functor.const ℕᵒᵖ : C ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constAdj
  exact derived_precompose (towerSections G) (Functor.const ℕᵒᵖ) G (constantIso G) X

/-- The derived reduction triangle for a sequence whose tail fits into the
short exact sequence of Witt truncations. -/
theorem reduction_triangle (p : ℕ) (T : ℕᵒᵖ ⥤ C) (X : C)
    (h : ∃ (f : T ⟶ successor ⋙ T)
      (g : successor ⋙ T ⟶ (Functor.const ℕᵒᵖ).obj X) (h : f ≫ g = 0),
      (ShortComplex.mk f g h).ShortExact ∧ f ≫ transition T = p • 𝟙 T)
    {Y : DerivedCategory AddCommGrpCat.{1}} (e : Y ≅ (R).obj T) :
    ∃ (s : Y ⟶ Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)))
      (t : Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)) ⟶
        Y⟦(1 : ℤ)⟧), Triangle.mk (p • 𝟙 Y) s t ∈ distTriang _ := by
  obtain ⟨f,g,w,hs,hf⟩ := h
  let H := (towerSections G).rightDerivedFunctorPlus ⋙ Plus.ι
  let L := H.mapTriangle.obj (Triangle.mk ((Plus.singleFunctor _ 0).map f)
    ((Plus.singleFunctor _ 0).map g) (Stacks.DerivedIndexing.singleδPlus hs))
  have hL : L ∈ distTriang _ :=
    H.map_distinguished _ (Stacks.DerivedIndexing.singleTrianglePlus_distinguished hs)
  have := restriction_derived G T
  let j : Y ≅ L.obj₂ := e ≪≫ (asIso ((R).map (transition T))).symm
  let k : L.obj₃ ≅ _ := constantDerived G X
  refine ⟨j.hom ≫ L.mor₂ ≫ k.hom, k.inv ≫ L.mor₃ ≫ e.inv⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ hL _ (Triangle.isoMk _ _ e j k.symm ?_ ?_ ?_)
  · symm
    change e.hom ≫ (R).map f = (p • 𝟙 Y) ≫ e.hom ≫ inv ((R).map (transition T))
    rw [← cancel_mono ((R).map (transition T)), Category.assoc, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, ← Functor.map_comp, hf,
      Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]
  · exact (by simp only [Triangle.mk_mor₂, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])
  · simp only [Triangle.mk_mor₃, Iso.symm_hom, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
