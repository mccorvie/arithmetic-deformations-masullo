module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Universal
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Reduction_Imports

/-! Complete Proposition I.3.1.4.2, p. 81. Transport the comparison
modulo the cyclotomic divisor through the derived limit. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.Reduction

open CategoryTheory Limits Pretriangulated DerivedCategory HomologicalComplex CochainComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "upZ" => ComplexShape.up ℤ
local notation "eN" => ComplexShape.embeddingUpNat

section Linearity

variable {A : Type} [CommRing A]

-- Adapted from PartII.Chapter2.Globalisation.Comparison.
-- Linearity by uniqueness of the derived natural transformation (StacksFrontier
-- Algebra.Homology.DerivedCategory.RightDerivedLinear).
private theorem derived_linear (R : Type*) [Ring R]
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    [Preadditive C] [Preadditive D] [Preadditive H]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [CategoryTheory.Linear R H]
    {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W] [Functor.Linear R L]
    {F : C ⥤ H} (RF : D ⥤ H) (α : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
    [Functor.Linear R F] : Functor.Linear R RF := by
  rw [Functor.linear_iff]
  intro Y r
  let γ₁ : RF ⟶ RF :=
    { app Z := RF.map (r • 𝟙 Z)
      naturality Z Z' g := by
        rw [← RF.map_comp, ← RF.map_comp]
        congr 1
        simp [Linear.smul_comp, Linear.comp_smul] }
  let γ₂ : RF ⟶ RF :=
    { app Z := r • 𝟙 (RF.obj Z)
      naturality Z Z' g := by simp [Linear.smul_comp, Linear.comp_smul] }
  have hcomp : α ≫ Functor.whiskerLeft L γ₁ = α ≫ Functor.whiskerLeft L γ₂ := by
    ext Z
    have h₁ : RF.map (r • 𝟙 (L.obj Z)) = (L ⋙ RF).map (r • 𝟙 Z) := by
      rw [Functor.comp_map, L.map_smul, L.map_id]
    have h₂ : α.app Z ≫ (L ⋙ RF).map (r • 𝟙 Z) = r • α.app Z := by
      rw [← α.naturality (r • 𝟙 Z), F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp]
    change α.app Z ≫ RF.map (r • 𝟙 (L.obj Z)) = α.app Z ≫ (r • 𝟙 (RF.obj (L.obj Z)))
    rw [h₁, h₂]
    simp
  exact NatTrans.congr_app (RF.rightDerived_ext α W RF γ₁ γ₂ hcomp) Y

private theorem q_linear {C : Type*} [Category* C] [Abelian C] [Linear A C] :
    (DerivedCategory.Plus.Q (C := C)).Linear A := by
  rw [Functor.linear_iff]
  intro Z a
  apply DerivedCategory.Plus.ι.map_injective
  exact (Functor.linear_iff (R := A) DerivedCategory.Q).mp inferInstance Z.obj a

private theorem plus_linear {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear A C] [Linear A D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [F.Linear A] :
    F.rightDerivedFunctorPlus.Linear A := by
  have := q_linear (A := A) (C := C)
  have := q_linear (A := A) (C := D)
  have : F.mapCochainComplexPlus.Linear A := by
    rw [Functor.linear_iff]
    intro K r
    apply (CochainComplex.Plus.ι D).map_injective
    exact (Functor.linear_iff (R := A) (F.mapHomologicalComplex _)).mp inferInstance K.obj r
  exact derived_linear A (CochainComplex.Plus.quasiIso C)
    F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit

end Linearity

/-- Reduction inverts a map exactly when multiplication by the scalar is
invertible on its cone. Linearity transports this condition through the
derived functor. -/
private theorem reduced {C : Type*} [Category* C] [Abelian C] [Linear Habiro C]
    [EnoughInjectives C] (F : C ⥤ ModH) [F.Additive] [F.Linear Habiro]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (x : Habiro) (hx : IsLeftRegular x)
    (hi : QuasiIso (x • 𝟙 (mappingCone f.hom))) :
    IsIso ((derivedReduction x).map (DerivedCategory.Plus.ι.map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)))) := by
  have := plus_linear (A := Habiro) F
  obtain ⟨W, g, d, hd⟩ := distinguished_cocone_triangle (DerivedCategory.Plus.Q.map f)
  let T := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have hW : IsIso (x • 𝟙 W) := by
    let e : DerivedCategory.Plus.ι.obj W ≅ DerivedCategory.Q.obj (mappingCone f.hom) :=
      Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
        (DerivedCategory.Plus.ι.map_distinguished _ hd)
        (DerivedCategory.mappingCone_triangle_distinguished f.hom)
        (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm))
    refine (isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι).mp ?_
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have h : IsIso (x • 𝟙 (DerivedCategory.Q.obj (mappingCone f.hom))) := by
      rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
      infer_instance
    refine (isIso_comp_right_iff _ e.hom).mp ?_
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id e.hom, ← Linear.comp_smul]
    exact IsIso.comp_isIso' e.isIso_hom h
  have ht : IsIso (x • 𝟙 (T.obj W)) := by
    rw [← T.map_id, ← T.map_smul]
    infer_instance

  exact (isIso_derivedReduction_map_iff (T.map_distinguished _ hd) hx).mpr ht

variable {I : Type} [SmallCategory I]

private def transpose (G : I ⥤ Cx) : CochainComplex (I ⥤ ModH) ℤ where
  X n := G ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft G (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun t => (G.obj t).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun t => (G.obj t).d_comp_d i j k)

private def evalMap (K : CochainComplex (I ⥤ ModH) ℤ) : I ⥤ Cx where
  obj t := (((evaluation I ModH).obj t).mapHomologicalComplex upZ).obj K
  map a := (NatTrans.mapHomologicalComplex ((evaluation I ModH).map a) upZ).app K
  map_id t := HomologicalComplex.hom_ext _ _ fun n => (K.X n).map_id t
  map_comp a b := HomologicalComplex.hom_ext _ _ fun n => (K.X n).map_comp a b

private def evalIso (K : I ⥤ CochainComplex ModH ℕ) :
    evalMap ((diagramComplex K).extend eN) ≅ K ⋙ (eN).extendFunctor ModH :=
  NatIso.ofComponents
    (fun t => (mapHomologicalComplexExtendIso ((evaluation I ModH).obj t) (diagramComplex K) eN).symm)
    (fun {i _} a => mapHomologicalComplexExtendIso_inv_naturality_functor
      ((evaluation I ModH).obj i) (diagramComplex K) ((evaluation I ModH).map a) eN)

private def liftMap {K : CochainComplex (I ⥤ ModH) ℤ} {L : I ⥤ Cx} (f : evalMap K ⟶ L) :
    K ⟶ transpose L where
  f n :=
    { app := fun t => (f.app t).f n
      naturality := fun _ _ a => congrArg (fun g => g.f n) (f.naturality a) }
  comm' i j _ := NatTrans.ext (funext fun t => (f.app t).comm i j)

private theorem cone {K : CochainComplex (I ⥤ ModH) ℤ} {L : I ⥤ Cx} (f : evalMap K ⟶ L)
    (r : Habiro) (hr : IsLeftRegular r)
    (hf : ∀ t, IsIso ((derivedReduction r).map (DerivedCategory.Q.map (f.app t)))) :
    QuasiIso (r • 𝟙 (mappingCone (liftMap f))) := by
  let v := liftMap f
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun U => ?_
  let E := ((evaluation I ModH).obj U).mapHomologicalComplex upZ
  let e := mappingCone.mapHomologicalComplexIso v ((evaluation I ModH).obj U)
  change QuasiIso (E.map (r • 𝟙 (mappingCone v)))
  have he : E.map (r • 𝟙 (mappingCone v)) = r • 𝟙 (E.obj (mappingCone v)) := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  have hc : (r • 𝟙 (E.obj (mappingCone v))) ≫ e.hom =
      e.hom ≫ (r • 𝟙 (mappingCone (E.map v))) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rw [he, ← quasiIso_iff_comp_right _ e.hom, hc, quasiIso_iff_comp_left]
  change QuasiIso (r • 𝟙 (mappingCone (f.app U)))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _) hr).mp
    (hf U)

private theorem bounded (G : I ⥤ Cx) (hb : ∃ b : ℤ, ∀ n < b, ∀ i, IsZero ((G.obj i).X n)) :
    CochainComplex.plus _ (transpose G) := by
  obtain ⟨b, h⟩ := hb
  refine ⟨b, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.ext (funext fun i => (IsZero.iff_id_eq_zero _).mp (h n hn i))

private theorem limit_iso (G : I ⥤ Cx) (h : CochainComplex.plus _ (transpose G))
    (hi : ∀ n, Injective ((transpose G).X n)) :
    Nonempty (DerivedCategory.Plus.ι.obj (lim.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj ⟨transpose G, h⟩)) ≅ DerivedCategory.Q.obj (limit G)) := by
  let T := lim (J := I) (C := ModH)
  let P := (HomotopyCategory.Plus.quotient _).obj ⟨transpose G, h⟩
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic P fun n =>
    T.rightAcyclic_of_injective ((transpose G).X n)
  let a : DerivedCategory.Plus.Q.obj ⟨transpose G, h⟩ ≅ DerivedCategory.Plus.Qh.obj P :=
    DerivedCategory.Plus.ι.preimageIso ((quotientCompQhIso _).symm.app (transpose G))
  let b : limit G ≅ (T.mapHomologicalComplex upZ).obj (transpose G) :=
    (limit.isLimit G).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval G)
  exact ⟨DerivedCategory.Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso a ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app P)).symm) ≪≫ T.mapHomologicalComplexQhIso h ≪≫
    DerivedCategory.Q.mapIso b.symm⟩

/-- A chartwise comparison modulo a regular scalar induces a comparison
modulo that scalar on derived sections of a bounded below diagram. -/
public theorem exists_map (K : I ⥤ CochainComplex ModH ℕ) (G : I ⥤ Cx)
    (hb : ∃ b : ℤ, ∀ n < b, ∀ i, IsZero ((G.obj i).X n))
    (hi : ∀ n, Injective (G ⋙ HomologicalComplex.eval _ _ n))
    (f : K ⋙ (eN).extendFunctor ModH ⟶ G) (r : Habiro) (hr : IsLeftRegular r)
    (hf : ∀ t, IsIso ((derivedReduction r).map (DerivedCategory.Q.map (f.app t)))) :
    ∃ u : derivedDiagram K ⟶ DerivedCategory.Q.obj (limit G),
      IsIso ((derivedReduction r).map u) := by
  let T := lim (J := I) (C := ModH)
  let : T.Linear Habiro := ⟨fun f r => by
    apply limit.hom_ext
    intro U
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  have h := bounded G hb
  obtain ⟨e⟩ := limit_iso G h hi
  let d : CochainComplex.Plus (I ⥤ ModH) := ⟨(diagramComplex K).extend eN, 0, inferInstance⟩
  let a := (evalIso K).hom ≫ f
  let v : d ⟶ (⟨transpose G, h⟩ : CochainComplex.Plus _) := ObjectProperty.homMk (liftMap a)
  have hc : QuasiIso (r • 𝟙 (mappingCone v.hom)) := by
    apply cone a r hr
    intro t
    dsimp only [a, NatTrans.comp_app]
    rw [Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (by infer_instance) (hf t)
  refine ⟨DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map v)) ≫ e.hom, ?_⟩
  erw [Functor.map_comp]
  exact IsIso.comp_isIso' (reduced T v r hr hc) (by infer_instance)

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.Reduction
