module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import Mathlib.CategoryTheory.Adjunction.Additive
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Descent_Imports

/-! # Descent of an augmented diagram under finite change of coefficients

Complete Proposition I.3.1.4.2, p. 81. We keep the map from the augmentation
to the derived limit. Only the change of coefficient ring uses finiteness.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.Augmented

open CategoryTheory Limits HomologicalComplex DerivedCategory
open Masullo.ADIV.Interpolation.HodgeTateSpectral (diagram_injectives)

attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {I : Type} [SmallCategory I] {R S : Type} [CommRing R] [CommRing S]
local notation "Mod" A:arg => (ModuleCat A : Type 1)
local notation "Cx" A:arg => CochainComplex (Mod A) ℤ
local notation "upZ" => ComplexShape.up ℤ

/-- A diagram of integer-indexed complexes as a complex of diagrams. -/
@[expose] public def transpose : (I ⥤ Cx R) ⥤ CochainComplex (I ⥤ Mod R) ℤ where
  obj F := {
    X := fun i => F ⋙ HomologicalComplex.eval _ _ i
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

variable {F G : I ⥤ Cx R}

/-- A uniform lower bound suffices for bounded-below derived limits. -/
public theorem bounded (F : I ⥤ Cx R) (b : ℤ)
    (h : ∀ i, ∀ n < b, IsZero ((F.obj i).X n)) : CochainComplex.plus _ (transpose.obj F) := by
  refine ⟨b, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.ext (funext fun i => (IsZero.iff_id_eq_zero _).mp (h i n hn))

/-- Quasi-isomorphisms are detected at the vertices. -/
public theorem vertices (u : F ⟶ G) (h : ∀ i, QuasiIso (u.app i)) :
    QuasiIso (transpose.map u) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr h

local notation "L" => (lim (J := I) (C := Mod R))

/-- The map from the vertex to the degreewise limit. -/
public def lift (c : Cone F) : c.pt ⟶ ((L).mapHomologicalComplex upZ).obj (transpose.obj F) :=
  (isLimitConeOfHasLimitEval F).lift c

/-- Projection of the map into the limit to an individual chart. -/
public theorem lift_π (c : Cone F) (i : I) :
    lift c ≫ (coneOfHasLimitEval F).π.app i = c.π.app i :=
  (isLimitConeOfHasLimitEval F).fac c i

/-- The map from the vertex to the derived limit is invertible. -/
public def Computes (c : Cone F) : Prop :=
  ∃ h : CochainComplex.plus _ (transpose.obj F),
    IsIso (Q.map (lift c) ≫ (L).mapHomologicalComplexDerivedUnit h)

section Transport

private theorem naturality (c : Cone F) (d : Cone G) (u : F ⟶ G) (v : c.pt ⟶ d.pt)
    (w : ∀ i, c.π.app i ≫ u.app i = v ≫ d.π.app i) :
    lift c ≫ ((L).mapHomologicalComplex upZ).map (transpose.map u) = v ≫ lift d := by
  apply (isLimitConeOfHasLimitEval G).hom_ext
  intro i
  have he : ((L).mapHomologicalComplex upZ).map (transpose.map u) ≫
      (coneOfHasLimitEval G).π.app i = (coneOfHasLimitEval F).π.app i ≫ u.app i :=
    hom_ext _ _ fun n => limMap_π ((transpose.map u).f n) i
  erw [Category.assoc, he, ← Category.assoc, lift_π, Category.assoc, lift_π, w]

/-- Descent is invariant under a quasi-isomorphism of augmented diagrams. -/
public theorem congr (c : Cone F) (d : Cone G)
    (hc : CochainComplex.plus _ (transpose.obj F)) (hd : CochainComplex.plus _ (transpose.obj G))
    (u : F ⟶ G) (v : c.pt ⟶ d.pt) (hu : ∀ i, QuasiIso (u.app i)) (hv : QuasiIso v)
    (w : ∀ i, c.π.app i ≫ u.app i = v ≫ d.π.app i) : Computes c ↔ Computes d := by
  let a := HomotopyCategory.Plus.quotientHomMk hc hd (transpose.map u)
  have : IsIso (Plus.Qh.map a) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (vertices u hu))
  have he : (Q.map (lift c) ≫ (L).mapHomologicalComplexDerivedUnit hc) ≫
      Plus.ι.map ((L).rightDerivedFunctorPlus.map (Plus.Qh.map a)) =
      Q.map v ≫ Q.map (lift d) ≫ (L).mapHomologicalComplexDerivedUnit hd := by
    dsimp only [a]
    rw [Category.assoc, ← Functor.mapHomologicalComplexDerivedUnit_naturality, ← Category.assoc,
      ← Q.map_comp, naturality c d u v w, Q.map_comp, Category.assoc]
  simp only [Computes, exists_prop_of_true hc, exists_prop_of_true hd]
  rw [← isIso_comp_right_iff _ (Plus.ι.map ((L).rightDerivedFunctorPlus.map (Plus.Qh.map a))),
    he, isIso_comp_left_iff]

/-- For an acyclic resolution this is an ordinary quasi-isomorphism test. -/
public theorem acyclic_iff (c : Cone F) (h : CochainComplex.plus _ (transpose.obj F))
    (ha : ∀ n, (L).rightAcyclic ((transpose.obj F).X n)) :
    Computes c ↔ QuasiIso (lift c) := by
  let J := (HomotopyCategory.Plus.quotient _).obj ⟨transpose.obj F, h⟩
  have := (L).isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic J ha
  have : IsIso ((L).mapHomologicalComplexDerivedUnit h) := by
    unfold Functor.mapHomologicalComplexDerivedUnit
    infer_instance
  simp only [Computes, exists_prop_of_true h, isIso_comp_right_iff, isIso_Q_map_iff_quasiIso]

/-- An ordinary limit of a termwise injective diagram computes derived sections. -/
public theorem of_limit (c : Cone F) (h : CochainComplex.plus _ (transpose.obj F))
    (hi : ∀ n, Injective ((transpose.obj F).X n)) (hc : IsLimit c) : Computes c := by
  apply (acyclic_iff c h (fun _ => (L).rightAcyclic_of_injective _)).mpr
  have : IsIso (lift c) := (hc.conePointUniqueUpToIso (isLimitConeOfHasLimitEval F)).isIso_hom
  infer_instance

end Transport

/-- On replacing the vertices, the augmentation is postcomposed with the
resolution map. -/
public theorem post (c : Cone F) (u : F ⟶ G)
    (hc : CochainComplex.plus _ (transpose.obj F)) (hd : CochainComplex.plus _ (transpose.obj G))
    (hu : ∀ i, QuasiIso (u.app i)) :
    Computes c ↔ Computes ((Cone.postcompose u).obj c) :=
  congr c _ hc hd u (𝟙 c.pt) hu (inferInstanceAs (QuasiIso (𝟙 c.pt))) (fun _ => (Category.id_comp _).symm)

private theorem lift_map (c : Cone F) (U : Cx R ⥤ Cx S) [PreservesLimitsOfShape I U] :
    QuasiIso (lift (U.mapCone c)) ↔ QuasiIso (U.map (lift c)) := by
  let t := isLimitOfPreserves U (isLimitConeOfHasLimitEval F)
  let e := t.conePointUniqueUpToIso (isLimitConeOfHasLimitEval (F ⋙ U))
  have w : U.map (lift c) ≫ e.hom = lift (U.mapCone c) := by
    apply (isLimitConeOfHasLimitEval _).hom_ext
    intro i
    have a := t.conePointUniqueUpToIso_hom_comp (isLimitConeOfHasLimitEval (F ⋙ U)) i
    erw [Category.assoc, a, Functor.mapCone_π_app, ← U.map_comp, lift_π, lift_π]
    rfl
  rw [← w]
  exact quasiIso_iff_comp_right _ e.hom

/-- The comparison is also computed by the derived limit in the model
used for nonnegative diagrams. -/
public def derivedIso (c : Cone F) (hb : CochainComplex.plus _ (transpose.obj F)) (h : Computes c) :
    Q.obj c.pt ≅ Plus.ι.obj ((L).rightDerivedFunctorPlus.obj
      (Plus.Q.obj ⟨transpose.obj F, hb⟩)) :=
  let e := (Plus.quotientCompQhIso _).app ⟨transpose.obj F, hb⟩
  let hi := (exists_prop_of_true hb).mp (show ∃ h : CochainComplex.plus _ (transpose.obj F),
    IsIso (Q.map (lift c) ≫ (L).mapHomologicalComplexDerivedUnit h) from h)
  @asIso _ _ _ _ _ hi ≪≫ Plus.ι.mapIso ((L).rightDerivedFunctorPlus.mapIso e)


/-- Compare two strict coefficient functors on an augmented diagram. -/
public theorem compare (c : Cone F) {B D : Cx R ⥤ Cx S} (u : B ⟶ D)
    (hB : CochainComplex.plus _ (transpose.obj (F ⋙ B)))
    (hD : CochainComplex.plus _ (transpose.obj (F ⋙ D)))
    (h : ∀ i, QuasiIso (u.app (F.obj i))) (h' : QuasiIso (u.app c.pt)) :
    Computes (B.mapCone c) ↔ Computes (D.mapCone c) :=
  congr _ _ hB hD (Functor.whiskerLeft F u) (u.app c.pt) h h' (fun i => u.naturality (c.π.app i))

/-- Uniform bounds are preserved by termwise additive functors. -/
public theorem map_bound (B : Mod R ⥤ Mod S) [B.Additive]
    (hb : CochainComplex.plus _ (transpose.obj F)) :
    CochainComplex.plus _ (transpose.obj (F ⋙ B.mapHomologicalComplex upZ)) :=
  CochainComplex.plus_mapHomologicalComplex_obj ((Functor.whiskeringRight I _ _).obj B) hb

section Finite

variable {P : Type} [Preorder P] [Fintype P]
  {D : P ⥤ Cx R} (U : Mod R ⥤ Mod S) [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U]

local notation "V" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)

/-- Resolve once over the source. Extension to the target preserves this
test for descent because the poset, including all its arrows, is finite. -/
private theorem finite_test (c : Cone D) (hb : CochainComplex.plus _ (transpose.obj D)) :
    ∃ (X Y : Cx R) (a : X ⟶ Y), (Computes c ↔ QuasiIso a) ∧
      (Computes ((V).mapCone c) ↔ QuasiIso ((V).map a)) := by
  obtain ⟨b, h⟩ := hb
  obtain ⟨J, f, hf, hi, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (transpose.obj D) b
  let u : D ⟶ J.asFunctor := complexOfFunctorsToFunctorToComplex.map f
  have hu : ∀ i, QuasiIso (u.app i) := (HomologicalComplex.quasiIso_iff_evaluation f).mp hf
  let d := (Cone.postcompose u).obj c
  have hd : CochainComplex.plus _ (transpose.obj J.asFunctor) := ⟨b, hj⟩
  let W := (Functor.whiskeringRight P _ _).obj U
  have hd' : CochainComplex.plus _ (transpose.obj (J.asFunctor ⋙ V)) :=
    CochainComplex.plus_mapHomologicalComplex_obj W hd
  have hc' : CochainComplex.plus _ (transpose.obj (D ⋙ V)) :=
    CochainComplex.plus_mapHomologicalComplex_obj W (K := transpose.obj D) ⟨b, h⟩
  have he := congr ((V).mapCone c) ((V).mapCone d) hc' hd' (Functor.whiskerRight u V)
      (𝟙 ((V).obj c.pt)) (fun i => by
        have := hu i
        exact quasiIso_map_of_preservesHomology (u.app i) U)
      (inferInstanceAs (QuasiIso (𝟙 ((V).obj c.pt)))) (fun i =>
        ((V).map_comp (c.π.app i) (u.app i)).symm.trans (Category.id_comp _).symm)
  refine ⟨_, _, lift d, (post c u ⟨b, h⟩ hd hu).trans (acyclic_iff d hd ?_),
    he.trans ((acyclic_iff ((V).mapCone d) hd' ?_).trans (lift_map d V))⟩
  · intro n
    exact lim.rightAcyclic_of_injective (J.X n)
  · intro n
    exact FiniteLimits.acyclic U (J.X n)

/-- Flat base change preserves descent on a finite poset. -/
public theorem change (c : Cone D) (hc : Computes c) : Computes ((V).mapCone c) := by
  obtain ⟨_, _, a, e, e'⟩ := finite_test U c (Exists.choose hc)
  have := e.mp hc
  exact e'.mpr (quasiIso_map_of_preservesHomology a U)

/-- In particular descent can be checked after restriction of scalars. -/
public theorem reflect [U.ReflectsIsomorphisms] (c : Cone D)
    (hb : CochainComplex.plus _ (transpose.obj D)) (hc : Computes ((V).mapCone c)) :
    Computes c := by
  obtain ⟨_, _, a, e, e'⟩ := finite_test U c hb
  exact e.mpr ((quasiIso_map_iff_of_preservesHomology a U).mp (e'.mp hc))

end Finite

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.Augmented
