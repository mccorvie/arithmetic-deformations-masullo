module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Compare
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
import Mathlib.Algebra.Homology.Functor

/-!
# Contracting a derived diagram by enlargement

Complete, proof of Theorem II.3.5.2.2, p. 189. Adjoining a fixed set of generators
gives two natural transformations into the enlargement functor. This file isolates
the categorical argument for forgetting the generators. Naturality is used in the
derived category of diagrams, including for cones which need not come from strict
maps of complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DerivedContraction

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite PerfectTower

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

universe u v

section Adjunction

variable {A B : Type*} [Category* A] [Category* B]
  {D : A ⥤ B} {E : B ⥤ A} {W : B ⥤ B} {G : B ⥤ A}

-- The inverse to evaluating a cone sends y to D(y) ≫ S(Z) ≫ P(Z)⁻¹.
-- Both identities follow from naturality in B, before taking any components.
private theorem contract (a : D ⊣ G) (i : 𝟭 A ⟶ D ⋙ E)
    (P : 𝟭 B ⟶ W) (S : E ⋙ D ⟶ W)
    (hc : ∀ X, D.map (i.app X) ≫ S.app (D.obj X) = P.app (D.obj X))
    (Z : B) [IsIso (P.app Z)]
    (hz : i.app (E.obj Z) ≫ E.map (S.app Z) = E.map (P.app Z)) :
    IsIso (i.app (G.obj Z) ≫ E.map (a.counit.app Z)) := by
  refine isIso_of_yoneda_map_bijective _ fun K => ?_
  have h : Function.Bijective (fun x : D.obj K ⟶ Z => i.app K ≫ E.map x) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => D.map y ≫ S.app Z ≫ inv (P.app Z), ?_, ?_⟩
    · intro x
      dsimp only
      rw [D.map_comp, Category.assoc, ← Functor.comp_map, S.naturality_assoc,
        ← Category.assoc, hc, ← Category.assoc, ← P.naturality, Functor.id_map,
        Category.assoc, IsIso.hom_inv_id]
      exact Category.comp_id _
    · intro y
      dsimp only
      rw [E.map_comp, E.map_comp, ← Functor.comp_map, ← i.naturality_assoc, Functor.id_map,
        ← Category.assoc (i.app _), hz, ← E.map_comp, IsIso.hom_inv_id, E.map_id]
      exact Category.comp_id _
  refine (congrArg Function.Bijective ?_).mpr (h.comp (a.homEquiv K Z).symm.bijective)
  funext g
  dsimp only [Function.comp_apply]
  rw [a.homEquiv_counit, E.map_comp, ← Functor.comp_map, ← i.naturality_assoc, Functor.id_map]

private theorem constant_triangle (i : 𝟭 A ⟶ D ⋙ E) (P : 𝟭 B ⟶ W) (S : E ⋙ D ⟶ W)
    {X : A} {Y : B} (d : Y ⟶ D.obj X) [Epi d] (e : X ⟶ E.obj Y)
    (hi : i.app X = e ≫ E.map d) (hs : d ≫ D.map e ≫ S.app Y = P.app Y) :
    D.map (i.app X) ≫ S.app (D.obj X) = P.app (D.obj X) := by
  apply (cancel_epi d).mp
  rw [hi, D.map_comp, Category.assoc, ← Functor.comp_map, S.naturality,
    ← Category.assoc, ← Category.assoc, Category.assoc d (D.map e), hs]
  exact (P.naturality d).symm

private theorem vertex_triangle (i : 𝟭 A ⟶ D ⋙ E) (P : 𝟭 B ⟶ W) (S : E ⋙ D ⟶ W)
    {X : A} {Y Z : B} (e : X ⟶ E.obj Z) [Epi e] (d : Y ⟶ D.obj X)
    (b : X ⟶ E.obj Y) (r : Y ⟶ W.obj Z)
    (hi : i.app X = b ≫ E.map d)
    (hs : d ≫ D.map e ≫ S.app Z = r) (hr : b ≫ E.map r = e ≫ E.map (P.app Z)) :
    i.app (E.obj Z) ≫ E.map (S.app Z) = E.map (P.app Z) := by
  apply (cancel_epi e).mp
  have hn : e ≫ i.app (E.obj Z) = i.app X ≫ E.map (D.map e) := i.naturality e
  rw [← Category.assoc, hn, hi, Category.assoc, Category.assoc,
    ← E.map_comp, ← E.map_comp, hs, hr]

end Adjunction

variable (R : Type u) [CommRing R] {C : Type v} [Category.{u} C]

local notation "Dg" A:max => (Functor.const C : A ⥤ C ⥤ A)
local notation "Ev" A:max V:max => Functor.obj (evaluation C A) V
local notation "Der" F:max => Functor.mapDerivedCategoryPlus F
local notation "Cx" F:max => Functor.mapCochainComplexPlus F

local instance diagonalAdditive :
    (Functor.const C : ModuleCat.{u} R ⥤ C ⥤ ModuleCat.{u} R).Additive where
  map_add := by intros; rfl

variable (V : C) {L : C ⥤ C} (p : 𝟭 C ⟶ L) (q : (Functor.const C).obj V ⟶ L)

/-- The identification of a derived object with the evaluation of its constant diagram. -/
@[expose] def constantAt :
    𝟭 (Plus (ModuleCat.{u} R)) ⟶ Der (Dg (ModuleCat.{u} R)) ⋙ Der (Ev (ModuleCat.{u} R) V) :=
  onComplexes (Functor.whiskerLeft (Cx (Dg (ModuleCat.{u} R)))
    (plusFactors (Ev (ModuleCat.{u} R) V)).inv ≫
    Functor.whiskerRight (plusFactors (Dg (ModuleCat.{u} R))).inv (Der (Ev (ModuleCat.{u} R) V)))

/-- Action of a derived diagram on an arrow of the index category. -/
@[expose] def arrow {X Y : C} (f : X ⟶ Y) :
    Der (Ev (ModuleCat.{u} R) X) ⟶ Der (Ev (ModuleCat.{u} R) Y) :=
  onComplexes ((plusFactors (Ev (ModuleCat.{u} R) X)).hom ≫
    Functor.whiskerRight ((evaluation C (ModuleCat.{u} R)).map f).mapCochainComplexPlus Plus.Q ≫
    (plusFactors (Ev (ModuleCat.{u} R) Y)).inv)

/-- The map induced by enlargement before passing to the derived category. -/
@[expose] def enlargementMap : 𝟭 (C ⥤ ModuleCat.{u} R) ⟶ pullDiagram L R :=
  (Functor.whiskeringLeft _ _ _).map p

/-- The comparison of the whole derived diagram with its enlargement along `p`. -/
@[expose] def enlarge : 𝟭 (Plus (C ⥤ ModuleCat.{u} R)) ⟶ Der (pullDiagram L R) :=
  onComplexes (Functor.whiskerRight (enlargementMap R p).mapCochainComplexPlus Plus.Q ≫
    (plusFactors (pullDiagram L R)).inv)

private def vertexMap : (Ev (ModuleCat.{u} R) V) ⋙ (Dg (ModuleCat.{u} R)) ⟶ pullDiagram L R where
  app F :=
    { app := fun j => F.map (q.app j)
      naturality := by
        intro j k f
        have h := q.naturality f
        change 𝟙 V ≫ q.app k = q.app j ≫ L.map f at h
        rw [Category.id_comp] at h
        exact (Category.id_comp _).trans ((congrArg F.map h).trans (F.map_comp _ _)) }
  naturality _ _ t := NatTrans.ext (funext fun j => (t.naturality (q.app j)).symm)

private def fromVertex :
    Der (Ev (ModuleCat.{u} R) V) ⋙ Der (Dg (ModuleCat.{u} R)) ⟶ Der (pullDiagram L R) :=
  derivedComposite _ _ _ (vertexMap R V q)

/-- The identification on constants comes from evaluating the constant complex. -/
theorem constantAt_Q (X : CochainComplex.Plus (ModuleCat.{u} R)) :
    (constantAt R V).app (Plus.Q.obj X) =
      (plusFactors (Ev (ModuleCat.{u} R) V)).inv.app ((Cx (Dg (ModuleCat.{u} R))).obj X) ≫
        (Der (Ev (ModuleCat.{u} R) V)).map ((plusFactors (Dg (ModuleCat.{u} R))).inv.app X) := by
  unfold constantAt
  rw [onComplexes_app]
  rfl

/-- The canonical identification on constants is an isomorphism. -/
theorem isIso_constantAt (X : Plus (ModuleCat.{u} R)) :
    IsIso ((constantAt R V).app X) := by
  have : (Plus.Q (C := ModuleCat.{u} R)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso _)
  rw [← NatTrans.isIso_app_iff_of_iso (constantAt R V) (Plus.Q.objObjPreimageIso X),
    constantAt_Q]
  infer_instance

private theorem fromVertex_Q (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)) :
    (plusFactors (Dg (ModuleCat.{u} R))).inv.app ((Cx (Ev (ModuleCat.{u} R) V)).obj K) ≫
      (Der (Dg (ModuleCat.{u} R))).map ((plusFactors (Ev (ModuleCat.{u} R) V)).inv.app K) ≫
        (fromVertex R V q).app (Plus.Q.obj K) =
      Plus.Q.map ((vertexMap R V q).mapCochainComplexPlus.app K) ≫
        (plusFactors (pullDiagram L R)).inv.app K :=
  derivedComposite_Q _ _ _ (vertexMap R V q) K

/-- On complexes enlargement is given in each degree by the maps along `p`. -/
theorem enlarge_Q (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)) :
    (enlarge R p).app (Plus.Q.obj K) =
      Plus.Q.map ((enlargementMap R p).mapCochainComplexPlus.app K) ≫
        (plusFactors (pullDiagram L R)).inv.app K := by
  unfold enlarge
  rw [onComplexes_app]
  rfl

-- On a constant diagram both paths to the enlargement are the identity in every degree.
private theorem constant_compat (X : Plus (ModuleCat.{u} R)) :
    (Der (Dg (ModuleCat.{u} R))).map ((constantAt R V).app X) ≫
        (fromVertex R V q).app ((Der (Dg (ModuleCat.{u} R))).obj X) =
      (enlarge R p).app ((Der (Dg (ModuleCat.{u} R))).obj X) := by
  refine congrArg (fun t => t.app X) (ext_onComplexes
    (s := Functor.whiskerRight (constantAt R V) (Der (Dg (ModuleCat.{u} R))) ≫
      Functor.whiskerLeft (Der (Dg (ModuleCat.{u} R))) (fromVertex R V q))
    (r := Functor.whiskerLeft (Der (Dg (ModuleCat.{u} R))) (enlarge R p)) fun K => ?_)
  refine constant_triangle (constantAt R V) (enlarge R p) (fromVertex R V q)
    ((plusFactors (Dg (ModuleCat.{u} R))).inv.app K) _ (constantAt_Q R V K) ?_
  exact (fromVertex_Q R V q ((Cx (Dg (ModuleCat.{u} R))).obj K)).trans
    (enlarge_Q R p ((Cx (Dg (ModuleCat.{u} R))).obj K)).symm

/-- Evaluation along an index arrow on a complex, in the coordinates given by exactness. -/
theorem arrow_Q {X Y : C} (f : X ⟶ Y) (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)) :
    (arrow R f).app (Plus.Q.obj K) =
      (plusFactors (Ev (ModuleCat.{u} R) X)).hom.app K ≫
        Plus.Q.map (((evaluation C (ModuleCat.{u} R)).map f).mapCochainComplexPlus.app K) ≫
        (plusFactors (Ev (ModuleCat.{u} R) Y)).inv.app K := by
  unfold arrow
  rw [onComplexes_app]
  rfl

-- At V the two paths are the maps along q.app V and p.app V in localized coordinates.
private theorem vertex_compat (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R))
    (h : Plus.Q.map (((evaluation C (ModuleCat.{u} R)).map (q.app V)).mapCochainComplexPlus.app K) =
      Plus.Q.map (((evaluation C (ModuleCat.{u} R)).map (p.app V)).mapCochainComplexPlus.app K)) :
    (constantAt R V).app ((Der (Ev (ModuleCat.{u} R) V)).obj (Plus.Q.obj K)) ≫
        (Der (Ev (ModuleCat.{u} R) V)).map ((fromVertex R V q).app (Plus.Q.obj K)) =
      (Der (Ev (ModuleCat.{u} R) V)).map ((enlarge R p).app (Plus.Q.obj K)) := by
  refine vertex_triangle (constantAt R V) (enlarge R p) (fromVertex R V q)
    ((plusFactors (Ev (ModuleCat.{u} R) V)).inv.app K) _ _ _
    (constantAt_Q R V ((Cx (Ev (ModuleCat.{u} R) V)).obj K))
    (fromVertex_Q R V q K) ?_
  let E := Der (Ev (ModuleCat.{u} R) V)
  have nat {X Y : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)} (f : X ⟶ Y) :
      (plusFactors (Ev (ModuleCat.{u} R) V)).inv.app X ≫ E.map (Plus.Q.map f) =
        Plus.Q.map ((Cx (Ev (ModuleCat.{u} R) V)).map f) ≫
          (plusFactors (Ev (ModuleCat.{u} R) V)).inv.app Y :=
    ((plusFactors (Ev (ModuleCat.{u} R) V)).inv.naturality f).symm
  rw [enlarge_Q, E.map_comp, E.map_comp, ← Category.assoc, nat, ← Category.assoc, nat]
  exact congrArg (fun z => (z ≫ _) ≫ _) h

variable [EssentiallySmall.{u} C]

/-- The adjunction between the constant derived diagram and the derived limit. -/
@[expose] def limitAdjunction (C : Type v) [Category.{u} C] [EssentiallySmall.{u} C] :
    (Functor.const C : ModuleCat.{u} R ⥤ C ⥤ ModuleCat.{u} R).mapDerivedCategoryPlus ⊣
      derivedLimit R C :=
  (constLimAdj (C := (ModuleCat.{u} R)) (J := C)).mapDerivedCategoryPlusAdjunction

/-- The derived limit projection given by evaluating the counit at `V`. -/
@[expose] def projection : derivedLimit R C ⟶ Der (Ev (ModuleCat.{u} R) V) :=
  Functor.whiskerLeft (derivedLimit R C) (constantAt R V) ≫
    Functor.whiskerRight (limitAdjunction R C).counit (Der (Ev (ModuleCat.{u} R) V))

variable {R V}

private theorem projection_Q (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R))
    (hp : IsIso ((enlarge R p).app (Plus.Q.obj K)))
    (hv : (arrow R (p.app V)).app (Plus.Q.obj K) = (arrow R (q.app V)).app (Plus.Q.obj K)) :
    IsIso ((projection R V).app (Plus.Q.obj K)) := by
  refine contract (limitAdjunction R C) (constantAt R V) (enlarge R p) (fromVertex R V q)
    (constant_compat R V p q) (Plus.Q.obj K) (vertex_compat R V p q K ?_)
  rw [arrow_Q, arrow_Q] at hv
  exact (cancel_mono ((plusFactors (Ev (ModuleCat.{u} R) (L.obj V))).inv.app K)).mp
    ((cancel_epi ((plusFactors (Ev (ModuleCat.{u} R) V)).hom.app K)).mp hv.symm)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection to the chosen
list is invertible if enlargement is invertible and the two maps at the chosen list agree. -/
theorem isIso_projection (Z : Plus (C ⥤ ModuleCat.{u} R)) (hp : IsIso ((enlarge R p).app Z))
    (hv : (arrow R (p.app V)).app Z = (arrow R (q.app V)).app Z) :
    IsIso ((projection R V).app Z) := by
  have : (Plus.Q (C := C ⥤ ModuleCat.{u} R)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso _)
  let e := Plus.Q.objObjPreimageIso Z
  refine (NatTrans.isIso_app_iff_of_iso (projection R V) e).mp
    (projection_Q p q _ ((NatTrans.isIso_app_iff_of_iso (enlarge R p) e).mpr hp) ?_)
  apply (cancel_mono ((Der (Ev (ModuleCat.{u} R) (L.obj V))).map e.hom)).mp
  rw [← (arrow R (p.app V)).naturality, ← (arrow R (q.app V)).naturality, hv]
  rfl

/-- The canonical contraction of the derived limit to evaluation at `V`. -/
@[expose] def limitIso (Z : Plus (C ⥤ ModuleCat.{u} R)) (hp : IsIso ((enlarge R p).app Z))
    (hv : (arrow R (p.app V)).app Z = (arrow R (q.app V)).app Z) :
    (derivedLimit R C).obj Z ≅ (Der (Ev (ModuleCat.{u} R) V)).obj Z :=
  haveI := isIso_projection p q Z hp hv
  asIso ((projection R V).app Z)

/-- The forward map of the contraction is exactly the counit evaluated at the vertex. -/
theorem limitIso_hom (Z : Plus (C ⥤ ModuleCat.{u} R)) (hp : IsIso ((enlarge R p).app Z))
    (hv : (arrow R (p.app V)).app Z = (arrow R (q.app V)).app Z) :
    (limitIso p q Z hp hv).hom =
      (constantAt R V).app ((derivedLimit R C).obj Z) ≫
        (Der (Ev (ModuleCat.{u} R) V)).map ((limitAdjunction R C).counit.app Z) := by
  rfl

/-- Naturality for arbitrary maps in the derived category of diagrams. -/
theorem limitIso_naturality {Z T : Plus (C ⥤ ModuleCat.{u} R)} (f : Z ⟶ T)
    (hp : IsIso ((enlarge R p).app Z))
    (hv : (arrow R (p.app V)).app Z = (arrow R (q.app V)).app Z)
    (ht : IsIso ((enlarge R p).app T))
    (hw : (arrow R (p.app V)).app T = (arrow R (q.app V)).app T) :
    (derivedLimit R C).map f ≫ (limitIso p q T ht hw).hom =
      (limitIso p q Z hp hv).hom ≫ (Der (Ev (ModuleCat.{u} R) V)).map f :=
  (projection R V).naturality f

section Complexes

variable (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} R))

/-- A quasi-isomorphism at every index makes enlargement invertible in the
derived category of diagrams. -/
theorem isIso_enlarge_Q (hp : ∀ j, QuasiIso
    (((evaluation C (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app K).hom) :
    IsIso ((enlarge R p).app (Plus.Q.obj K)) := by
  rw [enlarge_Q]
  have h : QuasiIso ((enlargementMap R p).mapCochainComplexPlus.app K).hom :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr hp
  have : IsIso (Plus.Q.map ((enlargementMap R p).mapCochainComplexPlus.app K)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ h
  infer_instance

/-- On a complex it suffices that the two maps from the chosen vertex agree degreewise. -/
theorem arrow_eq_Q
    (hv : ∀ n, (K.obj.X n).map (p.app V) = (K.obj.X n).map (q.app V)) :
    (arrow R (p.app V)).app (Plus.Q.obj K) = (arrow R (q.app V)).app (Plus.Q.obj K) := by
  have h : ((evaluation C (ModuleCat.{u} R)).map (p.app V)).mapCochainComplexPlus.app K =
      ((evaluation C (ModuleCat.{u} R)).map (q.app V)).mapCochainComplexPlus.app K :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ hv)
  rw [arrow_Q, arrow_Q, h]
  rfl

/-- Contraction for a complex of diagrams with pointwise quasi-isomorphisms
and degreewise agreement at the chosen object. The target is the evaluated complex. -/
@[expose] def complexIso
    (hp : ∀ j, QuasiIso
      (((evaluation C (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app K).hom)
    (hv : ∀ n, (K.obj.X n).map (p.app V) = (K.obj.X n).map (q.app V)) :
    (derivedLimit R C).obj (Plus.Q.obj K) ≅ Plus.Q.obj ((Cx (Ev (ModuleCat.{u} R) V)).obj K) :=
  limitIso p q _ (isIso_enlarge_Q p K hp) (arrow_eq_Q p q K hv) ≪≫
    (plusFactors (Ev (ModuleCat.{u} R) V)).app K

/-- Naturality in a map of complexes, with both targets written as evaluated complexes. -/
theorem complexIso_naturality {T : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)} (f : K ⟶ T)
    (hp : ∀ j, QuasiIso
      (((evaluation C (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app K).hom)
    (hv : ∀ n, (K.obj.X n).map (p.app V) = (K.obj.X n).map (q.app V))
    (ht : ∀ j, QuasiIso
      (((evaluation C (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app T).hom)
    (hw : ∀ n, (T.obj.X n).map (p.app V) = (T.obj.X n).map (q.app V)) :
    (derivedLimit R C).map (Plus.Q.map f) ≫ (complexIso p q T ht hw).hom =
      (complexIso p q K hp hv).hom ≫ Plus.Q.map ((Cx (Ev (ModuleCat.{u} R) V)).map f) :=
  (Functor.whiskerLeft Plus.Q (projection R V) ≫
    (plusFactors (Ev (ModuleCat.{u} R) V)).hom).naturality f

/-- A strictly degreewise criterion for the contraction of a complex of diagrams. -/
theorem isIso_projection_of_degreewise (hp : ∀ n j, IsIso ((K.obj.X n).map (p.app j)))
    (hv : ∀ n, (K.obj.X n).map (p.app V) = (K.obj.X n).map (q.app V)) :
    IsIso ((projection R V).app (Plus.Q.obj K)) := by
  refine isIso_projection p q _ (isIso_enlarge_Q p K fun j => ?_) (arrow_eq_Q p q K hv)
  let f := (((evaluation C (ModuleCat.{u} R)).map (p.app j)).mapCochainComplexPlus.app K).hom
  have : ∀ n, IsIso (f.f n) := fun n => hp n j
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact inferInstanceAs (QuasiIso f)

end Complexes

end Masullo.PartII.Chapter3.EtaleMixed.DerivedContraction
