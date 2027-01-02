module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_SystemMaps
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Natural
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cone

/-!
# A functor of total complexes for strict diagrams

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43 and 46.
The comparison from normalized cochains to the K-injective total
complex is a natural transformation of ordinary functors of complexes.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

open TauCeti

variable (R J)

/-- The complexes underlying the cone points in the differential graded nerve. -/
@[expose] def totalFunctor :
    (J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj F := (Diagram.ofFunctor F).system.lim
  map φ := System.limMap (System.replacedArrow φ)
  map_id F := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    refine (Diagram.ofFunctor F).system.total_ext fun k κ j S q _ _ ↦ ?_
    change ((((injectiveReplacement (ModuleCat.{0} R)).map (𝟙 (F.obj (κ.obj j)))).f q).hom
      (c.val k κ j S q)) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {F G I} φ ψ := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    refine (Diagram.ofFunctor I).system.total_ext fun k κ j S q _ _ ↦ ?_
    change ((((injectiveReplacement (ModuleCat.{0} R)).map
      (φ.app (κ.obj j) ≫ ψ.app (κ.obj j))).f q).hom (c.val k κ j S q)) = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- The same functor with values in closed maps of K-injective complexes. -/
@[expose] def totalClosed :
    (J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤
      ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R) where
  obj F := ForgetEnrichment.of _ (Diagram.ofFunctor F).limit
  map {F G} φ := closedOf (Diagram.ofFunctor F).limit (Diagram.ofFunctor G).limit
    ((totalFunctor R J).map φ)
  map_id F := by
    rw [CategoryTheory.Functor.map_id]
    exact closedOf_id (Diagram.ofFunctor F).limit
  map_comp {F G I} φ ψ := by
    rw [CategoryTheory.Functor.map_comp]
    exact closedOf_comp (Diagram.ofFunctor F).limit (Diagram.ofFunctor G).limit
      (Diagram.ofFunctor I).limit _ _

/-- Forget the algebra structure levelwise and place the modules in degree zero. -/
@[expose] def underlyingComplex :
    CosimplicialObject (CommAlgCat.{0} R) ⥤ SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  (Functor.whiskeringRight SimplexCategory _ _).obj
    (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) ⋙
    (Functor.whiskeringRight SimplexCategory _ _).obj (inZero R)

/-- The natural comparison, with the specified underlying complex of strings. -/
@[expose] def toTotal :
    totalization R ⟶ underlyingComplex R ⋙ totalFunctor R SimplexCategory where
  app A := algebraToLim A ≫ System.limMap (System.toReplacement ((underlyingComplex R).obj A))
  naturality {A B} f := by
    have h₁ := algebraToLim_natural f
    have h₂ := System.limMap_toReplacement_natural ((underlyingComplex R).map f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (algebraToLim A ≫ ·) h₂).trans
        (Category.assoc _ _ _).symm)))

theorem quasiIso_toTotal (A : CosimplicialObject (CommAlgCat.{0} R)) :
    QuasiIso ((toTotal R).app A) := by
  have ha := quasiIso_algebraToLim A
  have hb := System.quasiIso_limMap_toReplacement (modules A ⋙ inZero R)
  exact quasiIso_comp (algebraToLim A)
    (System.limMap (System.toReplacement (modules A ⋙ inZero R)))

end Masullo.Complete.EInfinity.Holim
