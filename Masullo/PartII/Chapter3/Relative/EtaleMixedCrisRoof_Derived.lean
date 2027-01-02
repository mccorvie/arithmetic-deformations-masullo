module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Compare
public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Edge

/-!
# The resolution formula for an exact lift of diagrams
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (derivedByModel injectiveModel injectiveModel_injective
  toInjectiveModel exists_injectiveModel)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "der(" H ")" => Functor.rightDerivedFunctorPlus H
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

section

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives C] [EnoughInjectives E]
  (F : C ⥤ D) (G : E ⥤ B) (L : C ⥤ E) (V : D ⥤ B)
  [F.Additive] [G.Additive] [L.Additive] [V.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.PreservesInjectiveObjects]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- A natural isomorphism remains invertible after passage to complexes. -/
theorem component_iso {M N : C ⥤ B} [M.Additive] [N.Additive] (t : M ≅ N)
    (K : CochainComplex.Plus C) : IsIso (Plus.Q.map (t.hom.mapCochainComplexPlus.app K)) := by
  have h : IsIso (t.hom.mapCochainComplexPlus.app K).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n ↦
      NatIso.isIso_app_of_isIso t.hom (K.obj.X n)
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ :
      QuasiIso (t.hom.mapCochainComplexPlus.app K).hom)

/-- Compute the right derived functor after lifting by the same resolution. -/
@[expose] def exchange (t : L ⋙ G ≅ F ⋙ V) (K : CochainComplex.Plus C) :
    der(G).obj (Plus.Q.obj (cx(L).obj K)) ≅
      V.mapDerivedCategoryPlus.obj (der(F).obj (Plus.Q.obj K)) := by
  haveI h : IsIso (Plus.Q.map (cx(L).map (toInjectiveModel K))) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
      (HomologicalComplex.quasiIso_map_of_preservesHomology (toInjectiveModel K).hom L
        (hφ := (exists_injectiveModel K).choose_spec.choose_spec))
  haveI hj := PerfectTower.unit_isIso_of_injective G (cx(L).obj (injectiveModel K))
    (fun n ↦ L.injective_obj_of_injective (injectiveModel_injective K n))
  exact der(G).mapIso (asIso (Plus.Q.map (cx(L).map (toInjectiveModel K)))) ≪≫
    (asIso (G.rightDerivedFunctorPlusUnit.app (cx(L).obj (injectiveModel K)))).symm ≪≫
    @asIso _ _ _ _ _ (component_iso t (injectiveModel K)) ≪≫
    ((plusFactors V).app (cx(F).obj (injectiveModel K))).symm ≪≫
    V.mapDerivedCategoryPlus.mapIso (derivedByModel F K).symm

end

variable {C : Type*} [Category* C] [Abelian C]

/-- A nonnegative complex, extended by zero. -/
@[expose] def extendPlus (K : CochainComplex C ℕ) : CochainComplex.Plus C :=
  ⟨K.extend emb, 0, inferInstance⟩

/-- A diagram of quasi-isomorphisms induces an isomorphism in the derived
category of diagrams, including when the coefficient category is large. -/
@[expose] def diagramIso {J : Type*} [Category* J] {K T : J ⥤ CochainComplex C ℕ}
    (p : K ⟶ T) (hp : ∀ j, QuasiIso (p.app j)) :
    Plus.Q.obj (extendPlus (VerticalTotal.degreewise.obj K)) ≅
      Plus.Q.obj (extendPlus (VerticalTotal.degreewise.obj T)) :=
  let i : extendPlus (VerticalTotal.degreewise.obj K) ⟶
      extendPlus (VerticalTotal.degreewise.obj T) :=
    ObjectProperty.homMk (extendMap (VerticalTotal.degreewise.map p) emb)
  haveI : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
    ((quasiIso_extendMap_iff (VerticalTotal.degreewise.map p) emb).mpr
      ((quasiIso_iff_evaluation (VerticalTotal.degreewise.map p)).mpr hp))
  asIso (Plus.Q.map i)

/-- Extension by zero and any additive functor commute. -/
@[expose] def mapExtension {E : Type*} [Category* E] [Abelian E] (F : C ⥤ E) [F.Additive]
    (K : CochainComplex C ℕ) :
    extendPlus ((F.mapHomologicalComplex upN).obj K) ≅ cx(F).obj (extendPlus K) :=
  ObjectProperty.isoMk _ (mapHomologicalComplexExtendIso F K emb)

/-- The sections of a nonnegative complex of injectives already compute the
right derived functor. -/
@[expose] def computed [EnoughInjectives C] {E : Type*} [Category* E] [Abelian E]
    (F : C ⥤ E) [F.Additive] (K : CochainComplex C ℕ) (h : ∀ n, Injective (K.X n)) :
    Plus.Q.obj (extendPlus ((F.mapHomologicalComplex upN).obj K)) ≅
      der(F).obj (Plus.Q.obj (extendPlus K)) :=
  Plus.Q.mapIso (mapExtension F K) ≪≫
    @asIso _ _ _ _ _ (PerfectTower.unit_isIso_of_injective F (extendPlus K)
      fun n ↦ inferInstanceAs (Injective ((K.extend emb).X n)))

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
