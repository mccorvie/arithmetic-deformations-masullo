module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic

/-!
# Base change of the normalized-limit comparison along exact functors

Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
The coherent comparison of `CoherentNormalizationLimit` uses the comparison
`genericCompare` of alternating cochains with the derived limit over Δ in the
abelian category of diagrams. To read it at one index we move this comparison
along an exact functor `G` which keeps injectives and limits over Δ. An
injective resolution is carried to an injective resolution. Then `G` commutes
with the derived limit, and `genericCompare` is carried to `genericCompare`,
once `G` is known to commute with the double total complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.CoherentLimit

open CategoryTheory Limits DerivedCategory HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat

section ChangePos
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The exact change of category commutes with `positive`, naturally in the complex. -/
@[reassoc]
theorem genericChangePos_natural {K L : CochainComplex B ℕ} (f : K ⟶ L) :
    F.mapDerivedCategory.map ((positive B).map f) ≫ (genericChangePos F L).hom =
      (genericChangePos F K).hom ≫ (positive E).map ((F.mapHomologicalComplex upN).map f) := by
  dsimp only [genericChangePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [← Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
    ← Q.map_comp, F.mapExtendIso_hom_naturality, Q.map_comp, Category.assoc]
  rfl

end ChangePos

section Positive
variable {B : Type*} [Category* B] [Abelian B]

/-- A quasi-isomorphism of nonnegative complexes is invertible after `positive`. -/
theorem positive_isIso {K L : CochainComplex B ℕ} (f : K ⟶ L) [QuasiIso f] :
    IsIso ((positive B).map f) := by
  have : QuasiIso (HomologicalComplex.extendMap f emb) :=
    (HomologicalComplex.quasiIso_extendMap_iff f emb).mpr inferInstance
  exact (isIso_Q_map_iff_quasiIso B (HomologicalComplex.extendMap f emb)).mpr this

end Positive

section Transport
variable {V V' : Type*} [Category* V] [Category* V'] [Abelian V] [Abelian V']
  (G : V ⥤ V') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]


local instance transportLimits : PreservesFiniteLimits ((Functor.whiskeringRight Δ₁ V V').obj G) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance transportColimits :
    PreservesFiniteColimits ((Functor.whiskeringRight Δ₁ V V').obj G) :=
  ⟨fun _ _ _ => inferInstance⟩

variable [((Functor.whiskeringRight Δ₁ V V').obj G).PreservesInjectiveObjects]

/-- An exact functor keeping injective diagrams carries an injective resolution
of a diagram over Δ₁ to an injective resolution of the composite diagram. -/
@[expose] def mapResolution {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    InjectiveResolution (X ⋙ G) where
  cocomplex := (((Functor.whiskeringRight Δ₁ V V').obj G).mapHomologicalComplex upN).obj I.cocomplex
  injective n :=
    ((Functor.whiskeringRight Δ₁ V V').obj G).injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex
      ((Functor.whiskeringRight Δ₁ V V').obj G) upN 0).inv.app X ≫
    (((Functor.whiskeringRight Δ₁ V V').obj G).mapHomologicalComplex upN).map I.ι
  quasiIso := by infer_instance

/-- In degree zero the transported augmentation is the image of the original one. -/
theorem mapResolution_ι_zero {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (mapResolution G I).ι.f 0 = ((Functor.whiskeringRight Δ₁ V V').obj G).map (I.ι.f 0) := by
  dsimp only [mapResolution]
  erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Functor.mapHomologicalComplex_map_f]
  simp

variable [HasLimitsOfShape Δ₁ V] [HasLimitsOfShape Δ₁ V']
  [(lim (J := Δ₁) (C := V)).Additive] [(lim (J := Δ₁) (C := V')).Additive]
  [PreservesLimitsOfShape Δ₁ G]

/-- The exact functor commutes with degreewise limits over Δ₁. -/
@[expose] def limMapIso (K : CochainComplex (Δ₁ ⥤ V) ℕ) :
    (G.mapHomologicalComplex upN).obj (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj K) ≅
      ((lim (J := Δ₁) (C := V')).mapHomologicalComplex upN).obj
        ((((Functor.whiskeringRight Δ₁ V V').obj G).mapHomologicalComplex upN).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => preservesLimitIso G (K.X n)) (by
    intro n m _
    refine limit.hom_ext fun j => ?_
    simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc, lim_map, limMap_π,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_app]
    erw [preservesLimitIso_hom_π_assoc, preservesLimitIso_hom_π, ← G.map_comp, ← G.map_comp,
      limMap_π])

/-- Each component of `limMapIso` commutes with the limit projections. -/
theorem limMapIso_π (K : CochainComplex (Δ₁ ⥤ V) ℕ) (n : ℕ) (j : Δ₁) :
    (limMapIso G K).hom.f n ≫
        limit.π (((((Functor.whiskeringRight Δ₁ V V').obj G).mapHomologicalComplex upN).obj
          K).X n) j =
      G.map (limit.π (K.X n) j) :=
  preservesLimitIso_hom_π G (K.X n) j

/-- `limMapIso` on an injective resolution, with target the degreewise limit of
the transported resolution. -/
@[expose] def limMapRes {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    (G.mapHomologicalComplex upN).obj (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj
        I.cocomplex) ≅
      ((lim (J := Δ₁) (C := V')).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex :=
  limMapIso G I.cocomplex

/-- Each component of `limMapRes` commutes with the limit projections. -/
theorem limMapRes_π {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (n : ℕ) (j : Δ₁) :
    (limMapRes G I).hom.f n ≫ limit.π ((mapResolution G I).cocomplex.X n) j =
      G.map (limit.π (I.cocomplex.X n) j) :=
  limMapIso_π G I.cocomplex n j

variable [EnoughInjectives (Δ₁ ⥤ V)] [EnoughInjectives (Δ₁ ⥤ V')]

/-- The exact functor commutes with the derived limit over Δ₁, computed with the
given injective resolution and its transport. -/
@[expose] def derivedLimitMap {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    G.mapDerivedCategory.obj ((genericDerived (lim (J := Δ₁) (C := V))).obj (inDegreeZero X)) ≅
      (genericDerived (lim (J := Δ₁) (C := V'))).obj (inDegreeZero (X ⋙ G)) :=
  G.mapDerivedCategory.mapIso (genericModel (lim (J := Δ₁) (C := V)) I).symm ≪≫
    genericChangePos G (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj I.cocomplex) ≪≫
      (positive V').mapIso (limMapRes G I) ≪≫
        genericModel (lim (J := Δ₁) (C := V')) (mapResolution G I)

/-- The defining square of `derivedLimitMap` on the resolution models. -/
theorem derivedLimitMap_model {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    G.mapDerivedCategory.map (genericModel (lim (J := Δ₁) (C := V)) I).hom ≫
        (derivedLimitMap G I).hom =
      (genericChangePos G (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj
          I.cocomplex)).hom ≫ (positive V').map (limMapRes G I).hom ≫
        (genericModel (lim (J := Δ₁) (C := V')) (mapResolution G I)).hom := by
  dsimp only [derivedLimitMap, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Transport

section Compare

/-- Reading a raised cosimplicial diagram back on `SimplexCategory` is additive. -/
instance genericReadΔ_additive (V : Type*) [Category* V] [Preadditive V] :
    (genericReadΔ V).Additive := by
  change ((Functor.whiskeringLeft _ _ V).obj (AsSmall.up : SimplexCategory ⥤ Δ₁)).Additive
  infer_instance

variable {V V' : Type*} [Category* V] [Category* V'] [Abelian V] [Abelian V']
  [HasCountableCoproducts V] [HasCountableCoproducts V']
  (G : V ⥤ V') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [((Functor.whiskeringRight Δ₁ V V').obj G).PreservesInjectiveObjects]

/-- `genericChangeAlt` with target the alternating cochains of the composite diagram. -/
@[expose] def changeAltRead (X : Δ₁ ⥤ V) :
    (G.mapHomologicalComplex upN).obj
        ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X)) ≅
      (alternatingCofaceMapComplex V').obj ((genericReadΔ V').obj (X ⋙ G)) :=
  genericChangeAlt G ((genericReadΔ V).obj X)

/-- The components of `changeAltRead` are identities. -/
theorem changeAltRead_hom_f (X : Δ₁ ⥤ V) (n : ℕ) : (changeAltRead G X).hom.f n = 𝟙 _ :=
  genericChangeAlt_hom_f G ((genericReadΔ V).obj X) n

/-- The commutation of the exact functor with the double total complex of an
injective resolution and of its transport, summand by summand. This is the only
property of the total complex used for the base change of `genericCompare`. -/
structure TotalTransport {X : Δ₁ ⥤ V} (I : InjectiveResolution X) where
  /-- The comparison of the two total complexes. -/
  iso : (G.mapHomologicalComplex upN).obj
      (genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex
        upN).obj I.cocomplex)) ≅
    genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex
      upN).obj (mapResolution G I).cocomplex)
  /-- It carries every summand inclusion to the corresponding inclusion. -/
  incl : ∀ (p q n : ℕ) (h : p + q = n),
    G.map (genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj I.cocomplex) p q n h) ≫ iso.hom.f n =
      genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex) p q n h

variable [HasLimitsOfShape Δ₁ V] [HasLimitsOfShape Δ₁ V']
  [(lim (J := Δ₁) (C := V)).Additive] [(lim (J := Δ₁) (C := V')).Additive]
  [PreservesLimitsOfShape Δ₁ G] [EnoughInjectives (Δ₁ ⥤ V)] [EnoughInjectives (Δ₁ ⥤ V')]

/-- The right edge is carried to the right edge of the transported resolution. -/
theorem rightEdge_map {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (t : TotalTransport G I) :
    (G.mapHomologicalComplex upN).map (genericRightEdge I) ≫ t.iso.hom =
      (changeAltRead G X).hom ≫ genericRightEdge (mapResolution G I) := by
  ext n : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, changeAltRead_hom_f,
    Category.id_comp, Functor.mapHomologicalComplex_map_f, genericRightEdge_f,
    genericRightEdge_f, Functor.map_comp, Category.assoc, t.incl, mapResolution_ι_zero]
  rfl

/-- The left edge is carried to the left edge of the transported resolution. -/
theorem leftEdge_map {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (t : TotalTransport G I) :
    (G.mapHomologicalComplex upN).map (genericLeftEdge I) ≫ t.iso.hom =
      (limMapRes G I).hom ≫ genericLeftEdge (mapResolution G I) := by
  ext n : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    genericLeftEdge_f, genericLeftEdge_f, Functor.map_comp, Category.assoc, t.incl,
    ← Category.assoc, limMapRes_π]
  rfl

/-- The totalization zigzag is carried to the zigzag of the transported resolution. -/
theorem genericEdges_map {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (t : TotalTransport G I) :
    G.mapDerivedCategory.map (genericEdges I).hom ≫
        (genericChangePos G (((lim (J := Δ₁) (C := V)).mapHomologicalComplex upN).obj
          I.cocomplex)).hom ≫ (positive V').map (limMapRes G I).hom =
      (genericChangePos G ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X))).hom ≫
        (positive V').map (changeAltRead G X).hom ≫ (genericEdges (mapResolution G I)).hom := by
  have := genericLeftEdge_quasiIso (mapResolution G I)
  have := positive_isIso (genericLeftEdge (mapResolution G I))
  apply (cancel_mono ((positive V').map (genericLeftEdge (mapResolution G I)))).mp
  simp only [Category.assoc]
  rw [genericEdges_fac, ← Functor.map_comp, ← leftEdge_map G I t, Functor.map_comp,
    ← genericChangePos_natural_assoc, ← Functor.map_comp_assoc, genericEdges_fac,
    genericChangePos_natural_assoc, ← Functor.map_comp, rightEdge_map G I t, Functor.map_comp]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Base change of `genericCompare`:
the exact functor carries the comparison of alternating cochains with the derived
limit over Δ₁ to the same comparison for the composite diagram. -/
theorem genericCompare_map {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (t : TotalTransport G I) :
    G.mapDerivedCategory.map (genericCompare X).hom ≫ (derivedLimitMap G I).hom =
      (genericChangePos G ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X))).hom ≫
        (positive V').map (changeAltRead G X).hom ≫ (genericCompare (X ⋙ G)).hom := by
  rw [genericCompare_eq_of_resolution I, genericCompare_eq_of_resolution (mapResolution G I),
    Functor.map_comp, Category.assoc, derivedLimitMap_model]
  simp only [← Category.assoc]
  rw [Category.assoc (G.mapDerivedCategory.map _), genericEdges_map G I t]
  simp only [Category.assoc]

/-- The bidegrees of a fixed total degree form a finite set. -/
local instance totIndex_finite (n : ℕ) : Finite {a : ℕ × ℕ // a.1 + a.2 = n} := by
  refine Finite.of_injective (fun a => (⟨a.1.1, by have := a.2; omega⟩ : Fin (n+1))) ?_
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ e
  simp only [Fin.mk.injEq] at e
  subst e
  have : b = d := by simp only at h h'; omega
  subst this
  rfl

/-- Degree `n` of the transported total complex is the image of degree `n` of the total complex. -/
@[expose] def totDegreeIso {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (n : ℕ) :
    G.obj ((genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj I.cocomplex)).X n) ≅
      (genericTot ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex)).X n :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit G _ _ (genericTot_isColimit ((((AsSmall.equiv :
      SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) n).some)
    (genericTot_isColimit ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex) n).some

/-- `totDegreeIso` carries each summand inclusion to the corresponding inclusion. -/
theorem totDegreeIso_incl {X : Δ₁ ⥤ V} (I : InjectiveResolution X) (p q n : ℕ) (h : p + q = n) :
    G.map (genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj I.cocomplex) p q n h) ≫ (totDegreeIso G I n).hom =
      genericTotIncl ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex) p q n h := by
  dsimp only [totDegreeIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit G _ _ (genericTot_isColimit ((((AsSmall.equiv :
      SimplexCategory ≌ Δ₁).congrLeft.inverse).mapHomologicalComplex upN).obj I.cocomplex) n).some)
    (genericTot_isColimit ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj (mapResolution G I).cocomplex) n).some
    (⟨⟨(p, q), h⟩⟩ : Discrete {a : ℕ × ℕ // a.1 + a.2 = n})

/-- The exact functor carries the alternating cochains of a map to those of the composite. -/
theorem altMap_transport {L L' : SimplexCategory ⥤ V} (f : L ⟶ L') (q : ℕ) :
    G.map (((alternatingCofaceMapComplex V).map f).f q) =
      ((alternatingCofaceMapComplex V').map (Functor.whiskerRight f G)).f q := by
  rfl

/-- The exact functor carries the alternating differential to that of the composite. -/
theorem altD_transport (L : SimplexCategory ⥤ V) (q : ℕ) :
    G.map (((alternatingCofaceMapComplex V).obj L).d q (q+1)) =
      ((alternatingCofaceMapComplex V').obj (L ⋙ G)).d q (q+1) := by
  have h := (genericChangeAlt G L).hom.comm q (q+1)
  rw [genericChangeAlt_hom_f, genericChangeAlt_hom_f] at h
  simp only [Functor.mapHomologicalComplex_obj_d] at h
  exact (Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _))

/-- The exact functor commutes with the double total complex of an injective
resolution and of its transport. -/
@[expose] def totalTransport {X : Δ₁ ⥤ V} (I : InjectiveResolution X) : TotalTransport G I where
  iso := HomologicalComplex.Hom.isoOfComponents (fun n => totDegreeIso G I n) (by
    rintro n _ rfl
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit G _ _
      (genericTot_isColimit ((((AsSmall.equiv : SimplexCategory ≌ Δ₁).congrLeft.inverse
        ).mapHomologicalComplex upN).obj I.cocomplex) n).some) _ _ fun a => ?_
    obtain ⟨⟨p, q⟩, h⟩ := a
    simp only [cofan_mk_inj, Functor.mapHomologicalComplex_obj_d]
    rw [← Category.assoc, totDegreeIso_incl]
    erw [genericTotIncl_d]
    rw [← Category.assoc, ← G.map_comp]
    erw [genericTotIncl_d]
    rw [ G.map_add, Units.smul_def, Units.smul_def, Functor.map_zsmul,
      Preadditive.add_comp, Preadditive.zsmul_comp, G.map_comp, G.map_comp, Category.assoc,
      Category.assoc, totDegreeIso_incl, totDegreeIso_incl, altMap_transport, altD_transport]
    rfl)
  incl p q n h := totDegreeIso_incl G I p q n h

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Unconditional base change of
`genericCompare` along an exact functor keeping injective diagrams and limits over Δ₁. -/
theorem genericCompare_transport {X : Δ₁ ⥤ V} (I : InjectiveResolution X) :
    G.mapDerivedCategory.map (genericCompare X).hom ≫ (derivedLimitMap G I).hom =
      (genericChangePos G ((alternatingCofaceMapComplex V).obj ((genericReadΔ V).obj X))).hom ≫
        (positive V').map (changeAltRead G X).hom ≫ (genericCompare (X ⋙ G)).hom :=
  genericCompare_map G I (totalTransport G I)

end Compare

section Evaluation
variable {I : Type} [SmallCategory I] {B : Type*} [Category* B] [Abelian B]
  [HasCoproducts.{0} B] [AB4OfSize.{0} B] [HasCountableCoproducts B] [HasLimitsOfShape Δ₁ B]
  [(lim (J := Δ₁) (C := B)).Additive] [(lim (J := Δ₁) (C := I ⥤ B)).Additive]
  [EnoughInjectives (Δ₁ ⥤ I ⥤ B)] [EnoughInjectives (Δ₁ ⥤ B)] (i : I)

local instance evaluationInjective :
    ((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj
      ((evaluation I B).obj i)).PreservesInjectiveObjects :=
  whiskerEvaluation_injective i

/-- Evaluation at an index of a diagram carries an injective resolution of a
diagram of cosimplicial objects to an injective resolution of its value. -/
@[expose] def evalResolution {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X) :
    InjectiveResolution (X ⋙ (evaluation I B).obj i) :=
  mapResolution ((evaluation I B).obj i) R

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Evaluation of the derived limit
over Δ₁ in the category of diagrams is the derived limit of the evaluated diagram. -/
@[expose] def derivedLimitEval {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X) :
    ((evaluation I B).obj i).mapDerivedCategory.obj
        ((genericDerived (lim (J := Δ₁) (C := I ⥤ B))).obj (inDegreeZero X)) ≅
      (genericDerived (lim (J := Δ₁) (C := B))).obj (inDegreeZero (X ⋙ (evaluation I B).obj i)) :=
  derivedLimitMap ((evaluation I B).obj i) R

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Evaluation at an index carries the
comparison of alternating cochains with the derived limit of a diagram of
cosimplicial objects to the same comparison for the value at that index. -/
theorem genericCompare_eval {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X)
    (t : TotalTransport ((evaluation I B).obj i) R) :
    ((evaluation I B).obj i).mapDerivedCategory.map (genericCompare X).hom ≫
        (derivedLimitEval i R).hom =
      (genericChangePos ((evaluation I B).obj i)
          ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
        (positive B).map (changeAltRead ((evaluation I B).obj i) X).hom ≫
          (genericCompare (X ⋙ (evaluation I B).obj i)).hom :=
  genericCompare_map ((evaluation I B).obj i) R t

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Unconditional form of
`genericCompare_eval`: evaluation at an index carries `genericCompare` of a
diagram of cosimplicial objects to `genericCompare` of its value. -/
theorem genericCompare_evaluation {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X) :
    ((evaluation I B).obj i).mapDerivedCategory.map (genericCompare X).hom ≫
        (derivedLimitEval i R).hom =
      (genericChangePos ((evaluation I B).obj i)
          ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
        (positive B).map (changeAltRead ((evaluation I B).obj i) X).hom ≫
          (genericCompare (X ⋙ (evaluation I B).obj i)).hom :=
  genericCompare_transport ((evaluation I B).obj i) R

end Evaluation

section Model
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  [HasLimitsOfShape Δ₁ V] [(lim (J := Δ₁) (C := V)).Additive] [EnoughInjectives (Δ₁ ⥤ V)]

/-- On bounded below complexes, `Plus.Q` followed by `Plus.ι` is `Q`. -/
theorem plusι_Q_map {B : Type*} [Category* B] [Abelian B] {K L : CochainComplex.Plus B}
    (f : K ⟶ L) : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f) = Q.map f.hom := by
  rfl

/-- The model of `genericCompare` through an injective resolution `R`: if a map
`q` into a bounded below complex `K` factors through the resolution up to `Plus.Q`,
then `genericCompare` followed by the derived image of `q` is the totalization
zigzag, the limit of the factorization, and the derived unit of `K`. -/
theorem genericCompare_model {X : Δ₁ ⥤ V} (R : InjectiveResolution X)
    {K : CochainComplex.Plus (Δ₁ ⥤ V)} (q : inDegreeZero X ⟶ K) (φ : genericPos R.cocomplex ⟶ K)
    (h : DerivedCategory.Plus.Q.map (genericResolve R ≫ φ) = DerivedCategory.Plus.Q.map q) :
    (genericCompare X).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map q)) =
      (genericEdges R).hom ≫ Q.map (((lim (J := Δ₁) (C := V)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := V)).mapCochainComplexPlus.map φ).hom) ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlusUnit.app K) := by
  have h₁ := genericModel_fac (lim (J := Δ₁) (C := V)) R
  rw [genericUnit_eq] at h₁
  have h₂ := ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlusUnit.naturality φ)
  have key : (genericModel (lim (J := Δ₁) (C := V)) R).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map q)) =
      Q.map (((lim (J := Δ₁) (C := V)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := V)).mapCochainComplexPlus.map φ).hom) ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlusUnit.app K) := by
    rw [← h, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    erw [← Category.assoc, h₁, Category.assoc, ← Functor.map_comp DerivedCategory.Plus.ι]
    erw [← h₂]
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Q.map_comp _ _).symm)
  calc (genericCompare X).hom ≫ _ = ((genericEdges R).hom ≫
        (genericModel (lim (J := Δ₁) (C := V)) R).hom) ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := V)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map q)) := by
        rw [genericCompare_eq_of_resolution R]
    _ = _ := (Category.assoc _ _ _).trans (congrArg _ key)

end Model

section Lift
variable {B : Type*} [Category* B] [Abelian B]

/-- A morphism from the degree-zero complex of an object into a bounded below
complex of injectives factors, up to homotopy, through any injective resolution. -/
theorem exists_resolve_lift {X : B} (R : InjectiveResolution X) {K : CochainComplex.Plus B}
    (hK : ∀ n, Injective (K.obj.X n)) (q : inDegreeZero X ⟶ K) :
    ∃ φ : genericPos R.cocomplex ⟶ K, Nonempty (Homotopy (genericResolve R ≫ φ).hom q.hom) := by
  obtain ⟨d, hd⟩ := K.property
  have : K.obj.IsKInjective := CochainComplex.isKInjective_of_injective K.obj d
  have : QuasiIso (genericResolve R).hom := by
    change QuasiIso R.ι'
    infer_instance
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj (genericPos R.cocomplex).obj) K.obj).surjective
    ((DerivedCategory.quotientCompQhIso B).hom.app _ ≫ inv (Q.map (genericResolve R).hom) ≫
      Q.map q.hom ≫ (DerivedCategory.quotientCompQhIso B).inv.app _)
  obtain ⟨φ₀, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨ObjectProperty.homMk φ₀, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ K.obj).injective
  have e : ∀ {A C : CochainComplex B ℤ} (f : A ⟶ C),
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) =
        (DerivedCategory.quotientCompQhIso B).hom.app A ≫ Q.map f ≫
          (DerivedCategory.quotientCompQhIso B).inv.app C := fun {A C} f => by
    rw [← Category.assoc, ← (DerivedCategory.quotientCompQhIso B).hom.naturality f,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
    ((genericResolve R).hom ≫ φ₀)) = DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map q.hom)
  rw [Functor.map_comp, Functor.map_comp, hg, e, e]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc]

end Lift

section ResolveMap
variable {V V' : Type*} [Category* V] [Category* V'] [Abelian V] [Abelian V']
  (G : V ⥤ V') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [((Functor.whiskeringRight Δ₁ V V').obj G).PreservesInjectiveObjects]


omit [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [((Functor.whiskeringRight Δ₁ V V').obj G).PreservesInjectiveObjects] in
private theorem cancel_aux {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z E : C}
    {A B : D} (s : A ⟶ F.obj X) (σ : Y ≅ X) (r : X ⟶ Z) (ξ : E ≅ Z) (t : F.obj Z ⟶ B) :
    s ≫ F.map r ≫ t = (s ≫ F.map σ.inv) ≫ (F.map σ.hom ≫ F.map r ≫ F.map ξ.inv) ≫
      F.map ξ.hom ≫ t := by
  simp only [Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    F.map_id, Category.id_comp]

/-- The degree-zero resolution of a transported injective resolution is the image
of the degree-zero resolution, up to the comparison of extensions. -/
theorem genericResolve_map {X : Δ₁ ⥤ V} (R : InjectiveResolution X) :
    (genericResolve (mapResolution G R)).hom =
      (HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ V V').obj G)
          (ComplexShape.up ℤ) 0).inv.app X ≫
        (((Functor.whiskeringRight Δ₁ V V').obj G).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (genericResolve R).hom ≫
        (((Functor.whiskeringRight Δ₁ V V').obj G).mapExtendIso R.cocomplex emb).hom := by
  apply HomologicalComplex.from_single_hom_ext
  let W := (Functor.whiskeringRight Δ₁ V V').obj G
  have hL : (genericResolve (mapResolution G R)).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (W.obj X)).hom ≫ W.map (R.ι.f 0) ≫
        (((W.mapHomologicalComplex upN).obj R.cocomplex).extendXIso emb (i := 0) rfl).inv :=
    (mapResolution G R).ι'_f_zero.trans
      (congrArg (fun x => (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (W.obj X)).hom ≫ x ≫
        (((W.mapHomologicalComplex upN).obj R.cocomplex).extendXIso emb (i := 0) rfl).inv)
        (mapResolution_ι_zero G R))
  have hA := (HomologicalComplex.comp_f ((HomologicalComplex.singleMapHomologicalComplex W
      (ComplexShape.up ℤ) 0).inv.app X)
    ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map (genericResolve R).hom ≫
      (W.mapExtendIso R.cocomplex emb).hom) 0).trans (congrArg (_ ≫ ·) (HomologicalComplex.comp_f
    ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map (genericResolve R).hom)
    (W.mapExtendIso R.cocomplex emb).hom 0))
  have hB := HomologicalComplex.singleMapHomologicalComplex_inv_app_self W (ComplexShape.up ℤ) 0 X
  have hC : ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map (genericResolve R).hom).f 0 =
      W.map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ R.ι.f 0 ≫
        (R.cocomplex.extendXIso emb (i := 0) rfl).inv) := congrArg W.map R.ι'_f_zero
  have hD : (W.mapExtendIso R.cocomplex emb).hom.f 0 =
      W.map (R.cocomplex.extendXIso emb (i := 0) rfl).hom ≫
        (((W.mapHomologicalComplex upN).obj R.cocomplex).extendXIso emb (i := 0) rfl).inv :=
    (Functor.mapExtendIso_hom_f W R.cocomplex emb 0).trans
      (Stacks.DerivedIndexing.mapExtendXIsoSymm_hom_of_r_eq_some (G := W) (K := R.cocomplex)
        (e := ComplexShape.embeddingUpNat) (ComplexShape.Embedding.r_f _ 0))
  rw [hL]
  refine Eq.trans ?_ hA.symm
  rw [hB, hC, hD]
  simp only [Functor.map_comp]
  exact cancel_aux W _ _ _ _ _

end ResolveMap

section EvalModel
variable {I : Type} [SmallCategory I] {B : Type*} [Category* B] [Abelian B]
  [HasCoproducts.{0} B] [AB4OfSize.{0} B] [HasCountableCoproducts B] [HasLimitsOfShape Δ₁ B]
  [(lim (J := Δ₁) (C := B)).Additive] [(lim (J := Δ₁) (C := I ⥤ B)).Additive]
  [EnoughInjectives (Δ₁ ⥤ I ⥤ B)] [EnoughInjectives (Δ₁ ⥤ B)] (i : I)

local instance evalModelInjective :
    ((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj
      ((evaluation I B).obj i)).PreservesInjectiveObjects :=
  whiskerEvaluation_injective i

/-- Evaluation commutes with limits over Δ₁ compatibly with the extension of
nonnegative complexes. -/
theorem limExtend_eval (L : CochainComplex (Δ₁ ⥤ I ⥤ B) ℕ) :
    (((evaluation I B).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso L emb).hom ≫
      (((evaluation I B).obj i).mapExtendIso
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj L) emb).hom ≫
      HomologicalComplex.extendMap (limMapIso ((evaluation I B).obj i) L).hom emb =
    (limEvalIso (L.extend emb) i).hom ≫
      ((lim (J := Δ₁) (C := B)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapExtendIso
          L emb).hom ≫
      ((lim (J := Δ₁) (C := B)).mapExtendIso
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapHomologicalComplex
          upN).obj L) emb).hom := by
  ext n : 1
  by_cases hn : ∃ k, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [← cancel_mono ((((lim (J := Δ₁) (C := B)).mapHomologicalComplex upN).obj
      ((((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapHomologicalComplex
          upN).obj L)).extendXIso emb rfl).hom]
    refine limit.hom_ext fun j => ?_
    simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_map_f]
    rw [reassoc_of% (HomologicalComplex.extendMap_f_comp_extendXIso
        (limMapIso ((evaluation I B).obj i) L).hom emb (i := k) rfl), limMapIso_π,
      reassoc_of% (Functor.mapExtendIso_hom_f_comp_extendXIso ((evaluation I B).obj i)
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj L) emb (i := k) rfl),
      ← Functor.map_comp_assoc, Functor.mapExtendIso_hom_f_comp_extendXIso, ← Functor.map_comp,
      reassoc_of% (Functor.mapExtendIso_hom_f_comp_extendXIso (lim (J := Δ₁) (C := B))
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapHomologicalComplex
          upN).obj L) emb (i := k) rfl),
      ← Functor.map_comp_assoc, Functor.mapExtendIso_hom_f_comp_extendXIso]
    simp only [Limits.lim_map, limMap_π, Functor.map_comp]
    rw [← Category.assoc]
    erw [limitObjIsoLimitCompEvaluation_hom_π]
    rfl
  · refine IsZero.eq_of_src ?_ _ _
    exact ((evaluation I B).obj i).map_isZero ((lim (J := Δ₁) (C := I ⥤ B)).map_isZero
      (HomologicalComplex.isZero_extend_X L emb n fun k hk => hn ⟨k, hk⟩))


omit [HasCoproducts.{0} B] [AB4OfSize.{0} B] [HasCountableCoproducts B] [HasLimitsOfShape Δ₁ B]
  [(lim (J := Δ₁) (C := B)).Additive] [(lim (J := Δ₁) (C := I ⥤ B)).Additive]
  [EnoughInjectives (Δ₁ ⥤ I ⥤ B)] [EnoughInjectives (Δ₁ ⥤ B)] in
/-- Homotopic maps of bounded below complexes agree in `D⁺`. -/
theorem plusQ_eq_of_homotopy {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex.Plus C}
    {f g : K ⟶ L} (h : Homotopy f.hom g.hom) :
    DerivedCategory.Plus.Q.map f = DerivedCategory.Plus.Q.map g :=
  DerivedCategory.Plus.ι.map_injective (DerivedCategory.Q_map_eq_of_homotopy (h := h))

/-- The chain-level step of the base change of the model of `genericCompare`. -/
theorem modelChain_eval {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X)
    {K : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)} (φ : genericPos R.cocomplex ⟶ K) :
    (((evaluation I B).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom) ≫
      (limEvalIso K.obj i).hom =
    (((evaluation I B).obj i).mapExtendIso
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex) emb).hom ≫
      HomologicalComplex.extendMap (limMapRes ((evaluation I B).obj i) R).hom emb ≫
      ((lim (J := Δ₁) (C := B)).mapExtendIso (evalResolution i R).cocomplex emb).inv ≫
      ((lim (J := Δ₁) (C := B)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapExtendIso
          R.cocomplex emb).inv ≫
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map φ.hom) := by
  have h₀ := limEvalIso_natural (J := Δ₁) (c := ComplexShape.up ℤ) φ.hom i
  have h₁ := limExtend_eval i R.cocomplex
  have h₂ : (((evaluation I B).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
      (limEvalIso (R.cocomplex.extend emb) i).hom =
      (((evaluation I B).obj i).mapExtendIso
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex) emb).hom ≫
      HomologicalComplex.extendMap (limMapIso ((evaluation I B).obj i) R.cocomplex).hom emb ≫
      ((lim (J := Δ₁) (C := B)).mapExtendIso
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapHomologicalComplex
          upN).obj R.cocomplex) emb).inv ≫
      ((lim (J := Δ₁) (C := B)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)).mapExtendIso
          R.cocomplex emb).inv := by
    rw [← cancel_epi ((((evaluation I B).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).hom), ← Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% h₁]
    simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  refine ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg _ h₀).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h₂).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)))))).trans ?_
  rfl


/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Evaluation of a derived-limit
model at an index. Let `d` be a map from the alternating cochains of a diagram of
cosimplicial objects to the degreewise limit of a bounded below complex of
injectives `K`, compatible with `genericCompare` and a map `q` into `K`. After
evaluation at `i`, `d` is `genericCompare` of the value at `i`, followed by the
image of the evaluated map `q`. -/
theorem genericCompare_derived_eval {X : Δ₁ ⥤ I ⥤ B} {K : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)}
    (hK : ∀ n, Injective (K.obj.X n)) (q : inDegreeZero X ⟶ K)
    (d : (positive (I ⥤ B)).obj
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X)) ⟶
      Q.obj (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj))
    (hd : d ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlusUnit.app K) =
      (genericCompare X).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map q))) :
    ((evaluation I B).obj i).mapDerivedCategory.map d ≫
        (((evaluation I B).obj i).mapDerivedCategoryFactors.app
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)).hom ≫
        Q.map (limEvalIso K.obj i).hom ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := B)).rightDerivedFunctorPlusUnit.app
          (((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj
            ((evaluation I B).obj i)).mapCochainComplexPlus.obj K)) =
      (genericChangePos ((evaluation I B).obj i)
          ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
        (positive B).map (changeAltRead ((evaluation I B).obj i) X).hom ≫
        (genericCompare (X ⋙ (evaluation I B).obj i)).hom ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := B)).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((ObjectProperty.isoMk _
            ((HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj
              ((evaluation I B).obj i)) (ComplexShape.up ℤ) 0).app X)).inv ≫
            ((Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj
              ((evaluation I B).obj i)).mapCochainComplexPlus.map q))) := by
  have := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ B)) K hK
  let R := injectiveResolution X
  obtain ⟨φ, ⟨hφ⟩⟩ := exists_resolve_lift R hK q
  have S1 := genericCompare_model R q φ (plusQ_eq_of_homotopy hφ)
  have hd' : d = (genericEdges R).hom ≫ Q.map (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso
      R.cocomplex emb).inv ≫ ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom) := by
    rw [← cancel_mono (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlusUnit.app K)), hd, S1]
    exact (Category.assoc _ _ _).symm
  let W := (Functor.whiskeringRight Δ₁ (I ⥤ B) B).obj ((evaluation I B).obj i)
  let φi : genericPos (evalResolution i R).cocomplex ⟶ W.mapCochainComplexPlus.obj K :=
    ObjectProperty.homMk ((W.mapExtendIso R.cocomplex emb).inv ≫
      (W.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom)
  have hφi : Homotopy (genericResolve (evalResolution i R) ≫ φi).hom
      ((ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex W
        (ComplexShape.up ℤ) 0).app X)).inv ≫ W.mapCochainComplexPlus.map q).hom := by
    refine Homotopy.ofEq ?_ |>.trans ((W.mapHomotopy hφ).compLeft
      ((HomologicalComplex.singleMapHomologicalComplex W (ComplexShape.up ℤ) 0).inv.app X))
    have e := genericResolve_map ((evaluation I B).obj i) R
    change (genericResolve (mapResolution ((evaluation I B).obj i) R)).hom ≫
      (W.mapExtendIso R.cocomplex emb).inv ≫ (W.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom = _
    refine (congrArg (· ≫ _) e).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (Iso.hom_inv_id_assoc _ _))))).trans ?_
    exact congrArg _ (Functor.map_comp _ _ _).symm
  have S2 := genericCompare_model (evalResolution i R) _ φi (plusQ_eq_of_homotopy hφi)
  have CL := modelChain_eval i R φ
  have E := genericEdges_map ((evaluation I B).obj i) R (totalTransport ((evaluation I B).obj i) R)
  have key : ((evaluation I B).obj i).mapDerivedCategory.map (Q.map
        (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom)) ≫
      (((evaluation I B).obj i).mapDerivedCategoryFactors.app
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)).hom ≫
        Q.map (limEvalIso K.obj i).hom =
      (genericChangePos ((evaluation I B).obj i)
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex)).hom ≫
        (positive B).map (limMapRes ((evaluation I B).obj i) R).hom ≫
        Q.map (((lim (J := Δ₁) (C := B)).mapExtendIso (evalResolution i R).cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := B)).mapCochainComplexPlus.map φi).hom) := by
    erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, ← Q.map_comp, CL]
    dsimp only [genericChangePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, positive,
      Functor.comp_map]
    simp only [Q.map_comp, Category.assoc]
    rfl
  refine (congrArg (fun x => ((evaluation I B).obj i).mapDerivedCategory.map x ≫ _) hd').trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((reassoc_of% key) _)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ?_
  refine ((reassoc_of% E) _).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) S2.symm)

end EvalModel

end Masullo.Foundations.PrismaticSite.CoherentLimit
