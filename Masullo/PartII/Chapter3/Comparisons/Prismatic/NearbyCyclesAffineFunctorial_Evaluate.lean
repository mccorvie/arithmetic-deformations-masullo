module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Value
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Change
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Evaluation of the Frobenius fixed points

Used for Complete, Theorem II.3.8.4.1, p. 211. The sheaf-level fixed points are a complex of
presheaves, and their value on a chart is obtained from an additive functor. We identify this value,
by an explicit isomorphism, with the fixed points formed after evaluation. The isomorphism is natural
in the evaluation functor and in the coefficients, and it respects the invariant sections.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Category Limits HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasCoproducts.{0} B]
variable {P : A ⥤ C} [P.Additive] {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] {M : A}

section Pairs

variable (P) (E : C ⥤ B) [E.Additive] (K L : CochainComplex A ℕ)

private def mapPair : (E.mapHomologicalComplex (.up ℕ)).obj
      ((P.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P.mapHomologicalComplex (.up ℕ)).obj L) ⟶
    ((P ⋙ E).mapHomologicalComplex (.up ℕ)).obj K ⊞ ((P ⋙ E).mapHomologicalComplex (.up ℕ)).obj L :=
  biprod.lift ((E.mapHomologicalComplex (.up ℕ)).map biprod.fst)
    ((E.mapHomologicalComplex (.up ℕ)).map biprod.snd)

private theorem mapPair_fst : mapPair P E K L ≫ biprod.fst =
    (E.mapHomologicalComplex (.up ℕ)).map biprod.fst := biprod.lift_fst _ _

private theorem mapPair_snd : mapPair P E K L ≫ biprod.snd =
    (E.mapHomologicalComplex (.up ℕ)).map biprod.snd := biprod.lift_snd _ _

private theorem isIso_mapPair : IsIso (mapPair P E K L) := by
  let G := E.mapHomologicalComplex (.up ℕ)
  let K' := (P.mapHomologicalComplex (.up ℕ)).obj K
  let L' := (P.mapHomologicalComplex (.up ℕ)).obj L
  let b : G.obj K' ⊞ G.obj L' ⟶ G.obj (K' ⊞ L') := biprod.desc (G.map biprod.inl) (G.map biprod.inr)
  have e : mapPair P E K L = biprod.lift (G.map biprod.fst) (G.map biprod.snd) := rfl
  have h₁ : biprod.lift (G.map biprod.fst) (G.map biprod.snd) ≫ b = 𝟙 (G.obj (K' ⊞ L')) := by
    rw [biprod.lift_desc, ← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
  have h₂ : b ≫ biprod.lift (G.map biprod.fst) (G.map biprod.snd) = 𝟙 _ := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [b, ← G.map_comp]
  exact ⟨b, h₁, h₂⟩

/-- A pair of sections of two complexes, evaluated by an additive functor. -/
def pairValue : (E.mapHomologicalComplex (.up ℤ)).obj
      (((P.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P.mapHomologicalComplex (.up ℕ)).obj L).extend
        embeddingUpNat) ⟶
    (((P ⋙ E).mapHomologicalComplex (.up ℕ)).obj K ⊞
      ((P ⋙ E).mapHomologicalComplex (.up ℕ)).obj L).extend embeddingUpNat :=
  (mapHomologicalComplexExtendIso E _ embeddingUpNat).inv ≫ extendMap (mapPair P E K L) embeddingUpNat

theorem isIso_pairValue : IsIso (pairValue P E K L) := by
  have h := isIso_mapPair P E K L
  have : IsIso (extendMap (mapPair P E K L) embeddingUpNat) :=
    inferInstanceAs (IsIso ((embeddingUpNat.extendFunctor B).map (mapPair P E K L)))
  exact IsIso.comp_isIso' inferInstance this

variable {E} {E' : C ⥤ B} [E'.Additive]

theorem pairValue_functor (η : E ⟶ E') :
    (NatTrans.mapHomologicalComplex η (.up ℤ)).app _ ≫ pairValue P E' K L =
      pairValue P E K L ≫ extendMap (sectionPair (Functor.whiskerLeft P η) K L) embeddingUpNat := by
  have n := mapHomologicalComplexExtendIso_inv_naturality_functor E
    ((P.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P.mapHomologicalComplex (.up ℕ)).obj L) η embeddingUpNat
  have m : (NatTrans.mapHomologicalComplex η (.up ℕ)).app _ ≫ mapPair P E' K L =
      mapPair P E K L ≫ sectionPair (Functor.whiskerLeft P η) K L := by
    unfold sectionPair
    apply biprod.hom_ext
    · rw [assoc, mapPair_fst, assoc, biprod.map_fst, ← assoc, mapPair_fst]
      exact ((NatTrans.mapHomologicalComplex η (.up ℕ)).naturality biprod.fst).symm
    · rw [assoc, mapPair_snd, assoc, biprod.map_snd, ← assoc, mapPair_snd]
      exact ((NatTrans.mapHomologicalComplex η (.up ℕ)).naturality biprod.snd).symm
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · embeddingUpNat) m).trans (extendMap_comp _ _ _)))

end Pairs

section Relation

variable (E E' : C ⥤ B) [E.Additive] [E'.Additive] (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
  (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))

/-- The semilinear action after evaluation. -/
@[expose] def evalUntwist : T ⋙ P ⋙ E ⟶ P ⋙ E := Functor.whiskerRight u E

/-- The relation defining the fixed points commutes with evaluation. -/
theorem pairValue_square :
    (E.mapHomologicalComplex (.up ℤ)).map (extendMap (fixedDifferential T I J P u φ) embeddingUpNat) ≫
        pairValue P E I.cocomplex J.cocomplex =
      pairValue P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
        extendMap (fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ) embeddingUpNat := by
  let G := E.mapHomologicalComplex (.up ℕ)
  let L := P.mapHomologicalComplex (.up ℕ)
  have n := mapHomologicalComplexExtendIso_inv_naturality E _ (fixedDifferential T I J P u φ)
    embeddingUpNat
  have d₁ : fixedDifferential T I J P u φ ≫ biprod.fst =
      biprod.fst - biprod.snd ≫ NearbyTotal.untwistTerms u I.cocomplex := biprod.lift_fst _ _
  have d₂ : fixedDifferential T I J P u φ ≫ biprod.snd = biprod.snd ≫ L.map (twistComparison T I J) -
      biprod.fst ≫ L.map (InjectiveResolution.desc φ J I) := biprod.lift_snd _ _
  have d₁' : fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ ≫ biprod.fst = biprod.fst -
      biprod.snd ≫ NearbyTotal.untwistTerms (evalUntwist E u) I.cocomplex := biprod.lift_fst _ _
  have d₂' : fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ ≫ biprod.snd = biprod.snd ≫
      ((P ⋙ E).mapHomologicalComplex (.up ℕ)).map (twistComparison T I J) - biprod.fst ≫
        ((P ⋙ E).mapHomologicalComplex (.up ℕ)).map (InjectiveResolution.desc φ J I) :=
    biprod.lift_snd _ _
  have m : G.map (fixedDifferential T I J P u φ) ≫ mapPair P E I.cocomplex J.cocomplex =
      mapPair P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
        fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ := by
    apply biprod.hom_ext
    · rw [assoc, mapPair_fst, assoc, d₁', ← G.map_comp, d₁, Preadditive.comp_sub, mapPair_fst,
        ← assoc (mapPair _ _ _ _), mapPair_snd, G.map_sub, G.map_comp]
      rfl
    · rw [assoc, mapPair_snd, assoc, d₂', ← G.map_comp, d₂, Preadditive.comp_sub,
        ← assoc (mapPair _ _ _ _), ← assoc (mapPair _ _ _ _), mapPair_snd, mapPair_fst, G.map_sub,
        G.map_comp, G.map_comp]
      rfl
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · embeddingUpNat) m).trans (extendMap_comp _ _ _)))

/-- The value of the fixed points, compared with the fixed points after evaluation. -/
def fixedValue (m : ℕ) : (E.mapHomologicalComplex (.up ℤ)).obj
      (finiteFibre m (extendMap (fixedDifferential T I J P u φ) embeddingUpNat)) ⟶
    finiteFibre m (extendMap (fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ) embeddingUpNat) :=
  (fibreValue E m _).hom ≫ fibreSquare m _ _ (pairValue_square E u φ I J)

theorem quasiIso_fixedValue (m : ℕ) : QuasiIso (fixedValue E u φ I J m) := by
  have h₁ := isIso_pairValue P E I.cocomplex J.cocomplex
  have h₂ := isIso_pairValue P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
  have q := quasiIso_fibreSquare m _ _ (pairValue_square E u φ I J) inferInstance inferInstance
  exact quasiIso_comp _ _

/-- Evaluation is compatible with reduction of the coefficients. -/
theorem fixedValue_step (p m : ℕ) :
    (E.mapHomologicalComplex (.up ℤ)).map (finiteFibreStep p m _) ≫ fixedValue E u φ I J m =
      fixedValue E u φ I J (m * p) ≫ finiteFibreStep p m _ := by
  unfold fixedValue
  rw [← assoc, fibreValue_step, assoc, assoc, fibreSquare_step]

variable {E E'}

/-- Evaluation is natural in the evaluation functor. -/
theorem fixedValue_functor (η : E ⟶ E')
    (h : ∀ X, (evalUntwist E u).app X ≫ (Functor.whiskerLeft P η).app X =
      (Functor.whiskerLeft P η).app (T.obj X) ≫ (evalUntwist E' u).app X) (m : ℕ) :
    (NatTrans.mapHomologicalComplex η (.up ℤ)).app _ ≫ fixedValue E' u φ I J m =
      fixedValue E u φ I J m ≫ leftChange (Functor.whiskerLeft P η) (evalUntwist E u)
        (evalUntwist E' u) φ I J h m := by
  have n := (NatTrans.mapHomologicalComplex η (.up ℤ)).naturality
    (extendMap (fixedDifferential T I J P u φ) embeddingUpNat)
  have e := fibreValue_functor η m (extendMap (fixedDifferential T I J P u φ) embeddingUpNat) n
  unfold fixedValue
  rw [← assoc, e, assoc, assoc]
  exact congrArg (_ ≫ ·) (fibreSquare_comm m _ _ _ _ (pairValue_functor P _ _ η)
    (pairValue_functor P _ _ η))

theorem evalUntwist_change (η : E ⟶ E') (X : A) :
    (evalUntwist E u).app X ≫ (Functor.whiskerLeft P η).app X =
      (Functor.whiskerLeft P η).app (T.obj X) ≫ (evalUntwist E' u).app X :=
  η.naturality (u.app X)

end Relation

section Sections

variable (E : C ⥤ B) [E.Additive] (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
  (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M)) {Z : C} (a : Z ⟶ P.obj M)

/-- An object in degree zero, evaluated by an additive functor. -/
@[expose] def singleValue (Z : C) : (E.mapHomologicalComplex (.up ℤ)).obj ((singleFunctor C 0).obj Z) ≅
    (singleFunctor B 0).obj (E.obj Z) :=
  (singleMapHomologicalComplex E (.up ℤ) 0).app Z

private theorem pair_ext {K L : CochainComplex B ℕ} {W : B} {x y : W ⟶ (K ⊞ L).X 0}
    (h₁ : x ≫ (biprod.fst : K ⊞ L ⟶ K).f 0 = y ≫ (biprod.fst : K ⊞ L ⟶ K).f 0)
    (h₂ : x ≫ (biprod.snd : K ⊞ L ⟶ L).f 0 = y ≫ (biprod.snd : K ⊞ L ⟶ L).f 0) : x = y := by
  have t : (biprod.fst : K ⊞ L ⟶ K).f 0 ≫ (biprod.inl : K ⟶ K ⊞ L).f 0 +
      (biprod.snd : K ⊞ L ⟶ L).f 0 ≫ (biprod.inr : L ⟶ K ⊞ L).f 0 = 𝟙 _ :=
    congrArg (fun z => z.f 0) (biprod.total (X := K) (Y := L))
  rw [← comp_id x, ← comp_id y, ← t, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% h₁,
    reassoc_of% h₂]

private theorem fixedPair_zero :
    E.map ((fixedPair T I P φ a).f 0) ≫
        (mapPair P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).f 0 =
      (fixedPair T I (P ⋙ E) φ (E.map a)).f 0 := by
  have r (Q : A ⥤ C) [Q.Additive] (b : Z ⟶ Q.obj M) :
      (resolvedSection I Q b).f 0 = b ≫ Q.map (I.ι.f 0) := fromSingle₀Equiv_symm_apply_f_zero _ _
  have r' (Q : A ⥤ B) [Q.Additive] (b : E.obj Z ⟶ Q.obj M) :
      (resolvedSection I Q b).f 0 = b ≫ Q.map (I.ι.f 0) := fromSingle₀Equiv_symm_apply_f_zero _ _
  have f₁ := congrArg (fun z => z.f 0) (biprod.lift_fst (resolvedSection I P a)
    (resolvedSection I (T ⋙ P) (a ≫ P.map φ)))
  have f₂ := congrArg (fun z => z.f 0) (biprod.lift_snd (resolvedSection I P a)
    (resolvedSection I (T ⋙ P) (a ≫ P.map φ)))
  have g₁ := congrArg (fun z => z.f 0) (biprod.lift_fst (resolvedSection I (P ⋙ E) (E.map a))
    (resolvedSection I (T ⋙ P ⋙ E) (E.map a ≫ (P ⋙ E).map φ)))
  have g₂ := congrArg (fun z => z.f 0) (biprod.lift_snd (resolvedSection I (P ⋙ E) (E.map a))
    (resolvedSection I (T ⋙ P ⋙ E) (E.map a ≫ (P ⋙ E).map φ)))
  have m₁ := congrArg (fun z => z.f 0)
    (mapPair_fst P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex))
  have m₂ := congrArg (fun z => z.f 0)
    (mapPair_snd P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex))
  apply pair_ext
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) m₁).trans ?_)
    refine (E.map_comp _ _).symm.trans ((congrArg E.map (f₁.trans (r P a))).trans ?_)
    exact (E.map_comp _ _).trans (g₁.trans (r' (P ⋙ E) (E.map a))).symm
  · refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) m₂).trans ?_)
    refine (E.map_comp _ _).symm.trans ((congrArg E.map (f₂.trans (r (T ⋙ P) (a ≫ P.map φ)))).trans ?_)
    refine (E.map_comp _ _).trans (Eq.trans ?_ (g₂.trans (r' (T ⋙ P ⋙ E) _)).symm)
    exact congrArg (· ≫ _) (E.map_comp _ _)

private theorem section_comp {A₁ A₂ A₃ A₄ : B} {X₁ X₂ X₃ X₄ : C} (x : X₁ ≅ X₂)
    (y : A₁ ≅ E.obj X₂) (t : X₂ ⟶ X₃) (e : X₄ ≅ X₃) (e' : A₂ ≅ E.obj X₃) (v : E.obj X₃ ⟶ A₃)
    (k : A₄ ≅ A₃) :
    (y.hom ≫ E.map x.inv) ≫ E.map (x.hom ≫ t ≫ e.inv) ≫ (E.map e.hom ≫ e'.inv) ≫ e'.hom ≫ v ≫ k.inv =
      y.hom ≫ (E.map t ≫ v) ≫ k.inv := by
  simp only [Category.assoc, E.map_comp, Iso.inv_hom_id_assoc]
  simp only [← E.map_comp_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem integral_zero {D : Type*} [Category* D] [Abelian D] (Q : A ⥤ D) [Q.Additive] {W : D}
    (b : W ⟶ Q.obj M) (h : embeddingUpNat.f 0 = (0 : ℤ)) :
    (integralPair T I Q φ b).f 0 = (singleObjXSelf (.up ℤ) 0 W).hom ≫ (fixedPair T I Q φ b).f 0 ≫
      (extendXIso ((Q.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⊞
        ((T ⋙ Q).mapHomologicalComplex (.up ℕ)).obj I.cocomplex) embeddingUpNat h).inv := by
  have e₁ := extendSingleIso_inv_f embeddingUpNat W 0 0 h
  have e₂ := extendMap_f (fixedPair T I Q φ b) embeddingUpNat h
  refine (congrArg₂ (· ≫ ·) e₁ e₂).trans ?_
  rw [assoc, assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (id_comp _)

/-- The pair defining an invariant section, evaluated by an additive functor. -/
theorem pairValue_section :
    (E.mapHomologicalComplex (.up ℤ)).map (integralPair T I P φ a) ≫
        (pairValue P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) :) =
      (singleValue E Z).hom ≫ integralPair T I (P ⋙ E) φ (E.map a) := by
  rw [← Iso.inv_comp_eq]
  apply from_single_hom_ext
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  let K := (P.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⊞
    (P.mapHomologicalComplex (.up ℕ)).obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
  have i₁ : (singleValue E Z).inv.f 0 =
      (singleObjXSelf (.up ℤ) 0 (E.obj Z)).hom ≫ E.map (singleObjXSelf (.up ℤ) 0 Z).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  have i₂ := integral_zero φ I P a h
  have i₃ := integral_zero φ I (P ⋙ E) (E.map a) h
  have i₄ : (mapHomologicalComplexExtendIso E K embeddingUpNat).inv.f 0 =
      E.map (K.extendXIso embeddingUpNat h).hom ≫
        (((E.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat h).inv := by
    have h' := mapHomologicalComplexExtendIso_hom_f E K embeddingUpNat h
    rw [← cancel_epi ((mapHomologicalComplexExtendIso E K embeddingUpNat).hom.f 0), ← comp_f,
      Iso.hom_inv_id, h', Category.assoc, ← E.map_comp_assoc, Iso.inv_hom_id, E.map_id,
      Category.id_comp, Iso.hom_inv_id]
    rfl
  have i₅ := extendMap_f (mapPair P E I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex))
    embeddingUpNat h
  refine Eq.trans ?_ i₃.symm
  refine (congrArg₂ (· ≫ ·) i₁ (congrArg₂ (· ≫ ·) (congrArg E.map i₂)
    (congrArg₂ (· ≫ ·) i₄ i₅))).trans ?_
  refine (section_comp E (singleObjXSelf (.up ℤ) 0 Z) (singleObjXSelf (.up ℤ) 0 (E.obj Z)) _
    (K.extendXIso embeddingUpNat h)
    (((E.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat h) _ _).trans ?_
  exact congrArg (fun z => _ ≫ z ≫ _) (fixedPair_zero E φ I a)

/-- The reduction of an object in degree zero, evaluated by an additive functor. -/
@[expose] def coneValue (m : ℕ) (Z : C) :
    (E.mapHomologicalComplex (.up ℤ)).obj (mappingCone (m • 𝟙 ((singleFunctor C 0).obj Z))) ⟶
      mappingCone (m • 𝟙 ((singleFunctor B 0).obj (E.obj Z))) :=
  (scalarValue E m _).hom ≫ reduceMap m (singleValue E Z).hom

theorem map_fixed (ha : a ≫ P.map φ ≫ u.app M = a) :
    E.map a ≫ (P ⋙ E).map φ ≫ (evalUntwist E u).app M = E.map a :=
  (congrArg (_ ≫ ·) (E.map_comp _ _).symm).trans ((E.map_comp _ _).symm.trans (congrArg E.map ha))

/-- Evaluation of the fixed points respects the sections given by invariant elements. -/
theorem fixedValue_section (m : ℕ) (ha : a ≫ P.map φ ≫ u.app M = a) :
    (E.mapHomologicalComplex (.up ℤ)).map
          (finiteSection m (integralPair T I P φ a) _ (integralPair_comp T I J P u φ a ha)) ≫
        fixedValue E u φ I J m =
      coneValue E m Z ≫ finiteSection m (integralPair T I (P ⋙ E) φ (E.map a)) _
        (integralPair_comp T I J (P ⋙ E) (evalUntwist E u) φ (E.map a) (map_fixed E u φ a ha)) := by
  let G := E.mapHomologicalComplex (ComplexShape.up ℤ)
  have hz := integralPair_comp T I J P u φ a ha
  have hz' := integralPair_comp T I J (P ⋙ E) (evalUntwist E u) φ (E.map a) (map_fixed E u φ a ha)
  have hg : G.map (integralPair T I P φ a) ≫
      G.map (extendMap (fixedDifferential T I J P u φ) embeddingUpNat) = 0 := by
    rw [← G.map_comp, hz, G.map_zero]
  have hs : ((singleValue E Z).hom ≫ integralPair T I (P ⋙ E) φ (E.map a)) ≫
      extendMap (fixedDifferential T I J (P ⋙ E) (evalUntwist E u) φ) embeddingUpNat = 0 :=
    (assoc _ _ _).trans ((congrArg (_ ≫ ·) hz').trans comp_zero)
  have e₁ := fibreValue_section E m (integralPair T I P φ a) _ hz hg
  have e₂ := finiteSection_square m _ hg _ _ (pairValue_square E u φ I J) _ hs (pairValue_section E φ I a)
  have e₃ := finiteSection_precomp m (singleValue E Z).hom _ _ hz' hs
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (e₂.trans e₃.symm)

end Sections

end Masullo.Foundations.PrismaticSite.NearbyRoof
