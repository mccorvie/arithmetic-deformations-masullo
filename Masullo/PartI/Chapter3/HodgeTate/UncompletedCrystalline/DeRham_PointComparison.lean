module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_PointComparison_Imports

/-! Evaluation and change of coefficients for the point cochain complex.
These constructions keep the restrictions to individual charts in the
étale comparison of Complete Theorem I.3.1.1.1 (pp. 73–74). -/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology HomologicalComplex₂
open Masullo.ADII Masullo.ADII.Affine
attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "QOne" => ComplexShape.embeddingUpNat.extendFunctor ModOne ⋙ DerivedCategory.Q
local notation "liftN" => liftModules.mapHomologicalComplex upN

local notation "barB" F:arg h:arg => Functor.obj (pointBicomplex F) (op h)

section Evaluation
variable {T : Type 1} [Category.{0} T]
  (h : T ⥤ Type) (F : T ⥤ CochainComplex ModZ ℕ) (A : T) (x : h.obj A)

private def moduleHomOfAdd {M N : ModOne} (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro r z
        simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ r z }

private def evalPointZero (n : ℕ) : ((barB F h).X n).X 0 ⟶ liftModules.obj ((F.obj A).X n) :=
  moduleHomOfAdd
    { toFun := fun z => ULift.up ((show PointCochain h ((termDiagrams F).X n)
        (SimplexCategory.mk 0) from z) (ComposableArrows.mk₀ A) x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private def evalSummand (p q n : ℕ) (e : p + q = n) :
    ((barB F h).X p).X q ⟶ ((liftN).obj (F.obj A)).X n :=
  if hq : q = 0 then
    eqToHom (congrArg ((barB F h).X p).X hq) ≫ evalPointZero h F A x p ≫
      eqToHom (congrArg ((liftN).obj (F.obj A)).X (show p = n by omega))
  else 0

private theorem evalSummand_zero (p : ℕ) :
    evalSummand h F A x p 0 p (Nat.add_zero p) = evalPointZero h F A x p := by
  simp only [evalSummand, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem evalSummand_pos (p q n : ℕ) (e : p + q = n) (hq : q ≠ 0) :
    evalSummand h F A x p q n e = 0 := dite_eq_right hq

private def evalPointHom : (barB F h).total upN ⟶ (liftN).obj (F.obj A) :=
  CochainComplex.ofHom
    (fun n => (barB F h).totalDesc (fun p q e => evalSummand h F A x p q n e))
    (fun n => by
      apply total.hom_ext
      intro p q e
      change p + q = n at e
      rw [total_d, Preadditive.add_comp, Preadditive.comp_add,
        (barB F h).ι_D₁_assoc, (barB F h).ι_D₂_assoc,
        (barB F h).d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) (by change p+1+q=n+1; change p+q=n at e; omega),
        (barB F h).d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) (by change p+(q+1)=n+1; change p+q=n at e; omega),
        Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
        ι_totalDesc, ι_totalDesc, ι_totalDesc_assoc]
      rw [evalSummand_pos h F A x p (q+1) (n+1) _ (Nat.succ_ne_zero q), comp_zero, smul_zero, add_zero]
      by_cases hq : q = 0
      · subst q
        have hn : n = p := by omega
        cases hn
        rw [evalSummand_zero, evalSummand_zero]
        -- horizontal sign is one
        change (1 : ℤˣ) • _ = _
        rw [one_smul]
        rfl
      · rw [evalSummand_pos h F A x (p+1) q (n+1) _ hq, comp_zero, smul_zero,
          evalSummand_pos h F A x p q n _ hq, zero_comp])

@[reassoc] private theorem evalPointHom_ι (n : ℕ) (p q : ℕ) (e : p+q=n) :
    (barB F h).ιTotal upN p q n e ≫ (evalPointHom h F A x).f n = evalSummand h F A x p q n e :=
  (barB F h).ι_totalDesc (fun p q e => evalSummand h F A x p q n e) p q e

/-- Evaluating a total cochain at a point recovers the value in the bar degree zero
and kills the positive bar degrees. -/
def pointEvaluation :
    (pointSections F).obj (op h) ⟶ lift.obj (DerivedCategory.Q.obj ((F.obj A).extend
      ComplexShape.embeddingUpNat)) :=
  (QOne).map (evalPointHom h F A x) ≫ liftIso.inv.app (F.obj A)

end Evaluation

section CompareEvaluation
variable {T T' : Type 1} [Category.{0} T] [Category.{0} T']
  {h : T ⥤ Type} {h' : T' ⥤ Type}
  {F : T ⥤ CochainComplex ModZ ℕ} {F' : T' ⥤ CochainComplex ModZ ℕ}
  {A : T} {A' : T'} {x : h.obj A} {x' : h'.obj A'}

private theorem evalPointHom_comp (u : (barB F h) ⟶ (barB F' h'))
    (v : F.obj A ⟶ F'.obj A')
    (hv : ∀ p, (u.f p).f 0 ≫ evalPointZero h' F' A' x' p =
      evalPointZero h F A x p ≫ liftModules.map (v.f p)) :
    total.map u upN ≫ evalPointHom h' F' A' x' =
      evalPointHom h F A x ≫ (liftN).map v := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro p q e
  simp only [HomologicalComplex.comp_f, ιTotal_map_assoc, evalPointHom_ι_assoc,
    evalPointHom_ι]
  change p+q=n at e
  by_cases hq : q = 0
  · subst q
    have hn : n = p := by omega
    cases hn
    rw [evalSummand_zero, evalSummand_zero]
    exact hv _
  · rw [evalSummand_pos _ _ _ _ _ _ _ _ hq, evalSummand_pos _ _ _ _ _ _ _ _ hq, comp_zero, zero_comp]

private theorem pointEvaluation_comp (u : (barB F h) ⟶ (barB F' h'))
    (v : F.obj A ⟶ F'.obj A')
    (hv : ∀ p, (u.f p).f 0 ≫ evalPointZero h' F' A' x' p =
      evalPointZero h F A x p ≫ liftModules.map (v.f p)) :
    totalize.map u ≫ pointEvaluation h' F' A' x' =
      pointEvaluation h F A x ≫ (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙
        DerivedCategory.Q ⋙ lift).map v := by
  change (QOne).map (total.map u upN) ≫ (QOne).map (evalPointHom h' F' A' x') ≫ _ =
    ((QOne).map (evalPointHom h F A x) ≫ liftIso.inv.app (F.obj A)) ≫ _
  rw [← Category.assoc, ← (QOne).map_comp, evalPointHom_comp u v hv, (QOne).map_comp,
    Category.assoc, Category.assoc]
  exact congrArg ((QOne).map (evalPointHom h F A x) ≫ ·)
    (liftIso.inv.naturality v)

end CompareEvaluation

section ComparisonMaps
variable {T T' : Type 1} [Category.{0} T] [Category.{0} T']
  (h : T ⥤ Type) (F : T ⥤ CochainComplex ModZ ℕ)

/-- Evaluation after pullback of points is evaluation at the image point. -/
theorem pointEvaluation_pullback {k : T ⥤ Type} (f : k ⟶ h) (A : T) (x : k.obj A) :
    (pointSections F).map f.op ≫ pointEvaluation k F A x =
      pointEvaluation h F A (f.app A x) := by
  have e := pointEvaluation_comp (h := h) (h' := k) (F := F) (F' := F) (A := A) (A' := A)
    ((pointBicomplex F).map f.op) (𝟙 (F.obj A))
    (x := f.app A x) (x' := x) (fun p => by
      rw [HomologicalComplex.id_f, liftModules.map_id, Category.comp_id]
      rfl)
  refine e.trans ?_
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id
    (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q ⋙ lift) _)).trans
      (Category.comp_id _)

/-- Restriction to a smaller indexing category preserves evaluation at its points. -/
theorem pointEvaluation_restrict (v : T' ⥤ T) (A : T') (x : h.obj (v.obj A)) :
    (pointSectionsRestrict v F).app (op h) ≫ pointEvaluation (v ⋙ h) (v ⋙ F) A x =
      pointEvaluation h F (v.obj A) x := by
  have e := pointEvaluation_comp (h := h) (h' := v ⋙ h) (F := F) (F' := v ⋙ F)
    (A := v.obj A) (A' := A) ((pointBicomplexRestrict v F).app (op h))
    (𝟙 (F.obj (v.obj A))) (x := x) (x' := x) (fun p => by
      rw [HomologicalComplex.id_f, liftModules.map_id, Category.comp_id]
      apply ConcreteCategory.hom_ext
      intro z
      let w : PointCochain h ((termDiagrams F).X p) (SimplexCategory.mk 0) := z
      change ULift.up (w (ComposableArrows.mk₀ A ⋙ v) x) =
        ULift.up (w (ComposableArrows.mk₀ (v.obj A)) x)
      have e : ComposableArrows.mk₀ A ⋙ v = ComposableArrows.mk₀ (v.obj A) :=
        ComposableArrows.ext₀ rfl
      have hw : HEq (w (ComposableArrows.mk₀ A ⋙ v)) (w (ComposableArrows.mk₀ (v.obj A))) :=
        congr_arg_heq w e
      exact congrArg ULift.up (congrFun (eq_of_heq hw) x))
  refine e.trans ?_
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id
    (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q ⋙ lift) _)).trans
      (Category.comp_id _)

/-- Evaluation commutes with maps of coefficient complexes. -/
theorem pointEvaluation_coefficients {G : T ⥤ CochainComplex ModZ ℕ}
    (t : F ⟶ G) (A : T) (x : h.obj A) :
    (pointSectionsMap t).app (op h) ≫ pointEvaluation h G A x =
      pointEvaluation h F A x ≫ (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙
        DerivedCategory.Q ⋙ lift).map (t.app A) :=
  pointEvaluation_comp (h := h) (h' := h) (F := F) (F' := G)
    (A := A) (A' := A) ((pointBicomplexMap t).app (op h)) (t.app A)
    (x := x) (x' := x) (fun _ => rfl)

end ComparisonMaps

section AugmentationEvaluation
variable {J : Type*} [Category* J] {T : Type 1} [Category.{0} T]
  {L : J ⥤ CochainComplex ModZ ℕ} {p : J ⥤ (T ⥤ Type)ᵒᵖ}
  {F : T ⥤ CochainComplex ModZ ℕ} (a : PointFamily L p F) (j : J) (A : T)
  (x : (p.obj j).unop.obj A)

/-- Evaluating a family augmentation gives the specified family map. -/
theorem pointAugmentation_eval :
    (pointAugmentation a).app j ≫ pointEvaluation (p.obj j).unop F A x =
      (ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q ⋙ lift).map (a.map j A x) := by
  let f : (liftN).obj (L.obj j) ⟶ (barB F ((p.obj j).unop)).total upN :=
    (ClassicalCech.fromRow a.rows).app j
  have he : f ≫ evalPointHom (p.obj j).unop F A x = (liftN).map (a.map j A x) := by
    apply HomologicalComplex.hom_ext
    intro n
    have hf : f.f n = (a.edge j n).f 0 ≫ (barB F ((p.obj j).unop)).ιTotal upN n 0 n rfl :=
      (ClassicalCech.fromRow_app_f a.rows j n).trans
        (ιTotal_map _ _ (a.rows.app j) upN n 0 n rfl)
    erw [HomologicalComplex.comp_f, hf, Category.assoc, evalPointHom_ι,
      evalSummand_zero, PointFamily.edge_f]
    rfl
  change (liftIso.hom.app (L.obj j) ≫ (QOne).map f) ≫
    ((QOne).map (evalPointHom (p.obj j).unop F A x) ≫ liftIso.inv.app (F.obj A)) = _
  rw [Category.assoc, ← Category.assoc ((QOne).map f), ← (QOne).map_comp, he,
    ← Category.assoc]
  have hn := liftIso.hom.naturality (a.map j A x)
  change _ ≫ liftIso.hom.app (F.obj A) =
    liftIso.hom.app (L.obj j) ≫ (QOne).map ((liftN).map (a.map j A x)) at hn
  rw [← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end AugmentationEvaluation

section Products
variable {T : Type 1} [Category.{0} T] (points : T ⥤ Type)
  (F : T ⥤ CochainComplex ModZ ℕ) (p : ℕ)

private abbrev ChainPoint : Type 1 := Σ σ : ComposableArrows T p, points.obj (σ.obj 0)

private def chainPointComplex (i : ChainPoint points p) : CochainComplex ModOne ℕ :=
  (liftN).obj (F.obj (i.1.obj (Fin.last p)))

private def chainPointProjection (i : ChainPoint points p) :
    (barB F points).flip.X p ⟶ chainPointComplex points F p i where
  f q := moduleHomOfAdd
    { toFun := fun z => ULift.up ((show PointCochain points ((termDiagrams F).X q)
        (SimplexCategory.mk p) from z) i.1 i.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm' _ _ _ := rfl

private def rowFan : Fan (chainPointComplex points F p) :=
  Fan.mk ((barB F points).flip.X p) (chainPointProjection points F p)

private def rowFanLift (s : Fan (chainPointComplex points F p)) :
    s.pt ⟶ (barB F points).flip.X p where
  f q := by
    let ev (σ : ComposableArrows T p) (x : points.obj (σ.obj 0)) :
        s.pt.X q ⟶ liftModules.obj ((F.obj (σ.obj (Fin.last p))).X q) :=
      (s.proj ⟨σ, x⟩).f q
    exact moduleHomOfAdd
      { toFun := fun z (σ : ComposableArrows T p) x => (ev σ x z).down
        map_zero' := funext fun σ => funext fun x =>
          congrArg (fun z : ULift.{1} ((F.obj (σ.obj (Fin.last p))).X q) => z.down)
            ((ev σ x).hom.map_zero)
        map_add' := fun z w => funext fun σ => funext fun x =>
          congrArg (fun z : ULift.{1} ((F.obj (σ.obj (Fin.last p))).X q) => z.down)
            ((ev σ x).hom.map_add z w) }
  comm' q r _ := by
    apply ConcreteCategory.hom_ext
    intro z
    funext σ x
    exact congrArg ULift.down (ConcreteCategory.congr_hom ((s.proj ⟨σ, x⟩).comm q r) z)

private def rowFan_isLimit : IsLimit (rowFan points F p) := by
  refine Fan.IsLimit.mk _ (rowFanLift points F p) ?_ ?_
  · intro s i
    apply HomologicalComplex.hom_ext
    intro q
    rfl
  · intro s m hm
    apply HomologicalComplex.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro z
    funext σ x
    exact congrArg ULift.down (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (hm ⟨σ, x⟩) q) z)

private def rowIso :
    (barB F points).flip.X p ≅ ∏ᶜ chainPointComplex points F p :=
  (rowFan_isLimit points F p).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc] private theorem rowIso_π (i : ChainPoint points p) :
    (rowIso points F p).hom ≫ Pi.π _ i = chainPointProjection points F p i :=
  (limit.isLimit _).fac (rowFan points F p) ⟨i⟩

private theorem productQuasiIso {V : Type*} [Category* V] [Abelian V] {I : Type*}
    [HasProductsOfShape I V] [HasExactLimitsOfShape (Discrete I) V]
    {K L : I → CochainComplex V ℕ}
    (f : ∀ i, K i ⟶ L i) (hf : ∀ i, QuasiIso (f i)) :
    QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor V upN n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := V) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete I)
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have (i : I) : IsIso (H.map (f i)) :=
    (quasiIsoAt_iff_isIso_homologyMap (f i) n).mp ((hf i).quasiIsoAt n)
  have : IsIso (H.map (Limits.Pi.map f) ≫ piComparison H L) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map f)) (piComparison H L)

private local instance moduleOneLimits : HasLimitsOfSize.{1, 1} (ModuleCat.{1} ℤ) :=
  ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}

private theorem moduleExactProducts (I : Type 1) :
    HasExactLimitsOfShape (Discrete I) (ModuleCat.{1} ℤ) := by
  let W : ModuleCat.{1} ℤ ⥤ AddCommGrpCat.{1} := forget₂ _ _
  exact HasExactLimitsOfShape.domain_of_functor (C := ModuleCat.{1} ℤ)
    (D := AddCommGrpCat.{1}) (Discrete I) W

private theorem pointSectionCoefficients_quasiIso {G : T ⥤ CochainComplex ModZ ℕ}
    (t : F ⟶ G) (ht : ∀ A, QuasiIso (t.app A)) :
    QuasiIso (total.map ((pointBicomplexMap t).app (op points)) upN) := by
  apply Masullo.ADII.Descent.quasiIso_totalMap_of_rows
  intro p
  let g := ((flipFunctor ModOne upN upN).map ((pointBicomplexMap t).app (op points))).f p
  let f (i : ChainPoint points p) : chainPointComplex points F p i ⟶ chainPointComplex points G p i :=
    (liftN).map (t.app (i.1.obj (Fin.last p)))
  have hf (i : ChainPoint points p) : QuasiIso (f i) := by
    have := ht (i.1.obj (Fin.last p))
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ liftModules
  have := moduleExactProducts (ChainPoint points p)
  have hq := productQuasiIso (V := ModuleCat.{1} ℤ) f hf
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (rowIso points F p) (rowIso points G p) ?_)).mpr hq
  change (rowIso points F p).hom ≫ Limits.Pi.map f = g ≫ (rowIso points G p).hom
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Category.assoc, rowIso_π, Limits.Pi.map_π, rowIso_π_assoc]
  rfl

/-- A pointwise quasi-isomorphism of coefficients induces an isomorphism on the total point complex. -/
theorem pointSectionsMap_isIso {G : T ⥤ CochainComplex ModZ ℕ}
    (t : F ⟶ G) (ht : ∀ A, QuasiIso (t.app A)) :
    IsIso ((pointSectionsMap t).app (op points)) := by
  have hq := pointSectionCoefficients_quasiIso points F t ht
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hq)

end Products

section TotalComparison

private local instance pointTotalSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change _ * 1 = (-1 : ℤˣ)^q * (-1)^((p+1)*q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change _ = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]
    rfl

/-- A quasi-isomorphism in each fixed coefficient degree induces an isomorphism on total point
complexes in the derived category. -/
theorem totalize_isIso_of_columns
    {B D : HomologicalComplex₂ ModOne upN upN} (f : B ⟶ D)
    (hf : ∀ p, QuasiIso (f.f p)) : IsIso (totalize.map f) := by
  let g : B.flip ⟶ D.flip := (flipFunctor ModOne upN upN).map f
  have hu := Masullo.ADII.Descent.quasiIso_totalMap_of_rows g (fun q => hf q)
  have hq : QuasiIso (total.map f upN) := by
    apply quasiIso_of_arrow_mk_iso (total.map g upN) _
      (Arrow.isoMk (B.totalFlipIso upN) (D.totalFlipIso upN) ?_)
    change (B.totalFlipIso upN).hom ≫ total.map f upN =
      total.map g upN ≫ (D.totalFlipIso upN).hom
    apply HomologicalComplex.hom_ext
    intro n
    apply total.hom_ext
    intro q p h
    simp only [HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
      ιTotal_map, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
    rfl
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hq)

/-- The family augmentation is an isomorphism if the single-row augmentations are
quasi-isomorphisms in every coefficient degree. -/
theorem pointAugmentation_isIso {J : Type*} [Category* J] {T : Type 1} [Category.{0} T]
    {L : J ⥤ CochainComplex ModZ ℕ} {p : J ⥤ (T ⥤ Type)ᵒᵖ}
    {F : T ⥤ CochainComplex ModZ ℕ} (a : PointFamily L p F) (j : J)
    (ha : ∀ q, QuasiIso (a.edge j q)) : IsIso ((pointAugmentation a).app j) := by
  let f := (ClassicalCech.fromRow a.rows).app j
  have hf : QuasiIso f := by
    apply AffineCris.quasiIso_of_rowEdge _ (a.row j) ha
    intro q
    exact (ClassicalCech.fromRow_app_f a.rows j q).trans
      (ιTotal_map _ _ (a.rows.app j) upN q 0 q rfl)
  have he := (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr hf
  exact IsIso.comp_isIso' (inferInstance : IsIso (liftIso.hom.app (L.obj j)))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr he)

end TotalComparison


/-! ### Injective coefficients on the chart indexing category -/

section PointLimits

open Masullo.Roos

private local instance liftSmallLimits : PreservesLimitsOfSize.{0,0} liftModules :=
  inferInstanceAs (PreservesLimitsOfSize.{0,0} (ModuleCat.uliftFunctor.{1,0} ℤ))

private local instance liftInjectiveModules : liftModules.PreservesInjectiveObjects :=
  inferInstanceAs (ModuleCat.uliftFunctor.{1,0} ℤ).PreservesInjectiveObjects

section
variable {C : Type} [SmallCategory C]

private def cofreeLiftIso (c : C) (M : ModZ) :
    (evaluationRightAdjoint ModZ c).obj M ⋙ liftModules ≅
      (evaluationRightAdjoint ModOne c).obj (liftModules.obj M) :=
  NatIso.ofComponents
    (fun t => PreservesProduct.iso liftModules (fun _ : t ⟶ c => M))
    (fun {t t'} f => by
      apply Pi.hom_ext
      intro g
      simp only [Functor.comp_map, evaluationRightAdjoint_obj_map, PreservesProduct.iso_hom]
      erw [Category.assoc, Category.assoc, piComparison_comp_π, Pi.lift_comp_π,
        ← liftModules.map_comp, Pi.lift_comp_π, piComparison_comp_π]
      rfl)

private theorem smallLiftInjective (F : C ⥤ ModZ) (hF : Injective F) :
    Injective (F ⋙ liftModules) := by
  let Q (c : C) := (evaluationRightAdjoint ModZ c).obj (Injective.under (F.obj c))
  let a (c : C) : F ⟶ Q c := (evaluationAdjunctionLeft ModZ c).homEquiv F _
    (Injective.ι (F.obj c))
  let i : F ⟶ ∏ᶜ Q := Pi.lift a
  have hi : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro c
    have h : i.app c ≫ (Pi.π Q c).app c ≫
      (evaluationAdjunctionLeft ModZ c).counit.app (Injective.under (F.obj c)) =
        Injective.ι (F.obj c) := by
      rw [← Category.assoc]
      have hπ : i.app c ≫ (Pi.π Q c).app c = (a c).app c :=
        congrArg (fun k : F ⟶ Q c => k.app c) (Pi.lift_comp_π a c)
      rw [hπ]
      exact ((evaluationAdjunctionLeft ModZ c).homEquiv F _).symm_apply_apply _
    exact mono_of_mono_fac h
  have := hF
  let r : Retract F (∏ᶜ Q) :=
    ⟨i, Injective.factorThru (𝟙 F) i, Injective.comp_factorThru (𝟙 F) i⟩
  let W := (Functor.whiskeringRight C ModZ ModOne).obj liftModules
  have hQ (c : C) : Injective (W.obj (Q c)) := by
    have hj : Injective (liftModules.obj (Injective.under (F.obj c))) := inferInstance
    exact Injective.of_iso (cofreeLiftIso c (Injective.under (F.obj c))).symm
      ((evaluationAdjunctionLeft ModOne c).map_injective _ hj)
  have := hQ
  have hW : Injective (W.obj (∏ᶜ Q)) :=
    Injective.of_iso (PreservesProduct.iso W Q).symm inferInstance
  have := hW
  exact (r.map W).injective

end

section

variable {T : Type 1} [Category.{0} T] [EssentiallySmall.{0} T]

-- Lift injective diagrams by passing to the small model of the indexing category.
private theorem liftDiagramInjective (F : T ⥤ ModZ) (hF : Injective F) :
    Injective (F ⋙ liftModules) := by
  let E := (equivSmallModel.{0} T).symm
  let C := SmallModel.{0} T
  let W₀ := (Functor.whiskeringLeft C T ModZ).obj E.functor
  let W₁ := (Functor.whiskeringLeft C T ModOne).obj E.functor
  have : W₀.IsEquivalence := inferInstanceAs ((Functor.whiskeringLeft C T ModZ).obj E.functor).IsEquivalence
  have : W₁.IsEquivalence := inferInstanceAs ((Functor.whiskeringLeft C T ModOne).obj E.functor).IsEquivalence
  have hi : Injective (W₀.obj F) := W₀.injective_obj_of_injective hF
  exact (W₁.asEquivalence.map_injective_iff (F ⋙ liftModules)).mp
    (smallLiftInjective (W₀.obj F) hi)

end

section
variable {T : Type 1} [Category.{0} T]

private def liftRing : ModOne ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  ModuleCat.restrictScalars ULift.ringEquiv.toRingHom

private def forgetRing : ModuleCat.{1} (ULift.{1} ℤ) ⥤ ModOne :=
  ModuleCat.restrictScalars ULift.ringEquiv.symm.toRingHom

private local instance liftRing_equiv : liftRing.IsEquivalence :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv.{0,1} (R := ℤ)).toRingHom).IsEquivalence

private local instance forgetRing_equiv : forgetRing.IsEquivalence :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv.{0,1} (R := ℤ)).symm.toRingHom).IsEquivalence

private local instance forgetRing_additive : forgetRing.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv.{0,1} (R := ℤ)).symm.toRingHom).Additive

local notation "unitPoints" T:arg => Functor.obj (Functor.const T) PUnit

private def coeffDiagram (F : T ⥤ ModZ) :
    ULiftHom.{1} T ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  ULiftHom.down ⋙ F ⋙ liftModules ⋙ liftRing

private theorem coeffInjective [EssentiallySmall.{0} T] (F : T ⥤ ModZ) (hF : Injective F) :
    Injective (coeffDiagram F) := by
  let W := (Functor.whiskeringRight T ModOne _).obj liftRing
  have : W.IsEquivalence := inferInstanceAs ((Functor.whiskeringRight T ModOne _).obj liftRing).IsEquivalence
  let V := (Functor.whiskeringLeft (ULiftHom.{1} T) T (ModuleCat.{1} (ULift.{1} ℤ))).obj ULiftHom.down
  have : V.IsEquivalence := inferInstanceAs
    ((Functor.whiskeringLeft (ULiftHom.{1} T) T (ModuleCat.{1} (ULift.{1} ℤ))).obj
      (ULiftHom.equiv (C := T) : T ≌ ULiftHom.{1} T).inverse).IsEquivalence
  exact V.injective_obj_of_injective (W.injective_obj_of_injective (liftDiagramInjective F hF))

private def limitCochainsEquiv (F : T ⥤ ModZ) (a : SimplexCategory) :
    PointCochain (unitPoints T) F a ≃+ Roos.Cochains (coeffDiagram F) a.len where
  toFun x τ := ULift.up (x (τ ⋙ ULiftHom.down) PUnit.unit)
  invFun x σ _ := (x (σ ⋙ ULiftHom.up)).down
  left_inv x := by
    funext σ u
    cases u
    rfl
  right_inv x := by
    funext τ
    rfl
  map_add' x y := rfl

private def limitCosimpIso (F : T ⥤ ModZ) :
    pointCochains (unitPoints T) F ≅ Roos.cosimp (coeffDiagram F) ⋙ forgetRing :=
  NatIso.ofComponents (fun a => (limitCochainsEquiv F a).toIntLinearEquiv.toModuleIso)
    (fun _ => rfl)

private def limitComplexComparison (F : T ⥤ ModZ) :
    (pointComplex (unitPoints T)).obj F ≅
      (forgetRing.mapHomologicalComplex upN).obj (Roos.complexFunctor.obj (coeffDiagram F)) :=
  (alternatingCofaceMapComplex _).mapIso (limitCosimpIso F) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      forgetRing).symm.app (Roos.cosimp (coeffDiagram F))

private theorem limitCochainsEquiv_d (F : T ⥤ ModZ) (n : ℕ)
    (x : PointCochain (unitPoints T) F (SimplexCategory.mk n)) :
    limitCochainsEquiv F (SimplexCategory.mk (n+1)) (((pointComplex (unitPoints T)).obj F).d n (n+1) x) =
      Roos.dₗ (coeffDiagram F) n (limitCochainsEquiv F (SimplexCategory.mk n) x) :=
  (ConcreteCategory.congr_hom ((limitComplexComparison F).hom.comm n (n+1)) x).symm

section Injective
variable [EssentiallySmall.{0} T] (F : T ⥤ ModZ)
  (c : Cone F)

/-- The augmentation of the limit of an injective diagram into cochains with constant
one-point functor is a quasi-isomorphism. The given cone is a limit cone. -/
theorem pointLimitEdge_quasiIso (hc : IsLimit c) (hF : Injective F)
    (a : (CochainComplex.single₀ _).obj (liftModules.obj c.pt) ⟶ (pointComplex (unitPoints T)).obj F)
    (ha : ∀ (x : ULift.{1} c.pt) (σ : ComposableArrows T 0) (y : PUnit),
      (show PointCochain (unitPoints T) F (SimplexCategory.mk 0) from a.f 0 x) σ y =
        c.π.app (σ.obj 0) x.down) : QuasiIso a := by
  let L := liftModules ⋙ liftRing
  have : PreservesLimitsOfShape T liftModules :=
    preservesLimitsOfShape_of_equiv (equivSmallModel.{0} T).symm liftModules
  have : PreservesLimitsOfShape T liftRing := inferInstanceAs
    (PreservesLimitsOfShape T (ModuleCat.restrictScalars
      (ULift.ringEquiv.{0,1} (R := ℤ)).toRingHom))
  let k : Cone (coeffDiagram F) := (L.mapCone c).whisker ULiftHom.down
  have hk : IsLimit k := (isLimitOfPreserves L hc).whiskerEquivalence
    (ULiftHom.equiv (C := T) : T ≌ ULiftHom.{1} T).symm
  let e : L.obj c.pt ≅ limit (coeffDiagram F) :=
    hk.conePointUniqueUpToIso (limit.isLimit _)
  have hε (x : ULift.{1} c.pt) :
      limitCochainsEquiv F (SimplexCategory.mk 0) (a.f 0 x) =
        Roos.εₗ (coeffDiagram F) (e.hom x) := by
    funext τ
    have hπ : e.hom ≫ limit.π (coeffDiagram F) (τ.obj (Fin.last 0)) =
        k.π.app (τ.obj (Fin.last 0)) := (limit.isLimit _).fac k _
    exact (congrArg ULift.up (ha x (τ ⋙ ULiftHom.down) PUnit.unit)).trans
      (ConcreteCategory.congr_hom hπ x).symm
  let B := (pointComplex (unitPoints T)).obj F
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 0)
      (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 1) (B.shape _ _ (by decide))]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      change PointCochain (unitPoints T) F (SimplexCategory.mk 0) at x
      change B.d 0 1 x = 0 at hx
      have hd : Roos.dₗ (coeffDiagram F) 0 (limitCochainsEquiv F (SimplexCategory.mk 0) x) = 0 :=
        (limitCochainsEquiv_d F 0 x).symm.trans
          ((congrArg (limitCochainsEquiv F (SimplexCategory.mk 1)) hx).trans (map_zero _))
      obtain ⟨z, hz⟩ := Roos.exists_εₗ (coeffDiagram F) _ hd
      refine ⟨e.inv z, (limitCochainsEquiv F (SimplexCategory.mk 0)).injective ?_⟩
      exact (hε (e.inv z)).trans ((congrArg (Roos.εₗ (coeffDiagram F))
        (ConcreteCategory.congr_hom e.inv_hom_id z)).trans hz)
    · apply (ModuleCat.mono_iff_injective (a.f 0)).mpr
      intro x y hxy
      have he : Roos.εₗ (coeffDiagram F) (e.hom x) = Roos.εₗ (coeffDiagram F) (e.hom y) :=
        (hε x).symm.trans ((congrArg (limitCochainsEquiv F (SimplexCategory.mk 0)) hxy).trans (hε y))
      exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance (Roos.εₗ_injective _ he)
  | succ n =>
    apply (quasiIsoAt_iff_exactAt a (n+1) (CochainComplex.exactAt_succ_single_obj _ _)).mpr
    apply (HomologicalComplex.exactAt_iff' B n (n+1) (n+2) (by simp) (by simp)).mpr
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change PointCochain (unitPoints T) F (SimplexCategory.mk (n+1)) at x
    change B.d (n+1) (n+2) x = 0 at hx
    have hd : Roos.dₗ (coeffDiagram F) (n+1) (limitCochainsEquiv F (SimplexCategory.mk (n+1)) x) = 0 :=
      (limitCochainsEquiv_d F (n+1) x).symm.trans
        ((congrArg (limitCochainsEquiv F (SimplexCategory.mk (n+2))) hx).trans (map_zero _))
    have := coeffInjective F hF
    obtain ⟨z, hz⟩ := Roos.roAcyclic_of_injective (coeffDiagram F) n _ hd
    refine ⟨(limitCochainsEquiv F (SimplexCategory.mk n)).symm z,
      (limitCochainsEquiv F (SimplexCategory.mk (n+1))).injective ?_⟩
    exact (limitCochainsEquiv_d F n _).trans
      ((congrArg (Roos.dₗ (coeffDiagram F) n) (AddEquiv.apply_symm_apply _ z)).trans hz)

end Injective

end

end PointLimits

end Masullo.Complete.UncompletedCrystalline
