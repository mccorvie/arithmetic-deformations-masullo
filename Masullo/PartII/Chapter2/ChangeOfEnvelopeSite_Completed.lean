module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Cohomology
public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion

/-!
# The completed structure sheaf under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications ... give the
same site, crystals and comparison maps", for the completed coefficients `Ô` of
Lemma II.3.3.3.1, p. 179.

Let `D` be a diagram of `A`-algebras, `S` an `A`-algebra and `b` an element of `S`. The sheaf
`completedSheafOf D S b` is the limit over `s` of the cokernels of `b ^ s` on the sheaf of
`S`-modules `S ⊗_A O_D`. For the diagram of Chapter 2, for `S` the completion of `A` at the ideal of
the prism and `b` the chosen generator, it is `completedSheaf` (`completedSheafOf_levelFunctor`). An
isomorphism `e : D ≅ D'` identifies these sheaves, with their projections, and it carries the
completion map `O_D → Ô_D` to the completion map `O_{D'} → Ô_{D'}`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction

universe u

variable {A : Type u} [CommRing A]

/-! ### Left adjoints under equivalences of categories -/

section Adjoints

variable {B C B' C' : Type*} [Category* B] [Category* C] [Category* B'] [Category* C']
  {L : B ⥤ C} {R : C ⥤ B} (adj : L ⊣ R) {L' : B' ⥤ C'} {R' : C' ⥤ B'} (adj' : L' ⊣ R')
  (P : B ⥤ B') (V : C ⥤ C') (σ : R ⋙ P ≅ V ⋙ R')

/-- The comparison `L' (P F) → V (L F)` of left adjoints given by an isomorphism of the right
adjoints. -/
@[expose] def leftComparison (F : B) : L'.obj (P.obj F) ⟶ V.obj (L.obj F) :=
  (adj'.homEquiv _ _).symm (P.map (adj.unit.app F) ≫ σ.hom.app (L.obj F))

/-- The comparison of left adjoints commutes with the units. -/
theorem unit_leftComparison (F : B) :
    adj'.unit.app (P.obj F) ≫ R'.map (leftComparison adj adj' P V σ F) =
      P.map (adj.unit.app F) ≫ σ.hom.app (L.obj F) :=
  (adj'.homEquiv_unit _ _ _).symm.trans ((adj'.homEquiv _ _).apply_symm_apply _)

/-- If `P` and `V` are equivalences of categories, the comparison of left adjoints is an
isomorphism. -/
theorem leftComparison_isIso [P.IsEquivalence] [V.IsEquivalence] (F : B) :
    IsIso (leftComparison adj adj' P V σ F) := by
  have hY (Y : C) : Function.Bijective
      fun t : V.obj (L.obj F) ⟶ V.obj Y => leftComparison adj adj' P V σ F ≫ t := by
    have h : (fun t : L.obj F ⟶ Y => leftComparison adj adj' P V σ F ≫ V.map t) =
        fun t => (adj'.homEquiv _ _).symm (P.map (adj.homEquiv _ _ t) ≫ σ.hom.app Y) := by
      funext t
      apply (adj'.homEquiv _ _).injective
      rw [Equiv.apply_symm_apply, adj'.homEquiv_unit, R'.map_comp, ← Category.assoc,
        unit_leftComparison, adj.homEquiv_unit, P.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (σ.hom.naturality t).symm
    have h₁ : Function.Bijective
        fun t : L.obj F ⟶ Y => leftComparison adj adj' P V σ F ≫ V.map t := by
      rw [h]
      refine (adj'.homEquiv _ _).symm.bijective.comp ?_
      exact ((Iso.homToEquiv (σ.app Y)).bijective.comp
        (Functor.FullyFaithful.ofFullyFaithful P).homEquiv.bijective).comp
          (adj.homEquiv _ _).bijective
    have h₂ : Function.Bijective fun t : L.obj F ⟶ Y => V.map t :=
      ⟨V.map_injective, V.map_surjective⟩
    exact (Function.Bijective.of_comp_iff
      (fun t : V.obj (L.obj F) ⟶ V.obj Y => leftComparison adj adj' P V σ F ≫ t) h₂).1 h₁
  refine isIso_iff_coyoneda_map_bijective _ |>.2 fun T => ?_
  let i := V.objObjPreimageIso T
  have h : Function.Bijective fun t : V.obj (L.obj F) ⟶ T =>
      (leftComparison adj adj' P V σ F ≫ t ≫ i.inv) ≫ i.hom :=
    (Iso.homToEquiv i).bijective.comp
      ((hY (V.objPreimage T)).comp (Iso.homToEquiv i.symm).bijective)
  have h' : (fun t : V.obj (L.obj F) ⟶ T => (leftComparison adj adj' P V σ F ≫ t ≫ i.inv) ≫
      i.hom) = fun t => leftComparison adj adj' P V σ F ≫ t := by
    funext t
    rw [Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  rw [h'] at h
  exact h

end Adjoints

/-! ### Cokernels and limits under equivalences of categories -/

section Quotients

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  (V : C ⥤ C') [V.IsEquivalence] [V.Additive]

/-- An equivalence of categories commutes with cokernels. -/
@[expose] def cokernelChange {X : C} {Y : C'} (φ : X ⟶ X) (φ' : Y ⟶ Y) (i : V.obj X ≅ Y)
    (w : V.map φ ≫ i.hom = i.hom ≫ φ') : V.obj (cokernel φ) ≅ cokernel φ' :=
  PreservesCokernel.iso V φ ≪≫ cokernel.mapIso _ _ i i w

/-- The comparison of cokernels commutes with the projections. -/
theorem π_cokernelChange {X : C} {Y : C'} (φ : X ⟶ X) (φ' : Y ⟶ Y) (i : V.obj X ≅ Y)
    (w : V.map φ ≫ i.hom = i.hom ≫ φ') :
    V.map (cokernel.π φ) ≫ (cokernelChange V φ φ' i w).hom = i.hom ≫ cokernel.π φ' := by
  rw [cokernelChange, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc]
  exact cokernel.π_desc _ _ _

/-- A square of cokernels commutes if it commutes before the projection. -/
theorem cokernelChange_natural {X : C} {Y : C'} {φ ψ : X ⟶ X} {φ' ψ' : Y ⟶ Y} (i : V.obj X ≅ Y)
    (w : V.map φ ≫ i.hom = i.hom ≫ φ') (z : V.map ψ ≫ i.hom = i.hom ≫ ψ')
    (t : cokernel φ ⟶ cokernel ψ) (t' : cokernel φ' ⟶ cokernel ψ')
    (h : cokernel.π φ ≫ t = cokernel.π ψ) (h' : cokernel.π φ' ≫ t' = cokernel.π ψ') :
    V.map t ≫ (cokernelChange V ψ ψ' i z).hom = (cokernelChange V φ φ' i w).hom ≫ t' := by
  rw [← cancel_epi (V.map (cokernel.π φ)), ← V.map_comp_assoc, h, π_cokernelChange,
    ← Category.assoc, π_cokernelChange, Category.assoc, h']

end Quotients

section Towers

variable {C C' : Type*} [Category* C] [Category* C'] (V : C ⥤ C') [V.IsEquivalence]
  {F : ℕᵒᵖ ⥤ C} {F' : ℕᵒᵖ ⥤ C'} [HasLimit F] [HasLimit F'] (t : F ⋙ V ⟶ F')

/-- An equivalence of categories commutes with limits of towers. -/
@[expose] def towerLimitChange (ht : IsIso t) : V.obj (limit F) ≅ limit F' :=
  (isLimitOfPreserves V (limit.isLimit F)).conePointsIsoOfNatIso (limit.isLimit F') (asIso t)

/-- The comparison of limits of towers commutes with the projections. -/
theorem towerLimitChange_π (ht : IsIso t) (s : ℕᵒᵖ) :
    (towerLimitChange V t ht).hom ≫ limit.π F' s = V.map (limit.π F s) ≫ t.app s :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

end Towers

/-! ### The completed structure sheaf of a diagram -/

section Sheaves

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] (D : I ⥤ CommAlgCat.{u} A)
  (S : Type u) [CommRing S] [Algebra A S] (b : S)

/-- The sheaf of `S`-modules `S ⊗_A O_D`. -/
@[expose] def baseSheafOf : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) :=
  (extendScalarsSheaf.{0} (ChartSite.EtaleChart.topology D) A S (algebraMap A S)).obj
    (ChartSite.EtaleChart.structureSheaf D)

variable {D S} in
/-- Multiplication by `b ^ s` on a sheaf of `S`-modules. -/
@[expose] def powMulOf (s : ℕ) (F : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S)) :
    F ⟶ F :=
  (b ^ s) • 𝟙 F

/-- The sheaf `(S ⊗_A O_D) / b ^ s`. -/
@[expose] def quotientSheafOf (s : ℕ) :
    Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) :=
  cokernel (powMulOf b s (baseSheafOf D S))

/-- The quotient map `S ⊗_A O_D → (S ⊗_A O_D) / b ^ s`. -/
@[expose] def quotientProjectionOf (s : ℕ) : baseSheafOf D S ⟶ quotientSheafOf D S b s :=
  cokernel.π (powMulOf b s (baseSheafOf D S))

/-- Multiplication by `b ^ s` is zero on the quotient. -/
theorem powMulOf_quotientProjectionOf (s : ℕ) :
    powMulOf b s (baseSheafOf D S) ≫ quotientProjectionOf D S b s = 0 :=
  cokernel.condition _

/-- Multiplication by `b ^ (s + 1)` is zero on the quotient by `b ^ s`. -/
theorem powMulOf_succ_quotientProjectionOf (s : ℕ) :
    powMulOf b (s + 1) (baseSheafOf D S) ≫ quotientProjectionOf D S b s = 0 := by
  have h : powMulOf b (s + 1) (baseSheafOf D S) =
      powMulOf b 1 (baseSheafOf D S) ≫ powMulOf b s (baseSheafOf D S) := by
    simp only [powMulOf, pow_one, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    rw [pow_succ]
  rw [h, Category.assoc, powMulOf_quotientProjectionOf, comp_zero]

/-- The transition maps of the quotients. -/
@[expose] def quotientSheafMapOf (s : ℕ) :
    quotientSheafOf D S b (s + 1) ⟶ quotientSheafOf D S b s :=
  cokernel.desc _ (quotientProjectionOf D S b s) (powMulOf_succ_quotientProjectionOf D S b s)

/-- The transition maps commute with the quotient maps. -/
theorem quotientProjectionOf_map (s : ℕ) :
    quotientProjectionOf D S b (s + 1) ≫ quotientSheafMapOf D S b s =
      quotientProjectionOf D S b s :=
  cokernel.π_desc _ _ _

/-- The tower `s ↦ (S ⊗_A O_D) / b ^ s`. -/
@[expose] def quotientTowerOf : ℕᵒᵖ ⥤ Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) :=
  Functor.ofOpSequence (X := fun s => quotientSheafOf D S b s) (quotientSheafMapOf D S b)

/-- The transition maps of the tower. -/
theorem quotientTowerOf_map_succ (s : ℕ) :
    (quotientTowerOf D S b).map (homOfLE (s.le_add_right 1)).op = quotientSheafMapOf D S b s :=
  Functor.ofOpSequence_map_homOfLE_succ _ s

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, for a general diagram `D`. The completed structure
sheaf `Ô_D = lim_s (S ⊗_A O_D) / b ^ s`. -/
@[expose] def completedSheafOf : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) :=
  limit (quotientTowerOf D S b)

/-- The projections of the completed structure sheaf. -/
@[expose] def completedProjectionOf (s : ℕ) :
    completedSheafOf D S b ⟶ quotientSheafOf D S b s :=
  limit.π (quotientTowerOf D S b) ⟨s⟩

/-- The quotient maps as a cone on the tower. -/
@[expose] def completionConeOf : Cone (quotientTowerOf D S b) :=
  Cone.mk (baseSheafOf D S)
    (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (baseSheafOf D S))
      (G := quotientTowerOf D S b) (fun s => quotientProjectionOf D S b s) (fun s => by
        rw [Functor.const_obj_map, quotientTowerOf_map_succ]
        exact (Category.id_comp (quotientProjectionOf D S b s)).trans
          (quotientProjectionOf_map D S b s).symm))

/-- The `S`-linear completion map `S ⊗_A O_D → Ô_D`. -/
@[expose] def baseCompletionMapOf : baseSheafOf D S ⟶ completedSheafOf D S b :=
  limit.lift (quotientTowerOf D S b) (completionConeOf D S b)

/-- The projections of the completion map are the quotient maps. -/
theorem baseCompletionMapOf_projection (s : ℕ) :
    baseCompletionMapOf D S b ≫ completedProjectionOf D S b s = quotientProjectionOf D S b s :=
  limit.lift_π (completionConeOf D S b) (op s)

/-- Restriction of scalars of sheaves of `S`-modules to `A`. -/
@[expose] def scalarSheafOf : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) ⥤
    Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A) :=
  sheafCompose (ChartSite.EtaleChart.topology D) (ModuleCat.restrictScalars.{u} (algebraMap A S))

/-- Extension of scalars of sheaves is left adjoint to restriction of scalars. -/
@[expose] def scalarSheafAdj :
    extendScalarsSheaf.{0} (ChartSite.EtaleChart.topology D) A S (algebraMap A S) ⊣
      scalarSheafOf D S :=
  extendScalarsSheafAdj.{0} (ChartSite.EtaleChart.topology D) A S (algebraMap A S)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, for a general diagram `D`. The completion map
`O_D → Ô_D`, a map of sheaves of `A`-modules. -/
@[expose] def completionSheafMapOf :
    ChartSite.EtaleChart.structureSheaf D ⟶ (scalarSheafOf D S).obj (completedSheafOf D S b) :=
  (scalarSheafAdj D S).unit.app _ ≫ (scalarSheafOf D S).map (baseCompletionMapOf D S b)

end Sheaves

/-! ### The comparison -/

section Comparison

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] {D D' : I ⥤ CommAlgCat.{u} A}
  (S : Type u) [CommRing S] [Algebra A S] (b : S)

/-- Restriction of sheaves of `S`-modules along the change of charts. -/
@[expose] def scalarRestriction (e : D ≅ D') :
    Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S) ⥤
      Sheaf (ChartSite.EtaleChart.topology D') (ModuleCat.{u} S) :=
  sheafRestriction S (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')

/-- Restriction of sheaves of `S`-modules along the change of charts is an equivalence. -/
instance instIsEquivalenceScalarRestriction (e : D ≅ D') :
    (scalarRestriction S e).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := (sheafEquivalence e (ModuleCat.{u} S)).functor) (Iso.refl _)

/-- Restriction of sheaves of `S`-modules along the change of charts is additive. -/
instance instAdditiveScalarRestriction (e : D ≅ D') : (scalarRestriction S e).Additive :=
  instAdditiveSheafRestriction (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')

/-- Restriction of scalars commutes with the change of charts. -/
@[expose] def scalarSheafChange (e : D ≅ D') : scalarSheafOf D S ⋙ sheafRestriction A (chartsMap e)
      (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D') ≅
    scalarRestriction S e ⋙ scalarSheafOf D' S :=
  Iso.refl _

/-- The comparison `S ⊗_A (O_D restricted to the site of D') → (S ⊗_A O_D) restricted`. -/
@[expose] def baseComparison (e : D ≅ D') :
    (extendScalarsSheaf.{0} (ChartSite.EtaleChart.topology D') A S (algebraMap A S)).obj
      ((sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D')).obj (ChartSite.EtaleChart.structureSheaf D)) ⟶
      (scalarRestriction S e).obj (baseSheafOf D S) :=
  leftComparison (scalarSheafAdj D S) (scalarSheafAdj D' S) _ (scalarRestriction S e)
    (scalarSheafChange S e) (ChartSite.EtaleChart.structureSheaf D)

/-- The comparison of the sheaves `S ⊗_A O_D` is an isomorphism. -/
theorem baseComparison_isIso (e : D ≅ D') : IsIso (baseComparison S e) :=
  have := sheafRestriction_chartsMap_isEquivalence e
  leftComparison_isIso _ _ _ _ _ _

/-- The isomorphism of the sheaves `S ⊗_A O_D` and `S ⊗_A O_{D'}`. -/
@[expose] def baseSheafIso (e : D ≅ D') :
    (scalarRestriction S e).obj (baseSheafOf D S) ≅ baseSheafOf D' S :=
  haveI := baseComparison_isIso S e
  (asIso (baseComparison S e)).symm ≪≫ (extendScalarsSheaf.{0}
    (ChartSite.EtaleChart.topology D') A S (algebraMap A S)).mapIso (structureSheafIso e)

/-- The isomorphism of the sheaves `S ⊗_A O_D` commutes with the maps `O_D → S ⊗_A O_D`. -/
theorem unit_baseSheafIso (e : D ≅ D') :
    (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D')).map
          ((scalarSheafAdj D S).unit.app (ChartSite.EtaleChart.structureSheaf D)) ≫
        (scalarSheafOf D' S).map (baseSheafIso S e).hom =
      (structureSheafIso e).hom ≫
        (scalarSheafAdj D' S).unit.app (ChartSite.EtaleChart.structureSheaf D') := by
  have := baseComparison_isIso S e
  have h := unit_leftComparison (scalarSheafAdj D S) (scalarSheafAdj D' S) _
    (scalarRestriction S e) (scalarSheafChange S e) (ChartSite.EtaleChart.structureSheaf D)
  have h' := (scalarSheafAdj D' S).unit.naturality (structureSheafIso e).hom
  refine (congrArg (· ≫ (scalarSheafOf D' S).map (baseSheafIso S e).hom)
    (h.trans (Category.comp_id _)).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((scalarSheafOf D' S).map_comp _ _).symm).trans ?_)
  refine Eq.trans (congrArg (fun t => _ ≫ (scalarSheafOf D' S).map t) ?_) h'.symm
  exact IsIso.hom_inv_id_assoc (baseComparison S e) _

/-- Multiplication by `b ^ s` commutes with the isomorphism of the sheaves `S ⊗_A O_D`. -/
theorem powMulOf_baseSheafIso (e : D ≅ D') (s : ℕ) :
    (scalarRestriction S e).map (powMulOf b s (baseSheafOf D S)) ≫ (baseSheafIso S e).hom =
      (baseSheafIso S e).hom ≫ powMulOf b s (baseSheafOf D' S) := by
  have h : (scalarRestriction S e).map (powMulOf b s (baseSheafOf D S)) =
      (b ^ s) • 𝟙 ((scalarRestriction S e).obj (baseSheafOf D S)) := by rfl
  rw [h, Linear.smul_comp, Category.id_comp]
  exact ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (Category.comp_id _))).symm

/-- The isomorphism of the quotients by `b ^ s`. -/
@[expose] def quotientSheafIso (e : D ≅ D') (s : ℕ) :
    (scalarRestriction S e).obj (quotientSheafOf D S b s) ≅ quotientSheafOf D' S b s :=
  cokernelChange (scalarRestriction S e) _ _ (baseSheafIso S e) (powMulOf_baseSheafIso S b e s)

/-- The isomorphism of the quotients commutes with the quotient maps. -/
theorem quotientProjectionOf_iso (e : D ≅ D') (s : ℕ) :
    (scalarRestriction S e).map (quotientProjectionOf D S b s) ≫ (quotientSheafIso S b e s).hom =
      (baseSheafIso S e).hom ≫ quotientProjectionOf D' S b s :=
  π_cokernelChange (scalarRestriction S e) _ _ (baseSheafIso S e) (powMulOf_baseSheafIso S b e s)

/-- The isomorphism of the quotients commutes with the transition maps. -/
theorem quotientSheafMapOf_iso (e : D ≅ D') (s : ℕ) :
    (scalarRestriction S e).map (quotientSheafMapOf D S b s) ≫ (quotientSheafIso S b e s).hom =
      (quotientSheafIso S b e (s + 1)).hom ≫ quotientSheafMapOf D' S b s :=
  cokernelChange_natural (scalarRestriction S e) (baseSheafIso S e)
    (powMulOf_baseSheafIso S b e (s + 1)) (powMulOf_baseSheafIso S b e s) _ _
    (quotientProjectionOf_map D S b s) (quotientProjectionOf_map D' S b s)

/-- The map of the towers of quotients. -/
@[expose] def quotientTowerMap (e : D ≅ D') :
    quotientTowerOf D S b ⋙ scalarRestriction S e ⟶ quotientTowerOf D' S b :=
  NatTrans.ofOpSequence (fun s => (quotientSheafIso S b e s).hom) fun s => by
    rw [quotientTowerOf_map_succ]
    refine (congrArg (fun t => (scalarRestriction S e).map t ≫ (quotientSheafIso S b e s).hom)
      (quotientTowerOf_map_succ D S b s)).trans ?_
    exact quotientSheafMapOf_iso S b e s

/-- The map of the towers of quotients in each degree. -/
theorem quotientTowerMap_app (e : D ≅ D') (s : ℕ) :
    (quotientTowerMap S b e).app (op s) = (quotientSheafIso S b e s).hom := by rfl

/-- The map of the towers of quotients is an isomorphism. -/
theorem quotientTowerMap_isIso (e : D ≅ D') : IsIso (quotientTowerMap S b e) := by
  have (s : ℕᵒᵖ) : IsIso ((quotientTowerMap S b e).app s) :=
    (quotientSheafIso S b e s.unop).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the completed structure sheaf of
Lemma II.3.3.3.1, p. 179. The completed structure sheaves of isomorphic diagrams of rings
correspond to each other on the two sites. -/
@[expose] def completedSheafIso (e : D ≅ D') :
    (scalarRestriction S e).obj (completedSheafOf D S b) ≅ completedSheafOf D' S b :=
  towerLimitChange (scalarRestriction S e) (quotientTowerMap S b e) (quotientTowerMap_isIso S b e)

/-- The isomorphism of completed structure sheaves commutes with the projections. -/
theorem completedSheafIso_projection (e : D ≅ D') (s : ℕ) :
    (completedSheafIso S b e).hom ≫ completedProjectionOf D' S b s =
      (scalarRestriction S e).map (completedProjectionOf D S b s) ≫
        (quotientSheafIso S b e s).hom :=
  towerLimitChange_π (scalarRestriction S e) (quotientTowerMap S b e)
    (quotientTowerMap_isIso S b e) (op s)

/-- The isomorphism of completed structure sheaves commutes with the `S`-linear completion maps. -/
theorem baseCompletionMapOf_iso (e : D ≅ D') :
    (scalarRestriction S e).map (baseCompletionMapOf D S b) ≫ (completedSheafIso S b e).hom =
      (baseSheafIso S e).hom ≫ baseCompletionMapOf D' S b := by
  refine limit.hom_ext fun s => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (completedSheafIso_projection S b e s.unop)).trans ?_)
  refine ((scalarRestriction S e).map_comp_assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => (scalarRestriction S e).map t ≫ (quotientSheafIso S b e s.unop).hom)
    (baseCompletionMapOf_projection D S b s.unop)).trans ?_
  refine (quotientProjectionOf_iso S b e s.unop).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (baseCompletionMapOf_projection D' S b s.unop))).symm

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the completion map `O → Ô` of
Lemma II.3.3.3.1, p. 179. The isomorphisms of the structure sheaves and of the completed structure
sheaves commute with the completion maps. -/
theorem completionSheafMapOf_iso (e : D ≅ D') :
    (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D')).map (completionSheafMapOf D S b) ≫
        (scalarSheafOf D' S).map (completedSheafIso S b e).hom =
      (structureSheafIso e).hom ≫ completionSheafMapOf D' S b := by
  let P := sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')
  refine (congrArg (· ≫ _) (P.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (((scalarSheafOf D' S).map_comp _ _).symm.trans
    ((congrArg (scalarSheafOf D' S).map (baseCompletionMapOf_iso S b e)).trans
      ((scalarSheafOf D' S).map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (unit_baseSheafIso S e)).trans
    (Category.assoc _ _ _))

end Comparison

section Named

variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
  (k : ADIV.AllOrders.Choice)

/-- For the diagram of Chapter 2 the completed structure sheaf is `completedSheaf`. -/
theorem completedSheafOf_levelFunctor :
    completedSheafOf (levelFunctor f N k) (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N)) =
        ADIV.UncompletedSiteCompletion.completedSheaf f N k := by rfl

/-- For the diagram of Chapter 2 the completion map is `completionSheafMap`. -/
theorem completionSheafMapOf_levelFunctor :
    completionSheafMapOf (levelFunctor f N k) (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N)) =
        ADIV.UncompletedSiteCompletion.completionSheafMap f N k := by rfl

end Named

end Masullo.PartII.Chapter2.ChangeOfEnvelope
