module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Assembly
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Leg
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_LimitCone
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Localization
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Normalized
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Unique

/-!
# The limit of a cosimplicial discrete commutative algebra

Paper: Complete I.1.6.4.3, p. 46 and I.1.6.3.1, p. 43.
Let `F` be a cosimplicial commutative algebra over `R`, with no flatness condition. The underlying
diagram of the coherent algebras attached to `F` has a limit cone in the derived category of
modules. Its cone point is the complex of normalized cochains of `F`, and its leg at `⦋0⦌` is the
projection to `F.obj ⦋0⦌`. By creation of limits, the coherent algebras have a limit with this
underlying cone.
-/

public section
noncomputable section

open CategoryTheory TauCeti SSet SSet.HomotopyCategory Opposite Simplicial

namespace Masullo.Complete.EInfinity.DiscreteResolution

open CAlgEndpoint SectionLimit Holim HomologicalComplex
open Masullo.Foundations.ChartSite
open Masullo.ADII.Affine.DerivedPilot (marking)

attribute [local instance] uliftCategory

section Projection

variable {R : Type} [CommRing R] (F : SimplexCategory ⥤ CommAlgCat.{0} R)

/-- The projection from the normalized cochains of a cosimplicial algebra to the algebra at `⦋0⦌`,
placed in degree zero. -/
@[expose] def cochainProjection : (totalization R).obj F ⟶
    (inZero R).obj ((modules F).obj ⦋0⦌) :=
  algebraToLim F ≫ (System.ofFunctor (modules F ⋙ inZero R)).evalAt ⦋0⦌

/-- In degree zero the projection is the inclusion of the normalized cochains, which are all of
`F.obj ⦋0⦌`. In the other degrees the target is zero. -/
theorem cochainProjection_zero (x : cosimplicialNormSubmodule (modules F) 0) :
    ((cochainProjection F).f 0).hom (moduleCochain (modules F) 0 x) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((modules F).obj ⦋0⦌)).inv.hom x.val :=
  normalizedToLim_evalAt_zero (modules F) x

/-- The cone point is the complex of normalized cochains, extended by zero to all integers. -/
theorem totalization_obj_eq : (totalization R).obj F =
    ((ComplexShape.embeddingUpNat).extendFunctor (ModuleCat.{0} R)).obj
      ((normalization R).obj F) := rfl

end Projection

variable (R : CommRingCat.{0}) (F : SimplexCategory ⥤ CommAlgCat.{0} R)

/-- The coherent cosimplicial diagram of commutative algebras attached to a cosimplicial algebra. -/
@[expose] def cosimplicialDiagram :
    nerve (ULift.{1} SimplexCategory) ⟶ (TotalLoc.derivedAlgebras R).obj :=
  nerveMap (deltaIndex ⋙ F) ≫ toCAlg R

/-- The vertex `⦋0⦌` of the index category. -/
abbrev zeroVertex : (nerve (ULift.{1} SimplexCategory)) _⦋0⦌ :=
  nerveEquiv.symm (ULift.up.{1} (⦋0⦌ : SimplexCategory))

theorem target_leg {e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
      fiber (derivedArity R) (FinPointed.mk 1).vertex}
    (he : join.inr _ _ ≫ e = cosimplicialDiagram R F ≫ TotalLoc.underlying R) :
    (diagram (toCAlg R ≫ TotalLoc.underlying R)).obj (F.obj ⦋0⦌) = HomotopyCategory.mk
      (e.app (op ⦋0⦌) ((join.inr Δ[0] _).app (op ⦋0⦌) zeroVertex)) :=
  (diagram_obj_nerveMap (deltaIndex ⋙ F) (toCAlg R ≫ TotalLoc.underlying R)
    (ULift.up.{1} (⦋0⦌ : SimplexCategory))).symm.trans
      (congrArg (fun g : nerve (ULift.{1} SimplexCategory) ⟶
        fiber (derivedArity R) (FinPointed.mk 1).vertex ↦ HomotopyCategory.mk
            (g.app (op ⦋0⦌) zeroVertex)) he.symm)

private theorem cast_end {E : Type*} [Category* E] {a b b' c c' d d' : E} (h₁ : a = b)
    (h₂ : c = d) (h₃ : b = b') (h₄ : c' = c) (h₅ : b' = a) (h₆ : c' = d') (h₇ : d' = d)
    {t : b ⟶ c} {t' : b' ⟶ c'} {u : a ⟶ d'} (h : t = eqToHom h₃ ≫ t' ≫ eqToHom h₄)
    (h' : t' ≫ eqToHom h₆ = eqToHom h₅ ≫ u) :
    eqToHom h₁ ≫ t ≫ eqToHom h₂ = u ≫ eqToHom h₇ := by
  subst h₁ h₂ h₃ h₄ h₆
  simp_all

/-- A cone over the underlying diagram of `F` is a cochain cone when its cone point is equivalent to
the normalized cochains of `F`, so that its leg at `⦋0⦌` becomes the projection of the normalized
cochains to `F.obj ⦋0⦌`. -/
@[expose] def IsCochainCone (e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
    fiber (derivedArity R) (FinPointed.mk 1).vertex)
    (he : join.inr _ _ ≫ e = cosimplicialDiagram R F ≫ TotalLoc.underlying R) : Prop :=
  ∃ φ : HomotopyCategory.mk (e.app (op ⦋0⦌) (joinApex _)) ⟶
      (diagram (toSingleton R)).obj ((totalization R).obj F),
    IsIso φ ∧ homMk ((joinLeg zeroVertex).map e) =
      φ ≫ (diagram (toSingleton R)).map (cochainProjection F) ≫
        underlyingEquivalence R (F.obj ⦋0⦌) ≫ eqToHom (target_leg R F he)

/-- Paper: Complete I.1.6.4.3, p. 46. **The limit of the underlying diagram.** For every
cosimplicial commutative algebra, flat or not, the normalized cochains with their projections are
the limit of the underlying diagram in the derived category of modules. -/
theorem exists_isLimitCone_cochains :
    ∃ (e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
        fiber (derivedArity R) (FinPointed.mk 1).vertex)
      (he : join.inr _ _ ≫ e = cosimplicialDiagram R F ≫ TotalLoc.underlying R),
      IsLimitCone e ∧ IsCochainCone R F e he := by
  have := TotalLoc.quasicategory_singleton R
  let G : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ := modules F ⋙ inZero R
  have hl := (TotalLoc.endpoint R).2
  obtain ⟨h, hh, a, ha⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes R hl)
  obtain ⟨tη, hη⟩ := Alike.exists_comparison (alike_iff_exists.2 ⟨a, ha⟩)
  obtain ⟨tθ, hθ, hθ'⟩ := exists_underlying_comparison R
  obtain ⟨ψ, hj, hψ, hleg⟩ := Diagram.exists_leg_eq G (algebraToLim F) (quasiIso_algebraToLim F)
    ⦋0⦌ (cochainProjection F) rfl
  have hc := (isLimitCone_comp_iff_of_isCategoricalEquivalence hh _).2
    (Diagram.ofFunctor G).isLimitCone_cone
  obtain ⟨e, he, φ, hle, hφ, hφ'⟩ := exists_isLimitCone_leg hη (deltaIndex ⋙ G)
    (Diagram.inr_cone_ofFunctor G) hc (hθ.pre (nerveMap (deltaIndex ⋙ F)))
      (ULift.up.{1} (⦋0⦌ : SimplexCategory)) (cochainProjection F) ψ hψ hj hleg
  refine ⟨e, he, hle, φ, hφ, hφ'.trans ?_⟩
  refine congrArg (φ ≫ ·) (congrArg ((diagram (toSingleton R)).map (cochainProjection F) ≫ ·) ?_)
  exact cast_end _ _ _ _ _ rfl _ (Components.congr_vertex tθ (nerveMap_app_nerveEquiv_symm
    (deltaIndex ⋙ F) (ULift.up.{1} (⦋0⦌ : SimplexCategory))))
        ((Category.comp_id _).trans (hθ' (F.obj ⦋0⦌)))

/-- Every limit cone over the underlying diagram is a cochain cone. -/
theorem isCochainCone_of_isLimitCone {e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
      fiber (derivedArity R) (FinPointed.mk 1).vertex} (hl : IsLimitCone e)
    (he : join.inr _ _ ≫ e = cosimplicialDiagram R F ≫ TotalLoc.underlying R) :
    IsCochainCone R F e he := by
  have := TotalLoc.quasicategory_singleton R
  obtain ⟨d, hd, hld, ψ, hψ, hleg⟩ := exists_isLimitCone_cochains R F
  obtain ⟨φ, hφ, hφ'⟩ := exists_leg_comparison hl hld (he.trans hd.symm)
  refine ⟨φ ≫ ψ, inferInstance, (hφ' zeroVertex).trans ?_⟩
  rw [hleg]
  simp only [Category.assoc]
  refine congrArg (φ ≫ ψ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (underlyingEquivalence R (F.obj ⦋0⦌) ≫ ·) ?_)))
  exact eqToHom_trans _ _

/-- Every limit cone over the diagram of coherent algebras has an underlying limit cone. -/
theorem isLimitCone_underlying {c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
      (TotalLoc.derivedAlgebras R).obj} (hl : IsLimitCone c)
    (hc : join.inr _ _ ≫ c = cosimplicialDiagram R F) :
    IsLimitCone (c ≫ TotalLoc.underlying R) := by
  obtain ⟨e, he, hle, -⟩ := exists_isLimitCone_cochains R F
  obtain ⟨x, hx, -⟩ := (isLimitCone_iff_exists he).1 hle
  obtain ⟨d, hd, rfl⟩ := (isLimitCone_iff_exists hc).1 hl
  have h : (slice.objEquiv d).val ≫ TotalLoc.underlying R = (slice.objEquiv ((slice.map (𝟙 _)
      (TotalLoc.underlying R) (Category.id_comp _)).app _ d)).val := by
    rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  rw [h]
  exact (isLimitCone_objEquiv _).2 ((TotalLoc.isLimit_iff_underlying _ hx d).1 hd)

/-- Paper: Complete I.1.6.4.3, p. 46 and I.1.6.3.1, p. 43. **The limit of a cosimplicial discrete
commutative algebra.** For every cosimplicial commutative algebra, flat or not, the diagram of
coherent commutative algebras has a limit cone. Its underlying cone is a limit cone, the underlying
object of its cone point is the complex of normalized cochains, and its leg at `⦋0⦌` is the
projection to `F.obj ⦋0⦌`. -/
theorem exists_isLimitCone_cosimplicialDiagram :
    ∃ (c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras R).obj)
      (hc : join.inr _ _ ≫ c = cosimplicialDiagram R F),
      IsLimitCone c ∧ IsLimitCone (c ≫ TotalLoc.underlying R) ∧
        IsCochainCone R F (c ≫ TotalLoc.underlying R)
          (by rw [← Category.assoc, hc]) := by
  obtain ⟨e, he, hle, -⟩ := exists_isLimitCone_cochains R F
  obtain ⟨x, hx, -⟩ := (isLimitCone_iff_exists he).1 hle
  obtain ⟨d, hd, -⟩ := TotalLoc.exists_isLimit_of_underlying (cosimplicialDiagram R F) hx
  have hd' := (isLimitCone_objEquiv d).2 hd
  have hl := isLimitCone_underlying R F hd' (slice.objEquiv d).property
  exact ⟨_, (slice.objEquiv d).property, hd', hl,
    isCochainCone_of_isLimitCone R F hl _⟩

/-- Paper: Complete I.1.6.4.3, p. 46. The limit of a cosimplicial commutative algebra as a terminal
cone, whose underlying cone is terminal. -/
theorem exists_isLimit_cosimplicialDiagram :
    ∃ c : (slice (cosimplicialDiagram R F)) _⦋0⦌, slice.IsLimit _ c ∧
      slice.IsLimit (cosimplicialDiagram R F ≫ TotalLoc.underlying R)
        ((slice.map (𝟙 _) (TotalLoc.underlying R) (Category.id_comp _)).app _ c) := by
  obtain ⟨e, he, hle, -⟩ := exists_isLimitCone_cochains R F
  obtain ⟨x, hx, -⟩ := (isLimitCone_iff_exists he).1 hle
  exact TotalLoc.exists_isLimit_of_underlying (cosimplicialDiagram R F) hx

private theorem square_of_leg {E E' H : Type*} [Category* E] [Category* E'] [Category* H]
    {T : H ⥤ E} {L : E ⥤ E'} {Q : H ⥤ E'} (θ : T ⋙ L ≅ Q) {M N : H} (g : M ⟶ N) {a b b' : E}
    {l : a ⟶ b'} {φ : a ⟶ T.obj M} {u : T.obj N ⟶ b} (hφ : IsIso φ) (hu : IsIso u) (h : b = b')
    (hl : l = φ ≫ T.map g ≫ u ≫ eqToHom h) :
    L.map (l ≫ eqToHom h.symm) ≫ ((L.mapIso (asIso u)).symm ≪≫ θ.app N).hom =
      (L.mapIso (asIso φ) ≪≫ θ.app M).hom ≫ Q.map g := by
  subst h hl
  have hθ : L.map (T.map g) ≫ θ.hom.app N = θ.hom.app M ≫ Q.map g := θ.hom.naturality g
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, asIso_inv, Functor.mapIso_hom, asIso_hom, Iso.app_hom,
    Functor.map_inv, IsIso.hom_inv_id_assoc, hθ]

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The underlying object of the coherent algebra of an ordinary algebra, in the ordinary derived
category. -/
@[expose] def derivedValue (A : CommAlgCat.{0} R) :
    (singletonEquivalence R (TotalLoc.endpoint R).2).functor.obj
        ((diagram (toCAlg R ≫ TotalLoc.underlying R)).obj A) ≅
      DerivedCategory.Q.obj ((degreeZero R).obj ((underlying R).obj A)) :=
  have := isIso_underlyingEquivalence R A
  ((singletonEquivalence R (TotalLoc.endpoint R).2).functor.mapIso
    (asIso (underlyingEquivalence R A))).symm ≪≫
      (singletonIso R (TotalLoc.endpoint R).2).app _

/-- A cochain cone in the ordinary derived category: the cone point is the complex of normalized
cochains and the leg at `⦋0⦌` is the class of the projection. -/
theorem IsCochainCone.derived {e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶
      fiber (derivedArity R) (FinPointed.mk 1).vertex}
    {he : join.inr _ _ ≫ e = cosimplicialDiagram R F ≫ TotalLoc.underlying R}
    (h : IsCochainCone R F e he) :
    ∃ Φ : (singletonEquivalence R (TotalLoc.endpoint R).2).functor.obj
          (HomotopyCategory.mk (e.app (op ⦋0⦌) (joinApex _))) ≅
        DerivedCategory.Q.obj ((totalization R).obj F),
      (singletonEquivalence R (TotalLoc.endpoint R).2).functor.map
          (homMk ((joinLeg zeroVertex).map e) ≫ eqToHom (target_leg R F he).symm) ≫
        (derivedValue R (F.obj ⦋0⦌)).hom =
          Φ.hom ≫ DerivedCategory.Q.map (cochainProjection F) := by
  obtain ⟨φ, hφ, hleg⟩ := h
  exact ⟨(singletonEquivalence R (TotalLoc.endpoint R).2).functor.mapIso (asIso φ) ≪≫
    (singletonIso R (TotalLoc.endpoint R).2).app _,
    square_of_leg (singletonIso R (TotalLoc.endpoint R).2) (cochainProjection F) hφ
      (isIso_underlyingEquivalence R (F.obj ⦋0⦌)) (target_leg R F he) hleg⟩

end Derived

end Masullo.Complete.EInfinity.DiscreteResolution
