module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Scalars
public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteAffine
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaClose

/-!
# The reduced unit of the site splits over a point

Complete, Theorem II.3.8.1.2, p. 207 (proof). Let `f : X → Spec A₀` be smooth and let `U → X` be
affine étale with an `A₀`-algebra map `Γ(U, 𝒪) → A₀`. The unit `Â → C_A(X)` of the completed
cohomology of the actual site reduces to a map `A₀ → C_A(X) ⊗ᴸ A₀`. Evaluation at the given point
of `U`, in factorial order one, is a retraction of the reduced map
(`exists_reducedUnit_retraction`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ModuleCat
open Masullo.ADIV.StringCobar Masullo.PartII.Chapter2
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.UncompletedProper
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Abstract

private theorem plr_split {D₁ D₂ D₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
    {F₁ : D₁ ⥤ D₂} {V₁ : D₂ ⥤ D₁} {F₂ : D₂ ⥤ D₃} {V₂ : D₃ ⥤ D₂} (ad₁ : F₁ ⊣ V₁) (ad₂ : F₂ ⊣ V₂)
    {P₁ E : D₁} {P₂ C : D₂} {P₃ : D₃} (c₁ : P₁ ⟶ V₁.obj P₂) (h₁ : UniversalMap V₁ c₁)
    (c₂ : P₂ ⟶ V₂.obj P₃) (s : P₁ ⟶ E) (β : E ⟶ V₁.obj (V₂.obj P₃))
    (hβ : s ≫ β = c₁ ≫ V₁.map c₂) (x : P₂ ⟶ F₁.obj E) (hx : c₁ ≫ V₁.map x = s ≫ ad₁.unit.app E)
    (m : F₁.obj E ⟶ C) (hm : IsIso (F₂.map m)) (v : P₂ ⟶ C) (hv : x ≫ m = v)
    (e : F₂.obj P₂ ⟶ P₃) (he : ad₂.unit.app P₂ ≫ V₂.map e = c₂) :
    ∃ ρ : F₂.obj C ⟶ P₃, F₂.map v ≫ ρ = e := by
  obtain ⟨α, hα⟩ := (UniversalMap.unit ad₁ E).exists β
  obtain ⟨γ, hγ⟩ := (UniversalMap.unit ad₂ (F₁.obj E)).exists α
  have hxα : x ≫ α = c₂ := h₁.ext (by rw [V₁.map_comp, reassoc_of% hx, hα, hβ])
  refine ⟨inv (F₂.map m) ≫ γ, ?_⟩
  rw [← hv, F₂.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  refine (UniversalMap.unit ad₂ P₂).ext ?_
  have n := ad₂.unit.naturality x
  simp only [Functor.comp_map, Functor.id_map] at n
  rw [V₂.map_comp, ← reassoc_of% n, hγ, hxα, he]

private theorem plr_level {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁]
    [Category* D₂] (S₁ : C₁ ⥤ D₁) (S₂ : C₂ ⥤ D₂) (V : C₂ ⥤ C₁) (V' : D₂ ⥤ D₁)
    (i : V ⋙ S₁ ⟶ S₂ ⋙ V') {P : D₁} {M L : C₁} {M₂ L₂ : C₂} {T : D₂} (s : S₁.obj M ⟶ P)
    (p : P ⟶ S₁.obj L) (l : M ⟶ L) (hp : s ≫ p = S₁.map l) (g : L ⟶ V.obj L₂)
    (o : M ⟶ V.obj M₂) (o₂ : M₂ ⟶ L₂) (t : S₂.obj L₂ ⟶ T) (h : l ≫ g = o ≫ V.map o₂) :
    s ≫ p ≫ S₁.map g ≫ i.app L₂ ≫ V'.map t =
      (S₁.map o ≫ i.app M₂) ≫ V'.map (S₂.map o₂ ≫ t) := by
  have n := i.naturality o₂
  simp only [Functor.comp_map] at n
  rw [reassoc_of% hp, ← S₁.map_comp_assoc, h, S₁.map_comp, V'.map_comp, Category.assoc,
    Category.assoc, reassoc_of% n]

end Abstract

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}

local notation "Â" => AdicCompletion G.I A

/-- Paper: Complete, Theorem II.3.3.3.2, p. 180. The reduction `Â → A₀` of the completed base. -/
@[expose] def baseReduction (G : AllOrders.Prism A) : AdicCompletion G.I A →+* A ⧸ G.I :=
  (AdicCompletion.evalOneₐ G.I).toRingHom

/-- The reduction of the completed base extends the quotient map. -/
theorem baseReduction_algebraMap (a : A) :
    baseReduction G (algebraMap A Â a) = Ideal.Quotient.mk G.I a :=
  (AdicCompletion.evalOneₐ G.I).commutes a

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The special fibre of the completed
cohomology `C_A(X)` of the site: its derived reduction along `Â → A₀`. -/
@[expose] def specialFibre : DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  (derivedBaseChange (baseReduction G)).obj
    (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The reduction `A₀ → C_A(X) ⊗ᴸ A₀` of the
canonical unit `Â → C_A(X)` of the completed cohomology of the site. -/
@[expose] def reducedUnit : (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
    (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ specialFibre f N k :=
  (scalarIso (baseReduction G)).inv ≫
    (derivedBaseChange (baseReduction G)).map (completedUnit f N k)

variable [Smooth f]

/-- Paper: Complete, Theorem II.3.3.3.2, p. 180. The completion map is an isomorphism after
reduction to `A₀`. -/
theorem isIso_completionMap_reduction (hc : G.IsICrystalline) :
    IsIso ((derivedBaseChange (baseReduction G)).map (completionMap f N k)) := by
  obtain ⟨φ, hφ, -⟩ := site_etale_deRham_comparison f N k hc
  have h := IsIso.comp_isIso' ((totalDerivedExtensionScalarsComp.{u, 0} (algebraMap A Â)
    (baseReduction G)).app (DerivedCategory.Plus.ι.obj (siteCohomology f N k))).isIso_hom
    (facEtaleDeRhamIso f N k hc).isIso_hom
  exact (isIso_comp_right_iff _ φ.hom).mp (cast (congrArg IsIso hφ.symm) h)

/-- The evaluation of the factorial level one of a chart at a point of the chart. -/
private theorem plr_evaluation (C : Chart f) (r : C.U.left.unop →+* A ⧸ G.I)
    (hr : r.comp (chartScalars f C.U) = RingHom.id _) :
    ∃ s : C.Level N k 0 1 →+* A ⧸ G.I,
      ∀ a : A, s (algebraMap A (C.Level N k 0 1) a) = Ideal.Quotient.mk G.I a := by
  obtain ⟨e, he⟩ := level_one N k C 0
  refine ⟨r.comp e.toRingHom, fun a => ?_⟩
  have h := he (MvPolynomial.C a)
  have h' : C.evaluation 0 (MvPolynomial.C a) = chartScalars f C.U (Ideal.Quotient.mk G.I a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  exact (congrArg r (h.trans h')).trans (RingHom.congr_fun hr _)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). If an affine scheme `U` étale over `X` has
a point over `A₀`, the reduced unit `A₀ → C_A(X) ⊗ᴸ A₀` has a retraction. -/
theorem exists_reducedUnit_retraction (hc : G.IsICrystalline) (U : X.AffineEtale)
    (r : U.left.unop →+* A ⧸ G.I) (hr : r.comp (chartScalars f U) = RingHom.id _) :
    ∃ ρ : specialFibre f N k ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
      (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)), reducedUnit f N k ≫ ρ = 𝟙 _ := by
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  obtain ⟨s, hs⟩ := plr_evaluation f N k C r hr
  let i : Index f := ((C, SimplexCategory.mk 0), OrderDual.toDual 1)
  let v := baseReduction G
  let V₁ := restrictScalars.{u} (algebraMap A Â)
  let V₂ := restrictScalars.{u} v
  let g : (levelModules f N k).obj i ⟶ V₁.obj (V₂.obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))) :=
    ModuleCat.ofHom (Y := V₁.obj (V₂.obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))))
      { toFun := s
        map_add' := map_add s
        map_smul' := fun a x => by
          refine (congrArg s (Algebra.smul_def a x)).trans ((map_mul s _ _).trans ?_)
          exact congrArg (· * s x) ((hs a).trans (baseReduction_algebraMap a).symm) }
  let := v.toAlgebra
  have h := plr_level (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0)
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0) V₁ V₁.mapDerivedCategory
    (V₁.mapDerivedCategorySingleFunctor 0).inv (siteUnit f N k) (siteProjection f N k i) _
    (siteUnit_projection f N k i) g (baseOne A Â) (baseOne Â (A ⧸ G.I))
    ((V₂.mapDerivedCategorySingleFunctor 0).inv.app _)
    (ModuleCat.hom_ext (LinearMap.ext fun a => (hs a).trans (baseReduction_algebraMap a).symm))
  obtain ⟨ρ, hρ⟩ := plr_split
    (totalDerivedExtensionScalars.{u, u, 0} (algebraMap A Â)).adjunction
    (totalDerivedExtensionScalars.{u, u, 0} v).adjunction (baseClass A Â)
    (baseClass_universal (completedBase_flat N)) (scalarClass v) (siteUnit f N k) _ h
    (extendedUnit f N k) (extendedUnit_def f N k) (completionMap f N k)
    (isIso_completionMap_reduction f N k hc) (completedUnit f N k)
    (extendedUnit_completion_unconditional f N k) (scalarIso v).hom (scalarIso_class v)
  exact ⟨ρ, (Category.assoc _ _ _).trans ((congrArg ((scalarIso v).inv ≫ ·) hρ).trans
    (scalarIso v).inv_hom_id)⟩

end Masullo.ADIV.ProjectiveLineTate
