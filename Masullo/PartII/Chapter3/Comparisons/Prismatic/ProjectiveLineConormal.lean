module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Fibre

/-!
# The reduced inverse Tate module of the projective line and the conormal line

Complete, Theorem II.3.8.1.2, pp. 206–207, and Proposition II.3.8.3.2, p. 210. Let `Â` be the completed
base, let `B` be its completion at `p`, let `C = B/J` and let `W` be a cofibre of the unit
`Â → C_A(ℙ¹)`. The base is crystalline.

* `reducedUnit_distinguished`: the extension of scalars to `C` of the triangle of the unit is a
  distinguished triangle `C → RΓ(Y, K) → C ⊗ᴸ W →`, where `K` is the Hodge–Tate complex on the Adams
  pullback `Y` of the projective line.
* `reducedUnit_zero`: the unit contributes zero to the second cohomology.
* `cofiberConormal`: the isomorphism `H²(C ⊗ᴸ W) ≅ (J/J²)^{-1}`. It is the only map which on
  `H²(RΓ(Y, K))` is the isomorphism `adamsLineConormal`, normalized by `dT/T`
  (`cofiberConormal_unique`, `cofiberConormal_logClass`).
* `cofiberConormal_natural`, `cofiberConormal_choice`: it does not depend on the cofibre or on the choice
  of fractions in the tower of envelopes.
* `inverseTateConormal`: for the inverse Tate object, `C ⊗ᴸ A{-1}` is the line `(J/J²)^{-1}` in degree
  zero.

These statements concern the completion at one prime `p`. Nothing is asserted about the powers `A{n}` or
about the compatibility with the twists of the absolute prismatic theory.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.UncompletedSiteCompletion
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.PrimeComparison.LineCohomology
open Masullo.ADIV.ProjectiveLineTate (inverseTate unitCofiber toUnitCofiber unitCofiberBoundary
  unitCofiber_distinguished exists_inverseTate_generator)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth extendRaiseShift

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "𝐏" => completedBP p (JointCompletion.normalization J)
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "Y" => adamsOver p (JointCompletion.normalization J)
  (projectiveLineMap (AdicCompletion (AllOrders.Prism.I G) A ⧸
    GlobalPrism.I (JointCompletion.prism J)))
local notation "M" => DerivedCategory.Plus.ι.obj (completedSiteCohomology ℙ N k)
local notation "T" => extendRaise (residueMap N p J)
local notation "H²" => reducedHomology (residueMap N p J) 2
local notation "H⁰" => reducedHomology (residueMap N p J) 0

section Triangle

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. A cofibre of the unit `Â → C_A(ℙ¹)`: an object with
maps which complete the unit to a distinguished triangle. -/
structure UnitCofibre where
  /-- The cofibre. -/
  obj : DerivedCategory (ModuleCat.{u} Â)
  /-- The map from `C_A(ℙ¹)` to the cofibre. -/
  map : M ⟶ obj
  /-- The boundary map. -/
  boundary : obj ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (ModuleCat.of Â Â))⟦(1 : ℤ)⟧
  distinguished : Triangle.mk (completedUnit ℙ N k) map boundary ∈
    distTriang (DerivedCategory (ModuleCat.{u} Â))

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. The cofibre which defines the inverse Tate object. -/
@[expose] def tateCofibre : UnitCofibre N k :=
  ⟨unitCofiber N k, toUnitCofiber N k, unitCofiberBoundary N k, unitCofiber_distinguished N k⟩

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The unit `C → RΓ(Y, K)` of the reduced Adams sections:
the extension of scalars of the unit `Â → C_A(ℙ¹)`. -/
def reducedLineUnit (hc : G.IsICrystalline) :
    (DerivedCategory.singleFunctor _ 0).obj (freeOne C) ⟶ adamsLineSections p J.normalization :=
  (scalarIso (residueMap N p J)).inv ≫ (T).map (completedUnit ℙ N k) ≫ (reducedSections N k p J hc).hom

/-- The unit of the reduced Adams sections is the reduction of the unit of `C_A(ℙ¹)`. -/
theorem reducedLineUnit_spec (hc : G.IsICrystalline) :
    (scalarIso (residueMap N p J)).hom ≫ reducedLineUnit N k p J hc =
      (T).map (completedUnit ℙ N k) ≫ (reducedSections N k p J hc).hom :=
  Iso.hom_inv_id_assoc _ _

variable {k}
variable (W : UnitCofibre N k)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The base change to `C = B/J` of the triangle of the
unit `Â → C_A(ℙ¹)`. -/
theorem reducedUnit_distinguished (hc : G.IsICrystalline) :
    Triangle.mk (reducedLineUnit N k p J hc) ((reducedSections N k p J hc).inv ≫ (T).map W.map)
      ((T).map W.boundary ≫ ((T).commShiftIso (1 : ℤ)).hom.app _ ≫
        (scalarIso (residueMap N p J)).hom⟦(1 : ℤ)⟧') ∈
        distTriang (DerivedCategory (ModuleCat.{u + 1} C)) := by
  have := extendRaise_triangulated (residueMap N p J)
  refine isomorphic_distinguished _ ((T).map_distinguished _ W.distinguished) _
    (Triangle.isoMk _ _ (scalarIso (residueMap N p J)).symm (reducedSections N k p J hc).symm
      (Iso.refl _) ?_ ?_ ?_)
  · change reducedLineUnit N k p J hc ≫ (reducedSections N k p J hc).inv =
      (scalarIso (residueMap N p J)).inv ≫ (T).map (completedUnit ℙ N k)
    rw [Iso.comp_inv_eq, Category.assoc]
    rfl
  · exact Category.comp_id _
  · change ((T).map W.boundary ≫ ((T).commShiftIso (1 : ℤ)).hom.app _ ≫
        (scalarIso (residueMap N p J)).hom⟦(1 : ℤ)⟧') ≫ (scalarIso (residueMap N p J)).inv⟦(1 : ℤ)⟧' =
      𝟙 _ ≫ (T).map W.boundary ≫ ((T).commShiftIso (1 : ℤ)).hom.app _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _).symm

variable (k) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduced unit contributes zero to the second
cohomology. -/
theorem reducedUnit_zero (hc : G.IsICrystalline) :
    (cohomologyAt C 2).map (reducedLineUnit N k p J hc) = 0 :=
  (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj (freeOne C)) 0 2
    (by norm_num)).eq_of_src _ _

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The map from the second cohomology of
`C ⊗ᴸ C_A(ℙ¹)` to that of `C ⊗ᴸ W` is an isomorphism, for every cofibre `W` of the unit. -/
def toCofiberIso : (H²).obj M ≅ (H²).obj W.obj :=
  @asIso _ _ _ _ ((H²).map W.map) (isIso_toCofiber (residueMap N p J) W.distinguished).2.2

theorem toCofiberIso_hom : (toCofiberIso N p J W).hom = (H²).map W.map := by rfl

end Triangle

section Cofiber

private theorem map_comp_apply {D S : Type*} [Category* D] [CommRing S] (F : D ⥤ ModuleCat.{u + 1} S)
    {X₁ X₂ X₃ : D} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (x : F.obj X₁) :
    (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]
  rfl

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The second cohomology of `C ⊗ᴸ C_A(ℙ¹)` is the dual of
the conormal line. -/
def reducedConormal (hc : G.IsICrystalline) :
    (H²).obj M ≃ₗ[C] Module.Dual C (conormal 𝐏) :=
  ((cohomologyAt C 2).mapIso (reducedSections N k p J hc)).toLinearEquiv.trans
    (adamsLineConormal p J.normalization)

theorem reducedConormal_apply (hc : G.IsICrystalline) (x : (H²).obj M) :
    reducedConormal N k p J hc x = adamsLineConormal p J.normalization
      (((cohomologyAt C 2).map (reducedSections N k p J hc).hom).hom x) := by rfl

variable {k}
variable (W : UnitCofibre N k)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. For every cofibre `W` of the unit `Â → C_A(ℙ¹)`, the
canonical isomorphism of `H²(C ⊗ᴸ W)` with the dual of the conormal line `J/J²`. -/
def cofiberConormal (hc : G.IsICrystalline) :
    (H²).obj W.obj ≃ₗ[C] Module.Dual C (conormal 𝐏) :=
  (toCofiberIso N p J W).symm.toLinearEquiv.trans (reducedConormal N k p J hc)

/-- On the image of `H²(C ⊗ᴸ C_A(ℙ¹))` the isomorphism is given by the reduced Adams sections. -/
theorem cofiberConormal_apply (hc : G.IsICrystalline) (x : (H²).obj M) :
    cofiberConormal N p J W hc (((H²).map W.map).hom x) = reducedConormal N k p J hc x :=
  congrArg (reducedConormal N k p J hc) ((toCofiberIso N p J W).toLinearEquiv.symm_apply_apply x)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The isomorphism is the only linear map which is
compatible with the reduced Adams sections. -/
theorem cofiberConormal_unique (hc : G.IsICrystalline)
    (e : (H²).obj W.obj →ₗ[C] Module.Dual C (conormal 𝐏))
    (he : ∀ x, e (((H²).map W.map).hom x) = reducedConormal N k p J hc x) :
    e = (cofiberConormal N p J W hc).toLinearMap := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (toCofiberIso N p J W).toLinearEquiv.surjective y
  exact (he x).trans (cofiberConormal_apply N p J W hc x).symm

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Independence of the cofibre: every map of cofibres
under `C_A(ℙ¹)` is compatible with the isomorphisms to the dual conormal line. -/
theorem cofiberConormal_natural (hc : G.IsICrystalline) {W : UnitCofibre N k} (W' : UnitCofibre N k)
    (g : W.obj ⟶ W'.obj) (hg : W.map ≫ g = W'.map) (y : (H²).obj W.obj) :
    cofiberConormal N p J W' hc (((H²).map g).hom y) = cofiberConormal N p J W hc y := by
  obtain ⟨x, rfl⟩ := (toCofiberIso N p J W).toLinearEquiv.surjective y
  have h : ((H²).map g).hom (((H²).map W.map).hom x) =
      ((H²).map W'.map).hom x := by
    rw [← hg, (H²).map_comp]
    rfl
  exact (congrArg _ h).trans ((cofiberConormal_apply N p J W' hc x).trans
    (cofiberConormal_apply N p J W hc x).symm)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. There is a map between any two cofibres of the unit
under `C_A(ℙ¹)`. All such maps are equal on `H²(C ⊗ᴸ W)`. -/
theorem exists_cofiber_map {W : UnitCofibre N k} (W' : UnitCofibre N k) :
    (∃ g : W.obj ⟶ W'.obj, W.map ≫ g = W'.map) ∧ ∀ g g' : W.obj ⟶ W'.obj,
      W.map ≫ g = W'.map → W.map ≫ g' = W'.map → (H²).map g = (H²).map g' := by
  refine ⟨?_, fun g g' h h' => ?_⟩
  · obtain ⟨g, hg, -⟩ := complete_distinguished_triangle_morphism _ _ W.distinguished
      W'.distinguished (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact ⟨g, hg.trans (Category.id_comp _)⟩
  · refine (cancel_epi (toCofiberIso N p J W).hom).mp ?_
    rw [toCofiberIso_hom, ← (H²).map_comp, ← (H²).map_comp, h, h']

/-- Paper: Complete, Theorem II.3.7.1.2, p. 202, and Proposition II.3.8.3.2, p. 210. Independence of the
fractions in the tower of envelopes: classes for the two choices whose images in `C ⊗ᴸ_B K_p(ℙ¹)` correspond
have the same value in the dual conormal line. -/
theorem cofiberConormal_choice (hc : G.IsICrystalline) {k' : AllOrders.Choice} (W' : UnitCofibre N k')
    (x : (H²).obj M)
    (x' : (H²).obj (DerivedCategory.Plus.ι.obj (completedSiteCohomology ℙ N k')))
    (h : ((cohomologyAt C 2).map (reductionHom ℙ N k p J ≫
      (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.map
        (chartTransition (markedCharts ℙ N k p J) (markedCharts ℙ N k' p J)).hom)).hom x =
          ((cohomologyAt C 2).map (reductionHom ℙ N k' p J)).hom x') :
    cofiberConormal N p J W hc (((H²).map W.map).hom x) =
      cofiberConormal N p J W' hc (((H²).map W'.map).hom x') := by
  refine (cofiberConormal_apply N p J W hc x).trans
    (Eq.trans ?_ (cofiberConormal_apply N p J W' hc x').symm)
  refine congrArg (adamsLineConormal p J.normalization) ?_
  have h₁ : (reducedSections N k p J hc).hom = (reductionHom ℙ N k p J ≫
      (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.map
        (chartTransition (markedCharts ℙ N k p J) (markedCharts ℙ N k' p J)).hom) ≫
          (fibreSections N k' p J).hom :=
    (reducedSections_hom N k p J hc).trans <|
      (congrArg (reductionHom ℙ N k p J ≫ ·) (fibreSections_choice N p J k k').symm).trans
      (Category.assoc _ _ _).symm
  have h₂ := congrArg ((cohomologyAt C 2).map (fibreSections N k' p J).hom).hom h
  have h₃ := (congrArg (fun f => ((cohomologyAt C 2).map f).hom x) h₁).trans
    (map_comp_apply (cohomologyAt C 2) _ _ x)
  have h₄ := (congrArg (fun f => ((cohomologyAt C 2).map f).hom x') (reducedSections_hom N k' p J hc)).trans
    (map_comp_apply (cohomologyAt C 2) _ _ x')
  exact h₃.trans (h₂.trans h₄.symm)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The normalization by `dT/T`. Every class `y` of
`H²(C ⊗ᴸ W)` comes from exactly one class `x` of `H²(C ⊗ᴸ C_A(ℙ¹))`, and the edge map of the Hodge–Tate
complex sends `x` to `[dT/T] ⊗ φ`, where `φ` is the value of `y` in the dual conormal line. The coordinate is
`T = X₁/X₀` and the sign of `[dT/T]` is that of `logClass`. -/
theorem cofiberConormal_logClass (hc : G.IsICrystalline) (y : (H²).obj W.obj) :
    letI := adamsAlgebra p J.normalization
    ∃! x : (H²).obj M, ((H²).map W.map).hom x = y ∧
      (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal 𝐏) (0 - (1 : ℕ))) 1).hom
        ((adamsLineEdge p J.normalization).hom
          (((cohomologyAt C 2).map (reducedSections N k p J hc).hom).hom x)) =
          logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[C]
            conormalDual p J.normalization (cofiberConormal N p J W hc y) := by
  let := adamsAlgebra p J.normalization
  obtain ⟨x, rfl⟩ := (toCofiberIso N p J W).toLinearEquiv.surjective y
  refine ⟨x, ⟨rfl, ?_⟩, fun x' h => (toCofiberIso N p J W).toLinearEquiv.injective h.1⟩
  have h₁ := adamsLineConormal_logClass p J.normalization (reducedConormal N k p J hc x)
  have h₂ : (adamsLineConormal p J.normalization).symm (reducedConormal N k p J hc x) =
      ((cohomologyAt C 2).map (reducedSections N k p J hc).hom).hom x :=
    (adamsLineConormal p J.normalization).symm_apply_apply _
  have h₃ := cofiberConormal_apply N p J W hc x
  rw [h₂] at h₁
  exact h₁.trans (congrArg (fun φ => logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[C]
    conormalDual p J.normalization φ) h₃.symm)

end Cofiber

section Tate

/-- The cohomology in degree zero of `C ⊗ᴸ W[2]` is the cohomology in degree two of `C ⊗ᴸ W`. -/
def shiftTwo (W : DerivedCategory (ModuleCat.{u} Â)) :
    (H⁰).obj (W⟦(2 : ℤ)⟧) ≅ (H²).obj W :=
  (cohomologyAt C 0).mapIso (((T).commShiftIso (2 : ℤ)).app W) ≪≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 0).shiftIso 2 0 2
      (by norm_num)).app ((T).obj W)

/-- Paper: Complete, Theorem II.3.8.1.2, pp. 206–207, and Proposition II.3.8.3.2, p. 210. The cohomology
in degree zero of `C ⊗ᴸ A{-1}` is the dual of the conormal line. -/
def inverseTateDual (hc : G.IsICrystalline) :
    (H⁰).obj (inverseTate N k) ≃ₗ[C] Module.Dual C (conormal 𝐏) :=
  (shiftTwo N p J (unitCofiber N k)).toLinearEquiv.trans
    (cofiberConormal N p J (tateCofibre N k) hc)

theorem inverseTateDual_apply (hc : G.IsICrystalline) (x : (H²).obj M) :
    inverseTateDual N k p J hc ((shiftTwo N p J (unitCofiber N k)).inv.hom
      (((H²).map (toUnitCofiber N k)).hom x)) = reducedConormal N k p J hc x :=
  (congrArg (cofiberConormal N p J (tateCofibre N k) hc)
    ((shiftTwo N p J (unitCofiber N k)).toLinearEquiv.apply_symm_apply _)).trans
      (cofiberConormal_apply N p J (tateCofibre N k) hc x)

/-- Paper: Complete, Theorem II.3.8.1.2, pp. 206–207. The object `C ⊗ᴸ A{-1}` is concentrated in degree
zero. -/
theorem inverseTate_reduction_concentrated (hc : G.IsICrystalline) :
    ((T).obj (inverseTate N k)).IsGE 0 ∧ ((T).obj (inverseTate N k)).IsLE 0 := by
  obtain ⟨-, e, -⟩ := exists_inverseTate_generator N k hc
  let i := (scalarIso (residueMap N p J)).symm ≪≫ (T).mapIso e
  exact ⟨DerivedCategory.TStructure.t.isGE_of_iso i 0, DerivedCategory.TStructure.t.isLE_of_iso i 0⟩

/-- The dual conormal line in the universe of the Hodge–Tate complexes. -/
@[expose] def dualLine : ModuleCat.{u + 1} C :=
  (ModuleCat.uliftFunctor.{u + 1, u} C).obj (ModuleCat.of C (Module.Dual C (conormal 𝐏)))

/-- The identification of the dual conormal line in the two universes. -/
@[expose] def dualLineEquiv : Module.Dual C (conormal 𝐏) ≃ₗ[C] dualLine N p J :=
  (ULift.moduleEquiv : ULift.{u + 1} (Module.Dual C (conormal 𝐏)) ≃ₗ[C] _).symm

/-- Paper: Complete, Theorem II.3.8.1.2, pp. 206–207, and Proposition II.3.8.3.2, p. 210. The canonical
isomorphism of `C ⊗ᴸ A{-1}` with the dual of the conormal line `J/J²` in degree zero. -/
def inverseTateConormal (hc : G.IsICrystalline) :
    (T).obj (inverseTate N k) ≅ (DerivedCategory.singleFunctor _ 0).obj (dualLine N p J) :=
  singleAt _ 0 (inverseTate_reduction_concentrated N k p J hc).1
      (inverseTate_reduction_concentrated N k p J hc).2 ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((inverseTateDual N k p J hc).trans (dualLineEquiv N p J)).toModuleIso

/-- The isomorphism `inverseTateConormal` is `inverseTateDual` on the cohomology in degree zero. -/
theorem inverseTateConormal_homology (hc : G.IsICrystalline) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 0).map (inverseTateConormal N k p J hc).hom ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app (dualLine N p J) =
      ModuleCat.ofHom ((inverseTateDual N k p J hc).trans (dualLineEquiv N p J)).toLinearMap := by
  have h := singleAt_homology ((T).obj (inverseTate N k)) 0
    (inverseTate_reduction_concentrated N k p J hc).1 (inverseTate_reduction_concentrated N k p J hc).2
  let i := ((inverseTateDual N k p J hc).trans (dualLineEquiv N p J)).toModuleIso
  have n := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u + 1} C) 0).hom.naturality
    i.hom
  refine (congrArg (· ≫ _) ((DerivedCategory.homologyFunctor
    (ModuleCat.{u + 1} C) 0).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ i.hom) h).trans (Category.id_comp _)

end Tate

end Masullo.ADIV.LineConormal
