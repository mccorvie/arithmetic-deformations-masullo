module

public import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion

/-!
# The primewise prismatic comparison on the uncompleted site

Paper: Complete Theorem II.3.7.1.2, p. 202 (Primewise prismatic comparison), clause c1.

The printed objects are those of (II.3.7.1.1)–(II.3.7.1.4), p. 200:

* `B = LΛ_(p,I) A` with `J = J_p B` is the completed base, formalized as the prism of a joint
  completion `J : JointCompletion N` of the normalized all-orders prism `(G, N)`; its ring is
  `CompletedBase J.prism p`.
* `X_p^(1) = (X ×_{A₀, σ_p} Spec C)^∧_p` and its prismatic cohomology `RΓ_Δ(X_p^(1)/B)` are
  `prismaticSections (J.structureMap f) J.normalization p` evaluated at `X` itself
  (`wholeSpace X`): the derived limit over the test prisms of the Adams pullback.
* `K_p(X) = LΛ_(p) C_A(X)`, the form the printed theorem uses ("On the global prismatic site we
  take `K_p(X) = LΛ_(p) C_A(X)`"), where `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` is the cohomology of the
  `I`-completed structure sheaf of the uncompleted site, that is `completedSiteCohomology`.

The comparison `α_X` is pinned by the unit classes of the two sides: the unit `B → RΓ_Δ` of
`prismaticUnit` and the unit class `Â[0] → K_p(X)` of `KpUnit`, which is the section `1` of the
completed structure sheaf `𝒪̂_P` followed by the unit of the completion at `p`.

The proof of `primewise_comparison_exists` is in
`Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.Comparison`. It uses the multiplicative
comparison of `PrimewiseComparisonStructure`, which depends on the definitions here.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w

/-! ### Unit classes of the cohomology of a sheaf of modules

The constructions of this section are stated for an arbitrary sheaf of modules on an arbitrary
essentially small site, and for an arbitrary diagram of algebras in the case of the structure
sheaf of the site of étale charts: the values of the sheaves of `𝒫_fac(X/A)` are prohibitively
slow to elaborate when the diagram is the concrete one. -/

section GenericUnit

open Masullo.Foundations.ChartSite

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C)
variable (F : Sheaf J (ModuleCat.{u} S))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). An `R`-linear family of sections of a
sheaf `F₀` of `R`-modules, pushed along a map `θ : F₀ ⟶ F` into a sheaf of `S`-modules read over
`R`. -/
@[expose] def restrictedFamily (F₀ : Sheaf J (ModuleCat.{u} R))
    (θ : F₀ ⟶ (sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F)
    (u : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y) (Y : Cᵒᵖ) :
    ModuleCat.of R R ⟶
      ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y :=
  u Y ≫ θ.hom.app Y

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The pushed family is compatible with
restriction. -/
theorem restrictedFamily_naturality (F₀ : Sheaf J (ModuleCat.{u} R))
    (θ : F₀ ⟶ (sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F)
    (u : ∀ Y, ModuleCat.of R R ⟶ F₀.obj.obj Y)
    (hu : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), u Y ≫ F₀.obj.map g = u Y')
    {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') :
    restrictedFamily φ J F F₀ θ u Y ≫
        ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.map g =
      restrictedFamily φ J F F₀ θ u Y' :=
  (Category.assoc _ _ _).trans
    ((congrArg (u Y ≫ ·) (θ.hom.naturality g).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.hom.app Y') (hu g))))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The section of a sheaf of `S`-modules
given by the image of `1` under an `R`-linear map from `R`. -/
@[expose] def unitSection (v : ∀ Y, ModuleCat.of R R ⟶
      ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y)
    (Y : Cᵒᵖ) : (F.obj.obj Y : Type u) := (v Y).hom (1 : R)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). A compatible `R`-linear family has
compatible unit sections. -/
theorem unitSection_naturality (v : ∀ Y, ModuleCat.of R R ⟶
      ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y)
    (hv : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'),
      v Y ≫ ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.map g = v Y')
    {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') :
    (F.obj.map g).hom (unitSection φ J F v Y) = unitSection φ J F v Y' :=
  congrArg (fun t : ModuleCat.of R R ⟶
    ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y' => t.hom (1 : R)) (hv g)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The `S`-linear map `S → F(Y)` determined
by the unit section of an `R`-linear family. -/
@[expose] def spanFamily (v : ∀ Y, ModuleCat.of R R ⟶
      ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y)
    (Y : Cᵒᵖ) : ModuleCat.of S S ⟶ F.obj.obj Y :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton S (F.obj.obj Y) (unitSection φ J F v Y))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The `S`-linear unit family is compatible
with restriction. -/
theorem spanFamily_naturality (v : ∀ Y, ModuleCat.of R R ⟶
      ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.obj Y)
    (hv : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'),
      v Y ≫ ((sheafCompose J (ModuleCat.restrictScalars.{u} φ)).obj F).obj.map g = v Y')
    {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') :
    spanFamily φ J F v Y ≫ F.obj.map g = spanFamily φ J F v Y' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  show (F.obj.map g).hom (s • unitSection φ J F v Y) = s • unitSection φ J F v Y'
  rw [map_smul, unitSection_naturality φ J F v hv g]

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). A compatible family of sections of `F` is
a global section of `F`. -/
@[expose] def sheafUnitSections (x : ∀ Y, ModuleCat.of S S ⟶ F.obj.obj Y)
    (hx : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), x Y ≫ F.obj.map g = x Y') :
    ModuleCat.of S S ⟶ (globalSections S J).obj F :=
  limit.lift _
    { pt := ModuleCat.of S S
      π :=
        { app := x
          naturality := fun _ _ g => by simpa using (hx g).symm } }

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit `S[0] → Γ(J, F)[0]` of bounded
below complexes. -/
@[expose] def sheafUnitComplex (x : ∀ Y, ModuleCat.of S S ⟶ F.obj.obj Y)
    (hx : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), x Y ≫ F.obj.map g = x Y') :
    inDegreeZero (ModuleCat.of S S) ⟶
      (globalSections S J).mapCochainComplexPlus.obj (inDegreeZero F) :=
  ObjectProperty.homMk
    ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).map (sheafUnitSections J F x hx) ≫
      (HomologicalComplex.singleMapHomologicalComplex (globalSections S J)
        (ComplexShape.up ℤ) 0).inv.app F)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class `S[0] → RΓ(J, F)` in the
bounded below derived category, determined by a compatible family of sections of `F`. -/
@[expose] def sheafUnitClass (x : ∀ Y, ModuleCat.of S S ⟶ F.obj.obj Y)
    (hx : ∀ {Y Y' : Cᵒᵖ} (g : Y ⟶ Y'), x Y ≫ F.obj.map g = x Y') :
    DerivedCategory.Plus.Q.obj (inDegreeZero (ModuleCat.of S S)) ⟶
      (derivedGlobalSections S J).obj (DerivedCategory.Plus.Q.obj (inDegreeZero F)) :=
  DerivedCategory.Plus.Q.map (sheafUnitComplex J F x hx) ≫
    ((globalSections S J).rightDerivedFunctorPlusUnit).app (inDegreeZero F)

end GenericUnit

section StructureUnit

open Masullo.Foundations.ChartSite

variable {A : Type u} [CommRing A] {I : Type w} [Category.{u} I] (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The structure map `A → Γ(W, 𝒪_W)` of an
object of the site of étale charts of a diagram `D`, as a map of `A`-modules. -/
@[expose] def chartUnitFamily (Y : (EtaleChart D)ᵒᵖ) :
    ModuleCat.of A A ⟶ (EtaleChart.structureSheaf D).obj.obj Y :=
  ModuleCat.ofHom (Y := (EtaleChart.structureSheaf D).obj.obj Y)
    { toFun := fun a => EtaleChart.scalars D Y.unop a
      map_add' := fun a b => map_add (EtaleChart.scalars D Y.unop) a b
      map_smul' := fun a b => map_mul (EtaleChart.scalars D Y.unop) a b }

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The structure maps from `A` are compatible
with restriction. -/
theorem chartUnitFamily_naturality {Y Y' : (EtaleChart D)ᵒᵖ} (g : Y ⟶ Y') :
    chartUnitFamily D Y ≫ (EtaleChart.structureSheaf D).obj.map g = chartUnitFamily D Y' :=
  ModuleCat.hom_ext (LinearMap.ext fun a =>
    RingHom.congr_fun ((EtaleChart.scalarAction D).map g) a)

end StructureUnit

/-! ### The printed objects of Theorem II.3.7.1.2 -/

section Main

open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.UncompletedSiteCompletion PrimeComparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class
`Â[0] → C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` of the cohomology of the completed structure sheaf. The
family of unit sections `1 ∈ 𝒪̂_P(W)` is the structure map `A → Γ(W, 𝒪_W)` of `chartUnitFamily`
followed by the completion map `𝒪_fac → 𝒪̂_P` of `completionSheafMap` (`restrictedFamily`), read
`Â`-linearly through the section it sends `1` to (`spanFamily`); the class is the corresponding
global section in degree zero.

The family and its compatibility with restriction are not named separately: naming the type of the
values of `𝒪̂_P` on the concrete site makes the elaboration of this module intractable. -/
@[expose] def completedUnitClass :
    DerivedCategory.Plus.Q.obj (inDegreeZero
        (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A))) ⟶
      completedSiteCohomology f N k :=
  sheafUnitClass (EtaleChart.topology f N k) (completedSheaf f N k)
    (spanFamily (algebraMap A (AdicCompletion G.I A)) (EtaleChart.topology f N k)
      (completedSheaf f N k)
      (restrictedFamily (algebraMap A (AdicCompletion G.I A)) (EtaleChart.topology f N k)
        (completedSheaf f N k) (EtaleChart.structureSheaf f N k) (completionSheafMap f N k)
        (chartUnitFamily (levelFunctor f N k))))
    (spanFamily_naturality (algebraMap A (AdicCompletion G.I A)) (EtaleChart.topology f N k)
      (completedSheaf f N k) _
      (restrictedFamily_naturality (algebraMap A (AdicCompletion G.I A))
        (EtaleChart.topology f N k) (completedSheaf f N k) (EtaleChart.structureSheaf f N k)
        (completionSheafMap f N k) (chartUnitFamily (levelFunctor f N k))
        (chartUnitFamily_naturality (levelFunctor f N k))))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.4). The cohomology
`K_p(X) = LΛ_(p) C_A(X)`: the derived `p`-completion over `Â` of
`C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)`. Only the completion at `p` occurs, since `C_A(X)` already uses
the structure sheaf completed along `I`. -/
@[expose] def Kp : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A)) :=
  (completionFunctor (Ideal.span {(p.val : AdicCompletion G.I A)})
      (Submodule.fg_span_singleton _)).obj
    (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (helper). The definition of `Kp`. -/
theorem Kp_def : Kp f N k p =
    (completionFunctor (Ideal.span {(p.val : AdicCompletion G.I A)})
        (Submodule.fg_span_singleton _)).obj
      (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class `Â[0] → K_p(X)`: the unit
class of `C_A(X)` followed by the unit of the derived completion at `p`. -/
@[expose] def KpUnit :
    (DerivedCategory.singleFunctor (ModuleCat.{u} (AdicCompletion G.I A)) 0).obj
        (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A)) ⟶ Kp f N k p :=
  (DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} (AdicCompletion G.I A)) 0).inv.app
      (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A)) ≫
    DerivedCategory.Plus.ι.map
      ((qSingleIso (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A))).inv ≫
        completedUnitClass f N k) ≫
    (completionUnit (Ideal.span {(p.val : AdicCompletion G.I A)})
        (Submodule.fg_span_singleton _)).app
      (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (helper). The definition of `KpUnit`. -/
theorem KpUnit_def : KpUnit f N k p =
    (DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} (AdicCompletion G.I A)) 0).inv.app
        (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A)) ≫
      DerivedCategory.Plus.ι.map
        ((qSingleIso (ModuleCat.of (AdicCompletion G.I A) (AdicCompletion G.I A))).inv ≫
          completedUnitClass f N k) ≫
      (completionUnit (Ideal.span {(p.val : AdicCompletion G.I A)})
          (Submodule.fg_span_singleton _)).app
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) := by
  rfl

/-! ### The comparison -/

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.1) (identification of the base).
The ring `B` of the comparison below is the printed `B = LΛ_(p,I) A = A_p`: the `(p,I)`-adic
completion of `A`, compatibly with the maps from `A`, and under this identification the
`p`-derivation of the completed base restricts on `A` to the canonical `p`-derivation of the
λ-structure of `A`, so that `σ_p` of (II.3.7.1.2) is the printed one. Recorded here from
`jointCompletion_base`. -/
theorem comparison_base_eq (J : JointCompletion N) :
    ∃ e : CompletedBase J.prism p ≃+* AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A,
      (∀ a : A, e (algebraMap (AdicCompletion G.I A) (CompletedBase J.prism p)
          (algebraMap A (AdicCompletion G.I A) a)) =
        algebraMap A (AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A) a) ∧
      ∀ a : A, e ((completedBaseEquiv J.prism p).symm
          ((J.prism.completedDeltaRing p (J.normalization.bounded p)).delta
            (completedBaseEquiv J.prism p
              (algebraMap (AdicCompletion G.I A) (CompletedBase J.prism p)
                (algebraMap A (AdicCompletion G.I A) a))))) =
        algebraMap A (AdicCompletion (Ideal.span {(p.val : A)} ⊔ G.I) A)
          (canonicalDelta G.lambda p a) :=
  jointCompletion_base J p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (non-vacuity). The hypotheses of clause c1 hold
jointly over the integral prism of all orders (`I = 0`, `Â = ℤ`): the base is a normalized
all-orders prism, the identity of `Spec ℤ` is smooth, the normalized base has a joint completion,
and the two printed objects of the comparison are constructed, the unit class of `K_p(X)` being
one of the maps asserted to exist. -/
theorem primewise_comparison_witness :
    ∃ (G : AllOrders.Prism ℤ) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
      (f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I))),
      Smooth f ∧ Nonempty (JointCompletion N) ∧
        Nonempty ((DerivedCategory.singleFunctor (ModuleCat.{0} (AdicCompletion G.I ℤ)) 0).obj
            (ModuleCat.of (AdicCompletion G.I ℤ) (AdicCompletion G.I ℤ)) ⟶ Kp f N k p) :=
  ⟨AllOrders.intPrism, AllOrders.intNormalized, .all, 𝟙 _, inferInstance,
    exists_jointCompletion _, ⟨KpUnit _ _ _ p⟩⟩

end Main

end Masullo.ADIV.PrimewiseComparisonUncompleted
