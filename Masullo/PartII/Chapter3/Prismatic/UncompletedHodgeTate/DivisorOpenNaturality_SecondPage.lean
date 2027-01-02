module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Pages

/-! # The second page of the Hodge–Tate spectral sequence as a functor of `X`

Complete, Part II, §II.3.1.3, p. 176. The entry `H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})` is a
contravariant functor of the smooth scheme `X` of finite type over `A₀`. A map `f : Y ⟶ X` acts by the
geometric pullback of differential forms along `f_D : Y_D ⟶ X_D`, and by the identity on the power of
the conormal line of `D`. This functor is the derived right Kan extension of the twisted forms on
smooth algebras.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.ADII.Hab.PrimePower (hodgeTateFormsResolutionSections IsFormsResolutionPullback)
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Tensor

variable (R : Type) [CommRing R]

private def tensor (D : ModuleCat.{0} R) : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⊗[R] D)
  map u := ModuleCat.ofHom (TensorProduct.map u.hom (LinearMap.id : D →ₗ[R] D))
  map_id _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

private def trivialize {D : ModuleCat.{0} R} (e : D ≃ₗ[R] R) (M : ModuleCat.{0} R) :
    M ≅ (tensor R D).obj M :=
  ((TensorProduct.congr (LinearEquiv.refl R M) e).trans (TensorProduct.rid R M)).toModuleIso.symm

private theorem trivialize_naturality {D : ModuleCat.{0} R} (e : D ≃ₗ[R] R)
    {M N : ModuleCat.{0} R} (u : M ⟶ N) :
    u ≫ (trivialize R e N).hom = (trivialize R e M).hom ≫ (tensor R D).map u :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end Tensor

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val))

local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "incl" => finiteTypeInclusion G
local notation "H" i:arg => DerivedCategory.homologyFunctor (ModuleCat (Coeff n M) : Type 1) (i : ℤ)
local notation "W" j:arg => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)

section Pull

variable {X Y Z : SmFT G}

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D : Y_D ⟶ X_D` of divisor fibres induced by a map
`f : Y ⟶ X` of smooth schemes of finite type. -/
@[expose] def divisorMap (f : Y ⟶ X) : divisorFibre n M Y ⟶ divisorFibre n M X :=
  fibreMap n M ((incl).map f)

/-- Paper: Complete §II.3.1.3, p. 176. The square of `f_D` and `f` is cartesian. -/
theorem divisorMap_isPullback (f : Y ⟶ X) : IsPullback (divisorMap n M f) (divisorProjection n M Y)
    (divisorProjection n M X) f.hom.left :=
  fibreMap_isPullback n M ((incl).map f)

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D` is a map over `D`. -/
theorem divisorMap_structure (f : Y ⟶ X) :
    divisorMap n M f ≫ divisorStructure n M X = divisorStructure n M Y :=
  fibreMap_str n M ((incl).map f)

/-- Paper: Complete §II.3.1.3, p. 176. The fibre of an identity is an identity. -/
theorem divisorMap_id : divisorMap n M (𝟙 X) = 𝟙 _ := fibreMap_id n M

/-- Paper: Complete §II.3.1.3, p. 176. Fibres respect composition. -/
theorem divisorMap_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    divisorMap n M (g ≫ f) = divisorMap n M g ≫ divisorMap n M f :=
  fibreMap_comp n M ((incl).map g) ((incl).map f)

/-- Paper: Complete §II.3.1.3, p. 176. The geometric pullback of `j`-forms along `f_D`, on the
complexes of global sections of the chosen resolutions. -/
@[expose] def divisorSections (f : Y ⟶ X) (j : ℕ) : hodgeTateFormsResolutionSections (divisorStructure n M X) j ⟶
    hodgeTateFormsResolutionSections (divisorStructure n M Y) j :=
  formsSections (divisorMap n M f) _ _ (divisorMap_structure n M f) j

/-- Paper: Complete §II.3.1.3, p. 176. Geometric pullback `f_D^*` on the cohomology of forms. -/
@[expose] def cohomologyPull (f : Y ⟶ X) (i j : ℕ) :
    (H i).obj (DerivedCategory.Q.obj
        (hodgeTateFormsResolutionSections (divisorStructure n M X) j)) ⟶
      (H i).obj (DerivedCategory.Q.obj
        (hodgeTateFormsResolutionSections (divisorStructure n M Y) j)) :=
  (H i).map (DerivedCategory.Q.map (divisorSections n M f j))

private def compareIso (i j : ℕ) (X : SmFT G) :
    (H i).obj (DerivedCategory.Q.obj
      (hodgeTateFormsResolutionSections (divisorStructure n M X) j)) ≅
      ((hypercohomology (incl) C i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (W j))).obj (op X) :=
  (exists_formsIso n M j i).choose X

private theorem compareIso_naturality (f : Y ⟶ X) (i j : ℕ) :
    cohomologyPull n M f i j ≫ (compareIso n M i j Y).hom = (compareIso n M i j X).hom ≫
      ((hypercohomology (incl) C i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (W j))).map f.op :=
  (exists_formsIso n M j i).choose_spec f

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of cohomology along the identity. -/
theorem cohomologyPull_id (i j : ℕ) : cohomologyPull n M (𝟙 X) i j = 𝟙 _ := by
  rw [← cancel_mono (compareIso n M i j X).hom, compareIso_naturality]
  refine (congrArg (fun z => (compareIso n M i j X).hom ≫ z)
    (((hypercohomology (incl) C i).obj _).map_id (op X))).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of cohomology along a composite. -/
theorem cohomologyPull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (i j : ℕ) :
    cohomologyPull n M (g ≫ f) i j = cohomologyPull n M f i j ≫ cohomologyPull n M g i j := by
  rw [← cancel_mono (compareIso n M i j Z).hom, compareIso_naturality, Category.assoc,
    compareIso_naturality, ← Category.assoc, compareIso_naturality, Category.assoc]
  exact congrArg (fun z => (compareIso n M i j X).hom ≫ z)
    (((hypercohomology (incl) C i).obj _).map_comp f.op g.op)

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The pullback along `f : Y ⟶ X` on the second page:
the geometric pullback of forms along `f_D`, and the identity of `L^{⊗(−j)}`. -/
def formsPull (f : Y ⟶ X) (i j : ℕ) : spectralTerm n M X i j ⟶ spectralTerm n M Y i j :=
  (tensor C (twist n M j)).map (cohomologyPull n M f i j)

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. In every cohomological degree the pullback on the
second page comes from one lift to the chosen resolutions of the geometric pullback of differential
forms along `f_D`. -/
theorem formsPull_spec (f : Y ⟶ X) (j : ℕ) :
    ∃ (w : divisorMap n M f ≫ divisorStructure n M X = divisorStructure n M Y ≫ 𝟙 _)
      (v : hodgeTateFormsResolutionSections (divisorStructure n M X) j ⟶
        hodgeTateFormsResolutionSections (divisorStructure n M Y) j),
      IsFormsResolutionPullback (divisorMap n M f) _ _ w j v ∧
      ∀ i : ℕ, formsPull n M f i j = ModuleCat.ofHom (TensorProduct.map
        ((H i).map (DerivedCategory.Q.map v)).hom
        (LinearMap.id : twist n M j →ₗ[C] twist n M j)) :=
  ⟨_, divisorSections n M f j, formsSections_spec _ _ _ (divisorMap_structure n M f) j,
    fun _ => rfl⟩

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The identity acts trivially on the second page. -/
theorem formsPull_id (i j : ℕ) : formsPull n M (𝟙 X) i j = 𝟙 _ :=
  (congrArg (tensor C (twist n M j)).map (cohomologyPull_id n M i j)).trans
    ((tensor C (twist n M j)).map_id _)

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. Pullback on the second page reverses
composition. -/
theorem formsPull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (i j : ℕ) :
    formsPull n M (g ≫ f) i j = formsPull n M f i j ≫ formsPull n M g i j :=
  (congrArg (tensor C (twist n M j)).map (cohomologyPull_comp n M g f i j)).trans
    ((tensor C (twist n M j)).map_comp _ _)

end Pull

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The second page
`X ↦ H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})` with the geometric pullbacks. -/
@[expose] def formsDiagram (i j : ℕ) : (SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M) where
  obj X := spectralTerm n M X.unop i j
  map f := formsPull n M f.unop i j
  map_id _ := formsPull_id n M i j
  map_comp f g := formsPull_comp n M g.unop f.unop i j

section Twist

variable (N : AllOrders.Normalized G)

/-- Paper: Complete §II.3.1.3, p. 176. Trivialize the twist with the tensor power of the
dual basis of the conormal line. -/
@[expose] def twistEquiv (j : ℕ) : twist n M j ≃ₗ[C] C :=
  match j with
  | 0 => LinearEquiv.refl C C
  | j + 1 =>
    let b := (exists_conormalBasis n M N).choose
    let c : Module.Basis (Fin (j + 1) → Unit) C (twist n M (j+1)) :=
      Basis.piTensorProduct (fun _ : Fin (j + 1) => b.dualBasis)
    c.repr ≪≫ₗ Finsupp.uniqueLinearEquiv C C (default : Fin (j+1) → Unit)

/-- Paper: Complete Equation (II.3.1.3.4), p. 176. A generator of the conormal line identifies the
twisted forms on smooth algebras with the forms. -/
@[expose] def twistedFormsIso (j : ℕ) : twistedForms n M j ≅ formRow n M j :=
  Functor.isoWhiskerLeft (formRow n M j)
    ((MonoidalCategory.tensoringRight V).mapIso (twistEquiv n M N j).toModuleIso ≪≫
      MonoidalCategory.rightUnitorNatIso V) ≪≫ Functor.rightUnitor _

/-- Paper: Complete §II.3.1.3, p. 176. The second page with the geometric pullbacks is the étale
cohomology of the sheaf of `T ↦ Ω^j_{T_D/D}` on all smooth schemes. -/
def formsDiagramIso (i j : ℕ) : (hypercohomology (incl) C i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (W j)) ≅ formsDiagram n M i j :=
  NatIso.ofComponents
    (fun X => (compareIso n M i j X.unop).symm ≪≫ trivialize C (twistEquiv n M N j) _)
    (fun {X Y} f => by
      have h₁ := compareIso_naturality n M f.unop i j
      have h₂ := trivialize_naturality C (twistEquiv n M N j) (cohomologyPull n M f.unop i j)
      have h₃ : ((hypercohomology (incl) C i).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (W j))).map f ≫
          (compareIso n M i j Y.unop).inv =
          (compareIso n M i j X.unop).inv ≫ cohomologyPull n M f.unop i j := by
        rw [Iso.eq_inv_comp, ← Category.assoc]
        refine (congrArg (fun z => z ≫ _) h₁.symm).trans ?_
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h₃).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (fun z => (compareIso n M i j X.unop).inv ≫ z) h₂)

/-- Paper: Complete Equation (II.3.1.3.4), p. 176. The component at a scheme is the
comparison for untwisted forms tensored with the chosen generator of the twist. -/
theorem formsDiagramIso_hom_app (i j : ℕ) (X : SmFT G)
    (x : ((hypercohomology (incl) C i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (W j))).obj (op X)) :
    (formsDiagramIso n M N i j).hom.app (op X) x =
      ((exists_formsIso n M j i).choose X).inv x ⊗ₜ[C] (twistEquiv n M N j).symm 1 := by
  rfl

/-- Paper: Complete §II.3.1.3, p. 176. The forms on smooth algebras have no higher étale
cohomology. -/
theorem formRow_acyclic (j : ℕ) : IsAffineAcyclic C (formRow n M j) :=
  ⟨formUnit_isIso n M j, fun T => formUnit_acyclic n M T j⟩

include N in
/-- Paper: Complete §II.3.1.3, p. 176. The twisted forms on smooth algebras have no higher étale
cohomology. -/
theorem twistedForms_acyclic (j : ℕ) : IsAffineAcyclic (k := A ⧸ G.I) C (twistedForms n M j) :=
  (formRow_acyclic n M j).of_iso C (twistedFormsIso n M N j).symm

end Twist

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
