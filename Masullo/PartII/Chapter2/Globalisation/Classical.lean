module

public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
public import Masullo.PartII.Chapter3.Crystals.ResiduePDBase
public import Masullo.GeneralBases.Sec6
public import StacksFrontier.Topology.Sheaves.Modules.DeRhamExistence
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-! # The crystalline and de Rham sides of the comparison (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167.

The objects `RΓ((X/A₀)_cris, 𝒪_cris)` over the trivially divided power base `(A₀, 0)`, linear over
`A₀` (`crystallineModules`), and `RΓ(X_Zar, Ω^•_{X/A₀})`, and the reduction `⊗^L_A A₀` of the affine
and global complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Derived base change -/

section BaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Paper: Complete §II.2.3.2, p. 166. Derived extension of scalars `- ⊗^L_A B` along a ring map
`A → B`, from `D(A)` to `D(B)`. -/
@[expose] def derivedBaseChange (g : A →+* B) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (totalDerivedExtensionScalars.{u, u, 0} g).functor

/-- Paper: Complete §II.2.3.2, p. 166. The reduction `K ⊗^L_A A₀` of a bounded below complex of
`A`-modules by the ideal `I`, as an object of `D(A₀)`, `A₀ = A/I`. -/
@[expose] def reduceToBase (I : Ideal A) :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ I)) :=
  DerivedCategory.Plus.ι ⋙ derivedBaseChange (Ideal.Quotient.mk I)

/-- Characterizing lemma for `reduceToBase`. -/
theorem reduceToBase_obj (I : Ideal A) (K : DerivedCategory.Plus (ModuleCat.{u} A)) :
    (reduceToBase I).obj K =
      (derivedBaseChange (Ideal.Quotient.mk I)).obj (DerivedCategory.Plus.ι.obj K) := by rfl

end BaseChange

/-! ### Injective resolutions of nonnegative complexes -/

section Gcl311Resolution

/-- A nonnegative cochain complex in an abelian category with enough injectives has a nonnegative
resolution by injective objects. -/
private theorem gcl311_injectiveReplacement {D : Type*} [Category* D] [Abelian D]
    [EnoughInjectives D] (K : CochainComplex D ℕ) :
    ∃ L : CochainComplex D ℕ, (∀ n, Injective (L.X n)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, _, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let _ : L.IsStrictlyGE 0 := hLge
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let k : K ⟶ L.restriction e := (e.extendFunctor D).preimage s
  refine ⟨L.restriction e, fun n => hL (n : ℤ), k, ?_⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  have hk : HomologicalComplex.extendMap k e = s := (e.extendFunctor D).map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

end Gcl311Resolution

/-! ### Zariski hypercohomology of the relative de Rham complex -/

section DeRham

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The exterior algebras of relative forms
of `g`, from the structural map of the inverse image of the base sheaf into `𝒪_Y`. -/
@[expose] def relativeFormsAlgebras :=
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).homEquiv
    (Spec (CommRingCat.of B)).sheaf Y.sheaf).symm ⟨g.c⟩
  AlgebraicGeometry.SheafOfModules.differentialAlgebras (X := Y.toRingedSpace) φ

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The sheaf of scalars of the relative de
Rham complex: the inverse image of the structure sheaf of the base. -/
@[expose] def relativeFormsScalars : TopCat.Sheaf RingCat.{u} Y.carrier :=
  AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of B)).sheaf)

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The relative de Rham complex
`Ω^•_{Y/B}`, a complex of sheaves of modules over the inverse image of the base structure
sheaf. -/
@[expose] def relativeDeRham :
    CochainComplex (_root_.SheafOfModules.{u} (relativeFormsScalars g)) ℕ :=
  AlgebraicGeometry.SheafOfModules.relativeDeRhamComplex (relativeFormsAlgebras g)

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). Taking sections over the whole space,
as a module over the base ring `B`. The scalar map is the structural map of `g`. -/
@[expose] def relativeFormsSections :
    _root_.SheafOfModules.{u} (relativeFormsScalars g) ⥤ Y.Opensᵒᵖ ⥤ ModuleCat.{u} B :=
  let S := Spec (CommRingCat.of B)
  let B' := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app S.sheaf
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  let φ := ((B'.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp
      (Scheme.ΓSpecIso _).inv.hom
  SheafOfModules.forget _ ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ)

/-- Taking sections preserves zero morphisms. -/
theorem relativeFormsSections_preservesZero : (relativeFormsSections g).PreservesZeroMorphisms := by
  constructor
  intro M P
  ext U x
  rfl

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The relative de Rham complex has a
bounded below injective resolution by sheaves of modules over the inverse image of the base
structure sheaf, so its sections compute Zariski hypercohomology. -/
theorem exists_deRhamResolution :
    ∃ K : CochainComplex (_root_.SheafOfModules.{u} (relativeFormsScalars g)) ℕ,
      (∀ n, Injective (K.X n)) ∧ ∃ t : relativeDeRham g ⟶ K, QuasiIso t := by
  have : EnoughInjectives (_root_.SheafOfModules.{u} (relativeFormsScalars g)) :=
    IsGrothendieckAbelian.enoughInjectives
  exact gcl311_injectiveReplacement (relativeDeRham g)

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The complex of sections over each open
of an injective resolution of `Ω^•_{Y/B}`, with its `B`-linear restriction maps. -/
@[expose] def zariskiDeRhamCochains : Y.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  letI := relativeFormsSections_preservesZero g
  let K := (exists_deRhamResolution g).choose.extend ComplexShape.embeddingUpNat
  (((relativeFormsSections g).mapHomologicalComplex _).obj K).asFunctor

/-- Paper: Complete §II.2.3.2, p. 166 (Theorem II.2.3.2.1). The Zariski hypercohomology
`RΓ(Y_Zar, Ω^•_{Y/B})` of the relative de Rham complex, in `D(B)`. -/
@[expose] def zariskiDeRhamCohomology : DerivedCategory (ModuleCat.{u} B) :=
  DerivedCategory.Q.obj ((zariskiDeRhamCochains g).obj (op ⊤))

/-- Characterizing lemma for `zariskiDeRhamCohomology`. -/
theorem zariskiDeRhamCohomology_def :
    zariskiDeRhamCohomology g = DerivedCategory.Q.obj ((zariskiDeRhamCochains g).obj (op ⊤)) := by
  rfl

end DeRham

/-! ### Crystalline cohomology over `(A₀, 0)` and the identification -/

section Crystalline

variable {B : Type u} [CommRing B] {Y : Scheme.{u}}

/-- Paper: Complete §II.2.3.2, p. 166. The GB crystalline situation of a scheme `Y` over `Spec B`
with the trivial divided powers on the zero ideal of `B`: the pair `(B, 0)` of Theorem
II.2.3.2.1. -/
@[expose] def trivialSituation (g : Y ⟶ Spec (CommRingCat.of B)) : GlobalCris.Situation.{u} :=
  ADIV.residuePDSituation (B := Crystalline.botDPRing B) g (RingHom.id B)
    (show (⊥ : Ideal B) ≤ _ from bot_le)

/-- Paper: Complete §II.2.3.2, p. 166. The crystalline cohomology `RΓ((Y/B)_cris, 𝒪_cris)` over
`(B, 0)`, in `D⁺` of abelian groups in the universe of the GB crystalline site. -/
@[expose] def crystallineCohomology (g : Y ⟶ Spec (CommRingCat.of B)) :
    DerivedCategory.Plus AddCommGrpCat.{u + 1} :=
  (GlobalCris.crystallineSections (trivialSituation g)).obj
    (GlobalCris.structureCrystal (trivialSituation g))

/-- Characterizing lemma for `crystallineCohomology`. -/
theorem crystallineCohomology_def (g : Y ⟶ Spec (CommRingCat.of B)) :
    crystallineCohomology g = (GlobalCris.crystallineSections (trivialSituation g)).obj
      (GlobalCris.structureCrystal (trivialSituation g)) := by rfl

/-! ### The structure of `B`-modules on crystalline cohomology -/

section Linear

variable (g : Y ⟶ Spec (CommRingCat.of B))

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The structural map `B → D_T` of the ring of an
object `T` of the crystalline site of `Y` over `(B, 0)`: restriction of functions from `Spec B` to
the affine open `V` of the base belonging to `T`, followed by the structural map of the
thickening. -/
@[expose] def crystallineScalars (T : GlobalCris.Object (trivialSituation g)) : B →+* T.D.B :=
  (algebraMap T.chart.A T.D.B).comp
    (((Spec (CommRingCat.of B)).presheaf.map
      (homOfLE (show T.chart.V.1 ≤ ⊤ from le_top)).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)

/-- The arrows of the crystalline site are `B`-linear. -/
theorem crystallineScalars_comp {T T' : GlobalCris.Object (trivialSituation g)} (v : T ⟶ T') :
    v.ring.comp (crystallineScalars g T') = crystallineScalars g T := by
  refine RingHom.ext fun b => (v.base_comm _).trans ?_
  exact congrArg (algebraMap T.chart.A T.D.B) (ConcreteCategory.congr_hom
    ((Spec (CommRingCat.of B)).presheaf.map_comp
      (homOfLE (show T'.chart.V.1 ≤ ⊤ from le_top)).op (homOfLE v.baseLE).op)
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b)).symm

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The structure presheaf `T ↦ D_T` of the
crystalline site of `Y` over `(B, 0)` as a presheaf of `B`-modules, through `crystallineScalars`,
in the universe of the GB crystalline sections. -/
@[expose] def crystallineModulePresheaf :
    (GlobalCris.Object (trivialSituation g))ᵒᵖ ⥤ ModuleCat.{u + 1} B where
  obj T := (ModuleCat.uliftFunctor.{u + 1, u} B).obj
    ((ModuleCat.restrictScalars (crystallineScalars g T.unop)).obj
      (ModuleCat.of T.unop.D.B T.unop.D.B))
  map {T T'} v := (ModuleCat.uliftFunctor.{u + 1, u} B).map
    (ModuleCat.ofHom
      (X := (ModuleCat.restrictScalars (crystallineScalars g T.unop)).obj
        (ModuleCat.of T.unop.D.B T.unop.D.B))
      (Y := (ModuleCat.restrictScalars (crystallineScalars g T'.unop)).obj
        (ModuleCat.of T'.unop.D.B T'.unop.D.B))
      { toFun := fun x => v.unop.ring x
        map_add' := fun x y => map_add v.unop.ring x y
        map_smul' := fun b x => (map_mul v.unop.ring (crystallineScalars g T.unop b) x).trans
          (congrArg (· * v.unop.ring x)
            (RingHom.congr_fun (crystallineScalars_comp g v.unop) b)) })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying abelian presheaf of `crystallineModulePresheaf` is that of the regular crystal,
so the sheaf condition of GB §6.1 gives the sheaf condition for `B`-modules. -/
theorem crystallineModulePresheaf_isSheaf :
    Presheaf.IsSheaf (GlobalCris.zariski (trivialSituation g)) (crystallineModulePresheaf g) := by
  have h := GlobalCris.lifted_isSheaf (GlobalCris.structureCrystal (trivialSituation g))
  rw [GlobalCris.coefficients_structureCrystal] at h
  exact Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1}) h

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The structure sheaf `𝒪_cris` as a sheaf of
`B`-modules on the crystalline site of `Y` over `(B, 0)`. -/
@[expose] def crystallineModuleSheaf :
    Sheaf (GlobalCris.zariski (trivialSituation g)) (ModuleCat.{u + 1} B) :=
  ⟨crystallineModulePresheaf g, crystallineModulePresheaf_isSheaf g⟩

attribute [local instance] ModuleCat.hasLimitsOfShape

variable (B) in
/-- Sheafification of `B`-modules on the crystalline site (GB Remark 6.2.2, for scalars in a ring
`B` in place of the global functions of the base). -/
theorem hasSheafify_crystallineModules (H : GlobalCris.Situation.{u}) :
    HasSheafify (GlobalCris.zariski H) (ModuleCat.{u + 1} B) := by
  have : ∀ T : GlobalCris.Object H, PreservesColimitsOfShape ((GlobalCris.zariski H).Cover T)ᵒᵖ
      (forget (ModuleCat.{u + 1} B)) := by
    intro T
    exact comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1}) (forget AddCommGrpCat.{u + 1})
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

attribute [local instance] hasSheafify_crystallineModules

variable (B) in
/-- Sheaves of `B`-modules on the crystalline site have enough injectives. -/
theorem enoughInjectives_crystallineModules (H : GlobalCris.Situation.{u}) :
    EnoughInjectives (Sheaf (GlobalCris.zariski H) (ModuleCat.{u + 1} B)) := by
  have : AB5 (ModuleCat.{u + 1} B) := ⟨fun J _ _ =>
    HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1})⟩
  have : IsGrothendieckAbelian.{u + 1} (ModuleCat.{u + 1} B) := {}
  have : IsGrothendieckAbelian.{u + 1}
    (Sheaf (GlobalCris.zariski H) (ModuleCat.{u + 1} B)) := {}
  infer_instance

attribute [local instance] enoughInjectives_crystallineModules
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The crystalline cohomology
`RΓ((Y/B)_cris, 𝒪_cris)` over `(B, 0)` as an object of `D⁺(B)`: the derived global sections of the
sheaf of `B`-modules `𝒪_cris`, in the universe of the GB crystalline site. -/
@[expose] def crystallineModules : DerivedCategory.Plus (ModuleCat.{u + 1} B) :=
  (sheafToPresheaf (GlobalCris.zariski (trivialSituation g)) (ModuleCat.{u + 1} B) ⋙
    lim).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (crystallineModuleSheaf g))

/-- Characterizing lemma for `crystallineModules`. -/
theorem crystallineModules_def : crystallineModules g =
    (sheafToPresheaf (GlobalCris.zariski (trivialSituation g)) (ModuleCat.{u + 1} B) ⋙
      lim).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (crystallineModuleSheaf g)) := by rfl

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. After forgetting the scalars,
`crystallineModules` is the crystalline cohomology `crystallineCohomology` of GB Theorem 6.2.1. -/
theorem crystallineModules_forget :
    Nonempty ((forget₂ (ModuleCat.{u + 1} B) AddCommGrpCat.{u + 1}).rightDerivedFunctorPlus.obj
      (crystallineModules g) ≅ crystallineCohomology g) := by
  sorry

end Linear

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. An object `K` of `D(B)` is identified with both
`RΓ((Y/B)_cris, 𝒪_cris)` and `RΓ(Y_Zar, Ω^•_{Y/B})`, where `Y` is smooth over `Spec B`: a
nonnegative complex `L` of `B`-modules represents `K`, it represents the crystalline cohomology
over `(B, 0)` as an object of `D⁺(B)` after the universe lift, and it represents the Zariski
de Rham hypercohomology. All three identifications are `B`-linear.

The naturality in `Y` and the products are in `Globalisation.Functoriality`. -/
@[expose] def IdentifiesWithCrystallineDeRham (K : DerivedCategory (ModuleCat.{u} B))
    (g : Y ⟶ Spec (CommRingCat.of B)) : Prop :=
  ∃ L : CochainComplex (ModuleCat.{u} B) ℕ,
    Nonempty (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat) ≅ K) ∧
    Nonempty ((GlobalCris.toDerivedPlus _).obj
      (((ModuleCat.uliftFunctor.{u + 1, u} B).mapHomologicalComplex _).obj L) ≅
        crystallineModules g) ∧
    Nonempty (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat) ≅
      zariskiDeRhamCohomology g)

end Crystalline

end Masullo.PartII.Chapter2
