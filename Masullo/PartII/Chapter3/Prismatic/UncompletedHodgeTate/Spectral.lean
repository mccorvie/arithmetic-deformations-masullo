module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Charts
public import Masullo.PartII.Chapter2.UncompletedSite
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral_Imports

/-! Complete, Part II, §II.3.1.3, p. 176.

The Hodge–Tate spectral sequence of a smooth scheme of finite type over `A₀` (Proposition
II.3.1.3.2): the divisor pullback `X_D = X ×_{A₀,σ} D`, the `E₂`-terms
`H^i(X_D, Ω^j_{X_D/D} ⊗ L^{⊗(−j)})`, and the abutment, the étale hypercohomology of the
hypersheaf `𝒞_{H_A,D}` of (II.3.1.1.2). -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV
open Masullo.PartII.Chapter2 (derivedGlobalSections)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

/-! ### Smooth schemes of finite type over `A₀` -/

variable (G) in
/-- Paper: Complete §II.3.1.3, p. 176. A smooth scheme of finite type over `A₀ = A/I`. Finite
type is the printed hypothesis: smoothness alone gives only local finite type, and the cohomology
of quasi-coherent modules commutes with the localization `D` only over a quasi-compact base. -/
@[expose] def smoothFiniteType :
    ObjectProperty (Over (Spec (CommRingCat.of (A ⧸ G.I)))) :=
  fun X => Smooth X.hom ∧ QuasiCompact X.hom

variable (G) in
/-- Paper: Complete §II.3.1.3, p. 176. The category of smooth finite-type `A₀`-schemes, on which
the spectral sequence is natural. -/
@[expose] def SmFT : Type 1 := (smoothFiniteType G).FullSubcategory

instance instCategorySmFT : Category.{0} (SmFT G) :=
  inferInstanceAs (Category (smoothFiniteType G).FullSubcategory)

/-- Paper: Complete §II.3.1.3, p. 176. The structure morphism of a smooth finite-type scheme is
smooth. -/
instance instSmoothSmFT (X : SmFT G) : Smooth X.obj.hom := X.property.1

/-- Paper: Complete §II.3.1.3, p. 176. The structure morphism of a smooth finite-type scheme is
quasi-compact. -/
instance instQuasiCompactSmFT (X : SmFT G) : QuasiCompact X.obj.hom := X.property.2

/-- Paper: Complete §II.3.1.3, p. 176. Non-vacuity: the base `Spec A₀` itself is a smooth
finite-type `A₀`-scheme. -/
@[expose] def basePoint : SmFT G :=
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))),
    show Smooth (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) from inferInstance,
    show QuasiCompact (𝟙 (Spec (CommRingCat.of (A ⧸ G.I)))) from inferInstance⟩

/-! ### The divisor pullback `X_D` -/

section Pullback
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete §II.3.1.3, p. 176. The map `Spec D → Spec A₀` of the Adams residue `σ`. -/
@[expose] def divisorBase :
    Spec (CommRingCat.of (Coeff n M)) ⟶ Spec (CommRingCat.of (A ⧸ G.I)) :=
  Spec.map (CommRingCat.ofHom (adamsResidue n M))

/-- Paper: Complete §II.3.1.3, p. 176. The base change `X_D = X ×_{A₀,σ} D`. -/
@[expose] def divisorFibre (X : SmFT G) : Scheme.{0} :=
  Limits.pullback X.obj.hom (divisorBase n M)

/-- Paper: Complete §II.3.1.3, p. 176. The projection `g : X_D → X` of (II.3.1.3.4). -/
@[expose] def divisorProjection (X : SmFT G) : divisorFibre n M X ⟶ X.obj.left :=
  Limits.pullback.fst _ _

/-- Paper: Complete §II.3.1.3, p. 176. The structure morphism `X_D → Spec D`. -/
@[expose] def divisorStructure (X : SmFT G) :
    divisorFibre n M X ⟶ Spec (CommRingCat.of (Coeff n M)) :=
  Limits.pullback.snd _ _

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The `E₂`-term
`H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})` of the Hodge–Tate spectral sequence: the hypercohomology,
in the chosen injective resolution, of the sheaf of relative `j`-forms of `X_D → Spec D`, twisted
by the `j`th power of the dual of the conormal line. -/
@[expose] def spectralTerm (X : SmFT G) (i j : ℕ) :
    ModuleCat.{0} (Coeff n M) :=
  let g := divisorStructure n M X
  let Ω := Masullo.ADIV.relativeDeRhamComplex g
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} (Coeff n M)) (i : ℤ)).obj
    (Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g
      ((CochainComplex.single₀ _).obj (Ω.X j)))
  ModuleCat.of (Coeff n M) (H ⊗[Coeff n M] twist n M j)

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The value of the `E₂`-term. -/
theorem spectralTerm_def (X : SmFT G) (i j : ℕ) :
    spectralTerm n M X i j =
      (let g := divisorStructure n M X
       let Ω := Masullo.ADIV.relativeDeRhamComplex g
       let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} (Coeff n M)) (i : ℤ)).obj
         (Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g
           ((CochainComplex.single₀ _).obj (Ω.X j)))
       ModuleCat.of (Coeff n M) (H ⊗[Coeff n M] twist n M j)) := by rfl

end Pullback

/-! ### The hypersheaf `𝒞_{H_A,D}` on the small étale site -/

section Sheaf
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (X : SmFT G)

/-- Paper: Complete Equation (II.3.1.1.2), p. 173, and §II.3.1.3, p. 176. The presheaf of
complexes `U = Spec R ↦ C_D(R)` on the small affine étale site of `X`: the cochains of the
Čech–Alexander diagram of the chart algebra, reduced along `A → D`. -/
@[expose] def chartComplex :
    (X.obj.left.AffineEtale)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (Coeff n M)) ℕ :=
  chartAlg X.obj.hom ⋙ colimitAlgebra N k ⋙ cochainsNat A ⋙
    (ModuleCat.extendScalars (toCoeff n M)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Paper: Complete §II.3.1.3, p. 176. The same rule read as a complex of presheaves. -/
@[expose] def chartDiagrams :
    CochainComplex ((X.obj.left.AffineEtale)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)) ℕ :=
  complexOfDiagrams (chartComplex n M N k X)

/-- Paper: Complete §II.3.1.3, p. 176. The value of the complex of presheaves on a chart. -/
theorem chartDiagrams_X (a : ℕ) (U : (X.obj.left.AffineEtale)ᵒᵖ) :
    ((chartDiagrams n M N k X).X a).obj U = ((chartComplex n M N k X).obj U).X a := by rfl

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The étale hypersheaf `𝒞_{H_A,D}` associated
to the rule `U = Spec R ↦ C_D = M ⊗ᴸ_A D`: the degreewise sheafification of `chartDiagrams` on
the small affine étale site of `X`. -/
@[expose] def hodgeTateSheaf : CochainComplex.Plus
    (Sheaf (Scheme.AffineEtale.topology X.obj.left) (ModuleCat.{0} (Coeff n M))) :=
  ⟨((presheafToSheaf (Scheme.AffineEtale.topology X.obj.left)
      (ModuleCat.{0} (Coeff n M))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((chartDiagrams n M N k X).extend ComplexShape.embeddingUpNat), 0, inferInstance⟩

/-- Paper: Complete Equation (II.3.1.3.3), p. 176. The abutment
`ℍ^d(X_ét, 𝒞_{H_A,D})`: the étale hypercohomology of the hypersheaf. -/
@[expose] def spectralTarget (d : ℕ) : ModuleCat.{0} (Coeff n M) :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} (Coeff n M)) (d : ℤ)).obj
    ((derivedGlobalSections (Coeff n M) (Scheme.AffineEtale.topology X.obj.left)).obj
      (DerivedCategory.Plus.Q.obj (hodgeTateSheaf n M N k X)))

end Sheaf

section DiagramHomology

/-- Homology of the complex of diagrams is computed on each object of the diagram. -/
private def sw341_06_pointwiseHomology {C V : Type*} [Category* C] [Category* V] [Abelian V]
    (F : C ⥤ CochainComplex V ℕ) (j : ℕ) :
    F ⋙ HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) j ≅
      (complexOfDiagrams F).homology j :=
  NatIso.ofComponents
    (fun U => ((complexOfDiagrams F).sc j).mapHomologyIso ((evaluation C V).obj U))
    (fun {U W} g => by
      let S := (complexOfDiagrams F).sc j
      let eU := S.mapHomologyIso ((evaluation C V).obj U)
      let eW := S.mapHomologyIso ((evaluation C V).obj W)
      let f := ShortComplex.homologyMap (S.mapNatTrans ((evaluation C V).map g))
      calc
        f ≫ eW.hom = eU.hom ≫ eU.inv ≫ f ≫ eW.hom :=
          (Iso.hom_inv_id_assoc _ _).symm
        _ = eU.hom ≫ ((evaluation C V).map g).app S.homology :=
          congrArg (eU.hom ≫ ·) (NatTrans.app_homology ((evaluation C V).map g) S).symm)

end DiagramHomology

/-! ### Comparison of the second-page rows -/

section SpectralRows

open DerivedCategory TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory
open Masullo.PartII.Chapter2 (globalSections)
open Masullo.ADIV.Interpolation (formBaseRing formResolution)
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section AffineBasis

variable (Y : Scheme.{0})

private def affineOpenInclusion : Y.affineOpens ⥤ Y.Opens :=
  Monotone.functor (f := fun U : Y.affineOpens => U.val) fun _ _ h => h

private instance affineOpenInclusion_full : (affineOpenInclusion Y).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

private instance affineOpenInclusion_faithful : (affineOpenInclusion Y).Faithful where
  map_injective _ := Subsingleton.elim _ _

private instance affineOpenInclusion_coverDense :
    (affineOpenInclusion Y).IsCoverDense (Opens.grothendieckTopology Y) where
  is_cover U := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, rfl⟩, hxV⟩

private def affineOpenTopology : GrothendieckTopology Y.affineOpens :=
  (affineOpenInclusion Y).inducedTopology (Opens.grothendieckTopology Y)

private instance affineOpenInclusion_dense :
    (affineOpenInclusion Y).IsDenseSubsite (affineOpenTopology Y)
      (Opens.grothendieckTopology Y) := by
  unfold affineOpenTopology
  infer_instance

end AffineBasis

section

private theorem equivalence_preservesInjectives {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) : E.functor.PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms E.symm.toAdjunction

private theorem equivalence_additive {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (E : C ≌ D) : E.functor.Additive := by
  have : E.functor.IsRightAdjoint := E.symm.toAdjunction.isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

end

section
variable (Y : Scheme.{0}) (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => Scheme.AffineEtale.topology Y
local notation "K" => Y.smallEtaleTopology
local notation "L" => Opens.grothendieckTopology Y
local notation "B" => affineOpenTopology Y

private theorem opensRestriction_injective :
    ((opensToEtale Y).sheafPushforwardContinuous V L K).PreservesInjectiveObjects := by
  let u := opensToEtale Y
  have : PreservesFiniteLimits (u.op.lan : (Y.Opensᵒᵖ ⥤ V) ⥤ Y.Etaleᵒᵖ ⥤ V) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation _ I
    intro W
    have : IsFiltered (CostructuredArrow u.op W) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence u W.unop)
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit V u.op W).symm
  have : PreservesFiniteLimits (u.sheafPullback V L K) := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (u.sheafAdjunctionContinuous V L K)

/-- Restrict an affine étale sheaf to the diagram of all affine Zariski opens. -/
private def etaleView : Sheaf J V ⥤ (Y.affineOpens)ᵒᵈ ⥤ V :=
  (Scheme.AffineEtale.sheafEquiv Y V).functor ⋙
    (opensToEtale Y).sheafPushforwardContinuous V L K ⋙
    (affineOpenInclusion Y).sheafPushforwardContinuous V B L ⋙
    sheafToPresheaf B V ⋙
    (Functor.whiskeringLeft _ _ V).obj (orderDualEquivalence Y.affineOpens).functor

private instance etaleView_limits : PreservesFiniteLimits (etaleView Y R) := by
  unfold etaleView
  infer_instance

private instance etaleView_additive : (etaleView Y R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The composite restriction to affine opens carries injective sheaves to injective diagrams. -/
private theorem etaleView_injective : (etaleView Y R).PreservesInjectiveObjects := by
  have := opensRestriction_injective Y R
  let E := Scheme.AffineEtale.sheafEquiv Y V
  have : E.functor.PreservesInjectiveObjects := equivalence_preservesInjectives E
  let Q := (affineOpenInclusion Y).sheafPushforwardContinuous V B L
  have : Q.IsEquivalence := inferInstance
  have : Q.PreservesInjectiveObjects :=
    equivalence_preservesInjectives Q.asEquivalence
  have : (sheafToPresheaf B V).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction B V)
  let e := orderDualEquivalence Y.affineOpens
  have : ((Functor.whiskeringLeft _ _ V).obj e.functor).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft V)
  change (E.functor ⋙ (opensToEtale Y).sheafPushforwardContinuous V L K ⋙ Q ⋙
    sheafToPresheaf B V ⋙ (Functor.whiskeringLeft _ _ V).obj e.functor).PreservesInjectiveObjects
  infer_instance

private def opensGlobalIso :
    (opensToEtale Y).sheafPushforwardContinuous V L K ⋙ Sheaf.Γ L V ≅ Sheaf.Γ K V := by
  have : HasTerminal Y.Etale := (isTerminal_opensToEtale_top Y).hasTerminal
  exact Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoSheafSections L V isTerminalTop) ≪≫
    (Sheaf.ΓNatIsoSheafSections K V (isTerminal_opensToEtale_top Y)).symm

/-- Global sections are the limit of the restriction to the affine open basis. -/
private def etaleViewGlobalIso : globalSections R J ≅
    etaleView Y R ⋙ lim := by
  let E := Scheme.AffineEtale.sheafEquiv Y V
  let P := (opensToEtale Y).sheafPushforwardContinuous V L K
  let Q := (affineOpenInclusion Y).sheafPushforwardContinuous V B L
  let W := (orderDualEquivalence Y.affineOpens).functor
  let e₁ := Stacks.Cohomology.ColimitsOfCohomology.denseSubsite_globalSectionsIso J K
    (Scheme.AffineEtale.Spec Y) V
  let e₂ := Stacks.Cohomology.ColimitsOfCohomology.denseSubsite_globalSectionsIso B L
    (affineOpenInclusion Y) V
  let a : globalSections R J ≅ E.functor ⋙ Sheaf.Γ K V :=
    (Sheaf.ΓNatIsoLim J V).symm ≪≫
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight E.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor e₁
  let b : Sheaf.Γ K V ≅ P ⋙ Q ⋙ sheafToPresheaf B V ⋙
      (Functor.whiskeringLeft _ _ V).obj W ⋙ lim :=
    (opensGlobalIso Y R).symm ≪≫ Functor.isoWhiskerLeft P
      (e₂.symm ≪≫ Functor.isoWhiskerLeft Q
        (Sheaf.ΓNatIsoLim B V ≪≫
          Functor.isoWhiskerLeft (sheafToPresheaf B V) (Functor.Initial.limIso W).symm))
  exact a ≪≫ Functor.isoWhiskerLeft E.functor b ≪≫
    (Functor.associator _ _ _).symm

private theorem etaleView_acyclic (F : Sheaf J V)
    (hF : ∀ U : (Y.affineOpens)ᵒᵈ,
      (etaleView Y R ⋙ (evaluation _ V).obj U).rightAcyclic F) :
    (etaleView Y R).rightAcyclic F := by
  let T := etaleView Y R
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro i hi
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext U
  let E := (evaluation (Y.affineOpens)ᵒᵈ V).obj U
  have hz : IsZero (((T ⋙ E).rightDerived i).obj F) :=
    (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (T ⋙ E) F).mp (hF U) i hi
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology T E i F
  exact (hz.of_iso e).eq_of_src _ _

private instance etaleForget_compose :
    (K).HasSheafCompose (forget₂ V Ab) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab)
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget V) P hP)

attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

private theorem etaleEval_acyclic_of_underlying
    (F : Sheaf K V) (U : Y.Etale)
    (hF : ∀ i : ℕ, 0 < i → IsZero
      (Sheaf.H'.{0} ((sheafCompose K (forget₂ V Ab)).obj F) i U)) :
    ((sheafSections K V).obj (op U)).rightAcyclic F := by
  let E := (sheafSections K V).obj (op U)
  let G := (sheafSections K Ab).obj (op U)
  let W := sheafCompose K (forget₂ V Ab)
  have : PreservesFiniteLimits W :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{0,0,0,1} K R
  have : PreservesFiniteColimits W :=
    Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{0,0,0,1} K R
  have hF' : G.rightAcyclic (W.obj F) := by
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mpr
    intro i hi
    exact (hF i hi).of_iso
      (Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections.{0} K (W.obj F) i U).symm
  refine E.le_rightAcyclic (fun M => G.rightAcyclic (W.obj M)) (fun M => ?_) (fun S hS h₁ h₂ => ?_) F hF'
  · refine ⟨Injective.under M, ?_, Injective.ι M, inferInstance⟩
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mpr
    intro i hi
    exact Stacks.Cohomology.ModuleSheaf.isZero_rightDerived_sheafSections_of_injective.{0,0,0,1} R (Injective.under M) U i hi
  · obtain ⟨h₃, hmap⟩ := (G.rightAcyclic_and_shortExact_map_of_shortExact (S.map W)
      (hS.map_of_exact W)).2.1 h₁ h₂
    exact ⟨h₃, CategoryTheory.ShortExact.reflects_shortExact_of_faithful (forget₂ V Ab) hmap⟩

/-- Étale affine vanishing transfers from the associated abelian sheaf to the diagram of
modules on the affine open basis. -/
private theorem etaleView_acyclic_of_quasicoherent (F : Sheaf J V)
    (Q : Y.Modules) [Q.IsQuasicoherent]
    (hF : Nonempty ((sheafCompose K (forget₂ V Ab)).obj
      ((Scheme.AffineEtale.sheafEquiv Y V).functor.obj F) ≅ smallEtaleAssociatedSheaf Y Q)) :
    ∀ U : (Y.affineOpens)ᵒᵈ,
      (etaleView Y R ⋙ (evaluation _ V).obj U).rightAcyclic F := by
  intro U
  let e := Scheme.AffineEtale.sheafEquiv Y V
  let T := (opensToEtale Y).obj (OrderDual.ofDual U).val
  let E := (sheafSections K V).obj (op T)
  have hE : E.rightAcyclic (e.functor.obj F) := by
    apply etaleEval_acyclic_of_underlying Y R
    intro i hi
    have hT : T ∈ smallEtaleAffineObjects Y := (OrderDual.ofDual U).property
    exact (isZero_sheafCohomology_succ_smallEtaleAffine Y Q T hT i hi).of_iso
      (((Sheaf.cohomologyPresheafFunctor.{0} K i).mapIso hF.some).app (op T))
  let a : etaleView Y R ⋙ (evaluation _ V).obj U ≅ e.functor ⋙ E := Iso.refl _
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro i hi
  have : e.functor.PreservesInjectiveObjects := equivalence_preservesInjectives e
  have : e.functor.Additive := equivalence_additive e
  have : PreservesFiniteLimits E := by
    change PreservesFiniteLimits (sheafToPresheaf K V ⋙ (evaluation _ V).obj (op T))
    infer_instance
  have he : e.functor.rightAcyclic F := e.functor.rightAcyclic_of_exact F
  have h := Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso e.functor E
    (fun I hI => by
      have := e.functor.injective_obj_of_injective hI
      exact E.rightAcyclic_of_injective _) F he i
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived E _).mp hE i hi).of_iso
    (((Functor.rightDerivedIsoOfNatIso a i).app F) ≪≫ h)


/-- A sheaf acyclic on the affine opens has derived sections computed by the derived limit
of its sections on that basis. -/
private theorem etale_row (F : Sheaf J V)
    (hF : ∀ U : (Y.affineOpens)ᵒᵈ,
      (etaleView Y R ⋙ (evaluation _ V).obj U).rightAcyclic F) :
    Nonempty (Plus.ι.obj ((derivedGlobalSections R J).obj ((Plus.singleFunctor _ 0).obj F)) ≅
      derivedRow ((etaleView Y R).obj F)) := by
  let T := etaleView Y R
  let : T.PreservesInjectiveObjects := etaleView_injective Y R
  let a := (Functor.rightDerivedFunctorPlusNatIso (etaleViewGlobalIso Y R)).app
    ((Plus.singleFunctor _ 0).obj F)
  let b := (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic T lim
    (fun I hI => by
      have := T.injective_obj_of_injective hI
      exact Functor.rightAcyclic_of_injective lim (T.obj I))).app
    ((Plus.singleFunctor _ 0).obj F)
  let c := Stacks.Cohomology.AffineComparison.rightDerivedFunctorPlusObjSingleIso T F
    (etaleView_acyclic Y R F hF)
  exact ⟨Plus.ι.mapIso (a ≪≫ b ≪≫ lim.rightDerivedFunctorPlus.mapIso c)⟩

end

section GeometricRows
variable {Y Z : Scheme.{0}} {R : Type} [CommRing R]
variable (q : Z ⟶ Y) (g : Z ⟶ Spec (CommRingCat.of R))

private def pulledAffineOpens : (Y.affineOpens)ᵒᵈ ⥤ Z.Opensᵒᵖ where
  obj U := op (q ⁻¹ᵁ (OrderDual.ofDual U).val)
  map f := (homOfLE ((TopologicalSpace.Opens.map q.base).monotone (leOfHom f))).op

private theorem pulledAffine_acyclic [IsAffineHom q] (j : ℕ) (U : (Y.affineOpens)ᵒᵈ) :
    letI : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
      IsGrothendieckAbelian.enoughInjectives
    let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) ((pulledAffineOpens q).obj U)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic ((relativeDeRhamComplex g).X j) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let W := ((pulledAffineOpens q).obj U).unop
  have hW : IsAffineOpen W := (OrderDual.ofDual U).property.preimage q
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro i hi
  let E := g.relativeDifferentialForms (j : ℤ)
  have : E.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  apply (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    (formBaseRing g) W i _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen Z E W hW i hi).of_iso
    (Stacks.Cohomology.ModuleComparison.hgroupRestrictScalarsIso ψ W i E)

private theorem pulledAffine_filtered (z : Z) :
    IsFiltered {U : (Y.affineOpens)ᵒᵈ // z ∈ ((pulledAffineOpens q).obj U).unop} where
  nonempty := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hz, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (a := q z) (show q z ∈ (⊤ : Y.Opens) from trivial) (⊤ : Y.Opens).isOpen
    exact ⟨⟨OrderDual.toDual ⟨V, hV⟩, hz⟩⟩
  cocone_objs U V := by
    let U' := OrderDual.ofDual U.val
    let V' := OrderDual.ofDual V.val
    obtain ⟨_, ⟨W, hW, rfl⟩, hz, hWV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (a := q z) (show q z ∈ U'.val ⊓ V'.val from ⟨U.property, V.property⟩)
      (U'.val ⊓ V'.val).isOpen
    exact ⟨⟨OrderDual.toDual ⟨W, hW⟩, hz⟩, homOfLE (show W ≤ U'.val from hWV.trans inf_le_left),
      homOfLE (show W ≤ V'.val from hWV.trans inf_le_right), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

/-- The pullbacks of the affine opens have filtered refinements at each point and are affine.
Their diagram of sections therefore computes the chosen hypercohomology of a form sheaf. -/
private theorem zariski_row [IsAffineHom q] (j : ℕ) :
    Nonempty (derivedRow (pulledAffineOpens q ⋙
        (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)) ≅
      resolvedHypercohomology g ((CochainComplex.single₀ _).obj ((relativeDeRhamComplex g).X j))) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  let E := (relativeDeRhamComplex g).X j
  let h := formResolution g ((CochainComplex.single₀ _).obj E)
  have := h.choose_spec.2.choose_spec
  exact cover_descent (pulledAffineOpens q) (formBaseRing g) (globalAction g) E h.choose
    (pulledAffine_filtered q) (pulledAffine_acyclic q g j) h.choose_spec.1 h.choose_spec.2.choose

end GeometricRows


section GeometricComparison
variable {Y Z : Scheme.{0}} {R : Type} [CommRing R] (q : Z ⟶ Y)
    (g : Z ⟶ Spec (CommRingCat.of R))
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => Scheme.AffineEtale.topology Y
local notation "K" => Y.smallEtaleTopology
local notation "L" => Opens.grothendieckTopology Y

private def geometricFormSections (j : ℕ) :
    (Y.affineOpens)ᵒᵈ ⥤ V :=
  pulledAffineOpens q ⋙ (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)

private def pushedForms (j : ℕ) : Y.Modules :=
  (Scheme.Modules.pushforward q).obj (g.relativeDifferentialForms (j : ℤ))

private instance pushedForms_quasicoherent [IsAffineHom q] (j : ℕ) :
    (pushedForms q g j).IsQuasicoherent := by
  let M := g.relativeDifferentialForms (j : ℤ)
  have : M.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  exact Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom q M inferInstance

/-- Restrict the associated étale sheaf of the affine pushforward to the affine open basis.
The underlying abelian groups of the geometric form sections are its Zariski restriction. -/
private def affineOpenGroupIso [IsAffineHom q] (j : ℕ) (F : Sheaf J V)
    (e : (sheafCompose K (forget₂ V Ab)).obj ((Scheme.AffineEtale.sheafEquiv Y V).functor.obj F) ≅
      smallEtaleAssociatedSheaf Y (pushedForms q g j)) :
    (etaleView Y R).obj F ⋙ forget₂ V Ab ≅ geometricFormSections q g j ⋙ forget₂ V Ab := by
  let Q := pushedForms q g j
  let W := (orderDualEquivalence Y.affineOpens).functor ⋙ (affineOpenInclusion Y).op
  let i := opensToEtale Y
  let a := (sheafToPresheaf K Ab).mapIso e
  let b := (sheafToPresheaf L Ab).mapIso (smallEtaleSectionsUnitIso Y Q)
  exact Functor.isoWhiskerLeft W (Functor.isoWhiskerLeft i.op a ≪≫ b.symm)

private theorem affineOpenLinearIso [IsAffineHom q] (j : ℕ) (F : Sheaf J V)
    (e : (sheafCompose K (forget₂ V Ab)).obj ((Scheme.AffineEtale.sheafEquiv Y V).functor.obj F) ≅
      smallEtaleAssociatedSheaf Y (pushedForms q g j))
    (he : ∀ (U : (Y.affineOpens)ᵒᵈ) (r : R) (x : ((etaleView Y R).obj F).obj U),
      (affineOpenGroupIso q g j F e).hom.app U (r • x) =
        r • (show (geometricFormSections q g j).obj U from (affineOpenGroupIso q g j F e).hom.app U x)) :
    Nonempty ((etaleView Y R).obj F ≅ geometricFormSections q g j) := by
  let a := affineOpenGroupIso q g j F e
  let b (U : (Y.affineOpens)ᵒᵈ) : ((etaleView Y R).obj F).obj U ≃ₗ[R]
      (geometricFormSections q g j).obj U :=
    { (a.app U).addCommGroupIsoToAddEquiv with map_smul' := he U }
  refine ⟨NatIso.ofComponents (fun U => (b U).toModuleIso) ?_⟩
  intro U W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (a.hom.naturality f) x

end GeometricComparison
section Rows

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (X : SmFT G)
local notation "R" => Coeff n M
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => Scheme.AffineEtale.topology X.obj.left
local notation "C" => Sheaf J V
local notation "q" => divisorProjection n M X
local notation "g" => divisorStructure n M X

private theorem divisorProjection_affine : IsAffineHom q := by
  let b := divisorBase n M
  have hb : IsAffineHom b := isAffineHom_of_isAffine b
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback X.obj.hom b).flip hb

private def untwistedFormsSheaf (j : ℕ) : C :=
  (presheafToSheaf J V).obj (chartAlg X.obj.hom ⋙ forms n M ⋙ HomologicalComplex.eval _ _ j)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.4).
The untwisted algebraic chart forms, after étale sheafification, have underlying abelian
sheaf the étale sheaf associated to the affine pushforward of the geometric relative
forms. The canonical comparison on each affine Zariski open respects the coefficient
action from the divisor ring (the action used in the chosen resolution). This is the
ordinary sheaf comparison supplied by compatibility of differential forms with étale
pullback in the printed argument; it involves no cohomology in positive degrees. -/
private theorem untwistedForms_associated (j : ℕ) :
    letI := divisorProjection_affine n M X
    let F := untwistedFormsSheaf n M X j
    let E := Scheme.AffineEtale.sheafEquiv X.obj.left V
    ∃ e : (sheafCompose X.obj.left.smallEtaleTopology (forget₂ V Ab)).obj (E.functor.obj F) ≅
      smallEtaleAssociatedSheaf X.obj.left (pushedForms q g j),
      ∀ (U : (X.obj.left.affineOpens)ᵒᵈ) (r : R) (x : ((etaleView X.obj.left R).obj F).obj U),
        (affineOpenGroupIso q g j F e).hom.app U (r • x) =
          r • (show (geometricFormSections q g j).obj U from
            (affineOpenGroupIso q g j F e).hom.app U x) := by
  have := divisorProjection_affine n M X
  have hsq : IsPullback q g X.obj.hom (Spec.map (CommRingCat.ofHom (adamsResidue n M))) :=
    IsPullback.of_hasPullback X.obj.hom (divisorBase n M)
  have : ((Scheme.Modules.pushforward q).obj
      (Scheme.Hom.relativeDifferentialForms g (j : ℤ))).IsQuasicoherent :=
    pushedForms_quasicoherent q g j
  obtain ⟨e, he⟩ := AffineDescent.formsAssociated n M X.obj.hom q g hsq j
  refine ⟨e, fun U r x => ?_⟩
  obtain ⟨l, hl⟩ := he (OrderDual.ofDual U)
  let F := untwistedFormsSheaf n M X j
  let a := (affineOpenGroupIso q g j F e).app U
  let b := ((sheafToPresheaf _ Ab).mapIso
    (smallEtaleSectionsUnitIso X.obj.left (pushedForms q g j))).app (op (OrderDual.ofDual U).val)
  have ha (y : (geometricFormSections q g j).obj U) : a.hom (l y) = y :=
    (congrArg b.inv (hl y)).trans (b.hom_inv_id_apply y)
  let y : (geometricFormSections q g j).obj U := a.hom x
  have hx : (l y : ((etaleView X.obj.left R).obj F).obj U) = x :=
    (ConcreteCategory.bijective_of_isIso a.hom).1 (ha y)
  have hsmul : (l (r • y) : ((etaleView X.obj.left R).obj F).obj U) = r • x :=
    (map_smul l.hom r y).trans (congrArg (fun z : ((etaleView X.obj.left R).obj F).obj U =>
      r • z) hx)
  exact (congrArg a.hom hsmul.symm).trans (ha (r • y))

/-- Compare the two models of the derived sections of a single untwisted form sheaf. -/
private theorem untwistedForms_derived (j : ℕ) :
    Nonempty (Plus.ι.obj ((derivedGlobalSections R J).obj
      ((Plus.singleFunctor _ 0).obj (untwistedFormsSheaf n M X j))) ≅
      resolvedHypercohomology g ((CochainComplex.single₀ _).obj ((relativeDeRhamComplex g).X j))) := by
  have := divisorProjection_affine n M X
  let F := untwistedFormsSheaf n M X j
  obtain ⟨e, he⟩ := untwistedForms_associated n M X j
  obtain ⟨a⟩ := etale_row X.obj.left R F
    (etaleView_acyclic_of_quasicoherent X.obj.left R F (pushedForms q g j) ⟨e⟩)
  obtain ⟨b⟩ := affineOpenLinearIso q g j F e he
  exact ⟨a ≪≫ derivedRowIso b ≪≫ (zariski_row q g j).some⟩


variable (N : AllOrders.Normalized G)
private def twistIso (j : ℕ) : twist n M j ≅ ModuleCat.of R R := by
  cases j with
  | zero => exact Iso.refl _
  | succ j =>
    let b := (exists_conormalBasis n M N).choose
    let c : Module.Basis (Fin (j + 1) → Unit) R (twist n M (j+1)) :=
      Basis.piTensorProduct (fun _ : Fin (j + 1) => b.dualBasis)
    exact (c.repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R (default : Fin (j+1) → Unit)).toModuleIso

private def forgetTwist (j : ℕ) :
    MonoidalCategory.tensorRight (twist n M j) ≅ 𝟭 V :=
  (MonoidalCategory.tensoringRight V).mapIso (twistIso n M N j) ≪≫
    MonoidalCategory.rightUnitorNatIso _

include N in
private theorem twistedForms_row (i j : ℕ) :
    Nonempty ((Plus.homologyFunctor V (i : ℤ)).obj
      ((derivedGlobalSections R J).obj ((Plus.singleFunctor C 0).obj
        ((presheafToSheaf J V).obj (chartAlg X.obj.hom ⋙ twistedForms n M j)))) ≅
      spectralTerm n M X i j) := by
  let D := chartAlg X.obj.hom ⋙ forms n M ⋙ HomologicalComplex.eval _ _ j
  let H := (DerivedCategory.homologyFunctor V (i : ℤ)).obj
        (resolvedHypercohomology g
          ((CochainComplex.single₀ _).obj ((relativeDeRhamComplex g).X j)))
  let e := forgetTwist n M N j
  have hD : chartAlg X.obj.hom ⋙ twistedForms n M j ≅ D :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft D e ≪≫ Functor.rightUnitor D
  refine ⟨(presheafToSheaf J V ⋙ Plus.singleFunctor C 0 ⋙ derivedGlobalSections R J ⋙
    Plus.homologyFunctor V (i : ℤ)).mapIso hD ≪≫ ?_ ≪≫ (e.app H).symm⟩
  exact (DerivedCategory.homologyFunctor V (i : ℤ)).mapIso (untwistedForms_derived n M X j).some

end Rows

end SpectralRows

/-! ### The spectral sequence at a prime

The base is the one of (II.3.1.1.1): the divisor of order `p`, at least the integers prime to `p`
inverted, and the other generators invertible after inverting `p`. They are *not* assumed
invertible in `D` itself: on the cyclotomic prism at `p = 2` one has `D = ℤ_(2)` and
`d_4 = Φ_4(−1) = 2`. The analogous statements for the prime-power algebra `F` fail at order `6`: on
the torus over `ℚ(ζ₆)` the abutment in degree zero is `ℚ(ζ₆)`, whereas `E_2^{0,0}` is the ring of
Laurent polynomials (compare Example II.3.2.1.2). -/

section AtPrime
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (N : AllOrders.Normalized G)
  (X : SmFT G)

/-- Paper: Complete Equation (II.3.1.3.4), p. 176. The cohomology sheaves of `𝒞_{H_A,D}` are the
twisted differential forms of `X_D`: `ℋ^j(𝒞_{H_A,D}) ≃ g_*(Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})`, for either
Adams algebra. On an affine chart this is Theorem II.3.1.3.1, and the construction is natural in
the substitutions of generators; étale pullback preserves differential forms.
Deviation (generalization): p. 176 concerns the unqualified complex, formed from the prime-power
algebra `F` (equation (II.1.6.2.1), p. 155). That case is `cohomologySheaf_twistedForms`; here `k`
may also be `F⁺`, as Theorem II.3.1.3.1 allows. -/
theorem cohomologySheaf_twistedForms_choice (k : AllOrders.Choice) (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) (j : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor _ _ (j : ℤ)).obj
        (hodgeTateSheaf (primeOrder p) M N k X).obj ≅
      (presheafToSheaf (Scheme.AffineEtale.topology X.obj.left)
          (ModuleCat.{0} (Coeff (primeOrder p) M))).obj
        (chartAlg X.obj.hom ⋙ twistedForms (primeOrder p) M j)) := by
  obtain ⟨comparison, _⟩ := hodgeTate N k p M hG hM hN
  let V := ModuleCat.{0} (Coeff (primeOrder p) M)
  let K := chartDiagrams (primeOrder p) M N k X
  let e := ComplexShape.embeddingUpNat
  let S := presheafToSheaf (Scheme.AffineEtale.topology X.obj.left) V
  let H := HomologicalComplex.homologyFunctor V (ComplexShape.up ℤ) (j : ℤ)
  let chart := chartAlg X.obj.hom
  let scalars := ModuleCat.extendScalars (toCoeff (primeOrder p) M)
  let cochainsOnCharts := chart ⋙ colimitAlgebra N k ⋙ cochainsNat A
  let compareExtension :=
    Functor.isoWhiskerLeft cochainsOnCharts
      (Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIso scalars e) H)
  let compareHomology :=
    Functor.isoWhiskerLeft (chartComplex (primeOrder p) M N k X)
      (Stacks.DerivedIndexing.extendHomologyNatIso (A := V) e (j := j) (j' := (j : ℤ)) rfl)
  have onCharts : K.homology j ≅ chart ⋙ twistedForms (primeOrder p) M j :=
    (sw341_06_pointwiseHomology (chartComplex (primeOrder p) M N k X) j).symm ≪≫
      compareHomology.symm ≪≫
      compareExtension ≪≫ Functor.isoWhiskerLeft chart (comparison j).symm
  exact ⟨((K.extend e).sc (j : ℤ)).mapHomologyIso S ≪≫
    S.mapIso ((K.extendHomologyIso e (j := j) (j' := (j : ℤ)) rfl) ≪≫ onCharts)⟩

/-- Paper: Complete Equation (II.3.1.3.4), p. 176. The cohomology sheaves of `𝒞_{H_A,D}`, formed
from the prime-power Adams algebra `F`, are the twisted differential forms of `X_D`:
`ℋ^j(𝒞_{H_A,D}) ≃ g_*(Ω^j_{X_D/D} ⊗_D L^{⊗(−j)})`. -/
theorem cohomologySheaf_twistedForms (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) (j : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor _ _ (j : ℤ)).obj
        (hodgeTateSheaf (primeOrder p) M N .primePower X).obj ≅
      (presheafToSheaf (Scheme.AffineEtale.topology X.obj.left)
          (ModuleCat.{0} (Coeff (primeOrder p) M))).obj
        (chartAlg X.obj.hom ⋙ twistedForms (primeOrder p) M j)) :=
  cohomologySheaf_twistedForms_choice p M N X .primePower hG hM hN j

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.3), for either Adams
algebra: `E_2^{i,j} = H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)}) ⟹ ℍ^{i+j}(X_ét, 𝒞_{H_A,D})`, with a finite
filtration of each abutment whose associated graded is the stable page. It comes from the
truncation filtration of `𝒞_{H_A,D}`, whose cohomology sheaves are given by
`cohomologySheaf_twistedForms_choice`; since `g : X_D → X` is affine, the higher direct images of
these quasi-coherent modules vanish. Quasi-compactness of `X` over `A₀` is the printed finite-type
hypothesis.
Deviation (generalization): the literal proposition, for the prime-power algebra `F`, is
`hodgeTate_spectralSequence`; here `k` may also be `F⁺`. -/
theorem hodgeTate_spectralSequence_choice (k : AllOrders.Choice) (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) :
    ∃ E : SpectralSequence (ModuleCat.{0} (Coeff (primeOrder p) M))
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ spectralTerm (primeOrder p) M X i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule (Coeff (primeOrder p) M)
          (spectralTarget (primeOrder p) M N k X d),
        Antitone F ∧ F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d + 2)).X (i, j) ≅
            ModuleCat.of (Coeff (primeOrder p) M) (F i ⧸ (F (i + 1)).comap (F i).subtype)) := by
  let R := Coeff (primeOrder p) M
  let J := Scheme.AffineEtale.topology X.obj.left
  let V := ModuleCat.{0} R
  let C := Sheaf J V
  let K := hodgeTateSheaf (primeOrder p) M N k X
  have hK : K.obj.IsStrictlyGE 0 := by
    dsimp only [K, hodgeTateSheaf]
    infer_instance
  let T := DerivedCategory.Plus.Q.obj K
  have : T.IsGE 0 := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    exact (show (DerivedCategory.Q.obj K.obj).IsGE 0 from inferInstance)
  obtain ⟨E, h₂, hF⟩ := Masullo.ADIV.Interpolation.HodgeTateSpectral.hypercohomology
    (Masullo.PartII.Chapter2.globalSections R J) T
    (spectralTarget (primeOrder p) M N k X) (fun _ => ⟨Iso.refl _⟩)
  refine ⟨E, ?_, fun d => ?_⟩
  · intro i j
    let H := DerivedCategory.Plus.singleFunctor C 0 ⋙ derivedGlobalSections R J ⋙ DerivedCategory.Plus.homologyFunctor V (i : ℤ)
    let e := (DerivedCategory.homologyFunctorFactors C (j : ℤ)).app K.obj
    let c := (cohomologySheaf_twistedForms_choice p M N X k hG hM hN j).some
    exact ⟨(h₂ i j).some ≪≫ H.mapIso (e ≪≫ c) ≪≫
      (twistedForms_row (primeOrder p) M X N i j).some⟩
  · obtain ⟨F, ha, ht, hb, he⟩ := hF d
    exact ⟨F, ha, ht, hb, fun i j hij => he i j hij (d + 2) le_rfl⟩


/-- Paper: Complete Proposition II.3.1.3.2, p. 176, equation (II.3.1.3.3). The Hodge–Tate
spectral sequence of a smooth scheme `X` of finite type over `A₀`:
`E_2^{i,j} = H^i(X_D, Ω^j_{X_D/D} ⊗_D L^{⊗(−j)}) ⟹ ℍ^{i+j}(X_ét, 𝒞_{H_A,D})`,
with a finite filtration of each abutment whose associated graded is the stable page. The complex
is the one of the prime-power algebra `F`, and the hypotheses on `M` and `N.d` are those of
(II.3.1.1.1), p. 173. -/
theorem hodgeTate_spectralSequence (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) :
    ∃ E : SpectralSequence (ModuleCat.{0} (Coeff (primeOrder p) M))
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ spectralTerm (primeOrder p) M X i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule (Coeff (primeOrder p) M)
          (spectralTarget (primeOrder p) M N .primePower X d),
        Antitone F ∧ F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d + 2)).X (i, j) ≅
            ModuleCat.of (Coeff (primeOrder p) M) (F i ⧸ (F (i + 1)).comap (F i).subtype)) :=
  hodgeTate_spectralSequence_choice p M N X .primePower hG hM hN

end AtPrime

/-! ### The geometric pullbacks -/

section Geom
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, "natural spectral sequence". The diagrams `H a`
on smooth finite-type schemes are the cohomology of the derived right Kan extension along `J` (the
functor `R ↦ Spec R`) of the complex `K` of functors on smooth algebras: `K → I` is a
quasi-isomorphism to a complex of injectives, `L` is the termwise right Kan extension of `I`, and
`H a` is the `a`th cohomology of `L`, *naturally* in the scheme. Since the value at `X` is a
derived limit over all the smooth affines mapping to `X`, this fixes the pullback maps of `H a`
from those of `K` on smooth affines, and not only its values. -/
@[expose] def computesPullback (J : SmoothAlg G ⥤ (SmFT G)ᵒᵖ)
    (K : CochainComplex (SmoothAlg G ⥤ ModuleCat.{0} (Coeff n M)) ℕ)
    (H : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M))) : Prop :=
  ∃ (I : CochainComplex (SmoothAlg G ⥤ ModuleCat.{0} (Coeff n M)) ℕ)
    (u : K ⟶ I) (L : CochainComplex ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)) ℕ)
    (ε : (((Functor.whiskeringLeft _ _ _).obj J).mapHomologicalComplex (.up ℕ)).obj L ⟶ I),
    QuasiIso u ∧ (∀ a, Injective (I.X a)) ∧
    (∀ a, (L.X a).IsRightKanExtension (L := J) (ε.f a)) ∧
    ∀ a, Nonempty (L.homology a ≅ H a)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, "natural spectral sequence". The diagrams
`P i j` and `T d` carry the geometric pullbacks: with `J` the functor `R ↦ Spec R` to smooth
finite-type schemes, `P i j` is the degree-`i` cohomology extended from the forms
`Ω^j_{R_D/D} ⊗ L^{⊗(−j)}` on smooth affines, and `T d` the degree-`d` cohomology extended from the
complexes `C_D(R) = C_{H_A}(R) ⊗_A D`, each with its functoriality in `R`. The comparison of this
model with the sections on the small sites is descent. -/
@[expose] def geometricMaps (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)))
    (T : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M))) : Prop :=
  ∃ J : SmoothAlg G ⥤ (SmFT G)ᵒᵖ,
    Nonempty (J ⋙ (smoothFiniteType G).ι.op ≅
      (Masullo.ADII.Scholze.smoothAlgebras (A ⧸ G.I)).ι ⋙
        (algSpec (CommRingCat.of (A ⧸ G.I))).rightOp) ∧
    (∀ j, computesPullback n M J ((CochainComplex.single₀ _).obj (twistedForms n M j))
      (fun i => P i j)) ∧
    computesPullback n M J (complexOfDiagrams (colimitAlgebra N k ⋙ cochainsNat A ⋙
      (ModuleCat.extendScalars (toCoeff n M)).mapHomologicalComplex (.up ℕ))) T

end Geom

/-! ### Naturality on smooth finite-type schemes -/

section Natural
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, "natural spectral sequence". A spectral
sequence of diagrams on the opposite of the category of smooth finite-type `A₀`-schemes, with
second page `P` and a finite filtration of the abutment `T d` whose stable-page quotients are the
associated graded. The filtration is a chain of subobjects of the diagram `T d`, so every
comparison commutes with all pullbacks. -/
@[expose] def IsNaturalHodgeTate
    (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)))
    (T : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M))) : Prop :=
  ∃ E : CategoryTheory.E₂CohomologicalSpectralSequenceNat
      ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)),
    (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
    ∀ d : ℕ, ∃ (F : ℕ → Subobject (T d)) (hF : Antitone F), F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
      ∀ i j : ℕ, i + j = d →
        Nonempty ((E.page (d + 2)).X (i, j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i))))

end Natural

section NaturalAtPrime
variable (p : Nat.Primes) (M : Submonoid (A ⧸ G.J (primeOrder p).val)) (N : AllOrders.Normalized G)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176, "natural spectral sequence", for either Adams
algebra. There are diagrams `P i j` and `T d` on smooth finite-type `A₀`-schemes whose values are
the `E₂`-terms `H^i(X_D, Ω^j_{X_D/D} ⊗ L^{⊗(−j)})` and the abutments `ℍ^d(X_ét, 𝒞_{H_A,D})`, whose
maps are the geometric pullbacks (`geometricMaps`), and which are the second page and the abutment
of a spectral sequence of diagrams (`IsNaturalHodgeTate`).
Deviation (generalization): the literal proposition, for the prime-power algebra `F`, is
`hodgeTate_spectralSequence_natural`; here `k` may also be `F⁺`. -/
theorem hodgeTate_spectralSequence_natural_choice (k : AllOrders.Choice) (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) :
    ∃ (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M)))
      (T : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M))),
      (∀ (i j : ℕ) (X : SmFT G),
        Nonempty ((P i j).obj (op X) ≅ spectralTerm (primeOrder p) M X i j)) ∧
      (∀ (d : ℕ) (X : SmFT G),
        Nonempty ((T d).obj (op X) ≅ spectralTarget (primeOrder p) M N k X d)) ∧
      geometricMaps (primeOrder p) M N k P T ∧ IsNaturalHodgeTate (primeOrder p) M P T := by
  sorry

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The Hodge–Tate spectral sequence of the
prime-power algebra `F` is natural in the smooth finite-type `A₀`-scheme `X`, for the pullback of
forms and the pullback of the étale hypercohomology of `𝒞_{H_A,D}`. -/
theorem hodgeTate_spectralSequence_natural (hG : G.IsICrystalline)
    (hM : primeDenominators G p ≤ M) (hN : UnitsAfterPrime p M N) :
    ∃ (P : ℕ → ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M)))
      (T : ℕ → ((SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff (primeOrder p) M))),
      (∀ (i j : ℕ) (X : SmFT G),
        Nonempty ((P i j).obj (op X) ≅ spectralTerm (primeOrder p) M X i j)) ∧
      (∀ (d : ℕ) (X : SmFT G),
        Nonempty ((T d).obj (op X) ≅ spectralTarget (primeOrder p) M N .primePower X d)) ∧
      geometricMaps (primeOrder p) M N .primePower P T ∧
        IsNaturalHodgeTate (primeOrder p) M P T :=
  hodgeTate_spectralSequence_natural_choice p M N .primePower hG hM hN

end NaturalAtPrime

end Masullo.PartII.Chapter3.UncompletedHodgeTate
