module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
-- The exposed definition of restrictSections uses the functor composition unification hint.
public import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
public import Masullo.Foundations.ChartSite.Cohomology
public import Masullo.Foundations.ChartSite.Zariski
import Masullo.Foundations.ChartSite.FibreAcyclicity
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.HigherDirectImageLocalVanishing
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules

/-!
# Quasi-coherent cohomology and the Zariski comparison

Generic form of Complete, Part II, Proposition II.2.1.2.2, p. 159, for the site of étale charts over
an arbitrary diagram `D` of `A`-algebras on an essentially small index category.

Ordinary global sections agree without any hypothesis (`restrictSections_isIso`). For derived
sections the complex must have quasi-coherent cohomology on the charts (`QuasiCoherentOnCharts`),
and the Zariski complex must have the restricted cohomology sheaves (`IsZariskiModel`).
`unit_isZariskiModel` shows that the structure sheaf satisfies all these hypotheses.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v w

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

/-! ### Scalar extension along an arrow -/

section ChartPullback

variable {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The map `R(j) ⊗_{R(i)} M(i) → M(j)` adjoint
to the restriction `M(i) → M(j)` of a presheaf of modules. -/
@[expose] def chartPullback (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ}
    (g : i ⟶ j) : (ModuleCat.extendScalars (R.map g).hom).obj (M.obj i) ⟶ M.obj j :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).symm (M.map g)

/-- Under the adjunction of scalar extension and restriction, `chartPullback` corresponds to the
restriction `M.map g`. -/
theorem chartPullback_homEquiv (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _ (chartPullback R M g) =
      M.map g :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).apply_symm_apply _

/-- `chartPullback` sends the image `1 ⊗ x` of `x` under the unit of the adjunction to the
restriction `M.map g x`. -/
theorem chartPullback_one_tmul (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) (x : M.obj i) :
    chartPullback R M g ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app _ x) =
      M.map g x :=
  congrArg (fun f => f x) (chartPullback_homEquiv R M g)

/-- For the unit module the scalar extension along every arrow is an isomorphism. -/
theorem chartPullback_unit_isIso {i j : Cᵒᵖ} (g : i ⟶ j) :
    IsIso (chartPullback R (PresheafOfModules.unit _) g) := by
  let φ := (R.map g).hom
  let _ := φ.toAlgebra
  let _ : Module (R.obj i) (R.obj j) := Module.compHom (R.obj j) φ
  let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of (R.obj i) (R.obj i)) ≅
      ModuleCat.of (R.obj j) (R.obj j) :=
    (TensorProduct.AlgebraTensorModule.rid (R.obj i) (R.obj j) (R.obj j)).toModuleIso
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of (R.obj i) (R.obj i)) (ModuleCat.of (R.obj j) (R.obj j))
  have h : adj e.hom = (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).map g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one (φ x)
  show IsIso (adj.symm _)
  rw [← h, adj.symm_apply_apply]
  infer_instance

end ChartPullback

/-! ### Quasi-coherent cohomology and the comparison -/

section Comparison

open Limits

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf

/-- Sheafification of abelian groups on an essentially small site. -/
instance instHasSheafifyAb {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} J _

/-- Local isomorphisms of abelian presheaves on an essentially small site. -/
instance instWEqualsAb {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  .ofEssentiallySmall J

variable {D}

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. A module `M` over the structure sheaf `O` is
quasi-coherent on each chart if for every étale `W → W₀` over a fixed `T_i` the map
`Γ(W, O) ⊗_{Γ(W₀, O)} M(W₀) → M(W)` is an isomorphism. On the affine étale site of the affine scheme
`T_i` this is the usual notion. -/
@[expose] def QuasiCoherentOnCharts (M : SheafOfModules.{u} (EtaleChart.ringSheaf D)) : Prop :=
  ∀ (Y : EtaleChart D) (W : (chartScheme D Y.index).AffineEtale) (v : W ⟶ Y.W),
    IsIso (chartPullback (EtaleChart.sections D) M.val (Y.vertical v).op)

variable (D) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Restriction of étale sheaves of `A`-modules to
the Zariski version of the site. -/
@[expose] def toZariski : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A) ⥤
    Sheaf (ZariskiChart.topology D) (ModuleCat.{u} A) :=
  (ZariskiChart.toEtale D).sheafPushforwardContinuous (ModuleCat.{u} A)
    (ZariskiChart.topology D) (EtaleChart.topology D)

/-- Restriction to the Zariski version is additive. -/
instance instAdditiveToZariski : (toZariski D).Additive where

/-- The objects of the Zariski version are final in the site, since each chart is its own largest
open. -/
instance instFinalToEtale : (ZariskiChart.toEtale D).Final where
  out Y := by
    let T : ZariskiChart D :=
      ⟨.whole D Y.index, inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))⟩
    have : Nonempty (StructuredArrow Y (ZariskiChart.toEtale D)) :=
      ⟨StructuredArrow.mk (T := ZariskiChart.toEtale D) (Y := T) Y.toWhole⟩
    refine zigzag_isConnected fun a b => ?_
    obtain ⟨O, c, b₁, b₂, h₁, h₂, -⟩ := ZariskiChart.exists_factor a.hom b.hom
    let o : StructuredArrow Y (ZariskiChart.toEtale D) := StructuredArrow.mk (Y := O) c
    have k₁ : o ⟶ a := StructuredArrow.homMk b₁ (by exact h₁)
    have k₂ : o ⟶ b := StructuredArrow.homMk b₂ (by exact h₂)
    exact (Zigzag.of_inv k₁).trans (Zigzag.of_hom k₂)

/-- Non-vacuity for Proposition II.2.1.2.2: the structure sheaf is quasi-coherent on the charts. -/
theorem unit_quasiCoherent :
    QuasiCoherentOnCharts (SheafOfModules.unit (EtaleChart.ringSheaf D)) :=
  fun Y _ v => chartPullback_unit_isIso (EtaleChart.sections D) (Y.vertical v).op

variable [EssentiallySmall.{u} I]

/-- Restriction of global sections to the Zariski version of the site. -/
@[expose] def restrictSections (F : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) :
    (globalSections A (EtaleChart.topology D)).obj F ⟶
      (globalSections A (ZariskiChart.topology D)).obj ((toZariski D).obj F) :=
  limit.pre F.obj (ZariskiChart.toEtale D).op

/-- The complex of sheaves of `A`-modules underlying a complex of modules over the
structure sheaf. -/
@[expose] def underlyingComplex
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf D))) :
    CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) :=
  ((EtaleChart.scalarAction D).sheaf).mapCochainComplexPlus.obj K

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The map `φ` exhibits the Zariski complex `M` as
the complex `K` with the étale topology replaced by the Zariski topology: for every `q` it
identifies `H^q(M)` with the restriction of the étale cohomology sheaf `H^q(K)`. Here `z` is the
map on cocycles induced by `φ` and `c` the resulting isomorphism. -/
structure IsZariskiModel
    {K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))}
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology D) (ModuleCat.{u} A))}
    (φ : M ⟶ (toZariski D).mapCochainComplexPlus.obj K) : Prop where
  exists_iso (q : ℤ) : ∃ (z : M.obj.cycles q ⟶ (toZariski D).obj (K.obj.cycles q))
    (c : M.obj.homology q ≅ (toZariski D).obj (K.obj.homology q)),
    z ≫ (toZariski D).map (K.obj.iCycles q) = M.obj.iCycles q ≫ φ.hom.f q ∧
    M.obj.homologyπ q ≫ c.hom = z ≫ (toZariski D).map (K.obj.homologyπ q)

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Changing the topology on the charts does not
change ordinary global sections. -/
theorem restrictSections_isIso (F : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)) :
    IsIso (restrictSections F) :=
  inferInstanceAs (IsIso (limit.pre F.obj (ZariskiChart.toEtale D).op))

section ComparisonProof

/- On each affine fibre both presheaves are given by the tensor product with sections
on the whole chart. This identifies their restriction maps and gives vanishing of
higher direct images. For a bounded below resolution the induction on cycles below
then gives the cohomology comparison of Proposition II.2.1.2.2. Using the resolution
on the total site also keeps track of the map from ordinary to derived sections. -/

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section FibreIdentification

open TensorProduct
open scoped ChangeOfRings

section
variable {R : CommRingCat.{u}} (N : ModuleCat.{u} R)

private def csite_tensorCoefficient : Under R ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (U ⊗[R] N)
  map g := AddCommGrpCat.ofHom
    (TensorProduct.map (CommRingCat.toAlgHom g).toLinearMap
      (LinearMap.id (R := R) (M := N))).toAddMonoidHom
  map_id U := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul b m => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul b m => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
end

section
variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))

private theorem csite_chartPullback_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (c : R.obj Y) (n : M.obj X) :
    chartPullback R M f (c ⊗ₜ[_, (R.map f).hom] n) =
      c • (show M.obj Y from M.map f n) := by
  have h := chartPullback_one_tmul R M f n
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
  have hc := (chartPullback R M f).hom.map_smul c ((1 : R.obj Y) ⊗ₜ[_, (R.map f).hom] n)
  have ht := ModuleCat.ExtendScalars.smul_tmul (M := M.obj X) (R.map f).hom c 1 n
  rw [mul_one] at ht
  exact (congrArg (fun z => chartPullback R M f z) ht.symm).trans
    (hc.trans (congrArg (c • ·) h))
end

section
variable (D) (i : I)

private theorem csite_toWhole_comp {W V : (chartScheme D i).AffineEtale} (g : V ⟶ W) :
    (EtaleChart.atIndex D i).map g ≫ (⟨i, W⟩ : EtaleChart D).toWhole =
      (⟨i, V⟩ : EtaleChart D).toWhole := by
  apply EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
  exact Category.id_comp _

private def csite_affineAlgebra : (chartScheme D i).AffineEtaleᵒᵖ ⥤
    Under (CommRingCat.of (D.obj i)) where
  obj W := Under.mk ((⟨i, W.unop⟩ : EtaleChart D).toWhole.pullback)
  map {_W _V} g := Under.homMk g.unop.left.unop
    (congrArg EtaleChart.Hom.pullback (csite_toWhole_comp D i g.unop))
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

variable (P : SheafOfModules.{u} (EtaleChart.ringSheaf D))

private def csite_tensorComparison :
    csite_affineAlgebra D i ⋙ csite_tensorCoefficient (P.val.obj (op (EtaleChart.whole D i))) ⟶
      (EtaleChart.atIndex D i).op ⋙ P.val.presheaf where
  app W := (forget₂ (ModuleCat W.unop.left.unop) AddCommGrpCat).map
    (chartPullback (EtaleChart.sections D) P.val (⟨i, W.unop⟩ : EtaleChart D).toWhole.op)
  naturality W V g := by
    let k := (EtaleChart.atIndex D i).map g.unop
    let a := (⟨i, W.unop⟩ : EtaleChart D).toWhole.op
    let b := (⟨i, V.unop⟩ : EtaleChart D).toWhole.op
    have hcomp : a ≫ k.op = b := congrArg Quiver.Hom.op (csite_toWhole_comp D i g.unop)
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      let : Module (V.unop.left.unop) (P.val.obj (op (⟨i, V.unop⟩ : EtaleChart D))) :=
        (P.val.obj (op (⟨i, V.unop⟩ : EtaleChart D))).isModule
      show chartPullback (EtaleChart.sections D) P.val b
          (g.unop.left.unop r ⊗ₜ[_, (EtaleChart.sections D).map b |>.hom] m) =
        P.val.map k.op (chartPullback (EtaleChart.sections D) P.val a
          (r ⊗ₜ[_, (EtaleChart.sections D).map a |>.hom] m))
      exact (csite_chartPullback_tmul (EtaleChart.sections D) P.val b (g.unop.left.unop r) m).trans
        ((congrArg (fun x : P.val.obj (op (⟨i, V.unop⟩ : EtaleChart D)) => g.unop.left.unop r • x)
          ((P.val.congr_map_apply hcomp m).symm.trans (P.val.map_comp_apply a k.op m))).trans
          ((P.val.map_smul k.op r (P.val.map a m)).symm.trans
            (congrArg (fun x => P.val.map k.op x)
              (csite_chartPullback_tmul (EtaleChart.sections D) P.val a r m).symm)))
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

private theorem csite_tensorComparison_isIso (hP : QuasiCoherentOnCharts P) :
    IsIso (csite_tensorComparison D i P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  let φ := chartPullback (EtaleChart.sections D) P.val (⟨i, W.unop⟩ : EtaleChart D).toWhole.op
  have hφ : IsIso φ :=
    hP (EtaleChart.whole D i) W.unop (⟨i, W.unop⟩ : EtaleChart D).toWholeHom
  exact @Functor.map_isIso _ _ _ _ _ _ (forget₂ (ModuleCat W.unop.left.unop) AddCommGrpCat) φ hφ

end

section

variable (D) (i : I)

private theorem csite_geometricTensor (N : ModuleCat.{u} (CommRingCat.of (D.obj i))) :
    Nonempty (csite_affineAlgebra D i ⋙ csite_tensorCoefficient N ≅
      (Scheme.AffineEtale.Spec _).op ⋙ (fibreQC N).obj) := by
  have h (W : (Spec (CommRingCat.of (D.obj i))).AffineEtale) :
      let R := CommRingCat.of (D.obj i)
      let B := W.left.unop
      letI := (Spec.preimage W.hom).hom.toAlgebra
      let V := (Scheme.AffineEtale.Spec _).obj W
      ∃ e : AddCommGrpCat.of (B ⊗[R] N) ≅ (fibreQC N).obj.obj (op V),
        ∀ b m, e.hom (b ⊗ₜ[R] m) =
          fibreQCSection N V ((Scheme.ΓSpecIso B).inv b) m :=
    @fibreQC_tensor _ _ N (Spec.preimage W.hom) W.hom W.prop (Spec.map_preimage _)
  choose e he using h
  refine ⟨NatIso.ofComponents (fun W => e W.unop) ?_⟩
  intro W V g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    have h := fibreQCSection_map N u ((Scheme.ΓSpecIso W.unop.left.unop).inv b) m
    have h' : u.left.appTop ((Scheme.ΓSpecIso W.unop.left.unop).inv b) =
        (Scheme.ΓSpecIso V.unop.left.unop).inv (f b) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
    rw [h'] at h
    exact (he V.unop (f b) m).trans
      (h.symm.trans (congrArg ((fibreQC N).obj.map u.op) (he W.unop b m).symm))
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

-- Lift the comparison from the affine basis through the fully faithful restriction H.
private theorem csite_fibreIso (P : SheafOfModules.{u} (EtaleChart.ringSheaf D))
    (hP : QuasiCoherentOnCharts P) :
    Nonempty ((fibreTransfer D i).obj ((EtaleChart.scalarAction D).sheaf.obj P) ≅
      fibreQC (R := CommRingCat.of (D.obj i)) (P.val.obj (op (EtaleChart.whole D i)))) := by
  let S := chartScheme D i
  let F := (EtaleChart.atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (EtaleChart.topology D)
  let e := Scheme.AffineEtale.sheafEquiv S (ModuleCat.{u} A)
  let G := sheafToPresheaf (Scheme.AffineEtale.topology S) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let H := (Scheme.AffineEtale.sheafEquiv S Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let X := (EtaleChart.scalarAction D).sheaf.obj P
  let u : (EtaleChart.atIndex D i).op ⋙ P.val.presheaf ≅ H.obj ((fibreTransfer D i).obj X) :=
    G.mapIso (e.unitIso.app (F.obj X))
  have := csite_tensorComparison_isIso D i P hP
  exact ⟨H.preimageIso (u.symm ≪≫ (asIso (csite_tensorComparison D i P)).symm ≪≫
    (csite_geometricTensor D i _).some)⟩

end
end FibreIdentification

section ZariskiVanishing

open Stacks.Cohomology.SheafifiedHigherDirectImage

-- Forgetting coefficients is exact and faithful, so it detects vanishing of derived sections.
private theorem csite_detectVanishing {C B E : Type*} [Category* C] [Category* B] [Category* E]
    [Abelian C] [Abelian B] [Abelian E] [EnoughInjectives C]
    (F : C ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (U : B ⥤ E) [U.Additive] [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (P : C) (h : (F ⋙ U).rightAcyclic P) (p : ℕ) (hp : 0 < p) :
    IsZero ((F.rightDerived p).obj P) := by
  have h' := (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (F ⋙ U) P).mp h p hp
  have hz : IsZero (U.obj ((F.rightDerived p).obj P)) :=
    h'.of_iso ((F.rightDerivedCompIso U p).app P).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply U.map_injective
  rw [U.map_id, U.map_zero]
  exact hz.eq_of_src _ _

private theorem csite_zariskiLeftExact : PreservesFiniteLimits (toZariski D) := by
  let E := EtaleChart.topology D
  let Z := ZariskiChart.topology D
  let B := ModuleCat.{u} A
  have : PreservesFiniteLimits (toZariski D ⋙ sheafToPresheaf Z B) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf E B ⋙
      (Functor.whiskeringLeft _ _ B).obj (ZariskiChart.toEtale D).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf Z B)

-- The cohomology presheaf already vanishes on all affine opens, before sheafification.
private theorem csite_zariskiAcyclic (P : Sheaf (EtaleChart.topology D) (ModuleCat.{u} A))
    (h : ∀ W : EtaleChart D,
      ((sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{u} A) ⋙
        (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic P) :
    (toZariski D).rightAcyclic P := by
  have := csite_zariskiLeftExact (D := D)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  let E := ModuleCat.{u} A
  let V := ZariskiChart.toEtale D
  apply isZero_rightDerived_pushforward_of_isZero_sheafify E V p P
  apply Functor.map_isZero
  apply Functor.isZero
  intro U
  have hz := csite_detectVanishing (sheafToPresheaf (EtaleChart.topology D) E ⋙
    (evaluation _ _).obj (op (V.obj U.unop))) (forget₂ E Ab.{u}) P (h _) p hp
  exact hz.of_iso ((pushforwardCohomologyPresheafEvaluationIso E V p U.unop).app P).symm

private theorem csite_qcAcyclic (P : SheafOfModules.{u} (EtaleChart.ringSheaf D))
    (hP : QuasiCoherentOnCharts P) :
    (toZariski D).rightAcyclic ((EtaleChart.scalarAction D).sheaf.obj P) :=
  csite_zariskiAcyclic _ fun W => chartSite_fibreTransfer_rightAcyclic D W _ _
    (csite_fibreIso D W.index P hP).some

end ZariskiVanishing

section Resolutions

-- At the lower bound all cycles represent cohomology classes uniquely. At the next
-- degree, the previous cycles are the kernel of the map into the new cycles.
private theorem csite_preservesHomologyOfAcyclic {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] [EnoughInjectives C] (F : C ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (K : CochainComplex.Plus C)
    (hX : ∀ q, F.rightAcyclic (K.obj.X q)) (hH : ∀ q, F.rightAcyclic (K.obj.homology q))
    (q : ℤ) : F.PreservesLeftHomologyOf (K.obj.sc q) := by
  obtain ⟨a, ha⟩ := K.property
  suffices ∀ n : ℤ, min a q ≤ n → F.rightAcyclic (K.obj.cycles n) ∧
      F.PreservesLeftHomologyOf (K.obj.sc n) from (this q (min_le_right _ _)).2
  intro n hn
  induction n, hn using Int.leInduction with
  | base =>
    have hf : (K.obj.sc (min a q)).f = 0 :=
      (K.obj.isZero_of_isStrictlyGE a ((ComplexShape.up ℤ).prev (min a q))
        (by simp only [CochainComplex.prev]; omega)).eq_of_src _ _
    have : IsIso (K.obj.homologyπ (min a q)) := ShortComplex.isIso_homologyπ _ hf
    exact ⟨F.rightAcyclic.prop_of_iso (asIso (K.obj.homologyπ _)).symm (hH _),
      F.preservesLeftHomology_of_zero_f _ hf⟩
  | succ n hn ih =>
    let S := K.obj.sc (n + 1)
    let i := (ComplexShape.up ℤ).prev (n + 1)
    have hi : i = n := by simp only [i, CochainComplex.prev, add_sub_cancel_right]
    have hd : K.obj.iCycles i ≫ S.f = 0 := K.obj.iCycles_d i (n + 1)
    have hw : K.obj.iCycles i ≫ S.toCycles = 0 := by
      rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, hd, zero_comp]
    have hk : IsLimit (KernelFork.ofι (K.obj.iCycles i) hd) :=
      K.obj.cyclesIsKernel i (n + 1) (by rw [hi]; simp)
    exact F.rightAcyclic_cycles_and_preservesLeftHomologyOf S _ hw
      (isKernelOfComp S.iCycles S.f hk hw S.toCycles_i)
      (by rw [hi]; exact ih.1) (hX i) (hH (n + 1))

private theorem csite_forgetExact (A : Type u) [CommRing A]
    {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C) :
    let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let U := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  have : PreservesFiniteLimits (sheafCompose J U ⋙ sheafToPresheaf J _) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
      (Functor.whiskeringRight Cᵒᵖ _ _).obj U))
  have : PreservesFiniteLimits (sheafCompose J U) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)
  let adj := (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom A)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit)
  have := ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  exact ⟨inferInstance, inferInstance⟩

private theorem csite_scalarExact {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]
    {J : GrothendieckTopology C} {O : Sheaf J RingCat.{u}} (s : ScalarAction A O.obj) :
    PreservesFiniteLimits s.sheaf ∧ PreservesFiniteColimits s.sheaf := by
  let U := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  obtain ⟨h₁, h₂⟩ := csite_forgetExact A J
  have : PreservesFiniteLimits (s.sheaf ⋙ sheafCompose J U) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} O))
  have : PreservesFiniteColimits (s.sheaf ⋙ sheafCompose J U) :=
    inferInstanceAs (PreservesFiniteColimits (SheafOfModules.toSheaf.{u} O))
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ (sheafCompose J U),
    preservesFiniteColimits_of_reflects_of_preserves _ (sheafCompose J U)⟩

end Resolutions

section DerivedComparison

-- The left adjoint to restriction is exact by filtered colimits and sheafification.
private theorem csite_zariskiFlat (D : I ⥤ CommAlgCat.{u} A) :
    RepresentablyFlat (ZariskiChart.toEtale D) where
  cofiltered Y := by
    let F := ZariskiChart.toEtale D
    let T : ZariskiChart D :=
      ⟨.whole D Y.index, inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))⟩
    refine { nonempty := ⟨StructuredArrow.mk (T := F) (Y := T) Y.toWhole⟩
             cone_objs := ?_, cone_maps := ?_ }
    · intro a b
      obtain ⟨O, c, l, r, hl, hr, -⟩ := ZariskiChart.exists_factor a.hom b.hom
      exact ⟨StructuredArrow.mk (T := F) (Y := O) c, StructuredArrow.homMk l hl,
        StructuredArrow.homMk r hr, trivial⟩
    · intro a b f g
      obtain ⟨O, c, l, _, hl, _, hi⟩ := ZariskiChart.exists_factor a.hom a.hom
      refine ⟨StructuredArrow.mk (T := F) (Y := O) c, StructuredArrow.homMk l hl, ?_⟩
      apply StructuredArrow.hom_ext
      apply ObjectProperty.hom_ext
      apply EtaleChart.hom_ext_of_open b.right.property
      have eq : c ≫ l.hom ≫ f.right.hom = c ≫ l.hom ≫ g.right.hom := by
        rw [← Category.assoc, ← Category.assoc, hl]
        exact (StructuredArrow.w f).trans (StructuredArrow.w g).symm
      exact (cancel_mono c.indices).mp (congrArg EtaleChart.Hom.indices eq)

private theorem csite_preservesInjectives {C B : Type w} [Category.{u} C] [Category.{u} B]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (F : C ⥤ B) [F.IsContinuous J K] [RepresentablyFlat F]
    (A : Type u) [CommRing A] :
    (F.sheafPushforwardContinuous (ModuleCat.{u} A) J K).PreservesInjectiveObjects := by
  let E := ModuleCat.{u} A
  let hc (Y : Bᵒᵖ) : HasColimitsOfShape (CostructuredArrow F.op Y) E :=
    hasColimitsOfShape_of_essentiallySmall.{u} _ _
  let hp (P : Cᵒᵖ ⥤ E) : F.op.HasPointwiseLeftKanExtension P :=
    fun Y => (hc Y).has_colimit _
  let hk (P : Cᵒᵖ ⥤ E) : F.op.HasLeftKanExtension P :=
    Functor.HasLeftKanExtension.mk _ (F.op.pointwiseLeftKanExtensionUnit P)
  have : PreservesFiniteLimits (F.op.lan (H := E)) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}
    intro P _ _
    apply preservesLimitsOfShape_of_evaluation _ P
    intro Y
    let e := equivSmallModel.{u} (CostructuredArrow F.op Y)
    have : IsFiltered (CostructuredArrow F.op Y) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence F Y.unop)
    have : IsFiltered (SmallModel.{u} (CostructuredArrow F.op Y)) := IsFiltered.of_equivalence e
    have : HasExactColimitsOfShape (CostructuredArrow F.op Y) E :=
      HasExactColimitsOfShape.of_domain_equivalence _ e.symm
    exact preservesLimitsOfShape_of_natIso
      (Stacks.Sites.LowerShriek.lanEvaluationIsoColim E F.op Y).symm
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (F.sheafAdjunctionContinuous E J K)

-- The two equations of IsZariskiModel identify the cohomology map into a resolution.
private theorem csite_modelMap {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    (F : C ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {K L : CochainComplex.Plus C} {M : CochainComplex.Plus B}
    (φ : M ⟶ F.mapCochainComplexPlus.obj K) (j : K ⟶ L) (hj : QuasiIso j.hom)
    (q : ℤ) (hL : F.PreservesLeftHomologyOf (L.obj.sc q))
    (z : M.obj.cycles q ⟶ F.obj (K.obj.cycles q))
    (c : M.obj.homology q ≅ F.obj (K.obj.homology q))
    (hz : z ≫ F.map (K.obj.iCycles q) = M.obj.iCycles q ≫ φ.hom.f q)
    (hc : M.obj.homologyπ q ≫ c.hom = z ≫ F.map (K.obj.homologyπ q)) :
    QuasiIsoAt (φ ≫ F.mapCochainComplexPlus.map j).hom q := by
  let ψ := (φ ≫ F.mapCochainComplexPlus.map j).hom
  let S := L.obj.sc q
  have hcy : HomologicalComplex.cyclesMap ψ q ≫ (S.mapCyclesIso F).hom =
      z ≫ F.map (HomologicalComplex.cyclesMap j.hom q) := by
    rw [← cancel_mono (F.map (L.obj.iCycles q)), Category.assoc, Category.assoc,
      ← F.map_comp, HomologicalComplex.cyclesMap_i, F.map_comp, ← Category.assoc z, hz]
    have hi : (S.mapCyclesIso F).hom ≫ F.map (L.obj.iCycles q) =
        (F.mapCochainComplexPlus.obj L).obj.iCycles q := S.mapCyclesIso_hom_iCycles F
    rw [hi, HomologicalComplex.cyclesMap_i, Category.assoc]
    rfl
  have he : HomologicalComplex.homologyMap ψ q ≫ (S.mapHomologyIso F).hom =
      c.hom ≫ F.map (HomologicalComplex.homologyMap j.hom q) := by
    have hp : (F.mapCochainComplexPlus.obj L).obj.homologyπ q ≫ (S.mapHomologyIso F).hom =
        (S.mapCyclesIso F).hom ≫ F.map (L.obj.homologyπ q) :=
      S.homologyπ_comp_mapHomologyIso_hom F
    rw [← cancel_epi (M.obj.homologyπ q), ← Category.assoc,
      HomologicalComplex.homologyπ_naturality, Category.assoc, hp, ← Category.assoc,
      hcy, Category.assoc, ← F.map_comp, ← HomologicalComplex.homologyπ_naturality,
      F.map_comp, ← Category.assoc, ← hc, Category.assoc]
  have := (quasiIsoAt_iff_isIso_homologyMap j.hom q).mp (hj.quasiIsoAt q)
  have : IsIso (HomologicalComplex.homologyMap ψ q ≫ (S.mapHomologyIso F).hom) :=
    he.symm ▸ inferInstanceAs (IsIso (c.hom ≫ F.map (HomologicalComplex.homologyMap j.hom q)))
  exact (quasiIsoAt_iff_isIso_homologyMap ψ q).mpr
    (IsIso.of_isIso_comp_right _ (S.mapHomologyIso F).hom)

private theorem csite_derivedUnitIso {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] [EnoughInjectives C] (H : C ⥤ B) [H.Additive]
    (J : CochainComplex.Plus C)
    (h : ∀ n, Injective (J.obj.X n)) : IsIso (H.rightDerivedFunctorPlusUnit.app J) := by
  obtain ⟨n, hn⟩ := J.property
  let L : CochainComplex (InjectiveObject C) ℤ := HomologicalComplex.liftObjectProperty _ J.obj h
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact hn
  exact inferInstanceAs (IsIso (H.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

private theorem csite_unitSquare {C : Type*} [Category* C] {X Y X' Y' T S T' S' : C}
    (a : X ⟶ Y) (b : Y ⟶ Y') (p : X ⟶ X') (c : X' ⟶ Y')
    (d : X' ⟶ T') (t : X ⟶ T) (r : T ⟶ T') (g : T' ⟶ S') (s : T ⟶ S) (h : S ⟶ S')
    [IsIso b] [IsIso c] [IsIso d] [IsIso g] [IsIso h]
    (h₁ : p ≫ c = a ≫ b) (h₂ : p ≫ d = t ≫ r) (h₃ : r ≫ g = s ≫ h) :
    ∃ e : Y ≅ S, a ≫ e.hom = t ≫ s := by
  refine ⟨asIso b ≪≫ (asIso c).symm ≪≫ asIso d ≪≫ asIso g ≪≫ (asIso h).symm, ?_⟩
  show a ≫ b ≫ inv c ≫ d ≫ g ≫ inv h = t ≫ s
  rw [← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Category.assoc, h₂, Category.assoc, ← Category.assoc r, h₃,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

-- Apply naturality of the derived units on both sites at the chosen resolutions.
private theorem csite_deriveComparison {C B E : Type*} [Category* C] [Category* B] [Category* E]
    [Abelian C] [Abelian B] [Abelian E] [EnoughInjectives C] [EnoughInjectives B]
    (F : C ⥤ B) (G : B ⥤ E) (H : C ⥤ E) [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesInjectiveObjects]
    (α : F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus)
    {K J : CochainComplex.Plus C} {M : CochainComplex.Plus B}
    (φ : M ⟶ F.mapCochainComplexPlus.obj K) (j : K ⟶ J)
    (hJ : ∀ n, Injective (J.obj.X n)) (hj : QuasiIso j.hom)
    (hψ : QuasiIso (φ ≫ F.mapCochainComplexPlus.map j).hom) :
    ∃ e : G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj M) ≅
          H.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K),
      G.rightDerivedFunctorPlusUnit.app M ≫ e.hom =
        DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map φ ≫ α.hom.app K) ≫
          H.rightDerivedFunctorPlusUnit.app K := by
  let ψ := φ ≫ F.mapCochainComplexPlus.map j
  have : IsIso (DerivedCategory.Plus.Q.map ψ) := Localization.inverts _
    (CochainComplex.Plus.quasiIso B) ψ hψ
  have : IsIso (DerivedCategory.Plus.Q.map j) := Localization.inverts _
    (CochainComplex.Plus.quasiIso C) j hj
  have := csite_derivedUnitIso G (F.mapCochainComplexPlus.obj J)
    (fun n => F.injective_obj_of_injective (hJ n))
  have := csite_derivedUnitIso H J hJ
  refine csite_unitSquare _ (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ))
    (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map ψ))
    (G.rightDerivedFunctorPlusUnit.app _) (DerivedCategory.Plus.Q.map (α.hom.app J)) _
    (DerivedCategory.Plus.Q.map (H.mapCochainComplexPlus.map j))
    (H.rightDerivedFunctorPlusUnit.app _)
    _ (H.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j))
    (G.rightDerivedFunctorPlusUnit.naturality ψ) ?_ (H.rightDerivedFunctorPlusUnit.naturality j)
  dsimp only [ψ]
  rw [← Functor.map_comp, ← Functor.map_comp, G.mapCochainComplexPlus.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (fun g => DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map φ ≫ g))
    (α.hom.naturality j)

private def csite_sectionsIso (D : I ⥤ CommAlgCat.{u} A) :
    (toZariski D).mapCochainComplexPlus ⋙
      (globalSections A (ZariskiChart.topology D)).mapCochainComplexPlus ≅
      (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus := by
  let a : globalSections A (EtaleChart.topology D) ≅
      toZariski D ⋙ globalSections A (ZariskiChart.topology D) :=
    NatIso.ofComponents (fun X => @asIso _ _ _ _ _ (restrictSections_isIso X))
      (fun {_ _} f => limit.map_pre f.hom (ZariskiChart.toEtale D).op)
  have h1 : a.inv.mapCochainComplexPlus ≫ a.hom.mapCochainComplexPlus = 𝟙 _ := by
    rw [← NatTrans.mapCochainComplexPlus_comp, a.inv_hom_id, NatTrans.mapCochainComplexPlus_id]
  have h2 : a.hom.mapCochainComplexPlus ≫ a.inv.mapCochainComplexPlus = 𝟙 _ := by
    rw [← NatTrans.mapCochainComplexPlus_comp, a.hom_inv_id, NatTrans.mapCochainComplexPlus_id]
  exact ⟨a.inv.mapCochainComplexPlus, a.hom.mapCochainComplexPlus, h1, h2⟩

section
variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [EnoughInjectives C] (F : C ⥤ B) [F.Additive]

-- Fix the derived category and resolution instances once for the two site calculations.
private def csite_acyclic : ObjectProperty C := F.rightAcyclic

private theorem csite_acyclicIso {P Q : C} (e : P ≅ Q) (h : csite_acyclic F P) :
    csite_acyclic F Q :=
  F.rightAcyclic.prop_of_iso e h

private theorem csite_resolutionHomology [PreservesFiniteLimits F] {K L : CochainComplex.Plus C}
    (hK : ∀ q, csite_acyclic F (K.obj.homology q))
    (j : K ⟶ L) (hj : QuasiIso j.hom) (hL : ∀ n, Injective (L.obj.X n)) :
    ∀ n, F.PreservesLeftHomologyOf (L.obj.sc n) := by
  refine csite_preservesHomologyOfAcyclic F L (fun q => F.rightAcyclic_of_injective _) (fun q => ?_)
  have := (quasiIsoAt_iff_isIso_homologyMap j.hom q).mp (hj.quasiIsoAt q)
  exact F.rightAcyclic.prop_of_iso (asIso (HomologicalComplex.homologyMap j.hom q)) (hK q)
end

private theorem csite_compareModel
    (K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)))
    (hK : ∀ q, csite_acyclic (toZariski D) (K.obj.homology q))
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology D) (ModuleCat.{u} A))}
    (φ : M ⟶ (toZariski D).mapCochainComplexPlus.obj K) (hφ : IsZariskiModel φ) :
    ∃ (t : (globalSections A (ZariskiChart.topology D)).mapCochainComplexPlus.obj M ⟶
          (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj K)
      (e : (derivedGlobalSections A (ZariskiChart.topology D)).obj
            (DerivedCategory.Plus.Q.obj M) ≅
          (derivedGlobalSections A (EtaleChart.topology D)).obj
            (DerivedCategory.Plus.Q.obj K)),
      (∀ n : ℤ, t.hom.f n ≫ restrictSections (K.obj.X n) =
        (globalSections A (ZariskiChart.topology D)).map (φ.hom.f n)) ∧
      (globalSections A (ZariskiChart.topology D)).rightDerivedFunctorPlusUnit.app M ≫ e.hom =
        DerivedCategory.Plus.Q.map t ≫
          (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ := by
  let F := toZariski D
  let G := globalSections A (ZariskiChart.topology D)
  let H := globalSections A (EtaleChart.topology D)
  have := csite_zariskiFlat D
  have : F.PreservesInjectiveObjects := csite_preservesInjectives _ _ (ZariskiChart.toEtale D) A
  have : PreservesFiniteLimits F := csite_zariskiLeftExact
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨J, _, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let L := (InjectiveObject.ι _).mapCochainComplexPlus.obj J
  have hj' : QuasiIso j.hom := hj
  have hL (n : ℤ) : Injective (L.obj.X n) := inferInstanceAs
    (Injective ((InjectiveObject.ι _).obj (J.obj.X n)))
  have hp := csite_resolutionHomology F hK j hj' hL
  have hψ : QuasiIso (φ ≫ F.mapCochainComplexPlus.map j).hom := by
    refine ⟨fun q => ?_⟩
    obtain ⟨z, c, hz, hc⟩ := hφ.exists_iso q
    exact csite_modelMap F φ j hj' q (hp q) z c hz hc
  obtain ⟨e, he⟩ := csite_deriveComparison F G H (csite_sectionsIso D) φ j hL hj' hψ
  refine ⟨_, e, fun n => ?_, he⟩
  have := restrictSections_isIso (K.obj.X n)
  show (G.map (φ.hom.f n) ≫ inv (restrictSections (K.obj.X n))) ≫
    restrictSections (K.obj.X n) = G.map (φ.hom.f n)
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end DerivedComparison

section ModelConstruction

-- Transport along the small model as in StacksFrontier, FiniteTypeQuasicoherentSubobjects.
-- This keeps module sections in the morphism universe of the site.
private theorem csite_enoughInjectives {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    EnoughInjectives (SheafOfModules.{u} R) := by
  let e := (equivSmallModel.{u} C).symm
  let K := e.functor.inducedTopology J
  have : e.inverse.IsDenseSubsite J K :=
    inferInstanceAs (e.symm.functor.IsDenseSubsite J (e.symm.inverse.inducedTopology J))
  let T := (e.functor.sheafPushforwardContinuous RingCat.{u} K J).obj R
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u} J K).obj T :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) R.obj⟩
  let E := SheafOfModules.pushforwardPushforwardEquivalence.{u} e (R := R) (S := T) (𝟙 T) ψ
    (Category.comp_id _).symm (by
      ext U : 2
      dsimp [ψ, T]
      simp only [Category.id_comp]
      show R.obj.map (e.counit.app (e.functor.obj U.unop)).op ≫
        R.obj.map (e.functor.map (e.unit.app U.unop)).op = 𝟙 _
      rw [← R.obj.map_comp, ← op_comp]
      exact (congrArg (fun f => R.obj.map f.op) (e.functor_unit_comp U.unop)).trans
        (R.obj.map_id _))
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
    IsGrothendieckAbelian.of_equivalence E.symm
  infer_instance

section UnderlyingSections

open Stacks.ConstantRingModules Stacks.Cohomology

attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

variable {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C)

-- Over either the structure sheaf or the constant ring, an injective module sheaf
-- is acyclic for abelian sections on every object.
private theorem csite_abelianAcyclic [CategoryTheory.HasExt.{u} (Sheaf J Ab.{u})]
    [EnoughInjectives (Sheaf J Ab.{u})] (R : Sheaf J RingCat.{u})
    (P : SheafOfModules.{u} R) [Injective P] (W : C) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op W)).rightAcyclic
      ((SheafOfModules.toSheaf R).obj P) := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hq
  · exact (Nat.lt_irrefl _ hq).elim
  exact InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u}
    J R P W q

private theorem csite_equivalenceInjective {B E : Type*} [Category* B] [Category* E]
    (e : B ≌ E) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

-- This comparison does not require the structure rings to be flat over A.
private theorem csite_injectiveSections {O : Sheaf J RingCat.{u}} (s : ScalarAction A O.obj)
    (P : SheafOfModules.{u} O) [Injective P] (W : C) :
    ((sheafToPresheaf J (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op W)) ⋙
      forget₂ _ Ab.{u}).rightAcyclic (s.sheaf.obj P) := by
  have : IsGrothendieckAbelian.{u} (Sheaf J Ab.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J _
  have : HasSheafify J RingCat.{u} := hasSheafifyEssentiallySmallSite.{u} J _
  have : J.WEqualsLocallyBijective RingCat.{u} := .ofEssentiallySmall J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  let G := sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op W)
  obtain ⟨h₁, h₂⟩ := csite_forgetExact A J
  have : F.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ h₁
  have hFG (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) : G.rightAcyclic (F.obj X) := by
    let e := constantModuleSheafEquivalence.{u} A J
    have : Injective (e.inverse.obj X) := csite_equivalenceInjective e.symm X hX
    exact G.rightAcyclic.prop_of_iso (F.mapIso (e.counitIso.app X))
      (csite_abelianAcyclic J (constantRingSheaf A J) (e.inverse.obj X) W)
  let M := s.sheaf.obj P
  have h : G.rightAcyclic (F.obj M) := csite_abelianAcyclic J O P W
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (F ⋙ G) M).mpr
  intro n hn
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mp h n hn).of_iso
    (AffineComparison.rightDerivedCollapseIso F G hFG M (F.rightAcyclic_of_exact M) n)

end UnderlyingSections

-- Termwise acyclicity and acyclicity of cohomology make the identity a model.
private theorem csite_identityModel
    (K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)))
    (hX : ∀ q, csite_acyclic (toZariski D) (K.obj.X q))
    (hH : ∀ q, csite_acyclic (toZariski D) (K.obj.homology q)) :
    IsZariskiModel (K := K) (𝟙 _) := by
  let F := toZariski D
  have : PreservesFiniteLimits F := csite_zariskiLeftExact
  refine ⟨fun q => ?_⟩
  let S := K.obj.sc q
  have : F.PreservesLeftHomologyOf S := csite_preservesHomologyOfAcyclic F K hX hH q
  exact ⟨(S.mapCyclesIso F).hom, S.mapHomologyIso F,
    (S.mapCyclesIso_hom_iCycles F).trans (Category.comp_id _).symm,
    S.homologyπ_comp_mapHomologyIso_hom F⟩

end ModelConstruction

end ComparisonProof

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Every bounded below complex with quasi-coherent
cohomology on the charts has a Zariski version. After replacing it by a quasi-isomorphic complex
(for instance an injective resolution) its termwise restriction has the restricted cohomology
sheaves. -/
theorem exists_zariskiModel
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf D)))
    (hK : ∀ q : ℤ, QuasiCoherentOnCharts (K.obj.homology q)) :
    ∃ (L : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf D))) (j : K ⟶ L),
      QuasiIso j.hom ∧ IsZariskiModel (K := underlyingComplex L) (𝟙 _) := by
  have := csite_enoughInjectives (EtaleChart.ringSheaf D)
  obtain ⟨h₁, h₂⟩ := csite_scalarExact (EtaleChart.scalarAction D)
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨J, _, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let L := (InjectiveObject.ι _).mapCochainComplexPlus.obj J
  have hj' : QuasiIso j.hom := hj
  refine ⟨L, j, hj', csite_identityModel (underlyingComplex L) (fun q => ?_) (fun q => ?_)⟩
  · have : Injective (L.obj.X q) :=
      inferInstanceAs (Injective ((InjectiveObject.ι _).obj (J.obj.X q)))
    exact csite_zariskiAcyclic ((EtaleChart.scalarAction D).sheaf.obj (L.obj.X q))
      (csite_injectiveSections _ (EtaleChart.scalarAction D) (L.obj.X q))
  · have := (quasiIsoAt_iff_isIso_homologyMap j.hom q).mp (hj'.quasiIsoAt q)
    let U := (EtaleChart.scalarAction D).sheaf
    exact csite_acyclicIso (toZariski D)
      (U.mapIso (asIso (HomologicalComplex.homologyMap j.hom q)) ≪≫
        ((L.obj.sc q).mapHomologyIso U).symm) (csite_qcAcyclic _ (hK q))

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Comparison of the étale and Zariski topologies
on the charts: let `K` be a complex of modules over the structure sheaf, bounded below,
with quasi-coherent cohomology on each chart, and let `M` be its version for the Zariski topology on
the `T_i`. Then
the hypercohomology of `M` on the Zariski version of the site agrees with the hypercohomology of
`K` on the étale version. The isomorphism `e` is compatible with the map `t` on ordinary sections
induced by `φ`.

Deviation: the printed statement does not say what becomes of the complex. Termwise restriction of
an arbitrary `K` may change its cohomology sheaves: an exact complex of étale sheaves need not stay
exact on the Zariski site. We therefore ask in `IsZariskiModel` that the Zariski complex have the
restricted cohomology sheaves, which is what the printed proof uses ("we apply the comparison to
each cohomology sheaf"). By `exists_zariskiModel` such a complex always exists. -/
theorem zariski_hypercohomology_iso
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf D)))
    (hK : ∀ q : ℤ, QuasiCoherentOnCharts (K.obj.homology q))
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology D) (ModuleCat.{u} A))}
    (φ : M ⟶ (toZariski D).mapCochainComplexPlus.obj (underlyingComplex K))
    (hφ : IsZariskiModel φ) :
    ∃ (t : (globalSections A (ZariskiChart.topology D)).mapCochainComplexPlus.obj M ⟶
          (globalSections A (EtaleChart.topology D)).mapCochainComplexPlus.obj
            (underlyingComplex K))
      (e : (derivedGlobalSections A (ZariskiChart.topology D)).obj
            (DerivedCategory.Plus.Q.obj M) ≅
          (derivedGlobalSections A (EtaleChart.topology D)).obj
            (DerivedCategory.Plus.Q.obj (underlyingComplex K))),
      (∀ n : ℤ, t.hom.f n ≫ restrictSections ((underlyingComplex K).obj.X n) =
        (globalSections A (ZariskiChart.topology D)).map (φ.hom.f n)) ∧
      (globalSections A (ZariskiChart.topology D)).rightDerivedFunctorPlusUnit.app M ≫ e.hom =
        DerivedCategory.Plus.Q.map t ≫
          (globalSections A (EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ := by
  obtain ⟨h₁, h₂⟩ := csite_scalarExact (EtaleChart.scalarAction D)
  refine csite_compareModel (underlyingComplex K) (fun q => ?_) φ hφ
  exact csite_acyclicIso (toZariski D)
    ((K.obj.sc q).mapHomologyIso (EtaleChart.scalarAction D).sheaf).symm (csite_qcAcyclic _ (hK q))

section ZariskiUnit

private theorem csite_zariskiModel_of_zero_d
    (K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)))
    (hK : ∀ i j, K.obj.d i j = 0) :
    IsZariskiModel (K := K) (M := (toZariski D).mapCochainComplexPlus.obj K) (𝟙 _) := by
  have hM : ∀ i j, ((toZariski D).mapCochainComplexPlus.obj K).obj.d i j = 0 := fun i j => by
    show (toZariski D).map (K.obj.d i j) = 0
    rw [hK i j]
    exact Functor.map_zero _ _ _
  refine ⟨fun q => ?_⟩
  have hn : (ComplexShape.up ℤ).next q = q + 1 := ComplexShape.next_eq' _ (rfl : q + 1 = q + 1)
  have hp : (ComplexShape.up ℤ).prev q = q - 1 := ComplexShape.prev_eq' _ (by simp : q - 1 + 1 = q)
  have h1 : IsIso (K.obj.iCycles q) :=
    K.obj.isIso_iCycles q (q + 1) hn (hK q (q + 1))
  have h2 : IsIso (K.obj.homologyπ q) := K.obj.isIso_homologyπ (q - 1) q hp (hK _ _)
  have h3 : IsIso (((toZariski D).mapCochainComplexPlus.obj K).obj.iCycles q) :=
    _root_.HomologicalComplex.isIso_iCycles _ q (q + 1) hn (hM q (q + 1))
  have h4 : IsIso (((toZariski D).mapCochainComplexPlus.obj K).obj.homologyπ q) :=
    _root_.HomologicalComplex.isIso_homologyπ _ (q - 1) q hp (hM _ _)
  let F := toZariski D
  let M := F.mapCochainComplexPlus.obj K
  let z : M.obj.cycles q ⟶ F.obj (K.obj.cycles q) := M.obj.iCycles q ≫ F.map (inv (K.obj.iCycles q))
  have hz : IsIso z := by
    have : IsIso (F.map (inv (K.obj.iCycles q))) := inferInstance
    exact IsIso.comp_isIso
  have hz2 : z ≫ F.map (K.obj.iCycles q) = M.obj.iCycles q ≫ (𝟙 M : M ⟶ M).hom.f q := by
    show M.obj.iCycles q ≫ F.map (inv (K.obj.iCycles q)) ≫ F.map (K.obj.iCycles q) = _
    rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]
    exact (Category.comp_id _).trans (Category.comp_id _).symm
  have h5 : IsIso (z ≫ F.map (K.obj.homologyπ q)) := by
    have : IsIso (F.map (K.obj.homologyπ q)) := inferInstance
    exact IsIso.comp_isIso
  refine ⟨z, asIso (inv (M.obj.homologyπ q) ≫ z ≫ F.map (K.obj.homologyπ q)), hz2, ?_⟩
  show _ ≫ (inv (M.obj.homologyπ q) ≫ z ≫ F.map (K.obj.homologyπ q)) = _
  rw [IsIso.hom_inv_id_assoc]

private theorem csite_qc_extend_hom_ext {B B' : Type u} [CommRing B] [CommRing B'] {φ : B →+* B'}
    {M : ModuleCat.{u} B} {M' : ModuleCat.{u} B'} {g g' : (ModuleCat.extendScalars φ).obj M ⟶ M'}
    (h : ∀ m, g ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M m) =
      g' ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M m)) : g = g' := by
  apply ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem csite_chartPullback_naturality {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (φ : M ⟶ M') {i j : Cᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendScalars (R.map g).hom).map (φ.app i) ≫ chartPullback R M' g =
      chartPullback R M g ≫ φ.app j := by
  apply csite_qc_extend_hom_ext
  intro m
  have e1 : (ModuleCat.extendScalars (R.map g).hom).map (φ.app i)
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m) =
      (ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M'.obj i) (φ.app i m) :=
    (ConcreteCategory.congr_hom
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.naturality (φ.app i)) m).symm
  show chartPullback R M' g
      ((ModuleCat.extendScalars (R.map g).hom).map (φ.app i)
        ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m)) =
    φ.app j (chartPullback R M g
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m))
  rw [e1, chartPullback_one_tmul, chartPullback_one_tmul]
  exact (PresheafOfModules.naturality_apply φ g m).symm

private theorem csite_isIso_chartPullback_of_iso {C : Type*} [Category C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (φ : M ⟶ M') (hφ : IsIso φ) {i j : Cᵒᵖ}
    (g : i ⟶ j) (h : IsIso (chartPullback R M' g)) : IsIso (chartPullback R M g) := by
  have hi : IsIso (φ.app i) := (PresheafOfModules.evaluation _ i).map_isIso φ
  have hj : IsIso (φ.app j) := (PresheafOfModules.evaluation _ j).map_isIso φ
  have h2 : IsIso (chartPullback R M g ≫ φ.app j) := by
    rw [← csite_chartPullback_naturality R φ g]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (φ.app j)

private theorem csite_qc_of_iso {M M' : SheafOfModules.{u} (EtaleChart.ringSheaf D)} (e : M ≅ M')
    (h : QuasiCoherentOnCharts M') : QuasiCoherentOnCharts M := by
  intro Y W v
  have h1 := ((SheafOfModules.forget (EtaleChart.ringSheaf D)).mapIso e).isIso_hom
  have h1' : IsIso e.hom.val := h1
  exact csite_isIso_chartPullback_of_iso _ e.hom.val h1' _ (h Y W v)

private theorem csite_isIso_chartPullback_of_isZero {C : Type*} [Category C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (hM : ∀ i, Limits.IsZero (M.obj i))
    {i j : Cᵒᵖ} (g : i ⟶ j) : IsIso (chartPullback R M g) := by
  have h3 : Limits.IsZero ((ModuleCat.extendScalars (R.map g).hom).obj (M.obj i)) :=
    Functor.map_isZero _ (hM i)
  exact Limits.IsZero.isIso h3 (hM j) (chartPullback R M g)

private theorem csite_qc_of_isZero {M : SheafOfModules.{u} (EtaleChart.ringSheaf D)}
    (hM : Limits.IsZero M) :
    QuasiCoherentOnCharts M := fun _ _ _ =>
  csite_isIso_chartPullback_of_isZero _ M.val (fun i => Functor.map_isZero
    (PresheafOfModules.evaluation _ i)
    (Functor.map_isZero (SheafOfModules.forget (EtaleChart.ringSheaf D)) hM)) _

private theorem csite_inDegreeZero_d {C : Type*} [Category C] [Abelian C] (M : C) (i j : ℤ) :
    (inDegreeZero M).obj.d i j = 0 := by
  show ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M).d i j = 0
  exact HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 M i j

end ZariskiUnit

/-- Non-vacuity for Proposition II.2.1.2.2: the structure sheaf in degree zero and its
termwise restriction satisfy all the hypotheses of `zariski_hypercohomology_iso`. -/
theorem unit_isZariskiModel :
    (∀ q : ℤ, QuasiCoherentOnCharts
      ((inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf D))).obj.homology q)) ∧
    IsZariskiModel (K := underlyingComplex
      (inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf D)))) (𝟙 _) := by
  refine ⟨fun q => ?_, ?_⟩
  · have hn : (ComplexShape.up ℤ).next q = q + 1 := ComplexShape.next_eq' _ (rfl : q + 1 = q + 1)
    have hp : (ComplexShape.up ℤ).prev q = q - 1 :=
      ComplexShape.prev_eq' _ (by simp : q - 1 + 1 = q)
    let K := (inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf D)))
    have e : K.obj.homology q ≅ K.obj.X q :=
      (K.obj.isoHomologyπ (q - 1) q hp (csite_inDegreeZero_d _ _ _)).symm ≪≫
        K.obj.iCyclesIso q (q + 1) hn (csite_inDegreeZero_d _ _ _)
    refine csite_qc_of_iso e ?_
    by_cases hq : q = 0
    · subst hq
      exact csite_qc_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (SheafOfModules.unit (EtaleChart.ringSheaf D))) unit_quasiCoherent
    · exact csite_qc_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq)
  · refine csite_zariskiModel_of_zero_d _ fun i j => ?_
    show ((EtaleChart.scalarAction D).sheaf).map
      ((inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf D))).obj.d i j) = 0
    rw [csite_inDegreeZero_d]
    exact Functor.map_zero _ _ _

end Comparison

end Masullo.Foundations.ChartSite
