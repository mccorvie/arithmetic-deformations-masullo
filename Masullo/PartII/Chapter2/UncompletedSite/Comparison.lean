module

public import Masullo.Foundations.ChartSite.Comparison
public import Masullo.PartII.Chapter2.UncompletedSite.Zariski

/-! # Quasi-coherent cohomology and the Zariski comparison (Proposition II.2.1.2.2, p. 159).

Part of `Masullo.PartII.Chapter2.UncompletedSite`. The declarations instantiate
`Masullo.Foundations.ChartSite.Comparison` at the diagram of rings `levelFunctor f N k`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-! ### Quasi-coherent cohomology and the comparison -/

-- Low priority for the same reason as in `UncompletedSite.Cohomology`.
attribute [instance 10] Foundations.ChartSite.instHasSheafifyAb
  Foundations.ChartSite.instWEqualsAb

section Comparison

open Limits

attribute [local instance] HasDerivedCategory.standard

/-- Sheafification of abelian groups on an essentially small site. -/
instance instHasSheafifyAb {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  Foundations.ChartSite.instHasSheafifyAb J

/-- Local isomorphisms of abelian presheaves on an essentially small site. -/
instance instWEqualsAb {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  Foundations.ChartSite.instWEqualsAb J

variable {N k}

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. An `O_fac`-module is quasi-coherent on each
chart if for every étale `W → W₀` over a fixed `T_i` the map `Γ(W, O_W) ⊗_{Γ(W₀, O)} M(W₀) → M(W)`
is an isomorphism. On the affine étale site of the affine scheme `T_i` this is the usual notion. -/
@[expose] def QuasiCoherentOnCharts (M : SheafOfModules.{u} (EtaleChart.ringSheaf f N k)) : Prop :=
  Foundations.ChartSite.QuasiCoherentOnCharts M

variable (f N k) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Restriction of étale sheaves of `A`-modules to
the Zariski version of the site. -/
@[expose] def toZariski : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) ⥤
    Sheaf (ZariskiChart.topology f N k) (ModuleCat.{u} A) :=
  Foundations.ChartSite.toZariski (levelFunctor f N k)

/-- Restriction to the Zariski version is additive. -/
instance instAdditiveToZariski : (toZariski f N k).Additive :=
  Foundations.ChartSite.instAdditiveToZariski (D := levelFunctor f N k)

/-- Restriction of global sections to the Zariski version of the site. -/
@[expose] def restrictSections (F : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :
    (globalSections A (EtaleChart.topology f N k)).obj F ⟶
      (globalSections A (ZariskiChart.topology f N k)).obj ((toZariski f N k).obj F) :=
  Foundations.ChartSite.restrictSections F

/-- The complex of sheaves of `A`-modules underlying a complex of `O_fac`-modules. -/
@[expose] def underlyingComplex
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf f N k))) :
    CochainComplex.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :=
  Foundations.ChartSite.underlyingComplex K

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The map `φ` exhibits the Zariski complex `M` as
the complex `K` with the étale topology replaced by the Zariski topology: for every `q` it
identifies `H^q(M)` with the restriction of the étale cohomology sheaf `H^q(K)`. Here `z` is the
map on cocycles induced by `φ` and `c` the resulting isomorphism. -/
@[expose] def IsZariskiModel
    {K : CochainComplex.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A))}
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology f N k) (ModuleCat.{u} A))}
    (φ : M ⟶ (toZariski f N k).mapCochainComplexPlus.obj K) : Prop :=
  Foundations.ChartSite.IsZariskiModel φ

/-- The defining identifications of a Zariski model give one. -/
theorem IsZariskiModel.mk
    {K : CochainComplex.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A))}
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology f N k) (ModuleCat.{u} A))}
    {φ : M ⟶ (toZariski f N k).mapCochainComplexPlus.obj K}
    (exists_iso : ∀ q : ℤ, ∃ (z : M.obj.cycles q ⟶ (toZariski f N k).obj (K.obj.cycles q))
      (c : M.obj.homology q ≅ (toZariski f N k).obj (K.obj.homology q)),
      z ≫ (toZariski f N k).map (K.obj.iCycles q) = M.obj.iCycles q ≫ φ.hom.f q ∧
      M.obj.homologyπ q ≫ c.hom = z ≫ (toZariski f N k).map (K.obj.homologyπ q)) :
    IsZariskiModel φ :=
  Foundations.ChartSite.IsZariskiModel.mk exists_iso

/-- The identification of `H^q(M)` with the restriction of `H^q(K)` for a Zariski model. -/
theorem IsZariskiModel.exists_iso
    {K : CochainComplex.Plus (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A))}
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology f N k) (ModuleCat.{u} A))}
    {φ : M ⟶ (toZariski f N k).mapCochainComplexPlus.obj K} (h : IsZariskiModel φ) (q : ℤ) :
    ∃ (z : M.obj.cycles q ⟶ (toZariski f N k).obj (K.obj.cycles q))
      (c : M.obj.homology q ≅ (toZariski f N k).obj (K.obj.homology q)),
      z ≫ (toZariski f N k).map (K.obj.iCycles q) = M.obj.iCycles q ≫ φ.hom.f q ∧
      M.obj.homologyπ q ≫ c.hom = z ≫ (toZariski f N k).map (K.obj.homologyπ q) :=
  Foundations.ChartSite.IsZariskiModel.exists_iso h q

/-- The objects of the Zariski version are final in the site, since each chart is its own largest
open. -/
instance instFinalToEtale : (ZariskiChart.toEtale f N k).Final :=
  Foundations.ChartSite.instFinalToEtale (D := levelFunctor f N k)

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Changing the topology on the charts does not
change ordinary global sections. -/
theorem restrictSections_isIso (F : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :
    IsIso (restrictSections F) :=
  Foundations.ChartSite.restrictSections_isIso F

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Every bounded below complex with quasi-coherent
cohomology on the charts has a Zariski version. After replacing it by a quasi-isomorphic complex
(for instance an injective resolution) its termwise restriction has the restricted cohomology
sheaves. -/
theorem exists_zariskiModel [Smooth f]
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf f N k)))
    (hK : ∀ q : ℤ, QuasiCoherentOnCharts (K.obj.homology q)) :
    ∃ (L : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf f N k))) (j : K ⟶ L),
      QuasiIso j.hom ∧ IsZariskiModel (K := underlyingComplex L) (𝟙 _) :=
  Foundations.ChartSite.exists_zariskiModel K hK

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. Comparison of the étale and Zariski topologies
on the charts: let `K` be a complex of `O_fac`-modules, bounded below, with quasi-coherent
cohomology on each chart, and let `M` be its version for the Zariski topology on the `T_i`. Then
the hypercohomology of `M` on the Zariski version of the site agrees with the hypercohomology of
`K` on `𝒫_fac(X/A)`. The isomorphism `e` is compatible with the map `t` on ordinary sections
induced by `φ`.

Deviation: the printed statement does not say what becomes of the complex. Termwise restriction of
an arbitrary `K` may change its cohomology sheaves: an exact complex of étale sheaves need not stay
exact on the Zariski site. We therefore ask in `IsZariskiModel` that the Zariski complex have the
restricted cohomology sheaves, which is what the printed proof uses ("we apply the comparison to
each cohomology sheaf"). By `exists_zariskiModel` such a complex always exists. -/
theorem zariski_hypercohomology_iso [Smooth f]
    (K : CochainComplex.Plus (SheafOfModules.{u} (EtaleChart.ringSheaf f N k)))
    (hK : ∀ q : ℤ, QuasiCoherentOnCharts (K.obj.homology q))
    {M : CochainComplex.Plus (Sheaf (ZariskiChart.topology f N k) (ModuleCat.{u} A))}
    (φ : M ⟶ (toZariski f N k).mapCochainComplexPlus.obj (underlyingComplex K))
    (hφ : IsZariskiModel φ) :
    ∃ (t : (globalSections A (ZariskiChart.topology f N k)).mapCochainComplexPlus.obj M ⟶
          (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
            (underlyingComplex K))
      (e : (derivedGlobalSections A (ZariskiChart.topology f N k)).obj
            (DerivedCategory.Plus.Q.obj M) ≅
          (derivedGlobalSections A (EtaleChart.topology f N k)).obj
            (DerivedCategory.Plus.Q.obj (underlyingComplex K))),
      (∀ n : ℤ, t.hom.f n ≫ restrictSections ((underlyingComplex K).obj.X n) =
        (globalSections A (ZariskiChart.topology f N k)).map (φ.hom.f n)) ∧
      (globalSections A (ZariskiChart.topology f N k)).rightDerivedFunctorPlusUnit.app M ≫ e.hom =
        DerivedCategory.Plus.Q.map t ≫
          (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ :=
  Foundations.ChartSite.zariski_hypercohomology_iso K hK φ hφ

/-- Non-vacuity for Proposition II.2.1.2.2: the structure sheaf is quasi-coherent on the charts. -/
theorem unit_quasiCoherent :
    QuasiCoherentOnCharts (SheafOfModules.unit (EtaleChart.ringSheaf f N k)) :=
  Foundations.ChartSite.unit_quasiCoherent (D := levelFunctor f N k)

/-- Non-vacuity for Proposition II.2.1.2.2: the complex `O_fac[0]` and its termwise restriction
satisfy all the hypotheses of `zariski_hypercohomology_iso`. -/
theorem unit_isZariskiModel [Smooth f] :
    (∀ q : ℤ, QuasiCoherentOnCharts
      ((inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf f N k))).obj.homology q)) ∧
    IsZariskiModel (K := underlyingComplex
      (inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf f N k)))) (𝟙 _) :=
  Foundations.ChartSite.unit_isZariskiModel (D := levelFunctor f N k)

end Comparison

end Masullo.PartII.Chapter2
