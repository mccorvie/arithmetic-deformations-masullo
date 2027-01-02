module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Cohomology
public import Masullo.Foundations.ChartSite.Comparison

/-!
# The comparison with the Zariski topology under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications ... give the
same site, crystals and comparison maps", for the comparison of the étale and the Zariski topology
on the charts in Proposition II.2.1.2.2, p. 159.

On ordinary global sections the comparison is the map `restrictSections`; it commutes with the
change of charts (`restrictSections_change`). On derived global sections Proposition II.2.1.2.2
gives an isomorphism characterized by two equations. `zariskiComparison_change` shows that the
isomorphisms of derived global sections given by the change of charts carry an isomorphism with
these properties for one diagram of rings to an isomorphism with these properties for the other.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  {D D' : I ⥤ CommAlgCat.{u} A}

/-! ### Sheaves on the Zariski version of the site -/

/-- The change of Zariski charts identifies the two topologies. -/
instance instIsDenseSubsiteZariskiChartsMap (e : D ≅ D') : (zariskiChartsMap e).IsDenseSubsite
    (ChartSite.ZariskiChart.topology D') (ChartSite.ZariskiChart.topology D) :=
  have : (zariskiChartsEquivalence e).functor.IsCocontinuous (ChartSite.ZariskiChart.topology D')
      (ChartSite.ZariskiChart.topology D) := instIsCocontinuousZariskiChartsMap e
  have : (zariskiChartsEquivalence e).inverse.IsCocontinuous (ChartSite.ZariskiChart.topology D)
      (ChartSite.ZariskiChart.topology D') := instIsCocontinuousZariskiChartsMap e.symm
  (zariskiChartsEquivalence e).isDenseSubsite_functor_of_isCocontinuous _ _

/-- The equivalence of the categories of sheaves on the Zariski versions of the sites, given by
`F ↦ F ∘ zariskiChartsMap e`. -/
@[expose] def zariskiSheafEquivalence (e : D ≅ D') (E : Type*) [Category* E] :
    Sheaf (ChartSite.ZariskiChart.topology D) E ≌ Sheaf (ChartSite.ZariskiChart.topology D') E :=
  have : (zariskiChartsEquivalence e).symm.inverse.IsDenseSubsite
      (ChartSite.ZariskiChart.topology D') (ChartSite.ZariskiChart.topology D) :=
    instIsDenseSubsiteZariskiChartsMap e
  (zariskiChartsEquivalence e).symm.sheafCongr _ _ E

/-- Restriction of Zariski sheaves along the change of charts is an equivalence of categories. -/
theorem sheafRestriction_zariskiChartsMap_isEquivalence (e : D ≅ D') :
    (sheafRestriction A (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
      (ChartSite.ZariskiChart.topology D')).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := (zariskiSheafEquivalence e (ModuleCat.{u} A)).functor)
    (Iso.refl _)

/-- Restriction to the Zariski topology commutes with the change of charts. -/
@[expose] def toZariskiChange (e : D ≅ D') :
    ChartSite.toZariski D ⋙ sheafRestriction A (zariskiChartsMap e)
        (ChartSite.ZariskiChart.topology D) (ChartSite.ZariskiChart.topology D') ≅
      sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
        (ChartSite.EtaleChart.topology D') ⋙ ChartSite.toZariski D' :=
  Iso.refl _

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the comparison of ordinary global sections in
Proposition II.2.1.2.2, p. 159. The comparison of sections over the étale and the Zariski version
commutes with the change of charts. -/
theorem restrictSections_change (e : D ≅ D')
    (F : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A)) :
    ChartSite.restrictSections F ≫ (sectionsRestriction A (zariskiChartsMap e)
        (ChartSite.ZariskiChart.topology D) (ChartSite.ZariskiChart.topology D')).app
          ((ChartSite.toZariski D).obj F) =
      (sectionsRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
          (ChartSite.EtaleChart.topology D')).app F ≫
        ChartSite.restrictSections ((sheafRestriction A (chartsMap e)
          (ChartSite.EtaleChart.topology D) (ChartSite.EtaleChart.topology D')).obj F) := by
  refine limit.hom_ext fun Y => ?_
  have h₁ := sectionsRestriction_π (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
    (ChartSite.ZariskiChart.topology D') ((ChartSite.toZariski D).obj F) Y
  have h₂ := limit.pre_π F.obj (ChartSite.ZariskiChart.toEtale D).op
    ((zariskiChartsMap e).op.obj Y)
  have h₃ := limit.pre_π ((sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')).obj F).obj (ChartSite.ZariskiChart.toEtale D').op Y
  have h₄ := sectionsRestriction_π (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D') F ((ChartSite.ZariskiChart.toEtale D').op.obj Y)
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans h₂)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans h₄)).symm

/-! ### Derived global sections -/

section Paste

variable {M : Type*} [Category* M]

private theorem paste_sections {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : M} {t : X₀ ⟶ X₁}
    {r : X₁ ⟶ X₂} {m : X₀ ⟶ X₂} {ρ : X₁ ⟶ X₃} {φ : X₃ ⟶ X₄} {r' : X₄ ⟶ X₅} {ρz : X₂ ⟶ X₆}
    {r₁ : X₃ ⟶ X₆} {φ₁ : X₆ ⟶ X₅} {ρm : X₀ ⟶ X₇} {m₁ : X₇ ⟶ X₆} {ψ : X₇ ⟶ X₈} {m' : X₈ ⟶ X₅}
    (h : t ≫ r = m) (h₁ : r ≫ ρz = ρ ≫ r₁) (h₂ : φ ≫ r' = r₁ ≫ φ₁) (h₃ : m ≫ ρz = ρm ≫ m₁)
    (h₄ : m₁ ≫ φ₁ = ψ ≫ m') : t ≫ (ρ ≫ φ) ≫ r' = (ρm ≫ ψ) ≫ m' := by
  rw [Category.assoc, h₂, ← reassoc_of% h₁, reassoc_of% h, reassoc_of% h₃, h₄, Category.assoc]

private theorem paste_derived {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : M} {s : X₀ ⟶ X₁} {u' : X₁ ⟶ X₂}
    {u : X₀ ⟶ X₃} (ζ : X₃ ≅ X₂) {ψ : X₃ ⟶ X₄} {ε : X₄ ⟶ X₅} {t : X₀ ⟶ X₆} {v : X₆ ⟶ X₄}
    {s₁ : X₆ ⟶ X₇} {v' : X₇ ⟶ X₅} {t' : X₁ ⟶ X₇} (hs : IsIso s) (h₁ : u ≫ ζ.hom = s ≫ u')
    (h₂ : u ≫ ψ = t ≫ v) (h₃ : v ≫ ε = s₁ ≫ v') (h₄ : s ≫ t' = t ≫ s₁) :
    u' ≫ ζ.inv ≫ ψ ≫ ε = t' ≫ v' := by
  rw [← cancel_epi s, ← reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% h₂, h₃,
    reassoc_of% h₄]

end Paste

/-- Restriction of derived global sections along the change of charts, for a complex of étale
sheaves `K` identified with `K'` by `φ`. -/
@[expose] def etaleSectionsIso (e : D ≅ D')
    {K : CochainComplex.Plus (Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))}
    {K' : CochainComplex.Plus (Sheaf (ChartSite.EtaleChart.topology D') (ModuleCat.{u} A))}
    (φ : (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj K ≅ K') :
    (ChartSite.derivedGlobalSections A (ChartSite.EtaleChart.topology D)).obj (Q.obj K) ≅
      (ChartSite.derivedGlobalSections A (ChartSite.EtaleChart.topology D')).obj (Q.obj K') :=
  @asIso _ _ _ _ (derivedRestriction (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D') (Q.map φ.hom))
      (derivedRestriction_isIso _ _ _ (sheafRestriction_chartsMap_isEquivalence e) _
        (Q.mapIso φ).isIso_hom)

/-- Restriction of derived global sections along the change of charts, for a complex of Zariski
sheaves `M` identified with `M'` by `φ`. -/
@[expose] def zariskiSectionsIso (e : D ≅ D')
    {M : CochainComplex.Plus (Sheaf (ChartSite.ZariskiChart.topology D) (ModuleCat.{u} A))}
    {M' : CochainComplex.Plus (Sheaf (ChartSite.ZariskiChart.topology D') (ModuleCat.{u} A))}
    (φ : (sheafRestriction A (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
      (ChartSite.ZariskiChart.topology D')).mapCochainComplexPlus.obj M ≅ M') :
    (ChartSite.derivedGlobalSections A (ChartSite.ZariskiChart.topology D)).obj (Q.obj M) ≅
      (ChartSite.derivedGlobalSections A (ChartSite.ZariskiChart.topology D')).obj (Q.obj M') :=
  @asIso _ _ _ _ (derivedRestriction (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
    (ChartSite.ZariskiChart.topology D') (Q.map φ.hom))
      (derivedRestriction_isIso _ _ _ (sheafRestriction_zariskiChartsMap_isEquivalence e) _
        (Q.mapIso φ).isIso_hom)

/-- For the structure sheaf, `etaleSectionsIso` is `cohomologyIso`. -/
theorem etaleSectionsIso_structure (e : D ≅ D') :
    etaleSectionsIso e (@asIso _ _ _ _ (structureComplexMap e) (structureComplexMap_isIso e)) =
      cohomologyIso e := Iso.ext rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the comparison of the étale and the Zariski
topology in Proposition II.2.1.2.2, p. 159. Let `K` and `K'` be complexes of étale sheaves on the
charts of `D` and `D'`, and `M` and `M'` complexes of Zariski sheaves with maps `m` and `m'` to the
restrictions of `K` and `K'`, which correspond to each other under the change of charts. If `t` and
`ψ` satisfy the conclusion of Proposition II.2.1.2.2 for `m`, then there is a `t'` which satisfies
it for `m'` together with `ψ` conjugated by the isomorphisms of derived global sections. -/
theorem zariskiComparison_change (e : D ≅ D')
    {K : CochainComplex.Plus (Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))}
    {K' : CochainComplex.Plus (Sheaf (ChartSite.EtaleChart.topology D') (ModuleCat.{u} A))}
    (φ : (sheafRestriction A (chartsMap e) (ChartSite.EtaleChart.topology D)
      (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj K ≅ K')
    {M : CochainComplex.Plus (Sheaf (ChartSite.ZariskiChart.topology D) (ModuleCat.{u} A))}
    {M' : CochainComplex.Plus (Sheaf (ChartSite.ZariskiChart.topology D') (ModuleCat.{u} A))}
    (χ : (sheafRestriction A (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
      (ChartSite.ZariskiChart.topology D')).mapCochainComplexPlus.obj M ≅ M')
    (m : M ⟶ (ChartSite.toZariski D).mapCochainComplexPlus.obj K)
    (m' : M' ⟶ (ChartSite.toZariski D').mapCochainComplexPlus.obj K')
    (hm : ∀ n, (sheafRestriction A (zariskiChartsMap e) (ChartSite.ZariskiChart.topology D)
        (ChartSite.ZariskiChart.topology D')).map (m.hom.f n) ≫
          (ChartSite.toZariski D').map (φ.hom.hom.f n) = χ.hom.hom.f n ≫ m'.hom.f n)
    (t : (ChartSite.globalSections A (ChartSite.ZariskiChart.topology D)).mapCochainComplexPlus.obj
        M ⟶ (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj K)
    (ψ : (ChartSite.derivedGlobalSections A (ChartSite.ZariskiChart.topology D)).obj (Q.obj M) ≅
      (ChartSite.derivedGlobalSections A (ChartSite.EtaleChart.topology D)).obj (Q.obj K))
    (ht : ∀ n, t.hom.f n ≫ ChartSite.restrictSections (K.obj.X n) =
      (ChartSite.globalSections A (ChartSite.ZariskiChart.topology D)).map (m.hom.f n))
    (hψ : (ChartSite.globalSections A
        (ChartSite.ZariskiChart.topology D)).rightDerivedFunctorPlusUnit.app M ≫ ψ.hom =
      Q.map t ≫ (ChartSite.globalSections A
        (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app K) :
    ∃ t' : (ChartSite.globalSections A
        (ChartSite.ZariskiChart.topology D')).mapCochainComplexPlus.obj M' ⟶
          (ChartSite.globalSections A
            (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.obj K',
      (∀ n, t'.hom.f n ≫ ChartSite.restrictSections (K'.obj.X n) =
        (ChartSite.globalSections A (ChartSite.ZariskiChart.topology D')).map (m'.hom.f n)) ∧
      (ChartSite.globalSections A
          (ChartSite.ZariskiChart.topology D')).rightDerivedFunctorPlusUnit.app M' ≫
            ((zariskiSectionsIso e χ).symm ≪≫ ψ ≪≫ etaleSectionsIso e φ).hom =
        Q.map t' ≫ (ChartSite.globalSections A
          (ChartSite.EtaleChart.topology D')).rightDerivedFunctorPlusUnit.app K' := by
  let J := ChartSite.EtaleChart.topology D
  let J' := ChartSite.EtaleChart.topology D'
  let Z := ChartSite.ZariskiChart.topology D
  let Z' := ChartSite.ZariskiChart.topology D'
  let ρ := sectionsRestriction A (chartsMap e) J J'
  let ρz := sectionsRestriction A (zariskiChartsMap e) Z Z'
  let Γ' := ChartSite.globalSections A J'
  let Γz := ChartSite.globalSections A Z
  let Γz' := ChartSite.globalSections A Z'
  let s := ρ.mapCochainComplexPlus.app K ≫ Γ'.mapCochainComplexPlus.map φ.hom
  let sz := ρz.mapCochainComplexPlus.app M ≫ Γz'.mapCochainComplexPlus.map χ.hom
  have hρ : IsIso (ρz.mapCochainComplexPlus.app M) :=
    plus_isIso_of_degrees _ fun n => sectionsRestriction_isIso (zariskiChartsMap e) Z Z' _
  have hχ : IsIso (Γz'.mapCochainComplexPlus.map χ.hom) :=
    (Γz'.mapCochainComplexPlus.mapIso χ).isIso_hom
  have hsz : IsIso sz := IsIso.comp_isIso' hρ hχ
  refine ⟨inv sz ≫ t ≫ s, fun n => ?_, ?_⟩
  · have hn : IsIso (sz.hom.f n) :=
      inferInstanceAs (IsIso ((CochainComplex.Plus.ι _ ⋙
        HomologicalComplex.eval _ (ComplexShape.up ℤ) n).map sz))
    have h₀ : sz.hom.f n ≫ (inv sz ≫ t ≫ s).hom.f n = t.hom.f n ≫ s.hom.f n :=
      congrArg (fun g => g.hom.f n) (IsIso.hom_inv_id_assoc sz (t ≫ s))
    refine (cancel_epi (sz.hom.f n)).mp ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans
      ((Category.assoc _ _ _).trans ?_))
    have h₂ : Γ'.map (φ.hom.hom.f n) ≫ ChartSite.restrictSections (K'.obj.X n) =
        ChartSite.restrictSections _ ≫ Γz'.map ((ChartSite.toZariski D').map (φ.hom.hom.f n)) :=
      (sectionsRestriction A (ChartSite.ZariskiChart.toEtale D') J' Z').naturality (φ.hom.hom.f n)
    have h₄ := (Γz'.map_comp _ _).symm.trans ((congrArg Γz'.map (hm n)).trans (Γz'.map_comp _ _))
    exact paste_sections (ht n) (restrictSections_change e (K.obj.X n)) h₂
      (ρz.naturality (m.hom.f n)) h₄
  · have h₁ := unit_derivedRestriction (zariskiChartsMap e) Z Z' χ.hom
    have h₃ := unit_derivedRestriction (chartsMap e) J J' φ.hom
    exact paste_derived (zariskiSectionsIso e χ) (Functor.map_isIso Q sz) h₁ hψ h₃
      ((Q.map_comp _ _).symm.trans ((congrArg Q.map (IsIso.hom_inv_id_assoc sz (t ≫ s))).trans
        (Q.map_comp _ _)))

end Masullo.PartII.Chapter2.ChangeOfEnvelope
