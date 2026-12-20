module

public import Masullo.PartI.Chapter2.CrystallineSite.AlgebraSheaf
public import Masullo.PartI.Chapter2.CrystallineSite.Diagram
public import Masullo.PartI.Chapter2.Crystals
import Masullo.PartI.Chapter2.CrystallineSite.Affine_Imports

/-!
# The small model `CrisAffine R` of the `q`-crystalline site

The category `Crystals.CrisAffine R` of §I.2.2.1 uses a small model of the affine étale charts of each
`T_i`. It is equivalent to the category of étale charts over the diagram of `ℋ`-algebras
`chartAlgebras R` (`crisAffineEquivalence`). Transporting the topology and the structure sheaf gives

* `crisTopology R`, a Grothendieck topology on `CrisAffine R`, which is the chart topology in the sense
  of `isChartTopology` (`crisTopology_isChartTopology`);
* `crisSheaf R`, a presheaf of `ℋ`-algebras with underlying rings `siteRings R` and scalars read off from
  `ℋ → S/(a_r)` (`crisSheaf_scalar`), which is a sheaf (`crisSheaf_isSheaf`).

These are the topology and the `ℋ`-algebra structure asked for in
`Globalisation.site_sections_H` and `crystals_site_comparison`.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-! ### The equivalence -/

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55. An object of `CrisAffine R` as an étale chart over
the diagram of `ℋ`-algebras: the same index `i = (U, V, a, r)` and the same étale map `W → T_i`. -/
@[expose] def CrisAffine.toChart (X : CrisAffine R) : ChartSite.EtaleChart (chartAlgebras R) :=
  ⟨X.i.toTower, X.chart⟩

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55. The comparison functor from the small model
`CrisAffine R` to the category of étale charts over the diagram of `ℋ`-algebras. -/
@[expose] def crisAffineFunctor : CrisAffine R ⥤ ChartSite.EtaleChart (chartAlgebras R) where
  obj X := X.toChart
  map f := ⟨Index.toTowerMap f.base, f.ring, f.over⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R} in
/-- The map of `CrisAffine R` underlying a map of étale charts. -/
@[expose] def CrisAffine.ofChartMap {X Z : CrisAffine R}
    (g : (crisAffineFunctor R).obj X ⟶ (crisAffineFunctor R).obj Z) : X ⟶ Z :=
  ⟨Index.ofTowerMap g.indices, g.pullback, g.w⟩

/-- The comparison functor is fully faithful. -/
@[expose] def crisAffineFullyFaithful : (crisAffineFunctor R).FullyFaithful where
  preimage g := CrisAffine.ofChartMap g
  map_preimage _ := rfl
  preimage_map _ := rfl

instance instFullCrisAffine : (crisAffineFunctor R).Full := (crisAffineFullyFaithful R).full

instance instFaithfulCrisAffine : (crisAffineFunctor R).Faithful :=
  (crisAffineFullyFaithful R).faithful

/-- Every affine étale `T_i`-scheme occurs, up to isomorphism, in the small model. -/
instance instEssSurjCrisAffine : (crisAffineFunctor R).EssSurj where
  mem_essImage Y := by
    let i : Index R := ⟨⟨Y.index.1.1, OrderDual.ofDual Y.index.2⟩, Y.index.1.2⟩
    let W : (Spec i.ring).AffineEtale := Y.W
    let E := equivSmallModel.{0} (Spec i.ring).AffineEtale
    exact ⟨⟨i, some (E.functor.obj W)⟩,
      ⟨(ChartSite.EtaleChart.atIndex (chartAlgebras R) Y.index).mapIso (E.unitIso.app W).symm⟩⟩

instance instIsEquivalenceCrisAffine : (crisAffineFunctor R).IsEquivalence where

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55. The category `CrisAffine R` of §I.2.2.1 is
equivalent to the category of étale charts over the diagram of `ℋ`-algebras `B^a_{U,V,r}`. -/
@[expose] def crisAffineEquivalence :
    CrisAffine R ≌ ChartSite.EtaleChart (chartAlgebras R) :=
  (crisAffineFunctor R).asEquivalence

/-- The functor of the equivalence is the comparison functor. -/
theorem crisAffineEquivalence_functor :
    (crisAffineEquivalence R).functor = crisAffineFunctor R := by rfl

/-! ### The topology -/

private theorem qsite_spec_inv_comp {T : Scheme.{0}} {W V X : T.AffineEtale} (t : W ≅ V)
    (v : V ⟶ X) :
    Spec.map t.inv.left.unop ≫ Spec.map (t.hom ≫ v).left.unop = Spec.map v.left.unop := by
  rw [← Spec.map_comp]
  exact congrArg (fun w : V ⟶ X => Spec.map w.left.unop) (t.inv_hom_id_assoc v)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The topology of the site on the small model
`CrisAffine R`: "a covering at `i` consists of a jointly surjective family of étale morphisms
`W_α → W` with index map the identity of `i`". See `crisTopology_isChartTopology`. -/
@[expose] def crisTopology : GrothendieckTopology (CrisAffine R) :=
  (crisAffineFunctor R).inducedTopology (ChartSite.EtaleChart.topology (chartAlgebras R))

/-- A sieve is covering on the small model if it generates a covering of étale charts. -/
theorem mem_crisTopology (X : CrisAffine R) (s : Sieve X) :
    s ∈ crisTopology R X ↔ s.functorPushforward (crisAffineFunctor R) ∈
      ChartSite.EtaleChart.topology (chartAlgebras R) ((crisAffineFunctor R).obj X) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ s

/-- The small model is a dense subsite, so it has the same sheaves. -/
instance instIsDenseSubsiteCrisAffine : (crisAffineFunctor R).IsDenseSubsite (crisTopology R)
    (ChartSite.EtaleChart.topology (chartAlgebras R)) :=
  inferInstanceAs ((crisAffineFunctor R).IsDenseSubsite
    ((crisAffineFunctor R).inducedTopology _) _)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The topology `crisTopology R` is the chart topology: a
sieve covers `(i, W)` exactly when its members with index map the identity of `i` are jointly
surjective onto `W`. -/
theorem crisTopology_isChartTopology : isChartTopology R (crisTopology R) := by
  intro X s
  rw [mem_crisTopology, ChartSite.EtaleChart.mem_topology]
  constructor
  · intro h x
    obtain ⟨W, v, hv, hx⟩ := h x
    let E := equivSmallModel.{0} (Spec X.i.ring).AffineEtale
    let V : (Spec X.i.ring).AffineEtale := W
    let Z : CrisAffine R := ⟨X.i, some (E.functor.obj V)⟩
    let t : Z.chart ≅ V := (E.unitIso.app V).symm
    let f : Z ⟶ X := CrisAffine.ofChartMap
      ((ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map (t.hom ≫ v))
    obtain ⟨z, hz⟩ := hx
    refine ⟨Z, rfl, f, rfl, ?_, Spec.map t.inv.left.unop z, ?_⟩
    · have h1 : (crisAffineFunctor R).map f =
          (ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map t.hom ≫
            ((crisAffineFunctor R).obj X).vertical v :=
        (ChartSite.EtaleChart.atIndex (chartAlgebras R) X.i.toTower).map_comp t.hom v
      have h2 : s.functorPushforward (crisAffineFunctor R) ((crisAffineFunctor R).map f) := by
        rw [h1]
        exact Sieve.downward_closed _ hv _
      have h3 := (Sieve.fullyFaithfulFunctorGaloisCoinsertion (crisAffineFunctor R) X).u_l_eq s
      rw [← h3]
      exact h2
    · refine Eq.trans ?_ hz
      exact congrArg (fun w => w.base z) (qsite_spec_inv_comp t v)
  · intro h x
    obtain ⟨⟨i, w⟩, e, f, hf, hs, z, hz⟩ := h x
    obtain rfl : i = X.i := e
    have ho := f.over
    rw [show f.base = 𝟙 X.i from hf, Index.ringMap_id, Spec.map_id] at ho
    refine ⟨(⟨X.i, w⟩ : CrisAffine R).chart, MorphismProperty.CostructuredArrow.homMk f.ring.op
      trivial (ho.trans (Category.comp_id _)), ?_, z, hz⟩
    let F := crisAffineFunctor R
    have hm : ∀ g : F.obj ⟨X.i, w⟩ ⟶ F.obj X, F.map f = g → s.functorPushforward F g := by
      rintro _ rfl
      exact Sieve.image_mem_functorPushforward F s hs
    exact hm _ (ChartSite.EtaleChart.Hom.ext (congrArg Index.toTowerMap hf) rfl)

/-! ### The structure sheaf -/

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.5). The structure sheaf
`O_{q,X}(W) = Γ(W, O_W)` on the small model `CrisAffine R`, as a presheaf of `ℋ`-algebras. It is a
sheaf by `crisSheaf_isSheaf`. -/
@[expose] def crisSheaf : (CrisAffine R)ᵒᵖ ⥤ CommAlgCat.{0} Habiro :=
  (crisAffineFunctor R).op ⋙ ChartSite.EtaleChart.algebraSections (chartAlgebras R)

/-- The rings underlying `crisSheaf R` are the structure rings `siteRings R` of §I.2.2.1. -/
@[expose] def crisSheafRings :
    crisSheaf R ⋙ forget₂ (CommAlgCat.{0} Habiro) CommRingCat.{0} ≅ siteRings R :=
  Iso.refl _

/-- The identification of the underlying rings is the identity on `Γ(W, O_W)`. -/
theorem crisSheafRings_apply (X : CrisAffine R) (x : X.chart.left.unop) :
    ((crisSheafRings R).hom.app (op X)).hom x = x := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55 ("a sheaf of `ℋ`-algebras"). The scalar `x ∈ ℋ` acts on
`Γ(W, O_W)`, for `W` étale over `T_i` with `i = (U, V, a, r)`, as the image of any `s ∈ S` with the same
residue in `S/(a_r)`. -/
theorem crisSheaf_scalar (X : CrisAffine R) (x : Habiro) (s : S)
    (h : proj X.i.chart.r.val x = Ideal.Quotient.mk _ s) :
    ((crisSheafRings R).hom.app (op X)).hom (algebraMap Habiro ((crisSheaf R).obj (op X)) x) =
      (Spec.preimage X.chart.hom).hom (X.i.res (algebraMap _ _ (algebraMap S
        (MvPolynomial (Fin ((X.i.a.len + 1) * X.i.chart.label.generators.val.card)) S) s))) :=
  congrArg (fun t => (Spec.preimage X.chart.hom).hom t)
    ((X.i.scalar_of_proj h).trans (X.i.scalarS_apply s))

/-- Paper: Complete §I.2.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": the descent condition on the small model, on underlying `ℋ`-modules. -/
theorem crisSheaf_isSheaf : Presheaf.IsSheaf (crisTopology R)
    (crisSheaf R ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
      forget₂ _ (ModuleCat.{0} Habiro)) :=
  (crisAffineFunctor R).op_comp_isSheaf (crisTopology R)
    (ChartSite.EtaleChart.topology (chartAlgebras R))
    ⟨_, ChartSite.EtaleChart.algebraModules_isSheaf (chartAlgebras R)⟩

/-- Paper: Complete §I.2.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": the presheaf of `ℋ`-algebras `crisSheaf R` itself satisfies the sheaf condition for
`crisTopology R`. -/
theorem crisSheaf_isSheaf_algebras : Presheaf.IsSheaf (crisTopology R) (crisSheaf R) :=
  (crisAffineFunctor R).op_comp_isSheaf (crisTopology R)
    (ChartSite.EtaleChart.topology (chartAlgebras R))
    ⟨_, ChartSite.EtaleChart.algebraSections_isSheaf (chartAlgebras R)⟩

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55, and Theorem I.2.1.2.1, p. 55. On the small model
`CrisAffine R` there are a topology and a structure sheaf of `ℋ`-algebras with the properties required in
`Globalisation.site_sections_H`: the topology is the chart topology, the underlying rings are
`siteRings R`, and `x ∈ ℋ` acts through its residue in `S/(a_r)`. -/
theorem crisAffine_site :
    isChartTopology R (crisTopology R) ∧
    (∀ (X : CrisAffine R) (x : Habiro) (s : S),
      proj X.i.chart.r.val x = Ideal.Quotient.mk _ s →
      ((crisSheafRings R).hom.app (op X)).hom (algebraMap Habiro ((crisSheaf R).obj (op X)) x) =
        (Spec.preimage X.chart.hom).hom (X.i.res (algebraMap _ _ (algebraMap S
          (MvPolynomial (Fin ((X.i.a.len + 1) * X.i.chart.label.generators.val.card)) S) s)))) ∧
    Presheaf.IsSheaf (crisTopology R)
      (crisSheaf R ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
        forget₂ _ (ModuleCat.{0} Habiro)) :=
  ⟨crisTopology_isChartTopology R, crisSheaf_scalar R, crisSheaf_isSheaf R⟩

end Masullo.Complete.Crystals
