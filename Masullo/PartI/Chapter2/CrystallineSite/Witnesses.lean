module

public import Masullo.PartI.Chapter2.CrystallineSite.Zariski
public import Masullo.PartI.Chapter2.Globalisation.Failure

/-!
# The site `Cris_q(X)` for `X = Spec(ℤ)` and `X = Spec(ℤ[1/2])`

Non-vacuity witnesses for Complete Definition I.2.1.1.1 and Theorem I.2.1.2.1: every affine étale
`U → X` occurs in the site with any precision and degree, and if `A_U ≠ 0` the rings
`B^a_{U,V,r}` and the closed subscheme `U` are nonzero.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {X : SmSch}

/-- Every affine étale `U → X` has a finite generating set, so it occurs as the chart of a pair
`(U, V)`. -/
theorem exists_label (U : X.obj.AffineEtale) :
    ∃ ℓ : Label (etaleRings X), Nonempty (labelChart ℓ ≅ U) := by
  let E := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  let c := E.functor.obj (op U)
  obtain ⟨V⟩ := (generatingSets_filtered ((etaleRings X).obj c)).nonempty
  exact ⟨⟨c, V⟩, ⟨(E.unitIso.app (op U)).unop⟩⟩

/-- If `A_U` is nonzero, so is `B^a_{U,V,r}`: the augmentation at `q = 1` maps it to `A_U`. -/
theorem ring_nontrivial (i : Index (etaleRings X)) (h : Nontrivial (affineChart i).left.unop) :
    Nontrivial i.ring :=
  haveI : Nontrivial ((etaleRings X).obj i.chart.label.chart).obj := h
  i.augmentation.domain_nontrivial

/-- Non-vacuity for Definition I.2.1.1.1: for an affine étale `U → X` with `A_U ≠ 0`, every degree `a`
and every precision `r`, there is an object `W = T_i` of `Cris_q(X)` with `i = (U', V, a, r)` and
`U' ≅ U` over `X`, on which the structure sheaf is nonzero. -/
theorem exists_object (U : X.obj.AffineEtale) (hU : Nontrivial U.left.unop) (a : SimplexCategory)
    (r : ℕ+) : ∃ W : CrisQ X, Nonempty (affineChart W.idx ≅ U) ∧ W.idx.a = a ∧ W.idx.chart.r = r ∧
      IsIso W.toT ∧ Nontrivial ((structureAlgebras X).obj (op W)) := by
  obtain ⟨ℓ, ⟨e⟩⟩ := exists_label U
  let i : Index (etaleRings X) := ⟨⟨ℓ, r⟩, a⟩
  have h : Nontrivial (affineChart i).left.unop := e.inv.left.unop.hom.domain_nontrivial
  exact ⟨ChartSite.EtaleChart.whole (diagram X) i.toTower, ⟨e⟩, rfl, rfl,
    inferInstanceAs (IsIso (𝟙 (Spec _))), ring_nontrivial i h⟩

/-- For an affine étale `U → X` which is an isomorphism, a pair `(U, V)` with `U → X` an isomorphism, as
in `labelProjection_isIso`. -/
theorem exists_label_isIso (U : X.obj.AffineEtale) (hU : IsIso U.hom) :
    ∃ ℓ : Label (etaleRings X), IsIso (labelChart ℓ).hom := by
  obtain ⟨ℓ, ⟨e⟩⟩ := exists_label U
  refine ⟨ℓ, ?_⟩
  have h1 : IsIso e.hom.left.unop :=
    ⟨e.inv.left.unop, congrArg (fun m : U ⟶ U => m.left.unop) e.inv_hom_id,
      congrArg (fun m : labelChart ℓ ⟶ labelChart ℓ => m.left.unop) e.hom_inv_id⟩
  have h2 := ChartSite.EtaleChart.affineEtale_w e.hom
  rw [← h2]
  infer_instance

/-- The scheme `Spec(ℤ)` is smooth over `ℤ`. -/
theorem smooth_specZ : Descent.smoothSchemes (Spec (CommRingCat.of ℤ)) := by
  show Smooth (specZIsTerminal.from _)
  rw [show specZIsTerminal.from (Spec (CommRingCat.of ℤ)) = 𝟙 _ from specZIsTerminal.hom_ext _ _]
  infer_instance

/-- Paper: Complete §I.2.1.1, p. 54. The scheme `X = Spec(ℤ)`. -/
@[expose] def specZ : SmSch := ⟨Spec (CommRingCat.of ℤ), smooth_specZ⟩

/-- Non-vacuity for Definition I.2.1.1.1 at `X = Spec(ℤ)`: in every degree and precision there is an
object over `U ≅ X` with nonzero structure ring, where `U` is the whole chart
`ChartSite.AffineEtale.whole ℤ`. -/
theorem specZ_object (a : SimplexCategory) (r : ℕ+) :
    ∃ W : CrisQ specZ,
      Nonempty (affineChart W.idx ≅ ChartSite.AffineEtale.whole (CommRingCat.of ℤ)) ∧
      IsIso W.toT ∧ W.idx.a = a ∧ W.idx.chart.r = r ∧
      Nontrivial ((structureAlgebras specZ).obj (op W)) := by
  obtain ⟨W, hi, h1, h2, h3, h4⟩ := exists_object (X := specZ)
    (ChartSite.AffineEtale.whole (CommRingCat.of ℤ)) (inferInstanceAs (Nontrivial ℤ)) a r
  exact ⟨W, hi, h3, h1, h2, h4⟩

/-- Joint non-vacuity for Definition I.2.1.1.1 and Theorem I.2.1.2.1 at `X = Spec(ℤ[1/2])`, the scheme of
Proposition I.2.3.4.1: there are objects over `X` with nonzero structure ring, the structure sheaf is
a quasi-coherent module, and there is a pair `(U, V)` with `U → X` an isomorphism. -/
theorem halfLine_witness (a : SimplexCategory) (r : ℕ+) :
    (∃ W : CrisQ Globalisation.halfLine, IsIso W.toT ∧ W.idx.a = a ∧ W.idx.chart.r = r ∧
      Nontrivial ((structureAlgebras Globalisation.halfLine).obj (op W))) ∧
    IsQuasiCoherent (SheafOfModules.unit (ringSheaf Globalisation.halfLine)) ∧
    ∃ ℓ : Label (etaleRings Globalisation.halfLine), IsIso (labelChart ℓ).hom := by
  have h : Nontrivial (Localization.Away (2 : ℤ)) :=
    (IsLocalization.Away.lift (S := Localization.Away (2 : ℤ)) (2 : ℤ) (g := Int.castRingHom ℚ)
      (by norm_num)).domain_nontrivial
  let U : Globalisation.halfLine.obj.AffineEtale :=
    ChartSite.AffineEtale.whole (CommRingCat.of (Localization.Away (2 : ℤ)))
  obtain ⟨W, -, h1, h2, h3, h4⟩ := exists_object U h a r
  exact ⟨⟨W, h3, h1, h2, h4⟩, isQuasiCoherent_unit,
    exists_label_isIso U (inferInstanceAs (IsIso (𝟙 (Spec _))))⟩

end Masullo.Complete.CrystallineSite
