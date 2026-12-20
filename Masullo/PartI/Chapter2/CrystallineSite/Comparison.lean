module

public import Masullo.PartI.Chapter2.CrystallineSite.Cohomology
public import Masullo.PartI.Chapter2.CrystallineSite.QuasiCoherent
public import Masullo.PartI.Chapter2.CrystallineSite.Zariski
public import Masullo.PartI.Chapter2.CrystallineSite.Witnesses
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Imports

/-!
# The natural multiplicative comparison of Theorem I.2.1.2.1 (Complete pp. 55–56)

* `specZ_joint`: a joint non-vacuity witness for the affine specialization of Theorem I.2.1.2.1 at
  `X = Spec(ℤ)`: a smooth `ℤ`-algebra `A ≠ 0` with `X ≅ Spec A`, a model of the affine rule, a
  quasi-coherent structure sheaf, and an object of the Zariski variant of the site with nonzero
  structure ring.
* `comparison_natural_mul`: the comparison of (I.2.1.2.1), natural in smooth schemes `X` and
  multiplicative. The cohomology of the site is the value at `X` of a functor `K` with values in the
  localized category of cosimplicial `ℋ`-algebras (in the derived category of `ℋ`-algebras, not only
  modules), `K(X)` being a homotopy limit of the diagram of the algebras `C_ℋ(A_U)` over the affine
  étale `U → X`. The additive comparison `cohomology_iso_affineRule` and `cohomology_affine` are
  consequences, since the evaluation `L` is a functor to modules.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals
  Masullo.Complete.Globalisation Masullo.ADII.Higher Masullo.ADII.Scholze
attribute [local instance] HasDerivedCategory.standard
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "D" => DerivedCategory ModH
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Wq" => RelativeAlgebra.weakEquivalences Habiro
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Aq" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Joint non-vacuity of the affine specialization at
`X = Spec(ℤ)`: there is a nonzero smooth `ℤ`-algebra `A` with `X ≅ Spec A` (the hypothesis of the
second line of (I.2.1.2.1)); the affine rule has a model (`ThreeValues`); the structure sheaf is a
quasi-coherent module; and the Zariski variant of the site has an object with nonzero structure ring. -/
theorem specZ_joint :
    (∃ A : SmoothZ, Nontrivial A.obj ∧ Nonempty (specZ.obj ≅ Spec A.obj)) ∧
    Nonempty (ThreeValues specZ) ∧
    IsQuasiCoherent (SheafOfModules.unit (ringSheaf specZ)) ∧
    ∃ Z : ZariskiCrisQ specZ,
      Nontrivial ((structureAlgebras specZ).obj (op ((zariskiInclusion specZ).obj Z))) := by
  let U := ChartSite.AffineEtale.whole (CommRingCat.of ℤ)
  obtain ⟨W, -, hi, -, -, hW⟩ := specZ_object (.mk 0) 1
  exact ⟨⟨(Descent.chartRings specZ).obj (op U), inferInstanceAs (Nontrivial ℤ),
    ⟨Iso.refl _⟩⟩, exists_threeValues _, isQuasiCoherent_unit,
    ⟨W, inferInstanceAs (IsOpenImmersion W.toT)⟩, hW⟩

open Comparison

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, both lines of (I.2.1.2.1), with its naturality in `X` and
its multiplicativity (the assertion on p. 55, TeX 3984, which the additive results in `Cohomology.lean`
do not state).

There are a functor `K` from the opposite of the smooth schemes to the localization of cosimplicial
`ℋ`-algebras at the weak equivalences, a functor `L` from this localization to the derived category of
`ℋ`-modules (the forgetful functor, `hL`), the comparison `s X : RΓ(Cris_q(X), O_{q,X}) ≅ L (K X)`, the
comparison `e X M` with the value `M.sections` of every injective model `M` of the affine rule, and the
projections `p X U : K X → C_ℋ(A_U)` to the chart algebras, such that:

* `K X` is a homotopy limit of the diagram of the algebras `C_ℋ(A_U)` over the affine étale `U → X`: the
  cone `c` has the universal property in the localized diagram category, `p` gives its evaluations;
* if `U → X` is an isomorphism, `p X U` is an isomorphism (second line of (I.2.1.2.1)); the comparison
  `C_ℋ(A) ≃ Tot(…)` goes through the completion unit of (I.1.6.4.1), p. 45, which is a quasi-isomorphism
  for every smooth `A`;
* `s`, `e` and `p` are compatible at every chart (the affine comparison is evaluation at the identity);
* the substitution rule: for `g : Y → X`, affine étale `U → X`, `V → Y` and a map `f : A_U → A_V` of
  chart algebras whose `Spec` covers `g` (`Spec f ≫ U.hom = V.hom ≫ g.hom`), the pullback `K g` followed
  by `p Y V` is `p X U` followed by `C_ℋ(f)`.

The additive comparisons `cohomology_iso_affineRule` and `cohomology_affine` of `Cohomology.lean` are
the underlying statements about modules, without naturality or multiplicativity. -/
theorem comparison_natural_mul :
    ∃ (K : SmSchᵒᵖ ⥤ (Wq).Localization)
      (L : (Wq).Localization ⥤ D) (hL : (Wq).Q ⋙ L ≅ Ev ⋙ DerivedCategory.Q)
      (s : ∀ X : SmSch, DerivedCategory.Plus.ι.obj (cohomology X) ≅ L.obj (K.obj (op X)))
      (e : ∀ (X : SmSch) (M : HyperModel ⊥ (chartRule X)),
        DerivedCategory.Plus.ι.obj (cohomology X) ≅ M.sections)
      (p : ∀ (X : SmSch) (U : X.obj.AffineEtale), K.obj (op X) ⟶
        (Wq).Q.obj ((Aq).obj ((Descent.chartRings X).obj (op U)))),
      (∀ X : SmSch, ∃ (P : CA) (i : (Wq).Q.obj P ≅ K.obj (op X)),
        IAlgebra.IsHomotopyLimit Wq (diagram X ⋙ (RelativeAlgebra.discrete Habiro).embed) P ∧
        let J := X.obj.AffineEtaleᵒᵖ
        let F := Descent.chartRings X ⋙ Aq
        let B := IAlgebra.diagramEquivalences Wq J
        let d := IAlgebra.derivedConst Wq J
        ∃ c : B.Q.obj ((Functor.const J).obj P) ⟶ B.Q.obj F,
          (∀ T : CA, Function.Bijective (fun f : (Wq).Q.obj T ⟶ (Wq).Q.obj P =>
            d.map f ≫ eqToHom (Functor.congr_obj
              (Localization.Construction.fac _ (IAlgebra.const_inverts Wq J)) P) ≫ c)) ∧
          ∀ U : X.obj.AffineEtale,
            ∃ (E : B.Localization ⥤ (Wq).Localization)
              (h : B.Q ⋙ E ≅ (evaluation J CA).obj (op U) ⋙ (Wq).Q),
              i.hom ≫ p X U = h.inv.app ((Functor.const J).obj P) ≫ E.map c ≫ h.hom.app F) ∧
      (∀ (X : SmSch) (U : X.obj.AffineEtale), IsIso U.hom → IsIso (p X U)) ∧
      (∀ A : SmoothZ, QuasiIso (habiroCohomologyComplexUnit.app A)) ∧
      (∀ (X : SmSch) (U : X.obj.AffineEtale) (M : HyperModel ⊥ (chartRule X)),
        let A := (Descent.chartRings X).obj (op U)
        (s X).hom ≫ L.map (p X U) ≫ hL.hom.app ((Aq).obj A) ≫
          DerivedCategory.Q.map ((RelativeAlgebra.toAlternating Habiro).app
            ((Hab.commonFunctor habiroData).obj A)) ≫
          DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A) ≫
          DerivedCategory.Q.map (M.unit.app (op U)) =
        (e X M).hom ≫ DerivedCategory.Q.map (limit.π M.val (op U))) ∧
      ∀ (X Y : SmSch) (g : Y ⟶ X) (U : X.obj.AffineEtale) (V : Y.obj.AffineEtale)
        (f : (Descent.chartRings X).obj (op U) ⟶ (Descent.chartRings Y).obj (op V)),
        Spec.map f.hom ≫ U.hom = V.hom ≫ g.hom →
        K.map g.op ≫ p Y V = p X U ≫ (Wq).Q.map ((Aq).map f) := by
  classical
  obtain ⟨L, ⟨hL⟩⟩ := forgetful
  let P := globalAlgebra
  let K := Descent.smoothSchemes.ι.op ⋙ P ⋙ (Wq).Q
  choose t ht using fun (X : SmSch) (M : HyperModel ⊥ (chartRule X)) =>
    sections_iso P X affineMap affineMap_weak hL M (chart_descent X)
  let T (X : SmSch) := (exists_threeValues X).some
  let s (X : SmSch) : DerivedCategory.Plus.ι.obj (cohomology X) ≅ L.obj (K.obj (op X)) :=
    (cohomology_iso_affineRule X (T X).site).some ≪≫ (t X (T X).site).symm
  refine ⟨K, L, hL, s, fun X M => s X ≪≫ t X M,
    fun X => projection P X affineMap affineMap_weak, ?_,
    fun X => projection_iso P X affineMap affineMap_weak, actual_unit, ?_,
    fun X Y g => projection_pair P X affineMap affineMap_weak Y g⟩
  · intro X
    have ha : IAlgebra.diagramEquivalences (Wq) X.obj.AffineEtaleᵒᵖ
        (Functor.whiskerLeft (Descent.chartRings X) affineMap) := fun _ => affineMap_weak _
    obtain ⟨h, c, hc, hp⟩ := transportCone Wq (restrict P X) (chart_limit X) _ ha
    refine ⟨P.obj (op X.obj), Iso.refl _, finite_limit X _ h, c, hc, ?_⟩
    intro U
    obtain ⟨E, e, he⟩ := hp (op U)
    exact ⟨E, e, (Category.id_comp _).trans he⟩
  · intro X U M
    exact (congrArg ((s X).hom ≫ ·) (ht X M U)).trans (Category.assoc _ _ _).symm

end Masullo.Complete.CrystallineSite
