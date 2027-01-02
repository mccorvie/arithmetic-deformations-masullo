module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Arrows
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Intrinsic
public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Thickenings

/-! # The affine crystalline comparison preserves products

Complete, Theorem II.2.3.2.1, pp. 166–167. For an `I`-crystalline normalized prism and a smooth
`A₀`-algebra `R` the equivalences (II.2.3.2.1)

`C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀ ≅ RΓ((Spec R/A₀)_cris, 𝒪_cris) ≅ Ω^•_{R/A₀}`

carry the products of normalized cochains to the cup product `siteCup` of the small crystalline site
of `Spec R`, and the latter to the wedge product. Here the third term is the object
`crystallineModules` of the site itself, and `siteCup` is defined by composition of
`𝒪_cris`-linear maps, without reference to cochains.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open FactorialNerve
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

section Products

variable {S : Type u} [CommRing S]

/-- The inverse of a product preserving isomorphism preserves products. -/
theorem preservesCup_inv {X Y : DerivedCategory (ModuleCat.{u + 1} S)} {a : X ⟶ Y} (ha : IsIso a)
    {p : CohomologyProduct X} {r : CohomologyProduct Y} (h : PreservesCup a p r) :
    PreservesCup (inv a) r p := by
  refine cup_cancel h ?_
  rw [IsIso.inv_hom_id]
  intro i j x y
  simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- In degree zero the product of cochains is the product of functions. -/
theorem zerothCocycle_cup (E : CosimplicialObject (CommAlgCat.{u + 1} S))
    (α β : (cohomologyAt 0).obj (representedBy.obj (algebraCochains.obj E))) :
    (zerothCocycle (algebraCochains.obj E)).hom ((alternatingProduct E).cup 0 0 α β) =
      (show E.obj ⦋0⦌ from (zerothCocycle _).hom α) *
        (show E.obj ⦋0⦌ from (zerothCocycle _).hom β) := by
  obtain ⟨x, hx⟩ := exists_hasClass _ α
  obtain ⟨y, hy⟩ := exists_hasClass _ β
  rw [zerothCocycle_of_hasClass _ hx, zerothCocycle_of_hasClass _ hy]
  refine (zerothCocycle_of_hasClass _ ((alternatingProduct E).hasClass_cup hx hy)).trans ?_
  have h (a : ℕ) (ha : a + 0 ≤ 0) : SimplexCategory.subinterval a 0 ha = 𝟙 ⦋0⦌ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  refine (frontBack_apply E rfl x y).trans ?_
  rw [h, E.map_id]
  rfl

end Products

section Affine

variable {B : Type u} [CommRing B] (R : SmoothAlgebra B)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The comparison of the derived sections over
thickenings under `R` with the crystalline cohomology of the small site of `Spec R`: restrict
cochains along the functor from objects of the site to thickenings, and map them to an injective
resolution of `𝒪_cris` by `𝒪_cris`-modules. -/
@[expose] def affineToSite : (crystallineDiagram B).obj R ⟶ DerivedCategory.Plus.ι.obj
    (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B R.ring)))) :=
  representedBy.map (algebraCochains.map (restrictChains R.ring)) ≫
    cochainsToSite (structureMap R.ring)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The derived sections over thickenings are the
crystalline cohomology of the small site. -/
theorem affineToSite_isIso : IsIso (affineToSite R) :=
  IsIso.comp_isIso' (isIso_representedBy _ (restrictChains_quasiIso R.ring))
    (cochainsToSite_isIso _)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. The comparison `affineToSite` as an
isomorphism. -/
@[expose] def affineSiteIso : (crystallineDiagram B).obj R ≅ DerivedCategory.Plus.ι.obj
    (crystallineModules (Spec.map (CommRingCat.ofHom (algebraMap B R.ring)))) :=
  @asIso _ _ _ _ (affineToSite R) (affineToSite_isIso R)

theorem affineSiteIso_hom : (affineSiteIso R).hom = affineToSite R := by rfl

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The product of crystalline cochains is the cup
product of the small crystalline site. -/
theorem preservesCup_affineToSite : PreservesCup (affineToSite R) (crystallineCup R)
    (siteCup (Spec.map (CommRingCat.ofHom (algebraMap B R.ring)))) :=
  cup_comp (cup_of_mul (multiplicative_map (restrictChains R.ring)))
    (preservesCup_cochainsToSite (structureMap R.ring))

end Affine

section Comparison

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167, the products in (II.2.3.2.1). For an
`I`-crystalline normalized prism there are isomorphisms of functors `e` and `d` of the smooth
`A₀`-algebra `R`, which on every presentation are given by evaluation on thickenings
(`presentationToCrystalline`) and by the comparison with forms (`presentationToForms`), and which are
determined by this (`named_unique`). The isomorphisms

`C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀ → RΓ((Spec R/A₀)_cris, 𝒪_cris) → Ω^•_{R/A₀}`

given by `reducedUnit`, by `e` followed by `affineSiteIso R`, and by the inverse of `affineSiteIso R`
followed by `d`, preserve the products on cohomology in all degrees `i, j ≥ 0`. The products are the
cup product of normalized cochains, the product induced on the colimit over `V`, the cup product
`siteCup` of the small crystalline site, and the wedge product. On `H⁰` the composite is evaluation
on the diagonal. -/
theorem affine_comparison_preservesCup (hc : G.IsICrystalline) :
    ∃ (e : reducedAffine N k ≅ crystallineDiagram (A ⧸ G.I))
      (d : crystallineDiagram (A ⧸ G.I) ≅ formsDiagram (A ⧸ G.I)),
      (∀ V, (reducedUnit N k).app V ≫ (e.app V.R ≪≫ affineSiteIso V.R).hom =
        presentationToCrystalline N k V hc ≫ affineToSite V.R) ∧
      (∀ V, (reducedUnit N k).app V ≫ (e.app V.R ≪≫ affineSiteIso V.R).hom ≫
        ((affineSiteIso V.R).symm ≪≫ d.app V.R).hom = presentationToForms N k V hc) ∧
      (∀ V, IsIso ((reducedUnit N k).app V)) ∧
      (∀ V, PreservesCup ((reducedUnit N k).app V) (presentationCup N k V hc)
        (affineCup N k hc V.R)) ∧
      (∀ V, PreservesCup ((reducedUnit N k).app V ≫ (e.app V.R ≪≫ affineSiteIso V.R).hom)
        (presentationCup N k V hc)
          (siteCup (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) V.R.ring))))) ∧
      (∀ R, PreservesCup (e.app R ≪≫ affineSiteIso R).hom (affineCup N k hc R)
        (siteCup (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring))))) ∧
      (∀ R, PreservesCup ((affineSiteIso R).symm ≪≫ d.app R).hom
        (siteCup (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring)))) (wedgeCup R)) ∧
      ∀ V, (cohomologyAt 0).map ((reducedUnit N k).app V ≫
          (e.app V.R ≪≫ affineSiteIso V.R).hom ≫ ((affineSiteIso V.R).symm ≪≫ d.app V.R).hom) ≫
            closedFunctions V.R = diagonalFunctions N k V := by
  obtain ⟨-, -, hu, huc, -⟩ := fac_classical_natural N k hc
  obtain ⟨e, d, he, hd⟩ := exists_named N k hc
  have hs (R) : PreservesCup (e.app R ≪≫ affineSiteIso R).hom (affineCup N k hc R)
      (siteCup (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring)))) :=
    cup_comp (preservesCup_named N k hc e he R) (preservesCup_affineToSite R)
  have hf (V) : (reducedUnit N k).app V ≫ (e.app V.R ≪≫ affineSiteIso V.R).hom ≫
      ((affineSiteIso V.R).symm ≪≫ d.app V.R).hom = presentationToForms N k V hc := by
    have h : (e.app V.R ≪≫ affineSiteIso V.R).hom ≫ ((affineSiteIso V.R).symm ≪≫ d.app V.R).hom =
        e.hom.app V.R ≫ d.hom.app V.R :=
      (Category.assoc _ _ _).trans (congrArg ((e.app V.R).hom ≫ ·)
        ((affineSiteIso V.R).hom_inv_id_assoc _))
    exact (congrArg ((reducedUnit N k).app V ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d.hom.app V.R) (he V)).trans (hd V)))
  refine ⟨e, d, fun V => ?_, hf, hu, huc, fun V => cup_comp (huc V) (hs V.R), hs, fun R => ?_,
    fun V => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ affineToSite V.R) (he V))
  · refine cup_comp ?_ (preservesCup_named_forms N k hc d hd R)
    have hi := affineToSite_isIso R
    have h : (affineSiteIso R).inv = inv (affineToSite R) := (IsIso.inv_eq_of_hom_inv_id
      (affineSiteIso R).hom_inv_id).symm
    exact (congrArg (fun t => PreservesCup t _ _) h).mpr
      (preservesCup_inv hi (preservesCup_affineToSite R))
  · exact (congrArg (fun t => (cohomologyAt 0).map t ≫ closedFunctions V.R) (hf V)).trans
      (presentationToForms_zero N k V hc)

end Comparison

end Masullo.PartII.Chapter2.AffineCup
