module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Diagram
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Complete, Part II, §II.3.1.3, p. 176.

The rings of the affine étale charts of a smooth `A₀`-scheme `X`, as smooth `A₀`-algebras: the
presheaf `U = Spec R ↦ R` on the small affine étale site along which the hypersheaf
`𝒞_{H_A,D}` of (II.3.1.3.3) is formed. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory AlgebraicGeometry Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (π : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete §II.3.1.3, p. 176. The structure map `A₀ → Γ(U)` of an affine étale chart
over a scheme `X` above `Spec A₀`. -/
@[expose] def chartHom (U : X.AffineEtale) : CommRingCat.of (A ⧸ G.I) ⟶ U.left.unop :=
  (Scheme.Spec.preimage (U.hom ≫ π)).unop

/-- Paper: Complete §II.3.1.3, p. 176. The chart structure map induces the composite
`Spec Γ(U) → X → Spec A₀`. -/
theorem chartHom_spec (U : X.AffineEtale) :
    Spec.map (chartHom π U) = U.hom ≫ π :=
  Scheme.Spec.map_preimage _

/-- Paper: Complete §II.3.1.3, p. 176. The `A₀`-algebra structure on the ring of an affine étale
chart. -/
@[expose, instance_reducible] def chartAlgebra (U : X.AffineEtale) : Algebra (A ⧸ G.I) U.left.unop :=
  (chartHom π U).hom.toAlgebra

/-- Paper: Complete §II.3.1.3, p. 176. An affine étale chart of a smooth `A₀`-scheme is a smooth
`A₀`-algebra, since étale maps are smooth and smooth maps compose. -/
theorem chartSmooth [Smooth π] (U : X.AffineEtale) :
    letI := chartAlgebra π U
    Algebra.Smooth (A ⧸ G.I) U.left.unop := by
  have : Etale U.hom := U.prop
  have h0 : Smooth (U.hom ≫ π) := inferInstance
  have h1 : Smooth (Spec.map (chartHom π U)) := by
    rw [chartHom_spec]
    exact h0
  exact (HasRingHomProperty.Spec_iff.mp h1).toAlgebra

/-- Paper: Complete §II.3.1.3, p. 176. The structure map of the chart algebra. -/
theorem chartAlgebra_algebraMap (U : X.AffineEtale) :
    letI := chartAlgebra π U
    algebraMap (A ⧸ G.I) U.left.unop = (chartHom π U).hom := by rfl

/-- Paper: Complete §II.3.1.3, p. 176. A map of charts commutes with the structure maps. -/
theorem chartHom_naturality {U V : X.AffineEtale} (g : U ⟶ V) :
    chartHom π U = chartHom π V ≫ g.left.unop := by
  have hw : Scheme.Spec.map g.left ≫ V.hom = U.hom := g.w
  have h : Scheme.Spec.map (chartHom π U).op =
      Scheme.Spec.map (chartHom π V ≫ g.left.unop).op := by
    show Spec.map (chartHom π U) = Spec.map (chartHom π V ≫ g.left.unop)
    rw [Spec.map_comp, chartHom_spec, chartHom_spec]
    show U.hom ≫ π = Scheme.Spec.map g.left ≫ V.hom ≫ π
    rw [← Category.assoc, hw]
  exact Quiver.Hom.op_inj (Scheme.Spec.map_injective h)

/-- The ring of an affine étale chart over `X`, as a smooth `A₀`-algebra, contravariantly in the
chart. -/
@[expose] def chartAlg [Smooth π] : (X.AffineEtale)ᵒᵖ ⥤ SmoothAlg G where
  obj U := letI := chartAlgebra π U.unop
    ⟨CommAlgCat.of (A ⧸ G.I) U.unop.left.unop, chartSmooth π U.unop⟩
  map {U V} g := letI := chartAlgebra π U.unop
    letI := chartAlgebra π V.unop
    ObjectProperty.homMk (CommAlgCat.ofHom
      { toRingHom := (g.unop.left.unop).hom
        commutes' := fun r => congrArg (fun φ : CommRingCat.of (A ⧸ G.I) ⟶ _ => φ.hom r)
          (chartHom_naturality π g.unop).symm })
  map_id U := by
    let := chartAlgebra π U.unop
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun _ => rfl
  map_comp {U V W} f g := by
    let := chartAlgebra π U.unop
    let := chartAlgebra π V.unop
    let := chartAlgebra π W.unop
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun _ => rfl

/-- Paper: Complete §II.3.1.3, p. 176. The value of the presheaf of chart algebras. -/
theorem chartAlg_obj [Smooth π] (U : (X.AffineEtale)ᵒᵖ) :
    letI := chartAlgebra π U.unop
    (chartAlg π).obj U = ⟨CommAlgCat.of (A ⧸ G.I) U.unop.left.unop, chartSmooth π U.unop⟩ := by
  rfl

/-- Paper: Complete §II.3.1.3, p. 176. The restriction map of the presheaf of chart algebras is
the ring map of the chart arrow. -/
theorem chartAlg_map [Smooth π] {U V : (X.AffineEtale)ᵒᵖ} (g : U ⟶ V) (x : U.unop.left.unop) :
    ((chartAlg π).map g).hom.hom x = (g.unop.left.unop).hom x := by rfl

end Masullo.PartII.Chapter3.UncompletedHodgeTate
