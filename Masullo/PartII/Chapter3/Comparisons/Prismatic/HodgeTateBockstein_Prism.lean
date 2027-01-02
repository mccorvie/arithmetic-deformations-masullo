module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cohomology

/-!
# The conormal triangle of a bounded prism

Complete, Theorem II.3.8.3.1, pp. 209–210. The triangle of sheaf complexes attached to
`I/I² → B/I² → B/I` for the ideal `I` of a bounded prism. Its middle term is the first-order
thickening `thickenedSheaf X 2` of the Hodge–Tate complex `hodgeTateSheaf X`, and its second map is
`thickenedSheafToHodgeTate`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u
attribute [local instance] HasDerivedCategory.standard

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)

/-- The rings `B → B/I² → B/I` with the conormal module `I/I²`, for the ideal of a prism. -/
@[expose] def prismConormal :
    ConormalData P.obj.carrier (P.obj.carrier ⧸ P.obj.prism.ideal ^ 2)
      (P.obj.carrier ⧸ P.obj.prism.ideal) :=
  letI := P.obj.prism.invertible
  ConormalData.ofIdeal P.obj.prism.ideal

variable {P}

/-- A generator of the ideal of a prism, with its class in the conormal module. -/
theorem prismConormal_generated {d : P.obj.carrier} (hd : P.obj.prism.ideal = Ideal.span {d})
    (hm : d ∈ P.obj.prism.ideal) :
    (prismConormal P).Generated d (P.obj.prism.ideal.toCotangent ⟨d, hm⟩) :=
  letI := P.obj.prism.invertible
  ConormalData.ofIdeal_generated P.obj.prism.ideal d hd (generator_regular hd) hm

theorem prismConormal_principal (h : (P.obj.prism.ideal).IsPrincipal) :
    (prismConormal P).Principal := by
  obtain ⟨d, hd⟩ := h.principal
  exact ⟨d, _, prismConormal_generated hd (hd ▸ Ideal.mem_span_singleton_self d)⟩

variable (X : PadicFormalTarget P)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The distinguished triangle
`K̄ ⊗ I/I² ⟶ K₂ ⟶ K̄ ⟶` of complexes of étale sheaves of `B/I²`-modules, where `K̄` is the
Hodge–Tate complex and `K₂` its first-order thickening. -/
@[expose] def hodgeTateTriangle (h : (P.obj.prism.ideal).IsPrincipal) :
    Triangle (DerivedCategory (Sheaf (JEt X)
      (ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal ^ 2)))) :=
  Triangle.mk
    (show (sheafCoef (prismConormal P).twist (JEt X)).mapDerivedCategory.obj (hodgeTateSheaf X) ⟶
      thickenedSheaf X 2 from conormalInclusion X (prismConormal P) (prismConormal_principal h))
    (thickenedSheafToHodgeTate X two_ne_zero)
    (conormalConnecting X (prismConormal P) (prismConormal_principal h))

theorem hodgeTateTriangle_eq (h : (P.obj.prism.ideal).IsPrincipal) : hodgeTateTriangle X h =
    conormalTriangle X (prismConormal P) (prismConormal_principal h) := by rfl

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The conormal triangle of the Hodge–Tate complex is
distinguished. -/
theorem hodgeTateTriangle_distinguished (h : (P.obj.prism.ideal).IsPrincipal) :
    hodgeTateTriangle X h ∈ distTriang (DerivedCategory (Sheaf (JEt X)
      (ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal ^ 2)))) :=
  conormalTriangle_distinguished X (prismConormal P) (prismConormal_principal h)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The connecting maps of the triangle on cohomology
sheaves and on derived sections over a chart, by `toCohomologySheaf_connecting`. -/
theorem hodgeTateTriangle_connecting (h : (P.obj.prism.ideal).IsPrincipal) (j : ℕ)
    (V : FormalEt X) :
    DerivedCategory.HomologySequence.δ
          ((chartSections X _ V).mapTriangle.obj (hodgeTateTriangle X h))
          (j : ℤ) ((j + 1 : ℕ) : ℤ) (by lia) ≫
        (toCohomologySheaf X _ (hodgeTateTriangle X h).obj₁ (j + 1)).app (op V) =
      (toCohomologySheaf X _ (hodgeTateTriangle X h).obj₃ j).app (op V) ≫
        (DerivedCategory.HomologySequence.δ (hodgeTateTriangle X h) (j : ℤ) ((j + 1 : ℕ) : ℤ)
          (by lia)).hom.app (op V) :=
  toCohomologySheaf_connecting X _ (hodgeTateTriangle X h) j V

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
