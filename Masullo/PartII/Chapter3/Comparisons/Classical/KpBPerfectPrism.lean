module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrism_Target
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBAffineEtaleComparison

/-!
# The affine étale comparison over every perfect prism

Paper: Complete Theorem II.3.8.4.1, pp. 210–211. The scalar map comes from a literal map
of prisms. The generator can be any generator of the target ideal. In particular
one can always use the image of the chosen generator of the completed base.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open SemilinearBaseChange ElementInversion
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local instance kpPerfectFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open Prismatic

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {N : AllOrders.Normalized G}
  (k : AllOrders.Choice) {p : Nat.Primes} (J : JointCompletion N)
  {R : Type u} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)
  {B' : Type u} [CommRing B'] [DeltaRing p.val B'] {P : Prism p.val B'}
  (a : Prism.Hom (completedBP p J.normalization).obj.prism P)

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211. Let `X` be smooth over `A/I`
and let `j` be the inclusion of an affine open `U = Spec R`. For every map to a perfect prism and
every `r ≥ 1` the derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of `1 - φ` on
`((K_p(U) ⊗ᴸ_B B')^ ⊗ᴸ ℤ/p ^ r)[1/e]`. -/
theorem kpSmall_etale_perfect (h : DeltaRing.IsPerfect p.val B')
    (e : B') (he : P.ideal = Ideal.span {e}) [Smooth f] [IsOpenImmersion j] (r : ℕ+) :
    let T := perfectTarget a h e he
    ∃ (s : EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val) ⟶
        (liftedGroups (changeTarget a)).obj (etaleCoefficients k J (j ≫ f) T r.val))
      (t : (liftedGroups (changeTarget a)).obj (etaleCoefficients k J (j ≫ f) T r.val) ⟶
        (EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk s (𝟙 _ - etaleFrobenius k J (j ≫ f) T r.val) t ∈ distTriang _ :=
  kpSmall_etale_open f k J j (perfectTarget a h e he) r

end Masullo.ADIV.PrimeComparison.KpBMarked
