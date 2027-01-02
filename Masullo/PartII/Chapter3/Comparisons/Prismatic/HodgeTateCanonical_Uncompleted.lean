module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateCanonical
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateCanonical_Ring

/-!
# The canonical comparison over the uncompleted normalized prism

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17385).

The values of the canonical family on functions and on products of exact one-forms, and the laws of
the cup product, for the joint completion of an uncompleted normalized prism which occurs in
`globalHodgeTate_canonical`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCanonical

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.HodgeTateBockstein
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Normalized

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} [Fact p.val.Prime]
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {ψ : (j : ℕ) → (twistedOmega (adamsOver p N f) j 0 ⟶ adamsCohomologySheaf p N f j)}

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Y" => adamsOver p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, the printed formula `df ↦ β (f)` for a family
with the three properties. Here `a` is a functional with value one on the class of `d_p`. -/
theorem IsCanonical.bockstein_function (h : IsCanonical p N f ψ) (V : (FormalEt Y)ᵒᵖ)
    (s : (omegaHat Y 0).obj.obj V)
    (a : Module.Dual C (ModuleCat.carrier (ConormalData.L (adamsConormal p N))))
    (ha : a (adamsGenerator p N) = 1) :
    (adamsSheafBockstein p N f 0).hom.app V ((structureUnit p N f).hom.app V s) =
      ((ψ 1).hom.app V ((omegaD 0 Y).hom.app V s ⊗ₜ[C] dualTwist a) ⊗ₜ[C] adamsGenerator p N :
        (adamsCohomologySheaf p N f 1).obj.obj V ⊗[C] (adamsConormal p N).L) := by
  rw [h.eq_adamsHodgeTateIso 1, ← structureSection_eq_structureUnit]
  exact bockstein_structureSection_generator p N f V s a ha

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart a family with the three
properties sends `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` to the product of `t` and the Bocksteins of the
`xᵢ`, multiplied by the contraction of the `λᵢ` with the class of `d_p`. -/
theorem IsCanonical.products (h : IsCanonical p N f ψ) (U : X.AffineEtale) (n : ℕ)
    (t : chartRing f U) (v : Fin n → chartRing f U)
    (l : Fin n → Module.Dual (CompletedBase G p ⧸ J) (Ideal.Cotangent J)) :
    (ψ n).hom.app (op ((Z).obj U)) (adamsTwistedSections p N f n U (symbolForm p N f n t v l)) =
      contraction p N n l • pairing (adamsCup p N f (Nat.zero_add n)) ((Z).obj U)
        ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U t))
        (orderedSheafCup p N f U
          ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U 1)) n
          (fun k => (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U))
            (bocksteinClass p N f U (v k)))) := by
  rw [h.eq_adamsHodgeTateIso n]
  exact adamsHodgeTateIso_products p N f U n t v l

end Normalized

section Uncompleted

open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The structure map `𝒪 ⟶ H⁰(K̄)` over the
uncompleted normalized prism is the only map of sheaves which on induced charts sends functions to
their classes of cochains. -/
theorem globalStructureMap_existsUnique :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∃! ε : omegaHat (adamsOver p N' f') 0 ⟶ adamsCohomologySheaf p N' f' 0,
      IsStructureMap p N' f' ε :=
  have := structureMap_smooth f N (jointOfBridge N)
  structureMap_existsUnique p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, the printed formula `df ↦ β (f)` over the
uncompleted normalized prism. It is `bockstein_structureSection_generator` for its joint
completion. -/
theorem globalBockstein_structureSection_generator :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    let R := (completedBP p N').obj.carrier ⧸ (completedBP p N').obj.prism.ideal
    ∀ (V : (FormalEt (adamsOver p N' f'))ᵒᵖ) (s : (omegaHat (adamsOver p N' f') 0).obj.obj V)
      (a : Module.Dual R (adamsConormal p N').L) (_ : a (adamsGenerator p N') = 1),
      (adamsSheafBockstein p N' f' 0).hom.app V ((structureSection p N' f').hom.app V s) =
        ((adamsHodgeTateIso p N' f' 1).hom.hom.app V
            ((omegaD 0 (adamsOver p N' f')).hom.app V s ⊗ₜ[R] dualTwist a) ⊗ₜ[R]
          adamsGenerator p N' :
            (adamsCohomologySheaf p N' f' 1).obj.obj V ⊗[R] (adamsConormal p N').L) :=
  have := structureMap_smooth f N (jointOfBridge N)
  bockstein_structureSection_generator p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The formula `df ↦ β (f)` over the uncompleted
normalized prism, for the structure map `structureUnit` and every family with the three
properties. -/
theorem globalHodgeTate_bockstein_function :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    let R := (completedBP p N').obj.carrier ⧸ (completedBP p N').obj.prism.ideal
    ∀ (ψ : (j : ℕ) → (twistedOmega (adamsOver p N' f') j 0 ⟶ adamsCohomologySheaf p N' f' j))
      (_ : IsCanonical p N' f' ψ) (V : (FormalEt (adamsOver p N' f'))ᵒᵖ)
      (s : (omegaHat (adamsOver p N' f') 0).obj.obj V)
      (a : Module.Dual R (adamsConormal p N').L) (_ : a (adamsGenerator p N') = 1),
      (adamsSheafBockstein p N' f' 0).hom.app V ((structureUnit p N' f').hom.app V s) =
        ((ψ 1).hom.app V ((omegaD 0 (adamsOver p N' f')).hom.app V s ⊗ₜ[R] dualTwist a) ⊗ₜ[R]
          adamsGenerator p N' :
            (adamsCohomologySheaf p N' f' 1).obj.obj V ⊗[R] (adamsConormal p N').L) :=
  have := structureMap_smooth f N (jointOfBridge N)
  fun _ h V s a ha => h.bockstein_function V s a ha

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism the
comparison sends `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` on an induced chart to the product of `t` and the
Bocksteins of the `xᵢ`, multiplied by the contraction of the `λᵢ` with the class of `d_p`. -/
theorem globalHodgeTate_products :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    let Z := adamsCharts p N' f'
    ∀ (U : X.AffineEtale) (n : ℕ) (t : chartRing f' U) (v : Fin n → chartRing f' U)
      (l : Fin n → Module.Dual (CompletedBase L.prism p ⧸
        Ideal.map (algebraMap _ (CompletedBase L.prism p)) (L.prism.J p))
          (Ideal.Cotangent
            (Ideal.map (algebraMap _ (CompletedBase L.prism p)) (L.prism.J p)))),
      (adamsHodgeTateIso p N' f' n).hom.hom.app (op (Z.obj U))
          (adamsTwistedSections p N' f' n U (symbolForm p N' f' n t v l)) =
        contraction p N' n l • pairing (adamsCup p N' f' (Nat.zero_add n)) (Z.obj U)
          ((adamsToCohomologySheaf p N' f' 0).app (op (Z.obj U)) (functionClass p N' f' U t))
          (orderedSheafCup p N' f' U
            ((adamsToCohomologySheaf p N' f' 0).app (op (Z.obj U)) (functionClass p N' f' U 1)) n
            (fun k => (adamsToCohomologySheaf p N' f' 1).app (op (Z.obj U))
              (bocksteinClass p N' f' U (v k)))) :=
  have := structureMap_smooth f N (jointOfBridge N)
  adamsHodgeTateIso_products p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism the cup
product of the cohomology sheaves is associative on every formal étale chart. -/
theorem globalCup_assoc {i j k l m n : ℕ} (h : i + j = l) (h' : j + k = m) (hn : l + k = n)
    (hn' : i + m = n) :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (V : FormalEt (adamsOver p N' f')) (x : (adamsCohomologySheaf p N' f' i).obj.obj (op V))
      (y : (adamsCohomologySheaf p N' f' j).obj.obj (op V))
      (z : (adamsCohomologySheaf p N' f' k).obj.obj (op V)),
      pairing (adamsCup p N' f' hn) V (pairing (adamsCup p N' f' h) V x y) z =
        pairing (adamsCup p N' f' hn') V x (pairing (adamsCup p N' f' h') V y z) :=
  have := structureMap_smooth f N (jointOfBridge N)
  adamsCup_assoc p (jointOfBridge N).normalization ((jointOfBridge N).structureMap f) h h' hn hn'

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism the image
of the function `1` under the structure map is a unit for the cup product, on both sides. -/
theorem globalCup_one (n : ℕ) :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (V : FormalEt (adamsOver p N' f')) (x : (adamsCohomologySheaf p N' f' n).obj.obj (op V)),
      pairing (adamsCup p N' f' (Nat.zero_add n)) V (cohomologyOne p N' f' V) x = x ∧
        pairing (adamsCup p N' f' (Nat.add_zero n)) V x (cohomologyOne p N' f' V) = x :=
  have := structureMap_smooth f N (jointOfBridge N)
  fun V x => ⟨adamsCup_one_left p _ _ n V x, adamsCup_one_right p _ _ n V x⟩

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism sections of
degree one have square zero and anticommute, on every formal étale chart. -/
theorem globalCup_skew :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (V : FormalEt (adamsOver p N' f')) (x y : (adamsCohomologySheaf p N' f' 1).obj.obj (op V)),
      pairing (adamsCup p N' f' (rfl : 1 + 1 = 2)) V x x = 0 ∧
        pairing (adamsCup p N' f' (rfl : 1 + 1 = 2)) V x y +
          pairing (adamsCup p N' f' (rfl : 1 + 1 = 2)) V y x = 0 :=
  have := structureMap_smooth f N (jointOfBridge N)
  fun V x y => ⟨adamsCup_square p _ _ V x, adamsCup_skew p _ _ V x y⟩

end Uncompleted

end Masullo.ADIV.PrimeComparison.HodgeTateCanonical
