module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateCanonical_Generation

/-!
# The Hodge–Tate comparison is determined by its intrinsic properties

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17385).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9 and Theorem 6.3.

On the full formal étale site of the Adams pullback there is exactly one family of maps of sheaves
`ψⱼ : Ω̂ʲ{-j} ⟶ Hʲ(K̄)` such that `ψ₀` is the structure map of `𝒪`, the maps `ψ₀` and `ψ₁` carry the
differential of functions to the Bockstein of the conormal triangle, and the wedge product of forms
goes to the cup product. These are the properties by which the printed proof constructs the
comparison. They do not mention the affine comparison on induced charts. All maps `ψⱼ` of this family
are isomorphisms, and they are the isomorphisms characterized in `globalHodgeTate`.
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

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Y" => adamsOver p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "Λ" n:arg => linePower (conormal (completedBP p N)) n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The properties of the comparison of twisted
continuous forms with the cohomology sheaves which are used in the printed construction: the structure
map in degree zero, the formula `df ↦ β (f)`, and compatibility with products. -/
structure IsCanonical
    (ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)) : Prop where
  /-- In degree zero the map is the structure map of `𝒪`. -/
  unit : functionTwist p N f ≫ ψ 0 = structureUnit p N f
  /-- The differential of functions goes to the Bockstein of the conormal triangle. -/
  bockstein : ψ 0 ≫ adamsSheafBockstein p N f 0 = twistedDifferential p N f 0 ≫
    (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).map (ψ 1)
  /-- The wedge product goes to the cup product. -/
  mul : ∀ (i j : ℕ) (V : FormalEt Y) (x : (twistedOmega Y i 0).obj.obj (op V))
    (y : (twistedOmega Y j 0).obj.obj (op V)),
    (ψ (i + j)).hom.app (op V) (pairing (adamsWedge p N f i j) V x y) =
      pairing (adamsCup p N f (rfl : i + j = i + j)) V ((ψ i).hom.app (op V) x)
        ((ψ j).hom.app (op V) y)

/-- The comparison `adamsHodgeTateIso` has the three properties. -/
theorem adamsHodgeTateIso_isCanonical : IsCanonical p N f fun j => (adamsHodgeTateIso p N f j).hom where
  unit := structureSection_eq_structureUnit p N f
  bockstein := adamsHodgeTateIso_bockstein p N f 0
  mul := adamsHodgeTateIso_mul p N f

private theorem tmul_cancel {S M L : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup L] [Module S L] (a : L →ₗ[S] S) (l : L) (h : a l = 1) {x y : M}
    (e : x ⊗ₜ[S] l = y ⊗ₜ[S] l) : x = y := by
  have e' := congrArg ((TensorProduct.rid S M).toLinearMap.comp (a.lTensor M)) e
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, h, one_smul] using e'

/-- Maps on `Ω̂⁰` with its twist are determined by their values with the empty twist. -/
theorem twistedOmega_zero_ext {a b : twistedOmega Y 0 0 ⟶ adamsCohomologySheaf p N f 0}
    (h : functionTwist p N f ≫ a = functionTwist p N f ≫ b) : a = b := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun s ν => ?_
  obtain ⟨c, rfl⟩ := exists_smul_emptyTwist p N ν
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) h) V) s
  refine (congrArg (a.hom.app V).hom (TensorProduct.tmul_smul c s (emptyTwist p N))).trans ?_
  refine ((a.hom.app V).hom.map_smul c _).trans ?_
  refine (congrArg (c • ·) e).trans ?_
  refine ((b.hom.app V).hom.map_smul c _).symm.trans ?_
  exact (congrArg (b.hom.app V).hom (TensorProduct.tmul_smul c s (emptyTwist p N))).symm

/-- The equation of the Bockstein determines the map of degree one on exact forms. -/
theorem exact_eq_of_bockstein {a b : twistedOmega Y 1 0 ⟶ adamsCohomologySheaf p N f 1}
    (h : twistedDifferential p N f 0 ≫
        (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).map a =
      twistedDifferential p N f 0 ≫
        (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).map b)
    (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y 0).obj.obj V) (μ : Λ (0 - ((1 : ℕ) : ℤ))) :
    a.hom.app V ((omegaD 0 Y).hom.app V s ⊗ₜ[C] μ) =
      b.hom.app V ((omegaD 0 Y).hom.app V s ⊗ₜ[C] μ) := by
  obtain ⟨l, hl⟩ := exists_dualGenerator p N
  refine tmul_cancel l (adamsGenerator p N) hl ?_
  have d := twistedDifferential_contract p N f 0 V s μ (adamsGenerator p N)
  let x : (twistedOmega Y 0 0).obj.obj V := s ⊗ₜ[C] twistContract p N 0 μ (adamsGenerator p N)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) h) V) x
  exact (congrArg ((tensorFunctor (adamsConormal p N).L).map (a.hom.app V)) d).symm.trans
    (e.trans (congrArg ((tensorFunctor (adamsConormal p N).L).map (b.hom.app V)) d))

variable {p N f} in
/-- Two families with the three properties are equal. The proof uses the properties only. -/
theorem IsCanonical.unique {ψ φ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)}
    (hψ : IsCanonical p N f ψ) (hφ : IsCanonical p N f φ) : ψ = φ := by
  have h₀ : ψ 0 = φ 0 := twistedOmega_zero_ext p N f (hψ.unit.trans hφ.unit.symm)
  have h₁ := exact_eq_of_bockstein p N f (a := ψ 1) (b := φ 1)
    (hψ.bockstein.symm.trans ((congrArg (· ≫ adamsSheafBockstein p N f 0) h₀).trans hφ.bockstein))
  funext n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    refine twistedOmega_ext_wedge p N f n fun V x s μ => ?_
    refine (hψ.mul n 1 V x _).trans (Eq.trans ?_ (hφ.mul n 1 V x _).symm)
    exact congrArg₂ (fun a b => pairing (adamsCup p N f (rfl : n + 1 = n + 1)) V a b)
      (congrArg (fun t => t.hom.app (op V) x) ih) (h₁ (op V) s μ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. There is exactly one family of maps of sheaves
`Ω̂ʲ{-j} ⟶ Hʲ(K̄)` on the formal étale site of the Adams pullback which is the structure map in degree
zero, satisfies `df ↦ β (f)`, and is multiplicative. -/
theorem adamsHodgeTate_canonical :
    ∃! ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j), IsCanonical p N f ψ :=
  ⟨_, adamsHodgeTateIso_isCanonical p N f, fun _ h => h.unique (adamsHodgeTateIso_isCanonical p N f)⟩

variable {p N f} in
/-- A family with the three properties is the comparison `adamsHodgeTateIso`. -/
theorem IsCanonical.eq_adamsHodgeTateIso
    {ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)}
    (h : IsCanonical p N f ψ) (j : ℕ) : ψ j = (adamsHodgeTateIso p N f j).hom :=
  congrFun (h.unique (adamsHodgeTateIso_isCanonical p N f)) j

variable {p N f} in
/-- Every map of a family with the three properties is an isomorphism. -/
theorem IsCanonical.isIso {ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)}
    (h : IsCanonical p N f ψ) (j : ℕ) : IsIso (ψ j) :=
  h.eq_adamsHodgeTateIso j ▸ (adamsHodgeTateIso p N f j).isIso_hom

variable {p N f} in
/-- A family with the three properties satisfies the equation of the Bockstein in every degree. -/
theorem IsCanonical.bockstein_all
    {ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)}
    (h : IsCanonical p N f ψ) (j : ℕ) :
    ψ j ≫ adamsSheafBockstein p N f j = twistedDifferential p N f j ≫
      (sheafCompose (JEt Y) (tensorFunctor (adamsConormal p N).L)).map (ψ (j + 1)) := by
  rw [h.eq_adamsHodgeTateIso j, h.eq_adamsHodgeTateIso (j + 1)]
  exact adamsHodgeTateIso_bockstein p N f j

variable {p N f} in
/-- On induced charts a family with the three properties is the affine comparison. -/
theorem IsCanonical.restrict {ψ : (j : ℕ) → (twistedOmega Y j 0 ⟶ adamsCohomologySheaf p N f j)}
    (h : IsCanonical p N f ψ) (j : ℕ) :
    Functor.whiskerLeft (adamsCharts p N f).op (ψ j).hom = formsToCohomologySheaf p N f j := by
  rw [h.eq_adamsHodgeTateIso j]
  exact adamsHodgeTateIso_restrict p N f j

end Normalized

section Uncompleted

open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism, for every
prime `p` and every smooth `X`, there is exactly one family of maps of sheaves `Ω̂ʲ{-j} ⟶ Hʲ(K̄)` on
the full formal étale site of the Adams pullback with the following properties. In degree zero it is
the structure map of `𝒪`. It sends `df` to the Bockstein of `f`. It carries the wedge product of
twisted continuous forms to the cup product. -/
theorem globalHodgeTate_canonical :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∃! ψ : (j : ℕ) → (twistedOmega (adamsOver p N' f') j 0 ⟶ adamsCohomologySheaf p N' f' j),
      functionTwist p N' f' ≫ ψ 0 = structureUnit p N' f' ∧
      ψ 0 ≫ adamsSheafBockstein p N' f' 0 = twistedDifferential p N' f' 0 ≫
        (sheafCompose (JEt (adamsOver p N' f')) (tensorFunctor (adamsConormal p N').L)).map (ψ 1) ∧
      ∀ (i j : ℕ) (V : FormalEt (adamsOver p N' f'))
        (x : (twistedOmega (adamsOver p N' f') i 0).obj.obj (op V))
        (y : (twistedOmega (adamsOver p N' f') j 0).obj.obj (op V)),
        (ψ (i + j)).hom.app (op V) (pairing (adamsWedge p N' f' i j) V x y) =
          pairing (adamsCup p N' f' (rfl : i + j = i + j)) V ((ψ i).hom.app (op V) x)
            ((ψ j).hom.app (op V) y) := by
  intro L N' f'
  have := structureMap_smooth f N L
  obtain ⟨ψ, h, hu⟩ := adamsHodgeTate_canonical p N' f'
  exact ⟨ψ, ⟨h.unit, h.bockstein, h.mul⟩, fun φ hφ => hu φ ⟨hφ.1, hφ.2.1, hφ.2.2⟩⟩

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Every map of the family of
`globalHodgeTate_canonical` is an isomorphism, and it is the isomorphism characterized by
`globalHodgeTate`. -/
theorem globalHodgeTate_canonical_iso :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (ψ : (j : ℕ) → (twistedOmega (adamsOver p N' f') j 0 ⟶ adamsCohomologySheaf p N' f' j))
      (_ : IsCanonical p N' f' ψ) (j : ℕ),
      IsIso (ψ j) ∧
      Functor.whiskerLeft (adamsCharts p N' f').op (ψ j).hom = formsToCohomologySheaf p N' f' j ∧
      ∀ z : twistedOmega (adamsOver p N' f') j 0 ≅ adamsCohomologySheaf p N' f' j,
        Functor.whiskerLeft (adamsCharts p N' f').op z.hom.hom = formsToCohomologySheaf p N' f' j →
          ψ j = z.hom := by
  intro L N' f'
  have := structureMap_smooth f N L
  intro ψ h j
  refine ⟨h.isIso j, h.restrict j, fun z hz => ?_⟩
  rw [(adamsHodgeTateIso_unique p N' f' j).unique hz (adamsHodgeTateIso_restrict p N' f' j)]
  exact h.eq_adamsHodgeTateIso j

end Uncompleted

end Masullo.ADIV.PrimeComparison.HodgeTateCanonical
