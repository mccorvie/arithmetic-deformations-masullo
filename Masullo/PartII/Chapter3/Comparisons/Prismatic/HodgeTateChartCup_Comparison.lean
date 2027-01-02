module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Lines
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Sheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Twist
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_WedgeInduced

/-!
# The Hodge–Tate comparison is multiplicative

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). The twisted continuous forms on the
formal étale site of the Adams pullback have a wedge product, formed from the wedge product of
continuous forms at every precision and from the concatenation of dual conormal factors. The
comparison `adamsHodgeTateIso` carries it to the cup product `adamsCup` of the cohomology sheaves,
which is defined by cochains of Adams diagonals.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup HodgeTateForms HomologicalComplex
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "HH" j:arg U:arg =>
  ModuleCat.carrier (Functor.obj (chartCohomology p N f j) (op (Functor.obj (Z) U)))

local notation "Y" => adamsOver p N f
local notation "Lz" n:arg => linePower (ContinuousForms.conormal (completedBP p N)) (0 - (n : ℤ))

section Casts

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {m n : ℤ}

private theorem linePowerCast_cancel (h : m = n) (x : linePower M n) :
    linePowerCast M h (linePowerCast M h.symm x) = x := by
  subst h
  rw [linePowerCast_refl]
  rfl

private theorem linePowerCast_symm (h : m = n) (x : linePower M n) :
    (linePowerCast M h).symm x = linePowerCast M h.symm x :=
  (LinearEquiv.symm_apply_eq _).mpr (linePowerCast_cancel M h x).symm

private theorem tensor_hom₂ {S V V₁ K K₁ T V' V₁' T' : Type*} [CommRing S]
    [AddCommGroup V] [Module S V] [AddCommGroup V₁] [Module S V₁] [AddCommGroup K] [Module S K]
    [AddCommGroup K₁] [Module S K₁] [AddCommGroup T] [Module S T] [AddCommGroup V'] [Module S V']
    [AddCommGroup V₁'] [Module S V₁'] [AddCommGroup T'] [Module S T']
    (b : (V ⊗[S] K) →ₗ[S] (V₁ ⊗[S] K₁) →ₗ[S] T) (b' : V' →ₗ[S] V₁' →ₗ[S] T')
    (a : (V ⊗[S] K) →ₗ[S] V') (c : (V₁ ⊗[S] K₁) →ₗ[S] V₁') (d : T →ₗ[S] T')
    (h : ∀ x l y m, d (b (x ⊗ₜ l) (y ⊗ₜ m)) = b' (a (x ⊗ₜ l)) (c (y ⊗ₜ m)))
    (x : V ⊗[S] K) (y : V₁ ⊗[S] K₁) : d (b x y) = b' (a x) (c y) :=
  LinearMap.congr_fun (LinearMap.congr_fun
    (tensor_ext₂ h : b.compr₂ d = b'.compl₁₂ a c) x) y

end Casts

section Forms

/-- The product of the line factors of twisted forms in weight zero. -/
@[expose] def weightProduct (i j : ℕ) : Lz i →ₗ[C] Lz j →ₗ[C] Lz (i + j) :=
  let c (n : ℕ) := linePowerCast (ContinuousForms.conormal (completedBP p N)) (zero_sub (n : ℤ))
  let b : linePower (ContinuousForms.conormal (completedBP p N)) (-(i : ℤ)) →ₗ[C]
      linePower (ContinuousForms.conormal (completedBP p N)) (-(j : ℤ)) →ₗ[C]
        linePower (ContinuousForms.conormal (completedBP p N)) (-((i + j : ℕ) : ℤ)) :=
    lineProduct N p i j
  (b.compl₁₂ (c i).toLinearMap (c j).toLinearMap).compr₂ (c (i + j)).symm.toLinearMap

/-- The product `weightProduct` is `lineProduct` after the identifications of the weights. -/
theorem weightProduct_cast (i j : ℕ)
    (l : linePower (ContinuousForms.conormal (completedBP p N)) (-(i : ℤ)))
    (m : linePower (ContinuousForms.conormal (completedBP p N)) (-(j : ℤ))) :
    weightProduct p N i j
        (linePowerCast (ContinuousForms.conormal (completedBP p N)) (zero_sub (i : ℤ)).symm l)
        (linePowerCast (ContinuousForms.conormal (completedBP p N)) (zero_sub (j : ℤ)).symm m) =
      linePowerCast (ContinuousForms.conormal (completedBP p N)) (zero_sub ((i + j : ℕ) : ℤ)).symm
        (lineProduct N p i j l m) :=
  (linePowerCast_symm _ (zero_sub ((i + j : ℕ) : ℤ)) _).trans
    (congrArg (linePowerCast (ContinuousForms.conormal (completedBP p N))
        (zero_sub ((i + j : ℕ) : ℤ)).symm)
      (congrArg₂ (fun a b => lineProduct N p i j a b)
        (linePowerCast_cancel _ (zero_sub (i : ℤ)) l)
        (linePowerCast_cancel _ (zero_sub (j : ℤ)) m)))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, left side of (2:eq:p-ht-forms). The wedge
product `Ω̂ⁱ{-i} × Ω̂ʲ{-j} → Ω̂ⁱ⁺ʲ{-i-j}` of twisted continuous forms, as a bilinear map of sheaves
on the full formal étale site of the Adams pullback. -/
@[expose] def adamsWedge (i j : ℕ) :
    pairs (twistedOmega (Y) i 0).obj (twistedOmega (Y) j 0).obj ⟶
      (twistedOmega (Y) (i + j) 0).obj :=
  twistPairing (omegaWedge (Y) i j) (weightProduct p N i j)

/-- On pure tensors the wedge product is the wedge product of continuous forms at every precision,
tensored with the product of the line factors. -/
theorem adamsWedge_tmul (i j : ℕ) (V : FormalEt (Y)) (s : (omegaHat (Y) i).obj.obj (op V))
    (l : Lz i) (t : (omegaHat (Y) j).obj.obj (op V)) (m : Lz j) :
    pairing (adamsWedge p N f i j) V (s ⊗ₜ[C] l) (t ⊗ₜ[C] m) =
      pairing (omegaWedge (Y) i j) V s t ⊗ₜ[C] weightProduct p N i j l m :=
  twistPairing_tmul (omegaWedge (Y) i j) (weightProduct p N i j) V s l t m

end Forms

section Induced

variable (U : X.AffineEtale) (i j : ℕ)

local notation "A₀" => A ⧸ G.I
local notation "C₀" => CompletedBase G p ⧸ J
local notation "FF" j:arg =>
  ModuleCat.carrier (Functor.obj (adamsTwistedForms p N f j) (op U))

/-- On an induced chart the wedge product of twisted continuous forms is the product `formWedge` of
the affine Hodge–Tate comparison. -/
theorem adamsTwistedSections_wedge (x : FF i) (y : FF j) :
    adamsTwistedSections p N f (i + j) U (formWedge p N f U i j x y) =
      pairing (adamsWedge p N f i j) ((Z).obj U) (adamsTwistedSections p N f i U x)
        (adamsTwistedSections p N f j U y) := by
  let := (completedResidue G p).toAlgebra
  have e := twistedWedge_lineProduct N p (chartRing f U) i j
  refine tensor_hom₂ (S := C) (formWedge p N f U i j)
    (pairing (adamsWedge p N f i j) ((Z).obj U)) (adamsTwistedSections p N f i U).toLinearMap
    (adamsTwistedSections p N f j U).toLinearMap
    (adamsTwistedSections p N f (i + j) U).toLinearMap (fun s l t m => ?_) x y
  refine (congrArg (adamsTwistedSections p N f (i + j) U)
    (e s l t m)).trans ?_
  refine (adamsTwistedSections_tmul p N f (i + j) U _ _).trans ?_
  refine (congrArg₂ (fun a b => a ⊗ₜ[C] b) (adamsSections_wedge p N f U i j s t)
    (weightProduct_cast p N i j l m).symm).trans ?_
  refine (adamsWedge_tmul p N f i j _ _ _ _ _).symm.trans ?_
  exact congrArg₂ (fun a b => pairing (adamsWedge p N f i j) ((Z).obj U) a b)
    (adamsTwistedSections_tmul p N f i U s l).symm (adamsTwistedSections_tmul p N f j U t m).symm

end Induced

section Main

variable [Smooth f] (i j : ℕ)

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On induced charts the comparison
`chartHodgeTate` carries the wedge product of twisted continuous forms to the cup product of the
cohomology of derived sections. -/
theorem chartHodgeTate_wedge (U : X.AffineEtale)
    (x : (twistedOmega (Y) i 0).obj.obj (op ((Z).obj U)))
    (y : (twistedOmega (Y) j 0).obj.obj (op ((Z).obj U))) :
    (chartHodgeTate p N f (i + j)).hom.app (op U)
        (pairing (adamsWedge p N f i j) ((Z).obj U) x y) =
      chartCup p N f U (rfl : i + j = i + j) ((chartHodgeTate p N f i).hom.app (op U) x)
        ((chartHodgeTate p N f j).hom.app (op U) y) := by
  obtain ⟨x, rfl⟩ := (adamsTwistedSections p N f i U).surjective x
  obtain ⟨y, rfl⟩ := (adamsTwistedSections p N f j U).surjective y
  exact (congrArg ((chartHodgeTate p N f (i + j)).hom.app (op U))
    (adamsTwistedSections_wedge p N f U i j x y)).symm.trans (formClass_wedge p N f U i j x y)

/-- On an induced chart `adamsHodgeTateIso` is `chartHodgeTate` followed by sheafification. -/
theorem adamsHodgeTateIso_induced (U : X.AffineEtale) (n : ℕ)
    (x : (twistedOmega (Y) n 0).obj.obj (op ((Z).obj U))) :
    (adamsHodgeTateIso p N f n).hom.hom.app (op ((Z).obj U)) x =
      (adamsToCohomologySheaf p N f n).app (op ((Z).obj U))
        ((chartHodgeTate p N f n).hom.app (op U) x) :=
  ConcreteCategory.congr_hom ((NatTrans.congr_app (adamsHodgeTateIso_restrict p N f n) (op U)).trans
    (formsToCohomologySheaf_app p N f n (op U))) x

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, as an identity of maps of presheaves of
pairs. -/
theorem adamsHodgeTateIso_pairs :
    adamsWedge p N f i j ≫ (adamsHodgeTateIso p N f (i + j)).hom.hom =
      pairsMap (adamsHodgeTateIso p N f i).hom.hom (adamsHodgeTateIso p N f j).hom.hom ≫
        adamsCup p N f (rfl : i + j = i + j) := by
  refine dense_pairing_ext (Z) (adamsCohomologySheaf p N f (i + j)) fun U x y => ?_
  refine (adamsHodgeTateIso_induced p N f U (i + j) _).trans ?_
  refine (congrArg ((adamsToCohomologySheaf p N f (i + j)).app (op ((Z).obj U)))
    (chartHodgeTate_wedge p N f i j U x y)).trans ?_
  refine (adamsCup_classes p N f rfl U _ _).symm.trans ?_
  exact congrArg₂ (fun a b => pairing (adamsCup p N f (rfl : i + j = i + j)) ((Z).obj U) a b)
    (adamsHodgeTateIso_induced p N f U i x).symm (adamsHodgeTateIso_induced p N f U j y).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The Hodge–Tate comparison is multiplicative:
over every formal étale chart `V` of the Adams pullback it carries the wedge product of twisted
continuous forms to the cup product of the cohomology sheaves. -/
theorem adamsHodgeTateIso_mul (V : FormalEt (Y)) (x : (twistedOmega (Y) i 0).obj.obj (op V))
    (y : (twistedOmega (Y) j 0).obj.obj (op V)) :
    (adamsHodgeTateIso p N f (i + j)).hom.hom.app (op V) (pairing (adamsWedge p N f i j) V x y) =
      pairing (adamsCup p N f (rfl : i + j = i + j)) V
        ((adamsHodgeTateIso p N f i).hom.hom.app (op V) x)
        ((adamsHodgeTateIso p N f j).hom.hom.app (op V) y) :=
  congrArg (fun b => pairing b V x y) (adamsHodgeTateIso_pairs p N f i j)

end Main

end Masullo.ADIV.PrimeComparison.HodgeTateChart
