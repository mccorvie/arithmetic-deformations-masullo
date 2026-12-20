module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.BaseChange
import Masullo.AppendixA.PeriodComparison.GeometricBaseChange_Imports

/-! Complete Definition A.7.6.11, p. 595: the pro-étale site of affinoid perfectoid test objects, the
period sheaf `𝔸_inf`, its K-injective resolutions, and the derived décalage (second part of
`GeometricBaseChange`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem mu xi)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open Masullo.ADIV.PrimeComparison (RelativeMark RelativeCech affineComplex)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### The pro-étale site and the period sheaf -/

section PresheafComplex

variable {K : Type 1} [Category.{0} K] {B : Type 1} [CommRing B]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. A functor to complexes of
modules, regarded as a complex of presheaves on the opposite category. -/
@[expose] def presheafComplex (F : K ⥤ CochainComplex (ModuleCat.{1} B) ℤ) :
    CochainComplex (Kᵒᵖᵒᵖ ⥤ ModuleCat.{1} B) ℤ where
  X i := unopUnop K ⋙ F ⋙ HomologicalComplex.eval _ _ i
  d i j := Functor.whiskerLeft (unopUnop K)
    { app := fun A ↦ (F.obj A).d i j
      naturality := fun _ _ f ↦ ((F.map f).comm i j) }
  shape i j hij := by
    ext A : 2
    exact (F.obj A.unop.unop).shape i j hij
  d_comp_d' i j k _ _ := by
    ext A : 2
    exact (F.obj A.unop.unop).d_comp_d i j k

end PresheafComplex

section GbcPoint

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]

private theorem gbc_exists_root [IsAlgClosed C] (x : valuationRing C) :
    ∃ y : valuationRing C, y ^ p.val = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) p.property.pos
  have hx : ‖(x : C)‖ ≤ 1 := x.2
  have h : ‖y‖ ^ p.val ≤ 1 := by rw [← norm_pow, hy]; exact hx
  exact ⟨⟨y, (pow_le_one_iff_of_nonneg (norm_nonneg y) p.property.ne_zero).1 h⟩, Subtype.ext hy⟩

private theorem gbc_mem_of_integral (x : C) (hx : IsIntegral (valuationRing C) x) :
    ∃ y : valuationRing C, (y : C) = x :=
  ⟨⟨x, (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral hx⟩, rfl⟩

private theorem gbc_closedIn (hp : ((p.val : ℕ) : C) ≠ 0) :
    IsIntegrallyClosedIn (valuationRing C)
      (Localization.Away ((p.val : ℕ) : valuationRing C)) := by
  have hu : IsUnit (algebraMap (valuationRing C) C ((p.val : ℕ) : valuationRing C)) := by
    rw [map_natCast]; exact hp.isUnit
  let g : Localization.Away ((p.val : ℕ) : valuationRing C) →ₐ[valuationRing C] C :=
    { (IsLocalization.Away.lift ((p.val : ℕ) : valuationRing C) hu :
        Localization.Away ((p.val : ℕ) : valuationRing C) →+* C) with
      commutes' := fun r ↦ IsLocalization.Away.lift_eq _ hu r }
  have hinj : Function.Injective (algebraMap (valuationRing C) C) := Subtype.val_injective
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun z hz ↦ ?_
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj ((p.val : ℕ) : valuationRing C) z
    have h1 : g (algebraMap _ _ a) = 0 := by rw [← ha, map_mul, hz, zero_mul]
    have h2 : a = 0 := hinj ((g.commutes a).symm.trans (h1.trans (map_zero _).symm))
    rw [h2, map_zero] at ha
    exact ((IsLocalization.Away.algebraMap_isUnit ((p.val : ℕ) : valuationRing C)).pow
      n).mul_left_eq_zero.1 ha
  refine isIntegrallyClosedIn_iff.2 ⟨fun a b h ↦ hinj ?_, fun {x} hx ↦ ?_⟩
  · exact (g.commutes a).symm.trans ((congrArg g h).trans (g.commutes b))
  · obtain ⟨y, hy⟩ := gbc_mem_of_integral C (g x) (hx.map g)
    exact ⟨y, hg ((g.commutes y).trans hy)⟩

end GbcPoint

section ProEtaleSite

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The ring `T` is `A^+` for
an affinoid perfectoid `(A, A^+)` over `(C, 𝒪)` with `A = T[1/p]`: it is `p`-adically complete,
`p`-torsion free, integrally closed in `T[1/p]`, every element is a `p`-th power modulo `p`, `p` is
not a unit, and `p` has a `p`-th root (`ramified`, automatic over the intended `𝒪` where `π = p^{1/p}`
exists; it excludes discretely valued examples such as `T = ℤ_p`, which satisfy the other fields
without being perfectoid). -/
structure IsPerfectoidTest (T : CommAlgCat.{0} (valuationRing C)) : Prop where
  nonunit : ¬IsUnit ((p.val : ℕ) : T)
  complete : IsAdicComplete (Ideal.span {((p.val : ℕ) : T)}) T
  regular : IsSMulRegular T ((p.val : ℕ) : T)
  integrallyClosed : IsIntegrallyClosedIn T (Localization.Away ((p.val : ℕ) : T))
  frobenius (x : T) : ∃ y z : T, x = y ^ p.val + ((p.val : ℕ) : T) * z
  ramified : ∃ π : T, π ^ p.val = ((p.val : ℕ) : T)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The category of affinoid
perfectoid test objects over `(C, 𝒪)`; maps are the `𝒪`-algebra maps, opposite to the maps of
spaces. -/
@[expose] def PerfectoidTest : Type 1 :=
  ObjectProperty.FullSubcategory (IsPerfectoidTest p C)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Category structure on
`PerfectoidTest`. -/
instance instCategoryPerfectoidTest : Category.{0} (PerfectoidTest p C) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (IsPerfectoidTest p C)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The integral ring `A^+` of
a test object. -/
@[expose] def perfectoidRing : PerfectoidTest p C ⥤ CommAlgCat.{0} (valuationRing C) :=
  ObjectProperty.ι (IsPerfectoidTest p C)

variable {p C}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The ring map underlying a
map of test objects. -/
@[expose] def testHom {T T' : PerfectoidTest p C} (f : T ⟶ T') :
    (perfectoidRing p C).obj T →+* (perfectoidRing p C).obj T' :=
  ((perfectoidRing p C).map f).hom.toRingHom

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The map `f : A → T` of
`p`-complete rings is the integral form of an étale map of affinoid spaces: `T[1/p]` is presented
over `A⟨x_1,…,x_n⟩[1/p]` by `n` equations whose Jacobian is invertible in `T[1/p]`, and `T` is
integral over the image of `A⟨x_1,…,x_n⟩`. Every étale map of affinoids has such a presentation
(Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, §1.7; numbering not checked
against the source). -/
@[expose] def IsEtaleAffinoid (p : Nat.Primes) {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) : Prop :=
  ∃ (n : ℕ) (P : Fin n → MvPolynomial (Fin n) A) (x : Fin n → T)
    (π : AdicCompletion (Ideal.span {((p.val : ℕ) : MvPolynomial (Fin n) A)})
      (MvPolynomial (Fin n) A) →+* T),
    π.comp (algebraMap (MvPolynomial (Fin n) A) _) = MvPolynomial.eval₂Hom f x ∧
    (∀ i, MvPolynomial.eval₂Hom f x (P i) = 0) ∧
    (∃ (k : ℕ) (u : T), (Matrix.of fun i j ↦
      MvPolynomial.eval₂Hom f x (MvPolynomial.pderiv j (P i))).det * u = ((p.val : ℕ) : T) ^ k) ∧
    (∀ y : T, ∃ (k : ℕ) (s : _), π s = ((p.val : ℕ) : T) ^ k * y) ∧
    (∀ s, π s = 0 → ∃ k : ℕ, ((p.val : ℕ) : AdicCompletion _ _) ^ k * s ∈
      Ideal.span (Set.range fun i ↦ algebraMap (MvPolynomial (Fin n) A) _ (P i))) ∧
    π.IsIntegral

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The map `f : A → T` is the
integral form of a finite étale surjective map: `T` is integral over `A` and `A[1/p] → T[1/p]` is
finite étale and surjective on spectra. -/
@[expose] def IsFiniteEtaleCover (p : Nat.Primes) {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) : Prop :=
  f.IsIntegral ∧ ∃ g : Localization.Away ((p.val : ℕ) : A) →+* Localization.Away ((p.val : ℕ) : T),
    g.comp (algebraMap A _) = (algebraMap T _).comp f ∧ g.Finite ∧ g.Etale ∧
      Function.Surjective (PrimeSpectrum.comap g)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. A pro-finite-étale cover:
`Y` is the completed colimit of a filtered system `G` of finite étale covers of `X` with finite
étale surjective transition maps. The two last clauses say that `colim G / p^n → Y / p^n` is
surjective and injective for all `n`. -/
@[expose] def IsProFiniteEtaleCover {X Y : PerfectoidTest p C} (f : X ⟶ Y) : Prop :=
  ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (G : J ⥤ PerfectoidTest p C)
    (a : (Functor.const J).obj X ⟶ G) (c : G ⟶ (Functor.const J).obj Y),
    a ≫ c = (Functor.const J).map f ∧
    (∀ j, IsFiniteEtaleCover p (testHom (a.app j))) ∧
    (∀ {i j : J} (u : i ⟶ j), IsFiniteEtaleCover p (testHom (G.map u))) ∧
    (∀ (y : (perfectoidRing p C).obj Y) (n : ℕ), ∃ (j : J) (s : (perfectoidRing p C).obj (G.obj j))
      (v : (perfectoidRing p C).obj Y),
      y = testHom (T' := Y) (c.app j) s + ((p.val : ℕ) : (perfectoidRing p C).obj Y) ^ n * v) ∧
    ∀ (j : J) (s : (perfectoidRing p C).obj (G.obj j)) (n : ℕ)
      (v : (perfectoidRing p C).obj Y),
      testHom (T' := Y) (c.app j) s = ((p.val : ℕ) : (perfectoidRing p C).obj Y) ^ n * v →
      ∃ (j' : J) (u : j ⟶ j') (w : (perfectoidRing p C).obj (G.obj j')),
        testHom (G.map u) s = ((p.val : ℕ) : (perfectoidRing p C).obj (G.obj j')) ^ n * w

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The maps `f_i : A → T_i`
are jointly surjective on adic spectra: every map from `A` to a valuation ring that is `p`-adically
separated, with `p` a nonzero nonunit, extends to some `T_i` after a local extension of valuation
rings. -/
@[expose] def JointlySurjective (p : Nat.Primes) {A : Type} [CommRing A] {m : ℕ} {T : Fin m → Type}
    [∀ i, CommRing (T i)] (f : ∀ i, A →+* T i) : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (a : A →+* V),
    ((p.val : ℕ) : V) ≠ 0 → ¬IsUnit ((p.val : ℕ) : V) →
    IsHausdorff (Ideal.span {((p.val : ℕ) : V)}) V →
    ∃ (i : Fin m) (V' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : ValuationRing V')
      (e : V →+* V') (b : T i →+* V'),
      Function.Injective e ∧ IsLocalHom e ∧ b.comp (f i) = e.comp a

variable (p C)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The generating coverings of
the pro-étale topology on affinoid perfectoid spaces: finite jointly surjective families of étale
maps, and pro-finite-étale covers. -/
@[expose] def proEtaleCovers : Precoverage (PerfectoidTest p C)ᵒᵖ where
  coverings X := {U | (∃ (m : ℕ) (Y : Fin m → PerfectoidTest p C) (f : ∀ i, X.unop ⟶ Y i),
      (∀ i, IsEtaleAffinoid p (testHom (f i))) ∧
      JointlySurjective p (fun i ↦ testHom (f i)) ∧
      U = Presieve.ofArrows (fun i ↦ op (Y i)) (fun i ↦ (f i).op)) ∨
    ∃ (Y : PerfectoidTest p C) (f : X.unop ⟶ Y), IsProFiniteEtaleCover f ∧
      U = Presieve.singleton f.op}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The pro-étale topology on
affinoid perfectoid spaces over `C`. Deviation: this is the big site on the basis of affinoid
perfectoid spaces, not the small pro-étale site of the generic fibre of `Y`. Affinoid perfectoids
form a basis of the latter and the two compute the same cohomology of `𝔸_inf`; on the big site the
generic fibre of `Y` enters as a presheaf (`genericFibreModule`), which makes `Rν_*` functorial in
`Y`. -/
@[expose] def proEtaleTopology : GrothendieckTopology (PerfectoidTest p C)ᵒᵖ :=
  (proEtaleCovers p C).toGrothendieck

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `p` is not a unit in a test
ring; this is the hypothesis needed for its tilt. -/
instance instFactPerfectoidTest (T : PerfectoidTest p C) :
    Fact ¬IsUnit ((p.val : ℕ) : (perfectoidRing p C).obj T) :=
  ⟨T.property.nonunit⟩

variable [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The sections `𝔸_inf(T) =
W(T^♭)` on an affinoid perfectoid space. -/
@[expose] def TestAinf (T : PerfectoidTest p C) : Type :=
  WittVector p.val (PreTilt ((perfectoidRing p C).obj T) p.val)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Ring structure on `W(T^♭)`.
-/
instance instCommRingTestAinf (T : PerfectoidTest p C) : CommRing (TestAinf p C T) :=
  inferInstanceAs (CommRing (WittVector p.val (PreTilt ((perfectoidRing p C).obj T) p.val)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The structure map `A_inf =
W(𝒪^♭) → W(T^♭)`. -/
@[expose] def testPeriodMap (T : PerfectoidTest p C) : Ainf(p.val, C) →+* TestAinf p C T :=
  WittVector.map (PreTilt.map p.val (algebraMap (valuationRing C) ((perfectoidRing p C).obj T)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `W(T^♭)` is an algebra over
`A_inf`. -/
instance instAlgebraTestAinf (T : PerfectoidTest p C) : Algebra Ainf(p.val, C) (TestAinf p C T) :=
  (testPeriodMap p C T).toAlgebra

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Functoriality of `W(T^♭)`
in the test object. -/
@[expose] def testAinfMap {T T' : PerfectoidTest p C} (f : T ⟶ T') :
    TestAinf p C T →ₐ[Ainf(p.val, C)] TestAinf p C T' :=
  { (WittVector.map (PreTilt.map p.val (testHom f)) : TestAinf p C T →+* TestAinf p C T') with
    commutes' := fun a ↦ by
      have e : (testHom f).comp (algebraMap (valuationRing C) ((perfectoidRing p C).obj T)) =
          algebraMap (valuationRing C) ((perfectoidRing p C).obj T') :=
        ((perfectoidRing p C).map f).hom.comp_algebraMap
      change WittVector.map _ (WittVector.map _ a) = WittVector.map _ a
      rw [← e, PreTilt.map_comp]
      rfl }

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The functor `T ↦ W(T^♭)` to
`A_inf`-algebras. -/
@[expose] def testPeriodAlg : PerfectoidTest p C ⥤ CommAlgCat.{0} (Ainf(p.val, C)) where
  obj T := CommAlgCat.of _ (TestAinf p C T)
  map f := CommAlgCat.ofHom (testAinfMap p C f)
  map_id T := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    change WittVector.map (PreTilt.map p.val (RingHom.id ((perfectoidRing p C).obj T))) x = x
    rw [PreTilt.map_id]
    exact congrArg (fun h : TestAinf p C T →+* TestAinf p C T ↦ h x) (WittVector.map_id _)
  map_comp f g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    change WittVector.map (PreTilt.map p.val ((testHom g).comp (testHom f))) x = _
    rw [PreTilt.map_comp]
    rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The presheaf `𝔸_inf` of
`A_inf`-modules on affinoid perfectoid spaces. -/
@[expose] def periodPresheaf :
    (PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C))) :=
  unopUnop _ ⋙ testPeriodAlg p C ⋙
    forget₂ (CommAlgCat.{0} Ainf(p.val, C)) (AlgCat.{0} Ainf(p.val, C)) ⋙
    forget₂ (AlgCat.{0} Ainf(p.val, C)) (ModuleCat.{0} Ainf(p.val, C)) ⋙ largeMod (Ainf(p.val, C))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `𝔸_inf` is a sheaf for the
pro-étale topology on affinoid perfectoid test objects over the geometric base `(C, 𝒪)`. This is
stated only over the geometric base, since the scope of `IsPerfectoidTest` over an arbitrary
ultrametric field is wider than perfectoid algebras. It is not used below: the period sheaf is the
sheafification of the presheaf (`periodSheaf`), so that no descent theorem is built into it. -/
theorem periodPresheaf_isSheaf [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    Presheaf.IsSheaf (proEtaleTopology p C) (periodPresheaf p C) := by
  sorry

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The period sheaf `𝔸_inf`,
as the sheafification of the presheaf `periodPresheaf` for the pro-étale topology. Deviation: the
sheaf property of `periodPresheaf` over the geometric base is `periodPresheaf_isSheaf`; the sheaf
is defined by sheafification so that the later definitions do not depend on it. -/
@[expose] def periodSheaf :
    Sheaf (proEtaleTopology p C) (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :=
  (presheafToSheaf (proEtaleTopology p C) _).obj (periodPresheaf p C)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Sheaves of `A_inf`-modules
on the pro-étale site form an abelian category. -/
instance instAbelianProEtaleSheaves :
    Abelian (Sheaf (proEtaleTopology p C) (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) :=
  inferInstance

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. A K-injective resolution
`𝔸_inf → I` on the pro-étale site. -/
structure PeriodResolution where
  I : CochainComplex
    (Sheaf (proEtaleTopology p C) (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) ℤ
  kInjective : I.IsKInjective
  ι : (CochainComplex.singleFunctor _ 0).obj (periodSheaf p C) ⟶ I
  quasiIso : QuasiIso ι

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The sections of a presheaf
`F` over the generic fibre of `Spf A`: families `x_{T,u} ∈ F(T)`, for test objects `T` and maps `u :
A → T`, compatible with all maps of test objects. This is `Hom(h_A, F)` for the presheaf `h_A(T) =
Hom(A, T)` represented by the generic fibre. -/
@[expose] def genericFibreModule (A : CommAlgCat.{0} (valuationRing C))
    (F : (PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :
    Submodule (LargeRing (Ainf(p.val, C)))
      (∀ (T : PerfectoidTest p C), (A ⟶ (perfectoidRing p C).obj T) → F.obj (op (op T))) where
  carrier := {x | ∀ (T T' : PerfectoidTest p C) (v : T ⟶ T') (u : A ⟶ (perfectoidRing p C).obj T),
    (F.map v.op.op).hom (x T u) = x T' (u ≫ (perfectoidRing p C).map v)}
  add_mem' hx hy T T' v u := (map_add _ _ _).trans (congrArg₂ _ (hx T T' v u) (hy T T' v u))
  zero_mem' _ _ _ _ := map_zero _
  smul_mem' _ _ hx T T' v u := (map_smul _ _ _).trans (congrArg _ (hx T T' v u))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Characterizing lemma for
`genericFibreModule`. -/
theorem mem_genericFibreModule_iff (A : CommAlgCat.{0} (valuationRing C))
    (F : (PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C))))
    (x : ∀ T : PerfectoidTest p C, (A ⟶ (perfectoidRing p C).obj T) → F.obj (op (op T))) :
    x ∈ genericFibreModule p C A F ↔
      ∀ (T T' : PerfectoidTest p C) (v : T ⟶ T') (u : A ⟶ (perfectoidRing p C).obj T),
        (F.map v.op.op).hom (x T u) = x T' (u ≫ (perfectoidRing p C).map v) := by
  rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Sections over the generic
fibre of `Spf A`, as a functor of the presheaf. -/
@[expose] def genericFibre (A : CommAlgCat.{0} (valuationRing C)) :
    ((PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ⥤
      ModuleCat.{1} (LargeRing (Ainf(p.val, C))) where
  obj F := ModuleCat.of _ (genericFibreModule p C A F)
  map {F G} η := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨fun T u ↦ (η.app (op (op T))).hom (x.1 T u), fun T T' v u ↦ by
        have e := congrArg (fun f : F.obj (op (op T)) ⟶ G.obj (op (op T')) ↦ f.hom (x.1 T u))
          (η.naturality v.op.op)
        exact e.symm.trans (congrArg (η.app (op (op T'))).hom (x.2 T T' v u))⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun T ↦ funext fun u ↦ map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (funext fun T ↦ funext fun u ↦ map_smul _ _ _) }

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `genericFibre` is additive.
-/
instance instAdditiveGenericFibre (A : CommAlgCat.{0} (valuationRing C)) :
    (genericFibre p C A).Additive where
  map_add := rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Restriction of sections
along `A → A'`. -/
@[expose] def genericFibreRestrict {A A' : CommAlgCat.{0} (valuationRing C)} (f : A ⟶ A') :
    genericFibre p C A ⟶ genericFibre p C A' where
  app F := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨fun T u ↦ x.1 T (f ≫ u), fun T T' v u ↦ x.2 T T' v (f ≫ u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Sections over the generic
fibre of `Spf A` of a complex of presheaves, as a functor of `A`. -/
@[expose] def genericFibreComplex (P : CochainComplex
    ((PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ) :
    CommAlgCat.{0} (valuationRing C) ⥤
      CochainComplex (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ where
  obj A := ((genericFibre p C A).mapHomologicalComplex (.up ℤ)).obj P
  map f := (NatTrans.mapHomologicalComplex (genericFibreRestrict p C f) (.up ℤ)).app P
  map_id _ := rfl
  map_comp _ _ := rfl

variable {p C}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The complex of presheaves
underlying a K-injective resolution of `𝔸_inf`. -/
@[expose] def PeriodResolution.presheaf (Q : PeriodResolution p C) : CochainComplex
    ((PerfectoidTest p C)ᵒᵖᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ :=
  ((sheafToPresheaf (proEtaleTopology p C) _).mapHomologicalComplex (.up ℤ)).obj Q.I

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The functor `A ↦ RΓ((Spf
A)_C, 𝔸_inf)`, computed by a K-injective resolution. Read on opens of a formal scheme `Y` this is
the presheaf whose sheafification is `Rν_*𝔸_inf`. -/
@[expose] def PeriodResolution.sections (Q : PeriodResolution p C) :
    CommAlgCat.{0} (valuationRing C) ⥤
      CochainComplex (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ :=
  genericFibreComplex p C Q.presheaf

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `𝔸_inf` has a K-injective
resolution: the category of sheaves of `A_inf`-modules on the (small, `Type 1`-valued) site of test
objects is Grothendieck abelian, and every complex in such a category has a K-injective resolution
(Stacks Project, Tag 079P, via the installed `Stacks.Cohomology.moduleExistsKInjectiveResolution`). -/
theorem nonempty_periodResolution : Nonempty (PeriodResolution p C) := by
  let : IsGrothendieckAbelian.{1} (Sheaf (proEtaleTopology p C)
      (ModuleCat.{1} (LargeRing (Ainf(p.val, C))))) :=
    Sheaf.isGrothendieckAbelian_of_small _ _
  obtain ⟨I, f, hI, hf⟩ := Stacks.Cohomology.moduleExistsKInjectiveResolution _
    ((CochainComplex.singleFunctor _ (0 : ℤ)).obj (periodSheaf p C))
  exact ⟨I, hI, f, hf⟩

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Non-vacuity: the geometric
point `Spa(C, 𝒪)` is a test object. -/
theorem isPerfectoidTest_valuationRing [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    IsPerfectoidTest p C (CommAlgCat.of (valuationRing C) (valuationRing C)) := by
  have hp : ((p.val : ℕ) : C) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] C)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 p.property.ne_zero)
  have hp' : ((p.val : ℕ) : valuationRing C) ≠ 0 := fun h ↦ hp (by
    have := congrArg (Subtype.val : valuationRing C → C) h
    exact this)
  exact
    { nonunit := Fact.out
      complete := inferInstanceAs (IsAdicComplete
        (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C))
      regular := fun a b h ↦ mul_left_cancel₀ hp' h
      integrallyClosed := gbc_closedIn p C hp
      frobenius := fun x ↦ by
        obtain ⟨y, hy⟩ := gbc_exists_root p C x
        exact ⟨y, 0, by rw [mul_zero, add_zero]; exact hy.symm⟩
      ramified := gbc_exists_root p C _ }

end ProEtaleSite

/-! ### The derived décalage as a functor -/

section DerivedEta

universe u

variable {R : Type u} [CommRing R]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The degree-`i` term of `η_c
M` under the trivialization by `c^i`, with the divided differential recorded: the pairs `(x, y)`
with `dx = c·y` and `dy = 0`. On a complex with `c`-torsion-free terms `y` is determined by `x`, and
the pairs are the elements `x ∈ M^i` with `dx ∈ c M^{i+1}`. -/
@[expose] def etaTerm (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    Submodule R (M.X i × M.X (i + 1)) where
  carrier := {z | (M.d i (i + 1)).hom z.1 = c • z.2 ∧ (M.d (i + 1) (i + 1 + 1)).hom z.2 = 0}
  add_mem' hx hy := ⟨(map_add _ _ _).trans ((congrArg₂ _ hx.1 hy.1).trans (smul_add _ _ _).symm),
    (map_add _ _ _).trans ((congrArg₂ _ hx.2 hy.2).trans (add_zero _))⟩
  zero_mem' := ⟨(map_zero _).trans (smul_zero _).symm, map_zero _⟩
  smul_mem' _ _ hx := ⟨(map_smul _ _ _).trans ((congrArg _ hx.1).trans (smul_comm _ _ _)),
    (map_smul _ _ _).trans ((congrArg _ hx.2).trans (smul_zero _))⟩

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Characterizing lemma for
`etaTerm`. -/
theorem mem_etaTerm_iff (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (z : M.X i × M.X (i + 1)) : z ∈ etaTerm c M i ↔
      (M.d i (i + 1)).hom z.1 = c • z.2 ∧ (M.d (i + 1) (i + 1 + 1)).hom z.2 = 0 := by
  rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential of `η_c
M`: `x ↦ dx/c`, that is `(x, y) ↦ (y, 0)`. -/
@[expose] def etaDiff (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    etaTerm c M i →ₗ[R] etaTerm c M (i + 1) where
  toFun z := ⟨(z.1.2, 0), z.2.2.trans (smul_zero _).symm, map_zero _⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential of `η_c M`
squares to zero. -/
theorem etaDiff_comp (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    ModuleCat.ofHom (etaDiff c M i) ≫ ModuleCat.ofHom (etaDiff c M (i + 1)) = 0 :=
  rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Functoriality of the terms
of `η_c M`. -/
@[expose] def etaMap (c : R) {M N : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N) (i : ℤ) :
    etaTerm c M i →ₗ[R] etaTerm c N i where
  toFun z := ⟨((f.f i).hom z.1.1, (f.f (i + 1)).hom z.1.2),
    (congrArg (fun g : M.X i ⟶ N.X (i + 1) ↦ g.hom z.1.1) (f.comm i (i + 1))).trans
      ((congrArg (f.f (i + 1)).hom z.2.1).trans (map_smul _ _ _)),
    (congrArg (fun g : M.X (i + 1) ⟶ N.X (i + 1 + 1) ↦ g.hom z.1.2)
      (f.comm (i + 1) (i + 1 + 1))).trans
      ((congrArg (f.f (i + 1 + 1)).hom z.2.2).trans (map_zero _))⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The complex `η_c M`. -/
@[expose] def etaObj (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of R (etaTerm c M i))
    (fun i ↦ ModuleCat.ofHom (etaDiff c M i)) (etaDiff_comp c M)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential of
`etaObj`. -/
theorem etaObj_d (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    (etaObj c M).d i (i + 1) = ModuleCat.ofHom (etaDiff c M i) :=
  CochainComplex.of_d (fun i ↦ ModuleCat.of R (etaTerm c M i))
    (fun i ↦ ModuleCat.ofHom (etaDiff c M i)) i

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The functor `η_c` on
complexes. It is the décalage on complexes with `c`-torsion-free terms. -/
@[expose] def etaComplex (c : R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := etaObj c M
  map {M N} f :=
    { f := fun i ↦ ModuleCat.ofHom (etaMap c f i)
      comm' := by
        rintro i _ rfl
        refine (congrArg (ModuleCat.ofHom (etaMap c f i) ≫ ·) (etaObj_d c N i)).trans
          (Eq.trans ?_ (congrArg (· ≫ ModuleCat.ofHom (etaMap c f (i + 1)))
            (etaObj_d c M i)).symm)
        exact ModuleCat.hom_ext (LinearMap.ext fun z ↦
          Subtype.ext (Prod.ext rfl (map_zero _).symm)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The free module on the
elements of `N`, with the symbol of `0` set to zero. -/
@[expose] def ReducedFree (R : Type u) [CommRing R] (N : Type u) [AddCommGroup N] [Module R N] :
    Type u :=
  (N →₀ R) ⧸ Submodule.span R {Finsupp.single (0 : N) (1 : R)}

section ReducedFree

variable (N N' N'' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  [AddCommGroup N''] [Module R N'']

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Additive group structure on
`ReducedFree R N`. -/
instance instAddCommGroupReducedFree : AddCommGroup (ReducedFree R N) :=
  inferInstanceAs (AddCommGroup ((N →₀ R) ⧸ Submodule.span R {Finsupp.single (0 : N) (1 : R)}))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Module structure on
`ReducedFree R N`. -/
instance instModuleReducedFree : Module R (ReducedFree R N) :=
  inferInstanceAs (Module R ((N →₀ R) ⧸ Submodule.span R {Finsupp.single (0 : N) (1 : R)}))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The quotient map from the
free module on `N`. -/
@[expose] def freeSymbol : (N →₀ R) →ₗ[R] ReducedFree R N :=
  Submodule.mkQ (Submodule.span R {Finsupp.single (0 : N) (1 : R)})

variable {N N' N''}

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The symbol of `0` vanishes.
-/
theorem freeSymbol_zero (r : R) : freeSymbol (R := R) N (Finsupp.single 0 r) = 0 := by
  have h : Finsupp.single (0 : N) r = r • Finsupp.single (0 : N) (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact (congrArg (r • ·) ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_span_singleton_self _))).trans (smul_zero r)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Linear maps from
`ReducedFree R N` are determined on symbols. -/
theorem reducedFree_ext {L : Type*} [AddCommGroup L] [Module R L] {f g : ReducedFree R N →ₗ[R] L}
    (h : ∀ x : N, f (freeSymbol N (Finsupp.single x 1)) = g (freeSymbol N (Finsupp.single x 1))) :
    f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Functoriality of
`ReducedFree`. -/
@[expose] def reducedFreeMap (f : N →ₗ[R] N') : ReducedFree R N →ₗ[R] ReducedFree R N' :=
  Submodule.liftQ _ ((freeSymbol N').comp (Finsupp.lmapDomain R R f)) (by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine (congrArg (freeSymbol N') Finsupp.mapDomain_single).trans ?_
    rw [map_zero]
    exact freeSymbol_zero 1)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `reducedFreeMap` on
symbols. -/
theorem reducedFreeMap_symbol (f : N →ₗ[R] N') (x : N) (r : R) :
    reducedFreeMap f (freeSymbol N (Finsupp.single x r)) =
      freeSymbol N' (Finsupp.single (f x) r) :=
  congrArg (freeSymbol N') Finsupp.mapDomain_single

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The evaluation map
`ReducedFree R N → N`. -/
@[expose] def reducedFreeCounit (N : Type u) [AddCommGroup N] [Module R N] :
    ReducedFree R N →ₗ[R] N :=
  Submodule.liftQ _ (Finsupp.linearCombination R (id : N → N)) (by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (Finsupp.linearCombination_single R (1 : R) (0 : N)).trans (smul_zero _))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `reducedFreeCounit` on
symbols. -/
theorem reducedFreeCounit_symbol (x : N) (r : R) :
    reducedFreeCounit N (freeSymbol N (Finsupp.single x r)) = r • x :=
  Finsupp.linearCombination_single R r x

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `ReducedFree` preserves
identities. -/
theorem reducedFreeMap_id : reducedFreeMap (LinearMap.id : N →ₗ[R] N) = LinearMap.id :=
  reducedFree_ext fun x ↦ reducedFreeMap_symbol _ x 1

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `ReducedFree` preserves
composition. -/
theorem reducedFreeMap_comp (f : N →ₗ[R] N') (g : N' →ₗ[R] N'') :
    reducedFreeMap (g.comp f) = (reducedFreeMap g).comp (reducedFreeMap f) :=
  reducedFree_ext fun x ↦ (reducedFreeMap_symbol _ x 1).trans
    ((congrArg (reducedFreeMap g) (reducedFreeMap_symbol f x 1)).trans
      (reducedFreeMap_symbol g (f x) 1)).symm

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `ReducedFree` preserves
zero maps. -/
theorem reducedFreeMap_zero : reducedFreeMap (0 : N →ₗ[R] N') = 0 :=
  reducedFree_ext fun x ↦ (reducedFreeMap_symbol _ x 1).trans (freeSymbol_zero 1)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The evaluation map is
natural. -/
theorem reducedFreeCounit_map (f : N →ₗ[R] N') (z : ReducedFree R N) :
    reducedFreeCounit N' (reducedFreeMap f z) = f (reducedFreeCounit N z) :=
  congrArg (fun h : ReducedFree R N →ₗ[R] N' ↦ h z)
    (reducedFree_ext (f := (reducedFreeCounit N').comp (reducedFreeMap f))
      (g := f.comp (reducedFreeCounit N)) fun x ↦
        ((congrArg (reducedFreeCounit N') (reducedFreeMap_symbol f x 1)).trans
          (reducedFreeCounit_symbol _ 1)).trans
        ((one_smul R (f x)).trans (congrArg f ((reducedFreeCounit_symbol x 1).trans
          (one_smul R x))).symm))

end ReducedFree

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The degree-`i` term of the
functorial torsion-free resolution of `M`: pairs `(k, a)` in `F(M^{i+1}) × F(M^i)` with `k` of
evaluation zero, `F` being `ReducedFree`. -/
@[expose] def freeTerm (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    Submodule R (ReducedFree R (M.X (i + 1)) × ReducedFree R (M.X i)) :=
  LinearMap.ker ((reducedFreeCounit (R := R) (M.X (i + 1))).comp (LinearMap.fst R _ _))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential `(k, a) ↦
(-F(d)k, F(d)a + k)` of the torsion-free resolution. The complex is the cone of the inclusion of the
kernel of `F(M) → M`. -/
@[expose] def freeDiff (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    freeTerm M i →ₗ[R] freeTerm M (i + 1) where
  toFun z := ⟨(-reducedFreeMap (M.d (i + 1) (i + 1 + 1)).hom z.1.1,
      reducedFreeMap (M.d i (i + 1)).hom z.1.2 + z.1.1), by
    refine (map_neg (reducedFreeCounit _) _).trans (neg_eq_zero.2 ?_)
    exact (reducedFreeCounit_map _ _).trans ((congrArg _ z.2).trans (map_zero _))⟩
  map_add' x y := Subtype.ext (Prod.ext
    ((congrArg Neg.neg (map_add _ _ _)).trans (neg_add _ _))
    ((congrArg (· + _) (map_add _ _ _)).trans (add_add_add_comm _ _ _ _)))
  map_smul' r x := Subtype.ext (Prod.ext
    ((congrArg Neg.neg (map_smul _ _ _)).trans (smul_neg _ _).symm)
    ((congrArg (· + _) (map_smul _ _ _)).trans (smul_add _ _ _).symm))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `F(d)F(d) = 0`. -/
theorem reducedFreeMap_d_d (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j k : ℤ)
    (z : ReducedFree R (M.X i)) :
    reducedFreeMap (M.d j k).hom (reducedFreeMap (M.d i j).hom z) = 0 := by
  have h : (M.d j k).hom.comp (M.d i j).hom = 0 := congrArg ModuleCat.Hom.hom (M.d_comp_d i j k)
  exact (congrArg (fun h : ReducedFree R (M.X i) →ₗ[R] _ ↦ h z)
    ((reducedFreeMap_comp _ _).symm.trans ((congrArg reducedFreeMap h).trans reducedFreeMap_zero)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential of the
torsion-free resolution squares to zero. -/
theorem freeDiff_comp (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    ModuleCat.ofHom (freeDiff M i) ≫ ModuleCat.ofHom (freeDiff M (i + 1)) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ Subtype.ext (Prod.ext ?_ ?_))
  · change -reducedFreeMap _ (-reducedFreeMap _ z.1.1) = 0
    rw [map_neg, reducedFreeMap_d_d, neg_zero, neg_zero]
  · change reducedFreeMap _ (reducedFreeMap _ z.1.2 + z.1.1) + -reducedFreeMap _ z.1.1 = 0
    rw [map_add, reducedFreeMap_d_d, zero_add, add_neg_cancel]

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. Functoriality of the terms
of the torsion-free resolution. -/
@[expose] def freeMap {M N : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N) (i : ℤ) :
    freeTerm M i →ₗ[R] freeTerm N i where
  toFun z := ⟨(reducedFreeMap (f.f (i + 1)).hom z.1.1, reducedFreeMap (f.f i).hom z.1.2),
    (reducedFreeCounit_map _ _).trans ((congrArg _ z.2).trans (map_zero _))⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The torsion-free resolution
of a complex. -/
@[expose] def freeObj (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of R (freeTerm M i))
    (fun i ↦ ModuleCat.ofHom (freeDiff M i)) (freeDiff_comp M)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The differential of
`freeObj`. -/
theorem freeObj_d (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    (freeObj M).d i (i + 1) = ModuleCat.ofHom (freeDiff M i) :=
  CochainComplex.of_d (fun i ↦ ModuleCat.of R (freeTerm M i))
    (fun i ↦ ModuleCat.ofHom (freeDiff M i)) i

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `F` carries the commutation
of a cochain map with differentials to the same commutation. -/
theorem reducedFreeMap_comm {M N : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N) (i j : ℤ)
    (z : ReducedFree R (M.X i)) :
    reducedFreeMap (N.d i j).hom (reducedFreeMap (f.f i).hom z) =
      reducedFreeMap (f.f j).hom (reducedFreeMap (M.d i j).hom z) := by
  have h : (N.d i j).hom.comp (f.f i).hom = (f.f j).hom.comp (M.d i j).hom :=
    congrArg ModuleCat.Hom.hom (f.comm i j)
  exact congrArg (fun h : ReducedFree R (M.X i) →ₗ[R] _ ↦ h z)
    ((reducedFreeMap_comp _ _).symm.trans ((congrArg reducedFreeMap h).trans
      (reducedFreeMap_comp _ _)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The torsion-free resolution
as a functor of complexes. -/
@[expose] def freeResolve :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := freeObj M
  map {M N} f :=
    { f := fun i ↦ ModuleCat.ofHom (freeMap f i)
      comm' := by
        rintro i _ rfl
        refine (congrArg (ModuleCat.ofHom (freeMap f i) ≫ ·) (freeObj_d N i)).trans
          (Eq.trans ?_ (congrArg (· ≫ ModuleCat.ofHom (freeMap f (i + 1)))
            (freeObj_d M i)).symm)
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ Subtype.ext (Prod.ext ?_ ?_))
        · exact (congrArg Neg.neg (reducedFreeMap_comm f _ _ z.1.1)).trans (map_neg _ _).symm
        · exact (congrArg (· + _) (reducedFreeMap_comm f _ _ z.1.2)).trans (map_add _ _ _).symm }
  map_id M := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
      Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg (fun h : ReducedFree R (M.X (i + 1)) →ₗ[R] _ ↦ h z.1.1) reducedFreeMap_id
    · exact congrArg (fun h : ReducedFree R (M.X i) →ₗ[R] _ ↦ h z.1.2) reducedFreeMap_id
  map_comp {M N L} f g := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
      Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg (fun h : ReducedFree R (M.X (i + 1)) →ₗ[R] _ ↦ h z.1.1)
        (reducedFreeMap_comp _ _)
    · exact congrArg (fun h : ReducedFree R (M.X i) →ₗ[R] _ ↦ h z.1.2) (reducedFreeMap_comp _ _)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The natural map from the
torsion-free resolution to the complex. -/
@[expose] def freeCounit : freeResolve (R := R) ⟶ 𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) where
  app M :=
    { f := fun i ↦ ModuleCat.ofHom
        ((reducedFreeCounit (M.X i)).comp ((LinearMap.snd R _ _).comp (freeTerm M i).subtype))
      comm' := by
        rintro i _ rfl
        refine Eq.trans ?_ (congrArg (· ≫ ModuleCat.ofHom ((reducedFreeCounit (M.X (i + 1))).comp
          ((LinearMap.snd R _ _).comp (freeTerm M (i + 1)).subtype))) (freeObj_d M i)).symm
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
        exact ((map_add _ _ _).trans ((congrArg₂ _ (reducedFreeCounit_map _ _) z.2).trans
          (add_zero _))).symm }
  naturality M N f := HomologicalComplex.hom_ext _ _ fun i ↦
    ModuleCat.hom_ext (LinearMap.ext fun z ↦ reducedFreeCounit_map _ _)

section GbcFree

/-- Coefficient of a nonzero symbol on `ReducedFree`. -/
private def gbc_coeff (N : Type u) [AddCommGroup N] [Module R N] (x : N) (hx : x ≠ 0) :
    ReducedFree R N →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.lapply x) (by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Finsupp.single_eq_of_ne hx)

private theorem gbc_reducedFree_eq_zero (N : Type u) [AddCommGroup N] [Module R N]
    (z : ReducedFree R N) (h : ∀ x hx, gbc_coeff (R := R) N x hx z = 0) : z = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ z
  have hf : f = Finsupp.single 0 (f 0) := by
    ext x
    by_cases hx : x = 0
    · subst hx; exact Finsupp.single_eq_same.symm
    · exact (h x hx).trans (Finsupp.single_eq_of_ne hx).symm
  rw [hf]
  exact freeSymbol_zero (f 0)

private theorem gbc_reducedFree_regular {c : R} (hc : IsSMulRegular R c) (N : Type u)
    [AddCommGroup N] [Module R N] : IsSMulRegular (ReducedFree R N) c := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun z hz ↦ ?_
  refine gbc_reducedFree_eq_zero N z fun x hx ↦ ?_
  exact isSMulRegular_iff_right_eq_zero_of_smul.1 hc _
    ((map_smul _ c z).symm.trans ((congrArg _ hz).trans (map_zero _)))

/-- A termwise surjective map of complexes of modules whose kernel is acyclic (stated on
elements) is a quasi-isomorphism. -/
private theorem gbc_quasiIso_of_surjective {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : C ⟶ D) (hs : ∀ i, Function.Surjective (p.f i).hom)
    (hk : ∀ (i : ℤ) (x : C.X (i + 1)), (p.f (i + 1)).hom x = 0 →
      (C.d (i + 1) (i + 1 + 1)).hom x = 0 →
      ∃ y : C.X i, (p.f i).hom y = 0 ∧ (C.d i (i + 1)).hom y = x) :
    QuasiIso p := by
  have hepi : Epi p := HomologicalComplex.epi_of_epi_f p
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (hs i))
  let Sq : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : Sq.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := (inferInstance : Mono (kernel.ι p))
      epi_g := hepi }
  have hdeg : ∀ j (x : C.X j), (p.f j).hom x = 0 →
      ∃ n : (kernel p).X j, ((kernel.ι p).f j).hom n = x := by
    intro j x hx
    have hj := (HomologicalComplex.exact_iff_degreewise_exact Sq).mp hS.exact j
    rw [ShortComplex.moduleCat_exact_iff] at hj
    exact hj x hx
  have hinj : ∀ j, Function.Injective ((kernel.ι p).f j).hom := fun j => by
    have h1 : Mono ((HomologicalComplex.eval _ _ j).map (kernel.ι p)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h1
  have hzero : ∀ j (n : (kernel p).X j), (p.f j).hom (((kernel.ι p).f j).hom n) = 0 :=
    fun j n => by
      have h0 : (kernel.ι p).f j ≫ p.f j = 0 := by
        rw [← HomologicalComplex.comp_f, kernel.condition]
        rfl
      exact congrArg (fun f => f.hom n) h0
  have hacyc : ∀ j, (kernel p).ExactAt j := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro n hn
    have hn' : ((kernel p).d (i + 1) (i + 1 + 1)).hom n = 0 := hn
    obtain ⟨y, hy0, hy⟩ := hk i (((kernel.ι p).f (i + 1)).hom n) (hzero _ n) (by
      rw [← ModuleCat.comp_apply, (kernel.ι p).comm, ModuleCat.comp_apply, hn', map_zero])
    obtain ⟨m, rfl⟩ := hdeg i y hy0
    refine ⟨m, hinj (i + 1) ?_⟩
    have h3 : ((kernel.ι p).f (i + 1)).hom (((kernel p).d i (i + 1)).hom m) =
        (C.d i (i + 1)).hom (((kernel.ι p).f i).hom m) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (kernel.ι p).comm]
    exact h3.trans hy
  have hz : ∀ j, IsZero ((kernel p).homology j) := fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hacyc j)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have hepi' : Epi (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₃ i (i + 1) (by simp)).epi_f ((hz (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private theorem gbc_freeObj_d_apply (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (z : freeTerm M i) :
    ((freeObj M).d i (i + 1)).hom z = freeDiff M i z :=
  congrArg (fun g : (freeObj M).X i ⟶ (freeObj M).X (i + 1) ↦ g.hom z) (freeObj_d M i)

end GbcFree

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The torsion-free resolution
is a quasi-isomorphism. -/
theorem freeCounit_quasiIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso (freeCounit.app M) := by
  refine gbc_quasiIso_of_surjective _ (fun i x ↦ ?_) fun i z hz hd ↦ ?_
  · exact ⟨⟨(0, freeSymbol _ (Finsupp.single x 1)), map_zero (reducedFreeCounit (R := R) (M.X (i + 1)))⟩,
      (reducedFreeCounit_symbol x 1).trans (one_smul R x)⟩
  · have hd' : freeDiff M (i + 1) z = 0 := (gbc_freeObj_d_apply M (i + 1) z).symm.trans hd
    have h2 : reducedFreeMap (M.d (i + 1) (i + 1 + 1)).hom z.1.2 + z.1.1 = 0 :=
      congrArg (fun w : freeTerm M (i + 1 + 1) ↦ w.1.2) hd'
    refine ⟨⟨(z.1.2, 0), hz⟩, map_zero (reducedFreeCounit (R := R) (M.X i)), (gbc_freeObj_d_apply M i _).trans
      (Subtype.ext (Prod.ext (neg_eq_of_add_eq_zero_right h2) ?_))⟩
    exact (congrArg (· + z.1.2) (map_zero _)).trans (zero_add _)

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The terms of the
torsion-free resolution are torsion free for every regular scalar. -/
theorem freeResolve_regular {c : R} (hc : IsSMulRegular R c)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    IsSMulRegular ((freeResolve.obj M).X i) c := fun _ _ h ↦
  Subtype.ext (Prod.ext
    (gbc_reducedFree_regular hc _ (congrArg (fun z : freeTerm M i ↦ z.1.1) h))
    (gbc_reducedFree_regular hc _ (congrArg (fun z : freeTerm M i ↦ z.1.2) h)))

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. The derived décalage
`Lη_c`, as a functor on complexes: `η_c` of the functorial torsion-free resolution. A functor is
needed here because `Lη_μ` is applied to `Rν_*𝔸_inf` on all opens at once; upstream, `IsLEta` is a
relation between two objects. -/
@[expose] def leta (c : R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  freeResolve ⋙ etaComplex c

end DerivedEta

section GbcCEta

universe u

variable {R : Type u} [CommRing R]

/-- The class of a cocycle vanishes exactly when it is a coboundary. -/
private theorem gbcC_class_zero_iff (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (x : K.X (i + 1)) (hx : (K.d (i + 1) (i + 1 + 1)).hom x = 0) :
    (K.homologyπ (i + 1)).hom (K.cyclesMk x (i + 1 + 1) (by simp) hx) = 0 ↔
      ∃ n : K.X i, (K.d i (i + 1)).hom n = x := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι (i + 1))).mp inferInstance
  have key : (K.homologyι (i + 1)).hom ((K.homologyπ (i + 1)).hom
      (K.cyclesMk x (i + 1 + 1) (by simp) hx)) = (K.pOpcycles (i + 1)).hom x := by
    refine (ConcreteCategory.congr_hom (K.homology_π_ι (i + 1)) _).trans ?_
    exact congrArg (K.pOpcycles (i + 1)).hom (K.i_cyclesMk x (i + 1 + 1) (by simp) hx)
  have h := (K.sc (i + 1)).moduleCat_pOpcycles_eq_zero_iff x
  change (K.pOpcycles (i + 1)).hom x = 0 ↔
    ∃ n : K.X ((ComplexShape.up ℤ).prev (i + 1)),
      (K.d ((ComplexShape.up ℤ).prev (i + 1)) (i + 1)).hom n = x at h
  rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)] at h
  rw [← h, ← key]
  exact ⟨fun e ↦ by rw [e, map_zero], fun e ↦ hi (e.trans (map_zero _).symm)⟩

private theorem gbcC_class_surjective (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (z : K.homology i) : ∃ (x : K.X i) (hx : (K.d i (i + 1)).hom x = 0),
      (K.homologyπ i).hom (K.cyclesMk x (i + 1) (by simp) hx) = z := by
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  refine ⟨(K.iCycles i).hom w, ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) w, ?_⟩
  exact congrArg (K.homologyπ i).hom ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
    (K.i_cyclesMk _ _ _ _))

private theorem gbcC_homologyMap_class {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L)
    (i : ℤ) (x : K.X i) (hx : (K.d i (i + 1)).hom x = 0)
    (hy : (L.d i (i + 1)).hom ((g.f i).hom x) = 0) :
    (HomologicalComplex.homologyMap g i).hom
        ((K.homologyπ i).hom (K.cyclesMk x (i + 1) (by simp) hx)) =
      (L.homologyπ i).hom (L.cyclesMk ((g.f i).hom x) (i + 1) (by simp) hy) := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g i) _).trans ?_
  refine congrArg (L.homologyπ i).hom
    ((ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance ?_)
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g i) _).trans ?_
  exact (congrArg (g.f i).hom (K.i_cyclesMk x (i + 1) (by simp) hx)).trans
    (L.i_cyclesMk ((g.f i).hom x) (i + 1) (by simp) hy).symm

private theorem gbcC_comm {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) (i j : ℤ)
    (x : K.X i) : (L.d i j).hom ((g.f i).hom x) = (g.f j).hom ((K.d i j).hom x) :=
  ConcreteCategory.congr_hom (g.comm i j) x

/-- Quasi-isomorphisms of complexes of modules, on elements. -/
private theorem gbcC_quasiIso_iff {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) :
    QuasiIso g ↔ ∀ i : ℤ,
      (∀ x : K.X (i + 1), (K.d (i + 1) (i + 1 + 1)).hom x = 0 →
        (∃ n : L.X i, (L.d i (i + 1)).hom n = (g.f (i + 1)).hom x) →
        ∃ m : K.X i, (K.d i (i + 1)).hom m = x) ∧
      ∀ y : L.X (i + 1), (L.d (i + 1) (i + 1 + 1)).hom y = 0 →
        ∃ x : K.X (i + 1), (K.d (i + 1) (i + 1 + 1)).hom x = 0 ∧
          ∃ n : L.X i, (L.d i (i + 1)).hom n = (g.f (i + 1)).hom x - y := by
  have hz : ∀ (i : ℤ) (x : K.X i), (K.d i (i + 1)).hom x = 0 →
      (L.d i (i + 1)).hom ((g.f i).hom x) = 0 := fun i x hx ↦
    (gbcC_comm g i (i + 1) x).trans ((congrArg _ hx).trans (map_zero _))
  have hs : ∀ (i : ℤ) (y y' : L.X i) (hy : (L.d i (i + 1)).hom y = 0)
      (hy' : (L.d i (i + 1)).hom y' = 0) (hd : (L.d i (i + 1)).hom (y - y') = 0),
      (L.homologyπ i).hom (L.cyclesMk (y - y') (i + 1) (by simp) hd) =
        (L.homologyπ i).hom (L.cyclesMk y (i + 1) (by simp) hy) -
          (L.homologyπ i).hom (L.cyclesMk y' (i + 1) (by simp) hy') := fun i y y' hy hy' hd ↦ by
    rw [← map_sub]
    refine congrArg (L.homologyπ i).hom
      ((ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance ?_)
    refine (L.i_cyclesMk _ _ _ _).trans (Eq.trans ?_ (map_sub (L.iCycles i).hom _ _).symm)
    exact (congrArg₂ _ (L.i_cyclesMk _ _ _ _) (L.i_cyclesMk _ _ _ _)).symm
  rw [quasiIso_iff]
  constructor
  · intro H i
    obtain ⟨h1, h2⟩ := (ConcreteCategory.isIso_iff_bijective _).mp
      ((quasiIsoAt_iff_isIso_homologyMap g (i + 1)).mp (H (i + 1)))
    refine ⟨fun x hx hn ↦ (gbcC_class_zero_iff K i x hx).1 (h1 ?_), fun y hy ↦ ?_⟩
    · refine ((gbcC_homologyMap_class g _ x hx (hz _ x hx)).trans
        ((gbcC_class_zero_iff L i _ _).2 hn)).trans (map_zero _).symm
    · obtain ⟨z, hz'⟩ := h2 ((L.homologyπ (i + 1)).hom
        (L.cyclesMk y (i + 1 + 1) (by simp) hy))
      obtain ⟨x, hx, rfl⟩ := gbcC_class_surjective K _ z
      have hd : (L.d (i + 1) (i + 1 + 1)).hom ((g.f (i + 1)).hom x - y) = 0 := by
        rw [map_sub, hz _ x hx, hy, sub_zero]
      refine ⟨x, hx, (gbcC_class_zero_iff L i _ hd).1 ?_⟩
      rw [hs _ _ _ (hz _ x hx) hy hd, sub_eq_zero]
      exact (gbcC_homologyMap_class g _ x hx (hz _ x hx)).symm.trans hz'
  · intro H j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
    obtain ⟨h1, h2⟩ := H i
    refine ⟨(injective_iff_map_eq_zero (HomologicalComplex.homologyMap g (i + 1)).hom).2
      fun z e ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := gbcC_class_surjective K _ z
      rw [gbcC_homologyMap_class g _ x hx (hz _ x hx)] at e
      exact (gbcC_class_zero_iff K i x hx).2 (h1 x hx ((gbcC_class_zero_iff L i _ _).1 e))
    · obtain ⟨y, hy, rfl⟩ := gbcC_class_surjective L _ z
      obtain ⟨x, hx, hn⟩ := h2 y hy
      refine ⟨_, (gbcC_homologyMap_class g _ x hx (hz _ x hx)).trans ?_⟩
      have hd : (L.d (i + 1) (i + 1 + 1)).hom ((g.f (i + 1)).hom x - y) = 0 := by
        rw [map_sub, hz _ x hx, hy, sub_zero]
      rw [← sub_eq_zero, ← hs _ _ _ (hz _ x hx) hy hd]
      exact (gbcC_class_zero_iff L i _ hd).2 hn

/-- The differential of `η_c M` on elements. -/
private theorem gbcC_etaObj_d (c : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (z : etaTerm c M i) :
    (((etaObj c M).d i (i + 1)).hom z : etaTerm c M (i + 1)) = etaDiff c M i z :=
  congrArg (fun g : (etaObj c M).X i ⟶ (etaObj c M).X (i + 1) ↦ g.hom z) (etaObj_d c M i)

/-- `η_c`, in the form `etaComplex`, preserves quasi-isomorphisms. No regularity is needed, since the
divided differential is part of the data. -/
private theorem gbcC_eta_quasiIso (c : R) {M N : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N)
    (hf : QuasiIso f) : QuasiIso ((etaComplex c).map f) := by
  rw [gbcC_quasiIso_iff] at hf ⊢
  intro i
  obtain ⟨h1, h2⟩ := hf i
  constructor
  · rintro (z : etaTerm c M (i + 1)) hz ⟨(n : etaTerm c N i), hn⟩
    have hz0 : z.1.2 = 0 := congrArg (fun w : etaTerm c M (i + 1 + 1) ↦ w.1.1)
      ((gbcC_etaObj_d c M (i + 1) z).symm.trans hz)
    have hn' : n.1.2 = (f.f (i + 1)).hom z.1.1 := congrArg (fun w : etaTerm c N (i + 1) ↦ w.1.1)
      ((gbcC_etaObj_d c N i n).symm.trans hn)
    have hzd : (M.d (i + 1) (i + 1 + 1)).hom z.1.1 = 0 := by rw [z.2.1, hz0, smul_zero]
    obtain ⟨m, hm⟩ := h1 (c • z.1.1) (by rw [map_smul, hzd, smul_zero])
      ⟨n.1.1, by rw [n.2.1, hn', map_smul]⟩
    let w : etaTerm c M i := ⟨(m, z.1.1), hm, hzd⟩
    exact ⟨w, (gbcC_etaObj_d c M i w).trans (Subtype.ext (Prod.ext rfl hz0.symm))⟩
  · rintro (z : etaTerm c N (i + 1)) hz
    have hz0 : z.1.2 = 0 := congrArg (fun w : etaTerm c N (i + 1 + 1) ↦ w.1.1)
      ((gbcC_etaObj_d c N (i + 1) z).symm.trans hz)
    have hzd : (N.d (i + 1) (i + 1 + 1)).hom z.1.1 = 0 := by rw [z.2.1, hz0, smul_zero]
    obtain ⟨x, hx, n, hn⟩ := h2 z.1.1 hzd
    let w : etaTerm c M (i + 1) := ⟨(x, 0), hx.trans (smul_zero c).symm, map_zero _⟩
    let v : etaTerm c N i := ⟨(c • n, (f.f (i + 1)).hom x - z.1.1),
      (map_smul _ _ _).trans (congrArg (c • ·) hn), by
        rw [← hn]
        exact ConcreteCategory.congr_hom (N.d_comp_d i (i + 1) (i + 1 + 1)) n⟩
    refine ⟨w, (gbcC_etaObj_d c M (i + 1) w).trans rfl, v,
      (gbcC_etaObj_d c N i v).trans (Subtype.ext (Prod.ext rfl ?_))⟩
    change 0 = (f.f (i + 1 + 1)).hom 0 - z.1.2
    rw [hz0, map_zero, sub_zero]

/-- Auxiliary to Complete Definition A.7.6.11, p. 595. `Lη_c` preserves quasi-isomorphisms, for
every scalar `c`. Public since the uniqueness of `AΩ` in the next file uses it. -/
theorem gbcC_leta_quasiIso (c : R) {M N : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N)
    (hf : QuasiIso f) : QuasiIso ((leta c).map f) := by
  refine gbcC_eta_quasiIso c (freeResolve.map f) ?_
  have hM := freeCounit_quasiIso M
  have hN := freeCounit_quasiIso N
  have e : freeResolve.map f ≫ freeCounit.app N = freeCounit.app M ≫ f := freeCounit.naturality f
  have : QuasiIso (freeResolve.map f ≫ freeCounit.app N) := by rw [e]; infer_instance
  exact quasiIso_of_comp_right (freeResolve.map f) (freeCounit.app N)

end GbcCEta

section GbcCDecalage

/-- On a complex with `c`-torsion-free terms `etaObj` is the décalage of §I.3.1.3. -/
private theorem gbcC_eta_decalage {R : Type} [CommRing R] (c : R)
    (M : CochainComplex (ModuleCat.{0} R) ℤ) (hM : ∀ i, IsSMulRegular (M.X i) c) :
    Nonempty (etaObj c M ≅ Masullo.ADII.Hab.decalage c M hM) := by
  let g (i : ℤ) : etaTerm c M i →ₗ[R] Masullo.ADII.Hab.decalageCycles c M i :=
    { toFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, z.2.1.symm⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg (i : ℤ) : Function.Bijective (g i) := by
    constructor
    · intro x y e
      have e1 : x.1.1 = y.1.1 := congrArg Subtype.val e
      refine Subtype.ext (Prod.ext e1 (hM (i + 1) ?_))
      exact x.2.1.symm.trans ((congrArg _ e1).trans y.2.1)
    · intro x
      exact ⟨⟨(x.1, Masullo.ADII.Hab.decalageDiv c M hM i x),
        (Masullo.ADII.Hab.smul_decalageDiv c M hM i x).symm,
        Masullo.ADII.Hab.d_decalageDiv c M hM i x⟩, rfl⟩
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (LinearEquiv.ofBijective (g i) (hg i)).toModuleIso) ?_⟩
  rintro i _ rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun (z : etaTerm c M i) ↦ ?_)
  refine (ConcreteCategory.congr_hom (Masullo.ADII.Hab.decalage_d c M hM i) (g i z)).trans
    (Eq.trans ?_ (congrArg (g (i + 1)) (gbcC_etaObj_d c M i z)).symm)
  refine Subtype.ext (hM (i + 1) ?_)
  exact (Masullo.ADII.Hab.smul_decalageDiv c M hM i (g i z)).trans z.2.1

end GbcCDecalage

/-- Paper: Complete Definition A.7.6.11 (ADI Definition 7.6.10), p. 595. `leta` agrees with the
derived décalage `IsLEta` of §I.3.1.3. -/
theorem leta_isLEta {R : Type} [CommRing R] {c : R} (hc : IsSMulRegular R c)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    Masullo.ADII.Hab.IsLEta c (DerivedCategory.Q.obj K)
      (DerivedCategory.Q.obj ((leta c).obj K)) := by
  have hq := freeCounit_quasiIso K
  obtain ⟨e⟩ := gbcC_eta_decalage c (freeResolve.obj K) (freeResolve_regular hc K)
  exact ⟨hc, freeResolve.obj K, freeResolve_regular hc K,
    ⟨asIso (DerivedCategory.Q.map (freeCounit.app K))⟩, ⟨DerivedCategory.Q.mapIso e.symm⟩⟩
