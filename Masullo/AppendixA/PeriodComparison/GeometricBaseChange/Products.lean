module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.AOmega

/-! Complete Proposition A.7.6.14, p. 596: strict models of `𝔸_inf`, the décalage map and the
realization of `AΩ` as a functor to strict algebras (fourth part of `GeometricBaseChange`). -/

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

/-! ### Proposition A.7.6.14: multiplication and Frobenius -/

section PeriodAlgebra

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "oneI" => FintypeCat.of (Fin 1)

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. A strict commutative
model of the sheaf of rings `𝔸_inf` with its Frobenius, in the sense of the commutative `ℐ`-chain
algebras used for `qΩ` (Richter–Sagave; `ChainAlgebra` upstream, whose laws are repeated here over
test objects and in `Type 1`). It consists of complexes of presheaves `level I` indexed by finite
sets `I`, with renaming maps for injections, external products satisfying associativity, graded
commutativity, the Leibniz rule and the unit law, a multiplicative map `const` from `W(T^♭)` to the
cocycles of degree zero, and a semilinear endomorphism `frob` preserving all of this and extending
the Witt vector Frobenius. The complexes vanish in negative degrees. -/
structure PeriodAlgebra where
  level : FintypeCat.{0} → PerfectoidTest p C ⥤
    CochainComplex (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ
  rename {I J : FintypeCat.{0}} (u : I ↪ J) : level I ⟶ level J
  rename_id (I : FintypeCat.{0}) : rename (I := I) (J := I) (Function.Embedding.refl I) = 𝟙 _
  rename_comp {I J K : FintypeCat.{0}} (u : I ↪ J) (v : J ↪ K) :
    rename (I := I) (J := K) (u.trans v) = rename (I := I) (J := J) u ≫ rename (I := J) (J := K) v
  positive {I J : FintypeCat.{0}} (u : I ↪ J) (_hI : Nonempty I) (T : PerfectoidTest p C) :
    QuasiIso ((rename (I := I) (J := J) u).app T)
  mul (T : PerfectoidTest p C) (I J : FintypeCat.{0}) (a b : ℤ) :
    ((level I).obj T).X a →ₗ[LargeRing (Ainf(p.val, C))] ((level J).obj T).X b
      →ₗ[LargeRing (Ainf(p.val, C))] ((level sumI(I,J)).obj T).X (a + b)
  mul_restrict {T T' : PerfectoidTest p C} (f : T ⟶ T') (I J : FintypeCat.{0}) (a b : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) :
    (((level sumI(I,J)).map f).f (a + b)).hom (mul T I J a b x y) =
      mul T' I J a b ((((level I).map f).f a).hom x) ((((level J).map f).f b).hom y)
  mul_rename {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) (T : PerfectoidTest p C) (a b : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) :
    (((rename (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).app T).f (a + b)).hom
        (mul T I J a b x y) =
      mul T K L a b ((((rename u).app T).f a).hom x) ((((rename v).app T).f b).hom y)
  mul_assoc (T : PerfectoidTest p C) (I J K : FintypeCat.{0}) (a b c : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) (z : ((level K).obj T).X c) :
    HEq ((((rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
        (Equiv.sumAssoc I J K).toEmbedding).app T).f _).hom
          (mul T sumI(I,J) K (a + b) c (mul T I J a b x y) z))
      (mul T I sumI(J,K) a (b + c) x (mul T J K b c y z))
  mul_comm (T : PerfectoidTest p C) (I J : FintypeCat.{0}) (a b : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) :
    HEq ((((rename (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).app T).f
        (a + b)).hom (mul T I J a b x y))
      ((if Even (a * b) then (1 : ℤ) else -1) • mul T J I b a y x)
  leibniz (T : PerfectoidTest p C) (I J : FintypeCat.{0}) (a b : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) :
    (((level sumI(I,J)).obj T).d (a + b) (a + b + 1)).hom (mul T I J a b x y) =
      (((level sumI(I,J)).obj T).XIsoOfEq (show a + 1 + b = a + b + 1 by omega)).hom.hom
        (mul T I J (a + 1) b ((((level I).obj T).d a (a + 1)).hom x) y) +
      (if Even a then (1 : ℤ) else -1) •
        (((level sumI(I,J)).obj T).XIsoOfEq (show a + (b + 1) = a + b + 1 by omega)).hom.hom
          (mul T I J a (b + 1) x ((((level J).obj T).d b (b + 1)).hom y))
  const (I : FintypeCat.{0}) (T : PerfectoidTest p C) :
    TestAinf p C T →+ ((level I).obj T).X 0
  const_smul (I : FintypeCat.{0}) (T : PerfectoidTest p C) (r : Ainf(p.val, C))
      (x : TestAinf p C T) : const I T (r • x) = largeUp _ r • const I T x
  const_closed (I : FintypeCat.{0}) (T : PerfectoidTest p C) (x : TestAinf p C T) :
    (((level I).obj T).d 0 1).hom (const I T x) = 0
  const_restrict (I : FintypeCat.{0}) {T T' : PerfectoidTest p C} (f : T ⟶ T')
      (x : TestAinf p C T) :
    (((level I).map f).f 0).hom (const I T x) = const I T' (testAinfMap p C f x)
  const_rename {I J : FintypeCat.{0}} (u : I ↪ J) (T : PerfectoidTest p C) (x : TestAinf p C T) :
    (((rename u).app T).f 0).hom (const I T x) = const J T x
  const_mul (I J : FintypeCat.{0}) (T : PerfectoidTest p C) (x y : TestAinf p C T) :
    HEq (mul T I J 0 0 (const I T x) (const J T y)) (const sumI(I,J) T (x * y))
  one_mul (T : PerfectoidTest p C) (I : FintypeCat.{0}) (b : ℤ) (y : ((level I).obj T).X b) :
    HEq ((((rename (I := sumI(emptyI,I)) (J := I) (Equiv.emptySum (Fin 0) I).toEmbedding).app T).f
      (0 + b)).hom (mul T emptyI I 0 b (const emptyI T 1) y)) y
  frob (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n : ℤ) :
    ((level I).obj T).X n →+ ((level I).obj T).X n
  frob_smul (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n : ℤ) (r : Ainf(p.val, C))
      (x : ((level I).obj T).X n) :
    frob I T n (largeUp _ r • x) = largeUp _ (φinf(p.val, C) r) • frob I T n x
  frob_d (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n m : ℤ) (x : ((level I).obj T).X n) :
    (((level I).obj T).d n m).hom (frob I T n x) = frob I T m ((((level I).obj T).d n m).hom x)
  frob_restrict (I : FintypeCat.{0}) {T T' : PerfectoidTest p C} (f : T ⟶ T') (n : ℤ)
      (x : ((level I).obj T).X n) :
    (((level I).map f).f n).hom (frob I T n x) = frob I T' n ((((level I).map f).f n).hom x)
  frob_rename {I J : FintypeCat.{0}} (u : I ↪ J) (T : PerfectoidTest p C) (n : ℤ)
      (x : ((level I).obj T).X n) :
    (((rename u).app T).f n).hom (frob I T n x) = frob J T n ((((rename u).app T).f n).hom x)
  frob_mul (T : PerfectoidTest p C) (I J : FintypeCat.{0}) (a b : ℤ)
      (x : ((level I).obj T).X a) (y : ((level J).obj T).X b) :
    frob sumI(I,J) T (a + b) (mul T I J a b x y) = mul T I J a b (frob I T a x) (frob J T b y)
  frob_const (I : FintypeCat.{0}) (T : PerfectoidTest p C) (x : TestAinf p C T) :
    frob I T 0 (const I T x) = const I T
      ((WittVector.frobenius : WittVector p.val (PreTilt ((perfectoidRing p C).obj T) p.val) →+* _)
        x)
  nonneg (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n : ℤ) (_hn : n < 0) :
    Subsingleton (((level I).obj T).X n)

variable {p C}

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The image in a
K-injective resolution of a section of `𝔸_inf`, through the unit of the sheafification of
`periodPresheaf`. -/
@[expose] def PeriodResolution.constant (Q : PeriodResolution p C) (T : PerfectoidTest p C)
    (x : TestAinf p C T) : (Q.presheaf.X 0).obj (op (op T)) :=
  ((Q.ι.f 0).hom.app (op (op T))).hom
    ((((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (periodSheaf p C)).inv).hom.app
      (op (op T))).hom (((toSheafify (proEtaleTopology p C) (periodPresheaf p C)).app
        (op (op T))).hom (ULift.up x)))

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The strict model `P`
computes `Rν_*𝔸_inf`: a map `toInj` of complexes of presheaves from its singleton level to a
K-injective resolution, agreeing with the resolution on `𝔸_inf` up to a homotopy, which is a
quasi-isomorphism on sections over the generic fibre of every `Spf A`. The homotopy is needed
because the resolution is arbitrary: strict agreement need not be attainable. -/
structure PeriodAlgebra.Resolution (P : PeriodAlgebra p C) (Q : PeriodResolution p C) where
  toInj : presheafComplex (P.level oneI) ⟶ Q.presheaf
  homotopy : periodPresheaf p C ⟶ Q.presheaf.X (-1)
  const (T : PerfectoidTest p C) (x : TestAinf p C T) :
    ((toInj.f 0).app (op (op T))).hom (P.const oneI T x) =
      Q.constant T x +
        ((Q.presheaf.d (-1) 0).app (op (op T))).hom
          ((homotopy.app (op (op T))).hom (ULift.up x))
  quasiIso (A : CommAlgCat.{0} (valuationRing C)) :
    QuasiIso (((genericFibre p C A).mapHomologicalComplex (.up ℤ)).map toInj)

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. Every K-injective
resolution of `𝔸_inf` is computed by a strict commutative model with `μ`-torsion-free terms. Such a
model is obtained from a functorial cosimplicial resolution of the sheaf of rings `𝔸_inf` by acyclic
torsion-free sheaves of rings. -/
theorem exists_periodAlgebra [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    (Q : PeriodResolution p C) : ∃ P : PeriodAlgebra p C, Nonempty (P.Resolution Q) ∧
      ∀ (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n : ℤ),
        IsSMulRegular (((P.level I).obj T).X n) (largeUp _ (mu p.val C ε)) := by
  sorry

end PeriodAlgebra

section PeriodProducts

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : tilt(p.val, C))

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "AinfR" => CommRingCat.of (Ainf(p.val, C))

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. A complex of `B`-modules
regarded over `LargeRing B`. -/
@[expose] def largeComplex (B : Type) [CommRing B] :
    CochainComplex (ModuleCat.{0} B) ℤ ⥤ CochainComplex (ModuleCat.{1} (LargeRing B)) ℤ :=
  (largeMod B).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The ring `(𝒪 ⊗_ℤ R)^∧_p`
of the formal scheme `Y` as an `𝒪`-algebra. -/
@[expose] def chart (R : SmoothZ) : CommAlgCat.{0} (valuationRing C) :=
  (formalRingFunctor p (valuationRing C)).obj R

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. A multiplicative,
Frobenius-compatible identification of a functor `Z` to strict algebras with `η_μ` of the sections
of the strict model `P` over the generic fibre of `Y`. An element of `Z` in degree `n` is sent to a
compatible family `x_{T,u}`; under the trivialization of `η_μ` by `μ^n` the element `x` stands for
`μ^n x`. Hence products and units are those of `P`, the differential satisfies `d(app x) = μ ·
app(dx)` (`smul_d`), and since `φ(μ) = ξ̃ μ` the Frobenius of `η_μ` is `x ↦ ξ̃^n φ(x)` (`frob`). The
map `toEta` is the resulting map of complexes to `η_μ`. -/
structure DecalageMap (hε : IsRootSystem p.val C ε)
    (P : PeriodAlgebra p C) (Z : SmoothZ ⥤ ChainAlgebra AinfR)
    (F : ∀ R, ChainAlgebra.SemilinearEnd (R := AinfR) (φinf(p.val, C)).toRingHom (Z.obj R)) where
  regular (I : FintypeCat.{0}) (T : PerfectoidTest p C) (n : ℤ) :
    IsSMulRegular (((P.level I).obj T).X n) (largeUp _ (mu p.val C ε))
  app (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (T : PerfectoidTest p C)
    (u : chart p C R ⟶ (perfectoidRing p C).obj T) :
    ((Z.obj R).level I).X n →+ ((P.level I).obj T).X n
  smul (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (r : Ainf(p.val, C))
      (x : ((Z.obj R).level I).X n) : app R I n T u (r • x) = largeUp _ r • app R I n T u x
  restrict (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) {T T' : PerfectoidTest p C} (v : T ⟶ T')
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X n) :
    (((P.level I).map v).f n).hom (app R I n T u x) =
      app R I n T' (u ≫ (perfectoidRing p C).map v) x
  natural {R R' : SmoothZ} (f : R ⟶ R') (I : FintypeCat.{0}) (n : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R' ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X n) :
    app R' I n T u ((((Z.map f).app I).f n).hom x) =
      app R I n T ((formalRingFunctor p (valuationRing C)).map f ≫ u) x
  rename (R : SmoothZ) {I J : FintypeCat.{0}} (j : I ↪ J) (n : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X n) :
    app R J n T u ((((Z.obj R).rename j).f n).hom x) =
      (((P.rename j).app T).f n).hom (app R I n T u x)
  unit (R : SmoothZ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) :
    app R emptyI 0 T u (Z.obj R).unit = P.const emptyI T 1
  mul (R : SmoothZ) (I J : FintypeCat.{0}) (a b : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X a)
      (y : ((Z.obj R).level J).X b) :
    app R sumI(I,J) (a + b) T u ((Z.obj R).mul I J a b x y) =
      P.mul T I J a b (app R I a T u x) (app R J b T u y)
  smul_d (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X n) :
    (((P.level I).obj T).d n (n + 1)).hom (app R I n T u x) =
      largeUp _ (mu p.val C ε) •
        app R I (n + 1) T u ((((Z.obj R).level I).d n (n + 1)).hom x)
  frob (R : SmoothZ) (I : FintypeCat.{0}) (n : ℕ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level I).X n) :
    app R I n T u ((F R).app I n x) =
      largeUp _ (periodXiTilde p C ε hε) ^ n • P.frob I T n (app R I n T u x)
  toEta (R : SmoothZ) : (largeComplex _).obj ((Z.obj R).level oneI) ⟶
    (etaComplex (largeUp _ (mu p.val C ε))).obj
      ((genericFibreComplex p C (presheafComplex (P.level oneI))).obj (chart p C R))
  toEta_apply (R : SmoothZ) (n : ℤ) (T : PerfectoidTest p C)
      (u : chart p C R ⟶ (perfectoidRing p C).obj T) (x : ((Z.obj R).level oneI).X n) :
    (((toEta R).f n).hom (ULift.up x)).1.1.1 T u = app R oneI n T u x

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The algebra `R` has étale
coordinates which are units, so `Y` is small in the sense of [BMS1]: étale over a formal torus. Such
algebras form a basis of every smooth `ℤ`-algebra for the Zariski topology. -/
@[expose] def IsTorusFramed (R : SmoothZ) : Prop :=
  ∃ (d : ℕ) (F : ZFrame d R.obj), ∀ i, IsUnit (F.x (MvPolynomial.X i))

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The functor `G` to strict
`E∞`-`A_inf`-algebras, with the semilinear Frobenius `FG`, is `R ↦ RΓ(Y, AΩ_Y)` with the algebra
structure and Frobenius of [BMS1], and `b` is the identification of the underlying complexes. The
structure on `AΩ_Y = Lη_μ Rν_*𝔸_inf` comes from that of `𝔸_inf`: `G` receives an algebra map `s`,
compatible with Frobenius and natural in `R`, from an algebra `Z` which is `Lη_μ RΓ(Y_C, 𝔸_inf)`
computed on a strict commutative model `P` of `𝔸_inf` (`DecalageMap`, the isomorphism `t`). On
underlying complexes `s` is the natural map to derived sections (`AOmegaModel.unit`), and it is an
equivalence whenever `Y` is étale over a torus. The identification `b` of underlying complexes is
realized by natural maps of complexes: a functor `H` with natural quasi-isomorphisms `u : H → G` and
`v : H → RΓ(Y, AΩ_Y)` (on sections) with `b ∘ u = v` in the derived category. This is the descent
data of p. 596, since a map in the derived category is not determined by its test on torus-framed
rings alone. -/
@[expose] def RealizesAOmega (hε : IsRootSystem p.val C ε)
    (M : AOmegaModel ε) (G : SmoothZ ⥤ ChainAlgebra AinfR)
    (FG : ∀ R, ChainAlgebra.SemilinearEnd (R := AinfR) (φinf(p.val, C)).toRingHom (G.obj R))
    (b : G ⋙ ChainAlgebra.evaluation _ ⋙ largeComplex _ ⋙ DerivedCategory.Q ≅
      M.derivedSections) : Prop :=
  (∃ (H : SmoothZ ⥤ CochainComplex (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ℤ)
     (u : H ⟶ G ⋙ ChainAlgebra.evaluation _ ⋙ largeComplex _)
     (v : H ⟶ formalRingFunctor p (valuationRing C) ⋙ M.sections),
    ∀ R, QuasiIso (u.app R) ∧ QuasiIso (v.app R) ∧
      DerivedCategory.Q.map (u.app R) ≫ b.hom.app R = DerivedCategory.Q.map (v.app R)) ∧
  SemilinearNatural FG ∧
  ∃ (P : PeriodAlgebra p C) (r : P.Resolution M.res)
    (Z : SmoothZ ⥤ ChainAlgebra AinfR)
    (FZ : ∀ R, ChainAlgebra.SemilinearEnd (R := AinfR) (φinf(p.val, C)).toRingHom (Z.obj R))
    (z : DecalageMap p C ε hε P Z FZ) (s : Z ⟶ G),
    SemilinearNatural FZ ∧
    (∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (x : ((Z.obj R).level I).X n),
      (((s.app R).app I).f n).hom ((FZ R).app I n x) =
        (FG R).app I n ((((s.app R).app I).f n).hom x)) ∧
    (∀ R, IsTorusFramed R → QuasiIso ((s.app R).app oneI)) ∧
    ∀ R, ∃ t : DerivedCategory.Q.obj ((largeComplex _).obj ((Z.obj R).level oneI)) ≅
        DerivedCategory.Q.obj ((leta (largeUp _ (mu p.val C ε))).obj
          ((genericFibreComplex p C (presheafComplex (P.level oneI))).obj (chart p C R))),
      t.hom ≫ DerivedCategory.Q.map ((etaComplex (largeUp _ (mu p.val C ε))).map
          (freeCounit.app _)) = DerivedCategory.Q.map (z.toEta R) ∧
      t.hom ≫ DerivedCategory.Q.map ((leta (largeUp _ (mu p.val C ε))).map
          (((genericFibre p C (chart p C R)).mapHomologicalComplex (.up ℤ)).map r.toInj) ≫
            M.unit.app (chart p C R)) =
        DerivedCategory.Q.map ((largeComplex _).map ((s.app R).app oneI)) ≫ b.hom.app R

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. The assertion of the
proposition for the functor `Φ`, a prime `p`, strict algebras `Φp` for its `p`-completion with
Frobenius `Fr`, and a geometric point `(C, ε)`. There are: a Frobenius-compatible replacement `r : X
→ Φp` by a weak equivalence of functors to strict algebras; the functor `G = RΓ(Y, AΩ_Y)` to strict
`A_inf`-algebras with its Frobenius (`RealizesAOmega`); and a natural map `w : X → G` of algebras,
semilinear for `f : q ↦ [ε]`, commuting with the Frobenius maps. The completed linear extension of
`w` is an equivalence, and on underlying complexes it is the given comparison `cmp` of Lemma A.7.6.12,
which is the fixed map `t ≪≫ β` (`FixedComparison`) for the data `κ, t, β`. The replacement `X` is needed because a map of `E∞`-algebras is represented by a strict map only after a
cofibrant replacement of the source. -/
@[expose] def ComparesAlgebras (hε : IsRootSystem p.val C ε)
    (Φ : SmoothZ ⥤ IAlgebra) (Lp : DPCompletion p)
    (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ Lp.F)
    (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R))
    (M : AOmegaModel ε)
    (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p)
    (t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
      ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
        xiPrismatic p C ε hε ⋙ frobeniusPullback p C)
    (β : xiPrismatic p C ε hε ⋙ frobeniusPullback p C ≅ M.derivedSections)
    (cmp : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
      ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅ M.derivedSections) : Prop :=
  ∃ (X : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (FX : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (X.obj R))
    (r : X ⟶ Φp) (G : SmoothZ ⥤ ChainAlgebra AinfR)
    (FG : ∀ R, ChainAlgebra.SemilinearEnd (R := AinfR) (φinf(p.val, C)).toRingHom (G.obj R))
    (b : G ⋙ ChainAlgebra.evaluation _ ⋙ largeComplex _ ⋙ DerivedCategory.Q ≅
      M.derivedSections)
    (w : ∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ),
      ((X.obj R).level I).X n →+ ((G.obj R).level I).X n),
    SemilinearNatural FX ∧
    (∀ R, QuasiIso ((r.app R).app oneI)) ∧
    (∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (x : ((X.obj R).level I).X n),
      (((r.app R).app I).f n).hom ((FX R).app I n x) =
        (Fr R).app I n ((((r.app R).app I).f n).hom x)) ∧
    RealizesAOmega p C ε hε M G FG b ∧
    (∀ R, PreservesAlgebra (B := CommRingCat.of Dp[p]) (C := AinfR) (periodMapDp p C ε hε)
      (X.obj R) (G.obj R) (w R)) ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R') (I : FintypeCat.{0}) (n : ℤ) (x : ((X.obj R).level I).X n),
      (((G.map f).app I).f n).hom (w R I n x) = w R' I n ((((X.map f).app I).f n).hom x)) ∧
    (∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ) (x : ((X.obj R).level I).X n),
      w R I n ((FX R).app I n x) = (FG R).app I n (w R I n x)) ∧
    FixedComparison p C ε hε Φ Lp M κ t β cmp ∧
    ∀ R : SmoothZ, ∃ (wC : (largeComplex _).obj ((X.obj R).level oneI) ⟶
        ((ModuleCat.restrictScalars.{1} (largeMap (periodMapDp p C ε hε))).mapHomologicalComplex
          (.up ℤ)).obj ((largeComplex _).obj ((G.obj R).level oneI)))
      (hG : IsLargeComplete ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε)
        (DerivedCategory.Q.obj ((largeComplex _).obj ((G.obj R).level oneI)))),
      (∀ n x, (wC.f n).hom (ULift.up x) = ULift.up (w R oneI n x)) ∧
      IsIso (largeCompletedLift hG (DerivedCategory.Q.map wC ≫
        (ModuleCat.restrictScalars.{1} (largeMap
          (periodMapDp p C ε hε))).mapDerivedCategoryFactors.inv.app _)) ∧
      largeCompletedLift hG (DerivedCategory.Q.map wC ≫
          (ModuleCat.restrictScalars.{1} (largeMap
            (periodMapDp p C ε hε))).mapDerivedCategoryFactors.inv.app _) ≫ b.hom.app R =
        (largeCompletedExt (periodMapDp p C ε hε) ((p.val : ℕ) : Ainf(p.val, C))
          (periodXiTilde p C ε hε)).map
            ((largeMod Dp[p]).mapDerivedCategoryFactors.inv.app _ ≫
              (largeModD Dp[p]).map (DerivedCategory.Q.map ((r.app R).app oneI) ≫
                e.hom.app R)) ≫ cmp.hom.app R

end PeriodProducts
