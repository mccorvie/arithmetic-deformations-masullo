module

public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre
public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
import Masullo.PartIII.Chapter4.DecalageComparison_Imports
import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon_Imports

/-! Complete, Part III, Chapter 4, §III.4.5.1, p. 344. The comparison `ε_R : C_0(R) ⟶ Ω•_{R/B}` of
(III.4.5.1.5) on the affine site: the functors `R ↦ C_0(R)` and `R ↦ Ω•_{R/B}`, the divided-difference
model of `C_0(R)` on a framed chart, the linear-part map, the independently fixed identifications `δ`
(`IsCanonicalDiagonal`) and the fixed comparison (`fixedEpsilon`). Split off from `SpecialFibre`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

section RetractExtension

/-- A natural family of maps on a collection of objects extends to the whole category
if each object admits a retract through an object in that collection. -/
private theorem natural_extension_from_retracts {C D : Type*} [Category* C] [Category* D]
    {J : Type*} (obj : J → C) (F T : C ⥤ D)
    (hcov : ∀ X : C, ∃ j : J, Nonempty (Retract X (obj j)))
    (v : ∀ j : J, F.obj (obj j) ⟶ T.obj (obj j))
    (hv : ∀ (j k : J) (u : obj j ⟶ obj k), F.map u ≫ v k = v j ≫ T.map u) :
    ∃ ε : F ⟶ T, ∀ j : J, ε.app (obj j) = v j := by
  classical
  choose s hs using hcov
  let r (X : C) : Retract X (obj (s X)) := (hs X).some
  let ε (X : C) : F.obj X ⟶ T.obj X := F.map (r X).i ≫ v (s X) ≫ T.map (r X).r
  have hi (X : C) : (r X).i ≫ (r X).r = 𝟙 _ := (r X).retract
  have hnat (X Y : C) (u : X ⟶ Y) : F.map u ≫ ε Y = ε X ≫ T.map u := by
    have h := hv (s X) (s Y) ((r X).r ≫ u ≫ (r Y).i)
    have hF : F.map (r X).i ≫ F.map ((r X).r ≫ u ≫ (r Y).i) =
        F.map u ≫ F.map (r Y).i := by
      rw [← F.map_comp, ← Category.assoc, hi, Category.id_comp, F.map_comp]
    have hT : T.map ((r X).r ≫ u ≫ (r Y).i) ≫ T.map (r Y).r =
        T.map (r X).r ≫ T.map u := by
      rw [← T.map_comp, Category.assoc, Category.assoc, hi, Category.comp_id, T.map_comp]
    calc
      F.map u ≫ ε Y =
          (F.map u ≫ F.map (r Y).i) ≫ v (s Y) ≫ T.map (r Y).r := by
        simp only [ε, Category.assoc]
      _ = (F.map (r X).i ≫ F.map ((r X).r ≫ u ≫ (r Y).i)) ≫ v (s Y) ≫ T.map (r Y).r := by
        rw [hF]
      _ = F.map (r X).i ≫ v (s X) ≫ T.map ((r X).r ≫ u ≫ (r Y).i) ≫ T.map (r Y).r := by
        simp only [Category.assoc, ← Category.assoc (F.map ((r X).r ≫ u ≫ (r Y).i)), h]
      _ = ε X ≫ T.map u := by
        simp only [ε, Category.assoc, hT]
  refine ⟨⟨ε, hnat⟩, fun j ↦ ?_⟩
  have h := hv j (s (obj j)) (r (obj j)).i
  dsimp only [ε]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, hi, T.map_id, Category.comp_id]

end RetractExtension

section FramedRetracts
variable {H : Type} [Field H] [NumberField H]

/-- Stacks Tag 07CH supplies a standard smooth algebra retracting onto a given smooth
algebra. Its standard smooth presentation supplies the étale frame. -/
private theorem smooth_algebra_framed_retract (R : (smoothBAlgebras H).FullSubcategory) :
    ∃ ch : FramedChart H, Nonempty (Retract R ch.ring) := by
  classical
  let : Algebra.Smooth (𝓞 H) R.obj := R.property
  obtain ⟨A, hA, hRA, hBA, hTower, hSmooth, hStd, p, hp⟩ :=
    Stacks.Smoothing.exists_smooth_isStandardSmooth_retraction (𝓞 H) R.obj
  let : CommRing A := hA
  let : Algebra R.obj A := hRA
  let : Algebra (𝓞 H) A := hBA
  let : IsScalarTower (𝓞 H) R.obj A := hTower
  let : Algebra.Smooth R.obj A := hSmooth
  let : Algebra.IsStandardSmooth (𝓞 H) A := hStd
  let A' : (smoothBAlgebras H).FullSubcategory :=
    ⟨CommAlgCat.of (𝓞 H) A, Algebra.Smooth.comp (𝓞 H) R.obj A⟩
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hStd.out
  let : Finite σ := hσ
  let : Finite ι := hι
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension (𝓞 H) A :=
    P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨f, hf⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial P.dimension (𝓞 H) A
  let ch : FramedChart H := ⟨P.dimension, A', f, (frameTaylor_existsUnique f hf).1.some⟩
  let incl : R.obj →ₐ[𝓞 H] A := IsScalarTower.toAlgHom (𝓞 H) R.obj A
  let proj : A →ₐ[𝓞 H] R.obj :=
    { toRingHom := p
      commutes' := fun b ↦ by
        rw [IsScalarTower.algebraMap_apply (𝓞 H) R.obj A]
        exact RingHom.congr_fun hp (algebraMap (𝓞 H) R.obj b) }
  refine ⟨ch, ⟨⟨⟨CommAlgCat.ofHom incl⟩, ⟨CommAlgCat.ofHom proj⟩, ?_⟩⟩⟩
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact RingHom.congr_fun hp x

end FramedRetracts

section LocalCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

/-! #### The comparison `ε_R` of (III.4.5.1.5) on the affine site

The comparison is formed on the site model `G` of `deformedDeRham_functorial`: the functor
`R ↦ C_0(R) = (GΩ_R) ⊗ᴸ_S B` on smooth `B`-algebras is `siteOnAffines M G ⋙ derivedModHLift`, and
`ε` is a natural transformation to the functor `R ↦ Ω•_{R/B}` (`formsOnAffines`). On a smooth
framed chart `(R, g)` it is pinned by the divided-difference formula of the paper: the normalized
complex `dividedDiffComplex M g` of Theorem III.4.2.3.2 computes `C_0(R)`, and the alternating
part of the coefficients linear in the successive increments (`linearPart`) is a map of complexes
to `Ω•_{R/B}` (`linearPartMap`), with no division by `a!`. -/

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The functor `R ↦ GΩ_R` on smooth
`B`-algebras of a site model `G` of Theorem III.4.2.4.2: the global deformed de Rham algebra `G`
evaluated at `Spec R` (through `smoothSpecB`), as an object of `D(ULift S)`. -/
@[expose] def siteOnAffines (G : DeformedDeRhamAlgebraModel M) :
    (smoothBAlgebras H).FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  smoothSpecB (H := H) ⋙ G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
    (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- Characterizing equation for `siteOnAffines`. -/
theorem siteOnAffines_def (G : DeformedDeRhamAlgebraModel M) :
    siteOnAffines M G =
      smoothSpecB (H := H) ⋙ G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
        (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := by rfl

-- TODO(later): `smoothSpecB` is not `@[expose]`d and has no characterizing equation upstream
-- (`Masullo.PartIII.Chapter4.DeformedDeRham`), so the following is true by definition but not
-- provable here. It is the only bridge between `siteOnAffines` and `deformedDeRham`.
/-- `smoothSpecB` sends `R` to the opposite of the affine scheme `Spec R` of
`smoothAffineBScheme`. True by the definition of `smoothSpecB`. -/
theorem smoothSpecB_obj_eq (R : (smoothBAlgebras H).FullSubcategory) :
    (smoothSpecB (H := H)).obj R = op (smoothAffineBScheme R) := by sorry

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. On the affine `Spec R` the site model has
value `GΩ_R`: the `underlying` identification of the model, transported along
`smoothSpecB_obj_eq`. -/
@[expose] def siteOnAffinesIso (G : DeformedDeRhamAlgebraModel M)
    (R : (smoothBAlgebras H).FullSubcategory) :
    (siteOnAffines M G).obj R ≅ deformedDeRham M (smoothAffineBScheme R) :=
  eqToIso (congrArg (G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj
    (smoothSpecB_obj_eq R)) ≪≫ G.underlying (smoothAffineBScheme R)

/-- Characterizing equation for `siteOnAffinesIso`. -/
theorem siteOnAffinesIso_def (G : DeformedDeRhamAlgebraModel M)
    (R : (smoothBAlgebras H).FullSubcategory) :
    siteOnAffinesIso M G R =
      eqToIso (congrArg (G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
          (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj
        (smoothSpecB_obj_eq R)) ≪≫ G.underlying (smoothAffineBScheme R) := by rfl

/-- Paper: Complete §III.4.5.1, p. 344. The functor `R ↦ Ω•_{R/B}` on smooth `B`-algebras, with
the functorial pullback of differential forms (`deRhamComplexAlgHom`), as an object of
`D(ULift B)`. -/
@[expose] def formsOnAffines : (smoothBAlgebras H).FullSubcategory ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  let Ω : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} (𝓞 H)) ℕ :=
    { obj := fun R ↦ KaehlerDifferential.deRhamComplex (𝓞 H) R.obj
      map := fun f ↦ deRhamComplexAlgHom f.hom.hom
      map_id := fun R ↦ deRhamComplexAlgHom_id (B := 𝓞 H) (A := R.obj)
      map_comp := fun f g ↦ (deRhamComplexAlgHom_comp f.hom.hom g.hom.hom).symm }
  Ω ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ⋙
    (moduleCatLift (𝓞 H)).mapDerivedCategory

/-- On objects `formsOnAffines` is the lifted de Rham complex `liftedDeRham`. -/
theorem formsOnAffines_obj (R : (smoothBAlgebras H).FullSubcategory) :
    (formsOnAffines (H := H)).obj R = liftedDeRham R := by rfl

/-- The multi-index `e_i` of the `i`-th coordinate direction. -/
@[expose] def unitIndex {l : ℕ} (i : Fin l) : NonzeroMultiIndex l :=
  ⟨Pi.single i 1, by intro h; simpa using congrFun h i⟩

/-- Characterizing equation for `unitIndex`. -/
theorem unitIndex_val {l : ℕ} (i : Fin l) : (unitIndex i).1 = Pi.single i 1 := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The alternating part of an `a`-cochain
linear in each increment: `∑_{i_1,…,i_a} u_{e_{i_1},…,e_{i_a}} · df_{i_1} ∧ ⋯ ∧ df_{i_a}`, where
`f_i = f(X_i)` are the coordinates. It sends the divided-difference class `1 ⊗ x ⊗ y` to
`dx ∧ dy` and `1 ⊗ y ⊗ x` to `dy ∧ dx = −dx ∧ dy`; the antisymmetry comes from the wedge product
and no factor `1/a!` occurs. -/
@[expose] def linearPart {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R)
    (a : ℕ) (u : dividedDiffCochains M R l a) :
    (KaehlerDifferential.deRhamComplex (𝓞 H) R).X a :=
  ∑ I : Fin a → Fin l,
    dividedDiffCochainsCoeff M u (fun j ↦ unitIndex (I j)) •
      exteriorPower.ιMulti R a (fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j))))

/-- Characterizing equation for `linearPart`. -/
theorem linearPart_def {l : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (a : ℕ) (u : dividedDiffCochains M R l a) :
    linearPart M f a u =
      ∑ I : Fin a → Fin l,
        dividedDiffCochainsCoeff M u (fun j ↦ unitIndex (I j)) •
          exteriorPower.ιMulti R a
            (fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) := by rfl

/-! #### The divided-difference model of `C_0(R)` on a framed chart and the pinning of `ε` -/

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The normalized divided-difference complex
`dividedDiffComplex M g` of Theorem III.4.2.3.2 of a framed chart `(R, g)`, which computes the
special fibre `C_0(R)`. It is stated as `dividedDiffComplexWithConn` for the trivial connection
(which is how `dividedDiffComplex` is defined), because `dividedDiffComplex` is not
`@[expose]`d upstream and its terms could not be identified with `dividedDiffCochains` here. -/
@[expose] def frameDividedComplex (ch : FramedChart H) : CochainComplex (ModuleCat.{0} (𝓞 H)) ℕ :=
  dividedDiffComplexWithConn M (trivialConnectionOperators M ch.frame.ofFrameTaylor)

/-- Characterizing equation for `frameDividedComplex`. -/
theorem frameDividedComplex_def (ch : FramedChart H) :
    frameDividedComplex M ch =
      dividedDiffComplexWithConn M (trivialConnectionOperators M ch.frame.ofFrameTaylor) := by rfl

/-- The terms of `frameDividedComplex` are the modules of normalized divided-difference cochains
with coefficients in `R`. -/
theorem frameDividedComplex_X (ch : FramedChart H) (a : ℕ) :
    (frameDividedComplex M ch).X a =
      ModuleCat.of (𝓞 H) (dividedDiffCochains M ch.ring.obj ch.dim a) :=
  dividedDiffComplexWithConn_X M (trivialConnectionOperators M ch.frame.ofFrameTaylor) a

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The special fibre `C_0(R)` of a framed
chart as computed by the divided-difference complex, in `D(ULift B)`. -/
@[expose] def frameSpecialFibre (ch : FramedChart H) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (moduleCatLift (𝓞 H)).mapDerivedCategory.obj
    (DerivedCategory.Q.obj
      ((ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch)))

/-- Characterizing equation for `frameSpecialFibre`. -/
theorem frameSpecialFibre_def (ch : FramedChart H) :
    frameSpecialFibre M ch =
      (moduleCatLift (𝓞 H)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          ((ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch))) := by
  rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. A map of complexes
`ψ : dividedDiffComplex M g ⟶ Ω•_{R/B}` is the *linear part* map when in every degree `a` it sends
a normalized divided-difference cochain `u` to `linearPart M g a u`: the alternating part of the
coefficients linear in the successive increments. The map is determined by this property. -/
def IsLinearPartMap (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj) : Prop :=
  ∀ (a : ℕ) (u : dividedDiffCochains M ch.ring.obj ch.dim a),
    ψ.f a (eqToHom (frameDividedComplex_X M ch a).symm u) = linearPart M ch.pres a u

/-- Characterizing equation for `IsLinearPartMap`. -/
theorem isLinearPartMap_def (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj) :
    IsLinearPartMap M ch ψ ↔
      ∀ (a : ℕ) (u : dividedDiffCochains M ch.ring.obj ch.dim a),
        ψ.f a (eqToHom (frameDividedComplex_X M ch a).symm u) = linearPart M ch.pres a u := by
  rfl

section LinearPartFaces

variable {l a : ℕ} {R : Type} [CommRing R]

/-- In an alternating sum with symmetric coefficients, swapping two slots cancels
the terms in pairs. Fixed points have a repeated entry, so no division is needed. -/
private theorem sum_swap_wedge_zero {E : Type} [AddCommGroup E] [Module R E]
    (v : Fin l → E) (w : (Fin a → Fin l) → R) (i j : Fin a) (hij : i ≠ j)
    (hw : ∀ I, w (I ∘ Equiv.swap i j) = w I) :
    ∑ I, w I • exteriorPower.ιMulti R a (v ∘ I) = 0 := by
  refine Finset.sum_involution (fun I _ ↦ I ∘ Equiv.swap i j) ?_ ?_
    (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro I _
    rw [hw, ← Function.comp_assoc, AlternatingMap.map_swap _ _ hij, smul_neg, add_neg_cancel]
  · intro I _ hne he
    have h : I j = I i := by
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using congrFun he i
    apply hne
    rw [AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti R a) (v ∘ I)
      (i := i) (j := j) (congrArg v h.symm) hij, smul_zero]
  · intro I _
    funext k
    simp only [Function.comp_apply, Equiv.swap_apply_self]

/-- The index at the merged slot of a middle face is the sum of two unit indices. -/
private def joinUnits (i j : Fin l) : NonzeroMultiIndex l :=
  ⟨(unitIndex i).1 + (unitIndex j).1, fun h ↦
    (unitIndex i).2 (funext fun k ↦ (Nat.add_eq_zero_iff.mp (congrFun h k)).1)⟩

private def mergedUnits (j : Fin a) (I : Fin (a + 1) → Fin l) (k : Fin a) :
    NonzeroMultiIndex l :=
  if _ : k.val < j.val then unitIndex (I k.castSucc)
  else if _ : k.val = j.val then joinUnits (I j.castSucc) (I j.succ)
  else unitIndex (I k.succ)

private theorem mergedUnits_swap (j : Fin a) (I : Fin (a + 1) → Fin l) :
    mergedUnits j (I ∘ Equiv.swap j.castSucc j.succ) = mergedUnits j I := by
  funext k
  rcases lt_trichotomy k.val j.val with h | h | h
  · have e : Equiv.swap j.castSucc j.succ k.castSucc = k.castSucc :=
      Equiv.swap_apply_of_ne_of_ne (ne_of_lt h)
        (ne_of_lt (Nat.lt_succ_of_lt h))
    simp only [mergedUnits, dite_eq_left h, Function.comp_apply, e]
  · simp only [mergedUnits, dite_eq_right (not_lt_of_ge h.ge), dite_eq_left h,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact Subtype.ext (add_comm (unitIndex (I j.succ)).1 (unitIndex (I j.castSucc)).1)
  · have e : Equiv.swap j.castSucc j.succ k.succ = k.succ :=
      Equiv.swap_apply_of_ne_of_ne (ne_of_gt (Nat.lt_succ_of_lt h))
        (ne_of_gt (Nat.succ_lt_succ h))
    simp only [mergedUnits, dite_eq_right (not_lt_of_gt h), dite_eq_right (ne_of_gt h),
      Function.comp_apply, e]

private theorem addCoeff_swap (m n : ℕ) : ramifiedAddCoeff M m n = ramifiedAddCoeff M n m := by
  apply mul_right_cancel₀ (scalarFactorial_ne_zero M (m + n))
  rw [ramifiedAddCoeff_spec, add_comm, ramifiedAddCoeff_spec, Nat.choose_symm_add, add_comm]
  ac_rfl

variable [Algebra (𝓞 H) R]

/-- Contribution of the face adding the two increments adjacent to `j`. -/
private def mergedCoefficient (u : dividedDiffCochains M R l a) (j : Fin a)
    (I : Fin (a + 1) → Fin l) : R :=
  ((-1 : ℤ) ^ (j.val + 1)) •
    ((∏ i, ramifiedAddCoeff M ((unitIndex (I j.castSucc)).1 i) ((unitIndex (I j.succ)).1 i)) •
      dividedDiffCochainsCoeff M u (mergedUnits j I))

private theorem mergedCoefficient_swap (u : dividedDiffCochains M R l a) (j : Fin a)
    (I : Fin (a + 1) → Fin l) :
    mergedCoefficient M u j (I ∘ Equiv.swap j.castSucc j.succ) = mergedCoefficient M u j I := by
  rw [mergedCoefficient, mergedCoefficient, mergedUnits_swap]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact congrArg (fun r : 𝓞 H ↦ ((-1 : ℤ) ^ (j.val + 1)) •
    (r • dividedDiffCochainsCoeff M u (mergedUnits j I)))
      (Finset.prod_congr rfl fun _ _ ↦ addCoeff_swap M _ _)

end LinearPartFaces

section LinearPartTaylor

open KaehlerDifferential

variable {l a : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
variable {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)

/-- Only the first Taylor coefficient in direction `i` survives at the index `eᵢ`. -/
private theorem taylor_unitIndex (i : Fin l) (x : R) :
    (trivialConnectionOperators M t.ofFrameTaylor).op (unitIndex i).1 x =
      PowerSeries.coeff 1 (t.lift i x) := by
  -- Compare the two formulas for the degree-zero differential to identify the operator.
  obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := l) x
  dsimp only at hu
  have hc := dividedDiffDifferential_deg0 M t.ofFrameTaylor u (unitIndex i)
  have hempty : (fun _ : Fin 0 ↦ unitIndex i) = Fin.elim0 := funext fun k ↦ Fin.elim0 k
  rw [dividedDiffDifferential_coeff, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    hempty, hu] at hc
  -- In every other direction the zeroth Taylor coefficient acts as the identity.
  let d := frameTaylorDir t.ofFrameTaylor
  have hz (j : Fin l) (h : j ≠ i) : d j ((unitIndex i).1 j) = LinearMap.id := by
    rw [unitIndex_val, Pi.single_eq_of_ne h]
    exact LinearMap.ext fun y ↦ (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (t.origin j y)
  have he (s : List (Fin l)) (hs : s.Nodup) :
      s.foldr (fun j acc ↦ (d j ((unitIndex i).1 j)).comp acc) LinearMap.id =
        if i ∈ s then d i 1 else LinearMap.id := by
    induction s with
    | nil => simp only [List.foldr_nil, List.not_mem_nil, ite_false]
    | cons j s ih =>
      obtain ⟨hn, hs⟩ := List.nodup_cons.mp hs
      rw [List.foldr_cons, ih hs]
      by_cases h : j = i
      · subst j
        simp only [hn, ite_false, unitIndex_val, Pi.single_eq_same, LinearMap.comp_id,
          List.mem_cons_self, ite_true]
      · simp only [hz j h, LinearMap.id_comp, List.mem_cons, Ne.symm h, false_or]
  have hfac : multiScalarFactorial M (unitIndex i).1 = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [unitIndex_val, Pi.single_apply]
    split
    · exact scalarFactorial_one M
    · exact scalarFactorial_zero M
  rw [hc, hfac, one_smul, frameTaylorPartial, he _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _)]
  rfl

/-- The differentials of the étale coordinates are dual to the first Taylor coefficients. -/
private theorem taylor_expansion_D (x : R) :
    D (𝓞 H) R x = ∑ i, PowerSeries.coeff 1 (t.lift i x) • D (𝓞 H) R (f (MvPolynomial.X i)) := by
  let A := MvPolynomial (Fin l) (𝓞 H)
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower (𝓞 H) A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((mvPolynomialBasis (𝓞 H) (Fin l)).baseChange R).map
    (tensorKaehlerEquivOfFormallyEtale (𝓞 H) A R)
  have hb (i : Fin l) : b i = D (𝓞 H) R (f (MvPolynomial.X i)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
      tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
    rfl
  refine (b.sum_repr (D (𝓞 H) R x)).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  let δ : Derivation (𝓞 H) R R :=
    { toLinearMap := frameTaylorDir t.ofFrameTaylor i 1
      map_one_eq_zero' := by
        change PowerSeries.coeff 1 (t.lift i 1) = 0
        simp only [map_one, PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun y z ↦ by
        change PowerSeries.coeff 1 (t.lift i (y * z)) =
          y • PowerSeries.coeff 1 (t.lift i z) + z • PowerSeries.coeff 1 (t.lift i y)
        rw [map_mul, PowerSeries.coeff_one_mul, t.origin, t.origin, smul_eq_mul, smul_eq_mul]
        ac_rfl }
  have hδ : b.coord i = δ.liftKaehlerDifferential := by
    apply b.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hb,
      Derivation.liftKaehlerDifferential_comp_D]
    change _ = PowerSeries.coeff 1 (t.lift i (f (MvPolynomial.X j)))
    rw [t.shift, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    by_cases h : i = j
    · subst j
      simp only [ite_true, PowerSeries.coeff_one_X]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  rw [← Module.Basis.coord_apply, hδ, Derivation.liftKaehlerDifferential_comp_D, hb]
  rfl

private theorem wedge_cons_sum {E : Type} [AddCommGroup E] [Module R E]
    (r : Fin l → R) (v : Fin l → E) (y : Fin a → E) :
    exteriorPower.ιMulti R (a + 1) (Fin.cons (∑ i, r i • v i) y) =
      ∑ i, r i • exteriorPower.ιMulti R (a + 1) (Fin.cons (v i) y) := by
  change (exteriorPower.ιMulti R (a + 1)).curryLeft (∑ i, r i • v i) y = _
  simp only [map_sum, sum_apply, map_smul, smul_apply]
  rfl

/-- Applying the exterior derivative to one summand of the linear part inserts
the first Taylor coefficients into the leading slot. -/
private theorem d_wedge_coordinates (x : R) (I : Fin a → Fin l) :
    deRhamDifferential (A := 𝓞 H) a (x • exteriorPower.ιMulti R a
      (fun j ↦ D (𝓞 H) R (f (MvPolynomial.X (I j))))) =
      ∑ i, (trivialConnectionOperators M t.ofFrameTaylor).op (unitIndex i).1 x •
        exteriorPower.ιMulti R (a + 1)
          (fun j ↦ D (𝓞 H) R (f (MvPolynomial.X ((Fin.cons i I : Fin (a + 1) → Fin l) j)))) := by
  let y := fun i ↦ f (MvPolynomial.X i)
  have hd := deRhamDifferential_smul_ιMulti_D (A := 𝓞 H) a (Fin.cons x (y ∘ I))
  simp only [Fin.cons_zero, Fin.cons_succ] at hd
  refine hd.trans ?_
  change exteriorPower.ιMulti R (a + 1) (D (𝓞 H) R ∘ Fin.cons x (y ∘ I)) = _
  rw [Fin.comp_cons, taylor_expansion_D t x, wedge_cons_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [taylor_unitIndex]
  exact congrArg (fun z ↦ PowerSeries.coeff 1 (t.lift i x) • exteriorPower.ιMulti R (a + 1) z)
    (Fin.comp_cons (D (𝓞 H) R ∘ y) i I).symm

/-- Formula (III.4.2.3.6) evaluated on the unit multi-indices. -/
private theorem coeff_diff_units (u : dividedDiffCochains M R l a) (I : Fin (a + 1) → Fin l) :
    dividedDiffCochainsCoeff M
        (dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) a u)
        (fun j ↦ unitIndex (I j)) =
      (trivialConnectionOperators M t.ofFrameTaylor).op (unitIndex (I 0)).1
          (dividedDiffCochainsCoeff M u (fun k ↦ unitIndex (I k.succ))) +
        ∑ j, mergedCoefficient M u j I :=
  dividedDiffDifferential_coeff M _ u (fun j ↦ unitIndex (I j))

/-- The first face gives the exterior derivative after reindexing by head and tail.
Each middle face vanishes separately upon alternation. -/
private theorem linearPart_d (u : dividedDiffCochains M R l a) :
    linearPart M f (a + 1)
        (dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) a u) =
      deRhamDifferential (A := 𝓞 H) (B := R) a (linearPart M f a u) := by
  rw [linearPart_def, linearPart_def]
  simp only [coeff_diff_units, add_smul, Finset.sum_smul, Finset.sum_add_distrib,
    map_sum, d_wedge_coordinates M t]
  let v := fun i ↦ D (𝓞 H) R (f (MvPolynomial.X i))
  have hz (j : Fin a) :
      ∑ I, mergedCoefficient M u j I • exteriorPower.ιMulti R (a + 1) (v ∘ I) = 0 :=
    sum_swap_wedge_zero v _ j.castSucc j.succ (ne_of_lt (Nat.lt_succ_self j.val))
      (mergedCoefficient_swap M u j)
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · rw [← (Fin.consEquiv (fun _ : Fin (a + 1) ↦ Fin l)).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ ↦ hz j)

private def linearPartLinear (f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R) (a : ℕ) :
    dividedDiffCochains M R l a →ₗ[𝓞 H] ↥(⋀[R]^a Ω[R⁄𝓞 H]) where
  toFun := linearPart M f a
  map_add' := by
    intro x y
    obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := R) (l := l) (a := a)
    simp only [linearPart_def, ← he, map_add, Submodule.coe_add, Pi.add_apply,
      add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro b x
    obtain ⟨e, he⟩ := dividedDiffCochainsCoeff_equiv M (N := R) (l := l) (a := a)
    simp only [linearPart_def, ← he, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_assoc, RingHom.id_apply, Finset.smul_sum]

/-- Transport the coefficient computation to the terms of the two complexes. -/
private theorem linearPart_comm (ch : FramedChart H) (a : ℕ) :
    (eqToHom (frameDividedComplex_X M ch a) ≫ ModuleCat.ofHom (linearPartLinear M ch.pres a)) ≫
        (KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).d a (a + 1) =
      (frameDividedComplex M ch).d a (a + 1) ≫
        eqToHom (frameDividedComplex_X M ch (a + 1)) ≫
        ModuleCat.ofHom (linearPartLinear M ch.pres (a + 1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [KaehlerDifferential.deRhamComplex_d]
  refine (linearPart_d M ch.frame (eqToHom (frameDividedComplex_X M ch a) x)).symm.trans ?_
  exact congrArg (linearPart M ch.pres (a + 1))
    (dividedDiffComplexWithConn_d_apply M
      (trivialConnectionOperators M ch.frame.ofFrameTaylor) a x).symm

end LinearPartTaylor

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The linear-part map of a framed chart
exists: the linear part `linearPart` of a divided-difference cochain commutes with the divided
differential and the exterior derivative. The proof is the computation of the differential in the
coordinates of Theorem III.4.2.3.2; at `h = 0` the derivative of `x^n` is `n x^{n-1}`. -/
theorem exists_linearPartMap (ch : FramedChart H) :
    ∃ ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj,
      IsLinearPartMap M ch ψ := by
  let ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj :=
    { f := fun a ↦ eqToHom (frameDividedComplex_X M ch a) ≫
        ModuleCat.ofHom (linearPartLinear M ch.pres a)
      comm' := fun i j h ↦ by
        obtain rfl : i + 1 = j := h
        exact linearPart_comm M ch i }
  refine ⟨ψ, (isLinearPartMap_def M ch ψ).mpr ?_⟩
  intro a u
  have hu : eqToHom (frameDividedComplex_X M ch a)
      (eqToHom (frameDividedComplex_X M ch a).symm u) = u := by
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
    rfl
  exact congrArg (linearPart M ch.pres a) hu

/-- The map `frameSpecialFibre M ch ⟶ Ω•_{R/B}` induced (after lifting universes and passing to the
derived category) by a map of complexes `ψ : dividedDiffComplex M g ⟶ Ω•_{R/B}`. -/
@[expose] def derivedLinearPart (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj) :
    frameSpecialFibre M ch ⟶ (formsOnAffines (H := H)).obj ch.ring :=
  (moduleCatLift (𝓞 H)).mapDerivedCategory.map
    (DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat))

/-- Characterizing equation for `derivedLinearPart`. -/
theorem derivedLinearPart_def (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj) :
    derivedLinearPart M ch ψ =
      (moduleCatLift (𝓞 H)).mapDerivedCategory.map
        (DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)) := by
  rfl

/-- The identification of a framed chart's divided-diagonal model `frameSpecialFibre` with the
value `(siteOnAffines M G ⋙ derivedModHLift).obj R = GΩ_R ⊗ᴸ_S B` of the site model, obtained from
`δ` and the transport `siteOnAffinesIso`. -/
@[expose] def diagonalIso (G : DeformedDeRhamAlgebraModel M)
    (δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring)
    (ch : FramedChart H) :
    frameSpecialFibre M ch ≅ (siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).obj ch.ring :=
  δ ch ≪≫ (derivedModHLift (𝓞 H)).mapIso (siteOnAffinesIso M G ch.ring).symm

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The **fixed** comparison `ε`: for an
independently fixed family `δ_g : (dividedDiffComplex M g) ≃ C_0(R)` of identifications (the canonical
ones, see `IsCanonicalDiagonal`), there is a natural transformation `ε` from
`R ↦ C_0(R) = GΩ_R ⊗ᴸ_S B` (`siteOnAffines M G ⋙ derivedModHLift`) to `R ↦ Ω•_{R/B}`
(`formsOnAffines`) with `δ_g ≫ ε_R` the derived linear-part map of a map of complexes `ψ` with the
formula `linearPart` on every smooth framed chart `(R, g)`.

The identification `δ` is a **parameter**, not part of the existential: negating `δ` and `ε`
simultaneously preserves every equation and the naturality, but changes the image `1 ↦ 1` of the
degree-zero tensor on the canonical model for `R = ℤ` into `1 ↦ -1`. This is why `δ` is pinned
*before* `ε`, by `IsCanonicalDiagonal`, against the fixed reduced presentation of the chart
(`chartPresentation`) whose comparison with the divided-difference model preserves the empty
tensor. -/
@[expose] def fixedEpsilon (G : DeformedDeRhamAlgebraModel M)
    (δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring) : Prop :=
  ∃ ε : siteOnAffines M G ⋙ derivedModHLift (𝓞 H) ⟶ formsOnAffines (H := H),
    ∀ ch : FramedChart H,
      ∃ ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj,
        IsLinearPartMap M ch ψ ∧
        (δ ch).hom ≫ (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G ch.ring).inv ≫
          ε.app ch.ring =
            (moduleCatLift (𝓞 H)).mapDerivedCategory.map
              (DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat))

/-- Characterizing equation for `fixedEpsilon`. -/
theorem fixedEpsilon_def (G : DeformedDeRhamAlgebraModel M)
    (δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring) :
    fixedEpsilon M G δ ↔
      ∃ ε : siteOnAffines M G ⋙ derivedModHLift (𝓞 H) ⟶ formsOnAffines (H := H),
        ∀ ch : FramedChart H,
          ∃ ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj,
            IsLinearPartMap M ch ψ ∧
            (δ ch).hom ≫ (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G ch.ring).inv ≫
              ε.app ch.ring =
                (moduleCatLift (𝓞 H)).mapDerivedCategory.map
                  (DerivedCategory.Q.map
                    (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)) := by
  rfl

/-! #### The reduced presentation of a chart, and the anchoring of `δ` -/

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The cochain model over `S` of the common
(reduced) presentation algebra `G.common` at a presentation `P` of a smooth `B`-algebra: the
evaluation of the ℐ-chain algebra at level one, on universe-lifted modules. -/
@[expose] def presentationModel (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ :=
  ((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((ChainAlgebra.evaluation (CommRingCat.of S)).obj (G.common.obj P))

/-- Characterizing equation for `presentationModel`. -/
theorem presentationModel_def (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationModel M G P =
      ((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((ChainAlgebra.evaluation (CommRingCat.of S)).obj (G.common.obj P)) := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.3), p. 344. The special fibre at `h = 0` of the common
presentation algebra of `P`. -/
@[expose] def presentationSpecialFibre (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  (derivedModHLift (𝓞 H)).obj (DerivedCategory.Q.obj (presentationModel M G P))

/-- Characterizing equation for `presentationSpecialFibre`. -/
theorem presentationSpecialFibre_def (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationSpecialFibre M G P =
      (derivedModHLift (𝓞 H)).obj (DerivedCategory.Q.obj (presentationModel M G P)) := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The **actual** map `toSite` from the special
fibre of the reduced presentation to the value of the site model: the quasi-isomorphism
`G.toGlobal` of Theorem III.4.2.4.2 (`global_qi`), evaluated at level one, lifted and reduced
modulo `h`. It is *constructed*, so no sign is chosen here. -/
@[expose] def presentationToSite (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationSpecialFibre M G P ⟶ (siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).obj P.ring :=
  (derivedModHLift (𝓞 H)).map (DerivedCategory.Q.map
    (((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((ChainAlgebra.evaluation (CommRingCat.of S)).map (G.toGlobal.app P))))

/-- Characterizing equation for `presentationToSite`. -/
theorem presentationToSite_def (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationToSite M G P =
      (derivedModHLift (𝓞 H)).map (DerivedCategory.Q.map
        (((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((ChainAlgebra.evaluation (CommRingCat.of S)).map (G.toGlobal.app P)))) := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The map `toFibre` from the special fibre of
the reduced presentation to `C_0(R)`: `presentationToSite` followed by the identification
`siteOnAffinesIso` of the site value with `GΩ_R`.

Deviation: the printed anchor is the augmentation of the site-defined fibre, *independent* of
`G.underlying`; the library has no such augmentation, so the transport uses `siteOnAffinesIso` (see
`.agent/REPORT.md`). -/
@[expose] def presentationToFibre (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationSpecialFibre M G P ⟶ deformedSpecialFibre M P.ring :=
  presentationToSite M G P ≫ (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G P.ring).hom

/-- Characterizing equation for `presentationToFibre`. -/
theorem presentationToFibre_def (G : DeformedDeRhamAlgebraModel M)
    (P : DeformedPresentation (H := H)) :
    presentationToFibre M G P =
      presentationToSite M G P ≫
        (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G P.ring).hom := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. A **reduced presentation of a framed chart**
together with the comparison of its special fibre with the divided-difference model: a presentation
`P` of the same algebra, a quasi-isomorphism `frameReduction` from the ordinary reduction modulo `h`
of the presentation model to the divided-difference complex of the frame (the reduction of
fractions followed by the normalized Taylor expansion of Theorem III.4.2.3.2), **normalized** so
that the empty tensor — the unit of the ℐ-chain algebra, at level one — is sent to the normalized
`0`-cochain whose (empty) coefficient is `1`. The normalization excludes `−frameReduction`, hence
fixes the sign of the induced `toFrame`.

TODO(later): the printed comparison also prescribes the images of the specified divided monomials
`z^{[n]}` in every degree; the divided monomials of `G.common` are not accessible in the library
(only the unit is a field of `ChainAlgebra`), so only the unit clause is stated here, and the
higher coefficients of `frameReduction` remain unspecified (see `.agent/REPORT.md`). -/
structure ChartPresentation (G : DeformedDeRhamAlgebraModel M) (ch : FramedChart H) where
  /-- A presentation of the algebra of the chart. -/
  P : DeformedPresentation (H := H)
  /-- It presents the algebra of the chart. -/
  ring_eq : P.ring = ch.ring
  /-- The comparison with the divided-difference model, on cochain models. -/
  frameReduction : (modHCochain (𝓞 H)).obj (presentationModel M G P) ⟶
    ((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch))
  /-- It is a quasi-isomorphism. -/
  frameReduction_qi : QuasiIso frameReduction
  /-- It preserves the empty tensor: the unit goes to the `0`-cochain of coefficient `1`. -/
  frameReduction_unit :
    dividedDiffCochainsCoeff M
      ((eqToHom (frameDividedComplex_X M ch 0)).hom
        (((frameDividedComplex M ch).extendXIso ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat_f 0)).hom
          (ULift.down (frameReduction.f 0
            (((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1}
                (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).unit.app
                  ((presentationModel M G P).X 0)).hom
              (ULift.up (((G.common.obj P).rename
                (Function.Embedding.ofIsEmpty :
                  (FintypeCat.of (Fin 0) : FintypeCat.{0}) ↪ FintypeCat.of (Fin 1))).f 0
                  (G.common.obj P).unit)))))))
      Fin.elim0 = 1

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The map `toFrame` induced by a reduced
presentation of a chart: the comparison of the derived with the ordinary reduction modulo `h`,
followed by the normalized `frameReduction`. -/
@[expose] def ChartPresentation.toFrame {G : DeformedDeRhamAlgebraModel M} {ch : FramedChart H}
    (cp : ChartPresentation M G ch) :
    presentationSpecialFibre M G cp.P ⟶ frameSpecialFibre M ch :=
  (derivedModHData (𝓞 H)).comparison.app (presentationModel M G cp.P) ≫
    DerivedCategory.Q.map cp.frameReduction ≫
    ((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app
      ((ComplexShape.embeddingUpNat.extendFunctor _).obj (frameDividedComplex M ch))).inv

/-- Characterizing equation for `ChartPresentation.toFrame`. -/
theorem ChartPresentation.toFrame_def {G : DeformedDeRhamAlgebraModel M} {ch : FramedChart H}
    (cp : ChartPresentation M G ch) :
    cp.toFrame =
      (derivedModHData (𝓞 H)).comparison.app (presentationModel M G cp.P) ≫
        DerivedCategory.Q.map cp.frameReduction ≫
        ((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app
          ((ComplexShape.embeddingUpNat.extendFunctor _).obj
            (frameDividedComplex M ch))).inv := by rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344, and Theorem III.4.2.3.2. Every framed chart
admits a reduced presentation with a normalized comparison: take the presentation by the chart's
coordinates, reduce fractions and expand in the normalized Taylor coordinates. -/
theorem exists_chartPresentation (G : DeformedDeRhamAlgebraModel M) (ch : FramedChart H) :
    Nonempty (ChartPresentation M G ch) := by
  sorry

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The reduced presentation of a chart fixed
once and for all, **before** `δ`. -/
@[expose] def chartPresentation (G : DeformedDeRhamAlgebraModel M) (ch : FramedChart H) :
    ChartPresentation M G ch :=
  (exists_chartPresentation M G ch).some

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The interface that the canonical
identifications `δ_g : (dividedDiffComplex M g) ≃ C_0(R)` satisfy: the linear-part maps are
natural for **every** algebra map `u : R → R'` between the underlying algebras of two framed charts
(also between two frames of the same algebra, `u = 𝟙`), the canonical identification being
intrinsic in the frame (p. 322: "the maps of diagonals are intrinsic, so we may use different
frames on the several affines"), **and** the identification is anchored to the fixed reduced
presentation of the chart (`chartPresentation`, chosen before `δ`):

* `toFrame ≫ diagonalIso δ = toSite`, with `toSite` the *constructed* map induced by `G.toGlobal`;
* `toFrame ≫ δ = toFibre`.

Since `toFrame` is normalized by `ChartPresentation.frameReduction_unit` (the empty tensor goes to
the `0`-cochain of coefficient `1`) and is an isomorphism in the derived category, the second
equation determines `δ` and in particular its sign: negating `δ` (which preserves naturality and
every other equation) breaks it.

TODO(later): two clauses of the printed construction are not expressible. The map `toFibre` should
be induced by the augmentation of the site-defined fibre, *independently* of `G.underlying`; and
`frameReduction` should also preserve the specified divided monomials in every degree, which pins
the higher coefficients. See `presentationToFibre`, `ChartPresentation` and `.agent/REPORT.md`. -/
def IsCanonicalDiagonal (G : DeformedDeRhamAlgebraModel M)
    (δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring) : Prop :=
  (∀ ch : FramedChart H,
      (chartPresentation M G ch).toFrame ≫ (diagonalIso M G δ ch).hom =
        presentationToSite M G (chartPresentation M G ch).P ≫
          eqToHom (congrArg (siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).obj
            (chartPresentation M G ch).ring_eq)) ∧
  (∀ ch : FramedChart H,
      (chartPresentation M G ch).toFrame ≫ (δ ch).hom =
        presentationToFibre M G (chartPresentation M G ch).P ≫
          eqToHom (congrArg (deformedSpecialFibre M) (chartPresentation M G ch).ring_eq)) ∧
  ∀ (ch ch' : FramedChart H) (u : ch.ring ⟶ ch'.ring)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (ψ' : frameDividedComplex M ch' ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch'.ring.obj),
    IsLinearPartMap M ch ψ → IsLinearPartMap M ch' ψ' →
      ((siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).map u ≫ (diagonalIso M G δ ch').inv ≫
          derivedLinearPart M ch' ψ' =
        (diagonalIso M G δ ch).inv ≫ derivedLinearPart M ch ψ ≫ (formsOnAffines (H := H)).map u)

/-- Characterizing equation for `IsCanonicalDiagonal`. -/
theorem isCanonicalDiagonal_def (G : DeformedDeRhamAlgebraModel M)
    (δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring) :
    IsCanonicalDiagonal M G δ ↔
      ((∀ ch : FramedChart H,
          (chartPresentation M G ch).toFrame ≫ (diagonalIso M G δ ch).hom =
            presentationToSite M G (chartPresentation M G ch).P ≫
              eqToHom (congrArg (siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).obj
                (chartPresentation M G ch).ring_eq)) ∧
      (∀ ch : FramedChart H,
          (chartPresentation M G ch).toFrame ≫ (δ ch).hom =
            presentationToFibre M G (chartPresentation M G ch).P ≫
              eqToHom (congrArg (deformedSpecialFibre M) (chartPresentation M G ch).ring_eq)) ∧
      ∀ (ch ch' : FramedChart H) (u : ch.ring ⟶ ch'.ring)
        (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
        (ψ' : frameDividedComplex M ch' ⟶
          KaehlerDifferential.deRhamComplex (𝓞 H) ch'.ring.obj),
        IsLinearPartMap M ch ψ → IsLinearPartMap M ch' ψ' →
          ((siteOnAffines M G ⋙ derivedModHLift (𝓞 H)).map u ≫ (diagonalIso M G δ ch').inv ≫
              derivedLinearPart M ch' ψ' =
            (diagonalIso M G δ ch).inv ≫ derivedLinearPart M ch ψ ≫
              (formsOnAffines (H := H)).map u)) := by
  rfl

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. Canonical identifications
`δ_g : (dividedDiffComplex M g) ≃ C_0(R)` satisfying the interface `IsCanonicalDiagonal` exist.
They are fixed once and for all, independently of `ε`: see the TODO of `IsCanonicalDiagonal`
(the bridge with the presentation comparison is not in the library). -/
theorem exists_canonicalDiagonal (G : DeformedDeRhamAlgebraModel M) :
    ∃ δ : ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring,
      IsCanonicalDiagonal M G δ := by
  sorry

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The fixed canonical identifications `δ_g`
of `exists_canonicalDiagonal`. -/
@[expose] def canonicalDiagonal (G : DeformedDeRhamAlgebraModel M) :
    ∀ ch : FramedChart H, frameSpecialFibre M ch ≅ deformedSpecialFibre M ch.ring :=
  (exists_canonicalDiagonal M G).choose

/-- The fixed identifications are canonical in the sense of `IsCanonicalDiagonal`. -/
theorem canonicalDiagonal_spec (G : DeformedDeRhamAlgebraModel M) :
    IsCanonicalDiagonal M G (canonicalDiagonal M G) :=
  (exists_canonicalDiagonal M G).choose_spec

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The comparison
`ε_R : C_0(R) ⟶ Ω•_{R/B}`, natural in the smooth `B`-algebra `R`, exists on the affine site model
`G` of Theorem III.4.2.4.2 for the **fixed** canonical identifications `δ_g = canonicalDiagonal`
and is the linear-part map on every smooth framed chart (`fixedEpsilon`). The sum in `linearPart`
runs over all directions in order, the antisymmetry coming from the wedge product, with no factor
`1/a!`: this is the factor-free comparison obtained from the continuity of
`Z^n/c_n ↦ (n!/c_n)Z^{[n]}` for the factorial filtrations and the ordinary crystalline comparison
over general bases.

**Deviation / gap.** The identifications `δ_g` are fixed through the interface
`IsCanonicalDiagonal`: naturality of the linear-part maps in the framed chart and the algebra, and
the two anchoring equations against the fixed reduced presentation `chartPresentation` (whose
`toSite` is the constructed map induced by `G.toGlobal` and whose `toFrame` preserves the empty
tensor). Not expressible: that `toFibre` comes from the augmentation of the site-defined fibre
independently of `G.underlying`, and the images of the divided monomials in higher degrees (see the
TODO of `IsCanonicalDiagonal`). Naturality of `ε` in all smooth `B`-algebras together with the
pinning of `ε_R ∘ δ_g` rules out `ε = 0`.

Reference (not an input): Masullo, *Crystalline cohomology over general bases*, Theorem 4.1.1
(Čech–Alexander versus the inverse limit of crystal-valued PD forms) and Corollary 6.2.4
(crystalline versus Zariski derived sections); neither gives the map for arbitrary morphisms of
smooth algebras, which is part of the content here. -/
theorem exists_specialFibre_deRham_comparison (G : DeformedDeRhamAlgebraModel M) :
    fixedEpsilon M G (canonicalDiagonal M G) := by
  classical
  let δ := canonicalDiagonal M G
  let A := siteOnAffines M G ⋙ derivedModHLift (𝓞 H)
  let T := formsOnAffines (H := H)
  choose ψ hψ using exists_linearPartMap M
  have hδ := (isCanonicalDiagonal_def M G δ).mp (canonicalDiagonal_spec M G)
  let v (ch : FramedChart H) : A.obj ch.ring ⟶ T.obj ch.ring :=
    (diagonalIso M G δ ch).inv ≫ derivedLinearPart M ch (ψ ch)
  have hv (ch ch' : FramedChart H) (u : ch.ring ⟶ ch'.ring) :
      A.map u ≫ v ch' = v ch ≫ T.map u := by
    simpa only [A, T, v, Category.assoc] using
      hδ.2.2 ch ch' u (ψ ch) (ψ ch') (hψ ch) (hψ ch')
  obtain ⟨ε, hε⟩ := natural_extension_from_retracts FramedChart.ring A T
    smooth_algebra_framed_retract v hv
  refine (fixedEpsilon_def M G δ).mpr ⟨ε, fun ch ↦ ⟨ψ ch, hψ ch, ?_⟩⟩
  have hc : (diagonalIso M G δ ch).hom ≫ ε.app ch.ring = derivedLinearPart M ch (ψ ch) := by
    rw [hε]
    exact Iso.hom_inv_id_assoc _ _
  have hd : (diagonalIso M G δ ch).hom =
      (δ ch).hom ≫ (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G ch.ring).inv := by
    rfl
  rw [hd] at hc
  have ha := Category.assoc (δ ch).hom
    ((derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G ch.ring).inv) (ε.app ch.ring)
  exact ha.symm.trans (hc.trans (derivedLinearPart_def M ch (ψ ch)))

/-- The chosen site model `G` of Theorem III.4.2.4.2 (`deformedDeRham_functorial`) on which `ε` is
formed. -/
@[expose] def chosenSiteModel : DeformedDeRhamAlgebraModel M :=
  (deformedDeRham_functorial M).choose

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The chosen comparison `ε_R`. -/
@[expose] def specialFibreDeRhamComparison (R : (smoothBAlgebras H).FullSubcategory) :
    deformedSpecialFibre M R ⟶ liftedDeRham R :=
  (derivedModHLift (𝓞 H)).map (siteOnAffinesIso M (chosenSiteModel M) R).inv ≫
    (exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose.app R

/-- A map of complexes with the formula `linearPart` is unique. -/
theorem isLinearPartMap_unique (ch : FramedChart H)
    {ψ ψ' : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj}
    (hψ : IsLinearPartMap M ch ψ) (hψ' : IsLinearPartMap M ch ψ') : ψ = ψ' := by
  apply HomologicalComplex.hom_ext
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = (eqToHom (frameDividedComplex_X M ch a).symm).hom
      ((eqToHom (frameDividedComplex_X M ch a)).hom x) := by
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
    rfl
  rw [hx]
  exact (hψ a _).trans (hψ' a _).symm

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The chosen `ε_R` is the linear-part map on
every framed chart: **for the fixed canonical identification** `δ_g` (not some existentially chosen
one), `δ_g ≫ ε_R` is the derived map of any `ψ` with the formula `linearPart`. -/
theorem specialFibreDeRhamComparison_linearPart (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (hψ : IsLinearPartMap M ch ψ) :
    (canonicalDiagonal M (chosenSiteModel M) ch).hom ≫ specialFibreDeRhamComparison M ch.ring =
      (moduleCatLift (𝓞 H)).mapDerivedCategory.map
        (DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)) := by
  obtain ⟨ψ', hψ', h⟩ := (exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose_spec ch
  rw [← isLinearPartMap_unique M ch hψ' hψ] at *
  exact h

end LocalCriterion

end Masullo.ADIII
