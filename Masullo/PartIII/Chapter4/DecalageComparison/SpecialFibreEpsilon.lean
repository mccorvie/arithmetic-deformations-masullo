module

public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre
public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
import Masullo.PartIII.Chapter4.DecalageComparison_Imports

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

/-- Paper: Complete §III.4.5.1, (III.4.5.1.5), p. 344. The linear-part map of a framed chart
exists: the linear part `linearPart` of a divided-difference cochain commutes with the divided
differential and the exterior derivative. The proof is the computation of the differential in the
coordinates of Theorem III.4.2.3.2; at `h = 0` the derivative of `x^n` is `n x^{n-1}`. -/
theorem exists_linearPartMap (ch : FramedChart H) :
    ∃ ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj,
      IsLinearPartMap M ch ψ := by
  sorry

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
  sorry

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
