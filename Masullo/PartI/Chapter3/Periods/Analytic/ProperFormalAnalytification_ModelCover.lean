module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Domain

/-!
# The two spaces associated with an affine model cover

Localize the algebraic affine opens on the generic fibre. On the formal
side we use the actual localization of the adic completion, with its
lattice topology. The identifications on intersections are characterized
by the pullbacks of algebraic functions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} {s : W ⟶ Spec (CommRingCat.of 𝒪[K])}

namespace Formal

variable {R : Type} [CommRing R] (r : R)
local notation "Hat" x:max D:max => AdicCompletion (Ideal.span {x}) D
local notation "par" x:max D:max => algebraMap D (Hat x D) x

/-- The localization of the completed model with its lattice topology. -/
@[expose] def Generic := Localization.Away (par r R)

instance ringComm : CommRing (Generic r) := inferInstanceAs (CommRing (Localization.Away (par r R)))
instance ringAlg : Algebra (Hat r R) (Generic r) :=
  inferInstanceAs (Algebra (Hat r R) (Localization.Away (par r R)))
instance ringLoc : IsLocalization.Away (par r R) (Generic r) :=
  inferInstanceAs (IsLocalization.Away (par r R) (Localization.Away (par r R)))
instance ringUniform : UniformSpace (Generic r) := awayUniformSpace (par r R) (Generic r)
instance ringAdd : IsUniformAddGroup (Generic r) :=
  isUniformAddGroup_awayUniformSpace (π := (par r R)) (A := Generic r)
instance ringNonarch : NonarchimedeanRing (Generic r) :=
  nonarchimedeanRing_awayTopology (π := (par r R))

theorem basis : Basis r (Generic r) := hasBasis_nhds_zero_awayTopology

instance ringTate : IsTateRing (Generic r) := isTateRing_of_hasBasis (basis r)

end Formal

/-- Data of an affine model open, with a chosen presentation of its
localization as a K-algebra. The presentation exists by
`Model.exists_presentation`. -/
structure ModelOpen {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra 𝒪[K] R]
  j : Spec (CommRingCat.of R) ⟶ Y
  [opened : AlgebraicGeometry.IsOpenImmersion j]
  base_eq : j ≫ p = sp (algebraMap 𝒪[K] R)
  π : 𝒪[K]
  hπ : IsPseudoUniformizer (π : K)
  A : Type
  [genericRing : CommRing A]
  [genericAlg : Algebra K A]
  [localAlg : Algebra R A]
  [loc : IsLocalization.Away (algebraMap 𝒪[K] R π) A]
  P : Presentation K A
  M : Model P (algebraMap 𝒪[K] R π)

attribute [instance] ModelOpen.ring ModelOpen.alg ModelOpen.opened ModelOpen.genericRing
  ModelOpen.genericAlg ModelOpen.localAlg ModelOpen.loc

/-- The two choices of analytic charts. -/
inductive Side
  | formal
  | algebraic

namespace ModelOpen

variable (U : ModelOpen p)

/-- The formal generic chart or the analytification of the algebraic open. -/
@[expose] def domain : Side → Domain K U.A
  | .formal => U.P.integral
      (U.M.boundOneIso (Formal.basis (algebraMap 𝒪[K] U.R U.π)))
  | .algebraic => U.P.unbounded

/-- The affine open in the generic fibre, viewed inside the model. -/
@[expose] def generic := sp (algebraMap U.R U.A) ≫ U.j

instance genericOpen : AlgebraicGeometry.IsOpenImmersion U.generic := by
  have : AlgebraicGeometry.IsOpenImmersion (sp (algebraMap U.R U.A)) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (algebraMap 𝒪[K] U.R U.π)
  unfold generic
  infer_instance

/-- Both spaces have the same underlying algebraic map. -/
@[expose] def window (b : Side) : Window p where
  A := U.A
  j := U.generic
  base_eq := by
    rw [generic, Category.assoc, U.base_eq, ← sp_comp]
    exact congrArg sp (RingHom.ext U.M.scalar)
  D := U.domain b

end ModelOpen

/-- An affine open cover of the integral model. -/
structure ModelCover {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) where
  I : Type
  U : I → ModelOpen p
  cover : ∀ y : Y, ∃ i, y ∈ Set.range (U i).j

namespace ModelCover

variable (D : ModelCover p)

/-- Glue along the open overlaps of the affine charts. -/
@[expose] def atlas (b : Side) : Atlas Y where
  I := D.I
  U := fun i => ((D.U i).window b).patch
  recognize := fun i j => ((D.U i).window b).recognizes ((D.U j).window b)

/-- The formal generic fibre, glued from spectra of completed model pairs. -/
@[expose] def rigid := (D.atlas .formal).space

/-- The analytification of the algebraic generic fibre, glued from the
analytifications of the affine localizations. -/
@[expose] def analytification := (D.atlas .algebraic).space

end ModelCover

namespace ModelOpen

variable (U : ModelOpen p)

private theorem integral_lift (b : Side) {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (g : Spec (CommRingCat.of F) ⟶ Y) (c : K →+* F)
    (hg : g ≫ p = sp (c.comp (𝒪[K]).subtype)) (t : U.R →+* F)
    (e : sp t ≫ U.j = g) (ht : ∀ x, t x ∈ v.valuationSubring) :
    ∃ φ : U.A →+* F, g = sp φ ≫ U.generic ∧
      ∀ i, (ofValuation v).toValuativeRel.vle (φ ((U.domain b).z i)) 1 := by
  rw [← e, Category.assoc, U.base_eq, ← sp_comp] at hg
  have hu : IsUnit (t (algebraMap 𝒪[K] U.R U.π)) := by
    have h := DFunLike.congr_fun (sp_inj hg) U.π
    exact h.symm ▸ U.hπ.isUnit.map c
  let φ : U.A →+* F := IsLocalization.Away.lift (algebraMap 𝒪[K] U.R U.π) hu
  have hφ : φ.comp (algebraMap U.R U.A) = t :=
    RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  refine ⟨φ, ?_, ?_⟩
  · rw [generic, ← Category.assoc, ← sp_comp, hφ, e]
  cases b with
  | algebraic => exact fun i => Fin.elim0 i
  | formal =>
    change ∀ i : Fin U.P.d, (ofValuation v).toValuativeRel.vle (φ (U.P.coord 0 i)) 1
    intro i
    have hz (j : Fin U.P.d) : U.P.coord 0 j = algebraMap U.R U.A (U.M.q (MvPolynomial.X j)) := by
      rw [U.M.gen]
      change algebraMap K U.A (U.P.π ^ 0) * _ = _
      rw [pow_zero, map_one, one_mul]
    rw [hz, ← RingHom.comp_apply, hφ, vle_ofValuation, map_one]
    exact ht _

end ModelOpen

namespace ModelCover

variable (D : ModelCover p) {B : Test}

/-- For the valued point of an affinoid, properness supplies an affine open
of the model containing its centre. Both kinds of domain admit the lift. -/
theorem local_lift [AlgebraicGeometry.IsProper p] (b : Side) (x : B.space.obj)
    (a : Spec (CommRingCat.of B.R) ⟶ Y) (c : Pair.Hom (base K) B.pair)
    (ha : a ≫ p = sp (c.toRingHom.comp (𝒪[K]).subtype)) :
    ∃ (i : D.I) (C : Test) (u : C.space ⟶ B.space)
      (f : C.space.obj ⟶ ((D.U i).window b).patch.X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      sp (Test.pull u).toRingHom ≫ a = ((D.U i).window b).patch.alg f := by
  let v := (B.valuations x).val
  let w := residueFieldValuation v
  let ρ := algebraMap B.R v.supp.ResidueField
  have hw : comap ρ (ofValuation w) = v := comap_algebraMap_residueField_ofValuation v
  let k := ρ.comp c.toRingHom
  let g := sp ρ ≫ a
  have hg : g ≫ p = sp (k.comp (𝒪[K]).subtype) := by
    dsimp only [g, k]
    rw [Category.assoc, ha, RingHom.comp_assoc, ← sp_comp]
  have hk (t : 𝒪[K]) : (k.comp (𝒪[K]).subtype) t ∈ w.valuationSubring := by
    have ht := c.map_mem_plus t.val (by rw [base_plus]; exact t.property)
    have h : v.toValuativeRel.vle (c.toRingHom t.val) 1 :=
      ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ ht
    rw [← hw, comap_vle, map_one, vle_ofValuation, map_one] at h
    exact h
  let y : ValuedPoint p w.valuationSubring := {
    baseMap := (k.comp (𝒪[K]).subtype).codRestrict w.valuationSubring hk
    generic := g
    comm := by rw [← AlgebraicGeometry.Spec.map_comp]; exact hg }
  obtain ⟨i, t, he, ht⟩ := y.cover (R := fun i => CommRingCat.of (D.U i).R)
    (fun i => (D.U i).j) D.cover
  obtain ⟨φ, e, hφ⟩ := (D.U i).integral_lift b w g k hg t he ht
  exact ⟨i, ((D.U i).window b).near x a c ha ρ (ofValuation w) hw φ e hφ⟩

variable (E : ModelCover q) (G : ModelCover s)

/-- A map to a proper model carries every source point locally into one of the
target charts. This includes the passage from unbounded to bounded charts. -/
theorem covered [AlgebraicGeometry.IsProper q] (b b' : Side) (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (D.atlas b).Covered (E.atlas b') f := by
  intro i x
  let U := (D.U i).window b
  obtain ⟨B, u, hu, ⟨y, hy⟩, _⟩ := Local.near U.patch.adic isOpen_univ (Set.mem_univ x)
  obtain ⟨c, hc⟩ := U.base_map u
  obtain ⟨j, C, k, v, hk, ⟨z, hz⟩, e⟩ := E.local_lift b' y (U.patch.alg u ≫ f) c
    (by rw [Category.assoc, hf, hc])
  have hz' : (k.hom ≫ u).base z = x := by rw [comp_base_apply, hz, hy]
  have ht : U.patch.Along ((E.U j).window b').patch f (k.hom ≫ u) v := by
    apply Patch.Along.of_eq
    rw [U.patch.res, Category.assoc]
    exact e
  exact ⟨j, C, k.hom ≫ u, v, (inferInstance : IsOpenImmersion (k.hom ≫ u)), ⟨z, hz'⟩, ht⟩

/-- Functorial action on each of the two spaces. -/
@[expose] def map [AlgebraicGeometry.IsProper q] (b : Side) (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (D.atlas b).space ⟶ (E.atlas b).space := (D.covered E b b f hf).map

theorem map_id [AlgebraicGeometry.IsProper p] (b : Side) :
    D.map D b (𝟙 Y) (Category.id_comp p) = 𝟙 _ :=
  (D.covered D b b _ (Category.id_comp p)).map_id

theorem map_comp [AlgebraicGeometry.IsProper q] [AlgebraicGeometry.IsProper s]
    (b : Side) (f : Y ⟶ Z) (g : Z ⟶ W) (hf : f ≫ q = p) (hg : g ≫ s = q) :
    D.map E b f hf ≫ E.map G b g hg =
      D.map G b (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  Atlas.Covered.map_comp _ _ _

/-- The canonical comparison, allowing different affine covers on the two sides. -/
@[expose] def iso [AlgebraicGeometry.IsProper p] (D' : ModelCover p) (b b' : Side) :
    (D.atlas b).space ≅ (D'.atlas b').space :=
  Atlas.comparison (D.covered D' b b' _ (Category.id_comp p))
    (D'.covered D b' b _ (Category.id_comp p))

end ModelCover

end Masullo.Foundations.PrismaticSite.Analytification
