module

public import Masullo.AppendixA.PeriodComparison.ProperBettiTheorem
public import StacksFrontier.Homology.DerivedComplete.CechReflection
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Masullo.AppendixA.PeriodComparison.GeometricBaseChange_Imports

/-! Complete §A.7.6.2, pp. 594–595: test prisms, prismatic cohomology as a functor of `R`, the completed
derived extension of scalars and the base change maps of Lemmas A.7.6.9 and A.7.6.10 (first part of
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

/-! ### Coefficients in the universe of the sites -/

section LargeCoefficients

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The ring `B` in the universe `Type 1`
of the sites used below. Test prisms and perfectoid test algebras form categories with objects in
`Type 1`, so their cohomology has coefficients in `Type 1`; the ring itself is unchanged. -/
@[expose] def LargeRing (B : Type) : Type 1 := ULift.{1} B

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Ring structure on `LargeRing B`. -/
instance instCommRingLargeRing (B : Type) [CommRing B] : CommRing (LargeRing B) :=
  inferInstanceAs (CommRing (ULift.{1} B))

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The ring isomorphism `LargeRing B → B`,
as a ring map. -/
@[expose] def largeDown (B : Type) [CommRing B] : LargeRing B →+* B :=
  (ULift.ringEquiv (R := B)).toRingHom

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The ring isomorphism `B → LargeRing B`,
as a ring map. -/
@[expose] def largeUp (B : Type) [CommRing B] : B →+* LargeRing B :=
  (ULift.ringEquiv (R := B)).symm.toRingHom

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The map of lifted rings induced by `α :
B → B'`. -/
@[expose] def largeMap {B B' : Type} [CommRing B] [CommRing B'] (α : B →+* B') :
    LargeRing B →+* LargeRing B' :=
  (largeUp B').comp (α.comp (largeDown B))

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. A `B`-module, regarded as a module over
`LargeRing B`. -/
@[expose] def largeMod (B : Type) [CommRing B] :
    ModuleCat.{0} B ⥤ ModuleCat.{1} (LargeRing B) :=
  ModuleCat.uliftFunctor.{1, 0} B ⋙ ModuleCat.restrictScalars (largeDown B)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `largeMod` is additive. -/
instance instAdditiveLargeMod (B : Type) [CommRing B] : (largeMod B).Additive :=
  inferInstanceAs (ModuleCat.uliftFunctor.{1, 0} B ⋙ ModuleCat.restrictScalars _).Additive

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `largeMod` is left exact. -/
instance instPreservesFiniteLimitsLargeMod (B : Type) [CommRing B] :
    PreservesFiniteLimits (largeMod B) :=
  comp_preservesFiniteLimits _ _

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `largeMod` is right exact. -/
instance instPreservesFiniteColimitsLargeMod (B : Type) [CommRing B] :
    PreservesFiniteColimits (largeMod B) :=
  comp_preservesFiniteColimits _ _

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The functor `D(B) → D(LargeRing B)`
induced by the exact functor `largeMod`. -/
@[expose] def largeModD (B : Type) [CommRing B] :
    DerivedCategory (ModuleCat.{0} B) ⥤ DerivedCategory (ModuleCat.{1} (LargeRing B)) :=
  (largeMod B).mapDerivedCategory

end LargeCoefficients

/-! ### Derived limits over a category -/

section Cobar

variable {B B' : Type 1} [CommRing B] [CommRing B'] {K K' : Type 1} [Category.{0} K]
  [Category.{0} K']

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The cosimplicial cobar construction of
a functor `F` from a category `K` to modules: in degree `n` the product of `F(X_n)` over all chains
`X_0 → ⋯ → X_n` in `K`. Its alternating complex computes the derived limit of `F` over `K`. -/
@[expose] def cobarObject (F : K ⥤ ModuleCat.{1} B) : CosimplicialObject (ModuleCat.{1} B) where
  obj n := ModuleCat.of B (∀ σ : Fin (n.len + 1) ⥤ K, F.obj (σ.obj (Fin.last n.len)))
  map {m n} θ := ModuleCat.ofHom
    { toFun := fun x τ ↦
        (F.map (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))).hom
          (x (θ.toOrderHom.monotone.functor ⋙ τ))
      map_add' := fun x y ↦ funext fun τ ↦ map_add _ _ _
      map_smul' := fun c x ↦ funext fun τ ↦ map_smul _ _ _ }
  map_id n := by
    ext x τ
    exact congrArg (fun f : F.obj (τ.obj (Fin.last n.len)) ⟶ F.obj (τ.obj (Fin.last n.len)) ↦
      f.hom (x τ)) ((congrArg F.map (τ.map_id _)).trans (F.map_id _))
  map_comp {l m n} θ η := by
    ext x τ
    refine Eq.trans ?_ (ModuleCat.comp_apply _ _ _)
    rw [← F.map_comp]
    exact congrArg (fun f ↦ (F.map f).hom _) (τ.map_comp _ _)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The map of cobar constructions over a
ring map `α` induced by a functor `G : K' → K` and a natural map from `F ∘ G` to the restriction of
scalars of `F'`. -/
@[expose] def cobarRestrict (α : B →+* B') (G : K' ⥤ K) {F : K ⥤ ModuleCat.{1} B}
    {F' : K' ⥤ ModuleCat.{1} B'} (η : G ⋙ F ⟶ F' ⋙ ModuleCat.restrictScalars α) :
    cobarObject F ⟶ cobarObject F' ⋙ ModuleCat.restrictScalars α where
  app n := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars α).obj ((cobarObject F').obj n))
    { toFun := fun x τ ↦ (η.app (τ.obj (Fin.last n.len))).hom (x (τ ⋙ G))
      map_add' := fun x y ↦ funext fun τ ↦ map_add _ _ _
      map_smul' := fun c x ↦ funext fun τ ↦ map_smul _ _ _ }
  naturality {m n} θ := by
    ext x
    funext τ
    have e := η.naturality (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))
    exact congrArg (fun f : F.obj (G.obj (τ.obj (θ.toOrderHom (Fin.last m.len)))) ⟶
        (ModuleCat.restrictScalars α).obj (F'.obj (τ.obj (Fin.last n.len))) ↦
      f.hom (x (θ.toOrderHom.monotone.functor ⋙ τ ⋙ G))) e

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The linear case of `cobarRestrict`: the
map of cobar constructions induced by a functor `G : K' → K` and a natural map `F ∘ G → F'`. -/
@[expose] def cobarMap (G : K' ⥤ K) {F : K ⥤ ModuleCat.{1} B} {F' : K' ⥤ ModuleCat.{1} B}
    (η : G ⋙ F ⟶ F') : cobarObject F ⟶ cobarObject F' where
  app n := ModuleCat.ofHom
    { toFun := fun x τ ↦ (η.app (τ.obj (Fin.last n.len))).hom (x (τ ⋙ G))
      map_add' := fun x y ↦ funext fun τ ↦ map_add _ _ _
      map_smul' := fun c x ↦ funext fun τ ↦ map_smul _ _ _ }
  naturality {m n} θ := by
    ext x
    funext τ
    have e := η.naturality (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))
    exact congrArg (fun f : F.obj (G.obj (τ.obj (θ.toOrderHom (Fin.last m.len)))) ⟶
        F'.obj (τ.obj (Fin.last n.len)) ↦
      f.hom (x (θ.toOrderHom.monotone.functor ⋙ τ ⋙ G))) e

end Cobar

/-! ### Complexes and additive functors -/

section RestrictComplexes

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Additive functors commute with the
alternating coface complex. -/
@[expose] def alternatingMapIso (G : C ⥤ D) [G.Additive] (X : CosimplicialObject C) :
    (AlgebraicTopology.alternatingCofaceMapComplex D).obj (X ⋙ G) ≅
      (G.mapHomologicalComplex (.up ℕ)).obj
        ((AlgebraicTopology.alternatingCofaceMapComplex C).obj X) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro i _ rfl
    simp [AlgebraicTopology.alternatingCofaceMapComplex,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj,
      AlgebraicTopology.AlternatingCofaceMapComplex.objD, Functor.map_sum,
      CosimplicialObject.δ])

variable [HasZeroObject C] [HasZeroObject D]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Additive functors commute with the
extension of an `ℕ`-indexed complex by zero, in each degree. -/
@[expose] def extendMapObjIso (G : C ⥤ D) [G.Additive] (X : CochainComplex C ℕ) :
    ∀ o : Option ℕ, HomologicalComplex.extend.X ((G.mapHomologicalComplex (.up ℕ)).obj X) o ≅
      G.obj (HomologicalComplex.extend.X X o)
  | some _ => Iso.refl _
  | none => (isZero_zero _).iso (G.map_isZero (isZero_zero _))

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `extendMapObjIso` commutes with the
differentials. -/
theorem extendMapObjIso_comm (G : C ⥤ D) [G.Additive] (X : CochainComplex C ℕ)
    (a b : Option ℕ) :
    (extendMapObjIso G X a).hom ≫ G.map (HomologicalComplex.extend.d X a b) =
      HomologicalComplex.extend.d ((G.mapHomologicalComplex (.up ℕ)).obj X) a b ≫
        (extendMapObjIso G X b).hom := by
  cases a with
  | none => exact (isZero_zero _).eq_of_src _ _
  | some a =>
    cases b with
    | none => exact (G.map_isZero (isZero_zero _)).eq_of_tgt _ _
    | some b => exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Additive functors commute with the
extension of an `ℕ`-indexed complex by zero. -/
@[expose] def extendMapIso (G : C ⥤ D) [G.Additive] (X : CochainComplex C ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj X).extend ComplexShape.embeddingUpNat ≅
      (G.mapHomologicalComplex (.up ℤ)).obj (X.extend ComplexShape.embeddingUpNat) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ extendMapObjIso G X _)
    (fun _ _ _ ↦ extendMapObjIso_comm G X _ _)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `extendMapObjIso` is natural in the
complex. -/
theorem extendMapObjIso_natural (G : C ⥤ D) [G.Additive] {X Y : CochainComplex C ℕ} (φ : X ⟶ Y)
    (a : Option ℕ) :
    HomologicalComplex.extend.mapX ((G.mapHomologicalComplex (.up ℕ)).map φ) a ≫
        (extendMapObjIso G Y a).hom =
      (extendMapObjIso G X a).hom ≫ G.map (HomologicalComplex.extend.mapX φ a) := by
  cases a with
  | none => exact (isZero_zero _).eq_of_src _ _
  | some a => exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Additive functors commute with the
alternating coface complex extended by zero to `ℤ`, naturally in the cosimplicial object. -/
@[expose] def extendedAlternatingIso (G : C ⥤ D) [G.Additive] :
    (CosimplicialObject.whiskering C D).obj G ⋙ AlgebraicTopology.alternatingCofaceMapComplex D ⋙
        ComplexShape.embeddingUpNat.extendFunctor D ≅
      (AlgebraicTopology.alternatingCofaceMapComplex C ⋙
        ComplexShape.embeddingUpNat.extendFunctor C) ⋙ G.mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (fun X ↦
    (ComplexShape.embeddingUpNat.extendFunctor D).mapIso (alternatingMapIso G X) ≪≫
      extendMapIso G ((AlgebraicTopology.alternatingCofaceMapComplex C).obj X)) (by
    intro X Y φ
    have e : (AlgebraicTopology.alternatingCofaceMapComplex D).map
          (((CosimplicialObject.whiskering C D).obj G).map φ) ≫ (alternatingMapIso G Y).hom =
        (alternatingMapIso G X).hom ≫ (G.mapHomologicalComplex (.up ℕ)).map
          ((AlgebraicTopology.alternatingCofaceMapComplex C).map φ) := by
      ext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    have e' : (ComplexShape.embeddingUpNat.extendFunctor D).map
          ((G.mapHomologicalComplex (.up ℕ)).map
            ((AlgebraicTopology.alternatingCofaceMapComplex C).map φ)) ≫
          (extendMapIso G ((AlgebraicTopology.alternatingCofaceMapComplex C).obj Y)).hom =
        (extendMapIso G ((AlgebraicTopology.alternatingCofaceMapComplex C).obj X)).hom ≫
          (G.mapHomologicalComplex (.up ℤ)).map ((ComplexShape.embeddingUpNat.extendFunctor C).map
            ((AlgebraicTopology.alternatingCofaceMapComplex C).map φ)) := by
      ext n
      exact extendMapObjIso_natural G _ _
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← e', ← Category.assoc, ← CategoryTheory.Functor.map_comp, e,
      CategoryTheory.Functor.map_comp, Category.assoc])

end RestrictComplexes

/-! ### Test prisms and prismatic cohomology -/

section TestPrisms

variable (p : Nat.Primes) [Fact p.val.Prime]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. A test object of the prismatic site of
`R(B/t) = (R ⊗ B/t)^∧_p` over the base prism `(B, (t))`: a `B`-algebra `Q` with a `δ`-structure
extending that of `B`, such that `(Q, tQ)` is a bounded prism, and a point `R → Q/tQ`. The point is
given on `R`; as `Q/tQ` is a `p`-complete `B/t`-algebra this is the same as a `B/t`-algebra map from
`R(B/t)` (`relativeMark_extend_unique`). -/
structure TestPrism {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    (R : Type) [CommRing R] : Type 1 where
  ring : CommAlgCat.{0} B
  delta : TauCeti.DeltaRing p.val ring
  prism : @TauCeti.Prism p.val _ ring _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = (Ideal.span {t}).map (algebraMap B ring)
  delta_base (b : B) : delta.delta (algebraMap B ring b) =
    algebraMap B ring (TauCeti.DeltaRing.delta (p := p.val) b)
  point : R →+* (ring ⧸ (Ideal.span {t}).map (algebraMap B ring))

variable {p}
variable {B B' : Type} [CommRing B] [CommRing B'] [TauCeti.DeltaRing p.val B]
  [TauCeti.DeltaRing p.val B'] {t : B} {t' : B'} {R R' : Type} [CommRing R] [CommRing R']

namespace TestPrism

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. A map of test prisms: a map of
`B`-algebras commuting with `δ` and with the points. -/
@[ext] structure Hom (X Y : TestPrism p t R) where
  map : X.ring ⟶ Y.ring
  map_delta (x : X.ring) : map.hom (X.delta.delta x) = Y.delta.delta (map.hom x)
  map_point (r : R) (x : X.ring) : X.point r = Ideal.Quotient.mk _ x →
    Y.point r = Ideal.Quotient.mk _ (map.hom x)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The category of test prisms. -/
instance instCategoryTestPrism : Category.{0} (TestPrism p t R) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ ↦ rfl, fun _ _ e ↦ e⟩
  comp f g := ⟨f.map ≫ g.map,
    fun x ↦ (congrArg g.map.hom (f.map_delta x)).trans (g.map_delta _),
    fun r x e ↦ g.map_point r _ (f.map_point r x e)⟩

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The underlying `B`-algebra of a test
prism. -/
@[expose] def toRing (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) (R : Type) [CommRing R] :
    TestPrism p t R ⥤ CommAlgCat.{0} B where
  obj X := X.ring
  map f := f.map

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The structure functor `(Q, tQ) ↦ Q` on
test prisms, with values in `B`-modules. -/
@[expose] def structureSheaf (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) (R : Type) [CommRing R] :
    TestPrism p t R ⥤ ModuleCat.{1} (LargeRing B) :=
  toRing p t R ⋙ forget₂ (CommAlgCat.{0} B) (AlgCat.{0} B) ⋙
    forget₂ (AlgCat.{0} B) (ModuleCat.{0} B) ⋙ largeMod B

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Functoriality in `R`: composition of
the point with `ψ : R → R'`. -/
@[expose] def pull (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') :
    TestPrism p t R' ⥤ TestPrism p t R where
  obj X := { X with point := X.point.comp ψ }
  map f := ⟨f.map, f.map_delta, fun r x e ↦ f.map_point (ψ r) x e⟩

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The extensions to `Q` of `(t)` and of
`(α t)` agree. -/
theorem map_span_eq {α : B →+* B'} (hα : α t = t') (Q : Type) [CommRing Q] (a : B' →+* Q) :
    (Ideal.span {t}).map (a.comp α) = (Ideal.span {t'}).map a := by
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, RingHom.comp_apply,
    hα]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Restriction of test prisms along a map
of prisms `α : (B, (t)) → (B', (t'))`: a test prism over `(B', (t'))` is one over `(B, (t))` with
the same ring. This is the restriction in the statement of the lemma. -/
@[expose] def restrict (α : B →+* B') (hδ : TauCeti.DeltaRing.IsDeltaMap p.val α)
    (hα : α t = t') (R : Type) [CommRing R] : TestPrism p t' R ⥤ TestPrism p t R where
  obj X :=
    { ring := @CommAlgCat.of B _ X.ring _ ((algebraMap B' X.ring).comp α).toAlgebra
      delta := X.delta
      prism := X.prism
      bounded := X.bounded
      ideal_eq := X.ideal_eq.trans (map_span_eq hα X.ring (algebraMap B' X.ring)).symm
      delta_base := fun b ↦ (X.delta_base (α b)).trans
        (congrArg (algebraMap B' X.ring) (hδ.map_delta b).symm)
      point := (Ideal.quotEquivOfEq
        (map_span_eq hα X.ring (algebraMap B' X.ring)).symm).toRingHom.comp X.point }
  map {X Y} f :=
    { map := @CommAlgCat.ofHom B _ X.ring Y.ring _ ((algebraMap B' X.ring).comp α).toAlgebra _
        ((algebraMap B' Y.ring).comp α).toAlgebra
        (letI := ((algebraMap B' X.ring).comp α).toAlgebra
         letI := ((algebraMap B' Y.ring).comp α).toAlgebra
         { f.map.hom.toRingHom with commutes' := fun b ↦ f.map.hom.commutes (α b) })
      map_delta := f.map_delta
      map_point := fun r x e ↦ by
        have e1 : X.point r = Ideal.Quotient.mk _ x :=
          (Ideal.quotEquivOfEq (map_span_eq hα X.ring (algebraMap B' X.ring)).symm).injective e
        exact congrArg (Ideal.quotEquivOfEq
          (map_span_eq hα Y.ring (algebraMap B' Y.ring)).symm) (f.map_point r x e1) }

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The structure functor is compatible
with restriction of test prisms: the underlying ring does not change. -/
@[expose] def structureRestrict (α : B →+* B') (hδ : TauCeti.DeltaRing.IsDeltaMap p.val α)
    (hα : α t = t') (R : Type) [CommRing R] :
    restrict α hδ hα R ⋙ structureSheaf p t R ⟶
      structureSheaf p t' R ⋙ ModuleCat.restrictScalars (largeMap α) where
  app X := ModuleCat.ofHom
    (X := (structureSheaf p t R).obj ((restrict α hδ hα R).obj X))
    (Y := (ModuleCat.restrictScalars (largeMap α)).obj ((structureSheaf p t' R).obj X))
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ congrArg ULift.up
        (Algebra.smul_def (R := B') (A := X.ring) (α c.down) (show X.ring from x.down)).symm }

end TestPrism

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The cobar construction of the structure
functor over the test prisms of `R`, functorially in the smooth `ℤ`-algebra `R`. -/
@[expose] def prismaticCosimplicial (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) :
    SmoothZ ⥤ CosimplicialObject (ModuleCat.{1} (LargeRing B)) where
  obj R := cobarObject (TestPrism.structureSheaf p t R.obj)
  map {_ R'} ψ := cobarMap (TestPrism.pull p t ψ.hom.hom) (𝟙 (TestPrism.structureSheaf p t R'.obj))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The complex of derived sections of the
structure functor over the test prisms of `R`. -/
@[expose] def prismaticComplex (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) :
    SmoothZ ⥤ CochainComplex (ModuleCat.{1} (LargeRing B)) ℤ :=
  prismaticCosimplicial p t ⋙ AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The prismatic cohomology `Δ_{R(B/t)/B}`
over the base prism `(B, (t))`, as a functor from smooth `ℤ`-algebras to `D(B)`. Deviation: it is
the Čech–Alexander cobar complex of the structure functor over the test prisms of `R`, rather than
sheaf cohomology for the flat topology, which makes the restriction maps of the lemma actual maps of
complexes. TODO(later): the comparison with flat cohomology is not asserted here. The proof on p. 594
argues the acyclicity for the terms of the nerve of the lift and for the completely flat objects over
them, not for every bounded prism; the general comparison is a separate input. -/
@[expose] def prismaticSections (p : Nat.Primes) [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] (t : B) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing B)) :=
  prismaticComplex p t ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Restriction of scalars `D(B') → D(B)`
along `α`. -/
@[expose] def largeRestrictD {B B' : Type} [CommRing B] [CommRing B'] (α : B →+* B') :
    DerivedCategory (ModuleCat.{1} (LargeRing B')) ⥤
      DerivedCategory (ModuleCat.{1} (LargeRing B)) :=
  (ModuleCat.restrictScalars.{1} (largeMap α)).mapDerivedCategory

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Restriction of sections from all test
prisms over `(B, (t))` to those coming from `(B', (t'))`, on cobar constructions. -/
@[expose] def prismaticRestrictCosimplicial (α : B →+* B')
    (hδ : TauCeti.DeltaRing.IsDeltaMap p.val α) (hα : α t = t') :
    prismaticCosimplicial p t ⟶ prismaticCosimplicial p t' ⋙
      (CosimplicialObject.whiskering _ _).obj (ModuleCat.restrictScalars.{1} (largeMap α)) where
  app R := cobarRestrict (largeMap α) (TestPrism.restrict α hδ hα R.obj)
    (TestPrism.structureRestrict α hδ hα R.obj)
  naturality _ _ _ := rfl

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Restriction of test prisms on the
complexes of derived sections. -/
@[expose] def prismaticRestrictComplex (α : B →+* B') (hδ : TauCeti.DeltaRing.IsDeltaMap p.val α)
    (hα : α t = t') :
    prismaticComplex p t ⟶ prismaticComplex p t' ⋙
      (ModuleCat.restrictScalars.{1} (largeMap α)).mapHomologicalComplex (.up ℤ) :=
  Functor.whiskerRight (prismaticRestrictCosimplicial α hδ hα)
      (AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
        ComplexShape.embeddingUpNat.extendFunctor _) ≫
    Functor.whiskerLeft (prismaticCosimplicial p t')
      (extendedAlternatingIso (ModuleCat.restrictScalars.{1} (largeMap α))).hom

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The natural map `Δ_{R(B/t)/B} →
Δ_{R(B'/t')/B'}` given by restriction of test prisms along a map of prisms `α`. -/
@[expose] def prismaticRestrict (α : B →+* B') (hδ : TauCeti.DeltaRing.IsDeltaMap p.val α)
    (hα : α t = t') :
    prismaticSections p t ⟶ prismaticSections p t' ⋙ largeRestrictD α :=
  Functor.whiskerRight (prismaticRestrictComplex α hδ hα) DerivedCategory.Q ≫
    Functor.whiskerLeft (prismaticComplex p t')
      (ModuleCat.restrictScalars.{1} (largeMap α)).mapDerivedCategoryFactors.inv

section GbcAHelpers

/-- The recurrence `(aₙ) ↦ (aₙ - b • aₙ₊₁)` is bijective on a test prism, regarded as a module
over `LargeRing B`, for each element of `B` mapping into an ideal of derived completeness. -/
private theorem gbcA_bijective_test {p : Nat.Primes} [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] {t : B} {R : Type} [CommRing R] (X : TestPrism p t R) {b : B}
    (hb : Function.Bijective (TauCeti.telescope X.ring (algebraMap B X.ring b))) :
    Function.Bijective (fun a : ℕ → (TestPrism.structureSheaf p t R).obj X =>
      fun n => a n - largeUp B b • a (n + 1)) := by
  have key : ∀ (a : ℕ → (TestPrism.structureSheaf p t R).obj X) (n : ℕ),
      (show ULift.{1} X.ring from a n - largeUp B b • a (n + 1)).down =
        TauCeti.telescope X.ring (algebraMap B X.ring b)
          (fun n => (show ULift.{1} X.ring from a n).down) n := by
    intro a n
    rw [TauCeti.telescope_apply, smul_eq_mul]
    exact congrArg (_ - ·) (Algebra.smul_def b (show ULift.{1} X.ring from a (n + 1)).down)
  constructor
  · intro a a' haa
    have h1 := hb.1 (a₁ := fun n => (show ULift.{1} X.ring from a n).down)
      (a₂ := fun n => (show ULift.{1} X.ring from a' n).down) (funext fun n =>
        (key a n).symm.trans ((congrArg ULift.down (congrFun haa n)).trans (key a' n)))
    exact funext fun n => ULift.down_injective (congrFun h1 n)
  · intro c
    obtain ⟨y, hy⟩ := hb.2 fun n => (show ULift.{1} X.ring from c n).down
    exact ⟨fun n => ULift.up (y n), funext fun n => ULift.down_injective
      ((key (fun n => ULift.up (y n)) n).trans (congrFun hy n))⟩

/-- The structure functor takes derived complete values. -/
private theorem gbcA_complete_test {p : Nat.Primes} [Fact p.val.Prime] {B : Type} [CommRing B]
    [TauCeti.DeltaRing p.val B] {t : B} {R : Type} [CommRing R] (X : TestPrism p t R)
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing B)))] :
    IsDerivedCompleteModule (Ideal.span (Set.range ![largeUp B (p.val : B), largeUp B t]))
      ((TestPrism.structureSheaf p t R).obj X) := by
  have hc := @TauCeti.Prism.isDerivedComplete p.val _ X.ring _ X.delta X.prism
  intro a ha
  refine mem_derivedCompleteIdeal_iff.1 ((Ideal.span_le.2 ?_) ha)
  rintro _ ⟨i, rfl⟩
  refine mem_derivedCompleteIdeal_iff.2 ?_
  refine (bijective_recurrence_iff_isDerivedCompleteAt_single _ _).2 ?_
  fin_cases i
  · refine gbcA_bijective_test X (hc.bijective (Ideal.mem_sup_left ?_))
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self _
  · refine gbcA_bijective_test X (hc.bijective (Ideal.mem_sup_right ?_))
    rw [X.ideal_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self t)

end GbcAHelpers

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Over a transversal base prism,
prismatic cohomology is derived `(p, t)`-complete. -/
theorem prismaticSections_complete (PB : TauCeti.Prism p.val B) (ht : PB.ideal = Ideal.span {t})
    (hPB : PB.IsTransversal) (R : SmoothZ) :
    letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing B))) :=
      Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
    IsDerivedComplete (Ideal.span (Set.range ![largeUp B (p.val : B), largeUp B t]))
      ((prismaticSections p t).obj R) := by
  let inst : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing B))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  refine (isDerivedComplete_iff_forall_isDerivedCompleteModule_homology
    (Ideal.span (Set.range ![largeUp B (p.val : B), largeUp B t]))
    ((prismaticSections p t).obj R)).2 fun n ↦ ?_
  refine IsDerivedCompleteModule.of_iso ?_
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (LargeRing B)) n).symm.app
      ((prismaticComplex p t).obj R))
  refine IsDerivedCompleteModule.homology _ (fun i ↦ ?_) n
  by_cases hi : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = i
  · obtain ⟨k, hk⟩ := hi
    refine IsDerivedCompleteModule.of_iso ?_ (HomologicalComplex.extendXIso
      ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
        ((prismaticCosimplicial p t).obj R)) ComplexShape.embeddingUpNat hk).symm
    exact IsDerivedCompleteModule.pi
      (fun σ : Fin (k + 1) ⥤ TestPrism p t R.obj ↦
        (TestPrism.structureSheaf p t R.obj).obj (σ.obj (Fin.last k)))
      fun σ ↦ gbcA_complete_test _
  · have hz := HomologicalComplex.isZero_extend_X
      ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
        ((prismaticCosimplicial p t).obj R)) ComplexShape.embeddingUpNat i
        (fun k hk ↦ hi ⟨k, hk⟩)
    have : Subsingleton (((prismaticComplex p t).obj R).X i) :=
      ModuleCat.isZero_iff_subsingleton.1 hz
    exact IsDerivedCompleteModule.of_subsingleton _

/-- Paper: Complete Lemma A.7.6.8, p. 594. Comparison with the earlier interface:
the functor `prismaticSections` is the lift of a functor with the properties `IsPrismCohFunctor`
(completeness, the prism nerve in coordinates, and Zariski descent), so it agrees with the prism
nerve `IsPrismNerve` in every system of étale coordinates. -/
theorem prismaticSections_isPrismCohFunctor (PB : TauCeti.Prism p.val B)
    (ht : PB.ideal = Ideal.span {t}) (hPB : PB.IsTransversal) :
    ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} B), IsPrismCohFunctor p t Δ ∧
      Nonempty (Δ ⋙ largeModD B ≅ prismaticSections p t) := by
  sorry

end TestPrisms

/-! ### Completed derived extension of scalars -/

section CompletedExtension

variable {B A : Type} [CommRing B] [CommRing A]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Derived completion of `D(A)` at the
ideal `(a, b)`. -/
@[expose] def largeCompletion (a b : A) :
    DerivedCategory (ModuleCat.{1} (LargeRing A)) ⥤ DerivedCategory (ModuleCat.{1} (LargeRing A)) :=
  DerivedCompletion.derivedCompletionFunctor (LargeRing A) ![largeUp A a, largeUp A b]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The unit of derived completion at `(a,
b)`. -/
@[expose] def largeCompletionUnit (a b : A) : 𝟭 _ ⟶ largeCompletion a b :=
  letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing A))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  DerivedCompletion.derivedCompletionUnit (LargeRing A) ![largeUp A a, largeUp A b]

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. An object of `D(A)` is derived complete
at `(a, b)`. -/
@[expose] def IsLargeComplete (a b : A)
    (Z : DerivedCategory (ModuleCat.{1} (LargeRing A))) : Prop :=
  letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing A))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  IsDerivedComplete (Ideal.span (Set.range ![largeUp A a, largeUp A b])) Z

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Universal property of derived
completion: maps to a complete object extend uniquely. -/
theorem largeCompletion_universal (a b : A) (X Z : DerivedCategory (ModuleCat.{1} (LargeRing A)))
    (hZ : IsLargeComplete a b Z) :
    Function.Bijective (fun v : (largeCompletion a b).obj X ⟶ Z ↦
      (largeCompletionUnit a b).app X ≫ v) :=
  letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (LargeRing A))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  (DerivedCompletion.derivedCompletion_isReflection (LargeRing A)
    ![largeUp A a, largeUp A b]).2 X Z hZ

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Derived extension of scalars `- ⊗^L_B
A` along `α : B → A`. -/
@[expose] def largeExt (α : B →+* A) :
    DerivedCategory (ModuleCat.{1} (LargeRing B)) ⥤ DerivedCategory (ModuleCat.{1} (LargeRing A)) :=
  (totalDerivedExtensionScalars.{1, 1, 1} (largeMap α)).functor

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Derived extension of scalars is left
adjoint to restriction. -/
@[expose] def largeExtAdj (α : B →+* A) : largeExt α ⊣ largeRestrictD α :=
  (totalDerivedExtensionScalars.{1, 1, 1} (largeMap α)).adjunction

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The completed derived extension of
scalars `- ⊗̂^L_B A` along `α`, completed at `(a, b)`. -/
@[expose] def largeCompletedExt (α : B →+* A) (a b : A) :
    DerivedCategory (ModuleCat.{1} (LargeRing B)) ⥤ DerivedCategory (ModuleCat.{1} (LargeRing A)) :=
  largeExt α ⋙ largeCompletion a b

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The linear extension `X ⊗^L_B A → Z` of
a `B`-linear map `X → Z`. -/
@[expose] def largeExtLift {α : B →+* A} {X : DerivedCategory (ModuleCat.{1} (LargeRing B))}
    {Z : DerivedCategory (ModuleCat.{1} (LargeRing A))} (g : X ⟶ (largeRestrictD α).obj Z) :
    (largeExt α).obj X ⟶ Z :=
  ((largeExtAdj α).homEquiv X Z).symm g

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The extension `X ⊗̂^L_B A → Z` of a
`B`-linear map from `X` to a complete object `Z` of `D(A)`. -/
@[expose] def largeCompletedLift {α : B →+* A} {a b : A}
    {X : DerivedCategory (ModuleCat.{1} (LargeRing B))}
    {Z : DerivedCategory (ModuleCat.{1} (LargeRing A))} (hZ : IsLargeComplete a b Z)
    (g : X ⟶ (largeRestrictD α).obj Z) : (largeCompletedExt α a b).obj X ⟶ Z :=
  (Equiv.ofBijective _ (largeCompletion_universal a b _ Z hZ)).symm (largeExtLift g)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `largeCompletedLift` is characterized
by its composite with the completion unit. -/
theorem largeCompletedLift_fac {α : B →+* A} {a b : A}
    {X : DerivedCategory (ModuleCat.{1} (LargeRing B))}
    {Z : DerivedCategory (ModuleCat.{1} (LargeRing A))} (hZ : IsLargeComplete a b Z)
    (g : X ⟶ (largeRestrictD α).obj Z) :
    (largeCompletionUnit a b).app _ ≫ largeCompletedLift hZ g = largeExtLift g :=
  (Equiv.ofBijective _ (largeCompletion_universal a b _ Z hZ)).apply_symm_apply (largeExtLift g)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `largeCompletedLift` for a natural
transformation; the result is natural. -/
@[expose] def largeCompletedLiftNat {J : Type*} [Category* J] {α : B →+* A} {a b : A}
    {X : J ⥤ DerivedCategory (ModuleCat.{1} (LargeRing B))}
    {Z : J ⥤ DerivedCategory (ModuleCat.{1} (LargeRing A))}
    (hZ : ∀ j, IsLargeComplete a b (Z.obj j)) (g : X ⟶ Z ⋙ largeRestrictD α) :
    X ⋙ largeCompletedExt α a b ⟶ Z where
  app j := largeCompletedLift (hZ j) (g.app j)
  naturality i j f := by
    refine (largeCompletion_universal a b _ (Z.obj j) (hZ j)).injective ?_
    have e1 := (largeCompletionUnit a b).naturality ((largeExt α).map (X.map f))
    have e2 : (largeExt α).map (X.map f) ≫ largeExtLift (g.app j) =
        largeExtLift (g.app i) ≫ Z.map f := by
      unfold largeExtLift
      rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg _ (g.naturality f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (largeCompletedLift_fac (hZ j) _)).trans
        (e2.trans ((congrArg (· ≫ _) (largeCompletedLift_fac (hZ i) _).symm).trans
          (Category.assoc _ _ _))))))

end CompletedExtension

/-! ### Lemmas A.7.6.9 and A.7.6.10: the base change maps -/

section gbcBHelpers

section DerivedEquivalence

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- An isomorphism of exact functors induces an isomorphism of derived functors. -/
private theorem gbcB_isIso_mapDerived {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ≅ G) : IsIso (NatTrans.mapDerivedCategory τ.hom) := by
  have h (Y : DerivedCategory C₁) : IsIso ((NatTrans.mapDerivedCategory τ.hom).app Y) := by
    obtain ⟨X, ⟨i⟩⟩ : ∃ X, Nonempty (DerivedCategory.Q.obj X ≅ Y) :=
      ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso Y⟩⟩
    have : IsIso ((NatTrans.mapHomologicalComplex τ.hom (.up ℤ)).app X) :=
      ((NatIso.mapHomologicalComplex τ (.up ℤ)).app X).isIso_hom
    have h1 : IsIso ((NatTrans.mapDerivedCategory τ.hom).app (DerivedCategory.Q.obj X)) := by
      rw [NatTrans.mapDerivedCategory_app_Q_obj]
      infer_instance
    exact (NatTrans.isIso_app_iff_of_iso _ i).1 h1
  exact NatIso.isIso_of_isIso_app _

/-- The derived functor of an exact equivalence is an equivalence. -/
private theorem gbcB_isEquivalence_mapDerived (e : C₁ ≌ C₂) (F : C₁ ⥤ C₂) (hF : F = e.functor)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsEquivalence := by
  subst hF
  have : e.inverse.Additive := inferInstance
  have h1 := gbcB_isIso_mapDerived e.unitIso
  have h2 := gbcB_isIso_mapDerived e.counitIso
  exact (CategoryTheory.Equivalence.mk e.functor.mapDerivedCategory e.inverse.mapDerivedCategory
    ((Functor.mapDerivedCategoryIdIso C₁).symm ≪≫ asIso (NatTrans.mapDerivedCategory e.unitIso.hom) ≪≫
      (Functor.mapDerivedCategoryCompIso e.functor e.inverse).symm)
    (Functor.mapDerivedCategoryCompIso e.inverse e.functor ≪≫
      asIso (NatTrans.mapDerivedCategory e.counitIso.hom) ≪≫
      (Functor.mapDerivedCategoryIdIso C₂))).isEquivalence_functor

end DerivedEquivalence

/-- Restriction along a ring isomorphism is an equivalence of derived categories. -/
private theorem gbcB_largeRestrictD_isEquivalence {B B' : Type} [CommRing B] [CommRing B']
    (e : B ≃+* B') : (largeRestrictD e.toRingHom).IsEquivalence :=
  gbcB_isEquivalence_mapDerived (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    ((ULift.ringEquiv (R := B)).trans (e.trans (ULift.ringEquiv (R := B')).symm))) _ rfl

/-- The linear extension of an isomorphism along a ring isomorphism is an isomorphism. -/
private theorem gbcB_isIso_largeExtLift {B B' : Type} [CommRing B] [CommRing B']
    (e : B ≃+* B') {X : DerivedCategory (ModuleCat.{1} (LargeRing B))}
    {Z : DerivedCategory (ModuleCat.{1} (LargeRing B'))}
    (g : X ⟶ (largeRestrictD e.toRingHom).obj Z) [IsIso g] : IsIso (largeExtLift g) := by
  have := gbcB_largeRestrictD_isEquivalence e
  have h : largeExtLift g = (largeExt e.toRingHom).map g ≫
      (largeExtAdj e.toRingHom).counit.app Z := Adjunction.homEquiv_counit _ _ _ _
  rw [h]
  infer_instance

section Precompose

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Composition with a fully faithful functor which is bijective on objects is bijective on
functors. -/
private theorem gbcB_comp_bijective {J : Type u₁} [Category.{v₁} J] {K : Type u₂}
    [Category.{v₂} K] {L : Type u₃} [Category.{v₃} L] (G : K ⥤ L) [G.Full] [G.Faithful]
    (hG : Function.Bijective G.obj) : Function.Bijective (fun τ : J ⥤ K ↦ τ ⋙ G) := by
  constructor
  · intro τ τ' h
    have ho : τ.obj = τ'.obj := funext fun j ↦ hG.1 (congrArg (fun F : J ⥤ L ↦ F.obj j) h)
    obtain ⟨o, m, _, _⟩ := τ
    obtain ⟨o', m', _, _⟩ := τ'
    obtain rfl : o = o' := ho
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ G.map_injective ?_
    have e := Functor.congr_hom h f
    simpa using e
  · intro σ
    choose o ho using fun j ↦ hG.2 (σ.obj j)
    obtain ⟨o', m, hid, hc⟩ := σ
    obtain rfl : (fun j ↦ G.obj (o j)) = o' := funext ho
    exact ⟨{ obj := o
             map := fun f ↦ G.preimage (m f)
             map_id := fun j ↦ G.map_injective
               ((G.map_preimage _).trans ((hid j).trans (G.map_id _).symm))
             map_comp := fun f g ↦ G.map_injective ((G.map_preimage _).trans ((hc f g).trans
               ((congrArg₂ _ (G.map_preimage _).symm (G.map_preimage _).symm).trans
                 (G.map_comp _ _).symm))) },
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ by simp⟩

end Precompose

section Restrict

variable {p : Nat.Primes} [Fact p.val.Prime]
variable {B B' : Type} [CommRing B] [CommRing B'] [TauCeti.DeltaRing p.val B]
  [TauCeti.DeltaRing p.val B'] {t : B} {t' : B'}

/-- Two test prisms with the same `δ`-ring, equal algebra structures and the same point are
equal. -/
private theorem gbcB_testPrism_eq (R : Type) [CommRing R] (Q : Type) [CommRing Q]
    (a₁ a₂ : Algebra B Q) (ha : a₁ = a₂) (δ : TauCeti.DeltaRing p.val Q)
    (P : @TauCeti.Prism p.val _ Q _ δ) (hP : P.IsBounded)
    (i₁ : P.ideal = (Ideal.span {t}).map (@algebraMap B Q _ _ a₁))
    (i₂ : P.ideal = (Ideal.span {t}).map (@algebraMap B Q _ _ a₂))
    (d₁ : ∀ b, δ.delta (@algebraMap B Q _ _ a₁ b) =
      @algebraMap B Q _ _ a₁ (TauCeti.DeltaRing.delta (p := p.val) b))
    (d₂ : ∀ b, δ.delta (@algebraMap B Q _ _ a₂ b) =
      @algebraMap B Q _ _ a₂ (TauCeti.DeltaRing.delta (p := p.val) b))
    (f₁ : R →+* Q ⧸ (Ideal.span {t}).map (@algebraMap B Q _ _ a₁))
    (f₂ : R →+* Q ⧸ (Ideal.span {t}).map (@algebraMap B Q _ _ a₂))
    (hf : ∀ r x, f₁ r = Ideal.Quotient.mk _ x → f₂ r = Ideal.Quotient.mk _ x) :
    (⟨@CommAlgCat.of B _ Q _ a₁, δ, P, hP, i₁, d₁, f₁⟩ : TestPrism p t R) =
      ⟨@CommAlgCat.of B _ Q _ a₂, δ, P, hP, i₂, d₂, f₂⟩ := by
  subst ha
  obtain rfl : f₁ = f₂ := RingHom.ext fun r ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f₁ r)
    exact hx.symm.trans (hf r x hx.symm).symm
  rfl

/-- Equality of classes does not change under the identifications of quotients by equal ideals. -/
private theorem gbcB_quot_transport {Q : Type} [CommRing Q] {I₁ I₂ I₃ : Ideal Q} (h₁ : I₁ = I₂)
    (h₂ : I₂ = I₃) (h₃ : I₃ = I₁) (z : Q ⧸ I₁) (x : Q)
    (e : Ideal.quotEquivOfEq h₂ (Ideal.quotEquivOfEq h₁ z) = Ideal.Quotient.mk I₃ x) :
    z = Ideal.Quotient.mk I₁ x := by
  subst h₁ h₂
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact e

/-- Restriction along `α` after restriction along an inverse of `α` is the identity on objects. -/
private theorem gbcB_restrict_restrict (α : B →+* B') (β : B' →+* B)
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (hβ : TauCeti.DeltaRing.IsDeltaMap p.val β)
    (ht : α t = t') (ht' : β t' = t) (hβα : β.comp α = RingHom.id B) (R : Type) [CommRing R]
    (X : TestPrism p t R) :
    (TestPrism.restrict α hα ht R).obj ((TestPrism.restrict β hβ ht' R).obj X) = X := by
  obtain ⟨Q, δ, P, hP, i, d, f⟩ := X
  refine gbcB_testPrism_eq R Q _ Q.algebra ?_ δ P hP _ i _ d _ f ?_
  · refine Algebra.algebra_ext _ _ fun b ↦ ?_
    exact congrArg (algebraMap B Q) (DFunLike.congr_fun hβα b)
  · intro r x e
    have hs : (Ideal.span {t}).map (((algebraMap B Q).comp β).comp α) =
        (Ideal.span {t}).map (algebraMap B Q) := by
      rw [RingHom.comp_assoc, hβα, RingHom.comp_id]
    exact gbcB_quot_transport (TestPrism.map_span_eq ht' Q (algebraMap B Q)).symm
      (TestPrism.map_span_eq ht Q ((algebraMap B Q).comp β)).symm hs (f r) x e

/-- Restriction of test prisms along an isomorphism of prisms is bijective on objects. -/
private theorem gbcB_restrict_bijective (α : B →+* B') (β : B' →+* B)
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (hβ : TauCeti.DeltaRing.IsDeltaMap p.val β)
    (ht : α t = t') (hβα : β.comp α = RingHom.id B) (hαβ : α.comp β = RingHom.id B')
    (R : Type) [CommRing R] :
    Function.Bijective (TestPrism.restrict α hα ht R).obj := by
  have ht' : β t' = t := ht ▸ DFunLike.congr_fun hβα t
  exact ⟨Function.LeftInverse.injective (g := (TestPrism.restrict β hβ ht' R).obj)
      (gbcB_restrict_restrict β α hβ hα ht' ht hαβ R),
    Function.RightInverse.surjective (g := (TestPrism.restrict β hβ ht' R).obj)
      (gbcB_restrict_restrict α β hα hβ ht ht' hβα R)⟩

/-- Restriction of test prisms along a map of prisms is faithful. -/
private theorem gbcB_restrict_faithful (α : B →+* B')
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (ht : α t = t') (R : Type) [CommRing R] :
    (TestPrism.restrict α hα ht R).Faithful where
  map_injective {X Y f g} e := by
    refine TestPrism.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))
    exact congrArg (fun k : (TestPrism.restrict α hα ht R).obj X ⟶
      (TestPrism.restrict α hα ht R).obj Y ↦ k.map.hom x) e

/-- Restriction of test prisms along a surjective map of prisms is full. -/
private theorem gbcB_restrict_full (α : B →+* B') (hs : Function.Surjective α)
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (ht : α t = t') (R : Type) [CommRing R] :
    (TestPrism.restrict α hα ht R).Full where
  map_surjective {X Y} f := by
    let g : X.ring →ₐ[B'] Y.ring :=
      { toFun := fun x ↦ f.map.hom x
        map_one' := map_one f.map.hom
        map_mul' := map_mul f.map.hom
        map_zero' := map_zero f.map.hom
        map_add' := map_add f.map.hom
        commutes' := fun b ↦ by
          obtain ⟨c, rfl⟩ := hs b
          exact f.map.hom.commutes c }
    refine ⟨⟨CommAlgCat.ofHom g, f.map_delta, fun r x e ↦ ?_⟩, rfl⟩
    refine (Ideal.quotEquivOfEq (TestPrism.map_span_eq ht Y.ring
      (algebraMap B' Y.ring)).symm).injective ?_
    exact f.map_point r x (congrArg (Ideal.quotEquivOfEq (TestPrism.map_span_eq ht X.ring
      (algebraMap B' X.ring)).symm) e)

/-- A family over the source of a bijection extends uniquely along it. -/
private theorem gbcB_precomp_bijective {T T' : Type*} (P : T → Type*) (e : T' → T)
    (he : Function.Bijective e) : Function.Bijective (fun (x : ∀ σ, P σ) (τ : T') ↦ x (e τ)) := by
  refine ⟨fun x y h ↦ funext fun σ ↦ ?_, fun y ↦
    ⟨(Equiv.piCongrLeft P (Equiv.ofBijective e he)) y, funext fun τ ↦
      Equiv.piCongrLeft_apply_apply P (Equiv.ofBijective e he) y τ⟩⟩
  obtain ⟨τ, rfl⟩ := he.2 σ
  exact congrFun h τ

/-- Restriction of sections along an isomorphism of prisms is an isomorphism of cobar
constructions. -/
private theorem gbcB_isIso_restrictCosimplicial (α : B →+* B') (β : B' →+* B)
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (hβ : TauCeti.DeltaRing.IsDeltaMap p.val β)
    (ht : α t = t') (hβα : β.comp α = RingHom.id B) (hαβ : α.comp β = RingHom.id B')
    (R : SmoothZ) : IsIso ((prismaticRestrictCosimplicial α hα ht).app R) := by
  have hb := gbcB_restrict_bijective α β hα hβ ht hβα hαβ R.obj
  have := gbcB_restrict_faithful α hα ht R.obj
  have := gbcB_restrict_full α (fun b ↦ ⟨β b, DFunLike.congr_fun hαβ b⟩) hα ht R.obj
  have h (n : SimplexCategory) :
      IsIso (((prismaticRestrictCosimplicial α hα ht).app R).app n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact gbcB_precomp_bijective
      (fun σ : Fin (n.len + 1) ⥤ TestPrism p t R.obj ↦
        (TestPrism.structureSheaf p t R.obj).obj (σ.obj (Fin.last n.len)))
      (fun τ ↦ τ ⋙ TestPrism.restrict α hα ht R.obj)
      (gbcB_comp_bijective (J := Fin (n.len + 1)) _ hb)
  exact NatIso.isIso_of_isIso_app _

/-- A composite of natural transformations is an isomorphism at an object if both factors are. -/
private theorem gbcB_isIso_comp_app {K L : Type*} [Category* K] [Category* L] {F G H : K ⥤ L}
    (a : F ⟶ G) (b : G ⟶ H) (X : K) (ha : IsIso (a.app X)) (hb : IsIso (b.app X)) :
    IsIso ((a ≫ b).app X) := by
  rw [NatTrans.comp_app]
  exact IsIso.comp_isIso

/-- Restriction of derived sections along an isomorphism of prisms is an isomorphism. -/
private theorem gbcB_isIso_prismaticRestrict (α : B →+* B') (β : B' →+* B)
    (hα : TauCeti.DeltaRing.IsDeltaMap p.val α) (hβ : TauCeti.DeltaRing.IsDeltaMap p.val β)
    (ht : α t = t') (hβα : β.comp α = RingHom.id B) (hαβ : α.comp β = RingHom.id B')
    (R : SmoothZ) : IsIso ((prismaticRestrict α hα ht).app R) := by
  have h0 := gbcB_isIso_restrictCosimplicial α β hα hβ ht hβα hαβ R
  have h1 : IsIso ((prismaticRestrictComplex α hα ht).app R) := by
    unfold prismaticRestrictComplex
    have h2 := (AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
      ComplexShape.embeddingUpNat.extendFunctor _).map_isIso
        ((prismaticRestrictCosimplicial α hα ht).app R)
    exact gbcB_isIso_comp_app _ _ R h2 (Iso.isIso_hom ((extendedAlternatingIso
      (ModuleCat.restrictScalars.{1} (largeMap α))).app ((prismaticCosimplicial p t').obj R)))
  unfold prismaticRestrict
  exact gbcB_isIso_comp_app _ _ R
    (DerivedCategory.Q.map_isIso ((prismaticRestrictComplex α hα ht).app R))
    (Iso.isIso_inv ((ModuleCat.restrictScalars.{1} (largeMap α)).mapDerivedCategoryFactors.app
      ((prismaticComplex p t').obj R)))

end Restrict

end gbcBHelpers

section GeometricBaseChange

variable (p : Nat.Primes) [Fact p.val.Prime]
  (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : tilt(p.val, C))

attribute [local instance] deltaRingDp deltaRingAinf

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The functor `R ↦ Δ_{R(D_p/d)/D_p}` over
the prism `(D_p, (d))`, `d = [p]_q`. -/
@[expose] def qPrismatic : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing Dp[p])) :=
  prismaticSections p (qDeRhamGen p)

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The functor `R ↦ Δ_{Y/(A,(ξ))}` over
the prism `(A_inf, (ξ))`. -/
@[expose] def xiPrismatic (hε : IsRootSystem p.val C ε) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :=
  prismaticSections p (xi p.val C ε hε)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The functor `R ↦ Δ_{Y/(A,(ξ̃))}` over
the prism `(A_inf, (ξ̃))`. -/
@[expose] def xiTildePrismatic (hε : IsRootSystem p.val C ε) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :=
  prismaticSections p (periodXiTilde p C ε hε)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The restriction map along `f : (D_p,
(d)) → (A_inf, (ξ̃))`, `q ↦ [ε]`. -/
@[expose] def restrictF (hε : IsRootSystem p.val C ε) :
    qPrismatic p ⟶
    xiTildePrismatic p C ε hε ⋙ largeRestrictD (periodMapDp p C ε hε) :=
  prismaticRestrict _ (periodMaps_prism p C ε hε).2.1.1 (period_scalars p C ε hε).2.2.1

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The restriction map along `f_- : (D_p,
(d)) → (A_inf, (ξ))`, `q ↦ [ε^{1/p}]`. -/
@[expose] def restrictFMinus (hε : IsRootSystem p.val C ε) :
    qPrismatic p ⟶
    xiPrismatic p C ε hε ⋙ largeRestrictD (periodMapDpMinus p C ε hε) :=
  prismaticRestrict _ (periodMaps_prism p C ε hε).1.1 (period_scalars p C ε hε).2.1

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The restriction map along the
isomorphism of prisms `φ : (A_inf, (ξ)) → (A_inf, (ξ̃))`. -/
@[expose] def restrictFrob (hε : IsRootSystem p.val C ε) :
    xiPrismatic p C ε hε ⟶
    xiTildePrismatic p C ε hε ⋙ largeRestrictD (φinf(p.val, C)).toRingHom :=
  prismaticRestrict _ (periodMaps_prism p C ε hε).2.2.1 rfl

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. `Δ_{Y/(A,(ξ̃))}` is derived `(p,
ξ̃)`-complete. -/
theorem xiTildePrismatic_complete (hε : IsRootSystem p.val C ε)
    (R : SmoothZ) :
    IsLargeComplete ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε)
      ((xiTildePrismatic p C ε hε).obj R) := by
  refine prismaticSections_complete (periodPrismXiTilde p C ε hε)
    (TauCeti.Prism.ofIsDistinguished_ideal _ _ _) ?_ R
  rw [TauCeti.Prism.isTransversal_iff, periodPrismXiTilde,
    TauCeti.Prism.ofIsDistinguished_ideal]
  exact (periodPrisms_spec p C ε hε).2.2.2.2

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. `Δ_{Y/(A,(ξ))}` is derived `(p,
ξ)`-complete. -/
theorem xiPrismatic_complete (hε : IsRootSystem p.val C ε)
    (R : SmoothZ) :
    IsLargeComplete ((p.val : ℕ) : Ainf(p.val, C)) (xi p.val C ε hε)
      ((xiPrismatic p C ε hε).obj R) := by
  refine prismaticSections_complete (periodPrismXi p C ε hε)
    (TauCeti.Prism.ofIsDistinguished_ideal _ _ _) ?_ R
  rw [TauCeti.Prism.isTransversal_iff, periodPrismXi, TauCeti.Prism.ofIsDistinguished_ideal]
  exact (periodPrisms_spec p C ε hε).1.2.2.2

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. The map of display (A.7.6.11),
`Δ_{R(D_p/d)/D_p} ⊗̂^L_{D_p,f} A_inf → Δ_{R(𝒪)/A_inf}`: the completed extension of the map given by
restriction of test prisms along `f`. It is a natural transformation in `R`, which is the naturality
asserted in the lemma. -/
@[expose] def geometricBaseChange (hε : IsRootSystem p.val C ε) :
    qPrismatic p ⋙ largeCompletedExt (periodMapDp p C ε hε)
        ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ⟶
      xiTildePrismatic p C ε hε :=
  largeCompletedLiftNat (xiTildePrismatic_complete p C ε hε) (restrictF p C ε hε)

/-- Paper: Complete Lemma A.7.6.9 (ADI Lemma 7.6.8), p. 594. Geometric base change on a constant
family, display (A.7.6.11): for every smooth `ℤ`-algebra `R` the map given by restriction of test
prisms along `f : (D_p, (d)) → (A_inf, (ξ̃))` is an equivalence. Naturality in `R` is part of the
definition of `geometricBaseChange`. The completion on the left is at `(p, ξ̃)`, and `f(d) = ξ̃`. -/
theorem geometric_base_change (hε : IsRootSystem p.val C ε)
    (R : SmoothZ) : IsIso ((geometricBaseChange p C ε hε).app R) := by
  sorry

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The functor `R ↦ (qΩ_R)^{∧,L}_p` with
values in `D(D_p)`, for an algebra-valued functor `Φ` as in Theorem A.7.1.6 and the derived
`p`-completion `Lp`. -/
@[expose] def qCompletedLarge (Φ : SmoothZ ⥤ IAlgebra) (Lp : DPCompletion p) :
    SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (LargeRing Dp[p])) :=
  Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ Lp.F ⋙ largeModD Dp[p]

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The Frobenius pullback `φ^*M = M
⊗^L_{A,φ} A`. -/
@[expose] def frobeniusPullback : DerivedCategory (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) ⥤
    DerivedCategory (ModuleCat.{1} (LargeRing (Ainf(p.val, C)))) :=
  largeExt (φinf(p.val, C)).toRingHom

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The linear map `φ^*Δ_{Y/(A,(ξ))} →
Δ_{Y/(A,(ξ̃))}` extending restriction along the isomorphism of prisms `φ`. -/
@[expose] def frobeniusBaseChange (hε : IsRootSystem p.val C ε)
    (R : SmoothZ) :
    (frobeniusPullback p C).obj ((xiPrismatic p C ε hε).obj R) ⟶
      (xiTildePrismatic p C ε hε).obj R :=
  largeExtLift ((restrictFrob p C ε hε).app R)

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. "Passage from `f_-` to `f` is
precisely pullback by `φ`": the linearized restriction map along `φ` is an equivalence. This step of
the proof pins down the target of the second equivalence in (A.7.6.12). -/
theorem frobeniusBaseChange_isIso (hε : IsRootSystem p.val C ε)
    (R : SmoothZ) : IsIso (frobeniusBaseChange p C ε hε R) := by
  have hφ := (periodMaps_prism p C ε hε).2.2.1
  have hψ : TauCeti.DeltaRing.IsDeltaMap p.val (φinf(p.val, C)).symm.toRingHom := by
    refine ⟨fun x ↦ (φinf(p.val, C)).injective ?_⟩
    refine ((φinf(p.val, C)).apply_symm_apply _).trans (Eq.trans ?_ (hφ.map_delta _).symm)
    exact congrArg _ ((φinf(p.val, C)).apply_symm_apply x).symm
  have : IsIso ((restrictFrob p C ε hε).app R) :=
    gbcB_isIso_prismaticRestrict _ (φinf(p.val, C)).symm.toRingHom hφ hψ rfl
      (RingHom.ext fun x ↦ (φinf(p.val, C)).symm_apply_apply x)
      (RingHom.ext fun x ↦ (φinf(p.val, C)).apply_symm_apply x) R
  exact gbcB_isIso_largeExtLift (φinf(p.val, C)) _

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The equivalence `ePlus` from the
extension along `f` to `φ^*Δ_{Y/(A,(ξ))}` is the one of the lemma: followed by `φ^*Δ_{Y/(A,(ξ))} ≃
Δ_{Y/(A,(ξ̃))}` it is the completed extension of `κ` followed by restriction of test prisms along
`f`, where `κ` identifies `(qΩ_R)^{∧,L}_p` with prismatic cohomology over `(D_p, (d))` (Lemma
A.7.6.3). -/
@[expose] def IsFrobeniusTwist (hε : IsRootSystem p.val C ε)
    (Φ : SmoothZ ⥤ IAlgebra) (Lp : DPCompletion p)
    (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p)
    (ePlus : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
        ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
      xiPrismatic p C ε hε ⋙ frobeniusPullback p C) : Prop :=
  ∀ R : SmoothZ, ePlus.hom.app R ≫ frobeniusBaseChange p C ε hε R =
    largeCompletedLift (xiTildePrismatic_complete p C ε hε R)
      (κ.hom.app R ≫ (restrictF p C ε hε).app R)

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The two natural equivalences of
display (A.7.6.12) for the functor `Φ`, the prime `p` and the geometric point `(C, ε)`, for a fixed
identification `κ` of `(qΩ_R)^{∧,L}_p` with prismatic cohomology over `(D_p, (d))` and the fixed
equivalence `t` along `f`: the completed extension along `f_-` is `Δ_{Y/(A,(ξ))}` through `κ` and
restriction of test prisms, and `t`, the extension along `f`, is `φ^*Δ_{Y/(A,(ξ))}` through the same
`κ` (`IsFrobeniusTwist`). The completions are at `(p, ξ)` and `(p, ξ̃)`, the images of `(p, d)`. The
identification `κ` is an input, so that it cannot vary with the geometric point. -/
@[expose] def HasTwoPeriodValues (hε : IsRootSystem p.val C ε)
    (Φ : SmoothZ ⥤ IAlgebra) (Lp : DPCompletion p)
    (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p)
    (t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
        ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
      xiPrismatic p C ε hε ⋙ frobeniusPullback p C) : Prop :=
  (∃ eMinus : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDpMinus p C ε hε)
        ((p.val : ℕ) : Ainf(p.val, C)) (xi p.val C ε hε) ≅ xiPrismatic p C ε hε,
    ∀ R : SmoothZ, eMinus.hom.app R =
      largeCompletedLift (xiPrismatic_complete p C ε hε R)
        (κ.hom.app R ≫ (restrictFMinus p C ε hε).app R)) ∧
  IsFrobeniusTwist p C ε hε Φ Lp κ t

end GeometricBaseChange
