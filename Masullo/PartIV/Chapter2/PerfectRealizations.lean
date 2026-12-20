module

public import Masullo.PartIV.Chapter2.ModuliGroupoid
public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsComp
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Masullo.PartIV.Chapter2.PerfectRealizations_Imports

/-! Complete §IV.2.5.1, p. 423. Spaces of comparisons, including their higher simplices. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

open Limits MonoidalCategory
open scoped Simplicial

/-- Paper: Complete IV.2.5.1, p. 423. Strict models for the objects of Perf. -/
structure StrictPerfect (A : Type) [CommRing A] where
  K : CochainComplex (ModuleCat.{0} A) ℤ
  bounded : ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b
  finite (i : ℤ) : Module.Finite A (K.X i)
  proj (i : ℤ) : Module.Projective A (K.X i)

section Spaces
variable {A B : Type} [CommRing A] [CommRing B]

/-- Paper: Complete IV.2.5.1, p. 423. Keep quasi-isomorphisms as arrows before
taking the nerve. In particular homotopic arrows have not been identified. -/
instance instStrictPerfectCategory (A : Type) [CommRing A] : Category (StrictPerfect A) where
  Hom X Y := { f : X.K ⟶ Y.K // QuasiIso f }
  id X := ⟨𝟙 X.K, inferInstance⟩
  comp f g := ⟨f.val ≫ g.val, by
    have := f.property
    have := g.property
    infer_instance⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

section StrictExtension

private def extendStrictObject (f : A →+* B) (X : StrictPerfect A) : StrictPerfect B where
  K := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.K
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := X.bounded
    exact ⟨a, b, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      (ModuleCat.extendScalars f).map_isZero (X.K.isZero_of_isStrictlyGE a i hi),
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      (ModuleCat.extendScalars f).map_isZero (X.K.isZero_of_isStrictlyLE b i hi)⟩
  finite i := by
    let := f.toAlgebra
    have := X.finite i
    exact inferInstanceAs (Module.Finite B (B ⊗[A] X.K.X i))
  proj i := by
    let := f.toAlgebra
    have := X.proj i
    exact inferInstanceAs (Module.Projective B (B ⊗[A] X.K.X i))

-- The comparison is invertible at both strict models, so naturality identifies the
-- image of the chain map in the derived category with a conjugate of derived base change.
open CochainComplex.DerivedExtensionScalars in
private theorem extendStrict_quasiIso (f : A →+* B) {X Y : StrictPerfect A} (a : X ⟶ Y) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      a.val) := by
  let T := derivedExtensionScalarsGeneral.{0, 0, 0} f
  have cmp (M : StrictPerfect A) : IsIso (T.comparison.app M.K) := by
    obtain ⟨_, b, _, hb⟩ := M.bounded
    let (i : ℤ) : Module.Projective A (M.K.X i) := M.proj i
    exact T.comparison_isIso_of_projective M.K b
  have := cmp X
  have := cmp Y
  have : IsIso (DerivedCategory.Q.map a.val) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat A) _).2 a.property
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat B) _).1
  have eq := (IsIso.eq_inv_comp _).2 (T.comparison.naturality a.val).symm
  simp only [Functor.comp_map] at eq
  exact (congrArg IsIso eq).mpr (by infer_instance)

end StrictExtension

/-- Paper: Complete IV.2.5.1, p. 423. Termwise scalar extension of strict models
computes derived extension and carries quasi-isomorphisms to quasi-isomorphisms. -/
theorem strictExtension_exists (f : A →+* B) :
    ∃ (E : StrictPerfect A ⥤ StrictPerfect B)
      (e : ∀ X, (E.obj X).K ≅
        ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.K),
      ∀ X Y (a : X ⟶ Y), (E.map a).val ≫ (e Y).hom =
        (e X).hom ≫ ((ModuleCat.extendScalars f).mapHomologicalComplex
          (ComplexShape.up ℤ)).map a.val := by
  let F := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  let E : StrictPerfect A ⥤ StrictPerfect B :=
    { obj := extendStrictObject f
      map a := ⟨_, extendStrict_quasiIso f a⟩
      map_id X := Subtype.ext (F.map_id X.K)
      map_comp a b := Subtype.ext (F.map_comp a.val b.val) }
  exact ⟨E, fun _ => Iso.refl _, fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Paper: Complete IV.2.5.1, p. 423. A functorial Kan replacement for taking
classifying spaces. The unit is required to be an anodyne extension. -/
structure PerfReplacement where
  R : SSet.{1} ⥤ SSet.{1}
  η : 𝟭 _ ⟶ R
  anodyne (X) : SSet.anodyneExtensions (η.app X)
  kan (X) : SSet.KanComplex (R.obj X)

/-- Paper: Complete IV.2.5.1, p. 423. The core of perfect complexes as a space. -/
@[expose] def perfSpace (r : PerfReplacement) (A : Type) [CommRing A] : SSet.{1} :=
  r.R.obj (nerve (StrictPerfect A))

/-- Paper: Complete IV.2.5.1, p. 423. Base change on the space of perfect complexes. -/
@[expose] def perfMap (r : PerfReplacement) (f : A →+* B) : perfSpace r A ⟶ perfSpace r B :=
  r.R.map (nerveMap (strictExtension_exists f).choose)

/-- Paper: Complete (IV.2.5.1.1), p. 423. The element 1 ⊗ z in the chosen
strict model for scalar extension. -/
@[expose] def strictUnit (f : A →+* B) (M : StrictPerfect A) (n : ℤ) (z : M.K.X n) :
    ((strictExtension_exists f).choose.obj M).K.X n :=
  (((strictExtension_exists f).choose_spec.choose M).inv.f n)
    (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M.K.X n) z)

/-- Paper: Complete (IV.2.5.1.1), p. 423. The homotopy on the strict nerve
is the natural tensor associator. Its components are determined by the
double units. Restrict along the anodyne unit so this works even when the
chosen fibrant replacement does not strictly preserve products. -/
@[expose] def IsAssociativityPath {C D : Type} [CommRing C] [CommRing D] (r : PerfReplacement)
    (f : A →+* B) (g : B →+* D) (i : A →+* C) (j : C →+* D)
    (p : perfSpace r A ⟶ (ihom Δ[1]).obj (perfSpace r D)) : Prop :=
  let L := (strictExtension_exists f).choose ⋙ (strictExtension_exists g).choose
  let R := (strictExtension_exists i).choose ⋙ (strictExtension_exists j).choose
  g.comp f = j.comp i ∧
  ∃ (e : L ≅ R) (h : nerve (StrictPerfect A) ⊗ Δ[1] ⟶ nerve (StrictPerfect D)),
    (∀ M n z, ((e.hom.app M).val.f n) (strictUnit g _ n (strictUnit f M n z)) =
      strictUnit j _ n (strictUnit i M n z)) ∧
    SSet.ι₀ ≫ h = nerveMap L ∧ SSet.ι₁ ≫ h = nerveMap R ∧
    (∀ M, h.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 M),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = ComposableArrows.mk₁ (e.hom.app M)) ∧
    r.η.app _ ≫ p = MonoidalClosed.curry ((β_ _ _).hom ≫ h ≫ r.η.app _)

/-- Paper: Complete IV.2.5.1, p. 423. The two endpoints of a simplicial path. -/
def pathEnds (Y : SSet.{1}) : (ihom Δ[1]).obj Y ⟶ Y ⨯ Y :=
  let ev := (β_ _ _).hom ≫ (ihom.ev Δ[1]).app Y
  prod.lift (SSet.ι₀ ≫ ev) (SSet.ι₁ ≫ ev)

/-- Paper: Complete IV.2.5.1, p. 423. Path model for a homotopy equalizer
with fibrant target. -/
@[expose] def comparisonSpace {X Y : SSet.{1}} (s i : X ⟶ Y) : SSet.{1} :=
  pullback (prod.lift s i) (pathEnds Y)

/-- Paper: Complete IV.2.5.1, p. 423. Forget the path, retaining the underlying object. -/
def comparisonSource {X Y : SSet.{1}} (s i : X ⟶ Y) : comparisonSpace s i ⟶ X :=
  pullback.fst (prod.lift s i) (pathEnds Y)

/-- Paper: Complete IV.2.5.1, p. 423. The space of perfect shtukas for either
of the two diagrams of §IV.2.2. -/
@[expose] def perfectEqualizer (r : PerfReplacement) {I : Type} {T : I → Type}
    [∀ i, CommRing (T i)] (d : ModuliDiagram A I T) : SSet.{1} :=
  comparisonSpace (Pi.lift fun i => perfMap r (d.sMap i)) (Pi.lift fun i => perfMap r (d.iMap i))

end Spaces

/-- Paper: Complete IV.2.5.1, p. 423. Projection from the homotopy equalizer. -/
def perfectUnderlying (r : PerfReplacement) {A I : Type} [CommRing A] {T : I → Type}
    [∀ i, CommRing (T i)] (d : ModuliDiagram A I T) :
    perfectEqualizer r d ⟶ perfSpace r A :=
  comparisonSource (Pi.lift fun i => perfMap r (d.sMap i)) (Pi.lift fun i => perfMap r (d.iMap i))

/-- Paper: Complete IV.2.5.1, p. 423. A point in the fibre over a specified
perfect complex, written in the derived category. Higher simplices live in
`perfectEqualizer`. -/
structure PerfectEdges {A I : Type} [CommRing A] {T : I → Type}
    [∀ i, CommRing (T i)] (d : ModuliDiagram A I T)
    (M : DerivedCategory (ModuleCat.{0} A)) where
  perfect : StacksDraft.Perfect.IsPerfect M
  edge (i : I) : (bc (d.sMap i)).obj M ≅ (bc (d.iMap i)).obj M

/-- Paper: Complete IV.2.5.1, p. 423. Homotopy fibre product of two maps
to a Kan complex, using paths between the images. -/
@[expose] def realizationPullback {X Y Z : SSet.{1}} (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{1} :=
  comparisonSpace (prod.fst (X := X) (Y := Y) ≫ f) (prod.snd ≫ g)

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
variable (R : Type) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.5.1, p. 423. Shtukas in perfect complexes over R. -/
@[expose] def perfectShtukas (r : PerfReplacement) : SSet.{1} :=
  perfectEqualizer r (shtukaDiagram G R)

section ComparisonProducts

open MonoidalClosed

private theorem pathEnds_map {Y Z : SSet.{1}} (f : Y ⟶ Z) :
    (ihom Δ[1]).map f ≫ pathEnds Z = pathEnds Y ≫ prod.map f f := by
  simp only [pathEnds, prod.comp_lift, prod.lift_map, Category.assoc, ← SSet.ι₀_comp_assoc,
    ← SSet.ι₁_comp_assoc, BraidedCategory.braiding_naturality_left_assoc, ihom.ev_naturality]

variable {I : Type} {Y : I → SSet.{1}} {W : SSet.{1}}

private theorem pathEnds_pi (s t : W ⟶ ∏ᶜ Y) (p : W ⟶ (ihom Δ[1]).obj (∏ᶜ Y)) :
    prod.lift s t = p ≫ pathEnds _ ↔ ∀ i, prod.lift (s ≫ Pi.π Y i) (t ≫ Pi.π Y i) =
      (p ≫ (ihom Δ[1]).map (Pi.π Y i)) ≫ pathEnds _ := by
  simp only [pathEnds_map, ← prod.lift_map, Category.assoc]
  constructor
  · intro h i
    rw [h, Category.assoc]
  · intro h
    apply prod.hom_ext <;> apply Pi.hom_ext <;> intro i
    · simpa only [Category.assoc, prod.map_fst] using congrArg (· ≫ prod.fst) (h i)
    · simpa only [Category.assoc, prod.map_snd] using congrArg (· ≫ prod.snd) (h i)

private def piPath (p : ∀ i, W ⟶ (ihom Δ[1]).obj (Y i)) :
    W ⟶ (ihom Δ[1]).obj (∏ᶜ Y) :=
  curry (Pi.lift fun i => uncurry (p i))

private theorem piPath_π (p : ∀ i, W ⟶ (ihom Δ[1]).obj (Y i)) (i : I) :
    piPath p ≫ (ihom Δ[1]).map (Pi.π Y i) = p i := by
  rw [piPath, ← curry_natural_right, Pi.lift_comp_π, curry_uncurry]

private theorem piPath_ext {p q : W ⟶ (ihom Δ[1]).obj (∏ᶜ Y)}
    (h : ∀ i, p ≫ (ihom Δ[1]).map (Pi.π Y i) = q ≫ (ihom Δ[1]).map (Pi.π Y i)) : p = q := by
  apply uncurry_injective
  apply Pi.hom_ext
  intro i
  rw [← uncurry_natural_right, ← uncurry_natural_right, h]

-- A map to Δ[0] is unique, so a tuple of comparisons has a common source.
-- Uncurry the paths to form their product, then curry back to get the inverse map.
private def comparisonPiIso (s t : Δ[0] ⟶ ∏ᶜ Y) :
    comparisonSpace s t ≅ ∏ᶜ fun i => comparisonSpace (s ≫ Pi.π Y i) (t ≫ Pi.π Y i) := by
  let a := prod.lift s t
  let b (i : I) := prod.lift (s ≫ Pi.π Y i) (t ≫ Pi.π Y i)
  let C (i : I) := pullback (b i) (pathEnds (Y i))
  let x := pullback.fst a (pathEnds _)
  let p := pullback.snd a (pathEnds _)
  let y := SSet.stdSimplex.isTerminalObj₀.from (∏ᶜ C)
  let q (i : I) := Pi.π C i ≫ pullback.snd (b i) (pathEnds _)
  have hp : prod.lift (x ≫ s) (x ≫ t) = p ≫ pathEnds _ := by
    rw [← prod.comp_lift]
    exact pullback.condition
  have hi (i : I) : x ≫ b i = (p ≫ (ihom Δ[1]).map (Pi.π Y i)) ≫ pathEnds _ := by
    simpa only [b, prod.comp_lift, Category.assoc] using (pathEnds_pi _ _ _).mp hp i
  have hq : y ≫ a = piPath q ≫ pathEnds _ := by
    rw [prod.comp_lift, pathEnds_pi]
    intro i
    rw [piPath_π, Category.assoc, Category.assoc, ← prod.comp_lift]
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext y (Pi.π C i ≫ pullback.fst (b i) (pathEnds _))]
    exact (Category.assoc _ _ _).trans (congrArg (Pi.π C i ≫ ·) pullback.condition) |>.trans
      (Category.assoc _ _ _).symm
  dsimp only [comparisonSpace]
  refine ⟨Pi.lift (f := C) fun i => pullback.lift x _ (hi i), pullback.lift y _ hq, ?_, ?_⟩
  · apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply piPath_ext
      intro i
      simp only [Category.assoc, a, piPath_π, q, Pi.lift_comp_π_assoc,
        pullback.lift_snd, Category.id_comp, p]
  · apply Pi.hom_ext
    intro i
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, C, b, a, Pi.lift_comp_π_assoc, pullback.lift_snd, p,
        pullback.lift_snd_assoc, piPath_π, q, Category.id_comp]

private theorem comparison_fibre {X : SSet.{1}} (pt : Δ[0] ⟶ X) (s t : ∀ i, X ⟶ Y i) :
    Nonempty (pullback pt (comparisonSource (Pi.lift s) (Pi.lift t)) ≅
      ∏ᶜ fun i => comparisonSpace (pt ≫ s i) (pt ≫ t i)) := by
  refine ⟨pullbackRightPullbackFstIso (prod.lift (Pi.lift s) (Pi.lift t)) (pathEnds _) pt ≪≫ ?_⟩
  simpa only [prod.comp_lift, comparisonSpace, Category.assoc, Pi.lift_comp_π] using
    comparisonPiIso (pt ≫ Pi.lift s) (pt ≫ Pi.lift t)

end ComparisonProducts

/-- Paper: Complete IV.2.5.1, p. 423. The fibre over a specified model is the
product of the individual spaces of equivalences, one for every positive level. -/
theorem perfectShtukas_fibre (r : PerfReplacement) (M : StrictPerfect (GlobalDisc F H R)) :
    let x := (r.η.app (nerve (StrictPerfect (GlobalDisc F H R)))).app (Opposite.op ⦋0⦌) (nerveEquiv.symm M)
    let pt : Δ[0] ⟶ perfSpace r (GlobalDisc F H R) := SSet.const x
    let d := shtukaDiagram G R
    Nonempty (pullback pt (perfectUnderlying r d) ≅
      ∏ᶜ fun i => comparisonSpace (pt ≫ perfMap r (d.sMap i)) (pt ≫ perfMap r (d.iMap i))) :=
  by
    intro x pt d
    exact comparison_fibre pt (fun i => perfMap r (d.sMap i)) (fun i => perfMap r (d.iMap i))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Associativity in the
base-change notation of Part III. -/
def baseChangeComp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : bc f ⋙ bc g ≅ bc (g.comp f) :=
  StacksDraft.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso f g

/-- Identify the Part III base-change comparison with the canonical derived comparison. -/
theorem baseChangeComp_def {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    baseChangeComp f g =
      StacksDraft.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso f g := by
  rfl

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Equivalences persist
under a further derived extension of scalars. -/
theorem baseChangeComp_isIso {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (u : A →+* B) (v : B →+* C) {M N : DerivedCategory (ModuleCat.{0} A)}
    (f : M ⟶ N) (h : IsIso ((bc u).map f)) : IsIso ((bc (v.comp u)).map f) := by
  have e := (baseChangeComp u v).hom.naturality f
  have eq : (bc (v.comp u)).map f =
      (baseChangeComp u v).inv.app M ≫ (bc v).map ((bc u).map f) ≫
        (baseChangeComp u v).hom.app N := by
    rw [← Functor.comp_map, e, Iso.inv_hom_id_app_assoc]
  rw [eq]
  infer_instance

section GroundRings
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))

/-- Paper: Complete (IV.2.5.3.2), p. 425. The P at level j+1 as a D-algebra. -/
@[expose] def punctureMap (x : PlaceIndex F H) (j : ℕ) :
    D[x] →+* PuncturedDivisionDisc G x.v x.w (𝓞 F) (j+1) :=
  (toPuncturedDisc G x.v x.w (𝓞 F) (j+1)).comp (LocalDisc.fromBase F H x.w (𝓞 F))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. U at the ground parameter. -/
@[expose] def adicMap (x : PlaceIndex F H) :
    D[x] →+* AdicLocalRing G x.v x.w (𝓞 F) :=
  (algebraMap (LocalDisc F H x.w (𝓞 F)) _).comp (LocalDisc.fromBase F H x.w (𝓞 F))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The two routes from
the local ring to the puncture coincide. -/
theorem adicMap_puncture (x : PlaceIndex F H) (j : ℕ) :
    (adicToPuncturedDisc G (𝓞 F) x.liesOver j).comp (adicMap G x) = punctureMap G x j := by
  unfold adicMap punctureMap
  rw [← RingHom.comp_assoc, adicToPuncturedDisc_comp_algebraMap]

local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Write the two legs over S
using the canonical identification S ≃ S_A. -/
@[expose] def groundLegs {I : Type} {P : I → Type} [∀ i, CommRing (P i)]
    (w : I → PlaceIndex F H) (ρ : ∀ i, D[w i] →+* P i) : ModuliDiagram S I P where
  sMap i := (ρ i).comp (φ[w i].comp (localDiscMap (w i).w))
  iMap i := (ρ i).comp (localDiscMap (w i).w)

section GroundLegComparison

private theorem localFamilyDiscMap_fromBase (w : HeightOneSpectrum (𝓞 H))
    (p : PowerSeries (𝓞 H)) :
    localFamilyDiscMap F H w (𝓞 F) (GlobalDisc.fromBase F H (𝓞 F) p) =
      LocalDisc.fromBase F H w (𝓞 F) (localDiscMap w p) := by
  change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w (𝓞 F))
      (PowerSeries.map Algebra.TensorProduct.includeLeftRingHom p) =
    PowerSeries.map (LocalCoeffRing.fromInt F H w (𝓞 F))
      (PowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) p)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, ← PowerSeries.map_comp]
  congr 2
  ext a : 1
  exact (LocalCoeffRing.fromBaseTensor_tmul F H w (𝓞 F) a 1).trans (by
    rw [map_one, mul_one]
    rfl)

end GroundLegComparison

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The source is precisely
the preceding disc pulled back along f, including the coefficient twist. -/
theorem groundLegs_eq (z : PunctureIndex F H) :
    let x : PlaceIndex F H := ⟨z.v, z.w, z.liesOver⟩
    let d := shtukaDiagram G (𝓞 F)
    let b := GlobalDisc.fromBase F H (𝓞 F)
    (d.sMap z).comp b = (punctureMap G x z.level).comp (φ[x].comp (localDiscMap z.w)) ∧
    (d.iMap z).comp b = (punctureMap G x z.level).comp (localDiscMap z.w) := by
  dsimp only
  have hφ (p : PowerSeries (𝓞 H)) :=
    RingHom.congr_fun (familyLocalFrobenius_fromBase G
      (canonicalLocalGround g z.liesOver) (𝓞 F)) (localDiscMap z.w p)
  simp only [RingHom.comp_apply] at hφ
  constructor
  · rw [shtukaDiagram_sMap_eq_legMap]
    ext p : 1
    simp only [legMap, punctureMap, pow_one, RingHom.comp_apply, localFamilyDiscMap_fromBase, hφ]
  · ext p : 1
    exact congrArg (toPuncturedDisc G z.v z.w (𝓞 F) (z.level + 1))
      (localFamilyDiscMap_fromBase (F := F) z.w p)

end GroundRings

open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete (IV.2.5.3.1), p. 425. Cohomology in a signed degree. -/
@[expose] def coh {A : Type} [CommRing A] (K : DerivedCategory (ModuleCat.{0} A))
    (a : ℤ) : ModuleCat.{0} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).obj K

/-- Paper: Complete (IV.2.5.3.5), p. 426. The natural semilinear map on
cohomology induced by a map out of derived extension of scalars. -/
def cohomologyUnit {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) : coh K a →ₛₗ[f] coh J a :=
  let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  (ModuleCat.semilinearMapAddEquiv f (coh K a) (coh J a)).symm
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map (adj.homEquiv K J m) ≫
      ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J)

/-- The cohomology unit is induced by the adjoint morphism and exact restriction of scalars. -/
theorem cohomologyUnit_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) :
    cohomologyUnit f (K := K) m a =
    let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
    (ModuleCat.semilinearMapAddEquiv f (coh K a) (coh J a)).symm
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map (adj.homEquiv K J m) ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J) := by rfl

section Intersection
variable (x : PlaceIndex F H)

local notation "V" => x.w.adicCompletionIntegers H
local notation "D" => PowerSeries V
local notation "t₁" => G.localDivisionFactor x.v x.w 1
local notation "πw" => LocalGround.intMap (canonicalLocalGround g x.liesOver) (canonicalLocalUniformizer x.v)

/-- Paper: Complete (IV.2.5.1.1), p. 423. Constant term and regular sequence
at the integral intersection. -/
theorem intersection_regular :
    Ideal.span {PowerSeries.constantCoeff t₁} = Ideal.span {πw} ∧
    IsSMulRegular D (PowerSeries.X : D) ∧
    IsSMulRegular (D ⧸ Ideal.span {(PowerSeries.X : D)}) t₁ ∧
    Ideal.span {(PowerSeries.X : D), t₁} ≠ ⊤ := by
  let s := canonicalLocalGround g x.liesOver
  have hu := canonicalLocalUniformizer_irreducible x.v
  have hspan := G.localDivisionFactor_one_constantCoeff_span s _ hu
  have hconstant : Irreducible (PowerSeries.constantCoeff t₁) :=
    (Ideal.span_singleton_eq_span_singleton.mp hspan).irreducible_iff.mpr
      (localUniformizer_irreducible s _ hu)
  refine ⟨hspan, fun _ _ h => mul_left_cancel₀ PowerSeries.X_ne_zero h, ?_, ?_⟩
  · apply (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.span {(PowerSeries.X : D)}) t₁).2
    intro a ha
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, smul_eq_mul, map_mul] at ha
    exact Ideal.mem_span_singleton.mpr
      (PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp ha).resolve_left hconstant.ne_zero))
  · intro h
    have hmap := congrArg (Ideal.map (PowerSeries.constantCoeff (R := V))) h
    apply hconstant.not_isUnit
    apply Ideal.span_singleton_eq_top.mp
    simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, PowerSeries.constantCoeff_X,
      Ideal.span_insert_zero, Ideal.map_top] using hmap

/-- Paper: Complete (IV.2.5.1.1), p. 423. Derived intersection of the two
quotients, valid without Tor independence in families. Restrict the division
complex to D before deriving tensor with the origin quotient. -/
@[expose] def derivedIntersection {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (h : A →+* B) (t : A →+* C) (division : DerivedCategory (ModuleCat.{0} C)) :
    DerivedCategory (ModuleCat.{0} B) :=
  (bc h).obj ((ModuleCat.restrictScalars t).mapDerivedCategory.obj division)

section RegularQuotient

private theorem koszulRegular_single {A : Type} [CommRing A] (a : A) (ha : IsSMulRegular A a) :
    Koszul.IsKoszulRegular (fun _ : Fin 1 => a) := by
  apply (Koszul.isKoszulRegularOn_self_iff _).mp
  apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := A)).1
  simpa only [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    using ha

private def derivedRegularQuotient {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (t : A)
    (J : Ideal B) (hJ : (Ideal.span {t}).map h = J) (ht : IsSMulRegular A t)
    (hht : IsSMulRegular B (h t)) (K : DerivedCategory (ModuleCat.{0} A)) :
    derivedIntersection h (Ideal.Quotient.mk (Ideal.span {t}))
      ((bc (Ideal.Quotient.mk (Ideal.span {t}))).obj K) ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk J)).mapDerivedCategory.obj
        ((bc ((Ideal.Quotient.mk J).comp h)).obj K) := by
  subst J
  letI : Algebra A B := h.toAlgebra
  let I := Ideal.span {t}
  let C := A ⧸ I
  let E := B ⧸ I.map (algebraMap A B)
  letI : Algebra C E := Ideal.Quotient.algebraQuotientMapQuotient (p := I)
  letI : IsScalarTower A C E := Ideal.Quotient.tower_quotient_map_quotient (p := I)
  let q : A →+* C := Ideal.Quotient.mk I
  let k : C →+* E := algebraMap C E
  let ρ : B →+* E := Ideal.Quotient.mk (I.map h)
  have sq : k.comp q = ρ.comp h :=
    (IsScalarTower.algebraMap_eq A C E).symm.trans (IsScalarTower.algebraMap_eq A B E)
  letI : Algebra.IsPushout A C B E := Algebra.isPushout_quotient A B I
  have hTor : RingTheory.TorIndependence.TorIndependent A C B :=
    Koszul.torIndependent_of_isKoszulRegular_map Ideal.Quotient.mk_surjective
      (fun _ : Fin 1 => t) (koszulRegular_single t ht)
      (by rw [show algebraMap A C = q from rfl, Ideal.mk_ker, Set.range_const])
      (koszulRegular_single (h t) hht)
  let Lh := derivedExtensionScalarsGeneral.{0, 0, 0} h
  let Lk := derivedExtensionScalarsGeneral.{0, 0, 0} k
  let αh : DerivedCategory.Q ⋙ Lh.functor ⟶
      (ModuleCat.extendScalars h).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    Lh.comparison
  let αk : DerivedCategory.Q ⋙ Lk.functor ⟶
      (ModuleCat.extendScalars k).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    Lk.comparison
  have hLh : Lh.functor.IsLeftDerivedFunctor αh
      (HomologicalComplex.quasiIso (ModuleCat A) (ComplexShape.up ℤ)) := Lh.isLeftDerived
  have hLk : Lk.functor.IsLeftDerivedFunctor αk
      (HomologicalComplex.quasiIso (ModuleCat C) (ComplexShape.up ℤ)) := Lk.isLeftDerived
  let cmp := (RingTheory.TorIndependence.derivedBaseChangeComparison.{0, 0, 0, 0, 0, 1, 1, 1, 1}
    q h k ρ sq Lh.functor Lk.functor αh αk).2.val
  have hi : IsIso cmp :=
    RingTheory.TorIndependence.derivedBaseChangeComparison_isIso_of_torIndependent.{0, 0, 0, 0,
      0, 1, 1, 1, 1} hTor Lh.functor Lk.functor αh αk
  exact (asIso cmp).app ((bc q).obj K) ≪≫
    (ModuleCat.restrictScalars ρ).mapDerivedCategory.mapIso
      ((baseChangeComp q k).app K ≪≫ eqToIso (congrArg (fun f => (bc f).obj K) sq))

end RegularQuotient

/-- Paper: Complete (IV.2.5.1.1), p. 423. Top row K and its division reduction,
bottom row the origin extended to V and V/ϖ. The two paths are restrictions
of the same derived tensor product. -/
theorem integralIntersection (M : DerivedCategory (ModuleCat.{0} S))
    (hM : StacksDraft.Perfect.IsPerfect M) :
    let M₀ := (bc (PowerSeries.constantCoeff (R := 𝓞 H))).obj M
    let K := (bc (localDiscMap x.w)).obj M
    let q := Ideal.Quotient.mk (Ideal.span {t₁})
    let o := PowerSeries.constantCoeff (R := V)
    let ρ := Ideal.Quotient.mk (Ideal.span {πw})
    let i := algebraMap (𝓞 H) V
    Nonempty ((bc o).obj K ≅ (bc i).obj M₀) ∧
      Nonempty (derivedIntersection o q ((bc q).obj K) ≅
        (ModuleCat.restrictScalars ρ).mapDerivedCategory.obj ((bc (ρ.comp i)).obj M₀)) := by
  dsimp only
  let o := PowerSeries.constantCoeff (R := V)
  let os := PowerSeries.constantCoeff (R := 𝓞 H)
  let i := algebraMap (𝓞 H) V
  let k := localDiscMap x.w
  let J := Ideal.span {πw}
  let ρ := Ideal.Quotient.mk J
  let K := (bc k).obj M
  have comm : o.comp k = i.comp os := by
    ext a : 1
    simpa only [o, k, i, os, localDiscMap, RingHom.comp_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using PowerSeries.coeff_map i 0 a
  let e : (bc o).obj K ≅ (bc i).obj ((bc os).obj M) :=
    (baseChangeComp k o).app M ≪≫
      eqToIso (congrArg (fun f => (bc f).obj M) comm) ≪≫ ((baseChangeComp os i).app M).symm
  have hJ : (Ideal.span {t₁}).map o = J := by
    simpa only [Ideal.map_span, Set.image_singleton] using (intersection_regular G x).1
  have hπ := localUniformizer_irreducible (canonicalLocalGround g x.liesOver)
    (canonicalLocalUniformizer x.v) (canonicalLocalUniformizer_irreducible x.v)
  have ho : o t₁ ≠ 0 :=
    ((Ideal.span_singleton_eq_span_singleton.mp (intersection_regular G x).1).irreducible_iff.mpr
      hπ).ne_zero
  have ht : t₁ ≠ 0 := fun h => ho (h ▸ map_zero o)
  refine ⟨⟨e⟩, ⟨derivedRegularQuotient o t₁ J hJ
    (fun _ _ h => mul_left_cancel₀ ht h) (fun _ _ h => mul_left_cancel₀ ho h) K ≪≫ ?_⟩⟩
  exact (ModuleCat.restrictScalars ρ).mapDerivedCategory.mapIso
    (((baseChangeComp o ρ).app K).symm ≪≫ (bc ρ).mapIso e ≪≫
      (baseChangeComp i ρ).app ((bc os).obj M))

section FamilyTensor

open CochainComplex.DerivedTensor

private def restrictedRing {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    DerivedCategory (ModuleCat.{0} A) :=
  (DerivedCategory.singleFunctor (ModuleCat A) 0).obj
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B))

private theorem restrict_derivedBaseChange_tensor {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (M : DerivedCategory (ModuleCat.{0} A)) :
    Nonempty ((ModuleCat.restrictScalars f).mapDerivedCategory.obj ((bc f).obj M) ≅
      ((canonicalDerivedTensorProductFunctor A).obj (restrictedRing f)).obj M) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{0, 0} M
  let T := canonicalDerivedTensorProductFunctor A
  let U := ModuleCat.restrictScalars f
  let N := U.obj (ModuleCat.of B B)
  let ext := derivedExtensionScalarsGeneral.{0, 0, 0} f
  let F := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  have hc : IsIso (ext.comparison.app P) := ext.comparison_isIso_of_kFlat P hP
  have cm : ext.functor.obj (DerivedCategory.Q.obj P) ≅ DerivedCategory.Q.obj (F.obj P) :=
    @asIso _ _ _ _ (ext.comparison.app P) hc
  have et : ModuleCat.extendScalars f ⋙ U ≅ (curriedTensor (ModuleCat A)).obj N :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  let termwise := ((curriedTensor (ModuleCat A)).obj N).mapHomologicalComplex (ComplexShape.up ℤ)
  have eF : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj (F.obj P) ≅ termwise.obj P :=
    (Functor.mapHomologicalComplexCompIso et (ComplexShape.up ℤ)).app P
  let S₀ := (CochainComplex.singleFunctor (ModuleCat A) 0).obj N
  obtain ⟨L, l, hL, _, hl, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0, 0} S₀
  have hlq : IsIso (DerivedCategory.Q.map l) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat A) l).2 hl
  have hlp : IsIso (DerivedCategory.Q.map ((TleftCochain P).map l)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat A) _).2
      (quasiIso_tleftCochain_map_of_kFlat P hP l hl)
  let d := (T.obj (DerivedCategory.Q.obj P)).mapIso
      (@asIso _ _ _ _ (DerivedCategory.Q.map l) hlq).symm ≪≫
    (canonicalDerivedTensorProduct A).comparison P L hP hL ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map ((TleftCochain P).map l)) hlp
  let b := HomologicalComplex.mapBifunctorSingleRightIso (curriedTensor (ModuleCat A)) P N ≪≫
    (NatIso.mapHomologicalComplex ((BraidedCategory.curriedBraidingNatIso (ModuleCat A)).app N).symm
      (ComplexShape.up ℤ)).app P
  exact ⟨((bc f) ⋙ U.mapDerivedCategory).mapIso e.symm ≪≫ U.mapDerivedCategory.mapIso cm ≪≫
    U.mapDerivedCategoryFactors.app (F.obj P) ≪≫ DerivedCategory.Q.mapIso (eF ≪≫ b.symm) ≪≫
    d.symm ≪≫ (T.obj (DerivedCategory.Q.obj P)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat A) 0).app N).symm ≪≫
    derivedTensorProductCommIso (DerivedCategory.Q.obj P) (restrictedRing f) ≪≫
    (T.obj (restrictedRing f)).mapIso e⟩

end FamilyTensor

/-- Paper: Complete IV.2.5.1, p. 423. In a family the two paths induce
the same corner even if the two quotients have higher Tor over D. Compare
after restriction along the two quotient maps, retaining all derived terms. -/
theorem familyIntersection {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (h : A →+* B) (t : A →+* C) (K : DerivedCategory (ModuleCat.{0} A))
    (V₀ : DerivedCategory (ModuleCat.{0} B)) (T : DerivedCategory (ModuleCat.{0} C))
    (origin : (bc h).obj K ≅ V₀) (division : (bc t).obj K ≅ T) :
    Nonempty ((ModuleCat.restrictScalars h).mapDerivedCategory.obj (derivedIntersection h t T) ≅
      (ModuleCat.restrictScalars t).mapDerivedCategory.obj (derivedIntersection t h V₀)) := by
  open CochainComplex.DerivedTensor in
  let tensor := canonicalDerivedTensorProductFunctor A
  let Uh := (ModuleCat.restrictScalars h).mapDerivedCategory
  let Ut := (ModuleCat.restrictScalars t).mapDerivedCategory
  let B₀ := restrictedRing h
  let C₀ := restrictedRing t
  obtain ⟨eB⟩ := restrict_derivedBaseChange_tensor h K
  obtain ⟨eC⟩ := restrict_derivedBaseChange_tensor t K
  obtain ⟨eL⟩ := restrict_derivedBaseChange_tensor h (Ut.obj T)
  obtain ⟨eR⟩ := restrict_derivedBaseChange_tensor t (Uh.obj V₀)
  let left := eL ≪≫ (tensor.obj B₀).mapIso (Ut.mapIso division.symm ≪≫ eC)
  let right := eR ≪≫ (tensor.obj C₀).mapIso (Uh.mapIso origin.symm ≪≫ eB)
  let a := (CochainComplex.DerivedTensor.derivedTensorProduct_associator A).choose
  exact ⟨left ≪≫ (a B₀ C₀ K).symm ≪≫
    (tensor.mapIso (CochainComplex.DerivedTensor.derivedTensorProductCommIso B₀ C₀)).app K ≪≫
    a C₀ B₀ K ≪≫ right.symm⟩

end Intersection

section StrictAssociativity

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

private def strictForget (A : Type) [CommRing A] :
    StrictPerfect A ⥤ CochainComplex (ModuleCat.{0} A) ℤ where
  obj M := M.K
  map a := a.val
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "E(" f ")" => Exists.choose (strictExtension_exists f)
local notation "T(" f ")" =>
  CategoryTheory.Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)

private def strictModelIso (f : A →+* B) :
    E(f) ⋙ strictForget B ≅ strictForget A ⋙ T(f) :=
  NatIso.ofComponents (strictExtension_exists f).choose_spec.choose
    (fun {X Y} a => (strictExtension_exists f).choose_spec.choose_spec X Y a)

-- Use extension along k as the common source for both factorizations. The two
-- chosen model isomorphisms transport the tensor associator to the strict models.
private def strictIterated (f : A →+* B) (g : B →+* D) (k : A →+* D) (h : g.comp f = k) :
    strictForget A ⋙ T(k) ≅ (E(f) ⋙ E(g)) ⋙ strictForget D := by
  subst k
  let u := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
    (ComplexShape.up ℤ)).symm
  exact Functor.isoWhiskerLeft (strictForget A) u ≪≫
    Functor.isoWhiskerRight (strictModelIso f).symm T(g) ≪≫
    Functor.isoWhiskerLeft E(f) (strictModelIso g).symm

private def tensorUnit (f : A →+* B) (M : ModuleCat.{0} A) (z : M) :
    (ModuleCat.extendScalars f).obj M :=
  ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M) z

private theorem tensorUnit_map (f : A →+* B) {M N : ModuleCat.{0} A} (a : M ⟶ N) (z : M) :
    (ModuleCat.extendScalars f).map a (tensorUnit f M z) = tensorUnit f N (a z) :=
  ModuleCat.ExtendScalars.map_tmul f a 1 z

private theorem tensorUnit_comp (f : A →+* B) (g : B →+* D) (M : ModuleCat.{0} A) (z : M) :
    (ModuleCat.extendScalarsComp f g).hom.app M (tensorUnit (g.comp f) M z) =
      tensorUnit g _ (tensorUnit f M z) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul f g M z

private theorem strictIterated_unit (f : A →+* B) (g : B →+* D) (k : A →+* D)
    (h : g.comp f = k) (M : StrictPerfect A) (n : ℤ) (z : M.K.X n) :
    ((strictIterated f g k h).hom.app M).f n (tensorUnit k (M.K.X n) z) =
      strictUnit g _ n (strictUnit f M n z) := by
  subst k
  let a := ((strictExtension_exists f).choose_spec.choose M).inv.f n
  let b := ((strictExtension_exists g).choose_spec.choose (E(f).obj M)).inv.f n
  exact congrArg (fun w => b ((ModuleCat.extendScalars g).map a w))
    (tensorUnit_comp f g (M.K.X n) z) |>.trans
      (congrArg (fun w => b w) (tensorUnit_map g a (tensorUnit f (M.K.X n) z)))

private def strictIso {X Y : StrictPerfect D} (e : X.K ≅ Y.K) : X ≅ Y where
  hom := ⟨e.hom, quasiIso_of_isIso _⟩
  inv := ⟨e.inv, quasiIso_of_isIso _⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

private def liftStrictIso {L N : StrictPerfect A ⥤ StrictPerfect D}
    (e : L ⋙ strictForget D ≅ N ⋙ strictForget D) : L ≅ N :=
  NatIso.ofComponents (fun M => strictIso (e.app M))
    (fun a => Subtype.ext (e.hom.naturality a))

private theorem strictAssoc (f : A →+* B) (g : B →+* D) (i : A →+* C) (j : C →+* D)
    (h : g.comp f = j.comp i) :
    ∃ e : E(f) ⋙ E(g) ≅ E(i) ⋙ E(j), ∀ M n z,
      ((e.hom.app M).val.f n) (strictUnit g _ n (strictUnit f M n z)) =
        strictUnit j _ n (strictUnit i M n z) := by
  let l := strictIterated f g (j.comp i) h
  let u := strictIterated i j (j.comp i) rfl
  refine ⟨liftStrictIso (l.symm ≪≫ u), ?_⟩
  intro M n z
  rw [← strictIterated_unit f g _ h, ← strictIterated_unit i j _ rfl]
  have w : (l.hom.app M) ≫ (l.symm ≪≫ u).hom.app M = u.hom.app M :=
    Iso.hom_inv_id_app_assoc _ _ _
  exact congrArg (fun a => (a.f n) (tensorUnit (j.comp i) (M.K.X n) z)) w

end StrictAssociativity

section NervePath

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {L N : C ⥤ D}

private def pathVertex (e : L ≅ N) (i : Fin 2) : Σ U : C ⥤ D, L ≅ U :=
  if i = 0 then ⟨L, Iso.refl _⟩ else ⟨N, e⟩

-- At each vertex the interval coordinate selects L or N. Transport the arrows of
-- L along these vertex isomorphisms. This construction commutes with reindexing.
private def pathSimplex (e : L ≅ N) {n : ℕ} (x : ComposableArrows C n)
    (v : Fin (n+1) → Fin 2) : ComposableArrows D n where
  obj i := (pathVertex e (v i)).1.obj (x.obj i)
  map {i j} f := (pathVertex e (v i)).2.inv.app _ ≫ L.map (x.map f) ≫
    (pathVertex e (v j)).2.hom.app _
  map_id i := by simp only [x.map_id, L.map_id, Category.id_comp, Iso.inv_hom_id_app]
  map_comp f g := by simp only [x.map_comp, L.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

private def nervePath (e : L ≅ N) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun x => pathSimplex e x.1 (SSet.stdSimplex.objEquiv x.2).toOrderHom
  naturality _ _ _ := rfl

private theorem nervePath_end (e : L ≅ N) (i : Fin 2) {n : ℕ} (x : ComposableArrows C n) :
    pathSimplex e x (fun _ => i) = x ⋙ (pathVertex e i).1 := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  exact (congrArg ((pathVertex e i).2.inv.app (x.obj a) ≫ ·)
    ((pathVertex e i).2.hom.naturality (x.map f))).trans
      ((Iso.inv_hom_id_app_assoc _ _ _).trans
        ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·)
          (Category.comp_id ((pathVertex e i).1.map (x.map f))).symm)))

private theorem nervePath_zero (e : L ≅ N) : SSet.ι₀ ≫ nervePath e = nerveMap L := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact nervePath_end e 0 x

private theorem nervePath_one (e : L ≅ N) : SSet.ι₁ ≫ nervePath e = nerveMap N := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact nervePath_end e 1 x

private theorem nervePath_edge (e : L ≅ N) (M : C) :
    (nervePath e).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 M),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = ComposableArrows.mk₁ (e.hom.app M) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact congrArg (fun f => 𝟙 (L.obj M) ≫ f ≫ e.hom.app M) (L.map_id M) |>.trans
    (congrArg (𝟙 _ ≫ ·) ((Category.id_comp _).trans (Category.comp_id (e.hom.app M)).symm))

end NervePath

section ExtendPaths

open MonoidalClosed HomotopicalAlgebra SSet.modelCategoryQuillen

-- Model the boundary of Δ[1] by the discrete pair of endpoints. Restriction along
-- its inclusion is a fibration for a Kan target, so we can lift relative to both ends.
private def endsSet : SSet.{1} := (CategoryTheory.Functor.const _).obj (ULift.{1} Bool)

private def endsInclusion : endsSet ⟶ Δ[1] where
  app _ := ↾fun i => SSet.stdSimplex.objMk
    (OrderHom.const _ (if (ULift.down i) then 1 else 0))
  naturality _ _ _ := rfl

private theorem endsMono : Mono endsInclusion := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  rintro ⟨i⟩ ⟨j⟩ h
  have eq := congrArg (fun a => (SSet.stdSimplex.objEquiv a).toOrderHom 0) h
  cases i <;> cases j
  · rfl
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) eq)
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) eq)
  · rfl

variable {W X Y : SSet.{1}}

private def twoMaps (s t : X ⟶ Y) : endsSet ⊗ X ⟶ Y where
  app n := ↾fun x => (if (ULift.down x.1) then t else s).app n x.2
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((if (ULift.down x.1) then t else s).naturality f) x.2

private theorem ends_eq (p : X ⟶ (ihom Δ[1]).obj Y) :
    p ≫ pathEnds Y = prod.lift (SSet.ι₀ ≫ (β_ _ _).hom ≫ uncurry p)
      (SSet.ι₁ ≫ (β_ _ _).hom ≫ uncurry p) := by
  simp only [pathEnds, prod.comp_lift, ← SSet.ι₀_comp_assoc, ← SSet.ι₁_comp_assoc,
    BraidedCategory.braiding_naturality_left_assoc, uncurry_eq]

private theorem ends_of_pre (p : X ⟶ (ihom Δ[1]).obj Y) (s t : X ⟶ Y)
    (h : p ≫ (pre endsInclusion).app Y = curry (twoMaps s t)) :
    p ≫ pathEnds Y = prod.lift s t := by
  have e := congrArg uncurry h
  rw [uncurry_pre_app, uncurry_curry] at e
  rw [ends_eq]
  congr 1
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : endsSet ⊗ X ⟶ Y => f.app n (ULift.up false, x)) e
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : endsSet ⊗ X ⟶ Y => f.app n (ULift.up true, x)) e

private theorem extendPath [SSet.KanComplex Y] (u : W ⟶ X) (hu : SSet.anodyneExtensions u)
    (s t : X ⟶ Y) (h : W ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = u ≫ s) (h₁ : SSet.ι₁ ≫ h = u ≫ t) :
    ∃ p : X ⟶ (ihom Δ[1]).obj Y, p ≫ pathEnds Y = prod.lift s t ∧
      u ≫ p = curry ((β_ _ _).hom ≫ h) := by
  have := endsMono
  let v := (pre endsInclusion).app Y
  have hv : HasLiftingProperty u v := hu v (mem_fibrations v)
  have sq : CommSq (curry ((β_ _ _).hom ≫ h)) u v (curry (twoMaps s t)) := by
    constructor
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨i⟩, x⟩
    cases i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  exact ⟨sq.lift, ends_of_pre _ _ _ sq.fac_right, sq.fac_left⟩

end ExtendPaths

section AssociativityPaths

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

private theorem perfMap_pair (r : PerfReplacement) (f : A →+* B) (g : B →+* D) :
    nerveMap ((strictExtension_exists f).choose ⋙ (strictExtension_exists g).choose) ≫
      r.η.app (nerve (StrictPerfect D)) =
    r.η.app (nerve (StrictPerfect A)) ≫ perfMap r f ≫ perfMap r g := by
  let a := nerveMap (strictExtension_exists f).choose
  let b := nerveMap (strictExtension_exists g).choose
  exact (r.η.naturality (a ≫ b)).trans (congrArg (r.η.app _ ≫ ·) (r.R.map_comp a b))

private theorem associativityPath_exists (r : PerfReplacement) (f : A →+* B) (g : B →+* D)
    (i : A →+* C) (j : C →+* D) (h : g.comp f = j.comp i) :
    ∃ p : perfSpace r A ⟶ (ihom Δ[1]).obj (perfSpace r D),
      p ≫ pathEnds _ = prod.lift (perfMap r f ≫ perfMap r g) (perfMap r i ≫ perfMap r j) ∧
      IsAssociativityPath r f g i j p := by
  obtain ⟨e, he⟩ := strictAssoc f g i j h
  have : SSet.KanComplex (perfSpace r D) := r.kan _
  obtain ⟨p, hp, hu⟩ := extendPath _ (r.anodyne (nerve (StrictPerfect A)))
    (perfMap r f ≫ perfMap r g) (perfMap r i ≫ perfMap r j)
    (nervePath e ≫ r.η.app (nerve (StrictPerfect D)))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r.η.app _) (nervePath_zero e)).trans (perfMap_pair r f g)))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r.η.app _) (nervePath_one e)).trans (perfMap_pair r i j)))
  exact ⟨p, hp, h, e, nervePath e, he, nervePath_zero e, nervePath_one e, nervePath_edge e, hu⟩

end AssociativityPaths

section PairPaths

open MonoidalClosed

variable {X Y Z : SSet.{1}}

private def pairPath (p : X ⟶ (ihom Δ[1]).obj Y) (q : X ⟶ (ihom Δ[1]).obj Z) :
    X ⟶ (ihom Δ[1]).obj (Y ⨯ Z) :=
  curry (prod.lift (uncurry p) (uncurry q))

private theorem pairPath_fst (p : X ⟶ (ihom Δ[1]).obj Y) (q : X ⟶ (ihom Δ[1]).obj Z) :
    pairPath p q ≫ (ihom Δ[1]).map prod.fst = p := by
  rw [pairPath, ← curry_natural_right, prod.lift_fst, curry_uncurry]

private theorem pairPath_snd (p : X ⟶ (ihom Δ[1]).obj Y) (q : X ⟶ (ihom Δ[1]).obj Z) :
    pairPath p q ≫ (ihom Δ[1]).map prod.snd = q := by
  rw [pairPath, ← curry_natural_right, prod.lift_snd, curry_uncurry]

private theorem pairPath_ends (s t : X ⟶ Y ⨯ Z) (p : X ⟶ (ihom Δ[1]).obj Y)
    (q : X ⟶ (ihom Δ[1]).obj Z)
    (hp : prod.lift (s ≫ prod.fst) (t ≫ prod.fst) = p ≫ pathEnds _)
    (hq : prod.lift (s ≫ prod.snd) (t ≫ prod.snd) = q ≫ pathEnds _) :
    prod.lift s t = pairPath p q ≫ pathEnds _ := by
  have f : prod.lift s t ≫ prod.map prod.fst prod.fst =
      (pairPath p q ≫ pathEnds _) ≫ prod.map prod.fst prod.fst := by
    rw [prod.lift_map, Category.assoc, ← pathEnds_map, ← Category.assoc, pairPath_fst, hp]
  have g : prod.lift s t ≫ prod.map prod.snd prod.snd =
      (pairPath p q ≫ pathEnds _) ≫ prod.map prod.snd prod.snd := by
    rw [prod.lift_map, Category.assoc, ← pathEnds_map, ← Category.assoc, pairPath_snd, hq]
  apply prod.hom_ext <;> apply prod.hom_ext
  · simpa only [Category.assoc, prod.map_fst] using congrArg (· ≫ prod.fst) f
  · simpa only [Category.assoc, prod.map_fst] using congrArg (· ≫ prod.fst) g
  · simpa only [Category.assoc, prod.map_snd] using congrArg (· ≫ prod.snd) f
  · simpa only [Category.assoc, prod.map_snd] using congrArg (· ≫ prod.snd) g

private theorem constantPath_ends (Y : SSet.{1}) :
    curry (CartesianMonoidalCategory.snd Δ[1] Y) ≫ pathEnds Y = prod.lift (𝟙 _) (𝟙 _) := by
  rw [ends_eq, uncurry_curry, CartesianMonoidalCategory.braiding_hom_snd,
    SSet.ι₀_fst, SSet.ι₁_fst]

end PairPaths

section SpecializePaths

-- The division component is prescribed by the local reduction itself. Pair its
-- constant path with the given paths on the origin reductions, then lift to the pullback.
private theorem specializeWithPaths {I : Type} {Y : I → SSet.{1}} {X L O D : SSet.{1}}
    (l : L ⟶ (∏ᶜ Y) ⨯ D) (u : O ⟶ ∏ᶜ Y) (k : X ⟶ L) (o : X ⟶ O)
    (p : ∀ i, X ⟶ (ihom Δ[1]).obj (Y i))
    (hp : ∀ i, p i ≫ pathEnds _ =
      prod.lift (k ≫ l ≫ prod.fst ≫ Pi.π Y i) (o ≫ u ≫ Pi.π Y i)) :
    let b := prod.map u (𝟙 D)
    let a := prod.lift (prod.fst ≫ l) (prod.snd ≫ b)
    ∃ e : X ⟶ realizationPullback l b,
      e ≫ comparisonSource (prod.fst ≫ l) (prod.snd ≫ b) =
        prod.lift k (prod.lift o (k ≫ l ≫ prod.snd)) ∧
      e ≫ pullback.snd a (pathEnds _) ≫ (ihom Δ[1]).map prod.snd =
        k ≫ l ≫ prod.snd ≫ MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] D) ∧
      ∀ i, e ≫ pullback.snd a (pathEnds _) ≫ (ihom Δ[1]).map (prod.fst ≫ Pi.π Y i) = p i := by
  intro b a
  let v := prod.lift k (prod.lift o (k ≫ l ≫ prod.snd))
  let q := k ≫ l ≫ prod.snd ≫ MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] D)
  have h : v ≫ a = pairPath (piPath p) q ≫ pathEnds _ := by
    rw [prod.comp_lift]
    apply pairPath_ends
    · rw [pathEnds_pi]
      intro i
      rw [piPath_π, hp]
      simp only [v, b, Category.assoc, prod.map_fst_assoc, prod.lift_fst_assoc,
        prod.lift_snd_assoc]
    · simp only [v, b, q, Category.assoc, prod.map_snd, prod.lift_fst_assoc,
        prod.lift_snd_assoc, prod.lift_snd, constantPath_ends, prod.comp_lift, Category.comp_id]
  refine ⟨pullback.lift v _ h, pullback.lift_fst _ _ _, ?_, ?_⟩
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pairPath_snd _ _)
  · intro i
    exact (pullback.lift_snd_assoc _ _ _ _).trans (by
      rw [Functor.map_comp, ← Category.assoc, pairPath_fst, piPath_π])

end SpecializePaths

section Diagrams
variable (r : PerfReplacement)
local notation "B₀" => (𝓞 H) ⊗[𝓞 F] R
local notation "Dₓ" x:max => LocalDisc F H (PlaceIndex.w x) R
local notation "Vₓ" x:max => LocalCoeffRing F H (PlaceIndex.w x) R

/-- Paper: Complete IV.2.5.1, p. 423. The first division fibre ring in a family. -/
@[expose] def divisionQuotientMap (x : PlaceIndex F H) :
    Dₓ x →+* (Dₓ x ⧸ Ideal.span {familyDivisionFactor G x.v x.w R 1}) :=
  Ideal.Quotient.mk _

local notation "Origins" => perfSpace r B₀
local notation "Locals" => (∏ᶜ fun x : PlaceIndex F H => perfSpace r (Dₓ x))
local notation "Divisions" => (∏ᶜ fun x : PlaceIndex F H => perfSpace r (LocalDisc F H x.w R ⧸ Ideal.span {familyDivisionFactor G x.v x.w R 1}))
local notation "Reductions" => (∏ᶜ fun x : PlaceIndex F H => perfSpace r (Vₓ x))

/-- Paper: Complete IV.2.5.1, p. 423. Local reductions to the two quotients. -/
def localReductions : Locals ⟶ Reductions ⨯ Divisions :=
  prod.lift (Pi.lift fun x : PlaceIndex F H => Pi.π _ x ≫ perfMap r
    ((PowerSeries.constantCoeff (R := Vₓ x)).comp (LocalDisc.ringEquiv F H x.w R).toRingHom))
    (Pi.lift fun x : PlaceIndex F H => Pi.π _ x ≫ perfMap r (divisionQuotientMap G R x))

/-- Paper: Complete IV.2.5.1, p. 423. Origin and independently specified division
complexes before identifying them with the local reductions. -/
def prescribedReductions : Origins ⨯ Divisions ⟶ Reductions ⨯ Divisions :=
  prod.map (Pi.lift fun x : PlaceIndex F H => perfMap r (LocalCoeffRing.fromBaseTensor F H x.w R)) (𝟙 _)

/-- Paper: Complete IV.2.5.1, p. 423. The diagram space 𝒟(R). The intersection
identification is induced by the two paths out of the same local complex via
`derivedIntersection`. There is no independent automorphism at the corner. -/
@[expose] def comparisonDiagrams : SSet.{1} :=
  realizationPullback (localReductions G R r) (prescribedReductions G R r)

/-- Paper: Complete IV.2.5.1, p. 423. Canonical integral specialization data
over the entire space Perf(S_R). The projections fix the underlying
complexes and the paths are the identity and the canonical associator. -/
structure IntegralSpecialization where
  specialize : perfSpace r (GlobalDisc F H R) ⟶ comparisonDiagrams G R r
  components :
    let l := localReductions G R r
    let b := prescribedReductions G R r
    let k := Pi.lift fun x : PlaceIndex F H => perfMap r (localFamilyDiscMap F H x.w R)
    let o := perfMap r ((PowerSeries.constantCoeff (R := B₀)).comp
      (GlobalDisc.ringEquiv F H R).toRingHom)
    specialize ≫ comparisonSource (prod.fst ≫ l) (prod.snd ≫ b) =
      prod.lift k (prod.lift o (k ≫ l ≫ prod.snd))
  divisionPath_const :
    let l := localReductions G R r
    let b := prescribedReductions G R r
    let k := Pi.lift fun x : PlaceIndex F H => perfMap r (localFamilyDiscMap F H x.w R)
    specialize ≫ pullback.snd (prod.lift (prod.fst ≫ l) (prod.snd ≫ b))
        (pathEnds (Reductions ⨯ Divisions)) ≫ (ihom Δ[1]).map prod.snd =
      k ≫ l ≫ prod.snd ≫ MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] Divisions)
  originPath_canonical (x : PlaceIndex F H) :
    let l := localReductions G R r
    let b := prescribedReductions G R r
    IsAssociativityPath r (localFamilyDiscMap F H x.w R)
      ((PowerSeries.constantCoeff (R := Vₓ x)).comp (LocalDisc.ringEquiv F H x.w R).toRingHom)
      ((PowerSeries.constantCoeff (R := B₀)).comp (GlobalDisc.ringEquiv F H R).toRingHom)
      (LocalCoeffRing.fromBaseTensor F H x.w R)
      (specialize ≫ pullback.snd (prod.lift (prod.fst ≫ l) (prod.snd ≫ b))
        (pathEnds (Reductions ⨯ Divisions)) ≫ (ihom Δ[1]).map (prod.fst ≫ Pi.π _ x))

/-- Paper: Complete IV.2.5.1, p. 423. Integral specialization exists for
every functorial Kan replacement. -/
theorem exists_integralSpecialization (r : PerfReplacement) :
    Nonempty (IntegralSpecialization G R r) := by
  let f (x : PlaceIndex F H) := localFamilyDiscMap F H x.w R
  let a (x : PlaceIndex F H) :=
    (PowerSeries.constantCoeff (R := Vₓ x)).comp (LocalDisc.ringEquiv F H x.w R).toRingHom
  let i := (PowerSeries.constantCoeff (R := B₀)).comp (GlobalDisc.ringEquiv F H R).toRingHom
  let j (x : PlaceIndex F H) := LocalCoeffRing.fromBaseTensor F H x.w R
  have square (x : PlaceIndex F H) : (a x).comp (f x) = (j x).comp i := by
    ext z : 1
    let p := GlobalDisc.ringEquiv F H R z
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map (j x) p)).symm.trans
      ((PowerSeries.coeff_map (j x) 0 p).trans
        (congrArg (j x) (PowerSeries.coeff_zero_eq_constantCoeff_apply p)))
  choose p hp hc using fun x => associativityPath_exists r (f x) (a x) i (j x) (square x)
  let u := Pi.lift fun x => perfMap r (j x)
  let k := Pi.lift fun x => perfMap r (f x)
  obtain ⟨e, he, hd, ho⟩ := specializeWithPaths (localReductions G R r) u k (perfMap r i) p
    (fun x => by
      simp only [localReductions, u, k, prod.lift_fst_assoc, Pi.lift_comp_π,
        Pi.lift_comp_π_assoc]
      exact hp x)
  refine ⟨e, he, hd, ?_⟩
  intro x
  exact (congrArg (IsAssociativityPath r (f x) (a x) i (j x)) (ho x)).mpr (hc x)

/-- Paper: Complete (IV.2.5.1.2), p. 423. Shtukas with a choice of
identification with the diagram prescribed by ℬ(R). -/
@[expose] def perfectRealizations (e : IntegralSpecialization G R r)
    {B : SSet.{1}} (b : B ⟶ comparisonDiagrams G R r) : SSet.{1} :=
  realizationPullback (perfectUnderlying r (shtukaDiagram G R) ≫ e.specialize) b

/-- Paper: Complete (IV.2.5.1.2), p. 423. Include an adic extension by using
the U-comparisons, whose restrictions supply the punctured comparisons. -/
@[expose] def adicRealizations (e : IntegralSpecialization G R r)
    {B : SSet.{1}} (b : B ⟶ comparisonDiagrams G R r) : SSet.{1} :=
  realizationPullback (perfectUnderlying r (adicShtukaDiagram G R) ≫ e.specialize) b

section FreeLineWitness

open HomotopicalAlgebra SSet.modelCategoryQuillen

private def functorialKanReplacement : PerfReplacement := by
  let J := SSet.modelCategoryQuillen.J.{1}
  let data := MorphismProperty.functorialFactorizationData J.rlp.llp J.rlp
  let terminalArrows : SSet.{1} ⥤ Arrow SSet.{1} :=
    { obj X := Arrow.mk (terminal.from X)
      map f := Arrow.homMk f (𝟙 _) (terminalIsTerminal.hom_ext _ _)
      map_id X := by ext <;> rfl
      map_comp f g := by ext <;> simp }
  refine ⟨terminalArrows ⋙ data.Z, ?_, ?_, ?_⟩
  · exact { app X := data.i.app (terminalArrows.obj X)
            naturality X Y f := data.i.naturality (terminalArrows.map f) }
  · intro X
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact data.hi (terminalArrows.obj X)
  · intro X
    have hp : Fibration (data.p.app (terminalArrows.obj X)) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (data.hp (terminalArrows.obj X))
    change Fibration (terminal.from (data.Z.obj (terminalArrows.obj X)))
    rw [← terminalIsTerminal.hom_ext (data.p.app (terminalArrows.obj X)) (terminal.from _)]
    exact hp

private theorem freeLine_isZero (A : Type) [CommRing A] (i : ℤ) (hi : i ≠ 0) :
    IsZero (((CochainComplex.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)).X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi

private def strictFreeLine (A : Type) [CommRing A] : StrictPerfect A where
  K := (CochainComplex.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)
  bounded :=
    ⟨0, 0, (CochainComplex.isStrictlyGE_iff _ 0).2 (fun n hn => freeLine_isZero A n hn.ne),
      (CochainComplex.isStrictlyLE_iff _ 0).2 (fun n hn => freeLine_isZero A n hn.ne')⟩
  finite i := by
    by_cases hi : i = 0
    · subst i
      exact Module.Finite.equiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)).symm.toLinearEquiv
    · have : Subsingleton (((CochainComplex.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)).X i) :=
        ModuleCat.isZero_iff_subsingleton.mp (freeLine_isZero A i hi)
      infer_instance
  proj i := by
    by_cases hi : i = 0
    · subst i
      exact Module.Projective.of_equiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)).symm.toLinearEquiv
    · have : Subsingleton (((CochainComplex.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)).X i) :=
        ModuleCat.isZero_iff_subsingleton.mp (freeLine_isZero A i hi)
      infer_instance

private def extendFreeLine {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (strictFreeLine A).K) ≅ (strictFreeLine B).K := by
  letI : Algebra A B := f.toAlgebra
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : (ModuleCat.extendScalars f).obj (ModuleCat.of A A) ≅ ModuleCat.of B B :=
    (TensorProduct.AlgebraTensorModule.rid A B N).toModuleIso
  exact (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars f)
    (ComplexShape.up ℤ) 0).app (ModuleCat.of A A) ≪≫
      (CochainComplex.singleFunctor (ModuleCat B) 0).mapIso e

private def derivedFreeLine {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (bc f).obj (DerivedCategory.Q.obj (strictFreeLine A).K) ≅
      DerivedCategory.Q.obj (strictFreeLine B).K := by
  let M := strictFreeLine A
  have hb : M.K.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ 0).2 (fun n hn => freeLine_isZero A n hn.ne')
  let (i : ℤ) : Module.Projective A (M.K.X i) := M.proj i
  let T := derivedExtensionScalarsGeneral.{0, 0, 0} f
  have h := T.comparison_isIso_of_projective M.K 0
  exact (@asIso _ _ _ _ (T.comparison.app M.K) h) ≪≫ DerivedCategory.Q.mapIso (extendFreeLine f)

private def freeLinePoint (r : PerfReplacement) (A : Type) [CommRing A] :
    Δ[0] ⟶ perfSpace r A :=
  SSet.const ((r.η.app (nerve (StrictPerfect A))).app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm (strictFreeLine A)))

private theorem freeLinePoint_map {A B : Type} [CommRing A] [CommRing B]
    (r : PerfReplacement) (f : A →+* B) :
    freeLinePoint r A ≫ perfMap r f =
      SSet.const ((r.η.app (nerve (StrictPerfect B))).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm ((strictExtension_exists f).choose.obj (strictFreeLine A)))) := by
  let p : Δ[0] ⟶ nerve (StrictPerfect A) := SSet.const (nerveEquiv.symm (strictFreeLine A))
  let a := nerveMap (strictExtension_exists f).choose
  have hp : p ≫ r.η.app (nerve (StrictPerfect A)) = freeLinePoint r A :=
    SSet.const_comp _ _
  have natural : r.η.app (nerve (StrictPerfect A)) ≫ r.R.map a =
      a ≫ r.η.app (nerve (StrictPerfect B)) := (r.η.naturality a).symm
  calc
    _ = (p ≫ r.η.app (nerve (StrictPerfect A))) ≫ r.R.map a :=
      congrArg (· ≫ r.R.map a) hp.symm
    _ = p ≫ r.η.app (nerve (StrictPerfect A)) ≫ r.R.map a := Category.assoc _ _ _
    _ = p ≫ a ≫ r.η.app (nerve (StrictPerfect B)) := congrArg (p ≫ ·) natural
    _ = p ≫ (a ≫ r.η.app (nerve (StrictPerfect B))) := rfl
    _ = SSet.const ((r.η.app (nerve (StrictPerfect B))).app (Opposite.op ⦋0⦌)
        (a.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (strictFreeLine A)))) := SSet.const_comp _ _
    _ = _ := congrArg (fun v => SSet.const
        ((r.η.app (nerve (StrictPerfect B))).app (Opposite.op ⦋0⦌) v)) (nerveMap_app_mk₀ _ _)

private theorem freeLine_interval {A B : Type} [CommRing A] [CommRing B]
    (r : PerfReplacement) (f g : A →+* B) :
    ∃ a : Δ[1] ⟶ perfSpace r B,
      SSet.stdSimplex.δ 1 ≫ a = freeLinePoint r A ≫ perfMap r f ∧
      SSet.stdSimplex.δ 0 ≫ a = freeLinePoint r A ≫ perfMap r g := by
  let M := strictFreeLine A
  let e := (strictExtension_exists f).choose_spec.choose M ≪≫ extendFreeLine f ≪≫
    (extendFreeLine g).symm ≪≫ ((strictExtension_exists g).choose_spec.choose M).symm
  let a : (strictExtension_exists f).choose.obj M ⟶ (strictExtension_exists g).choose.obj M :=
    ⟨e.hom, quasiIso_of_isIso _⟩
  let edge := (nerve.edgeMk a).map (r.η.app (nerve (StrictPerfect B)))
  refine ⟨SSet.yonedaEquiv.symm edge.edge, ?_, ?_⟩
  · exact (SSet.Edge.δ_one_yonedaEquiv_symm edge).trans
      ((SSet.yonedaEquiv_symm_zero _).trans (freeLinePoint_map r f).symm)
  · exact (SSet.Edge.δ_zero_yonedaEquiv_symm edge).trans
      ((SSet.yonedaEquiv_symm_zero _).trans (freeLinePoint_map r g).symm)

private theorem intervalPath_ends {Y : SSet.{1}} (a : Δ[1] ⟶ Y) :
    MonoidalClosed.curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ a) ≫ pathEnds Y =
      prod.lift (SSet.stdSimplex.δ 1 ≫ a) (SSet.stdSimplex.δ 0 ≫ a) := by
  apply prod.hom_ext
  · simp only [pathEnds, Category.assoc, prod.lift_fst,
      ← SSet.ι₀_comp_assoc, BraidedCategory.braiding_naturality_left_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, CartesianMonoidalCategory.braiding_hom_fst_assoc,
      SSet.ι₀_snd_assoc, SSet.stdSimplex.δ_one_eq_const]
  · simp only [pathEnds, Category.assoc, prod.lift_snd,
      ← SSet.ι₁_comp_assoc, BraidedCategory.braiding_naturality_left_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, CartesianMonoidalCategory.braiding_hom_fst_assoc,
      SSet.ι₁_snd_assoc, SSet.stdSimplex.δ_zero_eq_const]

private theorem freeLine_underlying {A I : Type} [CommRing A] {T : I → Type}
    [∀ i, CommRing (T i)] (r : PerfReplacement) (d : ModuliDiagram A I T) :
    ∃ a : Δ[0] ⟶ perfectEqualizer r d, a ≫ perfectUnderlying r d = freeLinePoint r A := by
  choose a h₀ h₁ using fun i => freeLine_interval r (d.sMap i) (d.iMap i)
  let s := Pi.lift fun i => perfMap r (d.sMap i)
  let t := Pi.lift fun i => perfMap r (d.iMap i)
  let p := freeLinePoint r A
  have eq₀ : SSet.stdSimplex.δ 1 ≫ Pi.lift a = p ≫ s := by
    apply Pi.hom_ext
    intro i
    simpa only [s, p, Category.assoc, Pi.lift_comp_π] using h₀ i
  have eq₁ : SSet.stdSimplex.δ 0 ≫ Pi.lift a = p ≫ t := by
    apply Pi.hom_ext
    intro i
    simpa only [t, p, Category.assoc, Pi.lift_comp_π] using h₁ i
  let q := MonoidalClosed.curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ Pi.lift a)
  have eq : p ≫ prod.lift s t = q ≫ pathEnds _ := by
    rw [intervalPath_ends, eq₀, eq₁, prod.comp_lift]
  exact ⟨pullback.lift p q eq, pullback.lift_fst _ _ _⟩

private theorem realization_at_point {X Z : SSet.{1}} (f : X ⟶ Z) (a : Δ[0] ⟶ X)
    (b : Δ[0] ⟶ Z) (h : a ≫ f = b) : Nonempty (Δ[0] ⟶ realizationPullback f b) := by
  let p := prod.lift a (𝟙 Δ[0])
  let e : Δ[1] ⟶ Z := SSet.stdSimplex.isTerminalObj₀.from _ ≫ b
  let q := MonoidalClosed.curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ e)
  have eq (i : Fin 2) : SSet.stdSimplex.δ i ≫ e = b := by
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  refine ⟨pullback.lift p q ?_⟩
  rw [intervalPath_ends, eq 0, eq 1]
  apply prod.hom_ext
  · simpa only [p, Category.assoc, prod.lift_fst, prod.lift_fst_assoc] using h
  · simp only [p, Category.assoc, prod.lift_snd, prod.lift_snd_assoc, Category.id_comp]

private theorem freeLine_edges {A I : Type} [CommRing A] {T : I → Type}
    [∀ i, CommRing (T i)] (d : ModuliDiagram A I T) :
    Nonempty (PerfectEdges d (DerivedCategory.Q.obj (strictFreeLine A).K)) := by
  let M := strictFreeLine A
  obtain ⟨a, b, ha, hb⟩ := M.bounded
  exact ⟨⟨⟨M.K, a, b, ha, hb, M.finite, M.proj, ⟨Iso.refl _⟩⟩,
    fun i => derivedFreeLine (d.sMap i) ≪≫ (derivedFreeLine (d.iMap i)).symm⟩⟩

end FreeLineWitness

/-- Paper: Complete IV.2.5.1, p. 423. Joint test at the free line, with its
integral diagram as prescribed comparison and both kinds of edges. -/
theorem perfectRealization_witness :
    ∃ (r : PerfReplacement) (e : IntegralSpecialization G R r)
      (M : StrictPerfect (GlobalDisc F H R)),
      Nonempty (M.K.X 0 ≅ ModuleCat.of _ (GlobalDisc F H R)) ∧
      (∀ i : ℤ, i ≠ 0 → IsZero (M.K.X i)) ∧
      Nonempty (PerfectEdges (shtukaDiagram G R) (DerivedCategory.Q.obj M.K)) ∧
      Nonempty (PerfectEdges (adicShtukaDiagram G R) (DerivedCategory.Q.obj M.K)) ∧
      let pt : Δ[0] ⟶ perfSpace r (GlobalDisc F H R) :=
        SSet.const ((r.η.app (nerve (StrictPerfect (GlobalDisc F H R)))).app (Opposite.op ⦋0⦌) (nerveEquiv.symm M))
      Nonempty (Δ[0] ⟶ perfectRealizations G R r e (pt ≫ e.specialize)) ∧
        Nonempty (Δ[0] ⟶ adicRealizations G R r e (pt ≫ e.specialize)) := by
  let r := functorialKanReplacement
  obtain ⟨e⟩ := exists_integralSpecialization G R r
  let A := GlobalDisc F H R
  obtain ⟨a, ha⟩ := freeLine_underlying r (shtukaDiagram G R)
  obtain ⟨b, hb⟩ := freeLine_underlying r (adicShtukaDiagram G R)
  refine ⟨r, e, strictFreeLine A, ⟨?_⟩, freeLine_isZero A,
    freeLine_edges _, freeLine_edges _, ?_, ?_⟩
  · exact HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)
  · exact realization_at_point _ a _ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.specialize) ha))
  · exact realization_at_point _ b _ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.specialize) hb))

end Diagrams
end Masullo.PartIV.Shtukas
