module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators
import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgCategoricalFibration_Marking_Imports

/-!
# The saturated marking on K-flat operators

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46, (I.1.6.4.2).
We use the tensor lifts of the K-flat operator category over finite pointed sets.
The marking on the base consists of all isomorphisms. The total marking is
detected by homology after all tensor transports. This proves saturation in
the sense of HinichDK §1.1.2, including the converse to inversion of markings.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

section Operators

private theorem push_iso (X : CategoryOfOperators.{1} Flat) {n : FinPointed.{1}}
    (u : X.base ⟶ n) [IsIso u] : IsIso (X.toPushforward u) :=
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (toFinPointed Flat) u _

/-- Paper: HinichDK, Definition 2.1.1 and Remark 2.1.2, p. 16.
An operator above a pointed isomorphism is marked when every map from the
corresponding tensor product is a quasi-isomorphism. -/
@[expose] def saturatedMarking : Set ((nerve (KFlatOp R)) _⦋1⦌) :=
  {w | ∃ (X Y : CategoryOfOperators.{1} Flat) (f : X ⟶ Y), IsIso f.base ∧
    (∀ j, QuasiIso (f.app j).hom) ∧ (nerve.edgeMk f).edge = w}

private theorem op_factor {X Y : CategoryOfOperators.{1} Flat} (f : X ⟶ Y) :
    X.toPushforward f.base ≫ (ι Flat Y.base).map f.app = f := by
  refine CategoryOfOperators.hom_ext (Category.comp_id f.base) fun j ↦ ?_
  dsimp only [ι]
  erw [comp_ofFamily_app]
  rw [toPushforward_app, Category.id_comp]

private theorem quasi_pre_iso {X Y Z : Flat} (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) :
    QuasiIso (f ≫ g).hom ↔ QuasiIso g.hom := by
  have : IsIso f.hom := inferInstanceAs (IsIso ((flatCochains R).ι.map f))
  exact quasiIso_iff_comp_left f.hom g.hom

private theorem vertical_quasi {n : FinPointed.{1}} {X Y : Fin n.len → Flat} (f : X ⟶ Y) :
    (∀ j, QuasiIso (((ι Flat n).map f).app j).hom) ↔ tupleQuasiIso R n f := by
  unfold tupleQuasiIso
  apply forall_congr'
  intro j
  rw [ι_map_app, quasi_pre_iso, quasi_pre_iso]

private theorem vertical_iso {n : FinPointed.{1}} {X Y : Fin n.len → Flat}
    (f : X ⟶ Y) [IsIso ((ι Flat n).map f)] : IsIso f := by
  let F := ι Flat n
  have h : (inv (F.map f)).base = 𝟙 n := by
    change (toFinPointed Flat).map (inv (F.map f)) = _
    rw [Functor.map_inv]
    change inv (𝟙 n) = _
    simp
  obtain ⟨g, hg⟩ := exists_ι_map_eq (inv (F.map f)) h
  refine ⟨g, F.map_injective ?_, F.map_injective ?_⟩ <;>
    rw [Functor.map_comp, F.map_id, show F.map g = _ from hg] <;> simp

private theorem tuple_iso {n : FinPointed.{1}} {X Y : Fin n.len → Flat}
    (f : X ⟶ Y) [IsIso f] : tupleQuasiIso R n f := by
  intro j
  have := (isIso_pi_iff f).mp inferInstance j
  have : IsIso (f j).hom := inferInstanceAs (IsIso ((flatCochains R).ι.map (f j)))
  infer_instance

/-- The original fibrewise markings are included. -/
theorem operatorMarking_subset : operatorMarking R ⊆ saturatedMarking R := by
  rintro _ ⟨n, X, Y, f, hf, rfl⟩
  exact ⟨_, _, (ι Flat n).map f, by rw [ι_map_base]; infer_instance,
    (vertical_quasi R f).mpr hf, rfl⟩

/-- Paper: HinichDK, Definition 2.1.1 (1), p. 16. -/
theorem operatorArity_coCartesian : CoCartesianFibration (nerveMap.{1,1} (arity R)) :=
  (operatorNerve_symmetricMonoidal R).toCoCartesianFibration

/-- Paper: HinichDK, Definition 2.1.1 (2), p. 16. This covers every lift,
including lifts other than the chosen tensor arrows. -/
theorem coCartesian_mem_saturatedMarking {x y : (nerve (KFlatOp R)) _⦋0⦌}
    (e : Edge x y) (hc : e.IsCoCartesian (nerveMap.{1,1} (arity R)))
    (he : (e.map (nerveMap.{1,1} (arity R))).IsEquivalence) :
    e.edge ∈ saturatedMarking R := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  change CategoryOfOperators.{1} Flat at X Y
  have hi : IsIso f.base := (nerve.isEquivalence_edgeMk_iff f.base).mp
    ((Edge.isEquivalence_iff_of_edge_eq (by
      erw [Edge.map_edge, nerve.edgeMk_edge, nerveMap_app_mk₁]; rfl)).mp he)
  have := nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk (toFinPointed.{1,0,1} Flat) f.base f hc
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (toFinPointed Flat) f.base f
  have := push_iso R X f.base
  have := IsIso.of_isIso_fac_left (op_factor R f)
  have := vertical_iso R (n := Y.base) (X := (X.pushforward f.base).obj) (Y := Y.obj) f.app
  exact ⟨X, Y, f, hi, tuple_iso R (n := Y.base) (X := (X.pushforward f.base).obj)
    (Y := Y.obj) f.app, rfl⟩

end Operators

section Markings

open SSet.HomotopyCategory

private theorem map_mk_iso_iff {C : Type 1} [Category.{1} C] {D : SSet.{1}}
    (L : nerve C ⟶ D) {X Y : C} (f : X ⟶ Y) :
    IsIso (homMk ((Edge.mk' (nerve.edgeMk f).edge).map L)) ↔
      IsIso ((intoNerve C ⋙ mapHomotopyCategory L).map f) := by
  have h := SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (nerve.edgeMk f).edge).toTruncated (nerve.edgeMk f).toTruncated rfl
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (eqToIso (congrArg (mapHomotopyCategory L).mapArrow.obj h))

private theorem inverts_iff {D : SSet.{1}} (L : nerve (KFlatOp R) ⟶ D) :
    (∀ w ∈ operatorMarking R, IsIso (homMk ((Edge.mk' w).map L))) ↔
    (∀ w ∈ saturatedMarking R, IsIso (homMk ((Edge.mk' w).map L))) := by
  refine ⟨?_, fun h w hw ↦ h w (operatorMarking_subset R hw)⟩
  rintro h _ ⟨X, Y, f, hi, hf, rfl⟩
  let g : (X.pushforward f.base).obj ⟶ Y.obj := f.app
  have := push_iso R X f.base
  have hv := (map_mk_iso_iff L ((ι Flat Y.base).map g)).mp
    (h _ ⟨_, _, _, g, hf, rfl⟩)
  apply (map_mk_iso_iff L f).mpr
  rw [← op_factor R f, CategoryTheory.Functor.map_comp]
  infer_instance

private theorem change_range {X Y : SSet.{1}} [Quasicategory X]
    {A B : Y.Subcomplex} [Quasicategory (A : SSet)] [Quasicategory (B : SSet)]
    {f : X ⟶ (A : SSet)} {g : X ⟶ (B : SSet)}
    (h : A = B) (he : f ≫ A.ι = g ≫ B.ι) :
    QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨A, inferInstance⟩)
      (ObjectProperty.homMk f) ↔
    QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  subst B
  rw [(cancel_mono A.ι).mp he]

/-- Paper: HinichDK, Remark 2.1.2, p. 16. Adding the composites of tensor
isomorphisms with the original vertical markings leaves the full universal
property unchanged, even for a target which is not fibrant. -/
theorem isLocalization_saturatedMarking_iff {D : SSet.{1}} (L : nerve (KFlatOp R) ⟶ D) :
    SSet.IsLocalization L (operatorMarking R) ↔ SSet.IsLocalization L (saturatedMarking R) := by
  have h (E : SSet.{1}) [Quasicategory E] :
      functorsInverting (operatorMarking R) E = functorsInverting (saturatedMarking R) E := by
    ext i x
    rw [mem_functorsInverting_obj_iff, mem_functorsInverting_obj_iff]
    apply forall_congr'
    intro v
    simp only [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact inverts_iff R _
  constructor
  · intro hl
    refine ⟨(inverts_iff R L).mp hl.isIso_homotopyCategoryHomMk_map, fun E _ ↦ ?_⟩
    exact (change_range (h E) (by rw [functorsInverting.precomp_ι,
      functorsInverting.precomp_ι])).mp (hl.isCategoricalEquivalence E)
  · intro hl
    refine ⟨(inverts_iff R L).mpr hl.isIso_homotopyCategoryHomMk_map, fun E _ ↦ ?_⟩
    exact (change_range (h E) (by rw [functorsInverting.precomp_ι,
      functorsInverting.precomp_ι])).mpr (hl.isCategoricalEquivalence E)

end Markings

section Transports

variable {m n : FinPointed.{1}}

/-- A composite of the tensor lifts for an isomorphism and its inverse is
a vertical isomorphism. Recover its unique family of components. -/
theorem tensorTransport_iso_unit (u : m ≅ n) :
    Nonempty (𝟭 _ ≅ tensorTransport R u.hom ⋙ tensorTransport R u.inv) := by
  let F := ι Flat m
  let T := tensorTransport R u.hom
  let U := tensorTransport R u.inv
  let a (X : Fin m.len → Flat) : F.obj X ⟶ F.obj (U.obj (T.obj X)) :=
    (F.obj X).toPushforward u.hom ≫ ((ι Flat n).obj (T.obj X)).toPushforward u.inv
  have h (X) : (a X).base = 𝟙 m := u.hom_inv_id
  choose b hb using fun X ↦ exists_ι_map_eq (a X) (h X)
  have hi (X) : IsIso (b X) := by
    have := push_iso R (F.obj X) u.hom
    have := push_iso R ((ι Flat n).obj (T.obj X)) u.inv
    have : IsIso ((ι Flat m).map (b X)) := by rw [hb]; unfold a; infer_instance
    exact vertical_iso R (b X)
  refine ⟨NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (b X) (hi X)) fun {X Y} f ↦ F.map_injective ?_⟩
  change F.map (f ≫ b Y) = F.map (b X ≫ U.map (T.map f))
  simp only [F, CategoryTheory.Functor.map_comp, hb, a, Category.assoc]
  rw [← Category.assoc, tensorTransport_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) (tensorTransport_naturality u.inv (T.map f))

/-- Paper: HinichDK, Definition 2.1.1 (3), p. 16 and Proposition 3.2.2, p. 22.
This also covers non-active pointed maps. -/
theorem tensorTransport_marked (u : m ⟶ n)
    {X Y : Fin m.len → Flat} (f : X ⟶ Y) (hf : tupleQuasiIso R m f) :
    (nerve.edgeMk ((ι Flat n).map ((tensorTransport R u).map f))).edge ∈ saturatedMarking R :=
  operatorMarking_subset R ⟨_, _, _, _, tensorTransport_quasiIso u f hf, rfl⟩

end Transports

section Detection

-- Test each output of every possible further tensor operation by homology.
-- The product over the base maps makes these tests functorial even when
-- an operator drops, combines, or creates slots.
open CategoryTheory.Functor (IsStronglyCocartesian)
variable {R} {m n : FinPointed.{1}}

private def sendTo (X : CategoryOfOperators.{1} Flat) (u : X.base ⟶ n) :
    X ⟶ (ι Flat n).obj ((tensorTransport R u).obj X.obj) := X.toPushforward u

private instance sendLift (X : CategoryOfOperators.{1} Flat) (u : X.base ⟶ n) :
    (toFinPointed Flat).IsStronglyCocartesian u (sendTo X u) :=
  isStronglyCocartesian_toPushforward X u

private theorem comparison_exists {X Y : CategoryOfOperators.{1} Flat} (f : X ⟶ Y) {u : X.base ⟶ n} {v : Y.base ⟶ n}
    (h : f.base ≫ v = u) :
    ∃ a : ((tensorTransport R u).obj X.obj) ⟶ ((tensorTransport R v).obj Y.obj),
      sendTo X u ≫ (ι Flat n).map a = f ≫ sendTo Y v := by
  let p := toFinPointed.{1,0,1} Flat
  let g := f ≫ sendTo Y v
  have he : f.base ≫ v = u ≫ 𝟙 n := h.trans (Category.comp_id u).symm
  have : p.IsHomLift (f.base ≫ v) g := isHomLift_iff.mpr rfl
  let k := IsStronglyCocartesian.map (g := 𝟙 n) p u (sendTo X u) he g
  have hk : k.base = 𝟙 n := isHomLift_iff.mp (IsStronglyCocartesian.map_isHomLift
    p u (sendTo X u) he g)
  obtain ⟨a, ha⟩ := exists_ι_map_eq (Y := ((tensorTransport R u).obj X.obj))
    (Y' := ((tensorTransport R v).obj Y.obj)) k hk
  exact ⟨a, by rw [ha]; exact IsStronglyCocartesian.fac p u (sendTo X u) he g⟩

private def family (D : (Fin n.len → Flat) ⥤ Type) (X : CategoryOfOperators.{1} Flat) :=
  ∀ u : X.base ⟶ n, D.obj ((tensorTransport R u).obj X.obj)

private def familyMap {X Y : CategoryOfOperators.{1} Flat} (D : (Fin n.len → Flat) ⥤ Type) (f : X ⟶ Y) :
    family D X → family D Y := fun x v ↦
  D.map (comparison_exists f (v := v) rfl).choose (x (f.base ≫ v))

private theorem familyMap_apply {X Y : CategoryOfOperators.{1} Flat} (D : (Fin n.len → Flat) ⥤ Type) (f : X ⟶ Y)
    {u : X.base ⟶ n} {v : Y.base ⟶ n} (h : f.base ≫ v = u)
    (a : ((tensorTransport R u).obj X.obj) ⟶ ((tensorTransport R v).obj Y.obj))
    (ha : sendTo X u ≫ (ι Flat n).map a = f ≫ sendTo Y v) (x : family D X) :
    familyMap D f x v = D.map a (x u) := by
  subst u
  apply congrArg (fun g ↦ D.map g (x (f.base ≫ v)))
  apply (ι Flat n).map_injective
  have hv (b : (tensorTransport R (f.base ≫ v)).obj X.obj ⟶ (tensorTransport R v).obj Y.obj) :
      (toFinPointed Flat).IsHomLift (𝟙 n) ((ι Flat n).map b) := isHomLift_iff.mpr rfl
  apply IsStronglyCocartesian.ext (toFinPointed Flat) (f.base ≫ v) (sendTo X (f.base ≫ v)) (𝟙 n)
  exact (comparison_exists f (v := v) rfl).choose_spec.trans ha.symm

private def familyFunctor (D : (Fin n.len → Flat) ⥤ Type) :
    CategoryOfOperators.{1} Flat ⥤ Type 1 where
  obj := family D
  map f := ↾(familyMap D f)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun v ↦ ?_
    exact (familyMap_apply D (𝟙 X) (Category.id_comp v) (𝟙 ((tensorTransport R v).obj X.obj))
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]) x).trans
        (by erw [CategoryTheory.Functor.map_id]; rfl)
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun w ↦ ?_
    obtain ⟨b, hb⟩ := comparison_exists g (v := w) rfl
    obtain ⟨a, ha⟩ := comparison_exists f (v := g.base ≫ w) rfl
    have h := familyMap_apply D (f ≫ g) (Category.assoc f.base g.base w) (a ≫ b)
      (by rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ha, Category.assoc,
        hb, Category.assoc]) x
    change familyMap D (f ≫ g) x w = familyMap D g (familyMap D f x) w
    rw [h, familyMap_apply D g rfl b hb, familyMap_apply D f rfl a ha,
      CategoryTheory.Functor.map_comp]
    rfl

private theorem familyMap_vertical (D : (Fin n.len → Flat) ⥤ Type)
    {A B : Fin m.len → Flat} (f : A ⟶ B) (x : family D ((ι Flat m).obj A)) (v : m ⟶ n) :
    familyMap D ((ι Flat m).map f) x v = D.map ((tensorTransport R v).map f) (x v) :=
  familyMap_apply D ((ι Flat m).map f) (Category.id_comp v) _
    (tensorTransport_naturality v f).symm x

private theorem bijective_family {I : Type 1} (E F : I → Type)
    [∀ i, Nonempty (E i)] [∀ i, Nonempty (F i)] (a : ∀ i, E i ⟶ F i)
    (f : (∀ i, E i) → (∀ i, F i)) (ha : ∀ x i, f x i = a i (x i)) :
    Function.Bijective f ↔ ∀ i, Function.Bijective (a i) := by
  classical
  constructor
  · intro h v
    constructor
    · intro x y hxy
      let z : ∀ v, E v := fun _ ↦ Classical.arbitrary _
      have hz : Function.update z v x = Function.update z v y := by
        apply h.injective
        funext w
        rw [ha, ha]
        by_cases hw : w = v
        · subst w; simpa using hxy
        · simp [hw]
      simpa using congrFun hz v
    · intro y
      let z : ∀ v, F v := fun _ ↦ Classical.arbitrary _
      obtain ⟨x, hx⟩ := h.surjective (Function.update z v y)
      exact ⟨x v, by simpa only [ha, Function.update_self] using congrFun hx v⟩
  · intro h
    refine ⟨fun x y he ↦ funext fun v ↦ (h v).injective ?_, fun y ↦ ?_⟩
    · rw [← ha, ← ha, he]
    choose x hx using fun v ↦ (h v).surjective (y v)
    exact ⟨x, funext fun v ↦ (ha x v).trans (hx v)⟩

private theorem test_family {A B : Fin m.len → Flat} (f : A ⟶ B)
    (D : (Fin n.len → Flat) ⥤ Type) [∀ a, Nonempty (D.obj a)] :
    IsIso ((familyFunctor D).map ((ι Flat m).map f)) ↔
      ∀ v : m ⟶ n, IsIso (D.map ((tensorTransport R v).map f)) := by
  classical
  simp only [isIso_iff_bijective]
  let E (v : m ⟶ n) := D.obj ((tensorTransport R v).obj A)
  let F (v : m ⟶ n) := D.obj ((tensorTransport R v).obj B)
  let a (v : m ⟶ n) := D.map ((tensorTransport R v).map f)
  have h (x : family D ((ι Flat m).obj A)) (v : m ⟶ n) :
      familyMap D ((ι Flat m).map f) x v = a v (x v) := familyMap_vertical D f x v
  exact bijective_family E F a (familyMap D ((ι Flat m).map f)) h

-- Keep the hom universe of the target small by using just the objects
-- indexed by the original category, with all functions as morphisms.
private def imageFunctor {C : Type 1} [Category.{1} C] (F : C ⥤ Type 1) :
    C ⥤ InducedCategory _ F.obj where
  obj x := x
  map f := InducedCategory.homMk (F.map f)
  map_id x := InducedCategory.hom_ext (F.map_id x)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f g)

private theorem detect_by_functor (F : CategoryOfOperators.{1} Flat ⥤ Type 1)
    (h : ∀ (m : FinPointed.{1}) {A B : Fin m.len → Flat} (a : A ⟶ B),
      tupleQuasiIso R m a → IsIso (F.map ((ι Flat m).map a)))
    {A B : Fin m.len → Flat} (f : A ⟶ B)
    (hf : ((nerve.edgeMk ((ι Flat m).map f)).map (localizeOp R)).IsEquivalence) :
    IsIso (F.map ((ι Flat m).map f)) := by
  let G := imageFunctor F
  have hi {X Y : CategoryOfOperators.{1} Flat} (g : X ⟶ Y) :
      ((nerve.edgeMk g).map (nerveMap G)).IsEquivalence ↔ IsIso (F.map g) := by
    rw [Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk (G.map g))
      (by erw [Edge.map_edge, nerve.edgeMk_edge, nerveMap_app_mk₁]; rfl),
      nerve.isEquivalence_edgeMk_iff, ← isIso_iff_of_reflects_iso _ (inducedFunctor F.obj)]
    rfl
  have hv (w) (hw : w ∈ operatorMarking R) :
      ((Edge.mk' w).map (nerveMap G)).IsEquivalence := by
    obtain ⟨m, X, Y, g, hg, rfl⟩ := hw
    refine (Edge.isEquivalence_iff_of_edge_eq
      (e' := (nerve.edgeMk ((ι Flat m).map g)).map (nerveMap G)) ?_).mpr ((hi _).mpr (h m g hg))
    rfl
  obtain ⟨k, e, he⟩ := (localizeOp_isLocalization R).exists_factorization_up_to_equivalence
    (nerveMap G) hv
  apply (hi _).mp
  have he' := (he.isIso_homotopyCategoryHomMk_map_iff
    (nerve.edgeMk ((ι Flat m).map f)).edge).mp
  have h' := (map_mk_iso_iff (localizeOp R ≫ k) ((ι Flat m).map f)).mpr
    (hf.map k).isIso_homotopyCategoryHomMk
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    ((map_mk_iso_iff (nerveMap G) _).mp (he' h'))

open HomologicalComplex

private def test (n : FinPointed.{1}) (j : Fin n.len) (i : ℤ) :
    (Fin n.len → Flat) ⥤ Type :=
  Pi.eval (fun _ : Fin n.len ↦ Flat) j ⋙ (flatCochains R).ι ⋙
    homologyFunctor (ModuleCat R : Type 1) (ComplexShape.up ℤ) i ⋙ forget _

private theorem detect_vertical {A B : Fin m.len → Flat} (f : A ⟶ B)
    (hf : ((nerve.edgeMk ((ι Flat m).map f)).map (localizeOp R)).IsEquivalence) :
    tupleQuasiIso R m f := by
  have h (j : Fin m.len) (i : ℤ) : IsIso ((test (R := R) m j i).map
      ((tensorTransport R (𝟙 m)).map f)) := by
    let D := test (R := R) m j i
    have : ∀ X, Nonempty (D.obj X) := fun X ↦
      inferInstanceAs (Nonempty ((X j).obj.homology i : ModuleCat R))
    apply (test_family f D).mp _ (𝟙 m)
    refine detect_by_functor (familyFunctor D) (fun n X Y g hg ↦ ?_) f hf
    apply (test_family g D).mpr
    intro v
    have := tensorTransport_quasiIso v g hg j
    exact inferInstanceAs (IsIso ((CategoryTheory.forget (ModuleCat R)).map
      (homologyMap (((tensorTransport R v).map g) j).hom i)))
  have h' : tupleQuasiIso R m ((tensorTransport R (𝟙 m)).map f) := by
    intro j
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_iff_of_reflects_iso _ (CategoryTheory.forget (ModuleCat R))]
    exact h j i
  intro j
  have hj := h' j
  change QuasiIso (listTensorMap f ((𝟙 m : m ⟶ m).fiber j)).hom at hj
  rw [FinPointed.fiber_id, listTensorMap_cons, listTensorMap_nil] at hj
  have ha : (ρ_ (A j)).hom ≫ f j = (f j ⊗ₘ 𝟙 (𝟙_ Flat)) ≫ (ρ_ (B j)).hom := by
    rw [tensorHom_id, rightUnitor_naturality]
  rw [← quasi_pre_iso R (ρ_ (A j)).hom, ha, ObjectProperty.FullSubcategory.comp_hom]
  have : IsIso (ρ_ (B j)).hom.hom :=
    inferInstanceAs (IsIso ((flatCochains R).ι.map (ρ_ (B j)).hom))
  exact quasiIso_comp _ _

/-- Paper: HinichDK, §1.1.2, p. 4, and Definition 2.1.1, p. 16. The marking is
saturated in the sense of being exactly the preimage of equivalences. -/
theorem saturatedMarking_iff (R : Type) [CommRing R] (w : (nerve (KFlatOp R)) _⦋1⦌) :
    w ∈ saturatedMarking R ↔ ((Edge.mk' w).map (localizeOp R)).IsEquivalence := by
  refine ⟨((isLocalization_saturatedMarking_iff R _).mp
    (localizeOp_isLocalization R)).isEquivalence_map w, fun hw ↦ ?_⟩
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : KFlatOp R) (f : X ⟶ Y), (nerve.edgeMk f).edge = w := by
    change ComposableArrows (KFlatOp R) 1 at w
    exact ⟨_, _, w.hom, (nerve.edgeMk_edge w.hom).trans (ComposableArrows.mk₁_hom w)⟩
  change CategoryOfOperators.{1} (flatCochains R).FullSubcategory at X Y
  have hi : IsIso f.base := by
    apply (nerve.isEquivalence_edgeMk_iff _).mp
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (hw.map (derivedArity R))
    change (localizeOp R ≫ derivedArity R).app (.op ⦋1⦌) (nerve.edgeMk f).edge = _
    rw [localizeOp_over, nerve.edgeMk_edge, nerveMap_app_mk₁]
    rfl
  have hF := (map_mk_iso_iff (localizeOp R) f).mp hw.isIso_homotopyCategoryHomMk
  have := push_iso R X f.base
  rw [← op_factor R f, CategoryTheory.Functor.map_comp, isIso_comp_left_iff] at hF
  refine ⟨X, Y, f, hi, detect_vertical (m := Y.base) (A := (X.pushforward f.base).obj)
    (B := Y.obj) f.app ?_, rfl⟩
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr hF

/-- The induced marking on a fibre is precisely the tuple marking. -/
theorem saturatedMarking_vertical_iff {A B : Fin m.len → Flat} (f : A ⟶ B) :
    (nerve.edgeMk ((ι Flat m).map f)).edge ∈ saturatedMarking R ↔ tupleQuasiIso R m f := by
  constructor
  · intro h
    apply detect_vertical f
    refine (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' _).map (localizeOp R)) ?_).mp
      ((saturatedMarking_iff R _).mp h)
    rfl
  · exact fun hf ↦ operatorMarking_subset R ⟨m, A, B, f, hf, rfl⟩

/-- The projection is a map of marked simplicial sets when the base is
marked by its equivalences. -/
theorem saturatedMarking_over (R : Type) [CommRing R] {w : (nerve (KFlatOp R)) _⦋1⦌}
    (hw : w ∈ saturatedMarking R) :
    ((Edge.mk' w).map (nerveMap.{1,1} (arity R))).IsEquivalence := by
  rw [← localizeOp_over]
  exact ((saturatedMarking_iff R w).mp hw).map (derivedArity R)

/-- Paper: HinichDK, Definition 2.1.1 (3), p. 16. Transport preserves
the marking induced on the fibres by the saturated total marking. -/
theorem tensorTransport_preserves_saturatedMarking (u : m ⟶ n)
    {A B : Fin m.len → Flat} (f : A ⟶ B)
    (hf : (nerve.edgeMk ((ι Flat m).map f)).edge ∈ saturatedMarking R) :
    (nerve.edgeMk ((ι Flat n).map ((tensorTransport R u).map f))).edge ∈ saturatedMarking R :=
  tensorTransport_marked R u f ((saturatedMarking_vertical_iff f).mp hf)

end Detection

end Masullo.Complete.EInfinity
