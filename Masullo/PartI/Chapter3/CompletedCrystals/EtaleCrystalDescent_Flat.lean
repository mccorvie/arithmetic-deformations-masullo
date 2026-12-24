module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Flat_Imports

/-! # Faithfully flat descent of compatible finite projective systems

Use the equalizer of the descent coaction and the canonical inclusion.
Flat base change preserves the equalizer, which becomes split by the
coaction. Faithful flatness also detects the cartesian property along
each transition, including transitions between different orders.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent

open CategoryTheory Limits Opposite ModuleCat Masullo.ADII.Site.Lifting ListDescent
open Masullo.ADII.Site (finiteCartesian)
open scoped TensorProduct
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {P : ModuleCat.{0} T}

/-- The descent map with normalization and the triple overlap condition,
in the equivalent coaction notation. -/
structure Coaction (p : R →+* S) (N : ModuleCat.{0} S) where
  map : N ⟶ (extendScalars p).obj ((restrictScalars p).obj N)
  counit : map ≫ (extendRestrictScalarsAdj p).counit.app N = 𝟙 N
  triple : map ≫ (extendScalars p).map
      ((extendRestrictScalarsAdj p).unit.app ((restrictScalars p).obj N)) =
    map ≫ (extendScalars p).map ((restrictScalars p).map map)

variable {p : R →+* S} (d : Coaction p N)

/-- A section whose two pullbacks agree under the descent isomorphism. -/
@[expose] def Coaction.Fixed (x : N) : Prop :=
  d.map x = gen p (M := (restrictScalars p).obj N) x

private def Coaction.coalgebra : (extendRestrictScalarsAdj p).toComonad.Coalgebra :=
  ⟨N, d.map, d.counit, d.triple⟩

open Comonad Comonad.ComonadicityInternal

private theorem beck {C D : Type*} [Category.{0} C] [Category.{0} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [HasEqualizers C] [PreservesFiniteLimits F]
    (X : a.toComonad.Coalgebra) :
    IsIso ((a.homEquiv _ X.A).symm (equalizer.ι (G.map X.a) (a.unit.app (G.obj X.A)))) := by
  rw [← comparisonAdjunction_counit_f_aux, comparisonAdjunction_counit_f]
  exact (IsLimit.conePointUniqueUpToIso (beckEqualizer X)
    (counitLimitOfPreservesEqualizer X)).isIso_inv

private theorem eqRange {L : ModuleCat.{0} R} (f g : M ⟶ L) (x : M) :
    (∃ y, equalizer.ι f g y = x) ↔ f x = g x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact CategoryTheory.congr_fun (equalizer.condition f g) y
  · intro h
    let k : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.id.smulRight x)
    have w : k ≫ f = k ≫ g := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun r => ?_
      change f ((r : R) • x) = g ((r : R) • x)
      rw [map_smul, map_smul, h]
    refine ⟨equalizer.lift k w (1 : R), ?_⟩
    exact (CategoryTheory.congr_fun (equalizer.lift_ι k w) (1 : R)).trans (one_smul R x)

private theorem projective (hp : p.FaithfullyFlat) (h : Step.FP ((extendScalars p).obj M)) :
    Step.FP M := by
  let := p.toAlgebra
  have : Module.FaithfullyFlat R S := hp
  obtain ⟨hf, hq⟩ := h
  have : Module.Finite S (S ⊗[R] M) := hf
  have : Module.Projective S (S ⊗[R] M) := hq
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S,
    Module.Projective.of_finite_of_isBaseChange_of_faithfullyFlat _
      (TensorProduct.isBaseChange R M S)⟩

private theorem projective_of_base (hp : p.FaithfullyFlat) {a : M → N} (h : Base p a)
    (hn : Step.FP N) : Step.FP M := by
  obtain ⟨hf, hq⟩ := hn
  let e := h.choose.toLinearEquiv.symm
  exact projective hp ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. A finite projective module
with descent coaction is induced from the module of compatible sections. -/
theorem Coaction.effective (hp : p.FaithfullyFlat) (hn : Step.FP N) :
    ∃ (L : ModuleCat.{0} R) (a : L → N), Step.FP L ∧ Base p a ∧ Function.Injective a ∧
      ∀ x, (∃ y, a y = x) ↔ d.Fixed x := by
  have := preservesFiniteLimits_extendScalars_of_flat hp.flat
  let f := (restrictScalars p).map d.map
  let g := (extendRestrictScalarsAdj p).unit.app ((restrictScalars p).obj N)
  let L : ModuleCat.{0} R := equalizer f g
  let a : L → N := fun y => equalizer.ι f g y
  have ha : Base p a :=
    (base_iff p (equalizer.ι f g)).mpr (beck (extendRestrictScalarsAdj p) d.coalgebra)
  exact ⟨_, a, projective_of_base hp ha hn, ha,
    (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (equalizer.ι f g)),
    fun x => eqRange f g x⟩

private theorem cancel_base {q : S →+* T} (hq : q.FaithfullyFlat)
    (a : M ⟶ (restrictScalars p).obj N) {b : N → P}
    (hb : Base q b) (hc : Base (q.comp p) (fun x => b (a x))) :
    IsIso (((extendRestrictScalarsAdj p).homEquiv M N).symm a) := by
  let t := ((extendRestrictScalarsAdj p).homEquiv M N).symm a
  let g := gen p (M := M)
  have hg : Base p g := ⟨Iso.refl _, fun _ => rfl⟩
  have h' : Base q (gen q (M := (extendScalars p).obj M)) :=
    ⟨Iso.refl _, fun _ => rfl⟩
  obtain ⟨e, he⟩ := (hg.comp h' rfl).compare hc
  obtain ⟨d, hd⟩ := hb
  have ht : (extendScalars q).map t ≫ d.hom = e.hom := by
    refine base_ext (hg.comp h' rfl) _ _ fun x => ?_
    have w : t (g x) = a x :=
      congrArg (fun u => u x) (((extendRestrictScalarsAdj p).homEquiv M N).apply_symm_apply a)
    exact (congrArg d.hom (Step.map_gen q t (g x))).trans
      ((hd _).trans ((congrArg b w).trans (he x).symm))
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hq
  have : IsIso ((extendScalars q).map t) := by
    rw [show (extendScalars q).map t = e.hom ≫ d.inv from
      (Iso.eq_comp_inv _).mpr ht]
    infer_instance
  exact isIso_of_reflects_iso t (extendScalars q)

private theorem add {a : M → N} (h : Base p a) (x y : M) : a (x + y) = a x + a y := by
  obtain ⟨u, hu⟩ := h.hom
  rw [← hu, ← hu, ← hu]
  exact u.hom.map_add x y

private theorem smul {a : M → N} (h : Base p a) (r : R) (x : M) : a (r • x) = p r • a x := by
  obtain ⟨u, hu⟩ := h.hom
  rw [← hu, ← hu]
  exact u.hom.map_smul r x

private theorem liftMap {q : S →+* T} {b : N → P} (hb : Base q b)
    (ib : Function.Injective b) (c : M → P) (hc : ∀ x, ∃ y, b y = c x)
    (ha : ∀ x y, c (x + y) = c x + c y) (hs : ∀ r x, c (r • x) = q (p r) • c x) :
    ∃ u : M ⟶ (restrictScalars p).obj N, ∀ x, b (u x) = c x := by
  choose t ht using hc
  refine ⟨ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj N)
    { toFun := t, map_add' := ?_, map_smul' := ?_ }, ht⟩
  · intro x y
    apply ib
    exact (ht _).trans ((ha x y).trans ((congrArg₂ (· + ·) (ht x).symm (ht y).symm).trans
      (add hb _ _).symm))
  · intro r x
    apply ib
    exact (ht _).trans ((hs r x).trans ((congrArg (q (p r) • ·) (ht x).symm).trans
      (smul hb (p r) _).symm))

private theorem coaction_of_base {a : M → N} (ha : Base p a) :
    ∃ d : Coaction p N, ∀ x, d.Fixed (a x) := by
  let L := (restrictScalars p).obj N
  let u : M ⟶ L := ha.hom.choose
  let e := ha.choose
  let m := e.inv ≫ (extendScalars p).map u
  have hm (x : M) : m (a x) = gen p (M := L) (a x) := by
    have he : e.inv (a x) = gen p (M := M) x :=
      (congrArg e.inv (ha.choose_spec x).symm).trans (CategoryTheory.congr_fun e.hom_inv_id _)
    exact (congrArg ((extendScalars p).map u) he).trans ((Step.map_gen p u x).trans
      (congrArg (gen p (M := L)) (ha.hom.choose_spec x)))
  refine ⟨⟨m, base_ext ha _ _ ?_, base_ext ha _ _ ?_⟩, hm⟩
  · intro x
    exact (congrArg ((extendRestrictScalarsAdj p).counit.app N) (hm x)).trans
      (CategoryTheory.congr_fun ((extendRestrictScalarsAdj p).right_triangle_components N) (a x))
  · intro x
    let v := (extendRestrictScalarsAdj p).unit.app L
    let w := (restrictScalars p).map m
    exact (congrArg ((extendScalars p).map v) (hm x)).trans
      ((Step.map_gen p v (a x)).trans ((congrArg (gen p (M := (restrictScalars p).obj
        ((extendScalars p).obj L))) (hm x).symm).trans
          ((Step.map_gen p w (a x)).symm.trans
            (congrArg ((extendScalars p).map w) (hm x).symm))))

private theorem iso_of_base {L : ModuleCat.{0} R} {a : M → N} {b : L → N}
    (hp : p.FaithfullyFlat) (ha : Base p a) (hb : Base p b) (t : M ⟶ L)
    (ht : ∀ x, b (t x) = a x) : IsIso t := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have eq : (extendScalars p).map t ≫ k.hom = e.hom := by
    apply Step.gen_ext p
    intro x
    exact (congrArg k.hom (Step.map_gen p t x)).trans
      ((hk _).trans ((ht _).trans (he _).symm))
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hp
  have : IsIso ((extendScalars p).map t) := by
    rw [show (extendScalars p).map t = e.hom ≫ k.inv from (Iso.eq_comp_inv _).mpr eq]
    infer_instance
  exact isIso_of_reflects_iso t (extendScalars p)

/-- The canonical coaction has exactly the original sections as
invariants. The comparison with the equalizer is an isomorphism because
it becomes an isomorphism after faithfully flat extension. -/
theorem canonical {a : M → N} (hp : p.FaithfullyFlat) (hn : Step.FP N) (ha : Base p a) :
    ∃ d : Coaction p N, Function.Injective a ∧ ∀ x, (∃ y, a y = x) ↔ d.Fixed x := by
  obtain ⟨d, hd⟩ := coaction_of_base ha
  obtain ⟨L, b, _, hb, hi, hr⟩ := d.effective hp hn
  obtain ⟨t, ht⟩ := liftMap (p := RingHom.id R) hb hi a
    (fun x => (hr _).mpr (hd x)) (add ha) (smul ha)
  let l : M ⟶ L := t
  have := iso_of_base hp ha hb l ht
  have he : b ∘ ⇑l = a := funext ht
  have hbij := (asIso l).toLinearEquiv.bijective
  refine ⟨d, he ▸ hi.comp hbij.1, fun x => (Iff.trans ?_ (hr x))⟩
  rw [← he]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨l y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hbij.2 y
    exact ⟨z, congrArg b hz⟩

end

section
variable {K : Type} [SmallCategory K] {A B : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- Coactions on each order and simplex, compatible with all transitions.
Only preservation of invariant sections is needed for reconstruction. -/
structure Compatible (f : A ⟶ B) (Y : Cart B) where
  coact (i : Kᵒᵖ) : Coaction (f.app i).hom (Y.obj.obj i)
  along {i j : Kᵒᵖ} (g : i ⟶ j) (x : Y.obj.obj i) :
    (coact i).Fixed x → (coact j).Fixed (Y.obj.map g x)

variable {f : A ⟶ B} {Y Z : Cart B} {X W : Cart A}

/-- Identification of a cartesian system with the compatible sections
of the given descent datum. -/
structure Realizes (d : Compatible f Y) (X : Cart A) where
  move : Move f X Y
  inj (i) : Function.Injective (move.app i)
  range (i) (x) : (∃ y, move.app i y = x) ↔ (d.coact i).Fixed x

variable (d : Compatible f Y)

private structure Fiber (i : Kᵒᵖ) where
  L : ModuleCat.{0} (A.obj i)
  a : L → Y.obj.obj i
  fp : Step.FP L
  base : Base (f.app i).hom a
  inj : Function.Injective a
  range (x) : (∃ y, a y = x) ↔ (d.coact i).Fixed x

private theorem liftArrow (F : ∀ i, Fiber d i) {i j : Kᵒᵖ} (g : i ⟶ j) :
    ∃ u : (F i).L ⟶ (restrictScalars (A.map g).hom).obj (F j).L,
      ∀ x : (F i).L, (F j).a (u x) = (Y.obj.map g ((F i).a x) : Y.obj.obj j) := by
  have hb : Base (B.map g).hom (fun x => Y.obj.map g x : Y.obj.obj i → Y.obj.obj j) :=
    (base_iff _ _).mpr (Y.property.1 g)
  have hc : Base ((f.app j).hom.comp (A.map g).hom)
      (fun x => Y.obj.map g ((F i).a x) : (F i).L → Y.obj.obj j) :=
    (F i).base.comp hb (congrArg CommRingCat.Hom.hom (f.naturality g).symm)
  refine liftMap (F j).base (F j).inj _ ?_ (add hc) (smul hc)
  intro x
  exact ((F j).range _).mpr (d.along g _ (((F i).range _).mp ⟨x, rfl⟩))

private def liftObj (F : ∀ i, Fiber d i) : PresheafOfModulesOfCommRing.{0} A :=
  PresheafOfModulesOfCommRing.mk
    (fun i => (F i).L)
    (fun g => (liftArrow d F g).choose)
    (fun i => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => (F i).inj ?_
      exact ((liftArrow d F (𝟙 i)).choose_spec x).trans
        (by simp only [PresheafOfModules.map_id]; rfl))
    (fun {i j k} g h => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => (F k).inj ?_
      refine ((liftArrow d F (g ≫ h)).choose_spec x).trans
        ((PresheafOfModules.map_comp_apply Y.obj g h _).trans ?_)
      exact (congrArg (fun y => (Y.obj.map h y : Y.obj.obj k))
        ((liftArrow d F g).choose_spec x).symm).trans
        ((liftArrow d F h).choose_spec _).symm)

private def descend (F : ∀ i, Fiber d i) (h : ∀ i, (f.app i).hom.FaithfullyFlat) : Cart A := by
  refine ⟨liftObj d F, ?_, fun i => (F i).fp⟩
  intro i j g
  have hb : Base (B.map g).hom (fun x => Y.obj.map g x : Y.obj.obj i → Y.obj.obj j) :=
    (base_iff _ _).mpr (Y.property.1 g)
  apply cancel_base (h j) (liftArrow d F g).choose (F j).base
  rw [funext (liftArrow d F g).choose_spec]
  exact (F i).base.comp hb (congrArg CommRingCat.Hom.hom (f.naturality g).symm)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Effective descent
simultaneously in all orders. This also descends the cartesian condition
for each transition, without requiring that transition to be flat. -/
theorem Compatible.effective (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    ∃ X : Cart A, Nonempty (Realizes d X) := by
  choose L a hl ha hi hr using fun i => (d.coact i).effective (h i) (Y.property.2 i)
  let F (i) : Fiber d i := ⟨L i, a i, hl i, ha i, hi i, hr i⟩
  exact ⟨descend d F h, ⟨⟨⟨a, ha, fun g x => ((liftArrow d F g).choose_spec x).symm⟩,
    hi, hr⟩⟩⟩

variable {d} {e : Compatible f Z} (a : Realizes d X) (b : Realizes e W)

/-- A map of the extended systems descends uniquely if it carries
compatible sections to compatible sections. -/
theorem Realizes.descendMap (r : Y ⟶ Z) (h : ∀ i x, (d.coact i).Fixed x →
    (e.coact i).Fixed (r.hom.app i x)) : ∃! l : X ⟶ W, Move.Square a.move b.move l r := by
  have step (i) : ∃ u : X.obj.obj i ⟶ W.obj.obj i, ∀ x,
      b.move.app i (u x) = r.hom.app i (a.move.app i x) := by
    refine liftMap (p := RingHom.id (A.obj i)) (b.move.base i) (b.inj i)
      (fun x => r.hom.app i (a.move.app i x)) ?_ ?_ ?_
    · intro x
      exact (b.range i _).mpr (h i _ ((a.range i _).mp ⟨x, rfl⟩))
    · intro x y
      rw [add (a.move.base i)]
      exact (r.hom.app i).hom.map_add _ _
    · intro t x
      rw [smul (a.move.base i)]
      exact (r.hom.app i).hom.map_smul _ _
  choose u hu using step
  let l : X ⟶ W := ObjectProperty.homMk {
    app := u
    naturality := by
      intro i j g
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => b.inj j ?_
      exact (hu j _).trans ((congrArg (r.hom.app j) (a.move.nat g x).symm).trans
        ((PresheafOfModules.naturality_apply r.hom g _).trans
          ((congrArg (fun y => (Z.obj.map g y : Z.obj.obj j)) (hu i x).symm).trans
            (b.move.nat g _)))) }
  refine ⟨l, fun i x => (hu i x).symm, ?_⟩
  intro k hk
  exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x => b.inj i ((hk i x).symm.trans (hu i x).symm)))

private def Realizes.pre (a : Realizes d X) (u : W ≅ X) : Realizes d W := by
  let v (i) := ((finiteCartesian A).ι ⋙
    PresheafOfModules.evaluation (A ⋙ forget₂ _ RingCat) i).mapIso u
  refine { move := ⟨fun i x => a.move.app i (u.hom.hom.app i x), ?_, ?_⟩,
           inj := fun i => (a.inj i).comp (v i).toLinearEquiv.injective,
           range := ?_ }
  · intro i
    obtain ⟨k, hk⟩ := a.move.base i
    refine ⟨(extendScalars (f.app i).hom).mapIso (v i) ≪≫ k, fun x => ?_⟩
    exact (congrArg k.hom (Step.map_gen (f.app i).hom (v i).hom x)).trans (hk _)
  · intro i j g x
    exact (a.move.nat g _).trans (congrArg (a.move.app j)
      (PresheafOfModules.naturality_apply u.hom.hom g x).symm)
  · intro i x
    rw [← a.range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := (v i).toLinearEquiv.surjective y
      exact ⟨z, congrArg (a.move.app i) hz⟩

end

section
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ

variable (U : Sm) (V : generatingSets U.obj)

/-- Evaluate a completed crystal on the fixed presentation at all
finite orders, keeping the simplicial maps and all reduction morphisms. -/
@[expose] def orders : HatCrys (smoothSpec.obj (op U)) ⥤
    Cart (systemRings (diagonalTower U V)) :=
  evalList U V ⋙ (reduceTo (diagonalTower U V)
    (diagonalTower_surj U V) (diagonalTower_nil U V)).functor

private theorem comp_equiv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) [F.IsEquivalence] (G : D ≌ E) : (F ⋙ G.functor).IsEquivalence :=
  inferInstance

theorem orders_isEquivalence : (orders U V).IsEquivalence := by
  have := evalList_isEquivalence U V
  exact comp_equiv (evalList U V)
    (reduceTo (diagonalTower U V) (diagonalTower_surj U V) (diagonalTower_nil U V))

variable {B : (SimplexCategory × J)ᵒᵖᵒᵖ ⥤ CommRingCat.{0}}
  {f : systemRings (diagonalTower U V) ⟶ B} {Y Z : Cart B}

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96–97. Pass from
faithfully flat descent data at all finite orders to a completed crystal. -/
theorem complete (d : Compatible f Y) (h : ∀ i, (f.app i).hom.FaithfullyFlat) :
    ∃ M : HatCrys (smoothSpec.obj (op U)), Nonempty (Realizes d ((orders U V).obj M)) := by
  obtain ⟨X, ⟨a⟩⟩ := d.effective h
  have := orders_isEquivalence U V
  exact ⟨_, ⟨a.pre ((orders U V).objObjPreimageIso X)⟩⟩

/-- Descent of maps between the completed crystals is also effective
and unique. -/
theorem completeMap {d : Compatible f Y} {e : Compatible f Z}
    {M N : HatCrys (smoothSpec.obj (op U))}
    (a : Realizes d ((orders U V).obj M)) (b : Realizes e ((orders U V).obj N))
    (r : Y ⟶ Z) (h : ∀ i x, (d.coact i).Fixed x → (e.coact i).Fixed (r.hom.app i x)) :
    ∃! l : M ⟶ N, Move.Square a.move b.move ((orders U V).map l) r := by
  have := orders_isEquivalence U V
  obtain ⟨l, hl, hu⟩ := a.descendMap b r h
  obtain ⟨k, rfl⟩ := (orders U V).map_surjective l
  exact ⟨k, hl, fun _ hw => (orders U V).map_injective (hu _ hw)⟩

end

end Masullo.Complete.Crystals.EtaleDescent
