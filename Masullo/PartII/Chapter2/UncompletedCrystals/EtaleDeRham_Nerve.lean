module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Transport
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Coefficients

/-! # The diagram of ordinary crystalline de Rham complexes

At each chart, simplex and precision, evaluate on the corresponding PD
thickening with the tautological list of variables. The comparison of
coefficient modules is horizontal and therefore acts on the whole complex.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

@[expose] public def T (i : Grid) := obj i.1.1 i.1.2 (ofDual i.2)

@[expose] public def point (i : Grid) : Test N k i.1.1 (T f i) where
  a := i.1.2
  r := (ofDual i.2).succPNat
  x j v := var i.1.1 i.1.2 (ofDual i.2) (j,v)
  lifts j v := var_aug _ _ _ _
  map := PDCoefficients.reduce f N k i
  eval := by
    let := (chartScalars f i.1.1.U).toAlgebra
    refine ⟨.mk' (cut_dp (D i.1.1 i.1.2).object (ofDual i.2)), ?_, fun _ => rfl⟩
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun v => ?_)
    · exact (MvPolynomial.eval₂Hom_C (AffineEvaluation.scalar i.1.1 (T f i)) (var i.1.1 i.1.2 (ofDual i.2)) z).symm
    · exact (MvPolynomial.eval₂Hom_X' (AffineEvaluation.scalar i.1.1 (T f i)) (var i.1.1 i.1.2 (ofDual i.2)) v).symm

variable {i j l : (Chart f × SimplexCategory) × ℕᵒᵈ}

@[expose] public def ring (g : i ⟶ j) : (T f i).B →+* (T f j).B :=
  (etaleFactorialMap_exists f g).choose

public theorem on_generators (g : i ⟶ j) :
    (T f i).B.dividedPowers.IsDPMorphism (T f j).B.dividedPowers (ring f g) ∧
    (∀ z, ring f g (sc i.1.1 i.1.2 (ofDual i.2) z) = sc j.1.1 j.1.2 (ofDual j.2) z) ∧
    ∀ v, ring f g (var i.1.1 i.1.2 (ofDual i.2) v) =
      var j.1.1 j.1.2 (ofDual j.2) (Chart.substitute g.1.1 g.1.2 v) := by
  obtain ⟨q,hq,hc,hx,hm⟩ := (etalePDMap_exists f g.1).choose_spec
  let p := project i.1.1 i.1.2 (ofDual i.2)
  let r := project j.1.1 j.1.2 (ofDual j.2)
  have e : (ring f g).comp p = r.comp q := by
    refine RingHom.ext fun z => ?_
    have H := (etaleFactorialMap_exists f g).choose_spec.1
      ((pdSystem (D i.1.1 i.1.2).object.dividedPowers).of z)
    exact H.trans (congrArg (etaleFactorialProj f j) (RingHom.congr_fun hm _))
  refine ⟨DividedPowers.IsDPMorphism.of_comp _ _ _ p (ring f g) rfl (cut_dp _ _) ?_,
    fun z => (RingHom.congr_fun e _).trans (congrArg r (hc z)),
    fun v => (RingHom.congr_fun e _).trans (congrArg r (hx v))⟩
  have hp : (D i.1.1 i.1.2).object.dividedPowers.IsDPMorphism (T f j).B.dividedPowers
      (r.comp q) := (cut_dp (D j.1.1 j.1.2).object (ofDual j.2)).comp _ hq
  exact Eq.mpr (congrArg (fun w => (D i.1.1 i.1.2).object.dividedPowers.IsDPMorphism
    (T f j).B.dividedPowers w) e) hp

@[expose] public def alg (g : i ⟶ j) : (T f i).B →ₐ[botDPRing S₀] (T f j).B :=
  { ring f g with commutes' := (on_generators f g).2.1 }

public theorem step (g : i ⟶ j) : (point f N k j).r ≤ (point f N k i).r :=
  Nat.succ_le_succ (leOfHom g.2)

public theorem respects (g : i ⟶ j) :
    ∀ x (v : i.1.1.V), (point f N k j).x (g.1.2.toOrderHom x)
      ⟨g.1.1.base.left.unop v.val, g.1.1.labels _ v.property⟩ =
        alg f g ((point f N k i).x x v) :=
  fun x v => ((on_generators f g).2.2 (x,v)).symm

variable (F : (IsFacCrystal f N k).FullSubcategory)

public def sections (g : i ⟶ j) : (E F i.1.1).value (T f i) →ₛₗ[ring f g]
    (E F j.1.1).value (T f j) :=
  (TransportTests.compare F (point f N k i) (point f N k j) g.1.1 g.1.2 (step f N k g)
    (alg f g) (on_generators f g).1 (respects f N k g)).choose

public theorem sections_ev (g : i ⟶ j) (m) :
    sections f N k F g (ev F (point f N k i) m) = ev F (point f N k j)
      (along F (point f N k i) (point f N k j) g.1.1 g.1.2 (step f N k g) m) :=
  (TransportTests.compare F (point f N k i) (point f N k j) g.1.1 g.1.2 (step f N k g)
    (alg f g) (on_generators f g).1 (respects f N k g)).choose_spec m

public theorem onto (i : Grid) : Function.Surjective (ev F (point f N k i)) :=
  ev_surj F _ (PDCoefficients.reduce_surj f N k i)

public theorem ring_id (i : Grid) (x : (T f i).B) : ring f (𝟙 i) x = x :=
  ConcreteCategory.congr_hom ((etaleFactorialPD f).map_id (op (op i))) x

public theorem ring_comp (g : i ⟶ j) (h : j ⟶ l) (x : (T f i).B) :
    ring f (g ≫ h) x = ring f h (ring f g x) :=
  ConcreteCategory.congr_hom ((etaleFactorialPD f).map_comp g.op.op h.op.op) x

public theorem sections_id (i : Grid) (x) : sections f N k F (𝟙 i) x = x := by
  obtain ⟨z,rfl⟩ := onto f N k F i x
  exact (sections_ev f N k F _ z).trans (congrArg (ev F (point f N k i)) (along_id F _ z))

public theorem sections_comp (g : i ⟶ j) (h : j ⟶ l) (x) :
    sections f N k F (g ≫ h) x = sections f N k F h (sections f N k F g x) := by
  obtain ⟨z,rfl⟩ := onto f N k F i x
  rw [sections_ev, sections_ev, sections_ev]
  exact congrArg (ev F (point f N k l))
    (along_comp F (point f N k i) (point f N k j) (point f N k l)
      g.1.1 g.1.2 (step f N k g) h.1.1 h.1.2 (step f N k h) z).symm

@[expose] public def forms (i : Grid) : CochainComplex (ModuleCat.{u} S₀) ℕ :=
  (E F i.1.1).deRhamComplex (T f i)

@[expose] public def word (i : Grid) {p : ℕ} (m : (E F i.1.1).value (T f i))
    (v : Fin p → (T f i).B) : (forms f N k F i).X p :=
  Slot.word (E F i.1.1) (T f i) m v

public theorem ext {p : ℕ} {M : ModuleCat.{u} S₀} {r s : (forms f N k F i).X p ⟶ M}
    (h : ∀ m v, r (word f N k F i m v) = s (word f N k F i m v)) : r = s :=
  FactorialForms.form_ext (E F i.1.1) (T f i) p h

public theorem map_exists (g : i ⟶ j) :
    ∃ r : forms f N k F i ⟶ forms f N k F j, ∀ (p : ℕ) m (v : Fin p → (T f i).B),
      r.f p (word f N k F i m v) = word f N k F j (sections f N k F g m) (ring f g ∘ v) :=
  FactorialForms.drMap (X := T f i) (Y := T f j) _ _ (alg f g) (on_generators f g).1
    (sections f N k F g)
    (horizontalAt (point f N k i) (point f N k j) g.1.1 g.1.2 (step f N k g)
      (alg f g) (on_generators f g).1 (respects f N k g) F (PDCoefficients.reduce_surj f N k i)
      (sections f N k F g) (sections_ev f N k F g))

@[expose] public def diagram : (Grid) ⥤ CochainComplex (ModuleCat.{u} S₀) ℕ where
  obj i := forms f N k F i
  map g := (map_exists f N k F g).choose
  map_id i := by
    apply HomologicalComplex.hom_ext
    intro p
    apply ext f N k F
    intro m v
    exact ((map_exists f N k F (𝟙 i)).choose_spec p m v).trans
      (congrArg₂ (word f N k F i) (sections_id f N k F i m) (funext fun a => ring_id f i (v a)))
  map_comp {i j l} g h := by
    apply HomologicalComplex.hom_ext
    intro p
    apply ext f N k F
    intro m v
    refine ((map_exists f N k F (g ≫ h)).choose_spec p m v).trans ?_
    symm
    refine (congrArg ((map_exists f N k F h).choose.f p)
      ((map_exists f N k F g).choose_spec p m v)).trans ?_
    exact ((map_exists f N k F h).choose_spec p _ _).trans
      (congrArg₂ (word f N k F l) (sections_comp f N k F g h m).symm
        (funext fun a => (ring_comp f g h (v a)).symm))

public theorem map_word (g : i ⟶ j) (p : ℕ) m (v : Fin p → (T f i).B) :
    ((diagram f N k F).map g).f p (word f N k F i m v) =
      word f N k F j (sections f N k F g m) (ring f g ∘ v) :=
  (map_exists f N k F g).choose_spec p m v

end Masullo.PartII.Chapter2.PDNerve
