module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SequentialPoints
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PdLifts
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PdColumns_Imports

/-! # Computing the columns for tuples of lifts

Every tuple determines a unique map out of the PD envelope. For each
factorial quotient, the universal tuple represents a subfunctor. These
exhaust the tuples since the PD thickening satisfies a factorial bound.
The maps on completions are evaluated at any sufficiently high residue.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.PdLifts

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open scoped Pointwise Simplicial
open ClassicalCech
local notation "Sm" => smoothRings.FullSubcategory
local notation "Zpd" => Crystalline.botDPRing ℤ
local notation "M" => Thickening.structureModules
local notation "S(" D ")" => pdSystem (DividedPowerRing.dividedPowers D)
local notation "Tu(" A "," n "," T ")" => LiftCech.Tuple liftPoints A n T

private theorem botCompatible {A B : DividedPowerRing.{0}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

private def quotient (D : DividedPowerRing.{0}) (n : ℕ) : DividedPowerRing.{0} :=
  .of (D ⧸ (S(D)).level n) _ (pdProjection_dividedPowers D n).choose

private def residue (D : DividedPowerRing.{0}) (n : ℕ) : D ⟶ quotient D n :=
  DividedPowers.DPMorphism.mk' (pdProjection_dividedPowers D n).choose_spec.1

private theorem zero_level (D : DividedPowerRing.{0}) (n : ℕ) :
    (S(quotient D n)).level n = ⊥ := (pdProjection_dividedPowers D n).choose_spec.2.2

/-- Use the quotient by the entire PD ideal as the closed ring. -/
private def test (D : DividedPowerRing.{0}) (n : ℕ) : Thickening :=
  let Q := quotient D n
  { R := CommRingCat.of (Q ⧸ Q.ideal)
    D :=
      { B := Q
        alg := inferInstanceAs (Algebra ℤ Q)
        compatible := botCompatible _ rfl
        augmentation := (Ideal.Quotient.mk Q.ideal).toIntAlgHom
        surjective := Ideal.Quotient.mk_surjective
        ker_eq := Ideal.mk_ker
        bounded := ⟨⟨(n+1).factorial, Nat.factorial_pos _⟩, ⟨n+1, by omega⟩,
          bot_unique (((S(Q)).anti (Nat.le_succ n)).trans (zero_level D n).le)⟩ } }

private def zalg {R S : Type} [CommRing R] [CommRing S] [Algebra Zpd R] [Algebra Zpd S]
    (f : R →+* S) : R →ₐ[Zpd] S where
  __ := f
  commutes' n := by
    have hh : f.comp (algebraMap Zpd R) = algebraMap Zpd S :=
      @Subsingleton.elim (ℤ →+* S) _ _ _
    exact RingHom.congr_fun hh n

private def fromTest {D : DividedPowerRing.{0}} {n : ℕ} {T : Thickening}
    (f : quotient D n ⟶ T.D.B) : test D n ⟶ T where
  ring := zalg f.toRingHom
  pd := f.isDPMorphism
  base := CommRingCat.ofHom (Ideal.Quotient.lift _ (T.D.augmentation.toRingHom.comp f.toRingHom)
    (fun _ hx => RingHom.mem_ker.mp ((T.D.ker_eq.ge)
      (f.isDPMorphism.1 (Ideal.mem_map_of_mem _ hx)))))
  aug _ := rfl

private def ringMap {T U : Thickening} (f : T ⟶ U) : T.D.B ⟶ U.D.B :=
  DividedPowers.DPMorphism.mk' (Thickening.Hom.pd f)

private theorem thick_ext {T U : Thickening} {f g : T ⟶ U} (e : ringMap f = ringMap g) :
    f = g := by
  have h (x : T.D.B) : (Thickening.Hom.ring f) x = (Thickening.Hom.ring g) x :=
    congrArg (fun t : T.D.B ⟶ U.D.B => t x) e
  refine Thickening.Hom.ext ?_ (AlgHom.ext h)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := T.D.surjective x
  exact (Thickening.Hom.aug f y).symm.trans
    ((congrArg U.D.augmentation (h y)).trans (Thickening.Hom.aug g y))

private theorem fits (T : Thickening) : ∃ n, (S(T.D.B)).level n = ⊥ := by
  obtain ⟨m,n,h⟩ := T.D.bounded
  exact ⟨(max m n).val, factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h⟩

private def descendPD {D : DividedPowerRing.{0}} {n : ℕ} {B : DividedPowerRing.{0}}
    (f : D ⟶ B) (h : (S(B)).level n = ⊥) : quotient D n ⟶ B :=
  let g := Ideal.Quotient.lift ((S(D)).level n) f.toRingHom (fun _ hx =>
    Ideal.mem_bot.mp (h.le (pd_le f.isDPMorphism n hx)))
  DividedPowers.DPMorphism.mk' (DividedPowers.IsDPMorphism.of_comp D.dividedPowers
    (quotient D n).dividedPowers B.dividedPowers (Ideal.Quotient.mk ((S(D)).level n)) g
    rfl (pdProjection_dividedPowers D n).choose_spec.1 f.isDPMorphism)

private def down (D : DividedPowerRing.{0}) (n : ℕ) : test D (n+1) ⟶ test D n :=
  fromTest (descendPD (residue D n) (bot_unique (((S(quotient D n)).anti (Nat.le_succ n)).trans
    (zero_level D n).le)))

variable {A B : Sm} {p q : ℕ} {T U : Thickening}

private def entry (x : Tu(A,p,T)) (i : Fin (p+1)) : A.obj →+* T.D.B :=
  (Thickening.Hom.ring (x.lift i)).toRingHom

private theorem exists_classify (x : Tu(A,p,T)) :
    ∃ t : (envelope A p).object ⟶ T.D.B, ∀ i a, t (vertex A i a) = entry x i a := by
  apply exists_vertexLift A (vertex_eq_tensorInclusion A)
  intro i j a
  apply Ideal.Quotient.eq.mpr
  rw [← T.D.ker_eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  have h : Thickening.Hom.base (x.lift i) = Thickening.Hom.base (x.lift j) :=
    Spec.map_injective ((x.fac i).trans (x.fac j).symm)
  exact (Thickening.Hom.aug (x.lift i) a).trans ((congrArg (fun g : A.obj ⟶ T.R =>
    g.hom a) h).trans (Thickening.Hom.aug (x.lift j) a).symm)

private def classify (x : Tu(A,p,T)) : (envelope A p).object ⟶ T.D.B :=
  (exists_classify x).choose

private theorem on_vertex (x : Tu(A,p,T)) (i) (a) :
    classify x (vertex A i a) = entry x i a :=
  (exists_classify x).choose_spec i a

private theorem classify_push (x : Tu(A,p,T)) (f : T ⟶ U) :
    classify (x.push f) = classify x ≫ ringMap f := by
  apply vertex_ext
  intro i a
  exact (on_vertex _ i a).trans (congrArg (ringMap f) (on_vertex x i a)).symm

private theorem classify_injective (x y : Tu(A,p,T)) (e : classify x = classify y) : x = y := by
  have lift (i : Fin (p+1)) : x.lift i = y.lift i := by
    apply thick_ext
    apply DividedPowers.DPMorphism.ext
    funext a
    exact (on_vertex x i a).symm.trans
      ((congrArg (fun f : (envelope A p).object ⟶ T.D.B => f (vertex A i a)) e).trans
        (on_vertex y i a))
  refine LiftCech.Tuple.ext ?_ lift
  exact (x.fac 0).symm.trans ((congrArg ((liftPointMap A).app T) (lift 0)).trans (y.fac 0))

private theorem trivial_pd {B C : DividedPowerRing.{0}} (f : B →+* C) (h : B.ideal = ⊥) :
    B.dividedPowers.IsDPMorphism C.dividedPowers f :=
  DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)

private def liftOf (A : Sm) (T : Thickening) (f : A.obj →+* T.D.B) :
    trivialThickening.obj A ⟶ T where
  base := CommRingCat.ofHom (T.D.augmentation.toRingHom.comp f)
  ring := zalg f
  pd := trivial_pd (B := (trivialThickening.obj A).D.B) f rfl
  aug _ := rfl

private def universal (A : Sm) (p n : ℕ) :
    Tu(A,p,test (envelope A p).object n) := by
  let D := (envelope A p).object
  let Q := quotient D n
  let f := residue D n
  let v := fun i : Fin (p+1) => f.toRingHom.comp (vertex A i)
  let g := fun i => liftOf A (test D n) (v i)
  refine ⟨Spec.map (Thickening.Hom.base (g 0)), g, fun i => ?_⟩
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  apply Ideal.Quotient.eq.mpr
  change f.toRingHom (vertex A i a) - f.toRingHom (vertex A (0 : Fin (p+1)) a) ∈ Q.ideal
  rw [← map_sub]
  exact f.isDPMorphism.1 (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (vertex_mod i 0 a)))

private theorem universal_maps (A : Sm) (p n : ℕ) :
    classify (universal A p n) = residue (envelope A p).object n := by
  apply vertex_ext
  exact fun i a => on_vertex _ i a

private theorem residue_cancel {D : DividedPowerRing.{0}} {n : ℕ}
    {B : DividedPowerRing.{0}} (f g : quotient D n ⟶ B)
    (h : residue D n ≫ f = residue D n ≫ g) : f = g := by
  apply DividedPowers.DPMorphism.ext
  funext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (show D ⧸ (S(D)).level n from x)
  exact congrArg (fun k : D ⟶ B => k a) h

/-- The factorial quotient represents tuples whose classifying map factors through it. -/
private def stages (A : Sm) (p : ℕ) : SequentialPoints.Stages (LiftCech.points liftPoints A p) where
  X := test (envelope A p).object
  u := universal A p
  step := down (envelope A p).object
  inj n T f g h := by
    apply thick_ext
    have e : (universal A p n).push f = (universal A p n).push g := h
    have he := congrArg classify e
    rw [classify_push, classify_push, universal_maps] at he
    exact residue_cancel (D := (envelope A p).object) (n := n) _ _ he
  fac n := by
    apply classify_injective
    change classify ((universal A p (n+1)).push _) = classify (universal A p n)
    rw [classify_push, universal_maps, universal_maps]
    rfl
  covers T y := by
    obtain ⟨n, hn⟩ := fits T
    let f := fromTest (descendPD (classify y) hn)
    refine ⟨n, f, classify_injective _ _ ?_⟩
    change classify ((universal A p n).push f) = classify y
    rw [classify_push, universal_maps]
    rfl

section Evaluation

variable {D E : DividedPowerRing.{0}}

private def evaluatePD (f : D ⟶ T.D.B) : complete D →+* T.D.B :=
  (descendPD f (fits T).choose_spec).toRingHom.comp (pdProjection D (fits T).choose)

private theorem reduce_val (z : complete D) (m n : ℕ) (h : m ≤ n) (a : D)
    (ha : z.val n = Ideal.Quotient.mk _ a) : z.val m = Ideal.Quotient.mk _ a := by
  rw [← (S(D)).compat z h, ha, Ideal.Quotient.factor_mk]

private theorem evaluatePD_val (f : D ⟶ T.D.B) (z : complete D)
    (n : ℕ) (hn : (fits T).choose ≤ n) (a : D)
    (ha : z.val n = Ideal.Quotient.mk _ a) : evaluatePD (T := T) f z = f a := by
  exact congrArg (descendPD f (fits T).choose_spec).toRingHom
    ((pdProjection_apply D _ z).trans (reduce_val z _ n hn a ha))

private theorem evaluatePD_comp (f : D ⟶ E) (g : E ⟶ T.D.B) (z : complete D) :
    evaluatePD (T := T) g (completeMap f z) = evaluatePD (T := T) (f ≫ g) z := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (fits T).choose)
  exact (evaluatePD_val (T := T) g _ _ le_rfl (f a)
    (completeMap_val f z _ a ha.symm)).trans
    (evaluatePD_val (T := T) (f ≫ g) _ _ le_rfl a ha.symm).symm

private theorem evaluatePD_post (f : D ⟶ T.D.B) (g : T ⟶ U) (z : complete D) :
    evaluatePD (T := U) (f ≫ ringMap g) z =
      ringMap g (evaluatePD (T := T) f z) := by
  let n := max (fits T).choose (fits U).choose
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val n)
  exact (evaluatePD_val (T := U) (f ≫ ringMap g) z n (le_max_right _ _) a ha.symm).trans
    (congrArg (ringMap g) (evaluatePD_val (T := T) f z n (le_max_left _ _) a ha.symm)).symm

private theorem evaluatePD_universal (z : complete D) (n : ℕ) :
    evaluatePD (T := test D n) (residue D n) z = z.val n := by
  let m := max n (fits (test D n)).choose
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val m)
  exact (evaluatePD_val (T := test D n) (residue D n) _ m (le_max_right _ _) a ha.symm).trans
    (reduce_val z n m (le_max_left _ _) a ha.symm).symm

end Evaluation

private def value (x : Tu(A,p,T)) : complete (envelope A p).object →+* T.D.B :=
  evaluatePD (T := T) (classify x)

private theorem value_push (x : Tu(A,p,T)) (f : T ⟶ U) (z : complete (envelope A p).object) :
    value (x.push f) z = ringMap f (value x z) := by
  rw [value, classify_push]
  exact evaluatePD_post (T := T) _ _ _

private theorem value_pull (f : A ⟶ B) (x : Tu(B,p,T)) (z : complete (envelope A p).object) :
    value x (ClassicalCech.map f id z) = value (x.pull f) z := by
  have h : reindex f id ≫ classify x = classify (x.pull f) := by
    apply vertex_ext
    intro i a
    exact (congrArg (classify x) (reindex_vertex f id i a)).trans
      ((on_vertex x i _).trans (on_vertex (x.pull f) i a).symm)
  exact (evaluatePD_comp (T := T) (reindex f id) (classify x) z).trans
    (congrArg (fun g => evaluatePD (T := T) g z) h)

private theorem value_select (u : Fin (p+1) → Fin (q+1)) (x : Tu(A,q,T))
    (z : complete (envelope A p).object) :
    value x (ClassicalCech.map (𝟙 A) u z) = value (x.select u) z := by
  have h : reindex (𝟙 A) u ≫ classify x = classify (x.select u) := by
    apply vertex_ext
    intro i a
    exact (congrArg (classify x) (reindex_vertex (𝟙 A) u i a)).trans
      ((on_vertex x (u i) _).trans (on_vertex (x.select u) i a).symm)
  exact (evaluatePD_comp (T := T) (reindex (𝟙 A) u) (classify x) z).trans
    (congrArg (fun g => evaluatePD (T := T) g z) h)

local notation "upN" => ComplexShape.up ℕ
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "single" => CochainComplex.single₀ BMod
local notation "liftC" => Functor.mapHomologicalComplex liftModules upN
local notation "row" => Functor.mapHomologicalComplex single upN
local notation "P(" A "," p ")" => LiftCech.points liftPoints A p
local notation "coeff" => HomologicalComplex.X (termDiagrams
  (M ⋙ CochainComplex.single₀ (ModuleCat ℤ : Type 1))) 0
local notation "C(" A "," p ")" => Functor.obj (pointComplex (P(A,p))) (coeff)
local notation "V(" A "," p ")" => HomologicalComplex.X (Functor.obj full A) p

private def atZero (A : Sm) (p : ℕ) :
    liftModules.obj (V(A,p)) ⟶ (C(A,p)).X 0 :=
  liftHom _ ((pointCochains (P(A,p)) (coeff)).obj ⦋0⦌)
    { toFun := fun z (_σ : ComposableArrows Thickening 0) x => value x z
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }

private theorem closed (A : Sm) (p : ℕ) :
    atZero A p ≫ (C(A,p)).d 0 1 = 0 := by
  let X := pointCochains (P(A,p)) (coeff)
  have he : atZero A p ≫ X.δ 0 = atZero A p ≫ X.δ 1 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun (σ : ComposableArrows Thickening 1) =>
      funext fun x => ?_)
    have e (i : Fin 2) :
        (show PointCochain (P(A,p)) (coeff) ⦋1⦌ from X.δ i (atZero A p z)) σ x =
          ringMap (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))) (value x z.down) := by
      let u := chainFirst (SimplexCategory.δ i) σ
      let v := chainLast (SimplexCategory.δ i) σ
      have hc : u ≫ v = σ.map (homOfLE (Fin.zero_le (Fin.last 1))) := (σ.map_comp _ _).symm
      exact (congrArg (ringMap v) (value_push x u z.down)).trans
        (congrArg (fun g => ringMap g (value x z.down)) hc)
    exact (e 0).trans (e 1).symm
  exact (congrArg (atZero A p ≫ ·) (cofaceComplex_d_zero X)).trans
    ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr he))

private def column (A : Sm) (p : ℕ) :
    (single).obj (liftModules.obj (V(A,p))) ⟶ C(A,p) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨atZero A p, closed A p⟩

private theorem column_zero (A : Sm) (p : ℕ) : (column A p).f 0 = atZero A p :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem step_val (D : DividedPowerRing.{0}) (n : ℕ)
    (z : D ⧸ (S(D)).level (n+1)) :
    (coeff).map (down D n) z = (S(D)).step n z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

private theorem column_quasiIso (A : Sm) (p : ℕ) : QuasiIso (column A p) := by
  let D := (envelope A p).object
  let π : ∀ n, ↥(V(A,p)) → ↥((coeff).obj ((stages A p).X n)) :=
    fun n z => (show complete D from z).val n
  refine (stages A p).quasiIso (coeff) (column A p) π ?_ ?_ ?_ ?_
  · intro n z
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (show D ⧸ (S(D)).level n from z)
    exact ⟨(S(D)).of a, ha⟩
  · intro x y h
    exact Subtype.ext (funext h)
  · intro x hx
    have hmem : (show ∀ n, D ⧸ (S(D)).level n from x) ∈ (S(D)).limit := by
      rw [System.limit, TauCeti.mem_ringTowerLimit]
      exact fun n => (step_val D n _).symm.trans (hx n)
    exact ⟨(⟨x, hmem⟩ : (S(D)).limit), fun _ => rfl⟩
  · intro z n
    rw [column_zero]
    change value (universal A p n) z.down = _
    rw [value, universal_maps]
    exact evaluatePD_universal (D := D) z.down n

private theorem differential {D : Type*} [Category* D] [Preadditive D] (Z : CosimplicialObject D) (p : ℕ) :
      ((alternatingCofaceMapComplex D).obj Z).d p (p+1) =
      ∑ i : Fin (p+2), (-1 : ℤ) ^ i.val • Z.δ i :=
    CochainComplex.of_d (fun k => Z.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD Z) p

private theorem commute {C V : Type*} [Category* C] [Category* V]
    [Preadditive C] [Preadditive V] (G : C ⥤ V) [G.Additive]
    (X : CosimplicialObject C) (Y : CosimplicialObject V) (p : ℕ)
    (u : G.obj (X.obj ⦋p⦌) ⟶ Y.obj ⦋p⦌) (v : G.obj (X.obj ⦋p+1⦌) ⟶ Y.obj ⦋p+1⦌)
    (h : ∀ i : Fin (p+2), G.map (X.δ i) ≫ v = u ≫ Y.δ i) :
    G.map (((alternatingCofaceMapComplex C).obj X).d p (p+1)) ≫ v =
      u ≫ ((alternatingCofaceMapComplex V).obj Y).d p (p+1) := by
  erw [differential X, differential Y, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [G.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h]
  rfl

open ToricPresentation
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "modules" => (forget₂ (CommAlgCat Sh : Type 1) (AlgCat Sh : Type 1) ⋙
  forget₂ (AlgCat Sh : Type 1) (ModuleCat Sh : Type 1))
local notation "G" => (ModuleCat.restrictScalars (algebraMap ℤ Sh) ⋙ liftModules ⋙ single)
local notation "lifted" => LiftCech.bicomplex liftPoints M

private theorem column_comm (A : Sm) (p : ℕ) :
    ((((full ⋙ liftC) ⋙ row).obj A).d p (p+1)) ≫ column A (p+1) =
      column A p ≫ ((lifted).obj A).d p (p+1) := by
  refine commute (G) (nerve A ⋙ modules) (LiftCech.cells liftPoints M A) p _ _ (fun i => ?_)
  apply HomologicalComplex.from_single_hom_ext
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, column_zero, column_zero,
    CochainComplex.single₀_map_f_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => funext fun x => ?_)
  exact value_select (SimplexCategory.δ i).toOrderHom x z.down

private def columns : (full ⋙ liftC) ⋙ row ⟶ lifted where
  app A := CochainComplex.ofHom (column A) (column_comm A)
  naturality A B f := by
    refine HomologicalComplex.Hom.ext (funext fun p => ?_)
    apply HomologicalComplex.from_single_hom_ext
    change (((CochainComplex.single₀ BMod).map (liftModules.map ((full.map f).f p))) ≫
        column B p).f 0 = (column A p ≫ ((lifted).map f).f p).f 0
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, column_zero, column_zero,
      CochainComplex.single₀_map_f_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => funext fun x => ?_)
    exact value_pull f x z.down

private theorem atVertices : OnVertices columns := by
  intro A a σ y
  have he := evaluatePD_val (T := σ.obj 0) (classify y) (star A 0 a) _ le_rfl
    (vertex A (Fin.last 0) a) rfl
  change (show PointCochain (P(A,0)) (coeff) ⦋0⦌ from
    ((column A 0).f 0) (ULift.up (star A 0 a))) σ y = _
  rw [column_zero]
  exact he.trans (on_vertex y 0 a)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, and GB Remark 6.3.5, p. 42.
Evaluate full PD cochains on all tuples of lifts. Each column is a
quasi-isomorphism by the factorial quotient calculation. -/
public theorem pdLift_columns :
    ∃ t : (full ⋙ liftC) ⋙ row ⟶ lifted, OnVertices t ∧ ∀ A p, QuasiIso ((t.app A).f p) :=
  ⟨columns, atVertices, column_quasiIso⟩

end Masullo.Complete.UncompletedCrystalline.PdLifts
