module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Tests
public import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity

/-!
# Flat covers of prism tests

A map of tests is a cover when the underlying map of prisms is faithfully flat. Its label is
arbitrary. Covers are stable under amalgamation, their fibre powers exist, and the values of the
structure sheaf on the fibre powers form an exact complex by faithfully flat descent.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open PrimeComparison CompletedSupplements Masullo.Foundations.PrismaticSite
open AlgebraicTopology
open scoped Simplicial

universe u

section Isomorphisms

variable {p : ℕ} [Fact p.Prime]

theorem faithfullyFlat_of_iso {P Q : BP.{u} p} (e : P ≅ Q) : IsFaithfullyFlat e.hom.hom := by
  have : Module.FaithfullyFlat P.obj.carrier
      ((ModuleCat.restrictScalars e.hom.hom.toRingHom).obj (ModuleCat.of _ Q.obj.carrier)) := by
    have hb : Function.Bijective e.hom.hom.toRingHom :=
      (PrismCat.isIso_iff_bijective e.hom.hom).mp ((bounded.{u} p).ι.mapIso e).isIso_hom
    let l : P.obj.carrier →ₗ[P.obj.carrier]
        ((ModuleCat.restrictScalars e.hom.hom.toRingHom).obj (ModuleCat.of _ Q.obj.carrier)) :=
      { toFun := e.hom.hom.toRingHom
        map_add' := map_add _
        map_smul' := fun a b => map_mul e.hom.hom.toRingHom a b }
    exact Module.FaithfullyFlat.of_linearEquiv _ _ (LinearEquiv.ofBijective l hb).symm
  exact isCompletelyFaithfullyFlatModule_of_faithfullyFlat _

end Isomorphisms

section Rings

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} {f : P ⟶ Q} (N : FlatCechConerve f)

/-- The alternating sum of the faces on the rings of a flat Čech conerve. -/
private def ringD (n : ℕ) (x : (N.obj.right.obj ⦋n⦌).right.obj.carrier) :
    (N.obj.right.obj ⦋n+1⦌).right.obj.carrier :=
  ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val •
    (N.obj.right.map (SimplexCategory.δ j)).right.hom.toRingHom x

private theorem ringD_up (n : ℕ) (x : (N.obj.right.obj ⦋n⦌).right.obj.carrier) :
    (((flatCechComplex (𝟙 P) N).d n (n+1)).hom (ULift.up x)) = ULift.up (ringD N n x) := by
  let F := N.obj.right ⋙ Under.map (𝟙 P) ⋙ testModules P
  have hd : (flatCechComplex (𝟙 P) N).d n (n+1) = AlternatingCofaceMapComplex.objD F n :=
    CochainComplex.of_d (fun n => F.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD F) n
  rw [hd]
  change (∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • F.map (SimplexCategory.δ i)).hom (ULift.up x) = _
  refine (congrArg (fun g : F.obj ⦋n⦌ →ₗ[_] F.obj ⦋n+1⦌ => g (ULift.up x))
    (ModuleCat.hom_sum _ _)).trans ((LinearMap.sum_apply _ _ _).trans ?_)
  apply ULift.ext
  exact map_sum (AddEquiv.ulift (α := (N.obj.right.obj ⦋n+1⦌).right.obj.carrier)) _ _

private theorem aug_up (x : P.obj.carrier) : (flatCechAug (𝟙 P) N).hom (ULift.up x) =
    ULift.up ((N.obj.right.obj ⦋0⦌).hom.hom.toRingHom x) := by
  have key (T : Under P) (φ : Under.mk (𝟙 P) ⟶ T) (x : P.obj.carrier) :
      φ.right.hom.toRingHom x = T.hom.hom.toRingHom x := by
    have h : φ.right = T.hom := (Category.id_comp _).symm.trans (Under.w φ)
    exact congrArg (fun k : P ⟶ T.right => k.hom.toRingHom x) h
  refine (congrArg ULift.up (key _ _ x)).trans ?_
  exact congrArg (fun k : P ⟶ (N.obj.right.obj ⦋0⦌).right => ULift.up (k.hom.toRingHom x))
    (Category.id_comp (N.obj.right.obj ⦋0⦌).hom)

private theorem ring_injective :
    Function.Injective (N.obj.right.obj ⦋0⦌).hom.hom.toRingHom := by
  intro x y h
  have h' := (ModuleCat.mono_iff_injective _).mp (flatCechConerve_exact (𝟙 P) N).1
    (a₁ := ULift.up x) (a₂ := ULift.up y) ((aug_up N x).trans ((congrArg ULift.up h).trans
      (aug_up N y).symm))
  exact congrArg ULift.down h'

private theorem ring_exact_zero (y : (N.obj.right.obj ⦋0⦌).right.obj.carrier)
    (h : ringD N 0 y = 0) : ∃ x, (N.obj.right.obj ⦋0⦌).hom.hom.toRingHom x = y := by
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp (flatCechConerve_exact (𝟙 P) N).2.1
    (ULift.up y) ((ringD_up N 0 y).trans (congrArg ULift.up h))
  exact ⟨x.down, congrArg ULift.down ((aug_up N x.down).symm.trans hx)⟩

private theorem ring_exact_succ (n : ℕ) (y : (N.obj.right.obj ⦋n+1⦌).right.obj.carrier)
    (h : ringD N (n+1) y = 0) : ∃ x, ringD N n x = y := by
  have e := (flatCechConerve_exact (𝟙 P) N).2.2 n
  rw [HomologicalComplex.exactAt_iff' _ n _ (n + 2)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
      ShortComplex.moduleCat_exact_iff] at e
  obtain ⟨x, hx⟩ := e (ULift.up y) ((ringD_up N (n+1) y).trans (congrArg ULift.up h))
  exact ⟨x.down, congrArg ULift.down ((ringD_up N n x.down).symm.trans hx)⟩

end Rings

section Covers

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

/-- The prime of the covers. -/
local instance instPrimeFibreCovers : Fact p.val.Prime := ⟨p.property⟩

variable (f N p) in
/-- A cover of tests is a map whose underlying map of prisms is faithfully flat. -/
@[expose] def flatCover : MorphismProperty (PrismTest f N p) :=
  fun _ _ g => IsFaithfullyFlat (bareMap g).hom

theorem flatCover_isCovering : IsCovering (flatCover f N p) where
  id_mem t := by
    change IsFaithfullyFlat (bareMap (𝟙 t)).hom
    rw [bareMap_id]
    exact isFaithfullyFlat_id _
  comp_mem g h hg hh := by
    change IsFaithfullyFlat (bareMap (g ≫ h)).hom
    rw [bareMap_comp]
    exact isFaithfullyFlat_comp _ _ hg hh
  push {t t' s} g h hg := by
    obtain ⟨D, b, c, sq, hc⟩ := exists_completedPushout (bareMap g) (bareMap h) hg
    let S : Fin 2 → PrismTest f N p := Fin.cases t' fun _ => s
    let l : ∀ i, t ⟶ S i := Fin.cases g fun _ => h
    let d : ∀ i, bare (S i) ⟶ D := Fin.cases b fun _ => c
    obtain ⟨M⟩ := amalgam_nonempty t S l (C := D) (c := d) (by
      have e (i) : bareMap (l i) ≫ d i = bareMap g ≫ b := by
        refine Fin.cases rfl (fun _ => sq.w.symm) i
      exact fun i j => (e i).trans (e j).symm)
    refine ⟨M.test, M.leg 1, M.leg 0, ?_, M.base 0 1⟩
    change IsFaithfullyFlat (bareMap (M.leg 1)).hom
    rw [M.bare_leg]
    exact isFaithfullyFlat_comp _ _ hc (faithfullyFlat_of_iso M.iso)

section Powers

variable {t t' : PrismTest f N p} (g : t ⟶ t') (K : FlatCechConerve (bareMap g))

private def leg (a : SimplexCategory) (i : Fin (a.len+1)) :
    bare t' ⟶ (K.obj.right.obj a).right :=
  (K.zero_iso.inv ≫ K.obj.right.map (SimplexCategory.const ⦋0⦌ a i)).right

private theorem leg_base (a : SimplexCategory) (i : Fin (a.len+1)) :
    bareMap g ≫ leg g K a i = (K.obj.right.obj a).hom :=
  Under.w (K.zero_iso.inv ≫ K.obj.right.map (SimplexCategory.const ⦋0⦌ a i))

private theorem leg_map {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1)) :
    leg g K a i ≫ (K.obj.right.map θ).right = leg g K b (θ.toOrderHom i) := by
  have h : (K.zero_iso.inv ≫ K.obj.right.map (SimplexCategory.const ⦋0⦌ a i)) ≫
      K.obj.right.map θ =
      K.zero_iso.inv ≫ K.obj.right.map (SimplexCategory.const ⦋0⦌ b (θ.toOrderHom i)) := by
    rw [Category.assoc, ← Functor.map_comp, SimplexCategory.const_comp]
  exact congrArg (fun k => CommaMorphism.right k) h

private theorem leg_ext {a : SimplexCategory} {R : BP.{u} p.val}
    {γ γ' : (K.obj.right.obj a).right ⟶ R} (h : ∀ i, leg g K a i ≫ γ = leg g K a i ≫ γ') :
    γ = γ' := by
  let b := (K.obj.right.obj a).hom ≫ γ
  have hb : (K.obj.right.obj a).hom ≫ γ' = b := by
    rw [← leg_base g K a 0, Category.assoc, ← h 0, ← Category.assoc, leg_base]
  let l : K.obj.right.obj a ⟶ Under.mk b := Under.homMk γ rfl
  let l' : K.obj.right.obj a ⟶ Under.mk b := Under.homMk γ' hb
  have e : l = l' := Cofan.IsColimit.hom_ext (K.isCoproduct a.len) _ _ fun i =>
    Under.UnderMorphism.ext (h i)
  exact congrArg (fun k => CommaMorphism.right k) e

private theorem leg_desc {a : SimplexCategory} {R : BP.{u} p.val}
    (δ : Fin (a.len+1) → (bare t' ⟶ R)) (h : ∀ i j, bareMap g ≫ δ i = bareMap g ≫ δ j) :
    ∃ γ : (K.obj.right.obj a).right ⟶ R, ∀ i, leg g K a i ≫ γ = δ i := by
  let m (i) : Under.mk (bareMap g) ⟶ Under.mk (bareMap g ≫ δ 0) := Under.homMk (δ i) (h i 0)
  refine ⟨(Cofan.IsColimit.desc (K.isCoproduct a.len) m).right, fun i => ?_⟩
  exact congrArg (fun k => CommaMorphism.right k) (Cofan.IsColimit.fac (K.isCoproduct a.len) m i)

private theorem power_map
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a))
    {a b : SimplexCategory} (θ : a ⟶ b) :
    ∃ w : (M a).test ⟶ (M b).test, (∀ i, (M a).leg i ≫ w = (M b).leg (θ.toOrderHom i)) ∧
      (M a).iso.hom ≫ bareMap w = (K.obj.right.map θ).right ≫ (M b).iso.hom := by
  refine (M a).desc (M b).test (fun i => (M b).leg (θ.toOrderHom i)) _
    (fun i j => (M b).base _ _) fun i => ?_
  rw [← Category.assoc, leg_map, (M b).bare_leg]

private theorem power_ext
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a))
    {a : SimplexCategory} {r : PrismTest f N p} {w w' : (M a).test ⟶ r}
    (h : ∀ i, (M a).leg i ≫ w = (M a).leg i ≫ w') : w = w' := by
  refine (M a).hom_ext r w w' h (leg_ext g K fun i => ?_)
  rw [← Category.assoc, ← Category.assoc, ← (M a).bare_leg, ← bareMap_comp, ← bareMap_comp, h]

private def powers
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a)) : FibrePowers g where
  power :=
    { obj := fun a => (M a).test
      map := fun θ => (power_map g K M θ).choose
      map_id := fun a => power_ext g K M fun i =>
        ((power_map g K M (𝟙 a)).choose_spec.1 i).trans (Category.comp_id _).symm
      map_comp := fun {a b c} θ η => power_ext g K M fun i => by
        rw [(power_map g K M (θ ≫ η)).choose_spec.1 i, ← Category.assoc,
          (power_map g K M θ).choose_spec.1 i, (power_map g K M η).choose_spec.1]
        rfl }
  vertex a i := (M a).leg i
  vertex_map θ i := (power_map g K M θ).choose_spec.1 i
  base a i j := (M a).base i j
  desc a s h hh := by
    obtain ⟨γ, hγ⟩ := leg_desc g K (fun i => bareMap (h i)) fun i j => by
      rw [← bareMap_comp, ← bareMap_comp, hh i j]
    obtain ⟨w, hw, -⟩ := (M a).desc s h γ hh hγ
    exact ⟨w, hw⟩
  hom_ext a _ _ _ e := power_ext g K M e

private theorem power_bijective
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a)) (a : SimplexCategory) :
    Function.Bijective (M a).iso.hom.hom.toRingHom :=
  (PrismCat.isIso_iff_bijective (M a).iso.hom.hom).mp
    ((bounded.{u} p.val).ι.mapIso (M a).iso).isIso_hom

private theorem power_apply
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a)) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : (K.obj.right.obj a).right.obj.carrier) :
    (PrismTest.Hom.ring ((powers g K M).power.map θ)).hom ((M a).iso.hom.hom.toRingHom x) =
      (M b).iso.hom.hom.toRingHom ((K.obj.right.map θ).right.hom.toRingHom x) := by
  have h := (power_map g K M θ).choose_spec.2
  exact (toRing_comp (M a).iso.hom (bareMap (power_map g K M θ).choose) x).symm.trans
    ((congrArg (fun k : (K.obj.right.obj a).right ⟶ bare (M b).test => k.hom.toRingHom x) h).trans
      (toRing_comp (K.obj.right.map θ).right (M b).iso.hom x))

private theorem power_unit
    (M : ∀ a : SimplexCategory, Amalgam t (fun _ : Fin (a.len+1) => t') (fun _ => g)
      (K.obj.right.obj a).right (leg g K a)) (x : t.ring) :
    (PrismTest.Hom.ring (g ≫ (powers g K M).vertex ⦋0⦌ 0)).hom x =
      (M ⦋0⦌).iso.hom.hom.toRingHom ((K.obj.right.obj ⦋0⦌).hom.hom.toRingHom x) := by
  have h : bareMap (g ≫ (M ⦋0⦌).leg 0) = (K.obj.right.obj ⦋0⦌).hom ≫ (M ⦋0⦌).iso.hom := by
    rw [bareMap_comp, (M ⦋0⦌).bare_leg, ← Category.assoc, leg_base]
  exact (congrArg (fun k : bare t ⟶ bare (M ⦋0⦌).test => k.hom.toRingHom x) h).trans
    (toRing_comp (K.obj.right.obj ⦋0⦌).hom (M ⦋0⦌).iso.hom x)

/-- A cover of tests has fibre powers. The augmented complex of the values of the structure
sheaf, with scalars restricted along any map, is exact. -/
theorem exists_fibrePowers (hg : flatCover f N p g) :
    ∃ c : FibrePowers g, ∀ (Λ : Type (u+1)) [CommRing Λ]
      (D : PrismTest f N p ⥤ ModuleCat.{u+1} Λ) (e : ∀ S, D.obj S ≃+ S.ring)
      (_ : ∀ {S S' : PrismTest f N p} (h : S ⟶ S') (x : D.obj S),
        e S' ((D.map h).hom x) = (PrismTest.Hom.ring h).hom (e S x)), c.Exact D := by
  obtain ⟨K⟩ := exists_flatCechConerve (bareMap g) hg
  let M (a : SimplexCategory) := (amalgam_nonempty t (fun _ : Fin (a.len+1) => t') (fun _ => g)
    (C := (K.obj.right.obj a).right) (c := leg g K a)
    fun i j => (leg_base g K a i).trans (leg_base g K a j).symm).some
  let c := powers g K M
  refine ⟨c, fun Λ _ D e he => ?_⟩
  let r (a : SimplexCategory) : (K.obj.right.obj a).right.obj.carrier →+* (M a).test.ring :=
    (M a).iso.hom.hom.toRingHom
  have hr (a) : Function.Bijective (r a) := power_bijective g K M a
  have h0 (x : D.obj t) : e _ (c.diff D 0 x) =
      r ⦋0⦌ ((K.obj.right.obj ⦋0⦌).hom.hom.toRingHom (e t x)) :=
    (he _ x).trans (power_unit g K M (e t x))
  have h1 (n : ℕ) (y : D.obj (c.power.obj ⦋n⦌)) (z) (hz : e _ y = r ⦋n⦌ z) :
      e _ (c.diff D (n+1) y) = r ⦋n+1⦌ (ringD K n z) := by
    refine (congrArg (e _) (c.diff_succ_apply D n y)).trans ((map_sum (e (c.power.obj ⦋n+1⦌)) _ _).trans
      (Eq.trans ?_ (map_sum (r ⦋n+1⦌) _ _).symm))
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (map_zsmul (e (c.power.obj ⦋n+1⦌)) _ _).trans (Eq.trans ?_ (map_zsmul (r ⦋n+1⦌) _ _).symm)
    refine congrArg ((-1 : ℤ) ^ j.val • ·) ((he _ y).trans ?_)
    exact (congrArg (PrismTest.Hom.ring (c.power.δ j)).hom hz).trans (power_apply g K M _ z)
  have hd (n : ℕ) (y : D.obj (c.power.obj ⦋n⦌)) (z) (hz : e _ y = r ⦋n⦌ z)
      (h : c.diff D (n+1) y = 0) : ringD K n z = 0 :=
    (hr _).1 ((h1 n y z hz).symm.trans ((congrArg (e _) h).trans ((map_zero (e _)).trans
      (map_zero (r ⦋n+1⦌)).symm)))
  refine ⟨fun x y h => (e t).injective (ring_injective K ((hr _).1
    ((h0 x).symm.trans ((congrArg (e _) h).trans (h0 y))))), fun n y hy => ?_⟩
  cases n with
  | zero =>
    obtain ⟨z, hz⟩ := (hr ⦋0⦌).2 (e _ y)
    obtain ⟨x, hx⟩ := ring_exact_zero K z (hd 0 y z hz.symm hy)
    refine ⟨(e t).symm x, (e _).injective ((h0 _).trans ?_)⟩
    exact (congrArg (fun a : t.ring => r ⦋0⦌ ((K.obj.right.obj ⦋0⦌).hom.hom.toRingHom a))
      ((e t).apply_symm_apply x)).trans ((congrArg (r ⦋0⦌) hx).trans hz)
  | succ n =>
    obtain ⟨z, hz⟩ := (hr ⦋n+1⦌).2 (e _ y)
    obtain ⟨x, hx⟩ := ring_exact_succ K n z (hd (n+1) y z hz.symm hy)
    refine ⟨(e (c.power.obj ⦋n⦌)).symm (r _ x), (e _).injective
      ((h1 n _ x ((e _).apply_symm_apply _)).trans ((congrArg (r _) hx).trans hz))⟩

end Powers

end Covers

end Masullo.ADIV.FibreEval
