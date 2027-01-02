module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208, and BS Construction 4.17, p. 42.
The nerve of a weakly initial object is carried to such a nerve by a partial left adjoint. For a
map of prisms f this is applied to the quotient of a pointed test by the kernel of f, which is
the universal pointed test over the target. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.ProjectionBC

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve

universe u

section Reflection

variable {C C' : Type (u + 1)} [SmallCategory C] [SmallCategory C'] (Φ : C' ⥤ C)

/-- The arrow r is universal among the arrows from x to the values of Φ. -/
@[expose] def IsReflection {x : C} {y : C'} (r : x ⟶ Φ.obj y) : Prop :=
  ∀ (z : C') (g : x ⟶ Φ.obj z), ∃! h : y ⟶ z, r ≫ Φ.map h = g

variable {Φ}

theorem IsReflection.hom_ext {x : C} {y z : C'} {r : x ⟶ Φ.obj y} (hr : IsReflection Φ r)
    {h h' : y ⟶ z} (e : r ≫ Φ.map h = r ≫ Φ.map h') : h = h' :=
  (hr z _).unique e rfl

variable {F : SimplexCategory ⥤ C} {y : SimplexCategory → C'}

/-- The operator induced on universal arrows. -/
def reflectMap (r : ∀ a, F.obj a ⟶ Φ.obj (y a))
    (hr : ∀ a, IsReflection Φ (r a)) {a b : SimplexCategory} (θ : a ⟶ b) : y a ⟶ y b :=
  (hr a (y b) (F.map θ ≫ r b)).exists.choose

theorem reflectMap_spec (r : ∀ a, F.obj a ⟶ Φ.obj (y a))
    (hr : ∀ a, IsReflection Φ (r a))
    {a b : SimplexCategory} (θ : a ⟶ b) :
    r a ≫ Φ.map (reflectMap r hr θ) = F.map θ ≫ r b :=
  (hr a (y b) (F.map θ ≫ r b)).exists.choose_spec

/-- The diagram of the targets of the universal arrows. -/
@[expose] def reflectDiagram (r : ∀ a, F.obj a ⟶ Φ.obj (y a))
    (hr : ∀ a, IsReflection Φ (r a)) :
    SimplexCategory ⥤ C' where
  obj := y
  map θ := reflectMap r hr θ
  map_id a := (hr a).hom_ext (by
    rw [reflectMap_spec, F.map_id, Φ.map_id, Category.id_comp, Category.comp_id])
  map_comp {a b c} θ ψ := (hr a).hom_ext (by
    rw [reflectMap_spec, F.map_comp, Φ.map_comp, ← Category.assoc, reflectMap_spec, Category.assoc,
      Category.assoc, reflectMap_spec])

/-- The universal arrows are natural. -/
@[expose] def reflectUnit (r : ∀ a, F.obj a ⟶ Φ.obj (y a))
    (hr : ∀ a, IsReflection Φ (r a)) :
    F ⟶ reflectDiagram r hr ⋙ Φ where
  app := r
  naturality _ _ θ := (reflectMap_spec r hr θ).symm

/-- A partial left adjoint preserves nerves of weakly initial objects. -/
theorem reflect_isNerve (r : ∀ a, F.obj a ⟶ Φ.obj (y a))
    (hr : ∀ a, IsReflection Φ (r a))
    (hF : IsNerve F) : IsNerve (reflectDiagram r hr) where
  weak c := (hF.weak (Φ.obj c)).map fun s => (hr ⦋0⦌ c s).exists.choose
  glue n c v := by
    obtain ⟨g, hg, hu⟩ := hF.glue n (Φ.obj c) fun i => r ⦋0⦌ ≫ Φ.map (v i)
    have key (h : y n ⟶ c) (i) : r ⦋0⦌ ≫ Φ.map (reflectMap r hr (vertex n i) ≫ h) =
        F.map (vertex n i) ≫ r n ≫ Φ.map h := by
      rw [Φ.map_comp, ← Category.assoc, reflectMap_spec, Category.assoc]
    obtain ⟨h, hh, hh'⟩ := hr n c g
    refine ⟨h, fun i => (hr ⦋0⦌).hom_ext ?_, fun h₁ e => hh' _ (hu _ fun i => ?_)⟩
    · exact (key h i).trans ((congrArg (_ ≫ ·) hh).trans (hg i))
    · exact (key h₁ i).symm.trans (congrArg (fun k => r ⦋0⦌ ≫ Φ.map k) (e i))

end Reflection

section Transport

/-- An equivalence of categories, with no condition on universes, carries an initial system
of coproducts to a nerve. -/
theorem isNerve_of_equivalence {C : Type (u + 1)} [SmallCategory C] {D : Type*} [Category* D]
    (e : C ≌ D) (K : SimplexCategory ⥤ D) (hw : ∀ d, Nonempty (K.obj ⦋0⦌ ⟶ d))
    (hg : ∀ (n : SimplexCategory) (d : D) (v : Fin (n.len + 1) → (K.obj ⦋0⦌ ⟶ d)),
      ∃! g : K.obj n ⟶ d, ∀ i, K.map (vertex n i) ≫ g = v i) :
    IsNerve (K ⋙ e.inverse) where
  weak c := (hw (e.functor.obj c)).map fun s =>
    (e.symm.toAdjunction.homEquiv (K.obj ⦋0⦌) c).symm s
  glue n c v := by
    let a := e.symm.toAdjunction
    obtain ⟨g, h, hu⟩ := hg n (e.functor.obj c) fun i => a.homEquiv (K.obj ⦋0⦌) c (v i)
    have key (k : K.obj n ⟶ e.functor.obj c) (i) :
        e.inverse.map (K.map (vertex n i)) ≫ (a.homEquiv _ _).symm k =
          (a.homEquiv _ _).symm (K.map (vertex n i) ≫ k) :=
      (a.homEquiv_naturality_left_symm _ _).symm
    refine ⟨(a.homEquiv _ _).symm g, fun i => ?_, fun k hk => ?_⟩
    · exact (key g i).trans ((congrArg _ (h i)).trans (Equiv.symm_apply_apply _ _))
    · refine (Equiv.eq_symm_apply _).mpr (hu _ fun i => ?_)
      refine (a.homEquiv_naturality_left _ _).symm.trans (congrArg (a.homEquiv _ _) (hk i))

end Transport

section Quotient

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (f : P ⟶ Q) (X : PadicFormalTarget P)

/-- The pointed test given by a test and a point. -/
@[expose] def siteObj {P : BP.{u} l} (X : PadicFormalTarget P) (T : Under P) (x : testPoint P X T) :
    (Site P X)ᵒᵖ :=
  op (op (AsSmall.up.{u, u + 1, u + 1}.obj ((points P X).elementsMk T x)))

variable {X} {T : Under P} {V : Under Q} (q : T ⟶ (Under.map f).obj V)

theorem push_over (x : testPoint P X T) (n : ℕ) :
    (testMap q.right n ≫ x.app n) ≫ X.proj n =
      (testMap V.hom n ≫ testProjection Q n) ≫ baseChangeLevel f n := by
  rw [Category.assoc, x.over, ← Category.assoc, ← testMap_comp, Under.w q, Category.assoc,
    testProjection_baseChange, ← Category.assoc]
  exact congrArg (· ≫ testProjection P n) (testMap_comp f V.hom n)

/-- The image of a point in the base change along a map of tests over f. -/
@[expose] def pushPoint (x : testPoint P X T) : testPoint Q (bc f X) V where
  app n := pullback.lift (testMap q.right n ≫ x.app n) (testMap V.hom n ≫ testProjection Q n)
    (push_over f q x n)
  «over» n := pullback.lift_snd _ _ _
  naturality n := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (testStep V.right n ≫ ·)
        (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (bcFst_step f X n)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ X.step n) (pullback.lift_fst _ _ _)).symm
      rw [← Category.assoc]
      refine (congrArg (· ≫ x.app (n + 1)) (testMap_step q.right n)).trans ?_
      rw [Category.assoc, Category.assoc, x.naturality]
    · refine (Category.assoc _ _ _).trans ((congrArg (testStep V.right n ≫ ·)
        (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) ((bc f X).cartesian n).w).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ baseStep Q n) (pullback.lift_snd _ _ _)).symm
      rw [← Category.assoc, testMap_step, Category.assoc, testProjection_step, Category.assoc]

theorem pushPoint_fst (x : testPoint P X T) (n : ℕ) :
    (pushPoint f q x).app n ≫ bcFst f X n = testMap q.right n ≫ x.app n :=
  pullback.lift_fst _ _ _

theorem pushPoint_project (x : testPoint P X T) :
    (points P X).map q x = (projectPoint f X).app V (pushPoint f q x) :=
  testPoint.ext (funext fun n => (pushPoint_fst f q x n).symm)

/-- The map of pointed tests over f given by a map of tests. -/
@[expose] def pushArrow (x : testPoint P X T) :
    siteObj X T x ⟶ (changeTestsSite f X).obj (siteObj (bc f X) V (pushPoint f q x)) :=
  Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk q (pushPoint_project f q x))))

private theorem liftQuotient (hf : Function.Surjective f.hom.toRingHom)
    (hq : Function.Surjective q.right.hom.toRingHom)
    (hk : ∀ t, q.right.hom.toRingHom t = 0 →
      t ∈ (RingHom.ker f.hom.toRingHom).map T.hom.hom.toRingHom)
    {W : Under Q} (g : T ⟶ (Under.map f).obj W) :
    ∃ h : V ⟶ W, q ≫ (Under.map f).map h = g := by
  have hw (a : P.obj.carrier) : g.right.hom.toRingHom (T.hom.hom.toRingHom a) =
      W.hom.hom.toRingHom (f.hom.toRingHom a) :=
    (Prism.Hom.comp_apply g.right.hom T.hom.hom a).symm.trans ((congrArg
      (fun k : P ⟶ W.right => k.hom.toRingHom a) (Under.w g)).trans
        (Prism.Hom.comp_apply W.hom.hom f.hom a))
  have hv (a : P.obj.carrier) : q.right.hom.toRingHom (T.hom.hom.toRingHom a) =
      V.hom.hom.toRingHom (f.hom.toRingHom a) :=
    (Prism.Hom.comp_apply q.right.hom T.hom.hom a).symm.trans ((congrArg
      (fun k : P ⟶ V.right => k.hom.toRingHom a) (Under.w q)).trans
        (Prism.Hom.comp_apply V.hom.hom f.hom a))
  have hz : RingHom.ker q.right.hom.toRingHom ≤ RingHom.ker g.right.hom.toRingHom := by
    refine fun t ht => (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) (hk t ht)
    refine (hw a).trans ?_
    rw [RingHom.mem_ker.mp ha, map_zero]
  let k : V.right.obj.carrier →+* W.right.obj.carrier :=
    q.right.hom.toRingHom.liftOfSurjective hq ⟨g.right.hom.toRingHom, hz⟩
  have hkq (t) : k (q.right.hom.toRingHom t) = g.right.hom.toRingHom t :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  let κ : V.right ⟶ W.right := ObjectProperty.homMk
    (show Prism.Hom V.right.obj.prism W.right.obj.prism from
    { toRingHom := k
      isDeltaMap := ⟨fun y => by
        obtain ⟨t, rfl⟩ := hq y
        exact (congrArg k (q.right.hom.map_delta t).symm).trans ((hkq _).trans
          ((g.right.hom.map_delta t).trans (congrArg _ (hkq t).symm)))⟩
      map_ideal_le := by
        refine le_of_eq ((congrArg (Ideal.map k) q.right.hom.map_ideal_eq.symm).trans ?_)
        refine (Ideal.map_map _ _).trans ((congrArg (Ideal.map · _) (RingHom.ext hkq)).trans
          g.right.hom.map_ideal_eq) })
  refine ⟨Under.homMk κ (ObjectProperty.hom_ext _ (Prism.Hom.ext (RingHom.ext fun b => ?_))), ?_⟩
  · obtain ⟨a, rfl⟩ := hf b
    refine (Prism.Hom.comp_apply κ.hom V.hom.hom _).trans ?_
    exact (congrArg k (hv a).symm).trans ((hkq _).trans (hw a))
  · exact Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (Prism.Hom.ext (RingHom.ext fun t =>
      (Prism.Hom.comp_apply κ.hom q.right.hom t).trans (hkq t))))

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. For a surjective map of
prisms f, the quotient of a pointed test by the extension of ker f is the universal pointed test
of the base changed target under it. -/
theorem pushArrow_isReflection (hf : Function.Surjective f.hom.toRingHom)
    (hq : Function.Surjective q.right.hom.toRingHom)
    (hk : ∀ t, q.right.hom.toRingHom t = 0 →
      t ∈ (RingHom.ker f.hom.toRingHom).map T.hom.hom.toRingHom)
    (x : testPoint P X T) : IsReflection (changeTestsSite f X) (pushArrow f q x) := by
  intro W g
  let w : (points Q (bc f X)).Elements := ULift.down W.unop.unop
  let g₀ : (points P X).elementsMk T x ⟶ (points P X).elementsMk ((Under.map f).obj w.1)
      ((projectPoint f X).app w.1 w.2) := ULift.down g.unop.unop
  obtain ⟨h, hh⟩ := liftQuotient f q hf hq hk g₀.hom
  have hx : (points Q (bc f X)).map h (pushPoint f q x) = w.2 := by
    refine testPoint.ext (funext fun n => pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (testMap h.right n ≫ ·)
        (pushPoint_fst f q x n)).trans ?_)
      have e : testMap g₀.hom.right n ≫ x.app n = w.2.app n ≫ bcFst f X n :=
        congrArg (fun z => testPoint.app z n) g₀.map_val
      refine Eq.trans ?_ e
      rw [← Category.assoc, ← testMap_comp]
      exact congrArg (fun k => testMap k n ≫ x.app n) (congrArg CommaMorphism.right hh)
    · exact (((points Q (bc f X)).map h (pushPoint f q x)).over n).trans (w.2.over n).symm
  refine ⟨Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk h hx))), ?_,
    fun h' e => ?_⟩
  · apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
    exact Functor.Elements.hom_ext hh
  · apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
    apply Functor.Elements.hom_ext
    have e' : q ≫ (Under.map f).map (ULift.down h'.unop.unop).hom = g₀.hom :=
      congrArg (fun k => (ULift.down k.unop.unop).hom) e
    refine Under.UnderMorphism.ext (ObjectProperty.hom_ext _
      (Prism.Hom.ext (RingHom.ext fun y => ?_)))
    obtain ⟨t, rfl⟩ := hq y
    refine (Prism.Hom.comp_apply (ULift.down h'.unop.unop).hom.right.hom q.right.hom
      t).symm.trans ?_
    refine Eq.trans ?_ (Prism.Hom.comp_apply h.right.hom q.right.hom t)
    exact congrArg (fun k : T ⟶ (Under.map f).obj w.1 => k.right.hom.toRingHom t) (e'.trans hh.symm)

end Quotient

end Masullo.ADIV.PrimeComparison.ProjectionBC
