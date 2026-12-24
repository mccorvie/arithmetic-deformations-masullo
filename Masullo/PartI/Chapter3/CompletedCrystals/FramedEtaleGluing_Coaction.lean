module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Systems

/-! # From the ordinary Čech cocycle to invariant sections

The two base changes of a module are identified with one module on
the double overlap. On the triple overlap two of the faces agree on
the first copy and the third face computes their action on generators.
This yields coassociativity. Injectivity of the first projection gives
the counit without a separate normalization hypothesis.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits ModuleCat Masullo.ADII.Site.Lifting ListDescent EtaleDescent
open scoped TensorProduct

section
variable {R S A D : CommRingCat.{0}} {p : R ⟶ S} {q : R ⟶ A} {i : S ⟶ D} {j : A ⟶ D}
  {N : ModuleCat.{0} A} {W : ModuleCat.{0} D} {b : N → W}

private theorem cancel (h : IsPushout p q i j) (hb : Base j.hom b) :
    Base p.hom (M := (restrictScalars q.hom).obj N) (N := (restrictScalars i.hom).obj W)
      (fun x => b x) := by
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  let := (p ≫ i).hom.toAlgebra
  have : IsScalarTower R S D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R A D := .of_algebraMap_eq fun x => CategoryTheory.congr_fun h.w x
  have : Algebra.IsPushout R S A D := CommRingCat.isPushout_iff_isPushout.mp h
  let M := (restrictScalars q.hom).obj N
  let : Module A M := N.isModule
  have : IsScalarTower R A M := ⟨fun r a x => mul_smul (q.hom r) a (x : N)⟩
  let e : (extendScalars p.hom).obj M ≅
      (restrictScalars i.hom).obj ((extendScalars j.hom).obj N) :=
    (Algebra.IsPushout.cancelBaseChange R S A D M).symm.toModuleIso
  have he (x : M) : e.hom (gen p.hom x) = gen j.hom (M := N) x := by
    exact (Algebra.IsPushout.cancelBaseChange R S A D M).symm_apply_eq.mpr
      (Algebra.IsPushout.cancelBaseChange_tmul R S A D M x).symm
  exact ⟨e ≪≫ (restrictScalars i.hom).mapIso hb.choose, fun x =>
    (congrArg hb.choose.hom (he x)).trans (hb.choose_spec x)⟩

end

section
variable {R S : CommRingCat.{0}} (p : R ⟶ S)
  {N : ModuleCat.{0} S}

private theorem counit_of_injective
    (d : N ⟶ (extendScalars p.hom).obj ((restrictScalars p.hom).obj N))
    (hd : Function.Injective d)
    (ht : d ≫ (extendScalars p.hom).map
      ((extendRestrictScalarsAdj p.hom).unit.app ((restrictScalars p.hom).obj N)) =
      d ≫ (extendScalars p.hom).map ((restrictScalars p.hom).map d)) :
    d ≫ (extendRestrictScalarsAdj p.hom).counit.app N = 𝟙 N := by
  let adj := extendRestrictScalarsAdj p.hom
  have he := congrArg (· ≫ adj.counit.app ((extendScalars p.hom).obj
    ((restrictScalars p.hom).obj N))) ht
  erw [Category.assoc, Category.assoc, adj.left_triangle_components,
    Category.comp_id, adj.counit.naturality d] at he
  exact ModuleCat.hom_ext (LinearMap.ext fun x => hd (CategoryTheory.congr_fun he.symm x))

end

section
variable {R S D T : CommRingCat.{0}} {p : R ⟶ S} {i j : S ⟶ D}
  {k l m : D ⟶ T} {N : ModuleCat.{0} S} {W : ModuleCat.{0} D} {Z : ModuleCat.{0} T}
  {a b : N → W} {u v z : W → Z}

private theorem linearOver {r : S ⟶ T} (e : i ≫ k = r) (hu : Base k.hom u) :
    ∃ f : (restrictScalars i.hom).obj W ⟶ (restrictScalars r.hom).obj Z,
      ∀ x, f x = u x := by
  subst r
  obtain ⟨f,hf⟩ := hu.hom
  exact ⟨(restrictScalars i.hom).map f, hf⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Write the overlap
isomorphism as two base changes to the same module. The three equations
on the triple are precisely the three vertex identifications, with the
two routes out of the first vertex agreeing by the cocycle. -/
theorem ofCocycle (hp : p.hom.FaithfullyFlat) (h : IsPushout p p i j)
    (ht : IsPushout p (p ≫ i) (i ≫ k) m) (e : i ≫ l = i ≫ k)
    (hw : Step.FP W) (ha : Base i.hom a) (hb : Base j.hom b)
    (hu : Base k.hom u) (hv : Base l.hom v) (hz : Base m.hom z)
    (h₀ : ∀ x, u (a x) = v (a x)) (h₁ : ∀ x, u (b x) = z (a x))
    (h₂ : ∀ x, v (b x) = z (b x)) :
    ∃ c : Coaction p.hom N, ∀ x, c.Fixed x ↔ a x = b x := by
  have hi : i.hom.FaithfullyFlat :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.FaithfullyFlat.isStableUnderBaseChange).of_isPushout h hp
  have hinj := (canonical hi hw ha).choose_spec.1
  let E := extendScalars p.hom
  let G := restrictScalars p.hom
  let M := G.obj N
  let P := (restrictScalars (i ≫ k).hom).obj Z
  obtain ⟨b', hb'⟩ := cancel h hb
  obtain ⟨a', ha'⟩ := ha.hom
  obtain ⟨u', hu'⟩ := linearOver (i := i) (r := i ≫ k) rfl hu
  obtain ⟨v', hv'⟩ := linearOver e hv
  obtain ⟨z', hz'⟩ := cancel ht hz
  let d : N ⟶ E.obj M := a' ≫ b'.inv
  have hd (x : N) : b'.hom (d x) = a x :=
    (CategoryTheory.congr_fun b'.inv_hom_id (a' x)).trans (ha' x)
  have hdi : Function.Injective d := fun x y eq =>
    hinj ((hd x).symm.trans ((congrArg b'.hom eq).trans (hd y)))
  let t := (extendRestrictScalarsAdj p.hom).unit.app M
  let J : E.obj (G.obj (E.obj M)) ≅ P := E.mapIso (G.mapIso b') ≪≫ z'
  have hJ (x : E.obj M) : J.hom (gen p.hom (M := G.obj (E.obj M)) x) = z (b'.hom x) :=
    (congrArg z'.hom (Step.map_gen p.hom (G.map b'.hom) x)).trans (hz' _)
  have hl : E.map t ≫ J.hom = b'.hom ≫ v' := by
    refine Step.gen_ext p.hom fun x => ?_
    exact (congrArg J.hom (Step.map_gen p.hom t x)).trans ((hJ _).trans
      ((congrArg z (hb' x)).trans ((h₂ x).symm.trans
        ((hv' _).symm.trans (congrArg v' (hb' x).symm)))))
  have hr : E.map (G.map d) ≫ J.hom = b'.hom ≫ u' := by
    refine Step.gen_ext p.hom fun x => ?_
    exact (congrArg J.hom (Step.map_gen p.hom (G.map d) x)).trans ((hJ _).trans
      ((congrArg z (hd x)).trans ((h₁ x).symm.trans
        ((hu' _).symm.trans (congrArg u' (hb' x).symm)))))
  have hc : d ≫ E.map t = d ≫ E.map (G.map d) := by
    apply (cancel_mono J.hom).mp
    rw [Category.assoc d, Category.assoc d (E.map (G.map d)), hl, hr]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (hv' _).trans ((congrArg v (hd x)).trans ((h₀ x).symm.trans
      ((congrArg u (hd x).symm).trans (hu' _).symm)))
  refine ⟨⟨d, counit_of_injective p d hdi hc, hc⟩, fun x => ?_⟩
  change d x = gen p.hom (M := M) x ↔ _
  exact b'.toLinearEquiv.injective.eq_iff.symm.trans (by
    change b'.hom (d x) = b'.hom (gen p.hom (M := M) x) ↔ _
    erw [hd, hb']
    rfl)

end

/-- If a system is already a scalar extension, the Čech equalizer
recovers precisely the image of its generators. -/
theorem fixed_iff {R S D : CommRingCat.{0}} {p : R ⟶ S} {i j : S ⟶ D}
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {W : ModuleCat.{0} D}
    {a b : N → W} {r : M → N}
    (h : IsPushout p p i j) (ha : Base i.hom a) (hb : Base j.hom b)
    (hr : Base p.hom r) (he : ∀ x, a (r x) = b (r x))
    (d : Coaction p.hom N) (hd : ∀ x, d.Fixed (r x)) (x : N) :
    d.Fixed x ↔ a x = b x := by
  obtain ⟨e, he'⟩ := cancel h hb
  obtain ⟨f, hf⟩ := ha.hom
  have w : d.map ≫ e.hom = f := by
    refine base_ext hr _ _ fun y => ?_
    exact (congrArg e.hom (hd y)).trans ((he' _).trans
      ((he y).symm.trans (hf _).symm))
  refine e.toLinearEquiv.injective.eq_iff.symm.trans ?_
  change e.hom (d.map x) = e.hom (gen p.hom (M := (restrictScalars p.hom).obj N) x) ↔ _
  erw [← ModuleCat.comp_apply, w, hf, he']
  rfl

end Masullo.Complete.Crystals.FramedEtale
