module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Selection

/-!
# Maps into presented fibre powers

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5. A map from a presented pro-object into a fibre
power is given by its components. If the components are described on the finite stages, so is the
map. We also show that fibre powers commute with the product with a subobject of the base.

* `into`, `into_represents`: the map with given components, and its stages.
* `powerSquare`: the fibre power of a restriction to an open is the restriction of the fibre power.
* `power_of_square`: the converse, which recognizes fibre powers over an open.
* `isFibrePower_of_mono`: fibre powers over a base and over a subobject of the base agree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AOmega

section Square

variable {C : Type*} [Category* C] {k : ℕ} {T U M L Z Z' : C}

/-- The restriction of a power of `M` to a subobject `U` of the base is the power of the restriction
`L` of `M`. -/
theorem powerSquare {j : L ⟶ U} {i : L ⟶ M} {u : U ⟶ T} {m : M ⟶ T} (h : IsPullback j i u m)
    [Mono u] {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a) {b : Fin (k+1) → (Z' ⟶ L)} (hb : IsPower b)
    {r : Z' ⟶ Z} (hr : ∀ t, r ≫ a t = b t ≫ i) {z : Z ⟶ T} (hz : ∀ t, a t ≫ m = z)
    {e : Z' ⟶ U} (he : ∀ t, b t ≫ j = e) : IsPullback e r u z := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← he 0, ← hz 0, Category.assoc, h.w, ← Category.assoc, ← Category.assoc, hr]
  · intro W x y h₁ h₂
    refine hb.ext fun t => h.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, he, h₁]
    · rw [Category.assoc, Category.assoc, ← hr, ← Category.assoc, h₂, Category.assoc]
  · intro W x y hxy
    have w (t : Fin (k+1)) : x ≫ u = (y ≫ a t) ≫ m := by rw [hxy, Category.assoc, hz]
    obtain ⟨v, hv, -⟩ := hb W fun t => h.lift x (y ≫ a t) (w t)
    refine ⟨v, ?_, ha.ext fun t => ?_⟩
    · rw [← he 0, ← Category.assoc, hv, h.lift_fst]
    · rw [Category.assoc, hr, ← Category.assoc, hv, h.lift_snd]

/-- A restriction of a power of `M` to a subobject `U` of a terminal object is a power of the
restriction `L` of `M`. -/
theorem power_of_square {j : L ⟶ U} {i : L ⟶ M} {u : U ⟶ T} {m : M ⟶ T} (h : IsPullback j i u m)
    (hT : IsTerminal T) [Mono u] {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a)
    {b : Fin (k+1) → (Z' ⟶ L)} {r : Z' ⟶ Z} (hr : ∀ t, r ≫ a t = b t ≫ i) {z : Z ⟶ T}
    {e : Z' ⟶ U} (hs : IsPullback e r u z) : IsPower b := by
  intro W x
  obtain ⟨y, hy, -⟩ := ha W fun t => x t ≫ i
  have hu {V : C} (v w : V ⟶ U) : v = w := (cancel_mono u).mp (hT.hom_ext _ _)
  refine ⟨hs.lift (x 0 ≫ j) y (hT.hom_ext _ _), fun t => h.hom_ext (hu _ _) ?_, fun v hv =>
    hs.hom_ext (hu _ _) (ha.ext fun t => ?_)⟩
  · rw [Category.assoc, ← hr, ← Category.assoc, hs.lift_snd, hy]
  · rw [hs.lift_snd, hy, Category.assoc, hr, ← Category.assoc, hv]

/-- The map to a power with given components. -/
@[expose] def powerLift {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a) (u : Fin (k+1) → (Z' ⟶ M)) : Z' ⟶ Z :=
  (ha Z' u).choose

theorem powerLift_proj {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a) (u : Fin (k+1) → (Z' ⟶ M))
    (t : Fin (k+1)) : powerLift ha u ≫ a t = u t := (ha Z' u).choose_spec.1 t

/-- Two powers of the same object are isomorphic, compatibly with all projections. -/
@[expose] def powerIso {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a) {b : Fin (k+1) → (Z' ⟶ M)}
    (hb : IsPower b) : Z ≅ Z' where
  hom := (hb Z a).choose
  inv := (ha Z' b).choose
  hom_inv_id := ha.ext fun t => by
    rw [Category.assoc, (ha Z' b).choose_spec.1, (hb Z a).choose_spec.1, Category.id_comp]
  inv_hom_id := hb.ext fun t => by
    rw [Category.assoc, (hb Z a).choose_spec.1, (ha Z' b).choose_spec.1, Category.id_comp]

theorem powerIso_proj {a : Fin (k+1) → (Z ⟶ M)} (ha : IsPower a) {b : Fin (k+1) → (Z' ⟶ M)}
    (hb : IsPower b) (t : Fin (k+1)) : (powerIso ha hb).hom ≫ b t = a t :=
  (hb Z a).choose_spec.1 t

/-- Fibre powers of a cover over the base are fibre powers over every subobject through which the
cover factors. -/
theorem isFibrePower_of_mono {X Y U : C} {f : Y ⟶ U} {m : U ⟶ X} [Mono m] :
    ∀ {k : ℕ} {Z : C} {g : Z ⟶ X}, IsFibrePower (f ≫ m) k g →
      ∃ h : Z ⟶ U, h ≫ m = g ∧ IsFibrePower f k h
  | 0, _, _, ⟨i, hi, e⟩ => ⟨i ≫ f, (Category.assoc _ _ _).trans e, i, hi, rfl⟩
  | _+1, _, _, ⟨W, h, a, b, hW, hs, e⟩ => by
    obtain ⟨h', rfl, hh⟩ := isFibrePower_of_mono hW
    refine ⟨a ≫ f, (Category.assoc _ _ _).trans e.symm, W, h', a, b, hh, ?_, rfl⟩
    refine IsPullback.mk' ((cancel_mono m).mp ?_) (fun _ _ _ => hs.hom_ext) fun _ x y w =>
      ⟨hs.lift x y ?_, hs.lift_fst _ _ _, hs.lift_snd _ _ _⟩
    · rw [Category.assoc, Category.assoc, hs.w]
    · rw [← Category.assoc, w, Category.assoc]

end Square

section Into

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
  {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F} {k : ℕ} (P : PowerPresentation S f V a k)
  {Z : (objects S).FullSubcategory} (u : Fin (k+1) → (Z ⟶ Y))

/-- The map to a fibre power with given components. -/
@[expose] def into : Z ⟶ P.Z := powerLift P.power u

theorem into_proj (t : Fin (k+1)) : into P u ≫ P.proj t = u t := powerLift_proj P.power u t

theorem into_unique (v : Z ⟶ P.Z) (h : ∀ t, v ≫ P.proj t = u t) : v = into P u :=
  P.power.ext fun t => (h t).trans (into_proj P u t).symm

variable (B : Stages Z.obj ℕᵒᵖ) (l : Fin (k+1) → (B.F ⟶ V.F))

/-- The map to a fibre power on a finite stage. -/
def intoStage (i : ℕᵒᵖ) : B.F.obj i ⟶ P.W.F.obj i := (P.finitePower i _ fun t => (l t).app i).choose

theorem intoStage_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    intoStage P B l i ≫ (P.leg t).app i = (l t).app i :=
  (P.finitePower i _ fun t => (l t).app i).choose_spec.1 t

/-- The map to a fibre power on all finite stages. -/
@[expose] def intoStages : B.F ⟶ P.W.F where
  app := intoStage P B l
  naturality i j g := (P.finitePower j).ext fun t => by
    rw [Category.assoc, intoStage_leg, Category.assoc, (P.leg t).naturality, ← Category.assoc,
      intoStage_leg, (l t).naturality]

theorem intoStages_app (n : ℕ) : (intoStages P B l).app (op n) = intoStage P B l (op n) := rfl

/-- If the components are described on the finite stages, so is the map to the fibre power. -/
theorem into_represents (h : ∀ t, B.Represents V (u t).hom (l t)) :
    B.Represents P.W (into P u).hom (intoStages P B l) := by
  let c : Cone (P.W.F ⋙ constPro C) :=
    Cone.mk _ (B.π ≫ Functor.whiskerRight (intoStages P B l) (constPro C))
  let v : Z ⟶ P.Z := ObjectProperty.homMk (P.W.lim.lift c)
  have hv : B.Represents P.W v.hom (intoStages P B l) := fun i => P.W.lim.fac c i
  have e : v = into P u := into_unique P u v fun t => by
    apply (objects S).ι.map_injective
    apply V.lim.hom_ext
    intro i
    change (v.hom ≫ (P.proj t).hom) ≫ V.π.app i = (u t).hom ≫ V.π.app i
    rw [Category.assoc, P.represents, ← Category.assoc, hv, h, Category.assoc, ← Functor.map_comp]
    exact congrArg (fun r => B.π.app i ≫ (constPro C).map r) (intoStage_leg P B l i t)
  exact e ▸ hv

end Into

section Compose

variable {C : Type 1} [Category.{0} C] {A B D : Pro C} {R : Stages A ℕᵒᵖ} {T : Stages B ℕᵒᵖ}
  {U : Stages D ℕᵒᵖ}

/-- Descriptions on the finite stages are compatible with composition. -/
theorem represents_comp {u : A ⟶ B} {v : B ⟶ D} {m : R.F ⟶ T.F} {n : T.F ⟶ U.F}
    (h : R.Represents T u m) (k : T.Represents U v n) : R.Represents U (u ≫ v) (m ≫ n) := by
  intro i
  rw [Category.assoc, k, ← Category.assoc, h, Category.assoc, NatTrans.comp_app, Functor.map_comp]

end Compose

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
