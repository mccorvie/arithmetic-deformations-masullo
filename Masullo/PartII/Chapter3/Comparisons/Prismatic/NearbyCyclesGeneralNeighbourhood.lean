module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralOpenModel

/-!
# Open factorization and the diagonal of a formal étale chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter



universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)

open AlgebraicGeometry NearbyCoverage

section Diagonal

variable {Y Z X : Scheme.{u}} {f : Y ⟶ X}

private theorem diagonal_test [Etale f] {x y : Z ⟶ Y} (w : x ≫ f = y ≫ f) :
    ∃ O : Set Z, IsOpen O ∧ ∀ {T : Scheme.{u}} (a : T ⟶ Z),
      a ≫ x = a ≫ y ↔ Set.range a ⊆ O := by
  let t := pullback.lift x y w
  let d := pullback.diagonal f
  refine ⟨t ⁻¹' Set.range d, (IsOpenImmersion.isOpen_range d).preimage t.continuous, ?_⟩
  intro T a
  have he : Set.range a ⊆ t ⁻¹' Set.range d ↔ Set.range (a ≫ t) ⊆ Set.range d := by
    constructor
    · rintro h _ ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact h ⟨z, rfl⟩
    · rintro h _ ⟨z, rfl⟩
      exact h ⟨z, Scheme.Hom.comp_apply a t z⟩
  rw [he]
  constructor
  · intro e
    have ht : a ≫ t = (a ≫ x) ≫ d := by
      apply pullback.hom_ext
      · dsimp only [t, d]
        rw [assoc, assoc, pullback.lift_fst, pullback.diagonal_fst, comp_id]
      · dsimp only [t, d]
        rw [assoc, assoc, pullback.lift_snd, pullback.diagonal_snd, comp_id, e]
    rw [ht]
    exact fun _ ⟨z, hz⟩ => ⟨_, (Scheme.Hom.comp_apply (a ≫ x) d z).symm.trans hz⟩
  · intro h
    have ht := IsOpenImmersion.lift_fac d (a ≫ t) h
    dsimp only [d] at ht
    rw [← show t ≫ pullback.fst f f = x from pullback.lift_fst _ _ _,
      ← show t ≫ pullback.snd f f = y from pullback.lift_snd _ _ _, ← assoc, ← assoc, ← ht,
      assoc, assoc, pullback.diagonal_fst, pullback.diagonal_snd]

end Diagonal

variable {X Y : PadicFormalTarget P}
    {A W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} [IsLocalRing W]

theorem open_near (hn : ¬IsUnit (p : W)) {j : Y ⟶ X} (hj : ∀ n, IsOpenImmersion (j.app n))
    (x : Sp A ⟶ X) (a : A ⟶ W) (y : Sp W ⟶ Y) (he : y ≫ j = sp a ≫ x) :
    ∃ g : A, IsUnit (a.hom g) ∧ ∀ {C : CommAlgCat.{u} k} (f : A ⟶ C), IsUnit (f.hom g) →
      ∃ t : Sp C ⟶ Y, t ≫ j = sp f ≫ x := by
  let O := (x.app 0) ⁻¹' Set.range (j.app 0)
  have := hj 0
  have ho : IsOpen O := (IsOpenImmersion.isOpen_range (j.app 0)).preimage (x.app 0).continuous
  have hx : Set.range ((sp a).app 0) ⊆ O := by
    rintro _ ⟨z, rfl⟩
    have hw : y.app 0 ≫ j.app 0 = (sp a).app 0 ≫ x.app 0 := congrArg (fun f => f.app 0) he
    exact ⟨y.app 0 z, by rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]⟩
  obtain ⟨g, hg, h⟩ := basic_at_point hn a O ho hx
  refine ⟨g, hg, fun {C} f hf => lift_open j hj _ ?_⟩
  change Set.range ((sp f).app 0 ≫ x.app 0) ⊆ _
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact h f hf ⟨z, rfl⟩

theorem etale_near (hn : ¬IsUnit (p : W)) {j : Y ⟶ X} (hj : ∀ n, Etale (j.app n))
    (x y : Sp A ⟶ Y) (e : x ≫ j = y ≫ j) (a : A ⟶ W) (ha : sp a ≫ x = sp a ≫ y) :
    ∃ g : A, IsUnit (a.hom g) ∧ ∀ {C : CommAlgCat.{u} k} (f : A ⟶ C), IsUnit (f.hom g) →
      sp f ≫ x = sp f ≫ y := by
  have := hj 0
  have h : x.app 0 ≫ j.app 0 = y.app 0 ≫ j.app 0 := congrArg (fun f => f.app 0) e
  obtain ⟨O, ho, H⟩ := diagonal_test h
  obtain ⟨g, hg, he⟩ := basic_at_point hn a O ho
    ((H _).mp (congrArg (fun f => f.app 0) ha))
  refine ⟨g, hg, fun {C} f hf => ?_⟩
  have eq := (H _).mpr (he f hf)
  let V : FormalEt X := ⟨Y, j, hj⟩
  exact (existsUnique_chart_lift V (sp f ≫ x ≫ j) ((sp f).app 0 ≫ x.app 0)
    (assoc _ _ _)).unique ⟨assoc _ _ _, rfl⟩ ⟨(assoc _ _ _).trans (congrArg _ e.symm), eq.symm⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
