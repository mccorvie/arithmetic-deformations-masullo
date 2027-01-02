module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPatches

/-!
# Composition of spreading and separation on formal models
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)

variable {Y Z X : PadicFormalTarget P}

/-- A map from a separated ultraproduct over a family spreads to a subfamily. -/
@[expose] def Spreads (f : Y ⟶ X) : Prop :=
  ∀ {ι : Type u} (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
    (U : Ultrafilter ι) (W : CommAlgCat.{u} k) [TauCeti.IsCell p W]
    (a : family T ⟶ W), AtLimit (T := fun i => T i) p U a.hom.toRingHom →
    ∀ (x : Sp (family T) ⟶ X) (y : Sp W ⟶ Y), y ≫ f = sp a ≫ x →
      ∃ s ∈ U, ∃ t : Sp (part T s) ⟶ Y,
        t ≫ f = sp (proj T s) ≫ x ∧ ∀ b : part T s ⟶ W, proj T s ≫ b = a → sp b ≫ t = y

/-- Two maps over the base agreeing at a limit point agree near it. -/
@[expose] def Separates (f : Y ⟶ X) : Prop :=
  ∀ {ι : Type u} (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
    (U : Ultrafilter ι) (W : CommAlgCat.{u} k) [TauCeti.IsCell p W]
    (a : family T ⟶ W), AtLimit (T := fun i => T i) p U a.hom.toRingHom →
    ∀ (x y : Sp (family T) ⟶ Y), y ≫ f = x ≫ f → sp a ≫ x = sp a ≫ y →
      ∃ s ∈ U, sp (proj T s) ≫ x = sp (proj T s) ≫ y

@[reassoc] theorem sp_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    sp (f ≫ g) = sp g ≫ sp f := (models P).map_comp g.op f.op

theorem Spreads.comp {f : Y ⟶ X} {g : Z ⟶ Y} (hf : Spreads f) (hg : Spreads g) :
    Spreads (g ≫ f) := by
  intro ι T c U W hW a ha x z h
  obtain ⟨s, hs, y, hy, hw⟩ := hf T U W a ha x (z ≫ g) ((assoc _ _ _).trans h)
  obtain ⟨b, hb, hbL⟩ := ha.part hs
  obtain ⟨t, ht, l, hl, he⟩ := hg (fun i : s => T i.val) (restrictFilter U hs)
    W b hbL y z (hw b hb).symm
  refine ⟨_, (restrictFilter_mem hs).mp ht, sp (flatten T s t) ≫ l, ?_, ?_⟩
  · have H : l ≫ g ≫ f = sp (proj (fun i : s => T i.val) t) ≫ sp (proj T s) ≫ x :=
      (assoc l g f).symm.trans ((congrArg (· ≫ f) hl).trans
        ((assoc _ _ _).trans (congrArg (_ ≫ ·) hy)))
    refine (assoc _ _ _).trans ((congrArg (sp (flatten T s t) ≫ ·) H).trans ?_)
    exact (sp_comp_assoc (proj (fun i : s => T i.val) t) (flatten T s t) _).symm.trans
      (sp_comp_assoc (proj T s) (proj (fun i : s => T i.val) t ≫ flatten T s t) x).symm
  · intro d hd
    have := proj_epi T s
    have eq : proj (fun i : s => T i.val) t ≫ flatten T s t ≫ d = b := by
      apply (cancel_epi (proj T s)).mp
      exact (congrArg (proj T s ≫ ·) (assoc _ _ _).symm).trans
        ((assoc _ _ _).symm.trans (hd.trans hb.symm))
    exact (sp_comp_assoc (flatten T s t) d l).symm.trans (he _ eq)

theorem Separates.comp {f : Y ⟶ X} {g : Z ⟶ Y} (hf : Separates f) (hg : Separates g) :
    Separates (g ≫ f) := by
  intro ι T c U W hW a ha x y h e
  obtain ⟨s, hs, hxy⟩ := hf T U W a ha (x ≫ g) (y ≫ g)
    (by rw [assoc, assoc, h]) (by rw [← assoc, ← assoc, e])
  obtain ⟨b, hb, hbL⟩ := ha.part hs
  obtain ⟨t, ht, he⟩ := hg (fun i : s => T i.val) (restrictFilter U hs)
    W b hbL (sp (proj T s) ≫ x) (sp (proj T s) ≫ y) (by rw [assoc, assoc]; exact hxy.symm)
    (by erw [← sp_comp_assoc, ← sp_comp_assoc, hb, e])
  refine ⟨_, (restrictFilter_mem hs).mp ht, ?_⟩
  let r := proj (fun i : s => T i.val) t
  let v := flatten T s t
  have e1 (z : Sp (family T) ⟶ Z) :
      sp (proj T (Subtype.val '' t)) ≫ z = sp v ≫ sp r ≫ sp (proj T s) ≫ z :=
    (sp_comp_assoc (proj T s) (r ≫ v) z).trans (sp_comp_assoc r v _)
  exact (e1 x).trans ((congrArg (sp v ≫ ·) he).trans (e1 y).symm)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
