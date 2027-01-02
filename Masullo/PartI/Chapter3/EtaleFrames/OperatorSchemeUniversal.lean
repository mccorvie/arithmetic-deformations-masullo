module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSource

/-!
# Descent of an isomorphism and its refinement square

Paper: Complete I.3.5.3.2, p. 104. Use the mapping property of the
derived right Kan extension. In particular, the uniqueness argument
compares morphisms in the derived category of the entire diagram.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory
attribute [local instance] HasDerivedCategory.standard

section

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {X Y : C} {A B : D}

/-- The cone with apex X represents maps into A from the image of L. -/
@[expose] def Effective (L : C ⥤ D) {X : C} {A : D} (a : L.obj X ⟶ A) : Prop :=
  ∀ T : C, Function.Bijective (fun f : T ⟶ X => L.map f ≫ a)

namespace Effective

variable {a : L.obj X ⟶ A} {b : L.obj Y ⟶ B}

/-- Read an arrow from its value on the augmented diagram. -/
@[expose] def descend (hb : Effective L b) (g : L.obj X ⟶ B) : X ⟶ Y :=
  ((hb X).surjective g).choose

theorem fac (hb : Effective L b) (g : L.obj X ⟶ B) :
    L.map (hb.descend g) ≫ b = g :=
  ((hb X).surjective g).choose_spec

theorem descends_iso (ha : Effective L a) (hb : Effective L b) (e : A ≅ B) :
    IsIso (hb.descend (a ≫ e.hom)) := by
  refine ⟨ha.descend (b ≫ e.inv), (ha X).injective ?_, (hb Y).injective ?_⟩
  · rw [Functor.map_comp, Category.assoc, ha.fac, ← Category.assoc, hb.fac,
      Category.assoc, e.hom_inv_id, Category.comp_id, L.map_id, Category.id_comp]
  · rw [Functor.map_comp, Category.assoc, hb.fac, ← Category.assoc, ha.fac,
      Category.assoc, e.inv_hom_id, Category.comp_id, L.map_id, Category.id_comp]

theorem iff_transpose {G : D ⥤ C} (adj : L ⊣ G) :
    Effective L a ↔ IsIso (adj.homEquiv X A a) := by
  rw [isIso_iff_yoneda_map_bijective]
  unfold Effective
  apply forall_congr'
  intro T
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv T A).bijective]
  exact iff_of_eq (congrArg Function.Bijective (funext fun u : T ⟶ X =>
    adj.homEquiv_naturality_left u a))

end Effective

end

section

variable {C D I J : Type*} [Category* C] [Category* D] [Category* I] [Category* J]
  {L : C ⥤ I} {M : D ⥤ J} {F : C ⥤ D} {G : I ⥤ J}
  {H : C ⥤ J} (i : H ≅ F ⋙ M) (j : H ≅ L ⋙ G)
  {P Q : C} {U V : D} {A B : I} {X Y : J}
  {a : L.obj P ⟶ A} {b : L.obj Q ⟶ B} {x : M.obj U ⟶ X} {y : M.obj V ⟶ Y}
  (e : A ⟶ B) (d : X ⟶ Y) (g : P ⟶ Q) (h : U ⟶ V)
  (u : F.obj P ⟶ U) (v : F.obj Q ⟶ V) (r : G.obj A ⟶ X) (s : G.obj B ⟶ Y)

/-- Descent of the comparison square with both composition isomorphisms. -/
theorem Effective.square (hy : Effective M y)
    (hg : L.map g ≫ b = a ≫ e) (hh : M.map h ≫ y = x ≫ d)
    (hu : i.hom.app P ≫ M.map u ≫ x = j.hom.app P ≫ G.map a ≫ r)
    (hv : i.hom.app Q ≫ M.map v ≫ y = j.hom.app Q ≫ G.map b ≫ s)
    (hr : r ≫ d = G.map e ≫ s) :
    u ≫ h = F.map g ≫ v := by
  apply (hy _).injective
  dsimp only
  have hi : H.map g ≫ i.hom.app Q = i.hom.app P ≫ M.map (F.map g) := i.hom.naturality g
  have hj : H.map g ≫ j.hom.app Q = j.hom.app P ≫ G.map (L.map g) := j.hom.naturality g
  rw [← cancel_epi (i.hom.app P), M.map_comp, Category.assoc, hh,
    ← Category.assoc _ _ d, ← Category.assoc, hu,
    M.map_comp, Category.assoc (M.map (F.map g)), ← Category.assoc (i.hom.app P), ← hi,
    Category.assoc (H.map g), hv, ← Category.assoc (H.map g), hj, Category.assoc (j.hom.app P) (G.map (L.map g)), ← G.map_comp_assoc,
    hg, G.map_comp]
  simp only [Category.assoc, hr]

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
