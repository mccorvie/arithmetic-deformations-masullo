module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Sites

/-!
# Maps between sections of sheaves from locally defined morphisms

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Let two functors to a site be related by a
relation between morphisms with a common source, which is natural, holds locally, and determines
the second morphism locally. Then sections of a sheaf over the second object restrict to the
first. For the comparison with étale spaces the relation says that a morphism of adic spaces
agrees with a morphism of schemes.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]

/-- Morphisms into the values of two functors, related when they agree. The relation is stable
under composition on both sides, holds locally on the values of the first functor, and determines
the second morphism locally. -/
structure LocalRelation (L : GrothendieckTopology E) (G₁ G₂ : C ⥤ E) where
  rel : ∀ {c : C} {z : E}, (z ⟶ G₁.obj c) → (z ⟶ G₂.obj c) → Prop
  pre {c : C} {z z' : E} {g : z ⟶ G₁.obj c} {l : z ⟶ G₂.obj c} (h : rel g l) (a : z' ⟶ z) :
    rel (a ≫ g) (a ≫ l)
  post {c c' : C} {z : E} {g : z ⟶ G₁.obj c} {l : z ⟶ G₂.obj c} (h : rel g l) (f : c ⟶ c') :
    rel (g ≫ G₁.map f) (l ≫ G₂.map f)
  exist (c : C) : ∃ S ∈ L (G₁.obj c), ∀ ⦃z : E⦄ (g : z ⟶ G₁.obj c), S g → ∃ l, rel g l
  unique {c : C} {z : E} {g : z ⟶ G₁.obj c} {l l' : z ⟶ G₂.obj c} (h : rel g l) (h' : rel g l') :
    ∃ S ∈ L z, ∀ ⦃w : E⦄ (a : w ⟶ z), S a → a ≫ l = a ≫ l'

namespace LocalRelation
variable {L : GrothendieckTopology E} {G₁ G₂ : C ⥤ E} (M : LocalRelation L G₁ G₂)

section Glue
variable (F : Sheaf L Ab₁)

private theorem typeSheaf : Presieve.IsSheaf L (F.obj ⋙ forget Ab₁) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (GrothendieckTopology.HasSheafCompose.isSheaf _ F.property)

private theorem separated {z : E} {S : Sieve z} (hS : S ∈ L z) {x y : F.obj.obj (op z)}
    (h : ∀ ⦃w : E⦄ (a : w ⟶ z), S a → F.obj.map a.op x = F.obj.map a.op y) : x = y :=
  ((typeSheaf F).isSeparated S hS).ext h

private theorem map_comp_eq {x y z : E} (a : x ⟶ y) (b : y ⟶ z) (s : F.obj.obj (op z)) :
    F.obj.map a.op (F.obj.map b.op s) = F.obj.map (a ≫ b).op s :=
  (ConcreteCategory.congr_hom (F.obj.map_comp b.op a.op) s).symm

include M in
private theorem agree {c : C} {z : E} {g : z ⟶ G₁.obj c} {l l' : z ⟶ G₂.obj c} (h : M.rel g l)
    (h' : M.rel g l') (s : F.obj.obj (op (G₂.obj c))) : F.obj.map l.op s = F.obj.map l'.op s := by
  obtain ⟨S, hS, hl⟩ := M.unique h h'
  refine separated F hS fun w a ha ↦ ?_
  rw [map_comp_eq, map_comp_eq, hl a ha]

private theorem glue (c : C) (s : F.obj.obj (op (G₂.obj c))) :
    ∃! y : F.obj.obj (op (G₁.obj c)), ∀ ⦃z : E⦄ (g : z ⟶ G₁.obj c) (l : z ⟶ G₂.obj c),
      M.rel g l → F.obj.map g.op y = F.obj.map l.op s := by
  obtain ⟨S, hS, hl⟩ := M.exist c
  choose l hl using hl
  let x : Presieve.FamilyOfElements (F.obj ⋙ forget Ab₁) S.arrows :=
    fun z g hg ↦ F.obj.map (l g hg).op s
  have hx : x.Compatible := by
    intro y₁ y₂ z g₁ g₂ f₁ f₂ h₁ h₂ e
    refine (map_comp_eq F g₁ _ s).trans (Eq.trans ?_ (map_comp_eq F g₂ _ s).symm)
    exact M.agree F (M.pre (hl f₁ h₁) g₁) (e ▸ M.pre (hl f₂ h₂) g₂) s
  obtain ⟨y, hy, hu⟩ := (typeSheaf F) S hS x hx
  refine ⟨y, fun z g l' h ↦ ?_, fun y' hy' ↦ hu y' fun z g hg ↦ hy' g _ (hl g hg)⟩
  refine separated F (L.pullback_stable g hS) fun w a ha ↦ ?_
  rw [map_comp_eq, map_comp_eq]
  exact (hy (a ≫ g) ha).trans (M.agree F (hl _ ha) (M.pre h a) s)

/-- The section over the first value determined by a section over the second. -/
def extend (c : C) : F.obj.obj (op (G₂.obj c)) →+ F.obj.obj (op (G₁.obj c)) :=
  AddMonoidHom.mk' (fun s ↦ (M.glue F c s).choose) fun s t ↦
    ((M.glue F c (s + t)).choose_spec.2 _ fun z g l h ↦ by
      rw [map_add, map_add, (M.glue F c s).choose_spec.1 g l h,
        (M.glue F c t).choose_spec.1 g l h]).symm

theorem extend_rel {c : C} {z : E} {g : z ⟶ G₁.obj c} {l : z ⟶ G₂.obj c} (h : M.rel g l)
    (s : F.obj.obj (op (G₂.obj c))) :
    F.obj.map g.op (M.extend F c s) = F.obj.map l.op s :=
  (M.glue F c s).choose_spec.1 g l h

theorem extend_unique {c : C} {s : F.obj.obj (op (G₂.obj c))} {y : F.obj.obj (op (G₁.obj c))}
    (h : ∀ ⦃z : E⦄ (g : z ⟶ G₁.obj c) (l : z ⟶ G₂.obj c), M.rel g l →
      F.obj.map g.op y = F.obj.map l.op s) : M.extend F c s = y :=
  ((M.glue F c s).choose_spec.2 y h).symm

/-- The extension is restriction along any globally defined morphism compatible with the
relation. -/
theorem extend_eq {c : C} (r : G₁.obj c ⟶ G₂.obj c)
    (h : ∀ ⦃z : E⦄ (g : z ⟶ G₁.obj c) (l : z ⟶ G₂.obj c), M.rel g l → g ≫ r = l)
    (s : F.obj.obj (op (G₂.obj c))) : M.extend F c s = F.obj.map r.op s :=
  M.extend_unique F fun z g l hl ↦ by rw [map_comp_eq, h g l hl]

theorem extend_natural {c c' : C} (f : c ⟶ c') (s : F.obj.obj (op (G₂.obj c'))) :
    M.extend F c (F.obj.map (G₂.map f).op s) = F.obj.map (G₁.map f).op (M.extend F c' s) := by
  refine M.extend_unique F fun z g l h ↦ ?_
  rw [map_comp_eq, map_comp_eq]
  exact M.extend_rel F (M.post h f) s

theorem extend_map {F F' : Sheaf L Ab₁} (φ : F ⟶ F') (c : C) (s : F.obj.obj (op (G₂.obj c))) :
    M.extend F' c (φ.hom.app _ s) = φ.hom.app _ (M.extend F c s) := by
  refine M.extend_unique F' fun z g l h ↦ ?_
  refine (ConcreteCategory.congr_hom (φ.hom.naturality g.op) _).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (φ.hom.naturality l.op) s)
  exact congrArg (φ.hom.app _) (M.extend_rel F h s)

end Glue

section Sections
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (F : C ⥤ D) (R : D ⥤ E) (G : C ⥤ E)
  [F.IsContinuous J K] [R.IsContinuous K L] [R.IsCocontinuous K L] [G.IsContinuous J L]
  (M : LocalRelation L (F ⋙ R) G)

/-- The natural map on sections attached to a relation between two functors. -/
def sectionMap : SectionMap J K L F R G where
  app S := ⟨{ app c := AddCommGrpCat.ofHom (M.extend S c.unop)
              naturality c c' f := by
                apply AddCommGrpCat.ext
                intro s
                exact M.extend_natural S f.unop s }⟩
  naturality S S' φ := by
    apply Sheaf.hom_ext
    ext c s
    exact M.extend_map φ c.unop s

theorem sectionMap_restricts {t : C} (w : IsTerminal (G.obj t)) :
    (M.sectionMap J K F R G).Restricts J K L F R G w := by
  intro S
  apply AddCommGrpCat.ext
  intro s
  exact M.extend_eq S _ (fun z g l _ ↦ w.hom_ext _ _) s

end Sections
end LocalRelation
end Masullo.Complete.BettiLattices.FormalGluing
