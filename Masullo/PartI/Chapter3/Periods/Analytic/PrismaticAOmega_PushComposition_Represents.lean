module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Derived

/-!
# Transformations of derived functors represented on complexes

Paper: Complete, Theorem I.3.5.3.1, p. 102. A transformation of functors between derived
categories which is represented by a transformation of functors on complexes is determined by the
latter. We record that such representations compose and are stable under whiskering.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open ProperPullback Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

section Calculus

variable {A₁ A₂ A₃ A₄ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Category.{1} A₄] [Abelian A₁] [Abelian A₂] [Abelian A₃] [Abelian A₄]

local notation "𝐂" A:max => CochainComplex A ℤ
local notation "𝐃" A:max => DerivedCategory A

/-- Compose two factorizations of derived functors through functors on complexes. -/
@[expose] def compFac {f : 𝐂 A₁ ⥤ 𝐂 A₂} {f' : 𝐃 A₁ ⥤ 𝐃 A₂} {g : 𝐂 A₂ ⥤ 𝐂 A₃} {g' : 𝐃 A₂ ⥤ 𝐃 A₃}
    (θ : Q ⋙ f' ≅ f ⋙ Q) (θ' : Q ⋙ g' ≅ g ⋙ Q) : Q ⋙ (f' ⋙ g') ≅ (f ⋙ g) ⋙ Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ g' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft f θ' ≪≫ (Functor.associator _ _ _).symm

theorem compFac_hom_app {f : 𝐂 A₁ ⥤ 𝐂 A₂} {f' : 𝐃 A₁ ⥤ 𝐃 A₂} {g : 𝐂 A₂ ⥤ 𝐂 A₃}
    {g' : 𝐃 A₂ ⥤ 𝐃 A₃} (θ : Q ⋙ f' ≅ f ⋙ Q) (θ' : Q ⋙ g' ≅ g ⋙ Q) (X : 𝐂 A₁) :
    (compFac θ θ').hom.app X = g'.map (θ.hom.app X) ≫ θ'.hom.app (f.obj X) := by
  simp [compFac]

/-- A transformation of derived functors is represented by a transformation on complexes. -/
@[expose] def Represents {f g : 𝐂 A₁ ⥤ 𝐂 A₂} {f' g' : 𝐃 A₁ ⥤ 𝐃 A₂} (θ : Q ⋙ f' ≅ f ⋙ Q)
    (θ' : Q ⋙ g' ≅ g ⋙ Q) (b : f' ⟶ g') (s : f ⟶ g) : Prop :=
  ∀ X, b.app (Q.obj X) ≫ θ'.hom.app X = θ.hom.app X ≫ Q.map (s.app X)

section

variable {f g h : 𝐂 A₁ ⥤ 𝐂 A₂} {f' g' h' : 𝐃 A₁ ⥤ 𝐃 A₂} {θ : Q ⋙ f' ≅ f ⋙ Q}
    {θ' : Q ⋙ g' ≅ g ⋙ Q} {θ'' : Q ⋙ h' ≅ h ⋙ Q}

theorem Represents.ext {b c : f' ⟶ g'} {s : f ⟶ g} (hb : Represents θ θ' b s)
    (hc : Represents θ θ' c s) : b = c := by
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A₁ (ComplexShape.up ℤ))
  intro X
  exact (cancel_mono (θ'.hom.app X)).mp ((hb X).trans (hc X).symm)

theorem Represents.congr {b : f' ⟶ g'} {s t : f ⟶ g} (hb : Represents θ θ' b s) (h : s = t) :
    Represents θ θ' b t := h ▸ hb

theorem Represents.comp {b : f' ⟶ g'} {c : g' ⟶ h'} {s : f ⟶ g} {t : g ⟶ h}
    (hb : Represents θ θ' b s) (hc : Represents θ' θ'' c t) :
    Represents θ θ'' (b ≫ c) (s ≫ t) := by
  intro X
  rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, hc X, ← Category.assoc, hb X,
    Category.assoc, Functor.map_comp]

theorem Represents.symm {b : f' ≅ g'} {s : f ≅ g} (hb : Represents θ θ' b.hom s.hom) :
    Represents θ' θ b.inv s.inv := by
  intro X
  rw [← cancel_epi (b.hom.app (Q.obj X)), ← cancel_mono (Q.map (s.hom.app X))]
  simp only [Category.assoc]
  rw [← Q.map_comp, Iso.inv_hom_id_app, Q.map_id, Iso.hom_inv_id_app_assoc]
  exact (hb X).symm.trans (congrArg _ (Category.comp_id _).symm)

end

variable {f g : 𝐂 A₁ ⥤ 𝐂 A₂} {f' g' : 𝐃 A₁ ⥤ 𝐃 A₂} {θ : Q ⋙ f' ≅ f ⋙ Q}
    {θ' : Q ⋙ g' ≅ g ⋙ Q}

theorem Represents.whiskerRight {b : f' ⟶ g'} {s : f ⟶ g} (hb : Represents θ θ' b s)
    {k : 𝐂 A₂ ⥤ 𝐂 A₃} {k' : 𝐃 A₂ ⥤ 𝐃 A₃} (ψ : Q ⋙ k' ≅ k ⋙ Q) :
    Represents (compFac θ ψ) (compFac θ' ψ) (Functor.whiskerRight b k')
      (Functor.whiskerRight s k) := by
  intro X
  have hn := ψ.hom.naturality (s.app X)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [compFac_hom_app, compFac_hom_app, Functor.whiskerRight_app, Functor.whiskerRight_app,
    Category.assoc, ← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hb X]

theorem Represents.whiskerLeft {k : 𝐂 A₃ ⥤ 𝐂 A₁} {k' : 𝐃 A₃ ⥤ 𝐃 A₁} (ψ : Q ⋙ k' ≅ k ⋙ Q)
    {b : f' ⟶ g'} {s : f ⟶ g} (hb : Represents θ θ' b s) :
    Represents (compFac ψ θ) (compFac ψ θ') (Functor.whiskerLeft k' b)
      (Functor.whiskerLeft k s) := by
  intro X
  have hn := b.naturality (ψ.hom.app X)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [compFac_hom_app, compFac_hom_app, Functor.whiskerLeft_app, Functor.whiskerLeft_app,
    Category.assoc, ← hb, ← reassoc_of% hn]

theorem represents_associator {k : 𝐂 A₂ ⥤ 𝐂 A₃} {k' : 𝐃 A₂ ⥤ 𝐃 A₃} {l : 𝐂 A₃ ⥤ 𝐂 A₄}
    {l' : 𝐃 A₃ ⥤ 𝐃 A₄} (θ : Q ⋙ f' ≅ f ⋙ Q) (ψ : Q ⋙ k' ≅ k ⋙ Q) (χ : Q ⋙ l' ≅ l ⋙ Q) :
    Represents (compFac (compFac θ ψ) χ) (compFac θ (compFac ψ χ))
      (Functor.associator f' k' l').hom (Functor.associator f k l).hom := by
  intro X
  simp only [compFac_hom_app, Functor.associator_hom_app, Functor.map_comp, Functor.comp_map,
    Functor.comp_obj, Category.assoc, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Representations of two adjacent squares paste to one of the composite rectangle. -/
theorem represents_paste {A₅ A₆ : Type 2} [Category.{1} A₅] [Category.{1} A₆] [Abelian A₅]
    [Abelian A₆] {f₁ : 𝐂 A₁ ⥤ 𝐂 A₂} {F₁ : 𝐃 A₁ ⥤ 𝐃 A₂} {f₂ : 𝐂 A₂ ⥤ 𝐂 A₃} {F₂ : 𝐃 A₂ ⥤ 𝐃 A₃}
    {f₃ : 𝐂 A₁ ⥤ 𝐂 A₄} {F₃ : 𝐃 A₁ ⥤ 𝐃 A₄} {f₄ : 𝐂 A₄ ⥤ 𝐂 A₃} {F₄ : 𝐃 A₄ ⥤ 𝐃 A₃}
    {f₅ : 𝐂 A₃ ⥤ 𝐂 A₅} {F₅ : 𝐃 A₃ ⥤ 𝐃 A₅} {f₆ : 𝐂 A₄ ⥤ 𝐂 A₆} {F₆ : 𝐃 A₄ ⥤ 𝐃 A₆}
    {f₇ : 𝐂 A₆ ⥤ 𝐂 A₅} {F₇ : 𝐃 A₆ ⥤ 𝐃 A₅}
    {θ₁ : Q ⋙ F₁ ≅ f₁ ⋙ Q} {θ₂ : Q ⋙ F₂ ≅ f₂ ⋙ Q} {θ₃ : Q ⋙ F₃ ≅ f₃ ⋙ Q}
    {θ₄ : Q ⋙ F₄ ≅ f₄ ⋙ Q} {θ₅ : Q ⋙ F₅ ≅ f₅ ⋙ Q} {θ₆ : Q ⋙ F₆ ≅ f₆ ⋙ Q}
    {θ₇ : Q ⋙ F₇ ≅ f₇ ⋙ Q} {a : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄} {b : F₄ ⋙ F₅ ≅ F₆ ⋙ F₇}
    {s : f₁ ⋙ f₂ ≅ f₃ ⋙ f₄} {t : f₄ ⋙ f₅ ≅ f₆ ⋙ f₇}
    (ha : Represents (compFac θ₁ θ₂) (compFac θ₃ θ₄) a.hom s.hom)
    (hb : Represents (compFac θ₄ θ₅) (compFac θ₆ θ₇) b.hom t.hom) :
    Represents (compFac θ₁ (compFac θ₂ θ₅)) (compFac (compFac θ₃ θ₆) θ₇)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫
          (Functor.associator _ _ _).symm).hom
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t ≪≫
          (Functor.associator _ _ _).symm).hom :=
  (represents_associator θ₁ θ₂ θ₅).symm.comp ((ha.whiskerRight θ₅).comp
    ((represents_associator θ₃ θ₄ θ₅).comp ((hb.whiskerLeft θ₃).comp
      (represents_associator θ₃ θ₆ θ₇).symm)))

variable (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Composition of exact functors is represented by the identity on complexes. -/
theorem represents_comp : Represents
    (compFac F.mapDerivedCategoryFactors G.mapDerivedCategoryFactors)
    (F ⋙ G).mapDerivedCategoryFactors (Functor.mapDerivedCategoryCompIso F G).hom
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom := by
  intro X
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, compFac_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact congrArg _ (congrArg _ (Category.comp_id _))

/-- A derived transformation of exact functors is represented degreewise. -/
theorem represents_exactTransfer (S : A₁ ⥤ A₃) [S.Additive] [PreservesFiniteLimits S]
    [PreservesFiniteColimits S] (ρ : S ⟶ F ⋙ G) :
    Represents S.mapDerivedCategoryFactors
      (compFac F.mapDerivedCategoryFactors G.mapDerivedCategoryFactors) (exactTransfer F G S ρ)
      (NatTrans.mapHomologicalComplex ρ (.up ℤ) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv) := by
  apply Represents.comp (θ' := (F ⋙ G).mapDerivedCategoryFactors) _ (represents_comp F G).symm
  intro X
  rw [derivedNatTrans_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact congrArg _ (Category.comp_id _)

end Calculus

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
