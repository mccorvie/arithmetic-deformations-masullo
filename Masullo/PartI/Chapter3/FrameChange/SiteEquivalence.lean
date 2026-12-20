module

public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartI.Chapter3.FrameChange.Coherence
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge_Imports
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarIntegral
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Integral
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! Complete I.3.5.6.1, p. 110. Transport of the change of frame and
its composition isomorphisms to the framed site. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

variable {d : ℕ} {R : Type} [CommRing R]

section Sec9iBraidedInverse

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse of a braided monoidal equivalence is braided. -/
private theorem sec9i_inverse_braided {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (e : C ≌ D) [e.functor.Braided] : Nonempty e.inverse.Braided := by
  let := e.inverseMonoidal
  refine ⟨{ toMonoidal := e.inverseMonoidal, braided := fun X Y => ?_ }⟩
  apply e.functor.map_injective
  rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
  have hnat : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom := e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.map_braiding,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    BraidedCategory.braiding_naturality]

end Sec9iBraidedInverse

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, in the framed description. For two étale frames `x, y` of `R` there is a canonical
change of frame (`CanonicalFrameChange`), and its transport
`F.toSiteFrame.Connection ≌ F'.toSiteFrame.Connection` is braided monoidal for some tensor
structures on both sides. (Every `Site.Frame` is some `F.toSiteFrame`, by
`toSiteFrame_surjective`.) -/
theorem exists_siteFrameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) :
    ∃ (Φ : CanonicalFrameChange F F') (T : Site.Frame.TensorStructure F.toSiteFrame)
      (T' : Site.Frame.TensorStructure F'.toSiteFrame),
      letI := T.monoidal
      letI := T.symmetric
      letI := T'.monoidal
      letI := T'.symmetric
      Nonempty Φ.toSite.functor.Braided := by
  obtain ⟨Φ⟩ := exists_frameChange F F'
  obtain ⟨T, -⟩ := exists_toSite_braided F
  obtain ⟨T', -⟩ := exists_toSite_braided F'
  refine ⟨Φ, T, T', ?_⟩
  let := T.monoidal
  let := T.symmetric
  let := T'.monoidal
  let := T'.symmetric
  obtain ⟨b⟩ := toSite_braided F T
  obtain ⟨b'⟩ := toSite_braided F' T'
  let := b
  let := b'
  obtain ⟨bi⟩ := sec9i_inverse_braided (toSiteEquiv F)
  let := bi
  let := Φ.braided
  exact ⟨inferInstanceAs
    ((toSiteEquiv F).inverse ⋙ Φ.equiv.functor ⋙ (toSiteEquiv F').functor).Braided⟩

section Sec9iCocycle

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₄] [Category D₁] [Category D₂] [Category D₃] [Category D₄]

/-- Conjugating a composition isomorphism of functors by equivalences. -/
private def sec9i_conjIso (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₁₃ : C₁ ⥤ C₃} (c : P₁₂ ⋙ P₂₃ ≅ P₁₃) :
    (E₁.inverse ⋙ P₁₂ ⋙ E₂.functor) ⋙ (E₂.inverse ⋙ P₂₃ ⋙ E₃.functor) ≅
      E₁.inverse ⋙ P₁₃ ⋙ E₃.functor :=
  NatIso.ofComponents
    (fun X => E₃.functor.mapIso
      (P₂₃.mapIso (E₂.unitIso.symm.app (P₁₂.obj (E₁.inverse.obj X))) ≪≫
        c.app (E₁.inverse.obj X)))
    (fun {X Y} f => by
      show E₃.functor.map (P₂₃.map (E₂.inverse.map (E₂.functor.map
            (P₁₂.map (E₁.inverse.map f))))) ≫
          E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y))) ≫
            c.hom.app (E₁.inverse.obj Y)) =
        E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
            c.hom.app (E₁.inverse.obj X)) ≫
          E₃.functor.map (P₁₃.map (E₁.inverse.map f))
      have h1 : E₂.inverse.map (E₂.functor.map (P₁₂.map (E₁.inverse.map f))) ≫
            E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y)) =
          E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)) ≫ P₁₂.map (E₁.inverse.map f) :=
        E₂.unitIso.inv.naturality (P₁₂.map (E₁.inverse.map f))
      have h2 : P₂₃.map (P₁₂.map (E₁.inverse.map f)) ≫ c.hom.app (E₁.inverse.obj Y) =
          c.hom.app (E₁.inverse.obj X) ≫ P₁₃.map (E₁.inverse.map f) :=
        c.hom.naturality (E₁.inverse.map f)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      refine congrArg E₃.functor.map ?_
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h1,
        CategoryTheory.Functor.map_comp, Category.assoc, h2, Category.assoc])

/-- The conjugated composition isomorphisms inherit the cocycle identity. -/
private theorem sec9i_conjIso_cocycle (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    (E₄ : C₄ ≌ D₄) {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₃₄ : C₃ ⥤ C₄} {P₁₃ : C₁ ⥤ C₃}
    {P₂₄ : C₂ ⥤ C₄} {P₁₄ : C₁ ⥤ C₄} (c₁₂₃ : P₁₂ ⋙ P₂₃ ≅ P₁₃) (c₁₃₄ : P₁₃ ⋙ P₃₄ ≅ P₁₄)
    (c₂₃₄ : P₂₃ ⋙ P₃₄ ≅ P₂₄) (c₁₂₄ : P₁₂ ⋙ P₂₄ ≅ P₁₄)
    (hc : ∀ Y, P₃₄.map (c₁₂₃.hom.app Y) ≫ c₁₃₄.hom.app Y =
      c₂₃₄.hom.app (P₁₂.obj Y) ≫ c₁₂₄.hom.app Y) (X : D₁) :
    (E₃.inverse ⋙ P₃₄ ⋙ E₄.functor).map ((sec9i_conjIso E₁ E₂ E₃ c₁₂₃).hom.app X) ≫
        (sec9i_conjIso E₁ E₃ E₄ c₁₃₄).hom.app X =
      (sec9i_conjIso E₂ E₃ E₄ c₂₃₄).hom.app ((E₁.inverse ⋙ P₁₂ ⋙ E₂.functor).obj X) ≫
        (sec9i_conjIso E₁ E₂ E₄ c₁₂₄).hom.app X := by
  show E₄.functor.map (P₃₄.map (E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X))) ≫
        c₁₃₄.hom.app (E₁.inverse.obj X)) =
    E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X)))))) ≫
        c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
        c₁₂₄.hom.app (E₁.inverse.obj X))
  have h3 : E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))) ≫
        E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X)) =
      E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X))))) ≫
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X)) :=
    E₃.unitIso.inv.naturality _
  have h4 : c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X)))) ≫
        P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₄.hom.app (E₁.inverse.obj X) =
      P₃₄.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)))) ≫
        c₂₃₄.hom.app (P₁₂.obj (E₁.inverse.obj X)) ≫ c₁₂₄.hom.app (E₁.inverse.obj X) :=
    (c₂₃₄.hom.naturality_assoc (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) _).symm
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine congrArg E₄.functor.map ?_
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h3]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hc, h4]

end Sec9iCocycle

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, in the framed description. For three frames
the transported canonical equivalences have natural composition isomorphisms
`c : Φ_{yz} ∘ Φ_{xy} ≅ Φ_{xz}` satisfying the associativity condition for four frames. -/
theorem exists_siteFrameChange_cocycle (R : Type) [CommRing R] :
    ∃ (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
      (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).toSite.functor ⋙ (Φ F₂ F₃).toSite.functor ≅ (Φ F₁ F₃).toSite.functor),
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : F₁.toSiteFrame.Connection),
        ((Φ F₃ F₄).toSite.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).toSite.functor.obj
              ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
            (Φ F₁ F₄).toSite.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).toSite.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).toSite.functor.obj
                ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
              (Φ F₁ F₄).toSite.functor.obj X) := by
  obtain ⟨Φ, c, -, -, -, hc⟩ := exists_frameChange_cocycle R
  exact ⟨@Φ, fun F₁ F₂ F₃ =>
      sec9i_conjIso (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (c F₁ F₂ F₃),
    fun F₁ F₂ F₃ F₄ X =>
      sec9i_conjIso_cocycle (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (toSiteEquiv F₄)
        (c F₁ F₂ F₃) (c F₁ F₃ F₄) (c F₂ F₃ F₄) (c F₁ F₂ F₄) (fun Y => hc F₁ F₂ F₃ F₄ Y) X⟩

section P28i3561Canonicity

open QObj

variable {d' : ℕ} {F : ZFrame d R} {F' : ZFrame d' R}

/-- The integral input of the composition comparison, available for every triple of
canonical changes (scalar descent on the mixed triple). -/
private theorem p28i3561_integral {d₁ d₂ d₃ : ℕ} {F₁ : ZFrame d₁ R} {F₂ : ZFrame d₂ R}
    {F₃ : ZFrame d₃ R} (P : CanonicalFrameChange F₁ F₂) (Q : CanonicalFrameChange F₂ F₃)
    (T : CanonicalFrameChange F₁ F₃) (X : QObj F₁) (m : ℕ)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) :=
  CanonicalFrameChange.comp_integral_of_mixed P Q T
    (fun m _ _p _ _ => TaylorCrystal.scalar_integral _ m) X m v

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A morphism `P X ⟶ Q X` between the targets of
two canonical changes of frame is determined by its open comparison with the two
`precIso` identifications: if `Q.precIso m X ∘ precOf m ∘ u = P.precIso m X ∘ precOf m` for
all `m`, this fixes `u`. -/
theorem CanonicalFrameChange.precIso_hom_unique (P Q : CanonicalFrameChange F F') (X : QObj F)
    (u u' : P.equiv.functor.obj X ⟶ Q.equiv.functor.obj X)
    (hu : ∀ (m : ℕ) (v : (P.equiv.functor.obj X).M),
      Q.precIso m X (precOf m (u.f v)) = P.precIso m X (precOf m v))
    (hu' : ∀ (m : ℕ) (v : (P.equiv.functor.obj X).M),
      Q.precIso m X (precOf m (u'.f v)) = P.precIso m X (precOf m v)) : u = u' :=
  hom_ext (LinearMap.ext fun v => (Q.equiv.functor.obj X).precOf_ext fun m =>
    (Q.precIso m X).injective ((hu m v).trans (hu' m v).symm))

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Objectwise comparison morphisms `P X ⟶ Q X`
compatible with the open identifications `precIso` are automatically natural. -/
theorem CanonicalFrameChange.precIso_hom_natural (P Q : CanonicalFrameChange F F')
    (c : ∀ X : QObj F, P.equiv.functor.obj X ⟶ Q.equiv.functor.obj X)
    (hc : ∀ (m : ℕ) (X : QObj F) (v : (P.equiv.functor.obj X).M),
      Q.precIso m X (precOf m ((c X).f v)) = P.precIso m X (precOf m v))
    {X Y : QObj F} (f : X ⟶ Y) :
    P.equiv.functor.map f ≫ c Y = c X ≫ Q.equiv.functor.map f := by
  apply hom_ext
  refine LinearMap.ext fun v => (Q.equiv.functor.obj Y).precOf_ext fun m => ?_
  apply (Q.precIso m Y).injective
  rw [comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply, hc,
    CanonicalFrameChange.precIso_map_precOf P, CanonicalFrameChange.precIso_map_precOf Q, hc]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Canonicity of the change of frame: any two
canonical changes of frame `P, Q : 𝒬_x(R) ≃ 𝒬_y(R)` are related by a *unique* natural
isomorphism `α : P ≅ Q` of functors compatible with the open-precision identifications,
`Q.precIso m X (1 ⊗ α_X v) = P.precIso m X (1 ⊗ v)` for all `m`, `X`, `v`. -/
theorem CanonicalFrameChange.exists_frameChange_unique (P Q : CanonicalFrameChange F F') :
    ∃! α : P.equiv.functor ≅ Q.equiv.functor,
      ∀ (m : ℕ) (X : QObj F) (v : (P.equiv.functor.obj X).M),
        Q.precIso m X (precOf m ((α.hom.app X).f v)) = P.precIso m X (precOf m v) := by
  obtain ⟨I⟩ := exists_frameChange F F
  obtain ⟨c₁, hc₁, -⟩ := CanonicalFrameChange.existsUnique_comp_iso I P P
    (fun X m v => p28i3561_integral I P P X m v)
  obtain ⟨c₂, hc₂, -⟩ := CanonicalFrameChange.existsUnique_comp_iso I P Q
    (fun X m v => p28i3561_integral I P Q X m v)
  have key : ∀ (m : ℕ) (X : QObj F) (v : (P.equiv.functor.obj X).M),
      Q.precIso m X (precOf m (((c₁.symm ≪≫ c₂).hom.app X).f v)) =
        P.precIso m X (precOf m v) := by
    intro m X v
    have h1 : (c₁.hom.app X).f ((c₁.inv.app X).f v) = v :=
      congrArg (fun g => g.f v) (c₁.inv_hom_id_app X)
    have h2 := hc₁ m X ((c₁.inv.app X).f v)
    rw [h1] at h2
    have h3 := hc₂ m X ((c₁.inv.app X).f v)
    have h4 : ((c₁.symm ≪≫ c₂).hom.app X).f v = (c₂.hom.app X).f ((c₁.inv.app X).f v) := rfl
    rw [h4, h2]
    exact h3
  refine ⟨c₁.symm ≪≫ c₂, key, fun α' hα' => ?_⟩
  exact Iso.ext (NatTrans.ext (funext fun X =>
    CanonicalFrameChange.precIso_hom_unique P Q X _ _ (hα' · X) (key · X)))

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The canonical isomorphism between two canonical
changes of frame induces the identity on the special fibre modulo `h`:
`Q.fiberIso X (α_X v) ≡ P.fiberIso X v (mod h)`. -/
theorem CanonicalFrameChange.fiberIso_frameChange_iso (P Q : CanonicalFrameChange F F')
    (α : P.equiv.functor ≅ Q.equiv.functor)
    (hα : ∀ (m : ℕ) (X : QObj F) (v : (P.equiv.functor.obj X).M),
      Q.precIso m X (precOf m ((α.hom.app X).f v)) = P.precIso m X (precOf m v))
    (X : QObj F) (v : (P.equiv.functor.obj X).M) :
    Q.fiberIso X ((α.hom.app X).f v) - P.fiberIso X v ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M) := by
  have e := hα 1 X v
  rw [CanonicalFrameChange.precIso_one, CanonicalFrameChange.precIso_one, precOf_eq_iff,
    pow_one] at e
  exact e

/-- Conjugation of functors by the bridges `toSiteEquiv`: sends a functor
`𝒬_x(R) ⥤ 𝒬_y(R)` to the corresponding functor of framed connection categories. It is an
equivalence of functor categories. -/
@[expose] def CanonicalFrameChange.siteConj (F : ZFrame d R) (F' : ZFrame d' R) :
    (QObj F ⥤ QObj F') ⥤ (F.toSiteFrame.Connection ⥤ F'.toSiteFrame.Connection) :=
  (Equivalence.congrRight (toSiteEquiv F')).functor ⋙
    (Equivalence.congrLeft (toSiteEquiv F)).functor

/-- The conjugation functor is an equivalence of functor categories. -/
instance instIsEquivalenceSiteConjSiteEquivalence (F : ZFrame d R) (F' : ZFrame d' R) :
    (CanonicalFrameChange.siteConj F F').IsEquivalence :=
  inferInstanceAs ((Equivalence.congrRight (toSiteEquiv F')).functor ⋙
    (Equivalence.congrLeft (toSiteEquiv F)).functor).IsEquivalence

/-- The transported functor of a canonical change of frame is the conjugate of its
`QObj`-functor. -/
theorem CanonicalFrameChange.siteConj_obj_equiv (P : CanonicalFrameChange F F') :
    (CanonicalFrameChange.siteConj F F').obj P.equiv.functor = P.toSite.functor := by
  rfl

/-- The conjugated functor, explicitly. -/
theorem CanonicalFrameChange.siteConj_obj (G : QObj F ⥤ QObj F') :
    (CanonicalFrameChange.siteConj F F').obj G =
      (toSiteEquiv F).inverse ⋙ G ⋙ (toSiteEquiv F').functor := by
  rfl

/-- Transport of a natural isomorphism `P ≅ Q` of `QObj`-functors to the framed site. -/
@[expose] def CanonicalFrameChange.toSiteIso (P Q : CanonicalFrameChange F F')
    (α : P.equiv.functor ≅ Q.equiv.functor) : P.toSite.functor ≅ Q.toSite.functor :=
  (CanonicalFrameChange.siteConj F F').mapIso α

/-- Inverse of `toSiteIso`: pull a natural isomorphism of the framed-site functors back to
the `QObj`-functors. -/
@[expose] def CanonicalFrameChange.siteUnconj (P Q : CanonicalFrameChange F F')
    (β : P.toSite.functor ≅ Q.toSite.functor) : P.equiv.functor ≅ Q.equiv.functor :=
  (CanonicalFrameChange.siteConj F F').preimageIso β

/-- `siteUnconj` is a left inverse of `toSiteIso`. -/
theorem CanonicalFrameChange.siteUnconj_toSiteIso (P Q : CanonicalFrameChange F F')
    (α : P.equiv.functor ≅ Q.equiv.functor) :
    CanonicalFrameChange.siteUnconj P Q (CanonicalFrameChange.toSiteIso P Q α) = α :=
  Functor.preimageIso_mapIso _ _

/-- `siteUnconj` is a right inverse of `toSiteIso`. -/
theorem CanonicalFrameChange.toSiteIso_siteUnconj (P Q : CanonicalFrameChange F F')
    (β : P.toSite.functor ≅ Q.toSite.functor) :
    CanonicalFrameChange.toSiteIso P Q (CanonicalFrameChange.siteUnconj P Q β) = β :=
  Iso.ext (Functor.map_preimage (CanonicalFrameChange.siteConj F F') β.hom)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Canonicity of the transported change of frame
on the framed site: any two canonical changes of frame `P, Q` induce functors
`F.toSiteFrame.Connection ⥤ F'.toSiteFrame.Connection` related by a *unique* natural
isomorphism whose pull-back to `𝒬_x(R)` (`siteUnconj`) is compatible with the open-precision
identifications `precIso`. -/
theorem CanonicalFrameChange.exists_siteFrameChange_unique (P Q : CanonicalFrameChange F F') :
    ∃! β : P.toSite.functor ≅ Q.toSite.functor,
      ∀ (m : ℕ) (X : QObj F) (v : (P.equiv.functor.obj X).M),
        Q.precIso m X (precOf m (((CanonicalFrameChange.siteUnconj P Q β).hom.app X).f v)) =
          P.precIso m X (precOf m v) := by
  obtain ⟨α, hα, huniq⟩ := CanonicalFrameChange.exists_frameChange_unique P Q
  refine ⟨CanonicalFrameChange.toSiteIso P Q α, ?_, fun β hβ => ?_⟩
  · beta_reduce
    rw [CanonicalFrameChange.siteUnconj_toSiteIso]
    exact hα
  · have := huniq _ hβ
    rw [← CanonicalFrameChange.toSiteIso_siteUnconj P Q β, this]

end P28i3561Canonicity

end Masullo.ADII.Scholze
