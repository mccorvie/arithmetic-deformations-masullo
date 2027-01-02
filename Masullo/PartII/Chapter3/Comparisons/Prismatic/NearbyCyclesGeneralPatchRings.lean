module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPatchMaps

/-!
# Spreading and separating the finite étale stage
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
variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem spreads_algebra {f : A ⟶ B}
    (h : ∀ {ι : Type u} (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
      (U : Ultrafilter ι) (W : CommAlgCat.{u} k) [TauCeti.IsCell p W]
      (a : family T ⟶ W), AtLimit (T := fun i => T i) p U a.hom.toRingHom →
      ∀ (x : A ⟶ family T) (y : B ⟶ W), f ≫ y = x ≫ a →
        ∃ s ∈ U, ∃ t : B ⟶ part T s,
          f ≫ t = x ≫ proj T s ∧ ∀ b : part T s ⟶ W, proj T s ≫ b = a → t ≫ b = y) :
    Spreads (sp f) := by
  intro ι T c U W hW a ha x y hxy
  obtain ⟨x, rfl⟩ := models_map_surjective (family_plus T).1 x
  obtain ⟨y, rfl⟩ := models_map_surjective (cell_plus p W).1 y
  rw [← sp_comp, ← sp_comp] at hxy
  obtain ⟨s, hs, t, ht, he⟩ := h T U W a ha x y
    (models_map_injective (cell_plus p W).1.toIsHausdorff hxy)
  refine ⟨s, hs, sp t, ?_, fun b hb => ?_⟩
  · rw [← sp_comp, ht, sp_comp]
  · rw [← sp_comp, he b hb]

theorem separates_algebra {f : A ⟶ B}
    (h : ∀ {ι : Type u} (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
      (U : Ultrafilter ι) (W : CommAlgCat.{u} k) [TauCeti.IsCell p W]
      (a : family T ⟶ W), AtLimit (T := fun i => T i) p U a.hom.toRingHom →
      ∀ (x y : B ⟶ family T), f ≫ y = f ≫ x → x ≫ a = y ≫ a →
        ∃ s ∈ U, x ≫ proj T s = y ≫ proj T s) :
    Separates (sp f) := by
  intro ι T c U W hW a ha x y h₁ h₂
  obtain ⟨x, rfl⟩ := models_map_surjective (family_plus T).1 x
  obtain ⟨y, rfl⟩ := models_map_surjective (family_plus T).1 y
  rw [← sp_comp, ← sp_comp] at h₁ h₂
  obtain ⟨s, hs, ht⟩ := h T U W a ha x y
    (models_map_injective (family_plus T).1.toIsHausdorff h₁)
    (models_map_injective (cell_plus p W).1.toIsHausdorff h₂)
  exact ⟨s, hs, by rw [← sp_comp, ht, sp_comp]⟩

theorem finite_generic {f : A ⟶ B} (h : FiniteEtaleChart (P := P) f) :
    (invertMap p f.hom.toRingHom).Finite ∧ (invertMap p f.hom.toRingHom).Etale := by
  obtain ⟨g, hg, hf, he⟩ := h.2.2
  have e : g = invertMap p f.hom.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : A)) (hg.trans (invert_alg _).symm)
  exact e ▸ And.intro hf he

theorem finite_spreads {f : A ⟶ B} (h : FiniteEtaleChart (P := P) f) :
    Spreads (sp f) := by
  apply spreads_algebra
  intro ι T c U W hW a ha x y e
  obtain ⟨hf, he⟩ := finite_generic h
  obtain ⟨s, hs, H⟩ := ha.finite _ h.2.1 hf he x.hom.toRingHom y.hom.toRingHom
    (congrArg (fun t => t.hom.toRingHom) e)
  obtain ⟨b, hb, _⟩ := ha.part hs
  obtain ⟨t, ht, hbt⟩ := H b.hom.toRingHom (congrArg (fun t => t.hom.toRingHom) hb)
  obtain ⟨l, hl, hfl⟩ := factor_hom f (x ≫ proj T s) t ht
  refine ⟨s, hs, l, hfl, fun r hr => ?_⟩
  have := proj_epi T s
  rw [(cancel_epi (proj T s)).mp (hr.trans hb.symm)]
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun
    (show b.hom.toRingHom.comp l.hom.toRingHom = y.hom.toRingHom by rw [hl]; exact hbt)))

theorem finite_separates {f : A ⟶ B} (h : FiniteEtaleChart (P := P) f) :
    Separates (sp f) := by
  apply separates_algebra
  intro ι T c U W hW a ha x y e g
  obtain ⟨s, hs, he⟩ := ha.separate _ (finite_generic h).2 x.hom.toRingHom y.hom.toRingHom
    (congrArg (fun t => t.hom.toRingHom) e) (congrArg (fun t => t.hom.toRingHom) g)
  exact ⟨s, hs, CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun he))⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
