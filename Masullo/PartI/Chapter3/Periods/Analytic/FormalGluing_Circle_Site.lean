module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Functions
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Connected
public import Mathlib.AlgebraicGeometry.Sites.Etale
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.InverseImageSectionsLimit
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Coverings of étale schemes lift to étale spaces

Paper: Sch1 Theorem 9.3 (comparison of étale sites), used in Complete Theorem I.3.5.3.2, p. 103.
Let `D` be a strongly noetherian affinoid with pseudouniformizer `p`, let `V` be étale over its
adic spectrum and `U` étale over the spectrum of its ring. A morphism from the spectrum of the
functions on `V` to `U` lifts to any étale covering of `U` after an étale covering of `V`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace TopologicalSpace
open scoped AlgebraicGeometry

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Evaluation
variable {B C D : Test} {X Y : AdicSpace.{0}}

/-- The morphism from the spectrum of a ring to the spectrum of the functions on a space given by
a morphism from the adic spectrum. -/
private def evaluate (i : B.space ⟶ X) :
    Spec (CommRingCat.of B.R) ⟶ Spec (globalFunctions.obj (op X)) :=
  Spec.map (globalFunctions.map i.op ≫ (testFunctions B).hom)

private theorem evaluate_map (i : B.space ⟶ X) (f : X ⟶ Y) :
    evaluate i ≫ Spec.map (globalFunctions.map f.op) = evaluate (i ≫ f) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (globalFunctions.map_comp f.op i.op).symm)

private theorem pull_evaluate (a : C.space ⟶ B.space) (i : B.space ⟶ X) :
    sp ρ(a) ≫ evaluate i = evaluate (a ≫ i) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (testFunctions_naturality a).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (globalFunctions.map_comp i.op a.op).symm)

private theorem evaluate_inv (a : B.space ⟶ D.space) :
    evaluate a ≫ Spec.map (testFunctions D).inv = sp ρ(a) := by
  refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  rw [testFunctions_naturality, Iso.inv_hom_id_assoc]

private theorem evaluate_isIso (B : Test) : IsIso (evaluate (𝟙 B.space)) := by
  have h : evaluate (𝟙 B.space) = Spec.map (testFunctions B).hom := by
    refine congrArg Spec.map ((congrArg (· ≫ _) (globalFunctions.map_id _)).trans
      (Category.id_comp _))
  rw [h]
  infer_instance

private theorem evaluate_structure (i : B.space ⟶ X) (f : X ⟶ D.space) :
    evaluate i ≫ Spec.map ((testFunctions D).inv ≫ globalFunctions.map f.op) = sp ρ(i ≫ f) := by
  rw [AlgebraicGeometry.Spec.map_comp, ← Category.assoc, evaluate_map, evaluate_inv]

private theorem spectra_comp (a : C.space ⟶ B.space) (b : B.space ⟶ D.space) :
    sp ρ(a ≫ b) = sp ρ(a) ≫ sp ρ(b) := by
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, sp_comp]

end Evaluation

/-- Two morphisms to an étale scheme over a base agree on an open subset. -/
private theorem equalizer_open {S T U : Scheme.{0}} (u : U ⟶ S) [Etale u] (q₁ q₂ : T ⟶ U)
    (h : q₁ ≫ u = q₂ ≫ u) : ∃ O : T.Opens, ∀ {W : Scheme.{0}} (g : W ⟶ T),
      g ≫ q₁ = g ≫ q₂ ↔ ∀ z, g z ∈ O := by
  let Δ := pullback.diagonal u
  let q := pullback.lift q₁ q₂ h
  refine ⟨q ⁻¹ᵁ Δ.opensRange, fun g ↦ ⟨fun e z ↦ ?_, fun hg ↦ ?_⟩⟩
  · have k : g ≫ q = (g ≫ q₁) ≫ Δ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, e]
    exact ⟨(g ≫ q₁) z, (congrArg (fun a : _ ⟶ pullback u u ↦ a z) k).symm⟩
  · let l := AlgebraicGeometry.IsOpenImmersion.lift Δ (g ≫ q) (by
      rintro _ ⟨z, rfl⟩
      exact hg z)
    have k : l ≫ Δ = g ≫ q := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
    have h₁ := congrArg (· ≫ pullback.fst u u) k
    have h₂ := congrArg (· ≫ pullback.snd u u) k
    simp only [Category.assoc, q, Δ, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id] at h₁ h₂
    exact h₁.symm.trans h₂

private theorem chart_near {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj) :
    ∃ (B : Test) (_ : IsTateRing B.R) (_ : IsStronglyNoetherian B.R) (i : B.space ⟶ X),
      IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base := by
  obtain ⟨W, hW, hx⟩ := isLocallyNoetherianAnalytic_def.mp hX x
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  let B := Test.ofStrong T
  let E : B.space ≅ X.restrict W := (ofPairIsoOfPresentation T B.sheaf P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨B, ‹_›, ‹_›, E.hom ≫ X.ofRestrict W, inferInstance, E.inv.hom.base ⟨x, hx⟩, ?_⟩
  exact Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hx⟩)
    (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)

private theorem lifts_at (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) (V : AnalyticEtale D.space)
    (U : (Spec (CommRingCat.of D.R)).Etale)
    (f : (functionSpace D).obj V ⟶ (Scheme.Etale.forget _).obj U) (R : Sieve U)
    (hR : R ∈ (Spec (CommRingCat.of D.R)).smallEtaleTopology U)
    (x : ((AnalyticEtale.toAdic _).obj V).obj) :
    ∃ (Z : AnalyticEtale D.space) (g : Z ⟶ V),
      (∃ (W : (Spec (CommRingCat.of D.R)).Etale) (r : W ⟶ U)
        (l : (functionSpace D).obj Z ⟶ (Scheme.Etale.forget _).obj W),
        R r ∧ l ≫ (Scheme.Etale.forget _).map r = (functionSpace D).map g ≫ f) ∧
      x ∈ Set.range ((AnalyticEtale.toAdic _).map g).hom.base := by
  have hD := test_noetherian D
  have hV := V.etale.isLocallyNoetherianAnalytic_source hD
  obtain ⟨B, _, _, i, _, w, rfl⟩ := chart_near hV x
  let fl : Spec (globalFunctions.obj (op ((AnalyticEtale.toAdic _).obj V))) ⟶ U.left := f.left
  have hf : fl ≫ U.hom = Spec.map ((testFunctions D).inv ≫ globalFunctions.map V.π.op) :=
    Over.w f
  let m := evaluate i ≫ fl
  have hm : m ≫ U.hom = sp ρ(i ≫ V.π) := by
    rw [Category.assoc, hf, evaluate_structure]
  obtain ⟨W, r, hr, hw⟩ := Stacks.EtaleCohomology.exists_mem_range_of_mem_smallEtaleTopology R hR
    (m (supportPoint B w))
  have hW : r.left ≫ U.hom = W.hom := MorphismProperty.Over.w r
  have : Etale W.hom := W.prop
  have : Etale U.hom := U.prop
  have : Etale r.left := inferInstance
  obtain ⟨C, u, l, ⟨c, rfl⟩, hl⟩ := etale_test_lift w m r.left inferInstance hw
  obtain ⟨V₀, A, v₀, b, j, m₀, hv₀, hb, ⟨t, rfl⟩, e, hm₀, hc⟩ :=
    section_factors hp (u ≫ i ≫ V.π) c W.hom inferInstance l (by
      rw [← hW, ← Category.assoc, hl, Category.assoc, hm, ← spectra_comp])
  have := hasPullback_etale V.π hV hv₀
  let P := pullback V.π v₀
  have hP := IsPullback.of_hasPullback V.π v₀
  have hPe : IsEtaleLocalDescription (pullback.fst V.π v₀ ≫ V.π) :=
    etale_product hP hD V.etale hv₀
  let z : A.space ⟶ P := pullback.lift (b ≫ u ≫ i) j (by simp only [Category.assoc, e])
  obtain ⟨N, _, _, n, _, hn⟩ := chart_near (hPe.isLocallyNoetherianAnalytic_source hD)
    (z.hom.base t)
  obtain ⟨A', α', β', _, ⟨t, rfl⟩, hαβ⟩ := Local.refineAt A.space.property z.hom n.hom hn
  let α : A'.space ⟶ A.space := ObjectProperty.homMk α'
  let β : A'.space ⟶ N.space := ObjectProperty.homMk β'
  have hαβ : α ≫ z = β ≫ n := ObjectProperty.hom_ext _ hαβ
  let n₁ := n ≫ pullback.fst V.π v₀
  let n₂ := n ≫ pullback.snd V.π v₀
  have hβ₁ : β ≫ n₁ = α ≫ b ≫ u ≫ i := by
    rw [← Category.assoc, ← hαβ, Category.assoc, pullback.lift_fst]
  have hβ₂ : β ≫ n₂ = α ≫ j := by
    rw [← Category.assoc, ← hαβ, Category.assoc, pullback.lift_snd]
  let q₁ := evaluate n₁ ≫ fl
  let q₂ := (sp ρ(n₂) ≫ m₀) ≫ r.left
  have hq₂ : q₂ ≫ U.hom = sp ρ(n₂ ≫ v₀) := by
    rw [Category.assoc, hW, Category.assoc, hm₀, ← spectra_comp]
  have hq : q₁ ≫ U.hom = q₂ ≫ U.hom := by
    rw [hq₂, Category.assoc, hf, evaluate_structure, Category.assoc, Category.assoc,
      pullback.condition]
  have hβ : sp ρ(β) ≫ q₁ = sp ρ(β) ≫ q₂ := by
    have h₁ : sp ρ(β) ≫ q₁ = sp ρ(α ≫ b ≫ u) ≫ m := by
      rw [← Category.assoc, pull_evaluate, hβ₁, ← Category.assoc (sp _), pull_evaluate]
      simp only [Category.assoc]
    have h₂ : sp ρ(β) ≫ q₂ = sp ρ(α) ≫ sp ρ(b) ≫ sp ρ(u) ≫ m := by
      have h : sp ρ(β) ≫ sp ρ(n₂) ≫ m₀ = sp ρ(α) ≫ sp ρ(b) ≫ l := by
        rw [← Category.assoc, ← spectra_comp, hβ₂, spectra_comp, Category.assoc, hc]
      rw [← hl, ← Category.assoc, h]
      simp only [Category.assoc]
    rw [h₁, h₂, spectra_comp, spectra_comp]
    simp only [Category.assoc]
  obtain ⟨O, hO⟩ := equalizer_open U.hom q₁ q₂ hq
  have ht : supportPoint N (β.hom.base t) ∈ O := by
    rw [← supportPoint_map]
    exact (hO _).mp hβ _
  obtain ⟨N', ν, _, ⟨s, hs⟩, hν⟩ := shrink_into _ O ht
  have hν := (hO _).mpr hν
  let Z := AnalyticEtale.mk (ν ≫ n₁ ≫ V.π) (by
    have h := (hPe.isOpenImmersion_comp n).isOpenImmersion_comp ν
    simpa only [n₁, Category.assoc] using h)
  let g : Z ⟶ V := AnalyticEtale.homMk (ν ≫ n₁) (Category.assoc _ _ _)
  have := evaluate_isIso N'
  let k : Spec (globalFunctions.obj (op N'.space)) ⟶ W.left :=
    inv (evaluate (𝟙 N'.space)) ≫ sp ρ(ν ≫ n₂) ≫ m₀
  have hk : evaluate (𝟙 N'.space) ≫ k = sp ρ(ν ≫ n₂) ≫ m₀ := IsIso.hom_inv_id_assoc _ _
  have hk₁ : k ≫ W.hom = Spec.map ((testFunctions D).inv ≫
      globalFunctions.map (ν ≫ n₁ ≫ V.π).op) := by
    apply (cancel_epi (evaluate (𝟙 N'.space))).mp
    rw [evaluate_structure, Category.id_comp, ← Category.assoc, hk, Category.assoc, hm₀,
      ← spectra_comp]
    simp only [n₁, n₂, Category.assoc, pullback.condition]
  have hk₂ : k ≫ r.left = Spec.map (globalFunctions.map (ν ≫ n₁).op) ≫ fl := by
    apply (cancel_epi (evaluate (𝟙 N'.space))).mp
    have h₁ : evaluate (𝟙 N'.space) ≫ Spec.map (globalFunctions.map (ν ≫ n₁).op) ≫ fl =
        sp ρ(ν) ≫ q₁ := by
      rw [← Category.assoc, evaluate_map, Category.id_comp, ← pull_evaluate, Category.assoc]
    have h₂ : evaluate (𝟙 N'.space) ≫ k ≫ r.left = sp ρ(ν) ≫ q₂ := by
      rw [← Category.assoc, hk, spectra_comp]
      simp only [q₂, Category.assoc]
    rw [h₂, ← hν]
    exact h₁.symm
  refine ⟨Z, g, ⟨W, r, Over.homMk k hk₁, hr, Over.OverMorphism.ext hk₂⟩, s, ?_⟩
  have h₁ : (ν ≫ n₁).hom.base s = n₁.hom.base (β.hom.base t) :=
    congrArg n₁.hom.base hs
  have h₂ : n₁.hom.base (β.hom.base t) = i.hom.base (u.hom.base (b.hom.base (α.hom.base t))) :=
    congrArg (fun a : A'.space ⟶ _ ↦ a.hom.base t) hβ₁
  exact h₁.trans h₂

/-- Paper: Sch1 Theorem 9.3 (comparison of étale sites); Complete Theorem I.3.5.3.2, p. 103. A
morphism from the functions on an étale space over a strongly noetherian affinoid to an étale
scheme lifts to an étale covering of the scheme after an étale covering of the space. -/
theorem functions_lift (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
    (hp : IsPseudoUniformizer (p : D.R)) :
    Bridge.LiftsLocally (AnalyticEtale.topology D.space)
      (Spec (CommRingCat.of D.R)).smallEtaleTopology (functionSpace D)
      (Scheme.Etale.forget _) := by
  intro V U f R hR
  refine ⟨{ arrows := fun Z g ↦ ∃ (W : (Spec (CommRingCat.of D.R)).Etale) (r : W ⟶ U)
                (l : (functionSpace D).obj Z ⟶ (Scheme.Etale.forget _).obj W),
                R r ∧ l ≫ (Scheme.Etale.forget _).map r = (functionSpace D).map g ≫ f
            downward_closed := ?_ }, ?_, fun Z g hg ↦ hg⟩
  · rintro Z Z' g ⟨W, r, l, hr, h⟩ a
    refine ⟨W, r, (functionSpace D).map a ≫ l, hr, ?_⟩
    rw [Category.assoc, h, Functor.map_comp, Category.assoc]
  · refine (AnalyticEtale.mem_topology (test_noetherian D)).mpr fun x ↦ ?_
    obtain ⟨Z, g, h, hx⟩ := lifts_at D hp V U f R hR x
    exact ⟨Z, g, h, hx⟩

end Masullo.Complete.BettiLattices.FormalGluing
