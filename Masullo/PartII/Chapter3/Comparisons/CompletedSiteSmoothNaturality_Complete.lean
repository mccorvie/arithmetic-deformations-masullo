module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Value
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama
import StacksFrontier.Homology.DerivedComplete.CechReflection
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-!
# Maps which are universal for complete targets

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). A map of complexes over `A` is called
`PrimeUniversal` if it induces bijections on maps into all complexes which are derived complete at a
generator of `I` and at `p`. This holds for a map which is an equivalence on the closed fibre, and for
the unit of derived `(p, I)`-completion after a change of universe. Such a map between complete
complexes is an isomorphism. The cochains on smooth tests with values in the completed envelopes are
complete.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Masullo.PartII.Chapter2 DerivedComplete TauCeti
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Universal

variable {A : Type u} [CommRing A] (b p : A)
  {X Y Z : DerivedCategory (ModuleCat.{u+1} A)}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The map `s` is universal among the maps to
complexes which are derived complete at `b` and at `p`. -/
@[expose] def PrimeUniversal (s : X ⟶ Y) : Prop :=
  ∀ E : DerivedCategory (ModuleCat.{u+1} A), IsDerivedCompleteAt E b → IsDerivedCompleteAt E p →
    Function.Bijective fun q : Y ⟶ E => s ≫ q

variable {b p}

/-- An isomorphism is universal. -/
theorem PrimeUniversal.of_isIso (s : X ⟶ Y) (hs : IsIso s) : PrimeUniversal b p s :=
  fun _ _ _ => ⟨fun _ _ h => (cancel_epi s).mp h, fun q => ⟨inv s ≫ q, IsIso.hom_inv_id_assoc s q⟩⟩

/-- Universal maps compose. -/
theorem PrimeUniversal.comp {s : X ⟶ Y} {t : Y ⟶ Z} (hs : PrimeUniversal b p s)
    (ht : PrimeUniversal b p t) : PrimeUniversal b p (s ≫ t) := by
  intro E hb hp
  have h : (fun q : Z ⟶ E => (s ≫ t) ≫ q) = (fun q : Y ⟶ E => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => Category.assoc s t q
  exact h ▸ (hs E hb hp).comp (ht E hb hp)

/-- If a composite and its first map are universal, then so is the second one. -/
theorem PrimeUniversal.of_comp {s : X ⟶ Y} {t : Y ⟶ Z} (hs : PrimeUniversal b p s)
    (h : PrimeUniversal b p (s ≫ t)) : PrimeUniversal b p t := by
  intro E hb hp
  have e : (fun q : Z ⟶ E => (s ≫ t) ≫ q) = (fun q : Y ⟶ E => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => Category.assoc s t q
  exact (Function.Bijective.of_comp_iff' (hs E hb hp) _).mp (e ▸ h E hb hp)

/-- If a composite and its second map are universal, then so is the first one. -/
theorem PrimeUniversal.of_follow {s : X ⟶ Y} {t : Y ⟶ Z} (ht : PrimeUniversal b p t)
    (h : PrimeUniversal b p (s ≫ t)) : PrimeUniversal b p s := by
  intro E hb hp
  have e : (fun q : Z ⟶ E => (s ≫ t) ≫ q) = (fun q : Y ⟶ E => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => Category.assoc s t q
  exact (Function.Bijective.of_comp_iff _ (ht E hb hp)).mp (e ▸ h E hb hp)

/-- A universal map between complete complexes is an isomorphism. -/
theorem PrimeUniversal.isIso {s : X ⟶ Y} (hs : PrimeUniversal b p s)
    (hX : IsDerivedCompleteAt X b ∧ IsDerivedCompleteAt X p)
    (hY : IsDerivedCompleteAt Y b ∧ IsDerivedCompleteAt Y p) : IsIso s := by
  obtain ⟨t, ht⟩ := (hs X hX.1 hX.2).surjective (𝟙 X)
  change s ≫ t = 𝟙 X at ht
  refine ⟨t, ht, (hs Y hY.1 hY.2).injective ?_⟩
  rw [← Category.assoc, ht, Category.id_comp, Category.comp_id]

/-- A map which is an equivalence up to inverting `b`, or up to inverting `p`, is universal. -/
theorem PrimeUniversal.of_scalarEquiv {s : X ⟶ Y} (h : ScalarEquiv b s ∨ ScalarEquiv p s) :
    PrimeUniversal b p s :=
  fun _ hb hp => h.elim (fun h => h.bijective hb) fun h => h.bijective hp

private theorem orthogonal_bijective {W E : DerivedCategory (ModuleCat.{u+1} A)}
    {s : X ⟶ Y} {v : Y ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk s v w ∈ distTriang _)
    (hW : IsLeftOrthogonalShifts E W) : Function.Bijective fun q : Y ⟶ E => s ≫ q := by
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (q - q') (by
      change s ≫ (q - q') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    have h₂ : r = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u+1} A)) ℤ).hom.app W)]
      exact (hW 0 _).trans comp_zero.symm
    rw [hr, h₂]
    exact comp_zero
  · obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) q (hW (-1) _)
    exact ⟨r, hr.symm⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). A map which is an equivalence on the closed
fibre is universal. -/
theorem PrimeUniversal.of_closedFibre {s : X ⟶ Y} (hs : ClosedFibreIso b p s) :
    PrimeUniversal b p s := by
  intro E hb hp
  obtain ⟨W, v, w, ht, W', g, d, ht', hi⟩ := hs
  refine orthogonal_bijective ht (isLeftOrthogonalShifts_of_distTriang hb ht' ?_)
  obtain ⟨W'', v', w', ht''⟩ := distinguished_cocone_triangle (p • 𝟙 W')
  have hz : IsZero W'' := (Triangle.isZero₃_iff_isIso₁ _ ht'').mpr hi
  exact isLeftOrthogonalShifts_of_distTriang hp ht'' fun k q =>
    ((shiftFunctor _ k).map_isZero hz).eq_of_src _ _

end Universal

section Completion

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes)

local notation "b" => UncompletedSiteCompletion.generator N
local notation "K" => Ideal.span {(Nat.cast (Subtype.val p) : A)} ⊔ AllOrders.Prism.I G
local notation "uO" => primeCompletionUnitO G p

-- The unit of derived `(p, I)`-completion is the completion at the generator of `I` followed by the
-- completion at `p`.
private theorem unit_factor (X : DerivedCategory (ModuleCat.{u} A)) :
    ∃ (X₁ X₂ : DerivedCategory (ModuleCat.{u} A)) (s : X ⟶ X₁) (t : X₁ ⟶ X₂)
      (e : (primeCompletionO G p).obj X ≅ X₂),
      ScalarEquiv b s ∧ ScalarEquiv (p.val : A) t ∧ (uO).app X ≫ e.hom = s ≫ t := by
  let C₁ := completionFunctor (Ideal.span {b}) (Submodule.fg_span_singleton _)
  let C₂ := completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)
  let s := (completionUnit (Ideal.span {b}) (Submodule.fg_span_singleton _)).app X
  let t := (completionUnit (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).app (C₁.obj X)
  have hs : ScalarEquiv b s := completionUnit_scalarEquiv b X
  have ht : ScalarEquiv (p.val : A) t := completionUnit_scalarEquiv (p.val : A) (C₁.obj X)
  have hK : K = Ideal.span {(p.val : A)} ⊔ Ideal.span {b} :=
    congrArg (Ideal.span {(p.val : A)} ⊔ ·) (generator_spec N).1
  have hb₁ : IsDerivedCompleteAt (C₁.obj X) b :=
    (complete_span_iff _ _).mp (completion_reflection _ _ X).1
  have hX : _root_.IsDerivedComplete K (C₂.obj (C₁.obj X)) := by
    rw [hK, complete_sup_iff]
    exact ⟨(complete_span_iff _ _).mp (completion_reflection _ _ _).1,
      completionUnit_complete _ _ _ hb₁⟩
  have h := completion_reflection K ((Submodule.fg_span_singleton _).sup (prismFg_I G)) X
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_universal (_root_.IsDerivedComplete K) h.1 hX h.2
    (t := s ≫ t) fun E hE => by
      rw [hK, complete_sup_iff] at hE
      have e : (fun q : C₂.obj (C₁.obj X) ⟶ E => (s ≫ t) ≫ q) =
          (fun q : C₁.obj X ⟶ E => s ≫ q) ∘ fun q => t ≫ q := funext fun q => Category.assoc s t q
      exact e ▸ (hs.bijective hE.2).comp (ht.bijective hE.1)
  exact ⟨_, _, s, t, e, hs, ht, he⟩

private theorem raise_smul (a : A) (Y : DerivedCategory (ModuleCat.{u} A)) :
    (raise A).map (a • 𝟙 Y) = a • 𝟙 ((raise A).obj Y) := by
  let U : ModuleCat.{u} A ⥤ ModuleCat.{u+1} A := ModuleCat.uliftFunctor.{u+1,u} A
  exact (U.mapDerivedCategory.map_smul a (𝟙 Y)).trans
    (congrArg (a • ·) (U.mapDerivedCategory.map_id Y))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). The unit of derived `(p, I)`-completion is
universal also in the universe of the test category. -/
theorem raised_unit_universal (X : DerivedCategory (ModuleCat.{u} A)) :
    PrimeUniversal b (p.val : A) ((raise A).map ((uO).app X)) := by
  let U : ModuleCat.{u} A ⥤ ModuleCat.{u+1} A := ModuleCat.uliftFunctor.{u+1,u} A
  obtain ⟨X₁, X₂, s, t, e, hs, ht, h⟩ := unit_factor N p X
  have h₁ : ScalarEquiv b ((raise A).map s) := hs.map U.mapDerivedCategory (raise_smul b)
  have h₂ : ScalarEquiv (p.val : A) ((raise A).map t) :=
    ht.map U.mapDerivedCategory (raise_smul (p.val : A))
  have h₃ : PrimeUniversal b (p.val : A) ((raise A).map ((uO).app X) ≫ (raise A).map e.hom) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
    exact (PrimeUniversal.of_scalarEquiv (.inl h₁)).comp (.of_scalarEquiv (.inr h₂))
  exact .of_follow (.of_isIso _ ((raise A).mapIso e).isIso_hom) h₃

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (proof). A map which becomes an isomorphism after
derived `(p, I)`-completion is universal in the universe of the test category. -/
theorem raised_universal_of_isIso {X Y : DerivedCategory (ModuleCat.{u} A)} (s : X ⟶ Y)
    (hs : IsIso ((primeCompletionO G p).map s)) :
    PrimeUniversal b (p.val : A) ((raise A).map s) := by
  have h : (raise A).map s ≫ (raise A).map ((uO).app Y) =
      (raise A).map ((uO).app X) ≫ (raise A).map ((primeCompletionO G p).map s) :=
    ((raise A).map_comp _ _).symm.trans ((congrArg (raise A).map ((uO).naturality s)).trans
      ((raise A).map_comp _ _))
  refine .of_follow (raised_unit_universal N p Y) ?_
  rw [h]
  exact (raised_unit_universal N p X).comp (.of_isIso _ (Functor.map_isIso _ _))

variable (J : JointCompletion N)

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "Ib" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (Ideal.span {(Nat.cast (Subtype.val p) : Â)} ⊔ GlobalPrism.I (JointCompletion.prism J))

/-- The total complex of a cosimplicial `B`-algebra whose terms are derived complete is complete over
the original base, at the generator of `I` and at `p`. -/
theorem total_complete (C : CosimplicialObject (CommAlgCat.{u+1} B))
    (h : ∀ a, TauCeti.IsDerivedComplete Ib (C.obj a)) :
    IsDerivedCompleteAt ((V).obj ((Rs).obj ((total B).obj C))) b ∧
      IsDerivedCompleteAt ((V).obj ((Rs).obj ((total B).obj C))) (p.val : A) := by
  have h₁ := restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) C h
  have hK : (K).map (algebraMap A Â) = Ideal.span {(p.val : Â)} ⊔ J.prism.I := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, J.ideal_eq]
  have h₂ : _root_.IsDerivedComplete K ((V).obj ((Rs).obj ((total B).obj C))) :=
    (isDerivedComplete_restrictScalars_iff A Â (algebraMap A Â) _ _).mpr (hK ▸ h₁)
  exact ⟨h₂ b (Ideal.mem_sup_right ((generator_spec N).1 ▸ Ideal.mem_span_singleton_self _)),
    h₂ (p.val : A) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))⟩

end Completion

end Masullo.ADIV.CompletedEtaleComparison
