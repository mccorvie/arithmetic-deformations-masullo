module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Basic

/-! # Mixed PD maps on polynomial presentations

A continuous endomorphism inducing the original residue on each variable
can be put on the first block, while the second retains the variables.
Uniqueness on the two blocks gives all the required naturality identities.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDPrism

open CategoryTheory Masullo.ADII Masullo.ADII.Affine ClassicalCech
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
section Substitution
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Substituting lifts of the same residue classes respects the joint kernel.
First descend through the relation q = 1, then use the ordinary PD envelope. -/
theorem substitute_variables {T : DividedPowerRing.{0}} (g : U.specialEnvelope.object ⟶ T)
    (x : Fin e → T)
    (hx : ∀ i, x i - g (algebraMap P[e] U.C (MvPolynomial.X i)) ∈ T.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ T,
      ∀ i, f (algebraMap P[e] U.C (MvPolynomial.X i)) = x i := by
  let Q := trunc (CommAlgCat.of P[e] P[e]) 1
  let a := g.toRingHom.comp (algebraMap P[e] U.C)
  let p := MvPolynomial.eval₂Hom (a.comp MvPolynomial.C) x
  let q := Ideal.Quotient.mk T.ideal
  have he : q.comp p = q.comp a := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext fun r => congrArg q (MvPolynomial.eval₂Hom_C _ _ r)
    · intro i
      exact (congrArg q (MvPolynomial.eval₂Hom_X' _ _ i)).trans
        (Ideal.Quotient.eq.mpr (hx i))
  have hk : level (parameter (CommAlgCat.of P[e] P[e])) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change p (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    have hh : algebraMap P[e] Q (MvPolynomial.C h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
    exact (congrArg (g.toRingHom.comp U.specialEnvelope.algebraMap.toRingHom) hh).trans (map_zero _)
  let b : Q →+* T := Ideal.Quotient.lift _ p hk
  have hb : b.comp (algebraMap P[e] Q) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P[e] Q)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    intro y hy
    change p y ∈ T.ideal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine (RingHom.congr_fun he y).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
    exact g.ideal_comp (Ideal.mem_map_of_mem _
      (U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hy))))
  obtain ⟨f, hf⟩ := exists_lift U.specialEnvelope T b hc
  refine ⟨f, fun i => (RingHom.congr_fun hf (algebraMap P[e] Q (MvPolynomial.X i))).trans ?_⟩
  exact (RingHom.congr_fun hb _).trans (MvPolynomial.eval₂Hom_X' _ _ i)

end Substitution

variable (U : Sm) (V : generatingSets U.obj)
local notation "d" => V.val.card
local notation "D[" n "]" => stageRing U V n

/-- A labelled variable at the indicated vertex in the completion. -/
@[expose] def variableAt {n : ℕ} (j : Fin (n+1)) (i : Fin d) : pdCompletion D[n] :=
  toPDCompletion _ (stageVariable U V j i)

theorem reindex_var {n m : ℕ} (u : Fin (n+1) → Fin (m+1)) (j i) :
    pdCompletionFunctor.map (stageReindex U V u) (variableAt U V j i) =
      variableAt U V (u j) i :=
  (pdCompletion_map_of _ _).trans (congrArg (toPDCompletion _) (stageReindex_variable U V u j i))

theorem stageExt {n : ℕ} {T : DividedPowerRing.{0}}
    {f g : pdCompletion D[n] ⟶ pdCompletion T}
    (hf : FactorialContinuous f) (hg : FactorialContinuous g)
    (h : ∀ j i, f (variableAt U V j i) = g (variableAt U V j i)) : f = g :=
  pdCompletion_hom_ext hf hg (stageRing_ext U V _ _ h)

theorem substitute {n m : ℕ} (u : Fin (n+1) → Fin (m+1))
    (x : Fin (n+1) → Fin d → pdCompletion D[m])
    (h : ∀ j i, x j i - variableAt U V (u j) i ∈ (pdCompletion D[m]).ideal) :
    ∃ f : pdCompletion D[n] ⟶ pdCompletion D[m], FactorialContinuous f ∧
      ∀ j i, f (variableAt U V j i) = x j i := by
  let y (k : Fin ((n+1)*d)) := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let g := stageReindex U V u ≫ toPDCompletion _
  obtain ⟨f, hf⟩ := substitute_variables ((stage U V).blocks n) g y (by
    intro k
    obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [y, Equiv.symm_apply_apply]
    change x j i - toPDCompletion _ (stageReindex U V u (stageVariable U V j i)) ∈ _
    rw [stageReindex_variable]
    exact h j i)
  refine ⟨liftPD f, liftPD_continuous f, fun j i => (liftPD_apply_of f _).trans
    ((hf (finProdFinEquiv (j,i))).trans ?_)⟩
  simp only [y, Equiv.symm_apply_apply]

private theorem mixed {n : ℕ} (f : pdCompletion D[n] ⟶ pdCompletion D[n])
    (h : ∀ j i, f (variableAt U V j i) - variableAt U V j i ∈ (pdCompletion D[n]).ideal) :
    ∃ m : pdCompletion D[n+1+n] ⟶ pdCompletion D[n], FactorialContinuous m ∧
      (∀ j i, m (variableAt U V (n := n+1+n) (Fin.castAdd (n+1) j) i) = f (variableAt U V j i)) ∧
      ∀ j i, m (variableAt U V (n := n+1+n) (Fin.natAdd (n+1) j) i) = variableAt U V j i := by
  let u := Fin.append (id : Fin (n+1) → _) (id : Fin (n+1) → _)
  let y := Fin.append (fun j : Fin (n+1) => fun i => f (variableAt U V j i))
    (fun j : Fin (n+1) => variableAt U V j)
  obtain ⟨m, hm, he⟩ := substitute U V (n := n+1+n) (m := n) u y (by
    intro j i
    cases j using Fin.addCases (m := n+1) (n := n+1) <;>
      simp only [u, y, Fin.append_left, Fin.append_right, id_eq]
    · exact h _ _
    · rw [sub_self]
      exact Ideal.zero_mem _)
  refine ⟨m, hm, fun j i => (he _ _).trans ?_, fun j i => (he _ _).trans ?_⟩
  · simp only [y, Fin.append_left]
  · simp only [y, Fin.append_right]

/-- The two blocks of the endomorphism specialize to the given map and
the identity. All component maps are continuous PD morphisms. -/
@[expose] def SameResidue (u : PDnerve (poly V) U ⟶ PDnerve (poly V) U) : Prop :=
  ∀ a : Δ, ∃ f : pdCompletion D[a.len] ⟶ pdCompletion D[a.len], FactorialContinuous f ∧
    (∀ x : pdCompletion D[a.len], u.app a x = f x) ∧
    ∀ j i, f (variableAt U V j i) - variableAt U V j i ∈ (pdCompletion D[a.len]).ideal

private theorem mixed_natural (u : PDnerve (poly V) U ⟶ PDnerve (poly V) U)
    {a b : Δ} (θ : a ⟶ b)
    (f : pdCompletion D[a.len] ⟶ pdCompletion D[a.len])
    (g : pdCompletion D[b.len] ⟶ pdCompletion D[b.len])
    (ef : ∀ x : pdCompletion D[a.len], u.app a x = f x)
    (eg : ∀ x : pdCompletion D[b.len], u.app b x = g x)
    (m : pdCompletion D[a.len+1+a.len] ⟶ pdCompletion D[a.len])
    (p : pdCompletion D[b.len+1+b.len] ⟶ pdCompletion D[b.len])
    (hm : FactorialContinuous m) (hp : FactorialContinuous p)
    (ml : ∀ j i, m (variableAt U V (n := a.len+1+a.len) (Fin.castAdd (a.len+1) j) i) =
      f (variableAt U V j i))
    (mr : ∀ j i, m (variableAt U V (n := a.len+1+a.len) (Fin.natAdd (a.len+1) j) i) =
      variableAt U V j i)
    (pl : ∀ j i, p (variableAt U V (n := b.len+1+b.len) (Fin.castAdd (b.len+1) j) i) =
      g (variableAt U V j i))
    (pr : ∀ j i, p (variableAt U V (n := b.len+1+b.len) (Fin.natAdd (b.len+1) j) i) =
      variableAt U V j i) :
    pdCompletionFunctor.map (stageReindex U V (double.map θ).toOrderHom) ≫ p =
      m ≫ pdCompletionFunctor.map (stageReindex U V θ.toOrderHom) := by
  refine stageExt U V (hp.comp (liftPD_continuous _)) ((liftPD_continuous _).comp hm) ?_
  intro j i
  let r := pdCompletionFunctor.map (stageReindex U V θ.toOrderHom)
  change p (pdCompletionFunctor.map (stageReindex U V (n := a.len+1+a.len)
    (m := b.len+1+b.len) (twice θ.toOrderHom)) (variableAt U V j i)) =
      r (m (variableAt U V j i))
  erw [reindex_var]
  cases j using Fin.addCases (m := a.len+1) (n := a.len+1) with
  | left j =>
    erw [twice_left, pl, ml]
    have h : g (r (variableAt U V j i)) = r (f (variableAt U V j i)) :=
      (eg _).symm.trans ((CategoryTheory.congr_fun (u.naturality θ) (variableAt U V j i)).trans
        (congrArg r (ef _)))
    exact (congrArg g (reindex_var U V θ.toOrderHom j i)).symm.trans h
  | right j =>
    erw [twice_right, pr, mr]
    exact (reindex_var U V θ.toOrderHom j i).symm

theorem contracts_of_same (u : PDnerve (poly V) U ⟶ PDnerve (poly V) U)
    (h : SameResidue U V u) : Contracts u := by
  choose f cf ef hf using h
  choose m hm ml mr using fun a => mixed U V (f a) (hf a)
  let t : double ⋙ PDnerve (poly V) U ⟶ PDnerve (poly V) U := {
    app := fun a => CommRingCat.ofHom (m a).toRingHom
    naturality := fun {a b} θ => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (mixed_natural U V u θ (f a) (f b) (ef a) (ef b)
        (m a) (m b) (hm a) (hm b) (ml a) (mr a) (ml b) (mr b)) x }
  refine ⟨t, NatTrans.ext (funext fun a => ?_), NatTrans.ext (funext fun a => ?_)⟩
  · have w : pdCompletionFunctor.map (stageReindex U V (first.app a).toOrderHom) ≫ m a = f a := by
      refine stageExt U V ((hm a).comp (liftPD_continuous _)) (cf a) ?_
      intro j i
      exact (congrArg (m a) (reindex_var U V (first.app a).toOrderHom j i)).trans (ml a j i)
    exact ConcreteCategory.hom_ext _ _ fun x => (ConcreteCategory.congr_hom w x).trans (ef a x).symm
  · have w : pdCompletionFunctor.map (stageReindex U V (second.app a).toOrderHom) ≫ m a =
        𝟙 (pdCompletion D[a.len]) := by
      refine stageExt U V ((hm a).comp (liftPD_continuous _)) (fun n => ⟨n, fun _ _ e => e⟩) ?_
      intro j i
      exact (congrArg (m a) (reindex_var U V (second.app a).toOrderHom j i)).trans (mr a j i)
    exact ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom w x

section Transport

variable {A B : Δ ⥤ CommRingCat.{0}}

/-- Transport the entire prism along an isomorphism of nerves. -/
theorem of_iso (e : A ≅ B) {u : A ⟶ A} {v : B ⟶ B} (w : u ≫ e.hom = e.hom ≫ v)
    (h : Contracts v) : Contracts u := by
  obtain ⟨m, l, r⟩ := h
  refine ⟨Functor.whiskerLeft double e.hom ≫ m ≫ e.inv, ?_, ?_⟩
  · apply NatTrans.ext
    funext a
    have ht := NatTrans.congr_app l a
    change B.map (first.app a) ≫ m.app a = v.app a at ht
    change A.map (first.app a) ≫ e.hom.app _ ≫ m.app a ≫ e.inv.app a = u.app a
    rw [← Category.assoc, e.hom.naturality, Category.assoc, ← Category.assoc (B.map _),
      ht]
    change e.hom.app a ≫ v.app a ≫ e.inv.app a = u.app a
    rw [← Category.assoc, ← NatTrans.comp_app, ← w, NatTrans.comp_app, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  · apply NatTrans.ext
    funext a
    have ht := NatTrans.congr_app r a
    change B.map (second.app a) ≫ m.app a = 𝟙 _ at ht
    change A.map (second.app a) ≫ e.hom.app _ ≫ m.app a ≫ e.inv.app a = 𝟙 _
    rw [← Category.assoc, e.hom.naturality, Category.assoc, ← Category.assoc (B.map _),
      ht]
    change e.hom.app a ≫ 𝟙 _ ≫ e.inv.app a = 𝟙 _
    rw [Category.id_comp, Iso.hom_inv_id_app]

end Transport

/-- Evaluation on all the copies of R. -/
@[expose] def evaluation : PDnerve (poly V) U ⟶ PDnerve U U :=
  Functor.whiskerRight (stagePDTransformation U V) pdRings

/-- Chosen simultaneous lift on the list, respecting all vertex operators. -/
@[expose] def sectionMap : PDnerve U U ⟶ PDnerve (poly V) U where
  app a := CommRingCat.ofHom (liftPD (stageSectionPD U V (vertex_eq_tensorInclusion U) a.len)).toRingHom
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (stageSectionPD_natural U V (vertex_eq_tensorInclusion U)
      θ.toOrderHom) x

end Masullo.Complete.Crystals.PDPrism

namespace Masullo.Complete.Crystals.PDPrism
open CategoryTheory Masullo.ADII.Site.Lifting
variable {A B C D : SimplexCategory ⥤ CommRingCat.{0}}

/-- Conjugate the comparison, keeping the actual forward map fixed. -/
theorem comparison_iso (u : A ⟶ B) (e : A ≅ C) (d : B ≅ D)
    (v : D ⟶ C)
    (h : Contracts ((e.inv ≫ u ≫ d.hom) ≫ v))
    (k : Contracts (v ≫ e.inv ≫ u ≫ d.hom)) :
    (bc u).IsEquivalence ∧ H012 u := by
  apply comparison u (d.hom ≫ v ≫ e.inv)
  · apply of_iso e _ h
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · apply of_iso d _ k
    simp only [Category.assoc]

end Masullo.Complete.Crystals.PDPrism
