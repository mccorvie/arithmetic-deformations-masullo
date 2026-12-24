module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Mixed
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_List

/-! # Changing the finite list of generators

Choose a polynomial in the old generators for each label of the new
list. Its extension gives the reverse arrow. The two composites preserve
residues on the generators, so both admit the mixed prism.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine ClassicalCech Masullo.ADII.Site.Lifting
open PDPrism
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory

namespace PDPrism
variable (U : Sm) (V W : generatingSets U.obj)

private def label (i : Fin V.val.card) : U.obj := (V.val.equivFin.symm i).val

private theorem exists_poly (x : U.obj) :
    ∃ p : MvPolynomial (Fin V.val.card) ℤ, MvPolynomial.aeval (label U V) p = x := by
  have hr : Set.range (label U V) = (V.val : Set U.obj) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (V.val.equivFin.symm i).property
    · intro hy
      obtain ⟨i, hi⟩ := V.val.equivFin.symm.surjective ⟨y,hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have h : (MvPolynomial.aeval (R := ℤ) (label U V)).range = ⊤ := by
    rw [MvPolynomial.aeval_range, hr]
    exact V.property
  exact (show x ∈ (MvPolynomial.aeval (R := ℤ) (label U V)).range by rw [h]; exact trivial)

private def rep {n : ℕ} (j : Fin (n+1)) (x : U.obj) : pdCompletion (stageRing U V n) :=
  MvPolynomial.aeval (variableAt U V j) (exists_poly U V x).choose

private theorem rep_eval {n : ℕ} (j : Fin (n+1)) (x : U.obj) {T : Type} [CommRing T]
    (f : pdCompletion (stageRing U V n) →+* T) (g : U.obj →+* T)
    (h : ∀ i, f (variableAt U V j i) = g (label U V i)) :
    f (rep U V j x) = g x := by
  let p := (exists_poly U V x).choose
  refine (MvPolynomial.comp_aeval_apply _ f.toIntAlgHom p).trans ?_
  have he : (fun i => f.toIntAlgHom (variableAt U V j i)) = fun i => g.toIntAlgHom (label U V i) :=
    funext h
  rw [he, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval (label U V) p = x from
    (exists_poly U V x).choose_spec]
  rfl

private theorem rep_natural {n m : ℕ} (u : Fin (n+1) → Fin (m+1)) (j) (x : U.obj) :
    pdCompletionFunctor.map (stageReindex U V u) (rep U V j x) = rep U V (u j) x := by
  let f := pdCompletionFunctor.map (stageReindex U V u)
  refine (MvPolynomial.comp_aeval_apply _ f.toRingHom.toIntAlgHom
    (exists_poly U V x).choose).trans ?_
  have he : (fun i => f.toRingHom.toIntAlgHom (variableAt U V j i)) = variableAt U V (u j) :=
    funext (reindex_var U V u j)
  rw [he]
  rfl

private theorem rep_res {n : ℕ} (j : Fin (n+1)) (x : U.obj) :
    rep U V j x - stageLift U V j x ∈ (pdCompletion (stageRing U V n)).ideal := by
  let q := Ideal.Quotient.mk (pdCompletion (stageRing U V n)).ideal
  exact Ideal.Quotient.eq.mp (rep_eval U V j x q (q.comp (stageLift U V j))
    (fun i => (Ideal.Quotient.eq.mpr (stageLift_variable U V j i)).symm))

private theorem reverseLevel (n : ℕ) :
    ∃ g : pdCompletion (stageRing U W n) ⟶ pdCompletion (stageRing U V n), FactorialContinuous g ∧
      ∀ j i, g (variableAt U W j i) = rep U V j (label U W i) := by
  let b := stagePD U W n ≫ stageSectionPD U V (vertex_eq_tensorInclusion U) n
  let y (k : Fin ((n+1)*W.val.card)) :=
    rep U V (finProdFinEquiv.symm k).1 (label U W (finProdFinEquiv.symm k).2)
  obtain ⟨f, hf⟩ := substitute_variables ((stage U W).blocks n) b y (by
    intro k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [y, Equiv.symm_apply_apply]
    change rep U V j (label U W i) - stageSectionPD U V (vertex_eq_tensorInclusion U) n
      (stagePD U W n (stageVariable U W j i)) ∈ _
    erw [stagePD_variable, stageSectionPD_vertex]
    exact rep_res U V j _)
  refine ⟨liftPD f, liftPD_continuous f, fun j i => (liftPD_apply_of f _).trans
    ((hf (finProdFinEquiv (j,i))).trans ?_)⟩
  simp only [y, Equiv.symm_apply_apply]

private theorem reverseNat :
    ∃ v : PDnerve (poly W) U ⟶ PDnerve (poly V) U, ∀ a : Δ,
      ∃ g : pdCompletion (stageRing U W a.len) ⟶ pdCompletion (stageRing U V a.len),
      FactorialContinuous g ∧ (∀ x : pdCompletion (stageRing U W a.len), v.app a x = g x) ∧
      ∀ j i, g (variableAt U W j i) = rep U V j (label U W i) := by
  choose g c h using reverseLevel U V W
  have hn {a b : Δ} (θ : a ⟶ b) :
      pdCompletionFunctor.map (stageReindex U W θ.toOrderHom) ≫ g b.len =
        g a.len ≫ pdCompletionFunctor.map (stageReindex U V θ.toOrderHom) := by
    apply stageExt U W ((c _).comp (liftPD_continuous _)) ((liftPD_continuous _).comp (c _))
    intro j i
    exact (congrArg (g _) (reindex_var U W θ.toOrderHom j i)).trans
      ((h _ _ _).trans ((congrArg (pdCompletionFunctor.map (stageReindex U V θ.toOrderHom))
        (h _ j i)).trans (rep_natural U V _ j _)).symm)
  exact ⟨{ app := fun a => CommRingCat.ofHom (g a.len).toRingHom
           naturality := fun {_ _} θ => ConcreteCategory.hom_ext _ _ fun x =>
             ConcreteCategory.congr_hom (hn θ) x },
    fun a => ⟨g _, c _, fun _ => rfl, h _⟩⟩

end PDPrism


section
variable (U : Sm) {V W : generatingSets U.obj}

private theorem enlargement (hVW : V ≤ W) (a : Δ) :
    let u := (redListIso U V).inv ≫ red (enlargeMap U hVW) 1 ≫ (redListIso U W).hom
    ∃ f : pdCompletion (stageRing U V a.len) ⟶ pdCompletion (stageRing U W a.len),
      FactorialContinuous f ∧ (∀ x : pdCompletion (stageRing U V a.len), u.app a x = f x) ∧
      ∀ j i, f (variableAt U V j i) = variableAt U W j (larger U hVW i) := by
  intro u
  obtain ⟨r, hr, he⟩ := enlarge_special U hVW a
  refine ⟨pdCompletionFunctor.map r, liftPD_continuous _, ?_, fun j i =>
    (pdCompletion_map_of r _).trans (congrArg (toPDCompletion _) (hr j i))⟩
  intro x
  obtain ⟨z,hz⟩ := modOne_surjective ((DV U V).obj a) ((redListIso U V).inv.app a x)
  have hx : listSpecialEquiv U V a (modOne _ z) = x :=
    (congrArg (listSpecialEquiv U V a) hz).trans
      (CategoryTheory.congr_fun ((redListIso U V).inv_hom_id_app a) x)
  change listSpecialEquiv U W a (reduction.map ((enlargeMap U hVW).app a)
    ((redListIso U V).inv.app a x)) = _
  rw [← hz, modOne_map, he, hx]
  rfl

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Enlargement of an arbitrary
finite generating set gives effective change of stratifications and the
three cohomology isomorphisms for the actual reduced comparison. -/
theorem reduced_bc_enlarge (hVW : V ≤ W) :
    (bc (red (enlargeMap U hVW) 1)).IsEquivalence ∧ H012 (red (enlargeMap U hVW) 1) := by
  obtain ⟨v, hv⟩ := reverseNat U V W
  apply comparison_iso _ (redListIso U V) (redListIso U W) v
  · apply contracts_of_same
    intro a
    obtain ⟨f, cf, ef, hf⟩ := enlargement U hVW a
    obtain ⟨g, cg, eg, hg⟩ := hv a
    refine ⟨f ≫ g, cg.comp cf, fun x => (eg _).trans (congrArg g (ef x)), ?_⟩
    intro j i
    change g (f _) - _ ∈ _
    rw [hf, hg, label, larger_label]
    exact (show _ - _ ∈ _ from (Ideal.Quotient.eq.mp
      ((Ideal.Quotient.eq.mpr (rep_res U V j (V.val.equivFin.symm i).val)).trans
        (Ideal.Quotient.eq.mpr (stageLift_variable U V j i)))))
  · apply contracts_of_same
    intro a
    obtain ⟨f, cf, ef, hf⟩ := enlargement U hVW a
    obtain ⟨g, cg, eg, hg⟩ := hv a
    refine ⟨g ≫ f, cf.comp cg, fun x => (ef _).trans (congrArg f (eg x)), ?_⟩
    intro j i
    let q := Ideal.Quotient.mk (pdCompletion (stageRing U W a.len)).ideal
    change f (g _) - _ ∈ _
    rw [hg]
    apply Ideal.Quotient.eq.mp
    refine (rep_eval U V j (label U W i) (q.comp f.toRingHom)
      (q.comp (stageLift U W j)) ?_).trans (Ideal.Quotient.eq.mpr (stageLift_variable U W j i))
    intro l
    change q (f _) = q (stageLift U W j _)
    rw [hf, label, ← larger_label U hVW l]
    exact (Ideal.Quotient.eq.mpr (stageLift_variable U W j (larger U hVW l))).symm

end
end Masullo.Complete.Crystals
