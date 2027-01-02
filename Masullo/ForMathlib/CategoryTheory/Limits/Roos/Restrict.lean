module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.DimShift
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Roos acyclicity of restricted co-representable diagrams

Paper: Complete I.2.1.2.1, pp. 55–56. A product of co-representable diagrams
remains acyclic after precomposition by an initial functor that preserves
injectives under restriction. The degree-zero lift uses connectedness of
each costructured arrow category. Higher degrees use dimension shifting.
-/

public section
noncomputable section
namespace Masullo.Roos.Reindex
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J I : Type u} [Category.{u} J] [Category.{u} I]
  (v : I ⥤ J)

section Shift

theorem acyclic_hull (hi : ∀ G : J ⥤ ModuleCat.{u} B, Injective G → Injective (v ⋙ G))
    {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) : RoAcyclic (v ⋙ coRep j (shE M)) := by
  have : ∀ s, Injective (shE M s) := fun s => inferInstanceAs (Injective (Injective.under (M s)))
  have : Injective (v ⋙ coRep j (shE M)) := hi _ injective_coRep
  exact roAcyclic_of_injective _

theorem shι_cancel {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) {p : ℕ} {x x' : Cochains (v ⋙ coRep j M) p}
    (H : natₗ (Functor.whiskerLeft v (coRepFam j (shι M))) p x = natₗ (Functor.whiskerLeft v (coRepFam j (shι M))) p x') : x = x' := by
  funext σ
  refine coRep_ext fun s h => shι_injective M s ?_
  exact congrArg (fun w : Cochains (v ⋙ coRep j (shE M)) p => evₗ s h (w σ)) H

theorem shπ_shι {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) {p : ℕ} (x : Cochains (v ⋙ coRep j M) p) :
    natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) p (natₗ (Functor.whiskerLeft v (coRepFam j (shι M))) p x) = 0 := by
  funext σ
  refine coRep_ext fun s h => ?_
  exact (shπ_eq_zero_iff M s _).mpr ⟨_, rfl⟩

theorem shπ_exact {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) {p : ℕ} (z : Cochains (v ⋙ coRep j (shE M)) p)
    (hz : natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) p z = 0) : ∃ x, natₗ (Functor.whiskerLeft v (coRepFam j (shι M))) p x = z := by
  have hm : ∀ (σ : Fin (p + 1) ⥤ I) (s : S) (h : v.obj (σ.obj (Fin.last p)) ⟶ j s),
      ∃ m, (shι M s).hom m = evₗ s h (z σ) := fun σ s h =>
    (shπ_eq_zero_iff M s _).mp
      (congrArg (fun w : Cochains (v ⋙ coRep j (shN M)) p => evₗ s h (w σ)) hz)
  choose m hm using hm
  exact ⟨fun σ => coRepMk fun s h => m σ s h, funext fun σ => coRep_ext fun s h => hm σ s h⟩

theorem shπ_surj {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) {p : ℕ} (z : Cochains (v ⋙ coRep j (shN M)) p) :
    ∃ x, natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) p x = z := by
  have hm : ∀ (σ : Fin (p + 1) ⥤ I) (s : S) (h : v.obj (σ.obj (Fin.last p)) ⟶ j s),
      ∃ e, (shπ M s).hom e = evₗ s h (z σ) := fun σ s h => shπ_surjective M s _
  choose m hm using hm
  exact ⟨fun σ => coRepMk fun s h => m σ s h, funext fun σ => coRep_ext fun s h => hm σ s h⟩


theorem lift_zero (hc : ∀ y, IsConnected (CostructuredArrow v y))
    {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B)
    (z : Cochains (v ⋙ coRep j (shN M)) 0) (hz : dₗ _ 0 z = 0) :
    ∃ e : Cochains (v ⋙ coRep j (shE M)) 0,
      dₗ _ 0 e = 0 ∧ natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) 0 e = z := by
  let w (s : S) (a : CostructuredArrow v (j s)) : shN M s :=
    evₗ s a.hom (z (ComposableArrows.mk₀ a.left))
  have hw (s : S) (a b : CostructuredArrow v (j s)) (f : a ⟶ b) : w s a = w s b := by
    have e := congrArg (evₗ s b.hom) (compat_of_d _ z hz f.left)
    erw [evₗ_map, CostructuredArrow.w f] at e
    exact e
  have hnon (s : S) : Nonempty (CostructuredArrow v (j s)) := (hc (j s)).is_nonempty
  let a (s : S) := Classical.choice (hnon s)
  choose e he using fun s => shπ_surjective M s (w s (a s))
  refine ⟨fun σ => coRepMk fun s _ => e s, ?_, ?_⟩
  · funext σ
    refine coRep_ext fun s h => ?_
    rw [dₗ_apply, map_sum, Fin.sum_univ_two]
    dsimp only [Functor.comp_map]
    rw [map_zsmul, map_zsmul, evₗ_map, evₗ_map, evₗ_coRepMk, evₗ_coRepMk]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, add_neg_cancel]
    rfl
  · funext σ
    refine coRep_ext fun s h => ?_
    refine (he s).trans ?_
    have := hc (j s)
    let b : CostructuredArrow v (j s) := CostructuredArrow.mk (Y := σ.obj (Fin.last 0)) h
    refine (constant_of_preserves_morphisms (w s) (hw s) (a s) b).trans ?_
    exact congrArg (evₗ s h) (cochain_zero_eq _ z σ).symm

theorem shift_step (hi : ∀ G : J ⥤ ModuleCat.{u} B, Injective G → Injective (v ⋙ G))
    {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) (p : ℕ)
    (hlift : ∀ z : Cochains (v ⋙ coRep j (shN M)) p, dₗ _ p z = 0 →
      ∃ e : Cochains (v ⋙ coRep j (shE M)) p, dₗ _ p e = 0 ∧ natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) p e = z)
    (y : Cochains (v ⋙ coRep j M) (p + 1)) (hy : dₗ _ (p + 1) y = 0) :
    ∃ c, dₗ _ p c = y := by
  obtain ⟨c', hc'⟩ := acyclic_hull v hi j M p (natₗ (Functor.whiskerLeft v (coRepFam j (shι M))) (p + 1) y)
    (by rw [d_natₗ, hy, map_zero])
  obtain ⟨e, he0, he⟩ := hlift (natₗ (Functor.whiskerLeft v (coRepFam j (shπ M))) p c')
    (by rw [d_natₗ, hc', Reindex.shπ_shι])
  obtain ⟨c, hc⟩ := Reindex.shπ_exact v j M (c' - e) (by rw [map_sub, he, sub_self])
  refine ⟨c, Reindex.shι_cancel v j M ?_⟩
  rw [← d_natₗ, hc, map_sub, hc', he0, sub_zero]

end Shift

theorem acyclic_aux (hc : ∀ y, IsConnected (CostructuredArrow v y))
    (hi : ∀ G : J ⥤ ModuleCat.{u} B, Injective G → Injective (v ⋙ G)) :
    ∀ (p : ℕ) {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B)
    (y : Cochains (v ⋙ coRep j M) (p + 1)), dₗ _ (p + 1) y = 0 → ∃ c, dₗ _ p c = y
  | 0, _, j, M, y, hy => Reindex.shift_step v hi j M 0 (lift_zero v hc j M) y hy
  | p + 1, _, j, M, y, hy => Reindex.shift_step v hi j M (p + 1) (fun z hz => by
      obtain ⟨b, hb⟩ := acyclic_aux hc hi p j (shN M) z hz
      obtain ⟨b', hb'⟩ := Reindex.shπ_surj v j M b
      exact ⟨dₗ _ p b', d_d_apply _ _ _, by rw [← d_natₗ, hb', hb]⟩) y hy


theorem acyclic_cb (hc : ∀ y, IsConnected (CostructuredArrow v y))
    (hi : ∀ G : J ⥤ ModuleCat.{u} B, Injective G → Injective (v ⋙ G))
    (G : J ⥤ ModuleCat.{u} B) (n : ℕ) : RoAcyclic (v ⋙ cbObj G n) :=
  fun p => acyclic_aux v hc hi p _ _

end Masullo.Roos.Reindex
