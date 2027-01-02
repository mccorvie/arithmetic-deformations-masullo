module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
import StacksFrontier.Homology.DerivedComplete.CompleteAdic

/-!
# Derived completion at two ideals with the same radical

Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, and Equation (II.3.3.1.1), p. 178.
Derived completion at a finitely generated ideal is a reflection onto the complexes which are
derived complete at the ideal, and these depend only on the radical. Two finitely generated ideals
with the same radical therefore have canonically isomorphic completions: there is exactly one map
which carries one unit to the other, and it is invertible.

For a global prism of all orders the ideals `(p, I)` and `(p, J_p)` have the same radical. This uses
the Frobenius congruence and the condition on the divisor of order `p`. The base is not assumed
`I`-complete or `I`-crystalline, and no normalization is needed.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open CategoryTheory TauCeti
open CompletedSupplements PrimeComparison
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Generic

variable {A : Type u} [CommRing A]

/-- Derived completeness at an ideal depends only on the radical of the ideal. -/
theorem complete_radical_iff {K L : Ideal A} (h : K.radical = L.radical)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete K X ↔ _root_.IsDerivedComplete L X := by
  obtain ⟨Q, hQ, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt A X
  have key {K L : Ideal A} (h : K.radical = L.radical) (hX : _root_.IsDerivedComplete K X) :
      _root_.IsDerivedComplete L X := fun x hx => (hmem x).mp
    (hQ.radical_le_iff.mpr (fun y hy => (hmem y).mpr (hX y hy)) (h ▸ Ideal.le_radical hx))
  exact ⟨key h, key h.symm⟩

/-- Maps out of a derived completion into a complex complete at an ideal with the same radical are
determined by their restriction along the unit. -/
theorem completion_hom_ext {K L : Ideal A} (hK : K.FG) (h : K.radical = L.radical)
    {X E : DerivedCategory (ModuleCat.{u} A)} (hE : _root_.IsDerivedComplete L E)
    {t s : (completionFunctor K hK).obj X ⟶ E}
    (hts : (completionUnit K hK).app X ≫ t = (completionUnit K hK).app X ≫ s) : t = s :=
  ((completion_reflection K hK X).2 E ((complete_radical_iff h E).mpr hE)).injective hts

/-- For two finitely generated ideals with the same radical, there is exactly one isomorphism of
derived completions of a complex which carries the first unit to the second. -/
theorem existsUnique_idealChange {K L : Ideal A} (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) (X : DerivedCategory (ModuleCat.{u} A)) :
    ∃! e : (completionFunctor K hK).obj X ≅ (completionFunctor L hL).obj X,
      (completionUnit K hK).app X ≫ e.hom = (completionUnit L hL).app X :=
  existsUnique_iso_of_universal (_root_.IsDerivedComplete K) (completion_reflection K hK X).1
    ((complete_radical_iff h _).mpr (completion_reflection L hL X).1)
    (completion_reflection K hK X).2
    (fun E hE => (completion_reflection L hL X).2 E ((complete_radical_iff h E).mp hE))

/-- Paper: Complete Equation (II.3.3.1.1), p. 178. The canonical isomorphism between the derived
completions of a complex at two finitely generated ideals with the same radical. -/
def idealChangeApp {K L : Ideal A} (hK : K.FG) (hL : L.FG) (h : K.radical = L.radical)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (completionFunctor K hK).obj X ≅ (completionFunctor L hL).obj X :=
  (existsUnique_idealChange hK hL h X).choose

/-- The canonical isomorphism carries the first unit to the second. -/
theorem idealChangeApp_unit {K L : Ideal A} (hK : K.FG) (hL : L.FG) (h : K.radical = L.radical)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (completionUnit K hK).app X ≫ (idealChangeApp hK hL h X).hom = (completionUnit L hL).app X :=
  (existsUnique_idealChange hK hL h X).choose_spec.1

/-- The canonical isomorphisms are natural in the complex. -/
theorem idealChangeApp_naturality {K L : Ideal A} (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) {X Y : DerivedCategory (ModuleCat.{u} A)} (g : X ⟶ Y) :
    (completionFunctor K hK).map g ≫ (idealChangeApp hK hL h Y).hom =
      (idealChangeApp hK hL h X).hom ≫ (completionFunctor L hL).map g := by
  apply completion_hom_ext hK h (completion_reflection L hL Y).1
  have h₁ : g ≫ (completionUnit K hK).app Y =
      (completionUnit K hK).app X ≫ (completionFunctor K hK).map g :=
    (completionUnit K hK).naturality g
  have h₂ : g ≫ (completionUnit L hL).app Y =
      (completionUnit L hL).app X ≫ (completionFunctor L hL).map g :=
    (completionUnit L hL).naturality g
  rw [← Category.assoc, ← h₁, Category.assoc, idealChangeApp_unit, h₂, ← Category.assoc,
    idealChangeApp_unit]

/-- Paper: Complete Equation (II.3.3.1.1), p. 178. The canonical isomorphism of functors between the
derived completions at two finitely generated ideals with the same radical. -/
@[expose] def idealChange {K L : Ideal A} (hK : K.FG) (hL : L.FG) (h : K.radical = L.radical) :
    completionFunctor K hK ≅ completionFunctor L hL :=
  NatIso.ofComponents (idealChangeApp hK hL h) (idealChangeApp_naturality hK hL h)

/-- The isomorphism of functors carries the first unit to the second. -/
theorem idealChange_unit {K L : Ideal A} (hK : K.FG) (hL : L.FG) (h : K.radical = L.radical) :
    completionUnit K hK ≫ (idealChange hK hL h).hom = completionUnit L hL := by
  ext X
  exact idealChangeApp_unit hK hL h X

/-- The inverse isomorphism carries the second unit to the first. -/
theorem idealChange_inv_unit {K L : Ideal A} (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) :
    completionUnit L hL ≫ (idealChange hK hL h).inv = completionUnit K hK :=
  (Iso.comp_inv_eq _).mpr (idealChange_unit hK hL h).symm

/-- A map between the completions of a complex is the canonical one as soon as it carries the first
unit to the second. -/
theorem idealChange_hom_unique {K L : Ideal A} (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) (X : DerivedCategory (ModuleCat.{u} A))
    (t : (completionFunctor K hK).obj X ⟶ (completionFunctor L hL).obj X)
    (ht : (completionUnit K hK).app X ≫ t = (completionUnit L hL).app X) :
    t = (idealChange hK hL h).hom.app X :=
  completion_hom_ext hK h (completion_reflection L hL X).1
    (ht.trans (idealChangeApp_unit hK hL h X).symm)

/-- The canonical isomorphism for the same ideal twice is the identity. -/
theorem idealChange_refl {K : Ideal A} (hK : K.FG) :
    idealChange hK hK rfl = Iso.refl (completionFunctor K hK) := by
  ext X
  exact (idealChange_hom_unique hK hK rfl X (𝟙 _) (Category.comp_id _)).symm

/-- The canonical isomorphisms compose. -/
theorem idealChange_trans {K L M : Ideal A} (hK : K.FG) (hL : L.FG) (hM : M.FG)
    (h : K.radical = L.radical) (hLM : L.radical = M.radical) :
    idealChange hK hL h ≪≫ idealChange hL hM hLM = idealChange hK hM (h.trans hLM) := by
  ext X
  exact idealChange_hom_unique hK hM (h.trans hLM) X _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (idealChangeApp hL hM hLM X).hom) (idealChangeApp_unit hK hL h X)).trans
      (idealChangeApp_unit hL hM hLM X)))

end Generic

section Prism

variable {A : Type u} [CommRing A] (G : AllOrders.Prism A) (p : Nat.Primes)

/-- Paper: Complete Equation (II.3.3.1.1), p. 178, and Theorem II.3.7.1.4, p. 205 (proof). The
ideals `(p, I)` and `(p, J_p)` of a global prism have the same radical. For `x` in `I` the power `x
^ p` is congruent to `ψᵖ(x)`, which lies in `J_p`, modulo `p`. Conversely `J_p` lies in the radical
of `(p, I)`. -/
theorem prime_radical_eq : (Ideal.span {(p.val : A)} ⊔ G.I).radical =
    (Ideal.span {(p.val : A)} ⊔ G.J p.val).radical := by
  apply le_antisymm <;> rw [Ideal.radical_le_radical_iff] <;> apply sup_le
  · exact le_sup_left.trans Ideal.le_radical
  · intro x hx
    refine Ideal.mem_radical_iff.mpr ⟨p.val, ?_⟩
    have hphi : G.special.adamsRingHom p.property.ne_zero x ∈
        Ideal.span {(p.val : A)} ⊔ G.J p.val :=
      Ideal.mem_sup_right (G.map_I_le p.val p.property.one_lt (Ideal.mem_map_of_mem _ hx))
    have hdelta : (p.val : A) * canonicalDelta G.lambda p x ∈
        Ideal.span {(p.val : A)} ⊔ G.J p.val :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special] at hphi
    simpa only [add_sub_cancel_right] using sub_mem hphi hdelta
  · exact le_sup_left.trans Ideal.le_radical
  · exact G.le_radical p

/-- A complex over the original base is derived complete at `(p, I)` exactly when it is derived
complete at `(p, J_p)`. -/
theorem prime_complete_iff (E : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I) E ↔
      _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val) E :=
  complete_radical_iff (prime_radical_eq G p) E

/-- Paper: Complete Equation (II.3.3.1.1), p. 178, and Theorem II.3.7.1.4, p. 205. The canonical
isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` of functors on complexes of modules over the original base. -/
@[expose] def cartierChange : primeCompletionO G p ≅ cartierCompletionO G p :=
  idealChange ((Submodule.fg_span_singleton _).sup (prismFg_I G))
    ((Submodule.fg_span_singleton _).sup (prismFg_J G p.val p.property.one_lt))
    (prime_radical_eq G p)

/-- The isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` carries the unit of the first completion to the unit of
the second. -/
theorem cartierChange_unit :
    primeCompletionUnitO G p ≫ (cartierChange G p).hom = cartierCompletionUnitO G p :=
  idealChange_unit _ _ (prime_radical_eq G p)

/-- The inverse isomorphism carries the unit of `LΛ_(p,J_p)` to the unit of `LΛ_(p,I)`. -/
theorem cartierChange_inv_unit :
    cartierCompletionUnitO G p ≫ (cartierChange G p).inv = primeCompletionUnitO G p :=
  idealChange_inv_unit _ _ (prime_radical_eq G p)

/-- The isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` at a complex is the only map which carries one unit to
the other. -/
theorem cartierChange_hom_unique (X : DerivedCategory (ModuleCat.{u} A))
    (t : (primeCompletionO G p).obj X ⟶ (cartierCompletionO G p).obj X)
    (ht : (primeCompletionUnitO G p).app X ≫ t = (cartierCompletionUnitO G p).app X) :
    t = (cartierChange G p).hom.app X :=
  idealChange_hom_unique _ _ (prime_radical_eq G p) X t ht

/-- Derived completion at `(p, J_p)` is a reflection onto the complexes derived complete at
`(p, J_p)`. -/
theorem cartier_reflection (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val)
        ((cartierCompletionO G p).obj X) ∧
      ∀ E, _root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.J p.val) E →
        Function.Bijective fun q : (cartierCompletionO G p).obj X ⟶ E =>
          (cartierCompletionUnitO G p).app X ≫ q :=
  completion_reflection _ _ X

end Prism

end Masullo.ADIV.CompletedEtaleComparison
