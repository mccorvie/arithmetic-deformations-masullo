module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
import Masullo.PartII.Chapter3.PrimeBase.PrimeCompletionIdealsExact_Imports

/-! Complete, §II.3.6.1, p. 193. The two completion ideals for the prime-divisor data. -/

public section
noncomputable section

namespace Masullo.ADIV

open CategoryTheory TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The prime-divisor data consist of a
special λ-ring, a locally principal ideal I, and one effective Cartier ideal J_p at
each rational prime, subject to the three inclusions in (II.3.6.1.1). -/
structure PrimeDivisorData (A : Type u) [CommRing A] where
  lambda : PreLambdaStructure A
  special : lambda.IsSpecial
  I : Ideal A
  J : Nat.Primes → Ideal A
  locallyPrincipal : IsLocallyPrincipal I
  cartier (p) : Module.Invertible A (J p)
  map_I_le (p) : I.map (special.adamsRingHom p.property.ne_zero) ≤ J p
  le_radical (p) : J p ≤ (Ideal.span {(p.val : A)} ⊔ I).radical
  prime_mem (p) : (p.val : A) ∈ J p ⊔ (J p).map (special.adamsRingHom p.property.ne_zero)

/-- Paper: Complete Definition II.3.6.1.1, p. 193. Restrict the divisors of an
all-orders prism to the rational primes, keeping the λ-structure and I. -/
@[expose] def AllOrders.Prism.toPrimeDivisorData (G : AllOrders.Prism A) : PrimeDivisorData A where
  lambda := G.lambda
  special := G.special
  I := G.I
  J p := G.J p.val
  locallyPrincipal := G.locallyPrincipal
  cartier p := G.cartier p.val p.property.one_lt
  map_I_le p := G.map_I_le p.val p.property.one_lt
  le_radical := G.le_radical
  prime_mem := G.prime_mem

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The restriction preserves the
λ-structure, the ideal of definition, and each prime-indexed ideal. -/
theorem AllOrders.Prism.toPrimeDivisorData_fields (G : AllOrders.Prism A) :
    G.toPrimeDivisorData.lambda = G.lambda ∧
    G.toPrimeDivisorData.I = G.I ∧
    ∀ p : Nat.Primes, G.toPrimeDivisorData.J p = G.J p.val :=
  ⟨rfl, rfl, fun _ => rfl⟩

namespace PrimeDivisorData

/-- Paper: Complete Definition II.3.6.1.1, p. 193. Each effective Cartier ideal is
finitely generated. -/
theorem fg_J (G : PrimeDivisorData A) (p : Nat.Primes) : (G.J p).FG := by
  let : Module.Invertible A (G.J p) := G.cartier p
  exact Submodule.FG.of_finite

variable (G : PrimeDivisorData A) (p : Nat.Primes)

local notation "pA" => Ideal.span {(p.val : A)}

/-- Paper: Complete Lemma II.3.6.1.2, p. 193. Clause (c1): at every rational prime,
(p,I) and (p,J_p) have the same radical. -/
theorem radical_eq : (pA ⊔ G.I).radical = (pA ⊔ G.J p).radical := by
  apply le_antisymm <;> rw [Ideal.radical_le_radical_iff] <;> apply sup_le
  · exact le_sup_left.trans Ideal.le_radical
  · intro x hx
    refine Ideal.mem_radical_iff.mpr ⟨p.val, ?_⟩
    let φ := G.special.adamsRingHom p.property.ne_zero
    have hφ : φ x ∈ pA ⊔ G.J p :=
      (le_sup_right : G.J p ≤ _) (G.map_I_le p (Ideal.mem_map_of_mem φ hx))
    have hδ : (p.val : A) * canonicalDelta G.lambda p x ∈ pA ⊔ G.J p :=
      (le_sup_left : pA ≤ _) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    rw [show φ x = G.lambda.adams p.val x from congrFun (G.special.coe_adamsRingHom _) x,
      adams_eq_pow_add_delta G.lambda G.special] at hφ
    simpa only [add_sub_cancel_right] using sub_mem hφ hδ
  · exact le_sup_left.trans Ideal.le_radical
  · exact G.le_radical p

section

private theorem pci338_complete_of_same_radical {K L : Ideal A} (h : K.radical = L.radical)
    (X : DerivedCategory (ModuleCat.{u} A)) (hX : _root_.IsDerivedComplete K X) :
    _root_.IsDerivedComplete L X := by
  obtain ⟨Q, hQ, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt A X
  have hKQ : K ≤ Q := fun x hx => (hmem x).mpr (hX x hx)
  exact fun x hx => (hmem x).mp (hQ.radical_le_iff.mpr hKQ (h ▸ Ideal.le_radical hx))

private theorem pci338_completion_reflection (K : Ideal A) (hK : K.FG) :
    (∀ X, _root_.IsDerivedComplete K ((completionFunctor K hK).obj X)) ∧
    ∀ X E, _root_.IsDerivedComplete K E → Function.Bijective
      (fun f : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ f) := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact h

end

/-- Paper: Complete Lemma II.3.6.1.2, p. 193. Clause (c2): at every rational prime,
derived (p,I)-completion and derived (p,J_p)-completion on D(A) are canonically
isomorphic via the unique natural isomorphism that preserves the completion units. -/
theorem completionFunctor_iso :
    let hI := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
    let hJ := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
    ∃! e : completionFunctor (pA ⊔ G.I) hI ≅ completionFunctor (pA ⊔ G.J p) hJ,
      completionUnit (pA ⊔ G.I) hI ≫ e.hom = completionUnit (pA ⊔ G.J p) hJ := by
  let K := pA ⊔ G.I
  let L := pA ⊔ G.J p
  let hK : K.FG := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  let hL : L.FG := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  let F := completionFunctor K hK
  let H := completionFunctor L hL
  let η := completionUnit K hK
  let θ := completionUnit L hL
  have hrad : K.radical = L.radical := G.radical_eq p
  obtain ⟨hF, hη⟩ := pci338_completion_reflection K hK
  obtain ⟨hH, hθ⟩ := pci338_completion_reflection L hL
  have hHK (X) := pci338_complete_of_same_radical hrad.symm (H.obj X) (hH X)
  have hFL (X) := pci338_complete_of_same_radical hrad (F.obj X) (hF X)
  choose f hf using fun X => (hη X (H.obj X) (hHK X)).surjective (θ.app X)
  choose g hg using fun X => (hθ X (F.obj X) (hFL X)).surjective (η.app X)
  have hηf (X) : η.app X ≫ f X = θ.app X := hf X
  have hθg (X) : θ.app X ≫ g X = η.app X := hg X
  let e (X) : F.obj X ≅ H.obj X :=
    { hom := f X
      inv := g X
      hom_inv_id := (hη X (F.obj X) (hF X)).injective (by
        exact (Category.assoc (η.app X) (f X) (g X)).symm.trans
          (by rw [hηf, hθg, Category.comp_id]))
      inv_hom_id := (hθ X (H.obj X) (hH X)).injective (by
        exact (Category.assoc (θ.app X) (g X) (f X)).symm.trans
          (by rw [hθg, hηf, Category.comp_id])) }
  have hnat {X Y} (k : X ⟶ Y) : F.map k ≫ (e Y).hom = (e X).hom ≫ H.map k := by
    apply (hη X (H.obj Y) (hHK Y)).injective
    show η.app X ≫ (F.map k ≫ f Y) = η.app X ≫ (f X ≫ H.map k)
    rw [← Category.assoc, ← η.naturality k, Category.assoc, hηf,
      ← Category.assoc, hηf, θ.naturality]
  refine ⟨NatIso.ofComponents e hnat, NatTrans.ext (funext hηf), ?_⟩
  intro e' he'
  apply Iso.ext
  refine NatTrans.ext (funext fun X => (hη X (H.obj X) (hHK X)).injective ?_)
  exact (NatTrans.congr_app he' X).trans (hηf X).symm

end PrimeDivisorData

section CyclotomicWitness

open Polynomial

/-- On the cyclotomic λ-ring ℤ[q] of Complete Example II.1.2.2.1, p. 141, the prime
divisor hypotheses hold simultaneously. At p = 3 the two completion ideals are
proper and distinct, as can be seen by reducing their generators modulo 3. -/
example :
    let p : Nat.Primes := ⟨3, by decide⟩
    ∃ G : PrimeDivisorData (Polynomial ℤ),
      G.I = Ideal.span {X - 1} ∧
      (∀ q : Nat.Primes, G.J q = Ideal.span {cyclotomic q.val ℤ} ∧
        G.special.adamsRingHom q.property.ne_zero X = X ^ q.val) ∧
      (Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.I) ≠ ⊤ ∧
      (Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.J p) ≠ ⊤ ∧
      (Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.I) ≠
        (Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.J p) := by
  dsimp only
  obtain ⟨G, hJ, hAdams, _⟩ := Masullo.PartII.Chapter2.exists_cyclotomicPrism
  have hI : G.I = Ideal.span {X - 1} := by
    rw [← G.J_one, hJ 1, cyclotomic_one]
  let f := mapRingHom (Int.castRingHom (ZMod 3))
  have hp : f (3 : Polynomial ℤ) = 0 := by
    change f ((3 : ℕ) : Polynomial ℤ) = 0
    rw [map_natCast, ← C_eq_natCast, ZMod.natCast_self, map_zero]
  have hX : f (X - 1) = X - 1 := by simp [f]
  have hCyc : f (cyclotomic 3 ℤ) = cyclotomic 3 (ZMod 3) :=
    map_cyclotomic_int 3 (ZMod 3)
  have hMapI : (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.I).map f =
      Ideal.span {(X : Polynomial (ZMod 3)) - 1} := by
    rw [hI, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hp, hX, Ideal.span_singleton_eq_bot.mpr rfl,
      bot_sup_eq]
  have hMapJ : (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.J 3).map f =
      Ideal.span {cyclotomic 3 (ZMod 3)} := by
    rw [hJ, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hp, hCyc, Ideal.span_singleton_eq_bot.mpr rfl,
      bot_sup_eq]
  refine ⟨G.toPrimeDivisorData, hI, fun q => ⟨hJ q.val, hAdams q.val _⟩, ?_, ?_, ?_⟩
  · change (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.I) ≠ ⊤
    intro h
    rw [h, Ideal.map_top, eq_comm, Ideal.span_singleton_eq_top] at hMapI
    exact not_isUnit_X_sub_C (1 : ZMod 3) (by simpa only [map_one] using hMapI)
  · change (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.J 3) ≠ ⊤
    intro h
    rw [h, Ideal.map_top, eq_comm, Ideal.span_singleton_eq_top] at hMapJ
    have hdegree := natDegree_eq_zero_of_isUnit hMapJ
    rw [natDegree_cyclotomic] at hdegree
    exact (by decide : Nat.totient 3 ≠ 0) hdegree
  · change (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.I) ≠
      (Ideal.span {(3 : Polynomial ℤ)} ⊔ G.J 3)
    intro h
    rw [h, hMapJ] at hMapI
    have hdiv := Ideal.span_singleton_le_span_singleton.mp hMapI.ge
    have hne : (X : Polynomial (ZMod 3)) - 1 ≠ 0 := by
      simpa only [map_one] using X_sub_C_ne_zero (1 : ZMod 3)
    have hdegree := natDegree_le_of_dvd hdiv hne
    rw [natDegree_cyclotomic, ← C_1, natDegree_X_sub_C] at hdegree
    exact (by decide : ¬ Nat.totient 3 ≤ 1) hdegree

end CyclotomicWitness

end Masullo.ADIV
