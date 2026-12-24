module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Nerve
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Corollary I.3.5.5.2, p. 109. Termwise h-adic completion.
All the operators below are defined on compatible quotient families, before
any comparison with derived totalizations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h

/-- The Taylor ideal in a term over the Habiro ring. -/
@[expose] def taylorIdeal (A : CommAlgCat.{0} Habiro) : Ideal A :=
  Ideal.span {algebraMap Habiro A H}

local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "evH(" A ")" => AdicCompletion.evalₐ (taylorIdeal A)

variable {A B C : CommAlgCat.{0} Habiro}

private theorem map_le (f : A ⟶ B) : taylorIdeal A ≤ (taylorIdeal B).comap f.hom :=
  Ideal.map_le_iff_le_comap.mp (by
    rw [taylorIdeal, Ideal.map_span, Set.image_singleton, AlgHom.commutes]; exact le_rfl)

/-- Substitution on the termwise h-adic completions. -/
def adicMap (f : A ⟶ B) : Ht(A) →+* Ht(B) := (AdicCompletion.mapₐ f.hom (map_le f)).toRingHom

/-- A representative modulo any power of h maps to the substituted representative. -/
theorem adicMap_eval (f : A ⟶ B) (r : ℕ) (x : Ht(A)) (a : A)
    (ha : evH(A) r x = Ideal.Quotient.mk _ a) :
    evH(B) r (adicMap f x) = Ideal.Quotient.mk _ (f a) := by
  refine (AdicCompletion.evalₐ_mapₐ f.hom (map_le f) r x).trans ?_
  rw [ha, Ideal.quotientMap_mk]
  rfl

/-- Compatibility with the canonical map into the completion. -/
theorem adicMap_of (f : A ⟶ B) (a : A) :
    adicMap f (unitH(A) a) = unitH(B) (f a) := AdicCompletion.mapₐ_of f.hom (map_le f) a

/-- Identity on completed terms. -/
theorem adicMap_id (x : Ht(A)) : adicMap (𝟙 A) x = x := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  exact (adicMap_eval _ _ _ _ ha.symm).trans ha

/-- Composition on completed terms. -/
theorem adicMap_comp (f : A ⟶ B) (g : B ⟶ C) (x : Ht(A)) :
    adicMap (f ≫ g) x = adicMap g (adicMap f x) := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  exact (adicMap_eval _ _ _ _ ha.symm).trans
    (adicMap_eval g r _ _ (adicMap_eval f r x a ha.symm)).symm

section

private theorem lift_additive {T : Type} [CommRing T] (I : Ideal T) (D : T →+ T)
    (hd : ∀ r a, a ∈ I ^ r → D a ∈ I ^ r) :
    ∃ L : AdicCompletion I T →+ AdicCompletion I T, ∀ r x a,
      AdicCompletion.evalₐ I r x = Ideal.Quotient.mk _ a →
        AdicCompletion.evalₐ I r (L x) = Ideal.Quotient.mk _ (D a) := by
  let π := AdicCompletion.evalₐ I
  have lift (x : AdicCompletion I T) : ∃ y : AdicCompletion I T, ∀ r a,
      π r x = Ideal.Quotient.mk _ a → π r y = Ideal.Quotient.mk _ (D a) := by
    choose b hb using fun r => Ideal.Quotient.mk_surjective (π r x)
    have hc : AdicCompletion.IsAdicCauchy I T (fun r => D (b r)) := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      apply hd
      apply Ideal.Quotient.eq.mp
      rw [hb]
      exact (AdicCompletion.factor_evalₐTC hmn x).symm.trans
        (congrArg (Ideal.Quotient.factorPow I hmn) (hb n).symm)
    refine ⟨AdicCompletion.mk I T ⟨_, hc⟩, fun r a ha =>
      (AdicCompletion.evalₐ_mk I r ⟨_, hc⟩).trans ?_⟩
    apply Ideal.Quotient.eq.mpr
    change D (b r) - D a ∈ I ^ r
    rw [← map_sub]
    exact hd _ _ (Ideal.Quotient.eq.mp ((hb r).trans ha))
  choose L hL using lift
  have hadd (x y) : L (x + y) = L x + L y := by
    apply AdicCompletion.ext_evalₐ
    intro r
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (π r x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (π r y)
    change π r (L (x + y)) = π r (L x + L y)
    rw [hL _ r (a + b) (by rw [map_add, ← ha, ← hb, map_add]), map_add D, map_add,
      map_add, hL _ r a ha.symm, hL _ r b hb.symm]
  exact ⟨AddMonoidHom.mk' L hadd, fun r x => hL x r⟩

private theorem adic_exists (D : A →ₗ[Habiro] A) :
    ∃ L : Ht(A) →+ Ht(A), ∀ r x a, evH(A) r x = Ideal.Quotient.mk _ a →
      evH(A) r (L x) = Ideal.Quotient.mk _ (D a) := by
  refine lift_additive (taylorIdeal A) D.toAddMonoidHom ?_
  intro r a ha
  rw [taylorIdeal, Ideal.span_singleton_pow, ← map_pow] at ha ⊢
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  exact Ideal.mem_span_singleton.mpr ⟨D b,
    by rw [← Algebra.smul_def, ← Algebra.smul_def]; exact map_smul D _ _⟩

end

/-- Taylor extension of a Habiro-linear operator. -/
def adicPartial (D : A →ₗ[Habiro] A) : Ht(A) →+ Ht(A) := (adic_exists D).choose

/-- At every Taylor precision the operator is calculated without a loss of precision. -/
theorem adicPartial_eval (D : A →ₗ[Habiro] A) (r : ℕ) (x : Ht(A)) (a : A)
    (ha : evH(A) r x = Ideal.Quotient.mk _ a) :
    evH(A) r (adicPartial D x) = Ideal.Quotient.mk _ (D a) :=
  (adic_exists D).choose_spec r x a ha

/-- Action on the original coefficient algebra. -/
theorem adicPartial_of (D : A →ₗ[Habiro] A) (a : A) :
    adicPartial D (unitH(A) a) = unitH(A) (D a) :=
  AdicCompletion.ext_evalₐ (fun r => adicPartial_eval D r _ a rfl)

/-- Horizontality on every Taylor precision gives horizontality on completed terms. -/
theorem adicMap_partial (f : A ⟶ B) (D : A →ₗ[Habiro] A) (D' : B →ₗ[Habiro] B)
    (hf : ∀ x, f (D x) = D' (f x)) (x : Ht(A)) :
    adicMap f (adicPartial D x) = adicPartial D' (adicMap f x) := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  rw [adicMap_eval _ _ _ _ (adicPartial_eval _ _ _ _ ha.symm),
    adicPartial_eval _ _ _ _ (adicMap_eval _ _ _ _ ha.symm), hf]

/-- Commutativity persists on h-adic completions. -/
theorem adicPartial_commute (D E : A →ₗ[Habiro] A) (he : Function.Commute D E) :
    Function.Commute (adicPartial D) (adicPartial E) := by
  intro x
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  rw [adicPartial_eval D _ _ _ (adicPartial_eval E _ _ _ ha.symm),
    adicPartial_eval E _ _ _ (adicPartial_eval D _ _ _ ha.symm), he a]

/-- Paper: Complete (I.3.5.5.4), p. 109. The full product law after Taylor completion. -/
theorem adicPartial_mul (D : A →ₗ[Habiro] A) (k : A)
    (hD : ∀ x y, D (x * y) = D x * y + (x + k * D x) * D y) (x y : Ht(A)) :
    adicPartial D (x * y) = adicPartial D x * y +
      (x + unitH(A) k * adicPartial D x) * adicPartial D y := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evH(A) r y)
  have hab : evH(A) r (x * y) = Ideal.Quotient.mk _ (a * b) := by
    rw [map_mul, ← ha, ← hb, map_mul]
  have hk : evH(A) r (unitH(A) k) = Ideal.Quotient.mk _ k := rfl
  rw [adicPartial_eval D r _ _ hab, hD]
  simp only [map_add (evH(A) r), map_mul (evH(A) r), hk,
    adicPartial_eval D r _ a ha.symm, adicPartial_eval D r _ b hb.symm, ← ha, ← hb]
  simp only [map_add, map_mul]

end Masullo.ADII.Scholze.RelativeNerve
