module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Flat
import TauCeti.RingTheory.Huber.LocalizationTopology.StronglyNoetherian

/-!
# Universal property of each piece of a Laurent cover

Paper: Complete I.3.5.3.1, pp. 102–103.
The two one-sided inequalities describe the Laurent domains. Their conjunction
describes the overlap. Universal properties compare the resulting completed
localizations independently of the chosen presentations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

open PairOfDefinition

section

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

/-- The two Laurent inequalities in ring form. -/
@[expose] def Fits (b : Bool) (a : A) : Prop :=
  if b then IsPowerBounded a else ∃ y, a * y = 1 ∧ IsPowerBounded y

/-- A map representing a collection of Laurent inequalities. The singleton
sets encode the two sides and the full set encodes the overlap. -/
structure Piece (J : Set Bool) (a : A) (i : A →+* B) : Prop where
  cont : Continuous i
  bound : ∀ b ∈ J, Fits b (i a)
  lift : ∀ {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    (h : A →+* E), Continuous h → (∀ b ∈ J, Fits b (h a)) →
      ∃! l : B →+* E, Continuous l ∧ l.comp i = h

variable [IsTopologicalRing A] [IsTateRing A] [IsTopologicalRing B]

theorem Fits.map {a : A} {b : Bool} (h : Fits b a) {i : A →+* B}
    (hi : Continuous i) : Fits b (i a) := by
  cases b
  · obtain ⟨y, e, hy⟩ := (show ∃ y, a * y = 1 ∧ IsPowerBounded y from h)
    exact ⟨i y, by rw [← map_mul, e, map_one], hy.map_of_isTateRing hi.continuousAt⟩
  · exact IsPowerBounded.map_of_isTateRing h hi.continuousAt

/-- The test for adjoining a power-bounded element. -/
theorem fitsInner [DecidableEq A] (a : A) (i : A →+* B) :
    (∀ b ∈ ({true} : Set Bool), Fits b (i a)) ↔
      ∃ h : IsUnit (i 1), ∀ t ∈ ({a, 1} : Finset A), IsPowerBounded (i t * ↑h.unit⁻¹) := by
  have inv (h : IsUnit (i 1)) : (↑h.unit⁻¹ : B) = 1 := by
    simpa only [map_one, one_mul] using h.mul_val_inv
  simp only [Set.mem_singleton_iff, forall_eq, Fits, ite_true, Finset.forall_mem_insert,
    Finset.mem_singleton, inv, mul_one]
  exact ⟨fun h => ⟨isUnit_one.map _, h, by rw [map_one]; exact isPowerBounded_one⟩,
    fun ⟨_, h, _⟩ => h⟩

/-- The test for adjoining a power-bounded inverse. -/
theorem fitsOuter (a : A) (i : A →+* B) :
    (∀ b ∈ ({false} : Set Bool), Fits b (i a)) ↔
      ∃ h : IsUnit (i a), ∀ t ∈ ({1} : Finset A), IsPowerBounded (i t * ↑h.unit⁻¹) := by
  simp only [Set.mem_singleton_iff, forall_eq, Finset.mem_singleton, map_one, one_mul]
  constructor
  · rintro ⟨y, e, hy⟩
    have h := IsUnit.of_mul_eq_one y e
    exact ⟨h, (h.mul_left_cancel (e.trans h.mul_val_inv.symm)) ▸ hy⟩
  · exact fun ⟨h, he⟩ => ⟨_, h.mul_val_inv, he⟩

/-- The test for adjoining an element and its inverse simultaneously. -/
theorem fitsBoth [DecidableEq A] (a : A) (i : A →+* B) :
    (∀ b ∈ (Set.univ : Set Bool), Fits b (i a)) ↔
      ∃ h : IsUnit (i a), ∀ t ∈ ({a * a, 1} : Finset A), IsPowerBounded (i t * ↑h.unit⁻¹) := by
  have e (h : IsUnit (i a)) : i (a * a) * ↑h.unit⁻¹ = i a := by
    rw [map_mul, mul_assoc, h.mul_val_inv, mul_one]
  simp only [Finset.forall_mem_insert, e]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (fitsOuter a i).mp (fun b _ => h b trivial)
    exact ⟨u, h true trivial, hu⟩
  · rintro ⟨u, h, hu⟩ (_ | _) _
    · exact (fitsOuter a i).mpr ⟨u, hu⟩ false rfl
    · exact h

end

section

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [T2Space A] [T2Space B] [T2Space C] [T2Space D]
  {J : Set Bool} {a : A} {i : A →+* B}

theorem Piece.ext (hi : Piece J a i) {l r : B →+* D} (hl : Continuous l) (hr : Continuous r)
    (e : l.comp i = r.comp i) : l = r :=
  (hi.lift (l.comp i) (hl.comp hi.cont) (fun b h => (hi.bound b h).map hl)).unique
    ⟨hl, rfl⟩ ⟨hr, e.symm⟩

theorem Piece.compare (hi : Piece J a i) {j : A →+* C} (hj : Piece J a j) :
    ∃ e : B ≃+* C, Continuous e ∧ Continuous e.symm ∧ (e : B →+* C).comp i = j := by
  obtain ⟨l, ⟨hl, el⟩, _⟩ := hi.lift j hj.cont hj.bound
  obtain ⟨r, ⟨hr, er⟩, _⟩ := hj.lift i hi.cont hi.bound
  have h₁ : r.comp l = RingHom.id _ := hi.ext (hr.comp hl) continuous_id (by
    rw [RingHom.comp_assoc, el, er, RingHom.id_comp])
  have h₂ : l.comp r = RingHom.id _ := hj.ext (hl.comp hr) continuous_id (by
    rw [RingHom.comp_assoc, er, el, RingHom.id_comp])
  exact ⟨RingEquiv.ofRingHom l r h₂ h₁, hl, hr, el⟩

theorem Piece.restrict {j : A →+* D} {f : B →+* D} {b : Bool}
    (hi : Piece {b} a i) (hj : Piece Set.univ a j) (hf : Continuous f)
    (e : f.comp i = j) : Piece {!b} (i a) f where
  cont := hf
  bound t _ := by rw [← RingHom.comp_apply, e]; exact hj.bound t trivial
  lift h hh hb := by
    have ht (t : Bool) (_ : t ∈ (Set.univ : Set Bool)) : Fits t ((h.comp i) a) := by
      by_cases htb : t = b
      · exact (hi.bound t htb).map hh
      · exact hb t (show t = !b by cases t <;> cases b <;> simp_all)
    obtain ⟨l, ⟨hl, el⟩, hu⟩ := hj.lift _ (hh.comp hi.cont) ht
    refine ⟨l, ⟨hl, hi.ext (hl.comp hf) hh ?_⟩, fun k hk => hu k ⟨hk.1, ?_⟩⟩
    · rw [RingHom.comp_assoc, e, el]
    · rw [← e, ← RingHom.comp_assoc, hk.2]

/-- A completed rational localization with the specified test represents
the corresponding Laurent inequalities. -/
theorem pieceLoc (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (h : P.HasDenominatorPower T s S)
    (test : ∀ {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E] (l : A →+* E),
        (∀ b ∈ J, Fits b (l a)) ↔
          ∃ u : IsUnit (l s), ∀ t ∈ T, IsPowerBounded (l t * ↑u.unit⁻¹)) :
    letI := locUniformSpace P T s S h
    letI := isUniformAddGroup_locUniformSpace P T s S h
    letI := isTopologicalRing_locUniformSpace P T s S h
    Piece J a (P.toCompletionLoc T s S h) := by
  let _ := locUniformSpace P T s S h
  have := isUniformAddGroup_locUniformSpace P T s S h
  have := isTopologicalRing_locUniformSpace P T s S h
  have := isHuberRing_completion_locTopology P T s S h
  have hc := continuous_toCompletionLoc P T s S h
  have : IsTateRing (UniformSpace.Completion S) := IsTateRing.of_continuous hc
  refine ⟨hc, (test _).mpr ?_, ?_⟩
  · have hu := isUnit_toCompletionLoc_of_dvd P T s S h (dvd_refl s)
    exact ⟨hu, fun t ht => isPowerBounded_toCompletionLoc_mul_unit_inv P T s S h
      (mul_one s).symm hu (by rwa [mul_one])⟩
  · intro E _ _ _ _ _ _ _ l hl he
    obtain ⟨u, hu⟩ := (test l).mp he
    exact existsUnique_continuous_ringHom_completion_locTopology P T s S h hl.continuousAt u hu

private theorem Piece.propertiesAux [IsStronglyNoetherian A] (hi : Piece J a i)
    (T : Finset A) (s : A) (ht : (1 : A) ∈ T)
    (test : ∀ {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E] (l : A →+* E),
        (∀ b ∈ J, Fits b (l a)) ↔
          ∃ u : IsUnit (l s), ∀ t ∈ T, IsPowerBounded (l t * ↑u.unit⁻¹)) :
    i.Flat ∧ IsStronglyNoetherian B := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let S := Localization.Away s
  have h := hasDenominatorPower_of_isOpen_span P T s S (by
    rw [show Ideal.span (T : Set A) = ⊤ from (Ideal.eq_top_iff_one _).mpr
      (Ideal.subset_span ht)]; exact isOpen_univ)
  let _ := locUniformSpace P T s S h
  have := isUniformAddGroup_locUniformSpace P T s S h
  have := isTopologicalRing_locUniformSpace P T s S h
  have := isHuberRing_completion_locTopology P T s S h
  have hj := pieceLoc P T s S h test
  have : IsTateRing (UniformSpace.Completion S) := IsTateRing.of_continuous hj.cont
  obtain ⟨e, hc, hr, he⟩ := hj.compare hi
  refine ⟨?_, (isStronglyNoetherian_congr e hc hr).mp (isStronglyNoetherian_completion P T s S h
    ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ ht))))⟩
  rw [← he]
  exact (flat_toCompletionLoc P T s S h).comp (.of_bijective e.bijective)

private theorem Piece.properties [IsStronglyNoetherian A] {b : Bool} (hi : Piece {b} a i) :
    i.Flat ∧ IsStronglyNoetherian B := by
  classical
  cases b
  · exact hi.propertiesAux {1} a (by simp) (fun l => fitsOuter a l)
  · exact hi.propertiesAux {a, 1} 1 (by simp) (fun l => fitsInner a l)

/-- Rational flatness is used only with a strongly Noetherian source. -/
theorem Piece.flat [IsStronglyNoetherian A] {b : Bool} (hi : Piece {b} a i) : i.Flat :=
  hi.properties.1

/-- Both Laurent domains of a strongly Noetherian ring are strongly Noetherian. -/
theorem Piece.strong [IsStronglyNoetherian A] {b : Bool} (hi : Piece {b} a i) :
    IsStronglyNoetherian B :=
  hi.properties.2

/-- The side obtained by adjoining a power-bounded element has dense structure map. -/
theorem Piece.dense (hi : Piece {true} a i) : DenseRange i := by
  classical
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let S := Localization.Away (1 : A)
  let T : Finset A := {a, 1}
  have h := hasDenominatorPower_denom_one P T S
  let _ := locUniformSpace P T 1 S h
  have := isUniformAddGroup_locUniformSpace P T 1 S h
  have := isTopologicalRing_locUniformSpace P T 1 S h
  have := isHuberRing_completion_locTopology P T 1 S h
  have hj := pieceLoc (J := {true}) (a := a) P T 1 S h (fun l => fitsInner a l)
  have : IsTateRing (UniformSpace.Completion S) := IsTateRing.of_continuous hj.cont
  obtain ⟨e, he, _, ei⟩ := hj.compare hi
  have hd : DenseRange (P.toCompletionLoc T 1 S h) := by
    rw [show ⇑(P.toCompletionLoc T 1 S h) = UniformSpace.Completion.coe' ∘ algebraMap A S from
      funext (toCompletionLoc_apply P T 1 S h)]
    exact UniformSpace.Completion.denseRange_coe.comp
        (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (S := S) (1 : A)
          .one).denseRange (UniformSpace.Completion.continuous_coe S)
  rw [← ei]
  exact e.surjective.denseRange.comp hd he

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
