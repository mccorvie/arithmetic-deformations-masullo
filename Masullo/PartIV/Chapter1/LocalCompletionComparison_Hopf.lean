module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Masullo.PartIV.Chapter1.LocalCompletionComparison_Hopf_Imports

/-! A quotient of the absolute Galois group of a characteristic-zero local
field that still realizes each finite Galois group is faithful. For a fixed
finite solvable target, Kummer theory bounds the prime-order steps in a
solvable series simultaneously. We can thus count the homomorphisms from a
single finite quotient. This also proves the Hopf property. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open TauCeti IntermediateField Module
open scoped Classical

universe v

variable {B Ω : Type v} [Field B] [Field Ω] [Algebra B Ω]

private theorem cyclic_le_kummer (L : IntermediateField B Ω) [FiniteDimensional B L]
    [IsGalois B L] {n : ℕ} (hn : n.Prime) (hd : finrank B L = n)
    (hζ : (primitiveRoots n B).Nonempty) :
    L ≤ kummerField Ω n (⊤ : Subgroup Bˣ) := by
  let _ : Fact n.Prime := ⟨hn⟩
  let _ : IsCyclic Gal(L/B) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank B L).trans hd)
  obtain ⟨x, ⟨a, ha⟩, hx⟩ := exists_root_adjoin_eq_top_of_isCyclic B L (hd.symm ▸ hζ)
  rw [hd] at ha
  let P := kummerField Ω n (⊤ : Subgroup Bˣ)
  have hm : x.val ∈ P := by
    have hpow : x.val ^ n = algebraMap B Ω a := by
      rw [← L.val.comp_algebraMap, RingHom.comp_apply, ha, map_pow]
      rfl
    by_cases h : a = 0
    · rw [h, map_zero] at hpow
      rw [eq_zero_of_pow_eq_zero hpow]
      exact P.zero_mem
    exact mem_kummerField_of_pow_eq (a := Units.mk0 a h) (Subgroup.mem_top _) hpow
  have he : (⊤ : IntermediateField B L) ≤ P.comap L.val := by
    rw [← hx]
    exact adjoin_simple_le_iff.mpr hm
  exact fun y hy ↦ he (show (⟨y, hy⟩ : L) ∈ (⊤ : IntermediateField B L) from trivial)

private theorem prime_ker [IsGalois B Ω] {G : Type v} [Group G] (hp : (Nat.card G).Prime)
    (hζ : (primitiveRoots (Nat.card G) B).Nonempty)
    (f : Gal(Ω/B) →* G) (hf : IsOpen (f.ker : Set Gal(Ω/B))) :
    (kummerField Ω (Nat.card G) (⊤ : Subgroup Bˣ)).fixingSubgroup ≤ f.ker := by
  let _ : Fact (Nat.card G).Prime := ⟨hp⟩
  rcases f.range.eq_bot_or_eq_top_of_prime_card with h | h
  · intro σ _
    exact Subgroup.mem_bot.mp (h.le (show f σ ∈ f.range from ⟨σ, rfl⟩))
  let L := fixedField f.ker
  have he : L.fixingSubgroup = f.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker, f.ker.isClosed_of_isOpen hf⟩
  obtain ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [he]; exact ⟨hf, inferInstance⟩)
  have hd : finrank B L = Nat.card G := by
    rw [finrank_eq_fixingSubgroup_index, he, Subgroup.index_ker, h, Subgroup.card_top]
  exact (fixingSubgroup_le (cyclic_le_kummer L hp hd hζ)).trans he.le

private theorem ker_tower (L : IntermediateField B Ω) (P : IntermediateField L Ω)
    {G : Type v} [Group G] (f : Gal(Ω/B) →* G)
    (h : P.fixingSubgroup ≤ (f.comp (AlgEquiv.restrictScalarsHom B)).ker) :
    (P.restrictScalars B).fixingSubgroup ≤ f.ker := by
  intro σ hσ
  have he := (mem_fixingSubgroup_iff _ _).mp hσ
  have ht : σ ∈ L.fixingSubgroup := (mem_fixingSubgroup_iff _ _).mpr fun y hy ↦
    he y (P.algebraMap_mem ⟨y, hy⟩)
  let τ := L.fixingSubgroupEquiv ⟨σ, ht⟩
  have hv : τ ∈ P.fixingSubgroup :=
    (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ he x hx
  have hu : f (τ.restrictScalars B) = 1 := h hv
  rw [show τ.restrictScalars B = σ from L.restrictScalars_fixingSubgroupEquiv ⟨σ, ht⟩] at hu
  exact hu

private theorem prime_bound (B Ω : Type v) [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B] [Field Ω] [Algebra B Ω]
    [IsGalois B Ω] [IsAlgClosed Ω] (G : Type v) [Group G] (hp : (Nat.card G).Prime) :
    ∃ L : IntermediateField B Ω, FiniteDimensional B L ∧
      ∀ f : Gal(Ω/B) →* G, IsOpen (f.ker : Set Gal(Ω/B)) → L.fixingSubgroup ≤ f.ker := by
  let n := Nat.card G
  let _ : NeZero n := ⟨hp.ne_zero⟩
  let _ : CharZero Ω := charZero_of_injective_ringHom (algebraMap B Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  let L := B⟮ζ⟯
  let _ : FiniteDimensional B L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let _ := finiteIntermediateFieldValuativeRel B Ω L
  let _ := finiteIntermediateFieldTopology B Ω L
  let _ := finiteIntermediateField_isNonarchimedeanLocalField B Ω L
  let _ := IsGalois.tower_top_of_isGalois B L Ω
  have hz : (primitiveRoots n L).Nonempty :=
    ⟨⟨ζ, mem_adjoin_simple_self _ _⟩, (mem_primitiveRoots hp.pos).mpr
      (IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ L.val.injective)⟩
  let P := kummerField Ω n (⊤ : Subgroup Lˣ)
  let _ : (powMonoidHom n : Lˣ →* Lˣ).range.IsFiniteRelIndex (⊤ : Subgroup Lˣ) :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  refine ⟨P.restrictScalars B, FiniteDimensional.trans B L P, ?_⟩
  intro f hf
  exact ker_tower L P f (prime_ker hp hz _
    (hf.preimage (AlgEquiv.continuous_restrictScalarsHomTC B L Ω)))

private theorem solvable_bound (G : Type v) [Group G] [Finite G] [Group.IsSolvable G]
    (B Ω : Type v) [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B] [Field Ω] [Algebra B Ω]
    [IsGalois B Ω] [IsAlgClosed Ω] :
    ∃ L : IntermediateField B Ω, FiniteDimensional B L ∧
      ∀ f : Gal(Ω/B) →* G, IsOpen (f.ker : Set Gal(Ω/B)) → L.fixingSubgroup ≤ f.ker := by
  rcases subsingleton_or_nontrivial G with h | h
  · exact ⟨⊥, inferInstance, fun f _ x _ ↦ Subsingleton.elim (f x) 1⟩
  obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime G
  have hlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
  obtain ⟨L, hfin, hL⟩ := prime_bound B Ω (G ⧸ N) (N.index_eq_card ▸ hp)
  let _ := finiteIntermediateFieldValuativeRel B Ω L
  let _ := finiteIntermediateFieldTopology B Ω L
  let _ := finiteIntermediateField_isNonarchimedeanLocalField B Ω L
  let _ := IsGalois.tower_top_of_isGalois B L Ω
  obtain ⟨P, hPfin, hP⟩ := solvable_bound N L Ω
  refine ⟨P.restrictScalars B, FiniteDimensional.trans B L P, ?_⟩
  intro f hf
  apply ker_tower L P f
  have hc : L.fixingSubgroup ≤ ((QuotientGroup.mk' N).comp f).ker := by
    apply hL
    exact Subgroup.isOpen_mono (fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]) hf
  let g := f.comp (AlgEquiv.restrictScalarsHom B (S := L) (A := Ω))
  have hg : ∀ τ, g τ ∈ N := by
    intro τ
    apply (QuotientGroup.eq_one_iff _).mp
    exact hc ((mem_fixingSubgroup_iff L _).mpr fun x hx ↦ τ.commutes ⟨x, hx⟩)
  let g' := g.codRestrict N hg
  have he : g'.ker = g.ker := Subgroup.ext fun x ↦
    ⟨fun hx ↦ congrArg Subtype.val (MonoidHom.mem_ker.mp hx),
      fun hx ↦ Subtype.ext (MonoidHom.mem_ker.mp hx)⟩
  have hgopen : IsOpen (g.ker : Set Gal(Ω/L)) :=
    hf.preimage (AlgEquiv.continuous_restrictScalarsHomTC B L Ω)
  exact (hP g' (by rw [he]; exact hgopen)).trans he.le
termination_by Nat.card G

-- Every continuous map into J factors through π. Pulling those factors
-- back by another epimorphism a gives as many maps, hence all of them.
private theorem common_kernel {G J Q : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Group J] [Finite J] [Group Q] [Finite Q]
    (π : G →* Q) (hp : Function.Surjective π)
    (hπ : ∀ f : G →* J, IsOpen (f.ker : Set G) → π.ker ≤ f.ker)
    (a : G →* Q) (ha : Function.Surjective a) (ho : IsOpen (a.ker : Set G))
    (f : G →* J) (hf : IsOpen (f.ker : Set G)) : a.ker ≤ f.ker := by
  let T := {g : G →* J // IsOpen (g.ker : Set G)}
  let d : T → (Q →* J) := fun g ↦ π.liftOfSurjective hp ⟨g.val, hπ g.val g.property⟩
  have hd (g : T) (x : G) : d g (π x) = g.val x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have hi : Function.Injective d := by
    intro g h he
    exact Subtype.ext (MonoidHom.ext fun x ↦
      (hd g x).symm.trans ((DFunLike.congr_fun he (π x)).trans (hd h x)))
  let _ := Finite.of_injective (fun g ↦ ⇑(d g)) (DFunLike.coe_injective.comp hi)
  have hle (g : T) : a.ker ≤ ((d g).comp a).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  let b : T → T := fun g ↦ ⟨(d g).comp a, Subgroup.isOpen_mono (hle g) ho⟩
  have hb : Function.Injective b := by
    intro g h he
    apply hi
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := ha x
    exact DFunLike.congr_fun (congrArg Subtype.val he) y
  obtain ⟨g, hg⟩ := Finite.injective_iff_surjective.mp hb ⟨f, hf⟩
  have he : (d g).comp a = f := congrArg Subtype.val hg
  exact he ▸ hle g

/-- A continuous homomorphism out of the absolute Galois group of a
characteristic-zero nonarchimedean local field is injective if its composites
realize every finite Galois group. No compatibility between quotients is needed. -/
theorem injective_of_finite_galois_quotients (B : Type v) [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B] {P : Type*} [Group P] [TopologicalSpace P]
    (φ : Gal(AlgebraicClosure B/B) →ₜ* P)
    (hs : ∀ L : FiniteGaloisIntermediateField B (AlgebraicClosure B),
      ∃ a : P →ₜ* Gal(L/B), Function.Surjective (a.comp φ)) : Function.Injective φ := by
  apply (MonoidHom.ker_eq_bot_iff φ.toMonoidHom).mp
  apply le_bot_iff.mp
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.ext
  intro x
  let L := (FiniteGaloisIntermediateField.adjoin B
    ({x} : Set (AlgebraicClosure B))).toIntermediateField
  let _ := finiteIntermediateFieldValuativeRel B _ L
  let _ := finiteIntermediateFieldTopology B _ L
  let _ := finiteIntermediateField_isNonarchimedeanLocalField B _ L
  let _ := finiteIntermediateField_valuativeExtension B _ L
  obtain ⟨U, hU, hsU⟩ := solvable_bound Gal(L/B) B (AlgebraicClosure B)
  let N : FiniteGaloisIntermediateField B (AlgebraicClosure B) := {
    normalClosure B U (AlgebraicClosure B) with
    finiteDimensional := normalClosure.is_finiteDimensional _ _ _
    isGalois := IsGalois.normalClosure _ _ _ }
  obtain ⟨a, ha⟩ := hs N
  let _ : T2Space Gal(N/B) := krullTopology_t2
  have he : (a.comp φ).toMonoidHom.ker ≤ L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker]
    refine common_kernel (AlgEquiv.restrictNormalHom N)
      (AlgEquiv.restrictNormalHom_surjective _) ?_ _ ha ?_ _ ?_
    · intro f hf
      rw [N.toIntermediateField.restrictNormalHom_ker]
      exact (fixingSubgroup_le (le_normalClosure U)).trans (hsU f hf)
    · exact (isOpen_discrete ({1} : Set Gal(N/B))).preimage (a.comp φ).continuous
    · rw [L.restrictNormalHom_ker]
      exact L.fixingSubgroup_isOpen
  have hm : σ ∈ (a.comp φ).toMonoidHom.ker :=
    (congrArg a (MonoidHom.mem_ker.mp hσ)).trans (map_one a)
  exact (mem_fixingSubgroup_iff L σ).mp (he hm) x
    (FiniteGaloisIntermediateField.subset_adjoin B {x} rfl)

section

/-- A finite quotient of a local absolute Galois group admits only finitely
many continuous homomorphisms from that group, in any target universe. -/
private theorem finite_local_hom_of_quotient (B : Type v) [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B] {P : Type*} [Group P] [Finite P]
    (q : Gal(AlgebraicClosure B/B) →* P) (hs : Function.Surjective q)
    (ho : IsOpen (q.ker : Set Gal(AlgebraicClosure B/B))) :
    Finite {f : Gal(AlgebraicClosure B/B) →* P // IsOpen (f.ker : Set Gal(AlgebraicClosure B/B))} := by
  let K : ClosedSubgroup Gal(AlgebraicClosure B/B) := ⟨q.ker, q.ker.isClosed_of_isOpen ho⟩
  let _ : K.toSubgroup.Normal := inferInstanceAs q.ker.Normal
  let L := fixedField K.toSubgroup
  have he : L.fixingSubgroup = q.ker := InfiniteGalois.fixingSubgroup_fixedField K
  obtain ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [he]; exact ⟨ho, inferInstance⟩)
  let _ := finiteIntermediateFieldValuativeRel B _ L
  let _ := finiteIntermediateFieldTopology B _ L
  let _ := finiteIntermediateField_isNonarchimedeanLocalField B _ L
  let _ := finiteIntermediateField_valuativeExtension B _ L
  let e : P ≃* Gal(L/B) := (QuotientGroup.quotientKerEquivOfSurjective q hs).symm.trans
    (InfiniteGalois.normalAutEquivQuotient K)
  obtain ⟨U, hU, hsU⟩ := solvable_bound Gal(L/B) B (AlgebraicClosure B)
  let N : FiniteGaloisIntermediateField B (AlgebraicClosure B) := {
    normalClosure B U (AlgebraicClosure B) with
    finiteDimensional := normalClosure.is_finiteDimensional _ _ _
    isGalois := IsGalois.normalClosure _ _ _ }
  let π : Gal(AlgebraicClosure B/B) →* Gal(N/B) := AlgEquiv.restrictNormalHom N
  have hπ : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective _
  let T := {f : Gal(AlgebraicClosure B/B) →* P // IsOpen (f.ker : Set Gal(AlgebraicClosure B/B))}
  have hk (f : T) : π.ker ≤ f.val.ker := by
    have h : (e.toMonoidHom.comp f.val).ker = f.val.ker :=
      MonoidHom.ker_comp_of_injective _ _ e.injective
    rw [← h, show π.ker = N.toIntermediateField.fixingSubgroup from
      N.toIntermediateField.restrictNormalHom_ker]
    exact (fixingSubgroup_le (le_normalClosure U)).trans (hsU _ (h.symm ▸ f.property))
  let d (f : T) := π.liftOfSurjective hπ ⟨f.val, hk f⟩
  refine Finite.of_injective (fun f : T ↦ ⇑(d f)) ?_
  intro f g heq
  exact Subtype.ext (Subtype.mk.inj ((π.liftOfSurjective hπ).injective
    (DFunLike.coe_injective heq)))

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

-- As in TauCeti's finite quotient criterion, but only the occurring
-- targets need to have finitely many homomorphisms.
private def Epi (H : Type*) [Group H] [TopologicalSpace H] (N : OpenNormalSubgroup G) :=
  {f : H →* G ⧸ N.toSubgroup // Function.Surjective f ∧ IsOpen (f.ker : Set H)}

variable [IsTopologicalGroup H]

private def pushEpi ⦃N N' : OpenNormalSubgroup G⦄ (h : N ≤ N') (f : Epi H N) : Epi H N' :=
  ⟨(QuotientGroup.mapOfLE h).comp f.val, (QuotientGroup.mapOfLE_surjective h).comp f.property.1,
    Subgroup.isOpen_mono (fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one])
      f.property.2⟩

private instance epiSystem : DirectedSystem (Epi H (G := G)) (pushEpi (H := H) (G := G)) where
  map_self _ _ := Subtype.ext (MonoidHom.ext fun _ ↦ by simp [pushEpi])
  map_map _ _ _ _ _ _ := Subtype.ext (by simp [pushEpi, ← MonoidHom.comp_assoc])

/-- To construct a continuous surjection from the absolute Galois group
of a local field onto a profinite group it suffices to realize each open
normal quotient separately. Compatibility follows by compactness. -/
theorem local_surjection_of_finite_quotients (B : Type v) [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [CharZero B]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (h : ∀ N : OpenNormalSubgroup G, ∃ f : Gal(AlgebraicClosure B/B) →* G ⧸ N.toSubgroup,
      Function.Surjective f ∧ IsOpen (f.ker : Set Gal(AlgebraicClosure B/B))) :
    ∃ f : Gal(AlgebraicClosure B/B) →ₜ* G, Function.Surjective f := by
  let Γ := Gal(AlgebraicClosure B/B)
  have : ∀ N : OpenNormalSubgroup G, Finite (Epi Γ N) := by
    intro N
    obtain ⟨q, hs, ho⟩ := h N
    have := finite_local_hom_of_quotient B q hs ho
    exact Finite.of_injective (fun f : Epi Γ N ↦
      (⟨f.val, f.property.2⟩ : {g : Γ →* G ⧸ N.toSubgroup // IsOpen (g.ker : Set Γ)}))
      fun _ _ he ↦ Subtype.ext (Subtype.mk.inj he)
  have : ∀ N : OpenNormalSubgroup G, Nonempty (Epi Γ N) := by
    intro N
    obtain ⟨q, hq⟩ := h N
    exact ⟨⟨q, hq⟩⟩
  obtain ⟨x, hx⟩ := exists_forall_map_eq_of_codirected_of_finite (pushEpi (H := Γ) (G := G))
  obtain ⟨f, hf, -⟩ := existsUnique_monoidHom_mk'_comp_eq (fun N ↦ (x N).val)
    fun _ _ hle ↦ congrArg Subtype.val (hx hle)
  have hc : Continuous f := by
    refine continuous_iff_forall_continuous_mk.mpr fun N ↦ ?_
    apply ((QuotientGroup.mk' N.toSubgroup).comp f).continuous_iff_isOpen_ker.mpr
    rw [hf]
    exact (x N).property.2
  refine ⟨⟨f, hc⟩, surjective_of_forall_surjective_mk'_comp hc fun N ↦ ?_⟩
  rw [hf]
  exact (x N).property.1

end

end Masullo.PartIV.Chapter1.LocalCompletion
