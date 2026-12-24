module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart
import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Contraction_Imports

/-!
# Killing a fractional weight by décalage

Paper: BMS §9, Lemmas 9.5–9.10. On a weight where a generator difference
is injective and divides μ, every cohomology class is killed by μ.
The contraction works at any slot in the ordered exterior basis. We use
the pair description of η to pass from this assertion to acyclicity.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory PeriodChart Masullo.ADI.Scholze

section Contraction

variable {r n : ℕ} {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]

private theorem erase_range (I : Fin (n+1) ↪o Fin r) (j : Fin (n+1)) (t : Fin r) :
    t ∈ Set.range (j.succAboveOrderEmb.trans I) ↔ t ∈ Set.range I ∧ t ≠ I j := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => Fin.succAbove_ne j u (I.injective h)⟩
  · rintro ⟨⟨u, rfl⟩, h⟩
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (ne_of_apply_ne I h)
    exact ⟨v, rfl⟩

private theorem add_slot (t : Fin r) (J : Fin n ↪o Fin r) (h : t ∉ Set.range J) :
    ∃ (I : Fin (n+1) ↪o Fin r) (j : Fin (n+1)), I j = t ∧ j.succAboveOrderEmb.trans I = J := by
  let s := insert t (Finset.univ.image J)
  have e : (s : Set (Fin r)) = insert t (Set.range J) := by
    simp only [s, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hs : s.card = n+1 := by
    have ht : t ∉ Finset.univ.image J := by simpa using h
    rw [Finset.card_insert_of_notMem ht, Finset.card_image_of_injective _ J.injective,
      Finset.card_univ, Fintype.card_fin]
  have hr := (Finset.range_orderEmbOfFin s hs).trans e
  obtain ⟨j,hj⟩ : t ∈ Set.range (s.orderEmbOfFin hs) := hr.symm ▸ Set.mem_insert _ _
  refine ⟨_, j, hj, ?_⟩
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  ext x
  rw [erase_range, hr, hj, Set.mem_insert_iff]
  by_cases hx : x = t
  · subst x
    simp [h]
  · simp [hx]

private theorem slot_unique (I K : Fin (n+1) ↪o Fin r) (j l : Fin (n+1))
    (h : I j = K l) (e : j.succAboveOrderEmb.trans I = l.succAboveOrderEmb.trans K) :
    I = K ∧ j = l := by
  have eq : I = K := by
    rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
    ext x
    by_cases hx : x = I j
    · subst x
      exact iff_of_true ⟨_,rfl⟩ ⟨l,h.symm⟩
    have he := erase_range I j x
    rw [e, erase_range, ← h, and_iff_left hx, and_iff_left hx] at he
    exact he.symm
  subst K
  exact ⟨rfl, I.injective h⟩

variable (D : Fin r → Module.End k M)

private theorem only_slot (x : (Fin n ↪o Fin r) → M) (I : Fin (n+1) ↪o Fin r) (j : Fin (n+1))
    (hx : ∀ J : Fin n ↪o Fin r, I j ∈ Set.range J → x J = 0) :
    differential D n x I = (-1 : ℤ)^j.val • D (I j) (x (j.succAboveOrderEmb.trans I)) := by
  rw [differential, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rfl
  · intro l _ hl
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hx _ ((erase_range I l _).mpr ⟨⟨j,rfl⟩, I.injective.ne hl.symm⟩), map_zero, smul_zero]
  · simp

private theorem residual_zero (t : Fin r) (hinj : Function.Injective (D t))
    (z : (Fin n ↪o Fin r) → M) (hz : differential D n z = 0)
    (ht : ∀ I : Fin n ↪o Fin r, t ∈ Set.range I → z I = 0) : z = 0 := by
  funext J
  by_cases h : t ∈ Set.range J
  · exact ht J h
  obtain ⟨I,j,rfl,rfl⟩ := add_slot t J h
  have e := only_slot D z I j ht
  rw [hz, Pi.zero_apply] at e
  apply hinj
  have u := congrArg ((-1 : ℤ)^j.val • ·) e.symm
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero] at u
  exact u.trans (map_zero _).symm

private theorem killed (hc : ∀ i j, Function.Commute (D i) (D j))
    (t : Fin r) (hinj : Function.Injective (D t)) (μ : k)
    (hd : ∀ m, ∃ x, D t x = μ • m)
    (z : (Fin (n+1) ↪o Fin r) → M) (hz : differential D (n+1) z = 0) :
    ∃ x, differential D n x = μ • z := by
  have aux (J : Fin n ↪o Fin r) : ∃ x : M, (t ∈ Set.range J → x = 0) ∧
      ∀ (I : Fin (n+1) ↪o Fin r) (j : Fin (n+1)), I j = t → j.succAboveOrderEmb.trans I = J →
        D t x = (-1 : ℤ)^j.val • μ • z I := by
    by_cases h : t ∈ Set.range J
    · refine ⟨0, fun _ => rfl, fun I j hj e => False.elim ?_⟩
      rw [← e, erase_range] at h
      exact h.2 hj.symm
    obtain ⟨I,j,hj,e⟩ := add_slot t J h
    obtain ⟨y, hy⟩ := hd (z I)
    refine ⟨(-1 : ℤ)^j.val • y, fun h' => False.elim (h h'), fun K l hl f => ?_⟩
    obtain ⟨rfl,rfl⟩ := slot_unique I K j l (hj.trans hl.symm) (e.trans f.symm)
    rw [map_zsmul, hy]
  choose x hx using aux
  refine ⟨x, sub_eq_zero.mp (residual_zero D t hinj _ ?_ ?_)⟩
  · rw [map_sub, map_smul, hz, smul_zero, ← LinearMap.comp_apply, differential_sq D hc,
      LinearMap.zero_apply, sub_zero]
  · rintro I ⟨j,hj⟩
    rw [Pi.sub_apply, only_slot D x I j (fun J h => (hx J).1 (hj ▸ h)), hj, (hx _).2 I j hj rfl,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, Pi.smul_apply,
      sub_self]

end Contraction

section Decalage

variable {k : Type} [CommRing k] (μ : k)

private theorem transport_killed {V W : ModuleCat.{0} k} (f : V ⟶ W)
    (hi : Function.Injective f.hom) (hw : ∀ w : W, μ • w = 0) (v : V) : μ • v = 0 := by
  apply hi
  rw [map_smul, hw, map_zero]

private theorem killed_extend (K : CochainComplex (ModuleCat.{0} k) ℕ)
    (h : ∀ i (z : K.homology i), μ • z = 0)
    (j : ℤ) (z : (K.extend ComplexShape.embeddingUpNat).homology j) : μ • z = 0 := by
  by_cases hj : ∃ i, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i, e⟩ := hj
    let f := (K.extendHomologyIso ComplexShape.embeddingUpNat e).hom
    exact transport_killed μ f ((ModuleCat.mono_iff_injective _).mp inferInstance) (h i) z
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.extend_exactAt ComplexShape.embeddingUpNat j (not_exists.mp hj)).isZero_homology
    exact Subsingleton.elim _ _

private theorem killed_cycle (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (h : ∀ i (z : K.homology i), μ • z = 0)
    (i : ℤ) (x : K.X (i+1)) (hx : (K.d (i+1) (i+1+1)).hom x = 0) :
    ∃ y, (K.d i (i+1)).hom y = μ • x := by
  let z := K.cyclesMk x (i+1+1) (by simp) hx
  have e : (K.pOpcycles (i+1)).hom (μ • x) = 0 := by
    rw [map_smul, ← K.i_cyclesMk x (i+1+1) (by simp) hx]
    change μ • (K.pOpcycles (i+1)).hom ((K.iCycles (i+1)).hom z) = _
    rw [← ModuleCat.comp_apply, ← K.homology_π_ι, ModuleCat.comp_apply, ← map_smul, h, map_zero]
  have he := ((K.sc (i+1)).moduleCat_pOpcycles_eq_zero_iff _).mp e
  change ∃ y, (K.d ((ComplexShape.up ℤ).prev (i+1)) (i+1)).hom y = μ • x at he
  rwa [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)] at he

private theorem eta_apply (K : CochainComplex (ModuleCat.{0} k) ℤ) (i : ℤ)
    (z : etaTerm μ K i) :
    (((etaObj μ K).d i (i+1)).hom z : etaTerm μ K (i+1)) = etaDiff μ K i z :=
  congrArg (fun f : (etaObj μ K).X i ⟶ (etaObj μ K).X (i+1) => f.hom z) (etaObj_d μ K i)

private theorem eta_exact (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (h : ∀ i (z : K.homology i), μ • z = 0) : (etaObj μ K).Acyclic := by
  intro j
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+1+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  change etaTerm μ K (i+1) at z
  have h₀ : z.val.2 = 0 := congrArg (fun w : etaTerm μ K (i+1+1) => w.val.1)
    ((eta_apply μ K (i+1) z).symm.trans hz)
  have hd : (K.d (i+1) (i+1+1)).hom z.val.1 = 0 := by rw [z.property.1, h₀, smul_zero]
  obtain ⟨y, hy⟩ := killed_cycle μ K h i _ hd
  let w : etaTerm μ K i := ⟨(y, z.val.1), hy, hd⟩
  exact ⟨w, (eta_apply μ K i w).trans (Subtype.ext (Prod.ext rfl h₀.symm))⟩

/-- Derived décalage annihilates complexes whose cohomology is killed by μ. -/
public theorem leta_acyclic_of_killed (K : CochainComplex (ModuleCat.{0} k) ℕ)
    (h : ∀ i (z : K.homology i), μ • z = 0) :
    ((leta μ).obj (K.extend ComplexShape.embeddingUpNat)).Acyclic := by
  let X := K.extend ComplexShape.embeddingUpNat
  have := freeCounit_quasiIso X
  apply eta_exact
  intro i
  exact transport_killed μ (HomologicalComplex.homologyMap (freeCounit.app X) i)
    ((ModuleCat.mono_iff_injective _).mp inferInstance) (killed_extend μ K h i)

end Decalage

section Weight

variable {r : ℕ} {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
  (D : Fin r → Module.End k M)

/-- Paper: BMS §9. A single injective generator difference whose image
contains μM suffices, in any position and in every exterior degree. -/
public theorem koszul_cohomology_killed (hc : ∀ i j, Function.Commute (D i) (D j))
    (t : Fin r) (hinj : Function.Injective (D t)) (μ : k)
    (hd : ∀ m, ∃ x, D t x = μ • m) :
    ∀ i (z : (koszul D hc).homology i), μ • z = 0 := by
  intro i z
  let K := koszul D hc
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  let x := (K.iCycles i).hom w
  have hx : (K.d i (i+1)).hom x = 0 := ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) w
  have h : differential D i x = 0 := by
    simp only [K, koszul, CochainComplex.of_d, ModuleCat.hom_ofHom] at hx
    exact hx
  apply (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
  rw [map_zero, map_smul, ← ModuleCat.comp_apply, K.homology_π_ι, ModuleCat.comp_apply,
    ← map_smul]
  apply ((K.sc i).moduleCat_pOpcycles_eq_zero_iff _).mpr
  change ∃ y, (K.d ((ComplexShape.up ℕ).prev i) i).hom y = μ • x
  cases i with
  | zero =>
    have e := residual_zero D t hinj _ h (fun _ ⟨j,_⟩ => j.elim0)
    have ex : x = (0 : K.X 0) := e
    exact ⟨0, (map_zero _).trans (by rw [ex, smul_zero])⟩
  | succ n =>
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    obtain ⟨y, hy⟩ := killed D hc t hinj μ hd x h
    refine ⟨y, ?_⟩
    simp only [K, koszul, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact hy

/-- Paper: BMS §9. A single injective generator difference whose image
contains μM suffices, in any position and in every exterior degree. -/
public theorem koszul_decalage_acyclic (hc : ∀ i j, Function.Commute (D i) (D j))
    (t : Fin r) (hinj : Function.Injective (D t)) (μ : k)
    (hd : ∀ m, ∃ x, D t x = μ • m) :
    ((leta μ).obj ((koszul D hc).extend ComplexShape.embeddingUpNat)).Acyclic := by
  apply leta_acyclic_of_killed
  exact koszul_cohomology_killed D hc t hinj μ hd

end Weight

section Splitting

open HomologicalComplex

variable {k : Type} [CommRing k] (μ : k)

private theorem id_on_eta {K : CochainComplex (ModuleCat.{0} k) ℤ} (f : K ⟶ K)
    (h : ∀ i (z : K.homology i), μ • (homologyMap f i).hom z = μ • z)
    (j : ℤ) : homologyMap ((etaComplex μ).map f) j = 𝟙 _ := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  let E := etaObj μ K
  let g : E ⟶ E := (etaComplex μ).map f
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (E.homologyπ (i+1))).mp inferInstance z
  let x : etaTerm μ K (i+1) := (E.iCycles (i+1)).hom w
  have hx : (E.d (i+1) (i+1+1)).hom x = 0 :=
    ConcreteCategory.congr_hom (E.iCycles_d (i+1) (i+1+1)) w
  have h₀ : x.val.2 = 0 := congrArg (fun y : etaTerm μ K (i+1+1) => y.val.1)
    ((eta_apply μ K (i+1) x).symm.trans hx)
  have hd : (K.d (i+1) (i+1+1)).hom x.val.1 = 0 := by rw [x.property.1, h₀, smul_zero]
  let a := (f.f (i+1)).hom x.val.1 - x.val.1
  have ha : (K.d (i+1) (i+1+1)).hom a = 0 := by
    dsimp only [a]
    rw [map_sub, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply, hd, map_zero, sub_zero]
  have hp : (K.pOpcycles (i+1)).hom (μ • a) = 0 := by
    let u := K.cyclesMk x.val.1 (i+1+1) (by simp) hd
    let v := (K.homologyπ (i+1)).hom u
    have e : (K.homologyι (i+1)).hom v = (K.pOpcycles (i+1)).hom x.val.1 := by
      refine (ConcreteCategory.congr_hom (K.homology_π_ι (i+1)) u).trans ?_
      exact congrArg (K.pOpcycles (i+1)).hom (K.i_cyclesMk _ _ _ hd)
    have he := congrArg (K.homologyι (i+1)).hom (h (i+1) v)
    rw [map_smul, map_smul, ← ModuleCat.comp_apply, homologyι_naturality,
      ModuleCat.comp_apply, e, ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply] at he
    rw [map_smul, map_sub, smul_sub, he, sub_self]
  have he := ((K.sc (i+1)).moduleCat_pOpcycles_eq_zero_iff _).mp hp
  change ∃ y, (K.d ((ComplexShape.up ℤ).prev (i+1)) (i+1)).hom y = μ • a at he
  have prev := (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)
  rw [prev] at he
  obtain ⟨y,hy⟩ := he
  let b : etaTerm μ K i := ⟨(y,a),hy,ha⟩
  have hb : (E.d i (i+1)).hom b = (g.f (i+1)).hom x - (show E.X (i+1) from x) := by
    refine (eta_apply μ K i b).trans (Subtype.ext (Prod.ext rfl ?_))
    change 0 = (f.f (i+1+1)).hom x.val.2 - x.val.2
    rw [h₀, map_zero, sub_zero]
  change (homologyMap g (i+1)).hom ((E.homologyπ (i+1)).hom w) = (E.homologyπ (i+1)).hom w
  apply (ModuleCat.mono_iff_injective (E.homologyι (i+1))).mp inferInstance
  have e : (E.homologyι (i+1)).hom ((E.homologyπ (i+1)).hom w) =
      (E.pOpcycles (i+1)).hom x := ConcreteCategory.congr_hom (E.homology_π_ι (i+1)) w
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply, e, ← ModuleCat.comp_apply,
    p_opcyclesMap, ModuleCat.comp_apply, ← sub_eq_zero, ← map_sub]
  apply ((E.sc (i+1)).moduleCat_pOpcycles_eq_zero_iff _).mpr
  change ∃ y, (E.d ((ComplexShape.up ℤ).prev (i+1)) (i+1)).hom y = (g.f (i+1)).hom x - (show E.X (i+1) from x)
  rw [prev]
  exact ⟨b,hb⟩

local notation "eℕ" => ComplexShape.embeddingUpNat
local notation "Lη" => (ComplexShape.Embedding.extendFunctor eℕ (ModuleCat k) ⋙ leta μ)

private theorem id_on_leta {K : CochainComplex (ModuleCat.{0} k) ℕ} (f : K ⟶ K)
    (h : ∀ i (z : K.homology i), μ • (homologyMap f i).hom z = μ • z)
    (j : ℤ) : homologyMap ((Lη).map f) j = 𝟙 _ := by
  let X := K.extend eℕ
  let g := extendMap f eℕ
  have hX (i : ℤ) (z : X.homology i) : μ • (homologyMap g i).hom z = μ • z := by
    by_cases hi : ∃ n, (eℕ).f n = i
    · obtain ⟨n,hn⟩ := hi
      let u := (K.extendHomologyIso eℕ hn).hom
      apply (ModuleCat.mono_iff_injective u).mp inferInstance
      rw [map_smul, map_smul, ← ModuleCat.comp_apply,
        extendHomologyIso_hom_naturality f eℕ hn, ModuleCat.comp_apply, h]
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (K.extend_exactAt eℕ i (not_exists.mp hi)).isZero_homology
      exact Subsingleton.elim _ _
  have := freeCounit_quasiIso X
  apply id_on_eta μ (freeResolve.map g)
  intro i z
  apply (ModuleCat.mono_iff_injective (homologyMap (freeCounit.app X) i)).mp inferInstance
  have e : freeResolve.map g ≫ freeCounit.app X = freeCounit.app X ≫ g := freeCounit.naturality g
  rw [map_smul, map_smul, ← ModuleCat.comp_apply, ← homologyMap_comp, e, homologyMap_comp,
    ModuleCat.comp_apply, hX]

/-- Paper: BMS §9. The inclusion of the integral summand induces a
quasi-isomorphism after derived décalage if the other summands have
μ-torsion cohomology. The finite sum can group all fractional exponents
by their first nonintegral slot. -/
public theorem leta_split_quasiIso {K A : CochainComplex (ModuleCat.{0} k) ℕ}
    (ι : Type) [Fintype ι] (B : ι → CochainComplex (ModuleCat.{0} k) ℕ)
    (f : A ⟶ K) (p : K ⟶ A) (u : ∀ t, K ⟶ B t) (v : ∀ t, B t ⟶ K)
    (hf : f ≫ p = 𝟙 _) (hs : p ≫ f + ∑ t, u t ≫ v t = 𝟙 K)
    (ht : ∀ t i (z : (B t).homology i), μ • z = 0) :
    QuasiIso ((Lη).map f) := by
  have killed_sum (s : Finset ι) (i : ℕ) (z : K.homology i) :
      μ • (homologyMap (∑ t ∈ s, u t ≫ v t) i).hom z = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, homologyMap_zero, ModuleCat.hom_zero, LinearMap.zero_apply, smul_zero]
    | @insert t s h ih =>
      rw [Finset.sum_insert h, homologyMap_add, homologyMap_comp, ModuleCat.hom_add,
        LinearMap.add_apply, smul_add, ih, add_zero]
      change μ • (homologyMap (v t) i).hom ((homologyMap (u t) i).hom z) = 0
      rw [← map_smul, ht, map_zero]
  have e (i : ℕ) (z : K.homology i) : μ • (homologyMap (p ≫ f) i).hom z = μ • z := by
    have he := congrArg (fun a : K ⟶ K => μ • (homologyMap a i).hom z) hs
    rwa [homologyMap_add, homologyMap_id, ModuleCat.hom_add, LinearMap.add_apply,
      smul_add, killed_sum, add_zero] at he
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨homologyMap ((Lη).map p) j, ?_, ?_⟩
  · rw [← homologyMap_comp, ← Functor.map_comp, hf, CategoryTheory.Functor.map_id, homologyMap_id]
  · rw [← homologyMap_comp, ← Functor.map_comp]
    exact id_on_leta μ (p ≫ f) e j

variable {M A : Type} [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A]
  {r : ℕ} {D : Fin r → Module.End k M} {E : Fin r → Module.End k A}

private def entry (hc : ∀ i j, Function.Commute (D i) (D j)) (n : ℕ)
    (x : (Fin n ↪o Fin r) → M) (I : Fin n ↪o Fin r) : (koszul D hc ⟶ koszul D hc) →+ M where
  toFun f := (show (Fin n ↪o Fin r) → M from (f.f n).hom x) I
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Paper: BMS §9. A coefficient-level criterion for the integral inclusion.
The index t groups all nonintegral monomials with first fractional slot t.
The summands can be completed modules. No commutation of cohomology with
infinite sums is required. -/
public theorem koszul_split_quasiIso (hc : ∀ i j, Function.Commute (D i) (D j))
    (he : ∀ i j, Function.Commute (E i) (E j))
    (f : A →ₗ[k] M) (hf : ∀ i x, f (E i x) = D i (f x))
    (p : M →ₗ[k] A) (hp : ∀ i x, p (D i x) = E i (p x))
    (B : Fin r → Type) [∀ t, AddCommGroup (B t)] [∀ t, Module k (B t)]
    (F : ∀ t, Fin r → Module.End k (B t)) (hcF : ∀ t i j, Function.Commute (F t i) (F t j))
    (u : ∀ t, M →ₗ[k] B t) (v : ∀ t, B t →ₗ[k] M)
    (hu : ∀ t i x, u t (D i x) = F t i (u t x))
    (hv : ∀ t i x, v t (F t i x) = D i (v t x))
    (hpf : ∀ x, p (f x) = x) (hs : ∀ x, f (p x) + ∑ t, v t (u t x) = x)
    (hi : ∀ t, Function.Injective (F t t))
    (hd : ∀ t (x : B t), ∃ y, F t t y = μ • x) :
    QuasiIso ((Lη).map (koszulMap he hc f hf)) := by
  apply leta_split_quasiIso μ (Fin r) (fun t => koszul (F t) (hcF t)) _
    (koszulMap hc he p hp) (fun t => koszulMap hc (hcF t) (u t) (hu t))
    (fun t => koszulMap (hcF t) hc (v t) (hv t))
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
      (LinearMap.ext fun x => funext fun I => ?_)
    exact hpf ((show (Fin n ↪o Fin r) → A from x) I)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
      (LinearMap.ext fun x => funext fun I => ?_)
    let z : (Fin n ↪o Fin r) → M := x
    let a := koszulMap hc he p hp ≫ koszulMap he hc f hf
    let b (t) := koszulMap hc (hcF t) (u t) (hu t) ≫ koszulMap (hcF t) hc (v t) (hv t)
    change entry hc n z I (a + ∑ t, b t) = z I
    rw [map_add, map_sum]
    exact hs (z I)
  · exact fun t => koszul_cohomology_killed (F t) (hcF t) t (hi t) μ (hd t)

end Splitting

end Masullo.Foundations.PrismaticSite.AOmega
