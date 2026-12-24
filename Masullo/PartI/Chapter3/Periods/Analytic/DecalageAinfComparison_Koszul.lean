module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Intersection

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open PeriodChart HomologicalComplex

section Koszul

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
  {r : ℕ} (D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M)

private theorem image_diff (P : Submodule W M) (hd : ∀ j x, D j x ∈ P)
    (n : ℕ) (b : (Fin n ↪o Fin r) → M) (J : Fin (n+1) ↪o Fin r) :
    differential D n b J ∈ P := by
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  exact P.sum_mem (fun j _ => P.toAddSubgroup.zsmul_mem (hd _ _) _)

private theorem image_boundary (hc : ∀ i j, Function.Commute (D i) (D j))
    (P : Submodule W M) (hd : ∀ j x, D j x ∈ P)
    (i : ℕ) (b : (koszul D hc).X ((ComplexShape.up ℕ).prev i)) (J : Fin i ↪o Fin r) :
    (show (Fin i ↪o Fin r) → M from
      (koszul D hc).d ((ComplexShape.up ℕ).prev i) i b) J ∈ P := by
  cases i with
  | zero =>
    rw [(koszul D hc).shape _ _ (by simp)]
    exact P.zero_mem
  | succ n =>
    revert b
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    intro b
    simp only [koszul, CochainComplex.of_d]
    exact image_diff c D P hd n b J

/-- A divisible class has a representative in the image of T, provided
T is injective, divides μ, and contains all the differences in its image. -/
private theorem image_cycle (hc : ∀ i j, Function.Commute (D i) (D j))
    (T : Module.End W M) (hi : Function.Injective T)
    (hd : ∀ j x, D j x ∈ LinearMap.range T) (ht : ∀ x, ∃ y, T y = μ • x)
    (hm : DividedCoefficients c M) (i : ℕ) (w : (koszul D hc).cycles i)
    (hw : ∀ n, ∃ y, dividedXi c n • y = (koszul D hc).homologyπ i w) :
    ∃ y : (Fin i ↪o Fin r) → M,
      (koszul D hc).iCycles i w = (fun J => T (y J)) := by
  let K := koszul D hc
  let x : (Fin i ↪o Fin r) → M := K.iCycles i w
  have hx (J : Fin i ↪o Fin r) : ∃ v, T v = x J := by
    obtain ⟨a,ha⟩ := ht (x J)
    have hdiv (n : ℕ) : ∃ u, dividedXi c n • u = a := by
      obtain ⟨z,hz⟩ := hw n
      obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
      have e : K.homologyπ i w = K.homologyπ i (dividedXi c n • v) := by
        rw [map_smul]; exact hz.symm
      obtain ⟨b,hb⟩ := (K.moduleCat_homologyπ_eq_iff rfl _ _).mp e
      have h := image_boundary c D hc (LinearMap.range T) hd i b J
      rw [map_smul] at hb
      rw [show (koszul D hc).d _ _ b = _ from hb] at h
      let y : (Fin i ↪o Fin r) → M := K.iCycles i v
      change x J - dividedXi c n • y J ∈ LinearMap.range T at h
      obtain ⟨s,hs⟩ := h
      obtain ⟨t,ht'⟩ := ht (y J)
      refine ⟨t + (fractionalCharacter c n - 1) • s, hi ?_⟩
      rw [map_smul, map_add, map_smul, hs, ht', ha, smul_add,
        smul_smul (dividedXi c n) (fractionalCharacter c n - 1), dividedXi_mul,
        smul_comm (dividedXi c n), ← smul_add, add_sub_cancel]
    obtain ⟨v,hv⟩ := hm.intersection a hdiv
    exact ⟨v,hm.regular ((map_smul T μ v).symm.trans ((congrArg T hv).trans ha))⟩
  choose y hy using hx
  exact ⟨y, (funext hy).symm⟩

/-- Paper: BMS §9, lem:niceintersection, integral part. -/
public theorem dividedIntersection_integral (hc : ∀ i j, Function.Commute (D i) (D j))
    (hm : DividedCoefficients c M)
    (hd : ∀ j x, ∃ y, μ • y = D j x) (i : ℕ) :
    DividedIntersection c ((koszul D hc).homology i) := by
  intro z hz
  let K := koszul D hc
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  obtain ⟨y,hy⟩ := image_cycle c D hc (LinearMap.lsmul W M μ)
    (fun _ _ h => hm.regular h) (fun j x => LinearMap.mem_range.mpr (hd j x))
    (fun x => ⟨x,rfl⟩) hm i w hz
  let u : K.X i := y
  have he : K.iCycles i w = μ • u := hy
  have hdy : K.d i (i+1) u = 0 := by
    have h := K.moduleCat_d_iCycles_apply i (i+1) w
    rw [he, map_smul] at h
    funext J
    exact hm.regular ((congrFun h J).trans (smul_zero μ).symm)
  refine ⟨K.homologyπ i (K.moduleCatCyclesMk u (i+1) (next ℕ i) hdy), ?_⟩
  rw [← map_smul]
  apply congrArg (K.homologyπ i)
  apply K.moduleCat_iCycles_injective
  rw [map_smul, K.iCycles_moduleCatCyclesMk, he]

private theorem factor_family (hc : ∀ i j, Function.Commute (D i) (D j)) (t : Fin r)
    (hi : Function.Injective (D t)) (hd : ∀ j x, D j x ∈ LinearMap.range (D t)) :
    ∃ G : Fin r → Module.End W M, (∀ i j, Function.Commute (G i) (G j)) ∧
      (∀ j x, D t (G j x) = D j x) ∧ G t = LinearMap.id := by
  choose g hg using fun j x => LinearMap.mem_range.mp (hd j x)
  let G (j : Fin r) : Module.End W M :=
    { toFun := g j
      map_add' x y := hi (by rw [map_add,hg,hg,hg,map_add])
      map_smul' a x := hi (by rw [map_smul,hg,hg,map_smul,RingHom.id_apply]) }
  have e (j : Fin r) (x : M) : D t (G j x) = D j x := hg j x
  refine ⟨G, fun i j x => hi (hi ?_), e, LinearMap.ext fun x => hi (e t x)⟩
  rw [e, e, hc t i, hc t j, e, e, hc i j]

private theorem diff_factor (G : Fin r → Module.End W M) (t : Fin r)
    (e : ∀ j x, D t (G j x) = D j x) (i : ℕ) (x : (Fin i ↪o Fin r) → M) :
    differential D i x = fun J => D t (differential G i x J) := by
  funext J
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, e]

private theorem cycle_factor (hc : ∀ i j, Function.Commute (D i) (D j))
    (G : Fin r → Module.End W M) (t : Fin r) (hi : Function.Injective (D t))
    (e : ∀ j x, D t (G j x) = D j x)
    (i : ℕ) (x : (Fin i ↪o Fin r) → M)
    (h : differential D i (fun J => D t (x J)) = 0) :
    differential G i x = 0 := by
  have h' : differential D i (fun J => D t (x J)) =
      fun J => D t (differential D i x J) := by
    funext J
    simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hc _ t _)
  rw [h', diff_factor c D G t e] at h
  funext J
  apply hi
  apply hi
  exact (congrFun h J).trans (by simp only [Pi.zero_apply, map_zero])

private theorem transfer_boundary (hc : ∀ i j, Function.Commute (D i) (D j))
    (G : Fin r → Module.End W M) (hg : ∀ i j, Function.Commute (G i) (G j))
    (t : Fin r) (e : ∀ j x, D t (G j x) = D j x) (i : ℕ)
    (x : (Fin i ↪o Fin r) → M)
    (h : ∃ b, (koszul G hg).d ((ComplexShape.up ℕ).prev i) i b = x) :
    ∃ b, (koszul D hc).d ((ComplexShape.up ℕ).prev i) i b = (fun J => D t (x J)) := by
  cases i with
  | zero =>
    obtain ⟨b,hb⟩ := h
    rw [(koszul G hg).shape _ _ (by simp)] at hb
    change (0 : (Fin 0 ↪o Fin r) → M) = x at hb
    refine ⟨0, ?_⟩
    rw [map_zero, ← hb]
    exact funext fun _ => (map_zero _).symm
  | succ n =>
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)] at h ⊢
    simp only [koszul, CochainComplex.of_d] at h ⊢
    obtain ⟨b,hb⟩ := h
    refine ⟨b, ?_⟩
    change differential G n b = x at hb
    rw [← hb]
    exact diff_factor c D G t e n b

/-- Paper: BMS §9, lem:niceintersection, fractional part. When all
differences factor through one injective difference dividing μ, a class
divisible by every ξᵣ actually vanishes. The divided family has an identity
operator, so its Koszul complex is acyclic. -/
public theorem fractional_class_zero (hc : ∀ i j, Function.Commute (D i) (D j))
    (hm : DividedCoefficients c M) (t : Fin r) (hi : Function.Injective (D t))
    (ht : ∀ x, ∃ y, D t y = μ • x) (hd : ∀ j x, D j x ∈ LinearMap.range (D t))
    (i : ℕ) (z : (koszul D hc).homology i)
    (hz : ∀ n, ∃ y, dividedXi c n • y = z) : z = 0 := by
  let K := koszul D hc
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  obtain ⟨y,hy⟩ := image_cycle c D hc (D t) hi hd ht hm i w hz
  obtain ⟨G,hg,e,et⟩ := factor_family c D hc t hi hd
  let L := koszul G hg
  have hdy : L.d i (i+1) y = 0 := by
    have h := K.moduleCat_d_iCycles_apply i (i+1) w
    rw [show K.iCycles i w = _ from hy] at h
    simp only [K, L, koszul, CochainComplex.of_d] at h ⊢
    exact cycle_factor c D hc G t hi e i y h
  let v := L.moduleCatCyclesMk y (i+1) (next ℕ i) hdy
  have hv := koszul_cohomology_killed G hg t (by rw [et]; exact Function.injective_id)
    (1 : W) (fun x => ⟨x,by rw [et,one_smul]; rfl⟩) i (L.homologyπ i v)
  rw [one_smul] at hv
  have h := (L.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl v).mp hv
  rw [show L.iCycles i v = y from L.iCycles_moduleCatCyclesMk i y _ _ hdy] at h
  apply (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl w).mpr
  rw [show K.iCycles i w = _ from hy]
  exact transfer_boundary c D hc G hg t e i y h

end Koszul

end Masullo.Foundations.PrismaticSite.AOmega
