module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous
import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Resolution_Imports

/-!
# Comparing the continuous and Koszul resolutions

Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 7.3. Apply the Koszul complex to
each term of the augmented continuous resolution. Evaluation at the identity
contracts the columns. The comparison is a composite of those evaluations
and signed horizontal differentials. The proof uses exactness in positive
exterior degrees of the rows above the augmentation.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory TopRep PeriodChart

section Staircase

variable {k : Type} [CommRing k]

private structure Grid (k : Type) [CommRing k] where
  C : ℕ → ℕ → ModuleCat.{0} k
  H : ∀ {a b : ℕ}, C a b →ₗ[k] C (a+1) b
  V : ∀ {a b : ℕ}, C a b →ₗ[k] C a (b+1)
  S : ∀ {a b : ℕ}, C a (b+1) →ₗ[k] C a b
  hh : ∀ {a b : ℕ} (x : C a b), H (H x) = 0
  vv : ∀ {a b : ℕ} (x : C a b), V (V x) = 0
  hv : ∀ {a b : ℕ} (x : C a b), H (V x) = -V (H x)
  sv : ∀ {a : ℕ} (x : C a 0), S (V x) = x
  svs : ∀ {a b : ℕ} (x : C a (b+1)), S (V x) = x - V (S x)

namespace Grid

variable (P : Grid k)


private def exactRows : Prop :=
  ∀ {a b : ℕ} (x : P.C (a+1) (b+1)), P.H x = 0 → ∃ y : P.C a (b+1), P.H y = x

private def walk : ∀ (b a t : ℕ), a + b = t → P.C a (b+1) →ₗ[k] P.C t 0
  | 0, a, _, rfl => P.S
  | b+1, a, t, e => (walk b (a+1) t (by omega)).comp (P.H.comp P.S)

private theorem step (b a t : ℕ) (e : a + (b+1) = t) (x : P.C a (b+2)) :
    P.walk (b+1) a t e x = P.walk b (a+1) t (by omega) (P.H (P.S x)) := by
  rw [walk]; rfl

private theorem close {a b : ℕ} (x : P.C a (b+1)) (hx : P.V x = 0) :
    P.V (P.S x) = x := by
  have h := P.svs x
  rw [hx, map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

private theorem shift {a b : ℕ} (x : P.C a (b+1)) (hx : P.H x = 0) :
    P.H (P.S (P.V x)) = P.V (P.H (P.S x)) := by
  rw [P.svs, map_sub, hx, P.hv, zero_sub, neg_neg]

private theorem chain (b a t : ℕ) (e : a + b = t) (x : P.C a (b+1)) (hx : P.H x = 0) :
    P.walk (b+1) a (t+1) (by omega) (P.V x) = P.H (P.walk b a t e x) := by
  induction b generalizing a with
  | zero =>
    subst t
    rw [P.step, P.shift x hx]
    exact P.sv _
  | succ b ih =>
    rw [P.step (b+1), P.shift x hx, P.step b a]
    exact ih _ (by omega) _ (P.hh _)

private theorem walk_pair (b a t : ℕ) (e : a + b = t) (x : P.C a (b+1)) :
    P.H (P.walk b a t e x) = P.walk (b+1) a (t+1) (by omega) (P.V x) -
      P.walk b (a+1) (t+1) (by omega) (P.H x) := by
  rw [P.step b a, P.svs, map_sub, P.hv, sub_neg_eq_add, map_add, add_sub_cancel_left]
  cases b with
  | zero =>
    subst t
    rw [walk, walk]
    exact (P.sv _).symm
  | succ b =>
    rw [P.step b a]
    exact (P.chain b (a+1) t (by omega) (P.H (P.S x)) (P.hh _)).symm

private theorem next_closed {a b : ℕ} (x : P.C a (b+1))
    (hx : P.H x = 0) (hv : P.V x = 0) : P.V (P.H (P.S x)) = 0 := by
  rw [← neg_eq_zero, ← P.hv, P.close x hv, hx]

private theorem boundary_aux (hr : P.exactRows) (b a t : ℕ) (e : a+1+b = t+1)
    (x : P.C (a+1) (b+1)) (hx : P.H x = 0) (hv : P.V x = 0)
    (w : P.C t 0) (hw : P.walk b (a+1) (t+1) e x = P.H w) :
    ∃ u : P.C a b, P.V (P.H u) = x := by
  induction b generalizing a with
  | zero =>
    have : a = t := by omega
    subst t
    change P.S x = P.H w at hw
    exact ⟨w, by rw [← hw, P.close x hv]⟩
  | succ b ih =>
    rw [P.step] at hw
    obtain ⟨u, hu⟩ := ih (a+1) _ _ (P.hh _) (P.next_closed x hx hv) hw
    obtain ⟨v, hv'⟩ := hr (P.S x + P.V u) (by rw [map_add, P.hv, hu, add_neg_cancel])
    exact ⟨v, by rw [hv', map_add, P.close x hv, P.vv, add_zero]⟩

private theorem boundary (hr : P.exactRows) (b : ℕ) (x : P.C 0 (b+2))
    (hx : P.H x = 0) (hv : P.V x = 0)
    (w : P.C b 0) (hw : P.walk (b+1) 0 (b+1) (by omega) x = P.H w) :
    ∃ u : P.C 0 (b+1), P.H u = 0 ∧ P.V u = x := by
  rw [P.step] at hw
  obtain ⟨u, hu⟩ := P.boundary_aux hr b 0 b _ _ (P.hh _) (P.next_closed x hx hv) w hw
  exact ⟨P.S x + P.V u, by rw [map_add, P.hv, hu, add_neg_cancel],
    by rw [map_add, P.close x hv, P.vv, add_zero]⟩

private theorem lift (hr : P.exactRows) (b a t : ℕ) (e : a + b = t+1)
    (y : P.C (t+1) 0) (hy : P.H y = 0) :
    ∃ x : P.C a (b+1), P.H x = 0 ∧ P.V x = 0 ∧
      ∃ w : P.C t 0, P.H w = P.walk b a (t+1) e x - y := by
  induction b generalizing a with
  | zero =>
    have : a = t+1 := e
    subst a
    exact ⟨P.V y, by rw [P.hv, hy, map_zero, neg_zero], P.vv _, 0, by
      change P.H _ = P.S (P.V y) - y
      rw [map_zero, P.sv, sub_self]⟩
  | succ b ih =>
    obtain ⟨x, hx, hv, w, hw⟩ := ih (a+1) (by omega)
    obtain ⟨u, rfl⟩ := hr x hx
    refine ⟨P.V u, by rw [P.hv, hv, neg_zero], P.vv _, ?_⟩
    rw [P.step, P.svs, map_sub, P.hv, sub_neg_eq_add, map_add]
    cases b with
    | zero =>
      have : a = t := by omega
      subst t
      refine ⟨w + P.S u, ?_⟩
      change P.H _ = _ + P.S (P.V (P.H (P.S u))) - y
      rw [P.sv, map_add, hw]; abel
    | succ b =>
      refine ⟨w + P.walk b (a+1) t (by omega) (P.H (P.S u)), ?_⟩
      rw [P.chain b (a+1) t (by omega) _ (P.hh _), map_add, hw]; abel

end Grid
end Staircase

section Criterion

variable {k : Type} [CommRing k] {K L : CochainComplex (ModuleCat.{0} k) ℕ}

private theorem rep (K : CochainComplex (ModuleCat.{0} k) ℕ) (i : ℕ) (z : K.homology i) :
    ∃ x : K.X i, (K.d i (i+1)).hom x = 0 ∧
      (K.homologyι i).hom z = (K.pOpcycles i).hom x := by
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  exact ⟨_, ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) w,
    ConcreteCategory.congr_hom (K.homology_π_ι i) w⟩

private theorem map_rep (g : K ⟶ L) (i : ℕ) (z : K.homology i) (x : K.X i)
    (h : (K.homologyι i).hom z = (K.pOpcycles i).hom x) :
    (L.homologyι i).hom ((HomologicalComplex.homologyMap g i).hom z) =
      (L.pOpcycles i).hom ((g.f i).hom x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyι_naturality, ModuleCat.comp_apply,
    h, ← ModuleCat.comp_apply, HomologicalComplex.p_opcyclesMap, ModuleCat.comp_apply]

private theorem criterion (g : K ⟶ L)
    (inj : ∀ i (x : K.X i), (K.d i (i+1)).hom x = 0 →
      (∃ w, (L.d (i-1) i).hom w = (g.f i).hom x) →
      ∃ w, (K.d (i-1) i).hom w = x)
    (sur : ∀ i (y : L.X i), (L.d i (i+1)).hom y = 0 →
      ∃ x : K.X i, (K.d i (i+1)).hom x = 0 ∧
        ∃ w, (L.d (i-1) i).hom w = (g.f i).hom x - y) :
    QuasiIso g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have prev : (ComplexShape.up ℕ).prev i = i-1 := by cases i <;> simp
  refine ⟨(injective_iff_map_eq_zero (HomologicalComplex.homologyMap g i).hom).mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, e⟩ := rep K i z
    have h := map_rep g i z x e
    rw [hz, map_zero] at h
    apply (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
    rw [map_zero, e]
    apply ((K.sc i).moduleCat_pOpcycles_eq_zero_iff x).mpr
    have h' := ((L.sc i).moduleCat_pOpcycles_eq_zero_iff _).mp h.symm
    change ∃ w, (L.d ((ComplexShape.up ℕ).prev i) i).hom w = _ at h'
    change ∃ w, (K.d ((ComplexShape.up ℕ).prev i) i).hom w = _
    rw [prev] at h' ⊢
    exact inj i x hx h'
  · intro z
    obtain ⟨y, hy, e⟩ := rep L i z
    obtain ⟨x, hx, h⟩ := sur i y hy
    let u := K.cyclesMk x (i+1) (by simp) hx
    refine ⟨(K.homologyπ i).hom u, (ModuleCat.mono_iff_injective (L.homologyι i)).mp
      inferInstance ?_⟩
    have he : (K.homologyι i).hom ((K.homologyπ i).hom u) = (K.pOpcycles i).hom x :=
      (ConcreteCategory.congr_hom (K.homology_π_ι i) u).trans
        (congrArg (K.pOpcycles i).hom (K.i_cyclesMk _ _ _ _))
    rw [map_rep g i _ x he, e]
    apply ((L.sc i).moduleCat_pOpcycles_eq_iff _ _).mpr
    change ∃ w, (L.d ((ComplexShape.up ℕ).prev i) i).hom w = _
    rwa [prev]

end Criterion

namespace Grid

variable {k : Type} [CommRing k] (P : Grid k) (K : CochainComplex (ModuleCat.{0} k) ℕ)

private def bottom : CochainComplex (ModuleCat.{0} k) ℕ :=
  CochainComplex.of (fun i => P.C i 0) (fun _ => ModuleCat.ofHom P.H)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => P.hh x))

private theorem bottom_d (i : ℕ) (x : P.C i 0) :
    (P.bottom.d i (i+1)).hom x = P.H x := by
  simp only [bottom, CochainComplex.of_d]; rfl

private def edge (f : ∀ i, K.X i →ₗ[k] P.C 0 (i+1))
    (hf : ∀ i x, P.H (f i x) = 0)
    (hd : ∀ i x, f (i+1) ((K.d i (i+1)).hom x) = P.V (f i x)) :
    K ⟶ P.bottom :=
  CochainComplex.ofHom
    (fun i => ModuleCat.ofHom ((P.walk i 0 i (Nat.zero_add i)).comp (f i))) (by
      intro i
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      symm
      change (P.bottom.d i (i+1)).hom (P.walk i 0 i (Nat.zero_add _) (f i x)) =
        P.walk (i+1) 0 (i+1) (Nat.zero_add _) (f (i+1) ((K.d i (i+1)).hom x))
      rw [hd]
      exact (P.bottom_d i _).trans (P.chain i 0 i (Nat.zero_add _) _ (hf _ _)).symm)

private theorem quasi (f : ∀ i, K.X i →ₗ[k] P.C 0 (i+1))
    (hf : ∀ i x, P.H (f i x) = 0)
    (hd : ∀ i x, f (i+1) ((K.d i (i+1)).hom x) = P.V (f i x))
    (hr : P.exactRows) (hi : ∀ i, Function.Injective (f i))
    (hs : ∀ i (x : P.C 0 (i+1)), P.H x = 0 → ∃ u, f i u = x) :
    QuasiIso (P.edge K f hf hd) := by
  have hv (i) (x : K.X i) : (K.d i (i+1)).hom x = 0 ↔ P.V (f i x) = 0 := by
    rw [← hd, ← map_zero (f (i+1)), (hi _).eq_iff]
  apply criterion
  · rintro i x hx ⟨w, hw⟩
    have h := (hv _ _).mp hx
    cases i with
    | zero =>
      rw [P.bottom.shape _ _ (by decide)] at hw
      change 0 = P.S (f 0 x) at hw
      exact ⟨0, by rw [map_zero]; apply hi; rw [map_zero, ← P.close _ h, ← hw, map_zero]⟩
    | succ i =>
      change (P.bottom.d i (i+1)).hom w = _ at hw
      have hw := (P.bottom_d i w).symm.trans hw
      obtain ⟨u, hu, hv'⟩ := P.boundary hr i (f (i+1) x) (hf _ _) h w hw.symm
      obtain ⟨v, rfl⟩ := hs i u hu
      exact ⟨v, hi _ ((hd i v).trans hv')⟩
  · intro i y hy
    have hy := (P.bottom_d i y).symm.trans hy
    cases i with
    | zero =>
      change P.C 0 0 at y
      change P.H y = (0 : P.C 1 0) at hy
      obtain ⟨x, hx⟩ := hs 0 (P.V y) (by rw [P.hv, hy, map_zero, neg_zero])
      refine ⟨x, (hv 0 x).mpr (by rw [hx, P.vv]), 0, ?_⟩
      change _ = P.S (f 0 x) - y
      rw [map_zero, hx, P.sv, sub_self]; rfl
    | succ i =>
      obtain ⟨z, hz, h, w, hw⟩ := P.lift hr (i+1) 0 i (Nat.zero_add _) y hy
      obtain ⟨x, rfl⟩ := hs _ z hz
      exact ⟨x, (hv _ _).mpr h, w, (P.bottom_d i w).trans hw⟩

end Grid

section Concrete

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G)

/-- The differences of the chosen group elements from the identity. -/
@[expose] public def generatorDiff (i : Fin r) : Module.End k X.V :=
  (X.ρ (g i)).toLinearMap - LinearMap.id

public theorem generatorDiff_commute (i j : Fin r) :
    Function.Commute (generatorDiff g X i) (generatorDiff g X j) := by
  intro x
  have h : X.ρ (g i) (X.ρ (g j) x) = X.ρ (g j) (X.ρ (g i) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  change X.ρ (g i) (X.ρ (g j) x - x) - (X.ρ (g j) x - x) =
    X.ρ (g j) (X.ρ (g i) x - x) - (X.ρ (g i) x - x)
  rw [map_sub, map_sub, h]; abel

private def signed {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) : ℕ → M →ₗ[k] N
  | 0 => f
  | i+1 => -signed f i

private theorem signed_eq {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) (b : ℕ) (x : M) : signed f b x = (-1 : ℤ)^b • f x := by
  induction b with
  | zero => simp [signed]
  | succ b ih => rw [signed, LinearMap.neg_apply, ih, pow_succ, mul_neg_one, neg_smul]

local notation "R" b:max => TopRep.V (resolutionX X b)
local notation "D" b:max => generatorDiff g (resolutionX X b)

private def vert (a b : ℕ) :
    ((Fin a ↪o Fin r) → R b) →ₗ[k] ((Fin a ↪o Fin r) → R (b+1)) :=
  LinearMap.pi fun I => (d X b).hom.toContinuousLinearMap.toLinearMap.comp (LinearMap.proj I)

private theorem vert_comm (a b : ℕ) (x : (Fin a ↪o Fin r) → R b) :
    differential (D (b+1)) a (vert (r := r) X a b x) =
      vert X (a+1) b (differential (D b) a x) := by
  funext I
  change _ = (d X b).hom (differential _ _ _ _)
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  change (resolutionX X (b+1)).ρ _ ((d X b).hom _) - (d X b).hom _ =
    (d X b).hom ((resolutionX X b).ρ _ _ - _)
  rw [map_sub, hom_comm_apply]; rfl

private def matrix : Grid k where
  C a b := ModuleCat.of k ((Fin a ↪o Fin r) → R b)
  H {a b} := signed (differential (D b) a) b
  V {a b} := vert X a b
  S {a b} := LinearMap.pi fun I =>
    (ContinuousMap.evalCLM k (1 : G)).toLinearMap.comp (LinearMap.proj I)
  hh {a b} x := by
    rw [signed_eq, signed_eq, map_zsmul]
    have h := LinearMap.congr_fun (differential_sq _ (generatorDiff_commute g
      (resolutionX X b)) a) x
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [h, smul_zero, smul_zero]
  vv {a b} x := by
    funext I
    exact congrArg (fun f => (TopRep.Hom.hom f) (x I)) (d_comp_d X b)
  hv {a b} x := by
    rw [signed_eq, signed_eq, vert_comm, map_zsmul, pow_succ, mul_neg_one, neg_smul]
  sv x := rfl
  svs {a b} x := funext fun I => hom_d_succ_apply_apply X b (x I) 1

end Concrete

section Comparison

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G)
local notation "R" i:max => TopRep.V (resolutionX X i)

private def nilIndex : Fin 0 ↪o Fin r := OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => i.elim0)

private theorem hom_ext {i : ℕ} {x y : R (i+1)}
    (hx : ∀ g, (resolutionX X (i+1)).ρ g x = x)
    (hy : ∀ g, (resolutionX X (i+1)).ρ g y = y)
    (e : ∀ u : Fin i → G, resolutionEval X (i+1) x (Fin.partialProd u) =
      resolutionEval X (i+1) y (Fin.partialProd u)) : x = y := by
  apply resolutionEval_injective
  funext z
  let u := fun i : Fin i => (z i.castSucc)⁻¹ * z i.succ
  rw [← Fin.partialProd_left_inv z]
  exact (resolutionEval_mul_left_of_forall_ρ_eq hx (z 0) (Fin.partialProd u)).trans
    ((congrArg (X.ρ (z 0)) (e u)).trans
      (resolutionEval_mul_left_of_forall_ρ_eq hy (z 0) (Fin.partialProd u)).symm)

private def start (h : Continuous fun z : G × X.V => X.ρ z.1 z.2) (i : ℕ) :
    C(Fin i → G, X.V) →ₗ[k] ((Fin 0 ↪o Fin r) → R (i+1)) where
  toFun x _ := homogenization X h i x
  map_add' x y := by
    funext I
    apply resolutionEval_injective
    funext z
    simp only [Pi.add_apply, map_add]
    rw [resolutionEval_homogenization, resolutionEval_homogenization, resolutionEval_homogenization]
    exact map_add _ _ _
  map_smul' c x := by
    funext I
    apply resolutionEval_injective
    funext z
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
    rw [resolutionEval_homogenization, resolutionEval_homogenization]
    exact map_smul _ _ _

private theorem start_inj (h : Continuous fun z : G × X.V => X.ρ z.1 z.2) (i : ℕ) : Function.Injective (start (r := r) X h i) := by
  intro x y e
  have he : homogenization X h i x = homogenization X h i y := congrFun e nilIndex
  ext z
  rw [← resolutionEval_homogenization_partialProd h i x z, he,
    resolutionEval_homogenization_partialProd]

private theorem start_h (h : Continuous fun z : G × X.V => X.ρ z.1 z.2) (i : ℕ) (x : C(Fin i → G, X.V)) :
    (matrix g X).H (a := 0) (b := i+1) (start X h i x) = 0 := by
  change signed (differential (generatorDiff g (resolutionX X (i+1))) 0) (i+1) (start X h i x) = 0
  rw [signed_eq]
  suffices differential (generatorDiff g (resolutionX X (i+1))) 0 (start X h i x) = 0 by
    rw [this, smul_zero]
  funext I
  rw [differential, LinearMap.pi_apply, LinearMap.sum_apply, Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, LinearMap.smul_apply,
    Fin.val_zero, pow_zero, one_smul]
  exact sub_eq_zero.mpr (ρ_homogenization h i x (g (I 0)))

private theorem start_v (h : Continuous fun z : G × X.V => X.ρ z.1 z.2) (i : ℕ) (x : C(Fin i → G, X.V)) :
    start (r := r) X h (i+1) (((continuousInhomogeneousCochains X h).d i (i+1)).hom x) =
      vert X 0 (i+1) (start X h i x) := by
  funext I
  refine hom_ext X (ρ_homogenization h (i+1) _)
    (fun u => show (resolutionX X (i+2)).ρ u ((d X (i+1)).hom (homogenization X h i x)) = _
      by rw [← ContIntertwiningMap.isIntertwining, ρ_homogenization h i x]; rfl) ?_
  intro z
  exact (resolutionEval_homogenization_partialProd h (i+1) _ z).trans
    ((continuousInhomogeneousCochains_d_apply h i x z).trans
      ((continuousInhomogeneousCochainsD_apply h i x z).symm.trans (resolutionEval_d_partialProd h (ρ_homogenization h i x)
        (resolutionEval_homogenization_partialProd h i x) z).symm))

/-- Paper: BMS Lemma 7.3, §7. In degree n homogenize, then alternate
evaluation at 1 with the signed Koszul differential n times and evaluate
at 1 once more. This construction needs no completeness assumptions. -/
public def continuousKoszulMap (h : Continuous fun z : G × X.V => X.ρ z.1 z.2) :
    continuousInhomogeneousCochains X h ⟶ koszul (generatorDiff g X) (generatorDiff_commute g X) :=
  (matrix g X).edge (continuousInhomogeneousCochains X h) (start X h) (start_h g X h) (start_v X h)
/-- The map to the Koszul complex from a single bidegree of the
homogeneous cochain resolution, horizontal degree first. -/
public def resolutionStep (b a t : ℕ) (e : b + a = t) :
    ((Fin a ↪o Fin r) → R (b+1)) →ₗ[k] ((Fin t ↪o Fin r) → X.V) :=
  (matrix g X).walk b a t (by omega)

/-- On the edge in Koszul degree zero this recovers the actual
continuous comparison map. -/
public theorem resolutionStep_start (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (b : ℕ) (x : C(Fin b → G, X.V)) :
    resolutionStep g X b 0 b rfl (fun _ => homogenization X h b x) =
      ((continuousKoszulMap g X h).f b).hom x := by rfl

/-- On the edge in cochain degree zero this evaluates at the identity. -/
public theorem resolutionStep_zero (a : ℕ) (x : (Fin a ↪o Fin r) → R 1) :
    resolutionStep g X 0 a a (Nat.zero_add _) x = fun I => x I 1 := by
  rfl

/-- One stage of the finite recursion on the homogeneous resolution.
This identifies the contraction, the horizontal differential and its sign. -/
public theorem resolutionStep_succ (b a t : ℕ) (e : b+1 + a = t)
    (x : (Fin a ↪o Fin r) → R (b+2)) :
    resolutionStep g X (b+1) a t e x =
      resolutionStep g X b (a+1) t (by omega) ((-1 : ℤ) ^ (b+1) •
        differential (generatorDiff g (resolutionX X (b+1))) a (fun I => x I 1)) := by
  refine ((matrix g X).step b a t (by omega) x).trans ?_
  exact congrArg (resolutionStep g X b (a+1) t (by omega))
    (signed_eq (differential (generatorDiff g (resolutionX X (b+1))) a) (b+1)
      (fun I => x I 1))

/-- The total differential has the usual cochain sign on the Koszul
differential. This holds on all cochains, without an invariance premise. -/
public theorem resolutionStep_d (b a t : ℕ) (e : b + a = t) (x : (Fin a ↪o Fin r) → R (b+1)) :
    differential (generatorDiff g X) t (resolutionStep g X b a t e x) =
      resolutionStep g X (b+1) a (t+1) (by omega) (fun I => (d X (b+1)).hom (x I)) +
      (-1 : ℤ) ^ b • resolutionStep g X b (a+1) (t+1) (by omega)
        (differential (generatorDiff g (resolutionX X (b+1))) a x) := by
  refine ((matrix g X).walk_pair b a t (by omega) x).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  change -(resolutionStep g X b (a+1) (t+1) (by omega)
    (signed (differential (generatorDiff g (resolutionX X (b+1))) a) (b+1) x)) = _
  rw [signed_eq, map_zsmul, pow_succ, mul_neg_one, neg_smul, neg_neg]

end Comparison

section Rows

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
  {r a : ℕ} (D : Fin r → Module.End k M)

private def prepend (i : Fin r) (I : Fin a ↪o Fin r) (h : ∀ j, i < I j) :
    Fin (a+1) ↪o Fin r :=
  OrderEmbedding.ofStrictMono _ (Fin.strictMono_cons.mpr ⟨h, I.strictMono⟩)

private def drop (I : Fin (a+1) ↪o Fin r) : Fin a ↪o Fin r :=
  (0 : Fin (a+1)).succAboveOrderEmb.trans I

private theorem drop_gt (I : Fin (a+1) ↪o Fin r) (j : Fin a) : I 0 < drop I j :=
  I.strictMono (Fin.succ_pos j)

private theorem first_term (x : (Fin a ↪o Fin r) → M) (I : Fin (a+1) ↪o Fin r)
    (hx : ∀ J : Fin a ↪o Fin r, (∃ j, J j = I 0) → x J = 0) :
    differential D a x I = D (I 0) (x (drop I)) := by
  rw [differential, LinearMap.pi_apply, LinearMap.sum_apply, Fin.sum_univ_succ]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Fin.val_zero, pow_zero, one_smul]
  refine (congrArg (D (I 0) (x (drop I)) + ·) (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  rw [hx _ ⟨⟨0, Nat.zero_lt_of_lt j.isLt⟩, ?_⟩, map_zero, smul_zero]
  rw [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply]
  rw [Fin.succAbove_succ_of_le _ _ (Fin.mk_le_mk.mpr (Nat.zero_le _))]
  rfl

private theorem fixed_before (z : (Fin (a+1) ↪o Fin r) → M)
    (hz : differential D (a+1) z = 0) (i : Fin r)
    (hi : ∀ I, I 0 < i → z I = 0) (I : Fin (a+1) ↪o Fin r)
    (he : I 0 = i) (j : Fin r) (hj : j < i) : D j (z I) = 0 := by
  let J := prepend j I (fun u => (hj.trans_le he.ge).trans_le
    (I.monotone (Fin.zero_le u)))
  have hJ : J 0 = j := rfl
  have ht : drop J = I := by
    ext u
    rfl
  have h := first_term D z J (fun K ⟨t, h⟩ =>
    hi K ((K.monotone (Fin.zero_le t)).trans_lt (by rw [h, hJ]; exact hj)))
  rw [hz, Pi.zero_apply, ht, hJ] at h
  exact h.symm

private theorem rows (hc : ∀ i j, Function.Commute (D i) (D j))
    (hp : ∀ (i : Fin r) (x : M), (∀ j, j < i → D j x = 0) →
      ∃ y, D i y = x ∧ ∀ j, j < i → D j y = 0)
    (z : (Fin (a+1) ↪o Fin r) → M) (hz : differential D (a+1) z = 0) :
    ∃ x, differential D a x = z := by
  suffices ∀ n, n ≤ r → ∀ z : (Fin (a+1) ↪o Fin r) → M, differential D (a+1) z = 0 →
      (∀ I, (I 0).val < n → z I = 0) → ∃ x, differential D a x = z from
    this 0 (Nat.zero_le _) z hz (fun _ h => False.elim (Nat.not_lt_zero _ h))
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro z _ h
    exact ⟨0, (map_zero _).trans (funext fun I => (h I (I 0).isLt).symm)⟩
  | of_succ n hn ih =>
    intro z hz h
    let i : Fin r := ⟨n, hn⟩
    have h' : ∀ I, I 0 < i → z I = 0 := h
    have aux (J : Fin a ↪o Fin r) :
        ∃ y, (∀ j, j < i → D j y = 0) ∧
          (∀ e : ∀ u, i < J u, D i y = z (prepend i J e)) ∧
          ((∃ u, J u ≤ i) → y = 0) := by
      by_cases e : ∀ u, i < J u
      · obtain ⟨y, hy, hj⟩ := hp i _ (fixed_before D z hz i h' (prepend i J e)
          rfl)
        exact ⟨y, hj, fun _ => hy, fun ⟨u, hu⟩ => False.elim ((e u).not_ge hu)⟩
      · exact ⟨0, fun _ _ => map_zero _, fun h => False.elim (e h), fun _ => rfl⟩
    choose y hy using aux
    obtain ⟨x, hx⟩ := ih (z - differential D a y) (by
      rw [map_sub, hz, ← LinearMap.comp_apply, differential_sq D hc, LinearMap.zero_apply,
        sub_zero]) (by
      intro I hI
      have le : I 0 ≤ i := Nat.le_of_lt_succ hI
      rw [Pi.sub_apply, first_term D y I (fun J ⟨t, ht⟩ => (hy J).2.2
        ⟨t, ht.le.trans le⟩), sub_eq_zero]
      rcases le.eq_or_lt with eq | lt
      · have e : ∀ u, i < drop I u := eq ▸ drop_gt I
        have he : prepend i (drop I) e = I := by
          ext u
          cases u using Fin.cases with
          | zero => exact congrArg Fin.val eq.symm
          | succ u => rfl
        rw [eq, (hy _).2.1 e, he]
      · rw [h' I lt, (hy _).1 _ lt])
    exact ⟨x + y, by rw [map_add, hx, sub_add_cancel]⟩

end Rows

section Exactness

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G)
local notation "R" i:max => TopRep.V (resolutionX X i)
local notation "D" i:max => generatorDiff g (resolutionX X i)

private theorem sign_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (f : M →ₗ[k] N) (b : ℕ) (x : M)
    (e : signed f b x = 0) : f x = 0 := by
  induction b with
  | zero => exact e
  | succ b ih => apply ih; rwa [signed, LinearMap.neg_apply, neg_eq_zero] at e

private theorem exact_rows
    (hp : ∀ b (i : Fin r) (x : R (b+1)), (∀ j, j < i → (D (b+1)) j x = 0) →
      ∃ y, (D (b+1)) i y = x ∧ ∀ j, j < i → (D (b+1)) j y = 0) :
    (matrix g X).exactRows := by
  intro a b x hx
  change (Fin (a+1) ↪o Fin r) → R (b+1) at x
  obtain ⟨y, hy⟩ := rows (D (b+1)) (generatorDiff_commute g _) (hp b) x
    (sign_zero _ (b+1) _ hx)
  refine ⟨(-1 : ℤ)^(b+1) • y, ?_⟩
  change signed (differential (D (b+1)) a) (b+1) ((-1 : ℤ)^(b+1) • y) = x
  rw [signed_eq, map_zsmul, hy, smul_smul, ← mul_pow]
  simp

variable [LocallyCompactSpace G]

private theorem start_surj
    (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hi : ∀ b (x : R (b+1)), (∀ j, (D (b+1)) j x = 0) →
      ∀ u, (resolutionX X (b+1)).ρ u x = x)
    (i : ℕ) (x : (matrix g X).C 0 (i+1)) (hx : (matrix g X).H (a := 0) (b := i+1) x = 0) :
    ∃ u, start X h i u = x := by
  change (Fin 0 ↪o Fin r) → R (i+1) at x
  have hz := sign_zero (differential (D (i+1)) 0) (i+1) x hx
  have hnil (J : Fin 0 ↪o Fin r) : J = nilIndex := by ext j; exact j.elim0
  have inv := hi i (x nilIndex) (fun j => by
    let J : Fin 1 ↪o Fin r := OrderEmbedding.ofStrictMono (fun _ => j)
      (fun {s t} h => False.elim (h.ne (Subsingleton.elim _ _)))
    have e := first_term (D (i+1)) x J (fun _ ⟨u,_⟩ => u.elim0)
    rw [hz, Pi.zero_apply, hnil (drop J)] at e
    exact e.symm)
  let f : C(Fin i → G, X.V) :=
    ⟨fun z => resolutionEval X (i+1) (x nilIndex) (Fin.partialProd z),
     (continuous_resolutionEval X _ _).comp
       (continuous_pi fun j => Continuous.finPartialProd (fun l => continuous_apply l) j)⟩
  refine ⟨f, funext fun J => ?_⟩
  rw [hnil J]
  exact hom_ext X (ρ_homogenization h i f) inv
    (resolutionEval_homogenization_partialProd h i f)

/-- The two properties needed on coinduced modules are detection of
invariants and solvability of successive difference equations. -/
public theorem continuousKoszulMap_quasiIso_of_resolution
    (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hi : ∀ b (x : R (b+1)), (∀ j, (D (b+1)) j x = 0) →
      ∀ u, (resolutionX X (b+1)).ρ u x = x)
    (hp : ∀ b (i : Fin r) (x : R (b+1)), (∀ j, j < i → (D (b+1)) j x = 0) →
      ∃ y, (D (b+1)) i y = x ∧ ∀ j, j < i → (D (b+1)) j y = 0) :
    QuasiIso (continuousKoszulMap g X h) :=
  (matrix g X).quasi (continuousInhomogeneousCochains X h) (start X h) (start_h g X h) (start_v X h)
    (exact_rows g X hp) (start_inj X h) (start_surj g X h hi)

end Exactness

end Masullo.Foundations.PrismaticSite.AOmega
