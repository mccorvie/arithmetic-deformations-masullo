module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart
public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates

/-!
# Jackson differentials in the logarithmic basis

Complete I.3.2.3, p. 85, and BMS §9. The calculation is made before
dividing by a period. Any additive change of coefficients preserves it,
including the composite of the two completions and extension of scalars.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory Masullo.ADII PeriodChart
local notation "S" => Polynomial ℤ

section Operators

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame d R)
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R

/-- Paper: BMS §9, logarithmic derivative on the integral Jackson coefficients. -/
def logOp (i : Fin d) : Module.End S H :=
  (Algebra.lmul S H (E.t i)).comp (E.partialOp i)

theorem logOp_apply (i : Fin d) (x : H) : logOp E i x = E.t i * E.partialOp i x := by rfl

theorem logOp_difference (i : Fin d) (x : H) :
    h • logOp E i x = E.shift i x - x := by
  rw [Algebra.smul_def, logOp_apply, ← mul_assoc, E.partial_difference]

/-- The Jackson rule when the first factor is fixed by the dilation. -/
theorem partial_mul_fixed (i : Fin d) {a : H} (ha : E.shift i a = a) (x : H) :
    E.partialOp i (a * x) = a * E.partialOp i x := by
  apply E.ht_regular i
  dsimp only
  rw [E.partial_difference, map_mul, ha, mul_left_comm _ a, E.partial_difference, mul_sub]

theorem logOp_commute (i j : Fin d) : Function.Commute (logOp E i) (logOp E j) := by
  by_cases e : i = j
  · subst j
    exact fun _ => rfl
  intro x
  simp only [logOp_apply, partial_mul_fixed E i (show E.shift i (E.t j) = E.t j by
    rw [E.shift_t, ite_eq_right (Ne.symm e)]), partial_mul_fixed E j
      (show E.shift j (E.t i) = E.t i by rw [E.shift_t, ite_eq_right e])]
  rw [E.partial_commute i j x, mul_left_comm]

/-- The multiplier on an increasing exterior symbol. -/
@[expose] def weight {n : ℕ} (I : Fin n ↪o Fin d) : H := ∏ j, E.t (I j)

theorem weight_unit (hu : ∀ i, IsUnit (E.t i)) {n : ℕ} (I : Fin n ↪o Fin d) :
    IsUnit (weight E I) :=
  IsUnit.prod_univ_iff.mpr fun i => hu (I i)

private theorem weight_step {n : ℕ} (I : Fin (n + 1) ↪o Fin d) (j : Fin (n + 1)) (x : H) :
    logOp E (I j) (weight E (j.succAboveOrderEmb.trans I) * x) =
      weight E I * E.partialOp (I j) x := by
  have hf : E.shift (I j) (weight E (j.succAboveOrderEmb.trans I)) =
      weight E (j.succAboveOrderEmb.trans I) := by
    rw [weight, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [E.shift_t, ite_eq_right (show (j.succAboveOrderEmb.trans I) k ≠ I j from
      I.injective.ne (Fin.succAbove_ne j k))]
  rw [logOp_apply, partial_mul_fixed E _ hf, ← mul_assoc]
  exact congrArg (· * E.partialOp (I j) x)
    (Fin.prod_univ_succAbove (fun k => E.t (I k)) j).symm

private def weighted (hu : ∀ i, IsUnit (E.t i)) (n : ℕ) :
    ((Fin n ↪o Fin d) → H) ≃ₗ[S] ((Fin n ↪o Fin d) → H) :=
  LinearEquiv.piCongrRight fun I =>
    (LinearEquiv.smulOfUnit (weight_unit E hu I).unit).restrictScalars S

/-- Paper: Complete §I.3.2.3, p. 85, and BMS §9. Multiply by the product
of the coordinates on the wedge. Both differentials insert at position
j with sign (-1)^j and use exactly the same omitted tuple. -/
def integralIso (hu : ∀ i, IsUnit (E.t i)) :
    E.L ≅ koszul (logOp E) (logOp_commute E) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (weighted E hu n).toModuleIso) ?_
  intro n m e
  obtain rfl : n + 1 = m := e
  simp only [EtaleFrame.L, jacksonComplex, koszul, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change differential (logOp E) n (fun J => weight E J * x J) I =
    weight E I * jacksonDifferential E.partialOp n x I
  simp only [differential, jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, weight_step,
    Finset.mul_sum, mul_smul_comm]

theorem integralIso_apply (hu : ∀ i, IsUnit (E.t i)) (n : ℕ)
    (x : (Fin n ↪o Fin d) → H) (I : Fin n ↪o Fin d) :
    (integralIso E hu).hom.f n x I = weight E I * x I := by rfl

end Operators

section Transport

variable {B : Type} [CommRing B] (G : ModuleCat.{0} S ⥤ ModuleCat.{0} B) [G.Additive]
  {M : Type} [AddCommGroup M] [Module S M] {d : ℕ} (D : Fin d → Module.End S M)

local notation "V" => G.obj (ModuleCat.of S M)

/-- Transport a coefficient operator along an additive functor. -/
def transport (i : Fin d) : Module.End B V := (G.map (ModuleCat.ofHom (D i))).hom

theorem transport_apply (i : Fin d) (x : V) :
    transport G D i x = G.map (ModuleCat.ofHom (D i)) x := by rfl

theorem transport_commute (hc : ∀ i j, Function.Commute (D i) (D j)) (i j : Fin d) :
    Function.Commute (transport G D i) (transport G D j) := by
  have e : ModuleCat.ofHom (D j) ≫ ModuleCat.ofHom (D i) =
      ModuleCat.ofHom (D i) ≫ ModuleCat.ofHom (D j) :=
    ModuleCat.hom_ext (LinearMap.ext (hc i j))
  intro x
  have y := G.congr_map e
  rw [Functor.map_comp, Functor.map_comp] at y
  exact congrArg (fun f : V ⟶ V => f x) y

variable (M) in
private def proj {ι : Type} (i : ι) : ModuleCat.of S (ι → M) ⟶ ModuleCat.of S M :=
  ModuleCat.ofHom (LinearMap.proj i)

variable (M) in
private def single {ι : Type} [DecidableEq ι] (i : ι) :
    ModuleCat.of S M ⟶ ModuleCat.of S (ι → M) :=
  ModuleCat.ofHom (LinearMap.single S (fun _ : ι => M) i)

private theorem split_sum (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, proj M i ≫ single M i) = 𝟙 (ModuleCat.of S (ι → M)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  simp [ModuleCat.hom_sum, LinearMap.sum_apply, proj, single, Finset.sum_apply, Pi.single_apply]

variable (M) in
/-- Finite exterior coordinates after an additive change of coefficients. -/
def coordinates (ι : Type) [Finite ι] :
    G.obj (ModuleCat.of S (ι → M)) ≃ₗ[B] (ι → V) := by
  classical
  letI := Fintype.ofFinite ι
  refine LinearEquiv.ofBijective (LinearMap.pi fun i => (G.map (proj M i)).hom) ⟨?_, ?_⟩
  · intro x y h
    have e := G.congr_map (split_sum (M := M) ι)
    simp only [Functor.map_sum, Functor.map_comp, G.map_id] at e
    have a (z : G.obj (ModuleCat.of S (ι → M))) :
        (∑ i : ι, G.map (single M i) (G.map (proj M i) z)) = z := by
      simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using
        congrArg (fun f => ModuleCat.Hom.hom f z) e
    exact (a x).symm.trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (G.map (single M i)) (congrFun h i)).trans (a y))
  · intro x
    refine ⟨∑ i : ι, G.map (single M i) (x i), ?_⟩
    funext j
    rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single j]
    · have e : single M j ≫ proj M j = 𝟙 _ := by
        ext z
        simp [single, proj]
      change (G.map (single M j) ≫ G.map (proj M j)) (x j) = _
      rw [← Functor.map_comp, e, G.map_id]
      rfl
    · intro i _ h
      have e : single M i ≫ proj M j = 0 := by
        ext z
        simp [single, proj, h.symm]
      change (G.map (single M i) ≫ G.map (proj M j)) (x i) = _
      rw [← Functor.map_comp, e, G.map_zero]
      rfl
    · simp

private theorem proj_d (n : ℕ) (I : Fin (n + 1) ↪o Fin d) :
    ModuleCat.ofHom (differential D n) ≫ proj M I =
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ j.val) •
        (proj M (j.succAboveOrderEmb.trans I) ≫ ModuleCat.ofHom (D (I j))) := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, proj]
  rfl

/-- Applying G to the Koszul complex gives the Koszul complex of the
transported operators. The projection identity keeps the exterior signs. -/
def transportIso (hc : ∀ i j, Function.Commute (D i) (D j)) :
    (G.mapHomologicalComplex (.up ℕ)).obj (koszul D hc) ≅
      koszul (transport G D) (transport_commute G D hc) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (coordinates G M (Fin n ↪o Fin d)).toModuleIso) ?_
  intro n m e
  obtain rfl : n + 1 = m := e
  simp only [CategoryTheory.Functor.mapHomologicalComplex_obj_d, koszul, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change differential (transport G D) n (fun J => G.map (proj M J) x) I =
    (G.map (ModuleCat.ofHom (differential D n)) ≫ G.map (proj M I)).hom x
  rw [← Functor.map_comp, proj_d, Functor.map_sum, ModuleCat.hom_sum]
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Functor.map_zsmul, Functor.map_comp,
    ModuleCat.hom_zsmul, ModuleCat.hom_comp, transport]

theorem transportIso_apply (hc : ∀ i j, Function.Commute (D i) (D j)) (n : ℕ)
    (x : G.obj (ModuleCat.of S ((Fin n ↪o Fin d) → M))) (I : Fin n ↪o Fin d) :
    (transportIso G D hc).hom.f n x I =
      G.map (ModuleCat.ofHom (LinearMap.proj I : ((Fin n ↪o Fin d) → M) →ₗ[S] M)) x := by
  rfl

end Transport

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
