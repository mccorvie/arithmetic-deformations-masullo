module

public import Masullo.PartIV.Chapter2.FamilyBaseChange
public import Masullo.PartIV.Chapter2.Groupoids

/-! The fixed-bound effectivity clause of Complete Theorem IV.2.4.4.1. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

universe u

section IntegralComparisons

variable {D E : Type u} [CommRing D] [CommRing E]
variable {φ : D →+* D} {ψ : E →+* E} {t : D} {t' : E} {r N : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A rank-`r` local projective lattice
with its adic Frobenius comparison and both integral maps for the bound `N`. The
localization equations give the maps `t^N C` and `t^N C⁻¹` on tensor generators. -/
structure BoundedLocalComparison (φ : D →+* D) (t : D) (r N : ℕ) where
  lattice : Vect.{u, u} D r
  comparison :
    PullbackModule ((algebraMap D (Localization.Away t)).comp φ) lattice.carrier
      ≃ₗ[Localization.Away t] PullbackModule (algebraMap D (Localization.Away t)) lattice.carrier
  forward : PullbackModule φ lattice.carrier →ₗ[D] lattice.carrier
  backward : lattice.carrier →ₗ[D] PullbackModule φ lattice.carrier
  forward_localized (x : lattice.carrier) :
    let i := algebraMap D (Localization.Away t)
    PullbackModule.tmul i 1 (forward (PullbackModule.tmul φ 1 x)) =
      (i t)^N • comparison (PullbackModule.tmul (i.comp φ) 1 x)
  backward_localized (x : lattice.carrier) :
    let i := algebraMap D (Localization.Away t)
    PullbackModule.compEquiv φ i lattice.carrier (PullbackModule.tmul i 1 (backward x)) =
      (i t)^N • comparison.symm (PullbackModule.tmul i 1 x)
  forward_backward (x : lattice.carrier) : forward (backward x) = t^(2*N) • x
  backward_forward (x : PullbackModule φ lattice.carrier) :
    backward (forward x) = t^(2*N) • x

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. The scalar extensions of the two integral maps
are exactly the prescribed comparison and its inverse multiplied by the same power of the
division factor. -/
theorem BoundedLocalComparison.localized_maps (X : BoundedLocalComparison φ t r N) :
    let i := algebraMap D (Localization.Away t)
    let transport := PullbackModule.compEquiv φ i X.lattice.carrier
    (PullbackModule.map i X.forward).comp transport.symm.toLinearMap =
      (i t)^N • X.comparison.toLinearMap ∧
    transport.toLinearMap.comp (PullbackModule.map i X.backward) =
      (i t)^N • X.comparison.symm.toLinearMap := by
  dsimp only
  constructor
  · apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.compEquiv_symm_tmul,
      PullbackModule.map_tmul, LinearMap.smul_apply] using X.forward_localized x
  · apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      LinearMap.smul_apply] using X.backward_localized x

/-- Scalar extension of the Frobenius pullback along a commuting square, using the
specified isomorphism from the scalar extension of the original lattice. -/
def boundedFrobeniusBaseChangeEquiv {f : D →+* E} (comm : f.comp φ = ψ.comp f)
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    (e : PullbackModule f M ≃ₗ[E] P) :
    PullbackModule f (PullbackModule φ M) ≃ₗ[E] PullbackModule ψ P :=
  (((PullbackModule.compEquiv φ f M).trans (PullbackModule.congr comm M)).trans
    (PullbackModule.compEquiv f ψ M).symm).trans (PullbackModule.mapEquiv ψ e)

/-- Characterizing equation for the Frobenius scalar extension isomorphism. -/
theorem boundedFrobeniusBaseChangeEquiv_def {f : D →+* E} (comm : f.comp φ = ψ.comp f)
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    (e : PullbackModule f M ≃ₗ[E] P) :
    boundedFrobeniusBaseChangeEquiv comm e =
      (((PullbackModule.compEquiv φ f M).trans (PullbackModule.congr comm M)).trans
        (PullbackModule.compEquiv f ψ M).symm).trans (PullbackModule.mapEquiv ψ e) := by rfl

/-- An identification of the base change of one bounded comparison with another. The
integral maps commute with the identification on both Frobenius legs. -/
structure BoundedLocalReductionIso (f : D →+* E) (comm : f.comp φ = ψ.comp f)
    (X : BoundedLocalComparison φ t r N) (Y : BoundedLocalComparison ψ t' r N) where
  toLinearEquiv : PullbackModule f X.lattice.carrier ≃ₗ[E] Y.lattice.carrier
  divisionFactor_eq : f t = t'
  forward_comm : toLinearEquiv.toLinearMap.comp (PullbackModule.map f X.forward) =
    Y.forward.comp (boundedFrobeniusBaseChangeEquiv comm toLinearEquiv).toLinearMap
  backward_comm :
    (boundedFrobeniusBaseChangeEquiv comm toLinearEquiv).toLinearMap.comp
      (PullbackModule.map f X.backward) = Y.backward.comp toLinearEquiv.toLinearMap

end IntegralComparisons

section IntegralReduction

variable {D E T : Type u} [CommRing D] [CommRing E] [CommRing T]
variable {φ : D →+* D} {ψ : E →+* E} {θ : T →+* T} {t : D} {t' : E} {t'' : T}
variable {r N : ℕ}

/-- The product identity for two integral maps is preserved by scalar extension. -/
private theorem pullback_smul_product {M P : Type u} [AddCommGroup M] [Module D M]
    [AddCommGroup P] [Module D P] (f : D →+* E) (A : M →ₗ[D] P) (B : P →ₗ[D] M)
    (c : D) (h : ∀ x, A (B x) = c • x) (z : PullbackModule f P) :
    PullbackModule.map f A (PullbackModule.map f B z) = f c • z := by
  have he : (PullbackModule.map f A).comp (PullbackModule.map f B) =
      f c • (LinearMap.id : PullbackModule f P →ₗ[E] PullbackModule f P) := by
    apply PullbackModule.semilinear_ext
    intro x
    simp only [LinearMap.comp_apply, PullbackModule.map_tmul, LinearMap.smul_apply,
      LinearMap.id_apply, h, PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]
  exact LinearMap.congr_fun he z

/-- Dividing both maps by the same unit gives inverse linear equivalences. -/
private theorem scaled_inverse_equiv {K M P : Type u} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    (a : Kˣ) (A : M →ₗ[K] P) (B : P →ₗ[K] M)
    (hA : ∀ x, A (B x) = (a : K)^2 • x) (hB : ∀ x, B (A x) = (a : K)^2 • x) :
    ∃ e : M ≃ₗ[K] P, (∀ x, A x = (a : K) • e x) ∧
      (∀ x, B x = (a : K) • e.symm x) := by
  let AI : M →ₗ[K] P := (↑a⁻¹ : K) • A
  let BI : P →ₗ[K] M := (↑a⁻¹ : K) • B
  have ha : (↑a⁻¹ : K) * (↑a⁻¹ * (a : K)^2) = 1 := by
    rw [pow_two, ← mul_assoc (↑a⁻¹ : K) (a : K) (a : K), Units.inv_mul, one_mul,
      Units.inv_mul]
  have hAI : AI.comp BI = LinearMap.id := by
    ext x
    simp only [AI, BI, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hA,
      LinearMap.id_apply, ← mul_smul, ha, one_smul]
  have hBI : BI.comp AI = LinearMap.id := by
    ext x
    simp only [AI, BI, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hB,
      LinearMap.id_apply, ← mul_smul, ha, one_smul]
  refine ⟨LinearEquiv.ofLinearMap AI BI hAI hBI, ?_, ?_⟩
  · intro x
    simp only [LinearEquiv.coe_ofLinearMap, AI, LinearMap.smul_apply, ← mul_smul,
      Units.mul_inv, one_smul]
  · intro x
    simp only [LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap, BI,
      LinearMap.smul_apply, ← mul_smul, Units.mul_inv, one_smul]

/-- Recover the localized comparison from the two integral maps after inverting the
division factor. -/
private theorem localized_integral_comparison
    {M : Type u} [AddCommGroup M] [Module D M]
    (A : PullbackModule φ M →ₗ[D] M) (B : M →ₗ[D] PullbackModule φ M)
    (hA : ∀ x, A (B x) = t^(2*N) • x) (hB : ∀ x, B (A x) = t^(2*N) • x) :
    let i := algebraMap D (Localization.Away t)
    ∃ e : PullbackModule (i.comp φ) M ≃ₗ[Localization.Away t] PullbackModule i M,
      (∀ x : M, PullbackModule.tmul i 1 (A (PullbackModule.tmul φ 1 x)) =
        (i t)^N • e (PullbackModule.tmul (i.comp φ) 1 x)) ∧
      (∀ x : M, PullbackModule.compEquiv φ i M (PullbackModule.tmul i 1 (B x)) =
        (i t)^N • e.symm (PullbackModule.tmul i 1 x)) := by
  dsimp only
  let i := algebraMap D (Localization.Away t)
  let U := PullbackModule.compEquiv φ i M
  let LA := (PullbackModule.map i A).comp U.symm.toLinearMap
  let LB := U.toLinearMap.comp (PullbackModule.map i B)
  let a := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).pow N).unit
  have ha : (a : Localization.Away t) = (i t)^N :=
    IsUnit.unit_spec _
  have hs : i (t^(2*N)) = (a : Localization.Away t)^2 := by
    rw [ha, map_pow, mul_comm 2 N, pow_mul]
  have hLA (x : PullbackModule i M) : LA (LB x) = (a : Localization.Away t)^2 • x := by
    simp only [LA, LB, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, pullback_smul_product i A B _ hA, hs]
  have hLB (x : PullbackModule (i.comp φ) M) : LB (LA x) = (a : Localization.Away t)^2 • x := by
    simp only [LA, LB, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      pullback_smul_product i B A _ hB, hs, map_smul, LinearEquiv.apply_symm_apply]
  obtain ⟨e, heA, heB⟩ := scaled_inverse_equiv a LA LB hLA hLB
  refine ⟨e, ?_, ?_⟩
  · intro x
    simpa only [LA, U, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.map_tmul, ha] using
        heA (PullbackModule.tmul (i.comp φ) 1 x)
  · intro x
    simpa only [LB, U, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.map_tmul, ha] using heB (PullbackModule.tmul i 1 x)

private theorem frobeniusBaseChange_tmul {f : D →+* E} (comm : f.comp φ = ψ.comp f)
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    (e : PullbackModule f M ≃ₗ[E] P) (s : E) (a : D) (x : M) :
    boundedFrobeniusBaseChangeEquiv comm e
      (PullbackModule.tmul f s (PullbackModule.tmul φ a x)) =
        PullbackModule.tmul ψ (s * f a) (e (PullbackModule.tmul f 1 x)) := by
  simp only [boundedFrobeniusBaseChangeEquiv_def, LinearEquiv.trans_apply,
    PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
    PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul]

/-- Extend the lattice and both integral maps along a Frobenius-commuting ring map. -/
private def boundedBaseChange (f : D →+* E) (comm : f.comp φ = ψ.comp f)
    (ht : f t = t') (Y : BoundedLocalComparison φ t r N) : BoundedLocalComparison ψ t' r N := by
  let P : Vect.{u,u} E r := (Vect.pullback f r).obj Y.lattice
  let e := boundedFrobeniusBaseChangeEquiv comm
    (LinearEquiv.refl E (PullbackModule f Y.lattice.carrier))
  let A : PullbackModule ψ (PullbackModule f Y.lattice.carrier) →ₗ[E]
      PullbackModule f Y.lattice.carrier :=
    (PullbackModule.map f Y.forward).comp e.symm.toLinearMap
  let B : PullbackModule f Y.lattice.carrier →ₗ[E]
      PullbackModule ψ (PullbackModule f Y.lattice.carrier) :=
    e.toLinearMap.comp (PullbackModule.map f Y.backward)
  have hA (x : PullbackModule f Y.lattice.carrier) : A (B x) = t'^(2*N) • x := by
    change PullbackModule.map f Y.forward (e.symm (e (PullbackModule.map f Y.backward x))) =
      t'^(2*N) • x
    rw [LinearEquiv.symm_apply_apply,
      pullback_smul_product f Y.forward Y.backward _ Y.forward_backward, map_pow, ht]
  have hB (x : PullbackModule ψ (PullbackModule f Y.lattice.carrier)) : B (A x) = t'^(2*N) • x := by
    change e (PullbackModule.map f Y.backward (PullbackModule.map f Y.forward (e.symm x))) =
      t'^(2*N) • x
    rw [pullback_smul_product f Y.backward Y.forward _ Y.backward_forward,
      map_pow, ht, map_smul, LinearEquiv.apply_symm_apply]
  let hex := localized_integral_comparison (t := t') (N := N) A B hA hB
  exact {
    lattice := P
    comparison := Classical.choose hex
    forward := A
    backward := B
    forward_localized := (Classical.choose_spec hex).1
    backward_localized := (Classical.choose_spec hex).2
    forward_backward := hA
    backward_forward := hB }

private def boundedBaseChangeIso (f : D →+* E) (comm : f.comp φ = ψ.comp f)
    (ht : f t = t') (Y : BoundedLocalComparison φ t r N) :
    BoundedLocalReductionIso f comm Y (boundedBaseChange f comm ht Y) where
  toLinearEquiv := LinearEquiv.refl E _
  divisionFactor_eq := ht
  forward_comm := by
    apply LinearMap.ext
    intro x
    change PullbackModule.map f Y.forward x =
      PullbackModule.map f Y.forward
        ((boundedFrobeniusBaseChangeEquiv comm (LinearEquiv.refl E _)).symm
          (boundedFrobeniusBaseChangeEquiv comm (LinearEquiv.refl E _) x))
    rw [LinearEquiv.symm_apply_apply]
  backward_comm := by
    rfl

private def pullbackTrans {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (h : g.comp f = k) (M : Type u) [AddCommGroup M] [Module D M] :
    PullbackModule g (PullbackModule f M) ≃ₗ[T] PullbackModule k M :=
  (PullbackModule.compEquiv f g M).trans (PullbackModule.congr h M)

private theorem pullbackTrans_tmul {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (h : g.comp f = k) {M : Type u} [AddCommGroup M] [Module D M]
    (s : T) (a : E) (x : M) :
    pullbackTrans h M (PullbackModule.tmul g s (PullbackModule.tmul f a x)) =
      PullbackModule.tmul k (s * g a) x := by
  simp only [pullbackTrans, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul]

private theorem pullback_nested_ext {f : D →+* E} {g : E →+* T}
    {M P : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module T P]
    {A B : PullbackModule g (PullbackModule f M) →ₗ[T] P}
    (h : ∀ x, A (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 x)) =
      B (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 x))) : A = B := by
  let e := PullbackModule.compEquiv f g M
  have he : A.comp e.symm.toLinearMap = B.comp e.symm.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      PullbackModule.compEquiv_symm_tmul] using h x
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := e.symm.surjective z
  exact LinearMap.congr_fun he x

private theorem pullbackTrans_natural {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (h : g.comp f = k) {M P : Type u} [AddCommGroup M] [Module D M]
    [AddCommGroup P] [Module D P] (A : M →ₗ[D] P)
    (z : PullbackModule g (PullbackModule f M)) :
    pullbackTrans h P (PullbackModule.map g (PullbackModule.map f A) z) =
      PullbackModule.map k A (pullbackTrans h M z) := by
  have he : (pullbackTrans h P).toLinearMap.comp (PullbackModule.map g (PullbackModule.map f A)) =
      (PullbackModule.map k A).comp (pullbackTrans h M).toLinearMap := by
    apply pullback_nested_ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      pullbackTrans_tmul, map_one, mul_one]
  exact LinearMap.congr_fun he z

/-- The Frobenius transport is compatible with the transitivity of scalar extension. -/
private theorem frobeniusBaseChange_coherence {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (hf : f.comp φ = ψ.comp f) (hg : g.comp ψ = θ.comp g) (hk : k.comp φ = θ.comp k)
    (h : g.comp f = k) {M : Type u} [AddCommGroup M] [Module D M]
    (z : PullbackModule g (PullbackModule f (PullbackModule φ M))) :
    boundedFrobeniusBaseChangeEquiv hg (pullbackTrans h M)
      (PullbackModule.map g (boundedFrobeniusBaseChangeEquiv hf
        (LinearEquiv.refl E (PullbackModule f M))).toLinearMap z) =
      boundedFrobeniusBaseChangeEquiv hk (LinearEquiv.refl T (PullbackModule k M))
        (pullbackTrans h (PullbackModule φ M) z) := by
  let Uf := boundedFrobeniusBaseChangeEquiv hf (LinearEquiv.refl E (PullbackModule f M))
  let Ug := boundedFrobeniusBaseChangeEquiv hg (pullbackTrans h M)
  let Uk := boundedFrobeniusBaseChangeEquiv hk (LinearEquiv.refl T (PullbackModule k M))
  have he : Ug.toLinearMap.comp (PullbackModule.map g Uf.toLinearMap) =
      Uk.toLinearMap.comp (pullbackTrans h (PullbackModule φ M)).toLinearMap := by
    apply pullback_nested_ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      pullbackTrans_tmul, map_one, mul_one]
    induction x using PullbackModule.inductionOn with
    | tmul a y =>
      simp only [Uf, Ug, Uk, frobeniusBaseChange_tmul, LinearEquiv.refl_apply,
        one_mul, pullbackTrans_tmul, map_one, mul_one, ← RingHom.comp_apply, h]
    | add x y hx hy =>
      simp only [PullbackModule.tmul_add, map_add, hx, hy]
  exact LinearMap.congr_fun he z

/-- Transitivity of scalar extension intertwines both transported integral maps. -/
private theorem baseChange_trans_maps {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (hf : f.comp φ = ψ.comp f) (hg : g.comp ψ = θ.comp g) (hk : k.comp φ = θ.comp k)
    (h : g.comp f = k) {M : Type u} [AddCommGroup M] [Module D M]
    (A : PullbackModule φ M →ₗ[D] M) (B : M →ₗ[D] PullbackModule φ M) :
    let Uf := boundedFrobeniusBaseChangeEquiv hf (LinearEquiv.refl E (PullbackModule f M))
    let Ug := boundedFrobeniusBaseChangeEquiv hg (pullbackTrans h M)
    let Uk := boundedFrobeniusBaseChangeEquiv hk (LinearEquiv.refl T (PullbackModule k M))
    let e := pullbackTrans h M
    e.toLinearMap.comp (PullbackModule.map g ((PullbackModule.map f A).comp Uf.symm.toLinearMap)) =
      ((PullbackModule.map k A).comp Uk.symm.toLinearMap).comp Ug.toLinearMap ∧
    Ug.toLinearMap.comp (PullbackModule.map g (Uf.toLinearMap.comp (PullbackModule.map f B))) =
      (Uk.toLinearMap.comp (PullbackModule.map k B)).comp e.toLinearMap := by
  dsimp only
  let Uf := boundedFrobeniusBaseChangeEquiv hf (LinearEquiv.refl E (PullbackModule f M))
  let Ug := boundedFrobeniusBaseChangeEquiv hg (pullbackTrans h M)
  let Uk := boundedFrobeniusBaseChangeEquiv hk (LinearEquiv.refl T (PullbackModule k M))
  let e := pullbackTrans h M
  constructor
  · change e.toLinearMap.comp
        (PullbackModule.map g ((PullbackModule.map f A).comp Uf.symm.toLinearMap)) =
      ((PullbackModule.map k A).comp Uk.symm.toLinearMap).comp Ug.toLinearMap
    rw [PullbackModule.map_comp]
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (PullbackModule.mapEquiv g Uf).surjective x
    have hcancel : (PullbackModule.map g Uf.symm.toLinearMap).comp
        (PullbackModule.map g Uf.toLinearMap) = LinearMap.id := by
      rw [← PullbackModule.map_comp, LinearEquiv.symm_comp, PullbackModule.map_id]
    have hcz : PullbackModule.map g Uf.symm.toLinearMap
        (PullbackModule.map g Uf.toLinearMap z) = z := LinearMap.congr_fun hcancel z
    change e (PullbackModule.map g (PullbackModule.map f A)
        (PullbackModule.map g Uf.symm.toLinearMap (PullbackModule.mapEquiv g Uf z))) =
      PullbackModule.map k A (Uk.symm (Ug (PullbackModule.mapEquiv g Uf z)))
    have hmap : PullbackModule.mapEquiv g Uf z = PullbackModule.map g Uf.toLinearMap z :=
      LinearMap.congr_fun (PullbackModule.mapEquiv_toLinearMap g Uf) z
    rw [hmap, hcz, frobeniusBaseChange_coherence hf hg hk h z,
      LinearEquiv.symm_apply_apply, pullbackTrans_natural h A z]
  · change Ug.toLinearMap.comp
        (PullbackModule.map g (Uf.toLinearMap.comp (PullbackModule.map f B))) =
      (Uk.toLinearMap.comp (PullbackModule.map k B)).comp e.toLinearMap
    rw [PullbackModule.map_comp]
    apply LinearMap.ext
    intro x
    change Ug (PullbackModule.map g Uf.toLinearMap
        (PullbackModule.map g (PullbackModule.map f B) x)) =
      Uk (PullbackModule.map k B (e x))
    rw [frobeniusBaseChange_coherence hf hg hk h, pullbackTrans_natural h B x]

private def boundedBaseChangeTransition {f : D →+* E} {g : E →+* T} {k : D →+* T}
    (hf : f.comp φ = ψ.comp f) (hg : g.comp ψ = θ.comp g) (hk : k.comp φ = θ.comp k)
    (h : g.comp f = k) (htf : f t = t') (htg : g t' = t'') (htk : k t = t'')
    (Y : BoundedLocalComparison φ t r N) :
    BoundedLocalReductionIso g hg (boundedBaseChange f hf htf Y)
      (boundedBaseChange k hk htk Y) where
  toLinearEquiv := pullbackTrans h Y.lattice.carrier
  divisionFactor_eq := htg
  forward_comm := (baseChange_trans_maps hf hg hk h Y.forward Y.backward).1
  backward_comm := (baseChange_trans_maps hf hg hk h Y.forward Y.backward).2

end IntegralReduction

/-! ### Coefficient reductions of the completed disc

At power `k`, the two copies of the uniformizer in the tensor product agree.
On the integer side, truncation therefore kills the parameter ideal to power `k`.
On the parameter side, reduction makes all integer truncations from `k` on
isomorphic. This identifies the reductions with the original tower, shifted
by one to start at the first positive power. -/

section CoefficientTowers
open scoped TensorProduct

/-- Tensoring the truncations of the integer ring gives the powers of the same
uniformizer ideal after scalar extension. -/
private theorem tensor_truncations {A V S : Type u} [CommRing A] [CommRing V] [CommRing S]
    [Algebra A V] [Algebra A S] (a : A) (I : Ideal V) (hi : I = Ideal.span {algebraMap A V a})
    {Q : ℕ → Type u} [∀ n, CommRing (Q n)] [∀ n, Algebra A (Q n)]
    (e : ∀ n, (V ⧸ I ^ n) ≃ₐ[A] Q n)
    {τ : ∀ n, Q (n+1) ⊗[A] S →+* Q n ⊗[A] S}
    (hτ : ∀ n (v : V) (x : S), τ n (e (n+1) (Ideal.Quotient.mk _ v) ⊗ₜ[A] x) =
      e n (Ideal.Quotient.mk _ v) ⊗ₜ[A] x) :
    ∃ p : ∀ n, V ⊗[A] S →+* Q n ⊗[A] S, (∀ n, Function.Surjective (p n)) ∧
      (∀ n x, τ n (p (n+1) x) = p n x) ∧
      ∀ n, RingHom.ker (p n) = Ideal.span {algebraMap A (V ⊗[A] S) a} ^ n := by
  let i := algebraMap V (V ⊗[A] S)
  let b (n : ℕ) := (Algebra.TensorProduct.quotientTensorEquiv (R := A) A S V (I^n)).symm.trans
    (Algebra.TensorProduct.congr (e n) (AlgEquiv.refl : S ≃ₐ[A] S))
  let p (n : ℕ) := (b n).toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _)
  refine ⟨p, fun n => (b n).surjective.comp Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · intro n z
    induction z using TensorProduct.inductionOn with
    | tmul v x => exact hτ n v x
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  · intro n
    change RingHom.ker ((b n).toRingEquiv.toRingHom.comp (Ideal.Quotient.mk ((I ^ n).map i))) = _
    rw [RingHom.ker_comp_of_injective _ (show Function.Injective (b n).toRingEquiv.toRingHom
      from (b n).injective), Ideal.mk_ker, Ideal.map_pow, hi, Ideal.map_span, Set.image_singleton]
    rfl

private theorem tensor_reduce_injective {A V S : Type u} [CommRing A] [CommRing V] [CommRing S]
    [Algebra A V] [Algebra A S] (a : A) (n : ℕ) (hz : algebraMap A V a ^ n = 0)
    (J : Ideal S) (hj : J = Ideal.span {algebraMap A S a}) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id A V) (Ideal.Quotient.mkₐ A (J^n))) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := A) A S V (J^n)
  let i := Algebra.TensorProduct.includeRight (R := A) (A := V) (B := S)
  have ht : Ideal.map i (J^n) = ⊥ := by
    rw [hj, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, i.commutes]
    have h : algebraMap A (V ⊗[A] S) a ^ n = 0 := by
      rw [IsScalarTower.algebraMap_apply A V (V ⊗[A] S), ← map_pow, hz, map_zero]
    rw [h, Ideal.span_singleton_zero]
  have he (x : V ⊗[A] S) :
      e (Algebra.TensorProduct.map (AlgHom.id A V) (Ideal.Quotient.mkₐ A (J^n)) x) =
        Ideal.Quotient.mk (Ideal.map i (J^n)) x := by
    induction x using TensorProduct.inductionOn with
    | tmul v s => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  intro x y hxy
  have h := (he x).symm.trans ((congrArg e hxy).trans (he y))
  rw [Ideal.Quotient.eq, ht, Ideal.mem_bot, sub_eq_zero] at h
  exact h

variable {A : ℕ → Type u} [∀ n, CommRing (A n)]
variable {τ : ∀ n, A (n+1) →+* A n} {L : Type u} [CommRing L] {π : ∀ n, L →+* A n}

private theorem projection_injective (l : TauCeti.IsRingTowerLimit τ π)
    (k : ℕ) (h : ∀ n, k ≤ n → Function.Injective (τ n)) : Function.Injective (π k) := by
  intro x y hxy
  refine l.ext fun n => ?_
  rcases le_total k n with hn|hn
  · induction n, hn using Nat.le_induction with
    | base => exact hxy
    | succ n hn ih => exact h n hn (by rw [l.τ_π, l.τ_π, ih])
  · induction hn using Nat.decreasingInduction with
    | self => exact hxy
    | of_succ n _ ih => rw [← l.τ_π, ← l.τ_π n y, ih]

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w)
include s

private theorem coeff_presentations (S : Type u) [CommRing S] [Algebra (𝓞 F) S] :
    let V := w.adicCompletionIntegers H
    let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
    ∃ p : ∀ n, V ⊗[𝓞 F] S →+* LocalCoeffQuot H w n ⊗[𝓞 F] S,
      (∀ n, Function.Surjective (p n)) ∧
      (∀ n x, localCoeffTowerStep F H w S n (p (n+1) x) = p n x) ∧
      ∀ n, RingHom.ker (p n) =
        Ideal.span {algebraMap (𝓞 F) (V ⊗[𝓞 F] S) (canonicalGlobalUniformizer v)} ^ n := by
  let V := w.adicCompletionIntegers H
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  have hi : IsLocalRing.maximalIdeal V =
      Ideal.span {algebraMap (𝓞 F) V (canonicalGlobalUniformizer v)} := by
    rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v),
      canonicalLocalUniformizer_eq, s.intMap_extends]
    rfl
  exact tensor_truncations (S := S) (Q := LocalCoeffQuot H w) _ _ hi
    (fun _ => AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl))
    (τ := localCoeffTowerStep F H w S) (fun _ _ _ => rfl)

/-- Over a parameter ring killed by the k-th power, the tensor tower is constant
from stage k onward. -/
private theorem coeff_projection_inj (S : Type u) [CommRing S] [Algebra (𝓞 F) S]
    (k : ℕ) (hz : algebraMap (𝓞 F) S (canonicalGlobalUniformizer v) ^ k = 0) :
    Function.Injective (LocalCoeffRing.π F H w S k) := by
  let V := w.adicCompletionIntegers H
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  obtain ⟨p, hp, hc, hk⟩ := coeff_presentations s S
  refine projection_injective (LocalCoeffRing.isRingTowerLimit F H w S) k fun n hn => ?_
  have hin : Function.Injective (p n) := by
    rw [RingHom.injective_iff_ker_eq_bot, hk, Ideal.span_singleton_pow]
    have h := congrArg (Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := V) (B := S)) hz
    rw [map_pow, AlgHom.commutes, map_zero] at h
    rw [pow_eq_zero_of_le hn h, Ideal.span_singleton_zero]
  intro x y hxy
  obtain ⟨x, rfl⟩ := hp (n+1) x
  obtain ⟨y, rfl⟩ := hp (n+1) y
  rw [hc, hc] at hxy
  rw [hin hxy]

variable (R : Type u) [CommRing R] [Algebra (𝓞 F) R] (J : Ideal R)

/-- The reduction at power k has exactly the same fibres as the k-th projection
of the completed tensor product. -/
private theorem coeff_reduction
    (hj : J = Ideal.span {algebraMap (𝓞 F) R (canonicalGlobalUniformizer v)})
    (k : ℕ) :
    let f := LocalCoeffRing.baseChange F H w (Ideal.Quotient.mkₐ (𝓞 F) (J^k))
    Function.Surjective f ∧ ∀ x y, f x = f y ↔
      LocalCoeffRing.π F H w R k x = LocalCoeffRing.π F H w R k y := by
  let a := canonicalGlobalUniformizer v
  let q := Ideal.Quotient.mkₐ (𝓞 F) (J^k)
  have hz : algebraMap (𝓞 F) (R ⧸ J^k) a ^ k = 0 := by
    rw [← q.commutes, ← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.pow_mem_pow (show algebraMap (𝓞 F) R a ∈ J by rw [hj]; exact Ideal.subset_span rfl) k
  have hin := coeff_projection_inj s _ k hz
  have hv : algebraMap (𝓞 F) (LocalCoeffQuot H w k) a ^ k = 0 := by
    change (algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w k)
      (algebraMap (𝓞 H) _ (algebraMap (𝓞 F) (𝓞 H) a))) ^ k = 0
    rw [← map_pow, ← s.intMap_extends]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [LocalCoeffQuot.ideal_eq_uniformizer_pow s _ (canonicalLocalUniformizer_irreducible v)]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) k
  constructor
  · intro y
    obtain ⟨z, hz'⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id (𝓞 F)
      (LocalCoeffQuot H w k)) q (fun x => ⟨x, rfl⟩) Ideal.Quotient.mk_surjective
        (LocalCoeffRing.π F H w _ k y)
    obtain ⟨p, hp, hc, _⟩ := coeff_presentations s R
    obtain ⟨x, rfl⟩ := hp k z
    let l := LocalCoeffRing.isRingTowerLimit F H w R
    refine ⟨l.lift (fun n => p n x) (fun n => hc n x), hin ?_⟩
    rw [LocalCoeffRing.π_baseChange, l.π_lift]
    exact hz'
  · intro x y
    rw [← hin.eq_iff, LocalCoeffRing.π_baseChange, LocalCoeffRing.π_baseChange]
    exact (tensor_reduce_injective a k hv J hj).eq_iff

end CoefficientTowers

section TransferTower

/-- A limit with surjective projections and square-zero successive kernels. -/
private structure SquareZeroTower {D : Type u} [CommRing D] {A : ℕ → Type u}
    [∀ n, CommRing (A n)] (τ : ∀ n, A (n+1) →+* A n) (π : ∀ n, D →+* A n) : Prop
    extends TauCeti.IsRingTowerLimit τ π where
  surj : ∀ n, Function.Surjective (π n)
  sq : ∀ n x y, τ n x = 0 → τ n y = 0 → x * y = 0

variable {D : Type u} [CommRing D] {A B : ℕ → Type u}
  [∀ n, CommRing (A n)] [∀ n, CommRing (B n)]
  {τ : ∀ n, A (n+1) →+* A n} {π : ∀ n, D →+* A n}

/-- Replace each stage by an isomorphic quotient, omitting the initial stage. -/
private theorem transfer_tower {σ : ∀ n, B (n+1) →+* B n} {f : ∀ n, D →+* B n}
    (l : TauCeti.IsRingTowerLimit τ π) (hc : ∀ n, (σ n).comp (f (n+1)) = f n)
    (hf : ∀ n, Function.Surjective (f n) ∧ ∀ x y, f n x = f n y ↔ π (n+1) x = π (n+1) y)
    {T : Type u} [CommRing T] (I : Ideal T) (p : ∀ n, T →+* A n)
    (hp : ∀ n, Function.Surjective (p n)) (hτ : ∀ n x, τ n (p (n+1) x) = p n x)
    (hk : ∀ n, RingHom.ker (p n) = I^n) : SquareZeroTower σ f := by
  have c (n : ℕ) (x : D) : σ n (f (n+1) x) = f n x := RingHom.congr_fun (hc n) x
  have hz (n : ℕ) (x : D) : f n x = 0 ↔ π (n+1) x = 0 := by
    simpa only [map_zero] using (hf n).2 x 0
  refine ⟨⟨hc, ?_⟩, fun n => (hf n).1, ?_⟩
  · intro b hb
    choose x hx using fun n => (hf n).1 (b n)
    let a : ∀ n, A n := fun n => π n (x (n-1))
    have ha (n : ℕ) : τ n (a (n+1)) = a n := by
      simp only [a, Nat.add_sub_cancel, l.τ_π]
      cases n with
      | zero => rfl
      | succ n => exact ((hf n).2 _ _).mp (by rw [← c n, hx, hb, Nat.add_sub_cancel, hx])
    obtain ⟨y, hy, hu⟩ := l.existsUnique a ha
    have lift (z : D) (h : ∀ n, f n z = b n) (n : ℕ) : π (n+1) z = a (n+1) :=
      ((hf n).2 _ _).mp (by rw [h, Nat.add_sub_cancel, hx])
    refine ⟨y, fun n => (((hf n).2 _ _).mpr (hy (n+1))).trans (hx n), fun z h => hu z ?_⟩
    rintro (_|n)
    · rw [← l.τ_π, lift z h, ha]
    · exact lift z h n
  · intro n x y hx hy
    obtain ⟨x, rfl⟩ := (hf (n+1)).1 x
    obtain ⟨y, rfl⟩ := (hf (n+1)).1 y
    rw [c, hz] at hx hy
    rw [← map_mul, hz, map_mul]
    obtain ⟨a, ha⟩ := hp (n+2) (π (n+2) x)
    obtain ⟨b, hb⟩ := hp (n+2) (π (n+2) y)
    have ha' : a ∈ I^(n+1) := by
      rw [← hk, RingHom.mem_ker, ← hτ, ha, l.τ_π, hx]
    have hb' : b ∈ I^(n+1) := by
      rw [← hk, RingHom.mem_ker, ← hτ, hb, l.τ_π, hy]
    rw [← ha, ← hb, ← map_mul, ← RingHom.mem_ker, hk, pow_succ]
    exact Ideal.mul_mem_mul ha' (Ideal.pow_le_self (Nat.succ_ne_zero n) hb')

private theorem powerSeries_tower (h : SquareZeroTower τ π) :
    SquareZeroTower (A := fun n => PowerSeries (A n)) (fun n => PowerSeries.map (τ n))
      (fun n => PowerSeries.map (π n)) := by
  refine ⟨⟨fun n => by rw [← PowerSeries.map_comp, h.comp_eq], ?_⟩,
    fun n => PowerSeries.map_surjective _ (h.surj n), ?_⟩
  · intro x hx
    have hc (i n : ℕ) :
        τ n (PowerSeries.coeff i (x (n+1))) = PowerSeries.coeff i (x n) := by
      rw [← PowerSeries.coeff_map, hx]
    choose y hy hu using fun i => h.existsUnique (fun n => PowerSeries.coeff i (x n)) (hc i)
    refine ⟨PowerSeries.mk y, fun n => PowerSeries.ext fun i => ?_,
      fun z hz => PowerSeries.ext fun i => ?_⟩
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hy]
    · rw [PowerSeries.coeff_mk]
      exact hu i _ (fun n => by rw [← PowerSeries.coeff_map, hz])
  · intro n x y hx hy
    apply PowerSeries.ext
    intro i
    rw [PowerSeries.coeff_mul, map_zero]
    exact Finset.sum_eq_zero fun j _ => h.sq n _ _
      (by rw [← PowerSeries.coeff_map, hx, map_zero])
      (by rw [← PowerSeries.coeff_map, hy, map_zero])

end TransferTower

/-! ### Finite projectives over the limit

Use the idempotent argument of Complete Proposition IV.2.2.2.2, p. 414.
Lift a retraction and its section together so that their composite on the
ambient finite free module is a compatible family of idempotents. -/

section ProjectiveReduction
open PullbackModule
variable {D E M P : Type u} [CommRing D] [CommRing E]
    [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    {f : D →+* E}

/-- Evaluate an identification of a scalar extension on the original module. -/
private def reduceBy (e : PullbackModule f M ≃ₗ[E] P) : M →ₛₗ[f] P :=
  { toFun := fun x => e (tmul f 1 x)
    map_add' := fun x y => by rw [tmul_add, map_add]
    map_smul' := fun a x => by rw [tmul_smul, one_mul, ← map_smul, smul_tmul, mul_one] }

private theorem reduceBy_apply (e : PullbackModule f M ≃ₗ[E] P) (x : M) :
    reduceBy e x = e (tmul f 1 x) := rfl

private theorem reduceBy_pi (f : D →+* E) (k : ℕ) (x : Fin k → D) (j : Fin k) :
    reduceBy (piEquiv f k) x j = f (x j) := by
  simp only [reduceBy_apply, piEquiv_tmul, one_mul]

private theorem onto_tmul (hf : Function.Surjective f) :
    Function.Surjective (fun x : M => tmul f 1 x) := by
  intro y
  induction y using PullbackModule.inductionOn with
  | tmul a x =>
    obtain ⟨a, rfl⟩ := hf a
    exact ⟨a • x, by simp only [tmul_smul, one_mul]⟩
  | add y z hy hz =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨x + w, tmul_add _ _ _ _⟩

private theorem onto_reduceBy (hf : Function.Surjective f)
    (e : PullbackModule f M ≃ₗ[E] P) : Function.Surjective (reduceBy e) :=
  e.surjective.comp (onto_tmul hf)

private theorem reduceBy_eq {N Q : Type u} [AddCommGroup N] [Module D N]
    [AddCommGroup Q] [Module E Q] (e : PullbackModule f M ≃ₗ[E] P)
    (e' : PullbackModule f N ≃ₗ[E] Q) (a : M →ₗ[D] N) {x y : M}
    (h : reduceBy e x = reduceBy e y) : reduceBy e' (a x) = reduceBy e' (a y) := by
  rw [reduceBy_apply, reduceBy_apply, ← map_tmul, ← map_tmul, e.injective h]

private theorem lift_semi {N : Type u} [AddCommGroup N] [Module D N]
    [Module.Projective D N] (d : M →ₛₗ[f] P) (hd : Function.Surjective d)
    (a : N →ₛₗ[f] P) : ∃ b : N →ₗ[D] M, ∀ x, d (b x) = a x := by
  let := Module.compHom P f
  let d' : M →ₗ[D] P := { toFun := d, map_add' := d.map_add, map_smul' := d.map_smulₛₗ }
  let a' : N →ₗ[D] P := { toFun := a, map_add' := a.map_add, map_smul' := a.map_smulₛₗ }
  obtain ⟨b, hb⟩ := Module.projective_lifting_property d' a' hd
  exact ⟨b, fun x => LinearMap.congr_fun hb x⟩

/-- An endomorphism vanishing on reduction has square zero over a square-zero step. -/
private theorem error_square [Module.Finite D M] [Module.Projective D M]
    (hs : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (e : PullbackModule f M ≃ₗ[E] P) (b : M →ₗ[D] M)
    (hb : ∀ x, reduceBy e (b x) = 0) (x : M) : b (b x) = 0 := by
  obtain ⟨k, p, i, _, hi, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective D M
  have hz (y : M) (j : Fin k) : f (i (b y) j) = 0 := by
    have h := reduceBy_eq e (piEquiv f k) i ((hb y).trans (map_zero _).symm)
    rw [map_zero, map_zero] at h
    rw [← reduceBy_pi, h]
    rfl
  apply hi
  rw [map_zero]
  have h : p (i (b x)) = b x := LinearMap.congr_fun hpi _
  calc
    i (b (b x)) = i (b (p (i (b x)))) := by rw [h]
    _ = 0 := by
      rw [← (Pi.basisFun D (Fin k)).sum_repr (i (b x)), map_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, map_smul, map_smul, Pi.basisFun_repr]
      exact funext fun l => hs _ _ (hz x j) (hz _ l)

/-- Lift both halves of a splitting. Correct the section by the first-order
inverse of the resulting endomorphism. -/
private theorem lift_splitting [Module.Finite D M] [Module.Projective D M]
    (hf : Function.Surjective f) (hs : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (e : PullbackModule f M ≃ₗ[E] P) {k : ℕ}
    (p : (Fin k → E) →ₗ[E] P) (i : P →ₗ[E] (Fin k → E)) (h : ∀ x, p (i x) = x) :
    ∃ (q : (Fin k → D) →ₗ[D] M) (j : M →ₗ[D] (Fin k → D)), (∀ x, q (j x) = x) ∧
      (∀ x, reduceBy e (q x) = p (reduceBy (piEquiv f k) x)) ∧
      ∀ x, reduceBy (piEquiv f k) (j x) = i (reduceBy e x) := by
  let d := reduceBy e
  let g := reduceBy (piEquiv f k)
  obtain ⟨q, hq⟩ := lift_semi d (onto_reduceBy hf _) (p.comp g)
  obtain ⟨j, hj⟩ := lift_semi g (onto_reduceBy hf _) (i.comp d)
  let b : M →ₗ[D] M := LinearMap.id - q.comp j
  have hb (x : M) : d (b x) = 0 := by
    change d (x - q (j x)) = 0
    rw [map_sub, hq, LinearMap.comp_apply, hj, LinearMap.comp_apply, h, sub_self]
  refine ⟨q, j.comp (LinearMap.id + b), ?_, hq, ?_⟩
  · intro x
    have h' (y : M) : q (j y) = y - b y := (sub_sub_cancel _ _).symm
    change q (j (x + b x)) = x
    rw [h', map_add, error_square hs e b hb, add_zero, add_sub_cancel_right]
  · intro x
    change g (j (x + b x)) = i (d x)
    rw [hj, LinearMap.comp_apply, map_add, hb, add_zero]

end ProjectiveReduction

section ProjectiveLimit
open PullbackModule
variable {D : Type u} [CommRing D] {A : ℕ → Type u} [∀ n, CommRing (A n)]
    {τ : ∀ n, A (n+1) →+* A n} {π : ∀ n, D →+* A n}
    {M : Type u} [AddCommGroup M] [Module D M] [Module.Finite D M] [Module.Projective D M]
    {P : ℕ → Type u} [∀ n, AddCommGroup (P n)] [∀ n, Module (A n) (P n)]

private theorem step_surj (h : SquareZeroTower τ π) (n : ℕ) : Function.Surjective (τ n) := by
  intro x
  obtain ⟨y, rfl⟩ := h.surj n x
  exact ⟨_, h.τ_π n y⟩

/-- Coordinates in a finite free summand detect equality after all reductions. -/
private theorem reduce_ext (h : SquareZeroTower τ π)
    (e : ∀ n, PullbackModule (π n) M ≃ₗ[A n] P n) {x y : M} (hxy : ∀ n, reduceBy (e n) x = reduceBy (e n) y) :
    x = y := by
  obtain ⟨k, _, i, _, hi, _⟩ := Module.Finite.exists_comp_eq_id_of_projective D M
  refine hi (funext fun j => h.ext fun n => ?_)
  simpa only [reduceBy_pi] using congrFun (reduceBy_eq _ (piEquiv (π n) k) i (hxy n)) j

/-- A compatible vector lifts coordinatewise in a finite free ambient module.
The retraction then gives the required lift in the finite projective summand. -/
private theorem reduce_exists (h : SquareZeroTower τ π)
    (d : ∀ n, PullbackModule (τ n) (P (n+1)) ≃ₗ[A n] P n)
    (e : ∀ n, PullbackModule (π n) M ≃ₗ[A n] P n)
    (hc : ∀ n x, reduceBy (d n) (reduceBy (e (n+1)) x) = reduceBy (e n) x)
    (z : ∀ n, P n) (hz : ∀ n, reduceBy (d n) (z (n+1)) = z n) :
    ∃ x, ∀ n, reduceBy (e n) x = z n := by
  obtain ⟨k, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective D M
  choose x hx using fun n => onto_reduceBy (h.surj n) (e n) (z n)
  let g (n : ℕ) := piEquiv (π n) k
  have compat (j : Fin k) (n : ℕ) :
      τ n (π (n+1) (i (x (n+1)) j)) = π n (i (x n) j) := by
    have he : reduceBy (e n) (x (n+1)) = reduceBy (e n) (x n) := by
      rw [← hc, hx, hz, hx]
    rw [h.τ_π]
    simpa only [g, reduceBy_pi] using congrFun (reduceBy_eq _ (g n) i he) j
  let y (j : Fin k) := h.lift (fun n => π n (i (x n) j)) (compat j)
  refine ⟨p y, fun n => ?_⟩
  have hy : reduceBy (g n) y = reduceBy (g n) (i (x n)) := by
    funext j
    rw [reduceBy_pi, reduceBy_pi]
    exact h.π_lift _ _ _
  rw [reduceBy_eq _ (e n) p hy, show p (i (x n)) = x n from LinearMap.congr_fun hpi _, hx]

private theorem lift_linear (h : SquareZeroTower τ π)
    (d : ∀ n, PullbackModule (τ n) (P (n+1)) ≃ₗ[A n] P n)
    (e : ∀ n, PullbackModule (π n) M ≃ₗ[A n] P n) {L : Type u} [AddCommGroup L] [Module D L]
    (hc : ∀ n x, reduceBy (d n) (reduceBy (e (n+1)) x) = reduceBy (e n) x)
    (a : ∀ n, L →ₛₗ[π n] P n) (ha : ∀ n x, reduceBy (d n) (a (n+1) x) = a n x) :
    ∃ b : L →ₗ[D] M, ∀ n x, reduceBy (e n) (b x) = a n x := by
  choose b hb using fun x => reduce_exists h d e hc (fun n => a n x) (fun n => ha n x)
  refine ⟨{ toFun := b
            map_add' := fun x y => reduce_ext h e fun n => ?_
            map_smul' := fun c x => reduce_ext h e fun n => ?_ }, fun n x => hb x n⟩
  · rw [hb, map_add, map_add, hb, hb]
  · rw [hb, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hb, RingHom.id_apply]

/-- Starting with a splitting at stage zero fixes one ambient free rank for the tower. -/
private theorem tower_splittings (h : SquareZeroTower τ π)
    (d : ∀ n, PullbackModule (τ n) (P (n+1)) ≃ₗ[A n] P n) [∀ n, Module.Finite (A n) (P n)]
    [∀ n, Module.Projective (A n) (P n)] :
    ∃ (k : ℕ) (p : ∀ n, (Fin k → A n) →ₗ[A n] P n) (i : ∀ n, P n →ₗ[A n] (Fin k → A n)),
      (∀ n x, p n (i n x) = x) ∧
      (∀ n x, reduceBy (d n) (p (n+1) x) = p n (reduceBy (piEquiv (τ n) k) x)) ∧
      ∀ n x, reduceBy (piEquiv (τ n) k) (i (n+1) x) = i n (reduceBy (d n) x) := by
  obtain ⟨k, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective (A 0) (P 0)
  let T (n : ℕ) := {a : ((Fin k → A n) →ₗ[A n] P n) × (P n →ₗ[A n] (Fin k → A n)) //
    ∀ x, a.1 (a.2 x) = x}
  have step (n : ℕ) (a : T n) : ∃ b : T (n+1),
      (∀ x, reduceBy (d n) (b.val.1 x) = a.val.1 (reduceBy (piEquiv (τ n) k) x)) ∧
      ∀ x, reduceBy (piEquiv (τ n) k) (b.val.2 x) = a.val.2 (reduceBy (d n) x) := by
    obtain ⟨q, j, hqj, hq, hj⟩ := lift_splitting (step_surj h n) (h.sq n) (d n)
      a.val.1 a.val.2 a.property
    exact ⟨⟨(q, j), hqj⟩, hq, hj⟩
  let s : ∀ n, T n := Nat.rec ⟨(p, i), fun x => LinearMap.congr_fun hpi x⟩
    (fun n a => (step n a).choose)
  exact ⟨k, fun n => (s n).val.1, fun n => (s n).val.2, fun n => (s n).property,
    fun n => (step n (s n)).choose_spec.1, fun n => (step n (s n)).choose_spec.2⟩

/-- Lift the finite free idempotents coordinatewise. -/
private theorem tower_idempotent (h : SquareZeroTower τ π)
    (d : ∀ n, PullbackModule (τ n) (P (n+1)) ≃ₗ[A n] P n) {k : ℕ}
    (p : ∀ n, (Fin k → A n) →ₗ[A n] P n)
    (i : ∀ n, P n →ₗ[A n] (Fin k → A n)) (hpi : ∀ n x, p n (i n x) = x)
    (hp : ∀ n x, reduceBy (d n) (p (n+1) x) = p n (reduceBy (piEquiv (τ n) k) x))
    (hi : ∀ n x, reduceBy (piEquiv (τ n) k) (i (n+1) x) = i n (reduceBy (d n) x)) :
    ∃ b : (Fin k → D) →ₗ[D] (Fin k → D), (∀ x, b (b x) = b x) ∧
      ∀ n x, reduceBy (piEquiv (π n) k) (b x) = i n (p n (reduceBy (piEquiv (π n) k) x)) := by
  let g (n : ℕ) := piEquiv (π n) k
  let t (n : ℕ) := piEquiv (τ n) k
  have hc (n : ℕ) (x : Fin k → D) : reduceBy (t n) (reduceBy (g (n+1)) x) =
      reduceBy (g n) x := by
    funext j
    rw [reduceBy_pi, reduceBy_pi, reduceBy_pi, h.τ_π]
  obtain ⟨b, hb⟩ := lift_linear h t g hc
    (fun n => (i n).comp ((p n).comp (reduceBy (g n)))) (by
      intro n x
      simp only [LinearMap.comp_apply, hi, hp, hc, t])
  refine ⟨b, fun x => reduce_ext h g fun n => ?_, hb⟩
  rw [hb, LinearMap.comp_apply, LinearMap.comp_apply, hb, LinearMap.comp_apply, hpi]

/-- The image of an idempotent reduces to the prescribed summand. -/
private theorem summand_equiv {E Q : Type u} [CommRing E] [AddCommGroup Q] [Module E Q]
    {f : D →+* E} (hf : Function.Surjective f) {k : ℕ}
    (b : (Fin k → D) →ₗ[D] (Fin k → D)) (hb : ∀ x, b (b x) = b x)
    (p : (Fin k → E) →ₗ[E] Q) (i : Q →ₗ[E] (Fin k → E)) (hpi : ∀ x, p (i x) = x)
    (hr : ∀ x, reduceBy (piEquiv f k) (b x) = i (p (reduceBy (piEquiv f k) x))) :
    ∃ e : PullbackModule f b.range ≃ₗ[E] Q, ∀ x : b.range,
      reduceBy e x = p (reduceBy (piEquiv f k) x.val) := by
  let u := piEquiv f k
  let a := p.comp (u.toLinearMap.comp (PullbackModule.map f b.range.subtype))
  have ha (x : b.range) : a (tmul f 1 x) = p (reduceBy u x.val) := by
    simp only [a, LinearMap.comp_apply, map_tmul, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      reduceBy_apply]
  have hin : Function.Injective a := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := onto_tmul hf x
    obtain ⟨y, rfl⟩ := onto_tmul hf y
    rw [ha, ha] at hxy
    have fixed (z : b.range) : b z.val = z.val := by
      obtain ⟨v, hv⟩ := z.property
      rw [← hv, hb]
    have he (z : b.range) : reduceBy u z.val = i (p (reduceBy u z.val)) :=
      (congrArg (reduceBy u) (fixed z)).symm.trans (hr _)
    have hu := (he x).trans ((congrArg i hxy).trans (he y).symm)
    have ht := congrArg (PullbackModule.map f b.rangeRestrict) (u.injective hu)
    have fix (z : b.range) : b.rangeRestrict z.val = z := Subtype.ext (fixed z)
    rwa [map_tmul, map_tmul, fix, fix] at ht
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨x, hx⟩ := onto_reduceBy hf u (i y)
    refine ⟨tmul f 1 (b.rangeRestrict x), ?_⟩
    rw [ha]
    change p (reduceBy u (b x)) = y
    rw [hr, hpi, hx, hpi]
  exact ⟨LinearEquiv.ofBijective a ⟨hin, hs⟩, ha⟩

/-- Every maximal ideal comes from stage zero, and finite projective rank is
constant under specialization. -/
private theorem tower_rank (h : SquareZeroTower τ π) {r : ℕ} (X : Vect.{u,u} (A 0) r)
    (a : PullbackModule (π 0) M ≃ₗ[A 0] X.carrier) (x : PrimeSpectrum D) :
    Module.rankAtStalk (R := D) M x = r := by
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
  have hk : RingHom.ker (π 0) ≤ m :=
    (h.ker_le_jacobson_of_isNilpotent_ker (step_surj h)
      (fun n y hy => ⟨2, by rw [pow_two, h.sq n y y hy hy]⟩) 0).trans
        (Ring.jacobson_le_of_isMaximal m)
  let y : PrimeSpectrum (A 0) := ⟨m.map (π 0), Ideal.map_isPrime_of_surjective (h.surj 0) hk⟩
  have hxy : x ≤ y.comap (π 0) := by
    change x.asIdeal ≤ (m.map (π 0)).comap (π 0)
    rw [Ideal.comap_map_of_surjective _ (h.surj 0)]
    exact hxm.trans le_sup_left
  let := (π 0).toAlgebra
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat M hxy]
  have he : Module.rankAtStalk (R := A 0) (PullbackModule (π 0) M) y =
      Module.rankAtStalk (R := D) M (y.comap (π 0)) :=
    Module.rankAtStalk_baseChange (R := D) (M := M) (S := A 0) y
  rw [← he, Module.rankAtStalk_eq_of_equiv a, X.rank_eq]

/-- Take the image of a single idempotent lifting the tower of splittings. -/
private theorem tower_lattice (h : SquareZeroTower τ π) {r : ℕ} (X : ∀ n, Vect.{u,u} (A n) r)
    (t : ∀ n, PullbackModule (τ n) (X (n+1)).carrier ≃ₗ[A n] (X n).carrier) :
    ∃ (Y : Vect.{u,u} D r) (a : ∀ n, PullbackModule (π n) Y.carrier ≃ₗ[A n] (X n).carrier),
      ∀ n x, reduceBy (t n) (reduceBy (a (n+1)) x) = reduceBy (a n) x := by
  obtain ⟨k, p, i, hpi, hp, hi⟩ := tower_splittings (P := fun n => (X n).carrier) h t
  obtain ⟨b, hb, hr⟩ := tower_idempotent (P := fun n => (X n).carrier) h t p i hpi hp hi
  choose a ha using fun n => summand_equiv (h.surj n) b hb (p n) (i n) (hpi n) (hr n)
  have hs : b.rangeRestrict.comp b.range.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (hb y)
  have := Module.Projective.of_split _ _ hs
  have := Module.Finite.of_surjective b.rangeRestrict
    (fun x => by obtain ⟨y, hy⟩ := x.property; exact ⟨y, Subtype.ext hy⟩)
  let Y : Vect.{u,u} D r := { carrier := b.range, rank_eq := tower_rank h (X 0) (a 0) }
  refine ⟨Y, a, fun n x => ?_⟩
  rw [ha, hp, ha]
  congr 1
  funext j
  rw [reduceBy_pi, reduceBy_pi, reduceBy_pi, h.τ_π]

end ProjectiveLimit

/-! ### Passing the bounded integral maps and their identities to the limit -/

section IntegralLimit
open PullbackModule
variable {D E T : Type u} [CommRing D] [CommRing E] [CommRing T]
    {φ : D →+* D} {ψ : E →+* E} {θ : T →+* T}
    {f : D →+* E} {g : E →+* T} {k : D →+* T}
    {r N : ℕ} {t : D} {t' : E}

/-- Compatibility of lattice projections induces compatibility on Frobenius pullbacks. -/
private theorem frob_reduce_comp
    (hf : f.comp φ = ψ.comp f) (hg : g.comp ψ = θ.comp g) (hk : k.comp φ = θ.comp k)
    (h : g.comp f = k)
    {M P Q : Type u} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
    [AddCommGroup Q] [Module T Q]
    (a : PullbackModule f M ≃ₗ[E] P) (b : PullbackModule g P ≃ₗ[T] Q)
    (c : PullbackModule k M ≃ₗ[T] Q)
    (hc : ∀ x, reduceBy b (reduceBy a x) = reduceBy c x) (y : PullbackModule φ M) :
    reduceBy (boundedFrobeniusBaseChangeEquiv hg b)
        (reduceBy (boundedFrobeniusBaseChangeEquiv hf a) y) =
      reduceBy (boundedFrobeniusBaseChangeEquiv hk c) y := by
  induction y using PullbackModule.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    have hs : g (f s) = k s := RingHom.congr_fun h s
    simp only [reduceBy_apply] at hc ⊢
    rw [frobeniusBaseChange_tmul, frobeniusBaseChange_tmul, frobeniusBaseChange_tmul,
      hc, one_mul, one_mul, one_mul, hs]

variable {Y : BoundedLocalComparison φ t r N} {Z : BoundedLocalComparison ψ t' r N}

private theorem forward_reduce {hf : f.comp φ = ψ.comp f} (a : BoundedLocalReductionIso f hf Y Z)
    (x : PullbackModule φ Y.lattice.carrier) :
    reduceBy a.toLinearEquiv (Y.forward x) =
      Z.forward (reduceBy (boundedFrobeniusBaseChangeEquiv hf a.toLinearEquiv) x) := by
  simpa only [LinearMap.comp_apply, map_tmul, LinearEquiv.coe_toLinearMap, reduceBy_apply] using
    LinearMap.congr_fun a.forward_comm (tmul f 1 x)

private theorem backward_reduce {hf : f.comp φ = ψ.comp f} (a : BoundedLocalReductionIso f hf Y Z)
    (x : Y.lattice.carrier) :
    reduceBy (boundedFrobeniusBaseChangeEquiv hf a.toLinearEquiv) (Y.backward x) =
      Z.backward (reduceBy a.toLinearEquiv x) := by
  simpa only [LinearMap.comp_apply, map_tmul, LinearEquiv.coe_toLinearMap, reduceBy_apply] using
    LinearMap.congr_fun a.backward_comm (tmul f 1 x)

private def reduction_of_maps {hf : f.comp φ = ψ.comp f}
    (e : PullbackModule f Y.lattice.carrier ≃ₗ[E] Z.lattice.carrier)
    (ht : f t = t')
    (ha : ∀ x, reduceBy e (Y.forward x) =
      Z.forward (reduceBy (boundedFrobeniusBaseChangeEquiv hf e) x))
    (hb : ∀ x, reduceBy (boundedFrobeniusBaseChangeEquiv hf e) (Y.backward x) =
      Z.backward (reduceBy e x)) : BoundedLocalReductionIso f hf Y Z where
  toLinearEquiv := e
  divisionFactor_eq := ht
  forward_comm := by
    apply PullbackModule.semilinear_ext
    intro x
    rw [LinearMap.comp_apply, map_tmul]
    exact ha x
  backward_comm := by
    apply PullbackModule.semilinear_ext
    intro x
    rw [LinearMap.comp_apply, map_tmul]
    exact hb x

end IntegralLimit

section ComparisonLimit
open PullbackModule
variable {D : Type u} [CommRing D] {A : ℕ → Type u} [∀ n, CommRing (A n)]
    {τ : ∀ n, A (n+1) →+* A n} {π : ∀ n, D →+* A n}
    {φ : D →+* D} {ψ : ∀ n, A n →+* A n} {r N : ℕ} {t : D} {s : ∀ n, A n}

/-- On the lifted lattice both integral maps are determined by the tower.
The common exponent makes their product equations compatible at every level. -/
private theorem lift_integral_maps (h : SquareZeroTower τ π)
    {hg : ∀ n, (τ n).comp (ψ (n+1)) = (ψ n).comp (τ n)}
    {X : ∀ n, BoundedLocalComparison (ψ n) (s n) r N}
    (d : ∀ n, BoundedLocalReductionIso (τ n) (hg n) (X (n+1)) (X n))
    (ht : ∀ n, π n t = s n) (L : Vect.{u,u} D r)
    (e : ∀ n, PullbackModule (π n) L.carrier ≃ₗ[A n] (X n).lattice.carrier)
    (hc : ∀ n x, reduceBy (d n).toLinearEquiv (reduceBy (e (n+1)) x) = reduceBy (e n) x)
    (hf : ∀ n, (π n).comp φ = (ψ n).comp (π n)) :
    let u := fun n => boundedFrobeniusBaseChangeEquiv (hf n) (e n)
    ∃ (a : PullbackModule φ L.carrier →ₗ[D] L.carrier)
      (b : L.carrier →ₗ[D] PullbackModule φ L.carrier),
      (∀ n x, reduceBy (e n) (a x) = (X n).forward (reduceBy (u n) x)) ∧
      (∀ n x, reduceBy (u n) (b x) = (X n).backward (reduceBy (e n) x)) ∧
      (∀ x, a (b x) = t^(2*N) • x) ∧ (∀ x, b (a x) = t^(2*N) • x) := by
  let u (n : ℕ) := boundedFrobeniusBaseChangeEquiv (hf n) (e n)
  let v (n : ℕ) := boundedFrobeniusBaseChangeEquiv (hg n) (d n).toLinearEquiv
  have hv (n : ℕ) (x : PullbackModule φ L.carrier) :
      reduceBy (v n) (reduceBy (u (n+1)) x) = reduceBy (u n) x :=
    frob_reduce_comp _ _ _ (h.comp_eq n) _ _ _ (hc n) x
  obtain ⟨a, ha⟩ := lift_linear (P := fun n => (X n).lattice.carrier)
    h (fun n => (d n).toLinearEquiv) e hc (fun n => (X n).forward.comp (reduceBy (u n)))
    (by
      intro n x
      simp only [LinearMap.comp_apply, forward_reduce, hv, v])
  have : Module.Finite D (PullbackModule φ L.carrier) := ((Vect.pullback φ r).obj L).finite
  have : Module.Projective D (PullbackModule φ L.carrier) := ((Vect.pullback φ r).obj L).projective
  obtain ⟨b, hb⟩ := lift_linear (P := fun n => PullbackModule (ψ n) (X n).lattice.carrier)
    h v u hv (fun n => (X n).backward.comp (reduceBy (e n)))
    (by
      intro n x
      simp only [LinearMap.comp_apply, v, backward_reduce, hc])
  simp only [LinearMap.comp_apply] at ha hb
  refine ⟨a, b, ha, hb, fun x => reduce_ext h e fun n => ?_,
    fun x => reduce_ext h u fun n => ?_⟩
  · rw [ha, hb, (X n).forward_backward, LinearMap.map_smulₛₗ, map_pow, ht]
  · rw [hb, ha, (X n).backward_forward, LinearMap.map_smulₛₗ, map_pow, ht]

private theorem comparison_exists (h : SquareZeroTower τ π)
    {hg : ∀ n, (τ n).comp (ψ (n+1)) = (ψ n).comp (τ n)}
    (hf : ∀ n, (π n).comp φ = (ψ n).comp (π n))
    (ht : ∀ n, π n t = s n) (X : ∀ n, BoundedLocalComparison (ψ n) (s n) r N)
    (d : ∀ n, BoundedLocalReductionIso (τ n) (hg n) (X (n+1)) (X n)) :
    ∃ (Y : BoundedLocalComparison φ t r N)
      (a : ∀ n, BoundedLocalReductionIso (π n) (hf n) Y (X n)),
      ∀ n x, reduceBy (d n).toLinearEquiv (reduceBy (a (n+1)).toLinearEquiv x) =
        reduceBy (a n).toLinearEquiv x := by
  obtain ⟨L, e, hc⟩ := tower_lattice h (fun n => (X n).lattice) (fun n => (d n).toLinearEquiv)
  obtain ⟨a, b, ha, hb, hab, hba⟩ := lift_integral_maps h d ht L e hc hf
  obtain ⟨c, hca, hcb⟩ := localized_integral_comparison (N := N) (t := t) a b hab hba
  let Y : BoundedLocalComparison φ t r N := {
    lattice := L
    comparison := c
    forward := a
    backward := b
    forward_localized := hca
    backward_localized := hcb
    forward_backward := hab
    backward_forward := hba }
  exact ⟨Y, fun n => reduction_of_maps (Y := Y) (Z := X n) (e n) (ht n) (ha n) (hb n), hc⟩

/-- Two finite projectives with compatible identifications to the same tower
are isomorphic by a map inducing those identifications. -/
private theorem lattice_comparison (h : SquareZeroTower τ π)
    {P : ℕ → Type u} [∀ n, AddCommGroup (P n)] [∀ n, Module (A n) (P n)]
    (d : ∀ n, PullbackModule (τ n) (P (n+1)) ≃ₗ[A n] P n)
    (L M : Vect.{u,u} D r)
    (a : ∀ n, PullbackModule (π n) L.carrier ≃ₗ[A n] P n)
    (b : ∀ n, PullbackModule (π n) M.carrier ≃ₗ[A n] P n)
    (ha : ∀ n x, reduceBy (d n) (reduceBy (a (n+1)) x) = reduceBy (a n) x)
    (hb : ∀ n x, reduceBy (d n) (reduceBy (b (n+1)) x) = reduceBy (b n) x) :
    ∃ e : PullbackModule (RingHom.id D) L.carrier ≃ₗ[D] M.carrier,
      ∀ n x, reduceBy (b n) (reduceBy e x) = reduceBy (a n) x := by
  obtain ⟨f, hf⟩ := lift_linear h d b hb (fun n => reduceBy (a n)) ha
  have hin : Function.Injective f := by
    intro x y hxy
    exact reduce_ext h a fun n => by rw [← hf, ← hf n y, hxy]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := reduce_exists h d a ha (fun n => reduceBy (b n) y) (fun n => hb n y)
    exact ⟨x, reduce_ext h b fun n => by rw [hf, hx]⟩
  let i : PullbackModule (RingHom.id D) L.carrier ≃ₗ[D] L.carrier :=
    TensorProduct.lid D L.carrier
  refine ⟨i.trans (LinearEquiv.ofBijective f ⟨hin, hs⟩), fun n x => ?_⟩
  have hi : i (tmul (RingHom.id D) 1 x) = x :=
    (TensorProduct.lid_tmul x (1 : D)).trans (one_smul _ x)
  rw [reduceBy_apply (i.trans _), LinearEquiv.trans_apply, hi]
  exact hf n x

private theorem reduction_ext {Y Z : BoundedLocalComparison φ t r N}
    {a b : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id D) rfl Y Z}
    (hab : ∀ x, reduceBy a.toLinearEquiv x = reduceBy b.toLinearEquiv x) : a = b := by
  have he : a.toLinearEquiv = b.toLinearEquiv :=
    LinearEquiv.toLinearMap_injective (PullbackModule.semilinear_ext hab)
  cases a
  cases b
  congr

/-- The lattice isomorphism respects the two maps by reduction. The reductions
also detect equality of any two such isomorphisms. -/
private theorem comparison_unique (h : SquareZeroTower τ π)
    {hg : ∀ n, (τ n).comp (ψ (n+1)) = (ψ n).comp (τ n)}
    {hf : ∀ n, (π n).comp φ = (ψ n).comp (π n)}
    {X : ∀ n, BoundedLocalComparison (ψ n) (s n) r N}
    (d : ∀ n, BoundedLocalReductionIso (τ n) (hg n) (X (n+1)) (X n))
    {Y Z : BoundedLocalComparison φ t r N}
    (a : ∀ n, BoundedLocalReductionIso (π n) (hf n) Y (X n))
    (b : ∀ n, BoundedLocalReductionIso (π n) (hf n) Z (X n))
    (ha : ∀ n x, reduceBy (d n).toLinearEquiv (reduceBy (a (n+1)).toLinearEquiv x) =
      reduceBy (a n).toLinearEquiv x)
    (hb : ∀ n x, reduceBy (d n).toLinearEquiv (reduceBy (b (n+1)).toLinearEquiv x) =
      reduceBy (b n).toLinearEquiv x) :
    ∃! e : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id D) rfl Y Z,
      ∀ n x, reduceBy (b n).toLinearEquiv (reduceBy e.toLinearEquiv x) =
        reduceBy (a n).toLinearEquiv x := by
  obtain ⟨e, he⟩ := lattice_comparison (P := fun n => (X n).lattice.carrier)
    h (fun n => (d n).toLinearEquiv) Y.lattice Z.lattice (fun n => (a n).toLinearEquiv)
      (fun n => (b n).toLinearEquiv) ha hb
  let u := boundedFrobeniusBaseChangeEquiv (φ := φ) (ψ := φ) (f := RingHom.id D) rfl e
  let v (n : ℕ) := boundedFrobeniusBaseChangeEquiv (hf n) (b n).toLinearEquiv
  have hu (n : ℕ) (x : PullbackModule φ Y.lattice.carrier) :
      reduceBy (v n) (reduceBy u x) =
        reduceBy (boundedFrobeniusBaseChangeEquiv (hf n) (a n).toLinearEquiv) x :=
    frob_reduce_comp (f := RingHom.id D) (φ := φ) rfl (hf n) (hf n) rfl e _ _ (he n) x
  have hfor (x : PullbackModule φ Y.lattice.carrier) :
      reduceBy e (Y.forward x) = Z.forward (reduceBy u x) := by
    apply reduce_ext h (fun n => (b n).toLinearEquiv)
    intro n
    rw [he, forward_reduce, forward_reduce, hu]
  have hback (x : Y.lattice.carrier) : reduceBy u (Y.backward x) = Z.backward (reduceBy e x) := by
    have : Module.Finite D (PullbackModule φ Z.lattice.carrier) :=
      ((Vect.pullback φ r).obj Z.lattice).finite
    have : Module.Projective D (PullbackModule φ Z.lattice.carrier) :=
      ((Vect.pullback φ r).obj Z.lattice).projective
    apply reduce_ext h v
    intro n
    rw [hu, backward_reduce, backward_reduce, he]
  refine ⟨reduction_of_maps (Y := Y) (Z := Z) (f := RingHom.id D) (hf := rfl) e rfl hfor hback,
    he, fun e' he' => reduction_ext fun x => ?_⟩
  exact reduce_ext h (fun n => (b n).toLinearEquiv) fun n => (he' n x).trans (he n x).symm

end ComparisonLimit

section FactorBaseChange

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- The division factor comes from the base disc, so it commutes with coefficient reduction. -/
private theorem disc_baseChange_factor {R S : Type u} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S) :
    LocalDisc.baseChange F H w f (familyDivisionFactor G v w R 1) =
      familyDivisionFactor G v w S 1 := by
  have h : (LocalDisc.baseChange F H w f).comp (LocalDisc.fromBase F H w R) =
      LocalDisc.fromBase F H w S := by
    change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  exact RingHom.congr_fun h (G.localDivisionFactor v w 1)

end FactorBaseChange

section FixedPlace

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
variable [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]

/-- The ideal generated by the image of the uniformizer of the fixed finite place. -/
@[expose] def boundedCoefficientIdeal : Ideal R :=
  Ideal.span {algebraMap (v.adicCompletionIntegers F) R (canonicalLocalUniformizer v)}

/-- Reduction of coefficients from level `m+2` to level `m+1`. -/
def boundedCoefficientStep (m : ℕ) :
    R ⧸ (boundedCoefficientIdeal (v := v) R)^(m+2) →ₐ[𝓞 F]
      R ⧸ (boundedCoefficientIdeal (v := v) R)^(m+1) :=
  Ideal.Quotient.factorₐ _ (Ideal.pow_le_pow_right (Nat.le_succ (m + 1)))

/-- The transition sends a residue class to the residue class of the same coefficient. -/
theorem boundedCoefficientStep_apply (m : ℕ) (x : R) :
    boundedCoefficientStep (v := v) R m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by rfl

local notation "J" => boundedCoefficientIdeal (v := v) R
local notation "Rₘ" m:max => (R ⧸ J^(m+1))
local notation "q" m:max => (Ideal.Quotient.mkₐ (𝓞 F) (J^(m+1)))
local notation "δ" m:max => (boundedCoefficientStep (v := v) R m)
local notation "D" S:max => (LocalDisc F H w S)
local notation "φᵣ" h:max S:max => (familyLocalFrobenius G (canonicalLocalGround g h) S)
local notation "t" S:max => (familyDivisionFactor G v w S 1)
local notation "discMap" f:max => (LocalDisc.baseChange F H w f)
local notation "frob_natural" h:max f:max =>
  (LocalDisc.baseChange_comp_familyLocalFrobenius F H w G (canonicalLocalGround g h) f)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A system of local comparisons over
`R/(ϖ^(m+1))`. Each transition identifies scalar extension with the preceding
comparison and uses the given bound on both levels. -/
structure BoundedLocalTower (hw : w.asIdeal.LiesOver v.asIdeal) (r N : ℕ) where
  level (m : ℕ) : BoundedLocalComparison (φᵣ hw (Rₘ m)) (t (Rₘ m)) r N
  transition (m : ℕ) : BoundedLocalReductionIso (discMap (δ m))
    (frob_natural hw (δ m)) (level (m+1)) (level m)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. A bounded object over `R` realizes the
tower when its reductions identify with all levels and commute with the transitions.
The compatibility equation is evaluated on the generators `1 ⊗ y`. -/
structure BoundedLocalLift {hw : w.asIdeal.LiesOver v.asIdeal} {r N : ℕ}
    (X : BoundedLocalTower G R hw r N) (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) where
  reduction (m : ℕ) : BoundedLocalReductionIso (discMap (q m))
    (frob_natural hw (q m)) Y (X.level m)
  compatible (m : ℕ) (y : Y.lattice.carrier) :
    (X.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1
      ((reduction (m+1)).toLinearEquiv (PullbackModule.tmul (discMap (q (m+1))) 1 y))) =
    (reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1 y)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Reduction of a bounded comparison gives a
compatible tower with the same bound at every level. -/
theorem boundedLocalComparison_reductions {hw : w.asIdeal.LiesOver v.asIdeal} {r N : ℕ}
    (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) :
    ∃ X : BoundedLocalTower G R hw r N, Nonempty (BoundedLocalLift G R X Y) := by
  let f (m : ℕ) := discMap (q m)
  let step (m : ℕ) := discMap (δ m)
  have hf (m : ℕ) := frob_natural hw (q m)
  have hs (m : ℕ) := frob_natural hw (δ m)
  have htf (m : ℕ) : f m (t R) = t (Rₘ m) :=
    disc_baseChange_factor G (v := v) (w := w) (q m)
  have hts (m : ℕ) : step m (t (Rₘ (m+1))) = t (Rₘ m) :=
    disc_baseChange_factor G (v := v) (w := w) (δ m)
  have hc (m : ℕ) : (step m).comp (f (m+1)) = f m := by
    have hq : (δ m).comp (q (m+1)) = q m :=
      AlgHom.ext fun x => boundedCoefficientStep_apply (v := v) R m x
    change (discMap (δ m)).comp (discMap (q (m+1))) = discMap (q m)
    rw [← LocalDisc.baseChange_comp, hq]
  let X : BoundedLocalTower G R hw r N := {
    level := fun m => boundedBaseChange (f m) (hf m) (htf m) Y
    transition := fun m => boundedBaseChangeTransition (hf (m+1)) (hs m) (hf m)
      (hc m) (htf (m+1)) (hts m) (htf m) Y }
  refine ⟨X, ⟨{ reduction := fun m => boundedBaseChangeIso (f m) (hf m) (htf m) Y
                compatible := ?_ }⟩⟩
  intro m y
  change pullbackTrans (hc m) Y.lattice.carrier
    (PullbackModule.tmul (step m) 1 (PullbackModule.tmul (f (m+1)) 1 y)) =
      PullbackModule.tmul (f m) 1 y
  rw [pullbackTrans_tmul, map_one, mul_one]

section DiscLimit

/-- The local coefficient ring already completes the tensor product after base
change. Thus reducing the parameters and taking the limit recovers the entire
disc, even before assuming completeness of the parameter algebra. -/
private theorem disc_reduction_tower (s : LocalGround g v w) :
    SquareZeroTower (A := fun m => D (Rₘ m)) (fun m => discMap (δ m))
      (fun m => discMap (q m)) := by
  have hj : J = Ideal.span {algebraMap (𝓞 F) R (canonicalGlobalUniformizer v)} := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) (v.adicCompletionIntegers F) R]
    rfl
  obtain ⟨p, hp, hc, hk⟩ := coeff_presentations s R
  have hcomp (m : ℕ) :
      (LocalCoeffRing.baseChange F H w (δ m)).comp (LocalCoeffRing.baseChange F H w (q (m+1))) =
        LocalCoeffRing.baseChange F H w (q m) := by
    have hq : (δ m).comp (q (m+1)) = q m :=
      AlgHom.ext fun x => boundedCoefficientStep_apply (v := v) R m x
    rw [← LocalCoeffRing.baseChange_comp, hq]
  exact powerSeries_tower (transfer_tower (B := fun m => LocalCoeffRing F H w (Rₘ m))
    (σ := fun m => LocalCoeffRing.baseChange F H w (δ m))
    (f := fun m => LocalCoeffRing.baseChange F H w (q m))
    (LocalCoeffRing.isRingTowerLimit F H w R) hcomp
    (fun m => coeff_reduction s R J hj (m+1)) _ p hp hc hk)

end DiscLimit

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Clause c5. For every factor at the fixed
finite place, a compatible system over the coefficient reductions of a complete
separated algebra lifts to a bounded local adic comparison with the same bound.
The lift is unique up to the unique isomorphism inducing the specified identifications. -/
theorem boundedLocalComparison_effective [IsAdicComplete J R] {r N : ℕ}
    {hw : w.asIdeal.LiesOver v.asIdeal} (X : BoundedLocalTower G R hw r N) :
    ∃ (Y : BoundedLocalComparison (φᵣ hw R) (t R) r N) (lift : BoundedLocalLift G R X Y),
      ∀ (Z : BoundedLocalComparison (φᵣ hw R) (t R) r N) (liftZ : BoundedLocalLift G R X Z),
        ∃! e : BoundedLocalReductionIso (φ := φᵣ hw R) (ψ := φᵣ hw R)
            (RingHom.id (D R)) rfl Y Z,
          ∀ (m : ℕ) (y : Y.lattice.carrier),
            (liftZ.reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1
              (e.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) =
            (lift.reduction m).toLinearEquiv (PullbackModule.tmul (discMap (q m)) 1 y) := by
  have h := disc_reduction_tower R (canonicalLocalGround g hw)
  have ht (m : ℕ) : (discMap (q m)) (t R) = t (Rₘ m) :=
    disc_baseChange_factor G (v := v) (w := w) (q m)
  obtain ⟨Y, a, ha⟩ := comparison_exists (ψ := fun m => φᵣ hw (Rₘ m))
    (s := fun m => t (Rₘ m)) (hg := fun m => frob_natural hw (δ m))
    h (fun m => frob_natural hw (q m)) ht X.level X.transition
  refine ⟨Y, ⟨a, ha⟩, fun Z b => ?_⟩
  exact comparison_unique (ψ := fun m => φᵣ hw (Rₘ m)) (s := fun m => t (Rₘ m))
    (hf := fun m => frob_natural hw (q m)) (hg := fun m => frob_natural hw (δ m))
    h X.transition a b.reduction ha b.compatible

end FixedPlace

/-- The rank-one comparison given by multiplication by the first division factor for the
multiplicative group at 2 has bound 1. In the residue family the factor is regular and
is a nonunit, and the Frobenius moves the formal parameter. The second coefficient
reduction still has nonzero uniformizer. -/
theorem boundedLocalComparison_effective_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal),
      let O := v.adicCompletionIntegers ℚ
      let I := boundedCoefficientIdeal (v := v) O
      let s := canonicalLocalGround g hw
      let D₀ := LocalDisc ℚ ℚ v (O ⧸ I)
      let t₀ := familyDivisionFactor G v v (O ⧸ I) 1
      let φ := familyLocalFrobenius G s O
      let t := familyDivisionFactor G v v O 1
      residueChar v = 2 ∧ IsAdicComplete I O ∧
        Ideal.Quotient.mk (I^2) (canonicalLocalUniformizer v) ≠ 0 ∧
        IsRegular t₀ ∧ ¬ IsUnit t₀ ∧
        familyLocalFrobenius G s (O ⧸ I) (PowerSeries.X : D₀) ≠ PowerSeries.X ∧
        ∃ (Y : BoundedLocalComparison φ t 1 1) (X : BoundedLocalTower G O hw 1 1),
          Nonempty (BoundedLocalLift G O X Y) ∧
          ∃ e : Y.lattice.carrier ≃ₗ[LocalDisc ℚ ℚ v O] LocalDisc ℚ ℚ v O,
            e (Y.forward (PullbackModule.tmul φ 1 (e.symm 1))) = t^2 ∧
            PullbackModule.selfEquiv φ (PullbackModule.mapEquiv φ e (Y.backward (e.symm 1))) = 1 := by
  sorry

end Masullo.PartIV.Shtukas
