module

public import Masullo.PartII.Chapter2.UncompletedSite.Tower
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted_Imports

/-!
# Effectivity of the modules on a completed chart, over an uncompleted base

Complete, Part II, Lemma II.3.4.1.2, p. 182 (`2:lem:crystal-effect`, TeX lines 15044–15049).

The base is a normalized `I`-crystalline global prism of all orders (`ADIV.AllOrders.Prism`,
`ADIV.AllOrders.Normalized`, `ADIV.AllOrders.Prism.IsICrystalline`). It is not assumed complete
for `I`. The charts `c = (U, V)`, with `U = Spec R` affine étale over `X`, and the rings
`B^a_{U,V,r} = F^a_{U,V}/G_r` are those of `Masullo.PartII.Chapter2.UncompletedSite`, for either
choice `F` or `F⁺` of the Adams algebra.

* `truncation`, `truncationMap`, `chartTower`: the rings `B^{m,r}_{U,V,a} = B^a_{U,V,r}/I^m` of
  (II.3.3.2.3) and their transition maps, over all pairs `(m, r)`;
* `completedRing`: the ring `ℰ^a_c = lim_{m,r} B^{m,r}_{U,V,a}`;
* `augmentation`: the map `B^{m,r}_{U,V,a} → R`, the unique ring map extending the evaluation
  `T_{j,v} ↦ v`;
* `augmentation_ker_nil`: the first sentence of the lemma;
* `passageToLimit`, `passageToLimit_isEquivalence`: the second sentence. The functor
  `(N_{m,r}) ↦ lim_{m,r} N_{m,r}` is an equivalence from compatible systems of finite projective
  modules over the `B^{m,r}_{U,V,a}` to finite projective modules over `ℰ^a_c`;
* `reductionMap_isIso`, `effectivity`: the reductions of the limit recover the given system, and
  the quasi-inverse is extension of scalars;
* `witness`: the hypotheses hold together over `ℤ[q]`, `I = (q - 1)`, which is not `I`-complete,
  and there `q - 1` is a nonzero element of the augmentation kernel.

The limit is first studied for an arbitrary tower of rings (`limitModules`, `extendSystem`). As in
the printed proof, the two-index statement is then reduced to the cofinal tower `m = r`, to which
Lemma II.2.2.3.1 (`limitModule_finiteProjective`, `boundedGenerators_of_nil`) applies.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EffectivityUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2

universe u

/-! ### The augmentation on the Adams algebra of a presentation -/

section Core
open ADIV.AllOrders TauCeti Crystalline
open scoped Pointwise

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable {R σ : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (U : Presentation G R σ)
variable (N : Normalized G) (ch : Choice)

private theorem sw326_16_residue :
    ∃ ε : U.pdEnvelope.object →+* R, RingHom.ker ε = U.pdEnvelope.object.ideal ∧
      ∀ x, ε (U.pdEnvelope.algebraMap.toRingHom x) = U.baseEval x := by
  have hb : Function.Surjective U.baseEval := by
    intro y
    obtain ⟨z, hz⟩ := (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
      Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
    exact ⟨z, hz⟩
  obtain ⟨_, q, hq, _, _, hk, _⟩ :=
    Crystalline.dividedPowerEnvelope_factorization _ _ _ _ U.pdEnvelope
  let e := RingHom.quotientKerEquivOfSurjective hb
  refine ⟨e.toRingHom.comp q, ?_, fun x => ?_⟩
  · refine Eq.trans ?_ hk
    ext x
    exact map_eq_zero_iff e e.injective
  · exact (congrArg e (DFunLike.congr_fun hq x)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hb x)

private theorem sw326_16_eval (x : MvPolynomial σ A) :
    U.baseEval (MvPolynomial.map (Ideal.Quotient.mk G.I) x) = U.eval x :=
  MvPolynomial.eval₂Hom_map_hom _ _ _ _

private theorem sw326_16_core :
    ∃ ε : adams N σ ch U.K →+* R,
      (∀ x, ε (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x) = U.eval x) ∧
      (∀ m r : ℕ+, (G.I ^ m.val).map (algebraMap A (adams N σ ch U.K)) ⊔ U.weighted N ch r.val ≤
        RingHom.ker ε) ∧
      (G.IsICrystalline → ∀ m r : ℕ+, ∀ y ∈ RingHom.ker ε, ∃ n : ℕ,
        y ^ n ∈ (G.I ^ m.val).map (algebraMap A (adams N σ ch U.K)) ⊔ U.weighted N ch r.val) := by
  obtain ⟨ε, hk, hε⟩ := sw326_16_residue U
  obtain ⟨ρ⟩ := U.exists_reduction N ch
  let D := U.pdEnvelope.object
  have hlevel {r : ℕ} (hr : 0 < r) : U.pdLevels.level r ≤ D.ideal := by
    rw [U.pdLevels_level]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have h1 := D.dividedPowers.pdFiltration_antitone hr hy
    rw [DividedPowers.pdFiltration_one] at h1
    exact Ideal.mul_mem_left _ _ h1
  refine ⟨ε.comp ρ.hom, fun x => ?_, fun m r => sup_le ?_ ?_, fun hc m r y hy => ?_⟩
  · exact (congrArg ε (ρ.base x)).trans ((hε _).trans (sw326_16_eval U x))
  · refine (Ideal.map_mono (Ideal.pow_le_self m.ne_zero)).trans ?_
    rw [← ρ.ker]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · intro x hx
    have h := hlevel r.pos (ρ.uniform_upper r (Ideal.mem_map_of_mem ρ.hom hx))
    rw [← hk] at h
    exact h
  · have hy' : ρ.hom y ∈ D.ideal := hk ▸ hy
    obtain ⟨s, hs, hd⟩ := exists_uniform_order hc r
    have hpow : ρ.hom (y ^ s.val) ∈ (U.weighted N ch r.val).map ρ.hom := by
      refine ρ.uniform_cofinal hc r s hs hd ?_
      rw [U.pdLevels_level, map_pow, ← D.dividedPowers.factorial_mul_dpow_eq_pow hy']
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨_, D.dividedPowers.dpow_mem_pdFiltration hy', rfl⟩
    have hmem : y ^ s.val ∈ U.weighted N ch r.val ⊔ G.I.map (algebraMap A (adams N σ ch U.K)) := by
      have h : y ^ s.val ∈ ((U.weighted N ch r.val).map ρ.hom).comap ρ.hom := hpow
      rwa [Ideal.comap_map_of_surjective _ ρ.surjective, ← RingHom.ker_eq_comap_bot, ρ.ker] at h
    have hrad : U.weighted N ch r.val ⊔ G.I.map (algebraMap A (adams N σ ch U.K)) ≤
        ((G.I ^ m.val).map (algebraMap A (adams N σ ch U.K)) ⊔ U.weighted N ch r.val).radical := by
      refine sup_le (le_sup_right.trans Ideal.le_radical) fun z hz => ⟨m.val, ?_⟩
      refine Ideal.mem_sup_left ?_
      rw [Ideal.map_pow]
      exact Ideal.pow_mem_pow hz _
    exact Ideal.mem_radical_of_pow_mem (hrad hmem)

/-- Two maps from the Adams algebra to `R` agreeing on polynomials are equal: the images of the
denominators are regular in `R`, which is flat over `ℤ`. -/
private theorem sw326_16_ext (g₁ g₂ : adams N σ ch U.K →+* R)
    (h₁ : ∀ x, g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x) = U.eval x)
    (h₂ : ∀ x, g₂ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x) = U.eval x) : g₁ = g₂ := by
  have hflat : Module.Flat ℤ R := by
    have := N.flat
    have := U.smooth
    have : Module.Flat (A ⧸ G.I) R := Algebra.Smooth.flat (A ⧸ G.I) R
    exact Module.Flat.trans ℤ (A ⧸ G.I) R
  have hz {n : ℤ} (hn : n ≠ 0) : IsLeftRegular (n : R) := by
    have := Module.Flat.isSMulRegular_of_isRegular (R := ℤ) (M := R) (IsRegular.of_ne_zero hn)
    intro x y h
    exact this (by simpa only [zsmul_eq_mul] using h)
  let e : A →+* R := U.eval.comp (algebraMap A (MvPolynomial σ A))
  have he (x : A) : e x = algebraMap (A ⧸ G.I) R (Ideal.Quotient.mk G.I x) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hreg : ∀ s ∈ N.denoms, IsLeftRegular (e s) := by
    intro s hs
    induction hs using Submonoid.closure_induction with
    | one => rw [map_one]; exact isRegular_one.left
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | mem x hx =>
      rcases hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · rw [map_intCast]; exact hz hn
      · rw [he]
        by_cases h : IsPrimePow n
        · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp h
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
          rw [N.residue_primePow ⟨p, hp⟩ j, map_natCast]
          exact_mod_cast hz (Int.natCast_ne_zero.mpr hp.ne_zero)
        · rw [N.residue_mixed n ⟨hn, h⟩, map_one]
          exact isRegular_one.left
  refine RingHom.ext fun y => ?_
  obtain ⟨⟨p, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) y.val
  have hF : algebraMap (MvPolynomial σ A) (adams N σ ch U.K) (algebraMap A _ s) * y =
      algebraMap (MvPolynomial σ A) (adams N σ ch U.K) p := Subtype.ext ((mul_comm _ _).trans h)
  refine hreg s hs ?_
  change U.eval (algebraMap A _ s) * g₁ y = U.eval (algebraMap A _ s) * g₂ y
  have e₁ := congrArg g₁ hF
  have e₂ := congrArg g₂ hF
  rw [map_mul, h₁, h₁] at e₁
  rw [map_mul, h₂, h₂] at e₂
  exact e₁.trans e₂.symm

end Core

/-! ### Modules over the inverse limit of a tower of rings -/

section Modules

variable {J : Type} [SmallCategory J] (T : Jᵒᵖ ⥤ CommRingCat.{u})

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Compatible systems of finite projective modules over a
tower of rings `T`: finite projective modules with transition maps inducing isomorphisms after
extension of scalars. -/
@[expose] def compatibleSystems :
    ObjectProperty (PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)) :=
  ADIV.FiniteCartesian T

/-- The action of `lim T` on the tower `T` through the projections. -/
@[expose] def limitAction :
    ScalarAction (limit T : CommRingCat.{u}) (T ⋙ forget₂ CommRingCat RingCat) where
  hom i := (limit.π T i).hom
  map g := congrArg CommRingCat.Hom.hom (limit.w T g)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The functor `(N_i) ↦ lim_i N_i`, with values in
modules over `lim_i T_i`. -/
@[expose] def limitModules :
    PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat) ⥤
      ModuleCat.{u} (limit T : CommRingCat.{u}) :=
  (limitAction T).presheaf ⋙ lim

/-- The projection `lim N → N_i`, linear over `lim T → T_i`. -/
@[expose] def limitProjection (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat))
    (i : Jᵒᵖ) : (limitModules T).obj M ⟶
      (ModuleCat.restrictScalars (limit.π T i).hom).obj (M.obj i) :=
  limit.π ((limitAction T).presheaf.obj M) i

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The reduction map `T_i ⊗_{lim T} lim N → N_i`,
adjoint to the projection `lim N → N_i`. -/
@[expose] def reductionMap (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat))
    (i : Jᵒᵖ) :
    (ModuleCat.extendScalars (limit.π T i).hom).obj ((limitModules T).obj M) ⟶ M.obj i :=
  ((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).homEquiv _ _).symm
    (limitProjection T M i)

/-- Characterizing lemma for `reductionMap`: `1 ⊗ x` goes to the projection of `x`. -/
theorem reductionMap_unit (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat))
    (i : Jᵒᵖ) (x : (limitModules T).obj M) :
    reductionMap T M i ((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).unit.app _ x) =
      limitProjection T M i x :=
  ConcreteCategory.congr_hom
    (((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).homEquiv _ _).apply_symm_apply
      (limitProjection T M i)) x

/-- The transition map `T_i ⊗ V → T_j ⊗ V`, determined by `1 ⊗ x ↦ 1 ⊗ x`. -/
@[expose] def extendMap (V : ModuleCat.{u} (limit T : CommRingCat.{u})) {i j : Jᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendScalars (limit.π T i).hom).obj V ⟶
      (ModuleCat.restrictScalars (T.map g).hom).obj
        ((ModuleCat.extendScalars (limit.π T j).hom).obj V) :=
  ((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).homEquiv _ _).symm
    ((ModuleCat.extendRestrictScalarsAdj (limit.π T j).hom).unit.app V ≫
      (ModuleCat.restrictScalarsComp' (limit.π T i).hom (T.map g).hom (limit.π T j).hom
        (congrArg CommRingCat.Hom.hom (limit.w T g)).symm).hom.app _)

/-- Characterizing lemma for `extendMap`. -/
theorem extendMap_unit (V : ModuleCat.{u} (limit T : CommRingCat.{u})) {i j : Jᵒᵖ} (g : i ⟶ j)
    (x : V) :
    extendMap T V g ((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).unit.app V x) =
      (ModuleCat.extendRestrictScalarsAdj (limit.π T j).hom).unit.app V x :=
  ConcreteCategory.congr_hom
    (((ModuleCat.extendRestrictScalarsAdj (limit.π T i).hom).homEquiv _ _).apply_symm_apply
      ((ModuleCat.extendRestrictScalarsAdj (limit.π T j).hom).unit.app V ≫
        (ModuleCat.restrictScalarsComp' (limit.π T i).hom (T.map g).hom (limit.π T j).hom
          (congrArg CommRingCat.Hom.hom (limit.w T g)).symm).hom.app _)) x

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Extension of scalars: the functor sending a module `V`
over `lim T` to the system `(T_i ⊗ V)_i`. -/
@[expose] def extendSystem : ModuleCat.{u} (limit T : CommRingCat.{u}) ⥤
    PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat) where
  obj V :=
    { obj := fun i => (ModuleCat.extendScalars (limit.π T i).hom).obj V
      map := fun g => extendMap T V g
      map_id := fun i => extend_hom_ext fun x => extendMap_unit T V (𝟙 i) x
      map_comp := fun {i j l} g h => extend_hom_ext fun x => by
        refine (extendMap_unit T V (g ≫ h) x).trans ?_
        exact ((congrArg (extendMap T V h) (extendMap_unit T V g x)).trans
          (extendMap_unit T V h x)).symm }
  map {V V'} t :=
    { app := fun i => (ModuleCat.extendScalars (limit.π T i).hom).map t
      naturality := fun {i j} g => extend_hom_ext fun x =>
        ((congrArg ((ModuleCat.extendScalars (limit.π T j).hom).map t)
          (extendMap_unit T V g x)).trans (extend_map_unit _ t x)).trans
            ((congrArg (extendMap T V' g) (extend_map_unit _ t x)).trans
              (extendMap_unit T V' g (t x))).symm }
  map_id V := PresheafOfModules.Hom.ext (funext fun i =>
    (ModuleCat.extendScalars (limit.π T i).hom).map_id V)
  map_comp t t' := PresheafOfModules.Hom.ext (funext fun i =>
    (ModuleCat.extendScalars (limit.π T i).hom).map_comp t t')

section Frames
open ModuleCat

/-- The map `x ↦ 1 ⊗ x` to a scalar extension. -/
private def sw326_16_unit {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    (V : ModuleCat.{u} S) : V →ₛₗ[φ] (extendScalars φ).obj V :=
  { toFun := (extendRestrictScalarsAdj φ).unit.app V
    map_add' := ((extendRestrictScalarsAdj φ).unit.app V).hom.map_add
    map_smul' := ((extendRestrictScalarsAdj φ).unit.app V).hom.map_smul }

/-- A map out of a scalar extension which matches split finite families of generators and their
coefficient maps is an isomorphism. -/
private theorem sw326_16_iso {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    {V : ModuleCat.{u} S} {W : ModuleCat.{u} S'} {d : ℕ}
    (g : (extendScalars φ).obj V ⟶ W)
    (v : Fin d → V) (w : Fin d → W) (s : V →ₗ[S] (Fin d → S)) (r : W →ₗ[S'] (Fin d → S'))
    (hs : (Fintype.linearCombination S v).comp s = LinearMap.id)
    (hr : (Fintype.linearCombination S' w).comp r = LinearMap.id)
    (hv : ∀ j, g ((extendRestrictScalarsAdj φ).unit.app V (v j)) = w j)
    (hc : ∀ x j, φ (s x j) = r (g ((extendRestrictScalarsAdj φ).unit.app V x)) j) :
    IsIso g := by
  let u := sw326_16_unit φ V
  let l := (Fintype.linearCombination S' (fun j => u (v j))).comp r
  have hv' (j) : g (u (v j)) = w j := hv j
  have hc' (x j) : r (g (u x)) j = φ (s x j) := (hc x j).symm
  refine ⟨ofHom (X := W) (Y := (extendScalars φ).obj V) l, extend_hom_ext fun x => ?_,
    ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩
  · have h : l (g (u x)) = u x := by
      refine Eq.trans ?_ (congrArg u (LinearMap.congr_fun hs x))
      simp only [l, LinearMap.comp_apply, Fintype.linearCombination_apply, hc', map_sum, map_smulₛₗ]
    exact h
  · have h : g (l y) = y := by
      refine Eq.trans ?_ (LinearMap.congr_fun hr y)
      simp only [l, LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, hv']
    exact h

/-- A split finite family of generators of `V` induces one on a scalar extension of `V`. -/
private theorem sw326_16_base {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    {V : ModuleCat.{u} S} {d : ℕ} (v : Fin d → V) (s : V →ₗ[S] (Fin d → S))
    (hs : (Fintype.linearCombination S v).comp s = LinearMap.id) :
    ∃ l : (extendScalars φ).obj V →ₗ[S'] (Fin d → S'),
      (Fintype.linearCombination S' (fun j => sw326_16_unit φ V (v j))).comp l = LinearMap.id ∧
      ∀ x j, l (sw326_16_unit φ V x) j = φ (s x j) := by
  let W := ModuleCat.of S' (Fin d → S')
  let b : V ⟶ (restrictScalars φ).obj W := ofHom
    (Y := (restrictScalars φ).obj W)
    { toFun := fun x j => φ (s x j)
      map_add' := fun x y => funext fun j => by rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun a x => funext fun j => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl }
  let l := ((extendRestrictScalarsAdj φ).homEquiv V W).symm b
  have hl (x) : l (sw326_16_unit φ V x) = (fun j => φ (s x j)) :=
    ConcreteCategory.congr_hom (((extendRestrictScalarsAdj φ).homEquiv V W).apply_symm_apply b) x
  let p := Fintype.linearCombination S' (fun j => sw326_16_unit φ V (v j))
  have he : l ≫ ofHom (X := W) (Y := (extendScalars φ).obj V) p = 𝟙 _ := by
    apply extend_hom_ext
    intro x
    have h : p (l (sw326_16_unit φ V x)) = sw326_16_unit φ V x := by
      refine Eq.trans ?_ (congrArg (sw326_16_unit φ V) (LinearMap.congr_fun hs x))
      simp only [hl, p, Fintype.linearCombination_apply, LinearMap.comp_apply, map_sum, map_smulₛₗ]
    exact h
  exact ⟨l.hom, congrArg ModuleCat.Hom.hom he, fun x j => congrFun (hl x) j⟩

/-- The same along a map `t : V → W` whose adjoint `S' ⊗ V → W` is an isomorphism. -/
private theorem sw326_16_push {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    {V : ModuleCat.{u} S} {W : ModuleCat.{u} S'} (g : (extendScalars φ).obj V ⟶ W) (hg : IsIso g)
    {d : ℕ} (v : Fin d → V) (s : V →ₗ[S] (Fin d → S))
    (hs : (Fintype.linearCombination S v).comp s = LinearMap.id) :
    ∃ l : W →ₗ[S'] (Fin d → S'),
      (Fintype.linearCombination S' (fun j =>
        g ((extendRestrictScalarsAdj φ).unit.app V (v j)))).comp l = LinearMap.id ∧
      ∀ x j, l (g ((extendRestrictScalarsAdj φ).unit.app V x)) j = φ (s x j) := by
  obtain ⟨l, hl, hc⟩ := sw326_16_base φ v s hs
  have hi (y : (extendScalars φ).obj V) : (inv g) (g y) = y :=
    ConcreteCategory.congr_hom (IsIso.hom_inv_id g) y
  have hj (y : W) : g ((inv g) y) = y := ConcreteCategory.congr_hom (IsIso.inv_hom_id g) y
  refine ⟨l.comp (inv g).hom, LinearMap.ext fun y => ?_, fun x j => ?_⟩
  · have h := congrArg g (LinearMap.congr_fun hl ((inv g) y))
    refine Eq.trans ?_ (h.trans (hj y))
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul]
    rfl
  · exact (congrArg (fun z => l z j) (hi _)).trans (hc x j)

/-- Finite projective modules have split finite families of generators. -/
private theorem sw326_16_split {S : Type u} [CommRing S] (V : ModuleCat.{u} S)
    (hV : finiteProjective S V) :
    ∃ (d : ℕ) (v : Fin d → V) (s : V →ₗ[S] (Fin d → S)),
      (Fintype.linearCombination S v).comp s = LinearMap.id := by
  have := hV.1
  have := hV.2
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := S) (M := V)
  rw [← Fintype.range_linearCombination] at hv
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hv
  exact ⟨d, v, s, hs⟩

private theorem sw326_16_of_split {S : Type u} [CommRing S] (V : ModuleCat.{u} S) {d : ℕ}
    (v : Fin d → V) (s : V →ₗ[S] (Fin d → S))
    (hs : (Fintype.linearCombination S v).comp s = LinearMap.id) : finiteProjective S V :=
  ⟨Module.Finite.of_surjective (Fintype.linearCombination S v)
      fun x => ⟨s x, LinearMap.congr_fun hs x⟩,
    Module.Projective.of_split s _ hs⟩

end Frames

section Elements
open ModuleCat

private theorem sw326_16_ring_ext (x y : (limit T : CommRingCat.{u}))
    (h : ∀ i, limit.π T i x = limit.π T i y) : x = y :=
  (Types.isLimitEquivSections
    (isLimitOfPreserves (forget CommRingCat) (limit.isLimit T))).injective
      (Subtype.ext (funext h))

private theorem sw326_16_ring_lift (c : ∀ i, T.obj i)
    (hc : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), T.map g (c i) = c j) :
    ∃ x : (limit T : CommRingCat.{u}), ∀ i, limit.π T i x = c i := by
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget CommRingCat) (limit.isLimit T))
  exact ⟨e.symm ⟨c, fun g => hc g⟩, fun i =>
    congrArg (fun z : (T ⋙ forget CommRingCat).sections => z.val i) (e.apply_symm_apply _)⟩

variable (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat))

private theorem sw326_16_mod_ext (x y : (limitModules T).obj M)
    (h : ∀ i, limitProjection T M i x = limitProjection T M i y) : x = y :=
  (Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat (limit T : CommRingCat.{u})))
    (limit.isLimit ((limitAction T).presheaf.obj M)))).injective (Subtype.ext (funext h))

private theorem sw326_16_proj_map {i j : Jᵒᵖ} (g : i ⟶ j) (x : (limitModules T).obj M) :
    M.map g (limitProjection T M i x) = limitProjection T M j x :=
  limit.w_apply ((limitAction T).presheaf.obj M) g x

private theorem sw326_16_proj_smul (i : Jᵒᵖ) (b : (limit T : CommRingCat.{u}))
    (x : (limitModules T).obj M) :
    (limitProjection T M i (b • x) : M.obj i) =
      (limit.π T i).hom b • (limitProjection T M i x : M.obj i) :=
  (limitProjection T M i).hom.map_smul b x

/-- Coefficient maps on scalar extensions commute with the transition maps. -/
private theorem sw326_16_compat (V : ModuleCat.{u} (limit T : CommRingCat.{u})) {d : ℕ}
    (s : V →ₗ[(limit T : CommRingCat.{u})] (Fin d → (limit T : CommRingCat.{u})))
    (l : ∀ i, (extendScalars (limit.π T i).hom).obj V →ₗ[T.obj i] (Fin d → T.obj i))
    (hl : ∀ i x j, l i (sw326_16_unit (limit.π T i).hom V x) j = (limit.π T i).hom (s x j))
    {i j : Jᵒᵖ} (g : i ⟶ j) (x : (extendScalars (limit.π T i).hom).obj V) (b : Fin d) :
    (T.map g).hom (l i x b) = l j (extendMap T V g x) b := by
  let W := ModuleCat.of (T.obj j) (Fin d → T.obj j)
  let U := (restrictScalars (T.map g).hom).obj W
  let p : (extendScalars (limit.π T i).hom).obj V ⟶ U :=
    ofHom (X := (extendScalars (limit.π T i).hom).obj V) (Y := U)
    { toFun := fun y c => (T.map g).hom (l i y c)
      map_add' := fun x y => funext fun c => by rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun b y => funext fun c => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl }
  let p' := extendMap T V g ≫ (restrictScalars (T.map g).hom).map
    (ofHom (X := (extendScalars (limit.π T j).hom).obj V) (Y := W) (l j))
  have h : p = p' := by
    refine extend_hom_ext fun y => ?_
    have he : extendMap T V g (sw326_16_unit (limit.π T i).hom V y) =
        sw326_16_unit (limit.π T j).hom V y := extendMap_unit T V g y
    have H (c) : (T.map g).hom (l i (sw326_16_unit (limit.π T i).hom V y) c) =
        l j (extendMap T V g (sw326_16_unit (limit.π T i).hom V y)) c := by
      rw [he, hl, hl]
      exact limit.w_apply T g (s y c)
    exact funext H
  exact congrFun (ConcreteCategory.congr_hom h x) b

/-- The scalar extensions of a finite projective module form a compatible system. -/
theorem extendSystem_compatible (V : ModuleCat.{u} (limit T : CommRingCat.{u}))
    (hV : finiteProjective _ V) : compatibleSystems T ((extendSystem T).obj V) := by
  obtain ⟨d, v, s, hs⟩ := sw326_16_split V hV
  choose l hsplit hl using fun i => sw326_16_base (limit.π T i).hom v s hs
  refine ⟨fun i => sw326_16_of_split ((extendScalars (limit.π T i).hom).obj V) _ (l i) (hsplit i),
    fun {i j} g => ?_⟩
  refine sw326_16_iso (T.map g).hom (ADIV.chartPullback T ((extendSystem T).obj V) g)
    (fun a => sw326_16_unit (limit.π T i).hom V (v a))
    (fun a => sw326_16_unit (limit.π T j).hom V (v a))
    (l i) (l j) (hsplit i) (hsplit j) ?_ ?_
  · exact fun a => (ADIV.chartPullback_one_tmul T ((extendSystem T).obj V) g _).trans
      (extendMap_unit T V g (v a))
  · intro x a
    exact (sw326_16_compat T V s l hl g x a).trans
      (congrArg (fun y => l j y a)
        (ADIV.chartPullback_one_tmul T ((extendSystem T).obj V) g x).symm)

/-- The cone of the maps `V → T_i ⊗ V`, `x ↦ 1 ⊗ x`. -/
@[expose] def limitUnitCone (V : ModuleCat.{u} (limit T : CommRingCat.{u})) :
    Cone ((limitAction T).presheaf.obj ((extendSystem T).obj V)) where
  pt := V
  π :=
    { app := fun i => (extendRestrictScalarsAdj (limit.π T i).hom).unit.app V
      naturality := fun _ _ g => ModuleCat.hom_ext
        (LinearMap.ext fun x => (extendMap_unit T V g x).symm) }

/-- The map `V → lim_i (T_i ⊗ V)`, `x ↦ (1 ⊗ x)_i`. -/
@[expose] def limitUnit (V : ModuleCat.{u} (limit T : CommRingCat.{u})) :
    V ⟶ (limitModules T).obj ((extendSystem T).obj V) :=
  limit.lift _ (limitUnitCone T V)

/-- Characterizing lemma for `limitUnit`. -/
theorem limitUnit_projection (V : ModuleCat.{u} (limit T : CommRingCat.{u})) (i : Jᵒᵖ) (x : V) :
    limitProjection T ((extendSystem T).obj V) i (limitUnit T V x) =
      (extendRestrictScalarsAdj (limit.π T i).hom).unit.app V x :=
  limit.lift_π_apply (limitUnitCone T V) i x

/-- For a finite projective module `V` the map `V → lim_i (T_i ⊗ V)` is an isomorphism. -/
theorem limitUnit_isIso (V : ModuleCat.{u} (limit T : CommRingCat.{u}))
    (hV : finiteProjective _ V) : IsIso (limitUnit T V) := by
  obtain ⟨d, v, s, hs⟩ := sw326_16_split V hV
  choose l hsplit hl using fun i => sw326_16_base (limit.π T i).hom v s hs
  let M := (extendSystem T).obj V
  have hc (y : (limitModules T).obj M) (a : Fin d) :
      ∃ c : (limit T : CommRingCat.{u}), ∀ i, limit.π T i c = l i (limitProjection T M i y) a := by
    refine sw326_16_ring_lift T (fun i => l i (limitProjection T M i y) a) fun {i j} g => ?_
    exact (sw326_16_compat T V s l hl g _ a).trans
      (congrArg (fun z => l j z a) (sw326_16_proj_map T M g y))
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x x' hx => ?_, fun y => ?_⟩
  · have h (a : Fin d) : s x a = s x' a := by
      refine sw326_16_ring_ext T _ _ fun i => ?_
      refine (hl i x a).symm.trans (Eq.trans ?_ (hl i x' a))
      refine congrArg (fun z => l i z a) ?_
      exact (limitUnit_projection T V i x).symm.trans
        ((congrArg (limitProjection T M i) hx).trans (limitUnit_projection T V i x'))
    have h' := congrArg (Fintype.linearCombination (limit T : CommRingCat.{u}) v) (funext h)
    exact (LinearMap.congr_fun hs x).symm.trans (h'.trans (LinearMap.congr_fun hs x'))
  · choose c hc using hc y
    refine ⟨Fintype.linearCombination _ v c, sw326_16_mod_ext T M _ _ fun i => ?_⟩
    refine (limitUnit_projection T V i _).trans
      (Eq.trans ?_ (LinearMap.congr_fun (hsplit i) (limitProjection T M i y)))
    have h : sw326_16_unit (limit.π T i).hom V (Fintype.linearCombination _ v c) =
        Fintype.linearCombination (T.obj i) (fun a => sw326_16_unit (limit.π T i).hom V (v a))
          (l i (limitProjection T M i y)) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smulₛₗ]
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (· • sw326_16_unit (limit.π T i).hom V (v a)) (hc a i)
    exact h

private theorem sw326_16_unit_natural {V W : ModuleCat.{u} (limit T : CommRingCat.{u})}
    (g : V ⟶ W) :
    g ≫ limitUnit T W = limitUnit T V ≫ (limitModules T).map ((extendSystem T).map g) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => sw326_16_mod_ext T ((extendSystem T).obj W)
    _ _ fun i => ?_)
  refine (limitUnit_projection T W i (g x)).trans ?_
  refine Eq.trans ?_ (limMap_π_apply ((limitAction T).presheaf.map ((extendSystem T).map g))
    i (limitUnit T V x)).symm
  exact (extend_map_unit (limit.π T i).hom g x).symm.trans
    (congrArg ((extendScalars (limit.π T i).hom).map g) (limitUnit_projection T V i x).symm)

private def sw326_16_counit (h : ∀ i, IsIso (reductionMap T M i)) :
    (extendSystem T).obj ((limitModules T).obj M) ≅ M := by
  refine PresheafOfModules.isoMk (M₁ := (extendSystem T).obj ((limitModules T).obj M))
    (M₂ := M) (fun i => @asIso _ _ _ _ (reductionMap T M i) (h i)) ?_
  intro i j g
  refine extend_hom_ext fun x => ?_
  refine (congrArg (reductionMap T M j) (extendMap_unit T ((limitModules T).obj M) g x)).trans ?_
  exact (reductionMap_unit T M j x).trans ((sw326_16_proj_map T M g x).symm.trans
    (congrArg (M.map g) (reductionMap_unit T M i x).symm))

private theorem sw326_16_counit_natural
    {M M' : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)}
    (h : ∀ i, IsIso (reductionMap T M i)) (h' : ∀ i, IsIso (reductionMap T M' i)) (g : M ⟶ M') :
    (extendSystem T).map ((limitModules T).map g) ≫ (sw326_16_counit T M' h').hom =
      (sw326_16_counit T M h).hom ≫ g := by
  refine PresheafOfModules.Hom.ext (funext fun i => extend_hom_ext fun x => ?_)
  exact (congrArg (reductionMap T M' i)
    (extend_map_unit (limit.π T i).hom ((limitModules T).map g) x)).trans
    ((reductionMap_unit T M' i _).trans
      ((limMap_π_apply ((limitAction T).presheaf.map g) i x).trans
        (congrArg (g.app i) (reductionMap_unit T M i x).symm)))

end Elements

section Effective
open ModuleCat

/-- The tower `n ↦ B^{n,n}` on the diagonal `m = r`. -/
@[expose] def diagonalTower (T : (ℕ+ × ℕ+)ᵒᵖ ⥤ CommRingCat.{u}) : ℕ+ᵒᵖ ⥤ CommRingCat.{u} :=
  (Functor.diag ℕ+).op ⋙ T

variable (T : (ℕ+ × ℕ+)ᵒᵖ ⥤ CommRingCat.{u})
variable (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat))

private def sw326_16_diag : ModuleSystem (diagonalTower T) :=
  (PresheafOfModules.pushforward₀OfCommRingCat (Functor.diag ℕ+) T).obj M

private theorem sw326_16_diag_cartesian (hM : ADIV.FiniteCartesian T M) :
    ADIV.FiniteCartesian (diagonalTower T) (sw326_16_diag T M) :=
  ⟨fun i => hM.1 ((Functor.diag ℕ+).op.obj i), fun g =>
    (ADIV.chartPullback_pushforward₀ T (Functor.diag ℕ+) M g).symm ▸
      hM.2 ((Functor.diag ℕ+).op.map g)⟩

/-- The limit over the diagonal. -/
private theorem sw326_16_ring_equiv :
    ∃ ρ : (limit T : CommRingCat.{u}) ≃+* (limit (diagonalTower T) : CommRingCat.{u}),
      ∀ n x, (limit.π (diagonalTower T) n).hom (ρ x) =
        (limit.π T ((Functor.diag ℕ+).op.obj n)).hom x := by
  have : (Functor.diag ℕ+).op.Initial := Functor.initial_op_of_final _
  let e : limit T ≅ limit (diagonalTower T) := @asIso _ _ _ _ (limit.pre T (Functor.diag ℕ+).op)
    (Functor.Initial.limit_pre_isIso (G := T) (Functor.diag ℕ+).op)
  exact ⟨e.commRingCatIsoToRingEquiv, fun n x =>
    ConcreteCategory.congr_hom (limit.pre_π T (Functor.diag ℕ+).op n) x⟩

private theorem sw326_16_mod_equiv :
    ∃ lam : (limitModules T).obj M ≃
        (limitModule (diagonalTower T)).obj (sw326_16_diag T M),
      ∀ n x, limit.π ((towerAction (diagonalTower T)).presheaf.obj (sw326_16_diag T M)) n (lam x) =
        limitProjection T M ((Functor.diag ℕ+).op.obj n) x := by
  have : (Functor.diag ℕ+).op.Initial := Functor.initial_op_of_final _
  let D := (limitAction T).presheaf.obj M
  let D' := (towerAction (diagonalTower T)).presheaf.obj (sw326_16_diag T M)
  let e := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat (limit T : CommRingCat.{u}))) (limit.isLimit D))
  let e' := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat (limit (diagonalTower T) : CommRingCat.{u})))
      (limit.isLimit D'))
  let t : (D ⋙ forget _).sections ≃ (D' ⋙ forget _).sections :=
    (Functor.diag ℕ+).op.sectionsEquivOfInitial (D ⋙ forget _)
  refine ⟨(e.trans t).trans e'.symm, fun n x => ?_⟩
  exact congrArg (fun z : (D' ⋙ forget _).sections => z.val n) (e'.apply_symm_apply (t (e x)))

private theorem sw326_16_effective (h₁ : SurjectiveTransitions (diagonalTower T))
    (h₂ : ∀ r : ℕ+, ∀ x ∈ RingHom.ker
      ((diagonalTower T).map (homOfLE (one_le : 1 ≤ r)).op).hom, IsNilpotent x)
    (hM : compatibleSystems T M) :
    finiteProjective _ ((limitModules T).obj M) ∧ ∀ i, IsIso (reductionMap T M i) := by
  let R := diagonalTower T
  let M' : ModuleSystem R := sw326_16_diag T M
  have hM' : ADIV.FiniteCartesian R M' := sw326_16_diag_cartesian T M hM
  obtain ⟨hfp, hred⟩ := limitModule_finiteProjective R h₁ M'
    ⟨hM', boundedGenerators_of_nil R h₁ h₂ M' hM'⟩
  obtain ⟨d, v', s', hs'⟩ := sw326_16_split _ hfp
  obtain ⟨ρ, hρ⟩ := sw326_16_ring_equiv T
  obtain ⟨lam, hlam⟩ := sw326_16_mod_equiv T M
  let D' := (towerAction R).presheaf.obj M'
  have hext (x y : (limitModule R).obj M') (h : ∀ n, limit.π D' n x = limit.π D' n y) : x = y :=
    (Types.isLimitEquivSections (isLimitOfPreserves
      (forget (ModuleCat (limit R : CommRingCat.{u}))) (limit.isLimit D'))).injective
        (Subtype.ext (funext h))
  have hadd (x y) : lam (x + y) = lam x + lam y := hext _ _ fun n =>
    ((hlam n (x + y)).trans (((limitProjection T M _).hom.map_add x y).trans
      (congrArg₂ (· + ·) (hlam n x).symm (hlam n y).symm))).trans
        ((limit.π D' n).hom.map_add (lam x) (lam y)).symm
  have hsmul (b : (limit T : CommRingCat.{u})) (x) : lam (b • x) = ρ b • lam x := by
    refine hext _ _ fun n => ?_
    refine (hlam n (b • x)).trans ((sw326_16_proj_smul T M _ b x).trans ?_)
    refine Eq.trans ?_ ((limit.π D' n).hom.map_smul (ρ b) (lam x)).symm
    exact congrArg₂ (fun (c : R.obj n) (y : M'.obj n) => c • y) (hρ n b).symm (hlam n x).symm
  let lamA : (limitModules T).obj M ≃+ (limitModule R).obj M' := { lam with map_add' := hadd }
  let v (a : Fin d) : (limitModules T).obj M := lam.symm (v' a)
  let s : (limitModules T).obj M →ₗ[(limit T : CommRingCat.{u})]
      (Fin d → (limit T : CommRingCat.{u})) :=
    { toFun := fun x a => ρ.symm (s' (lam x) a)
      map_add' := fun x y => funext fun a => by
        rw [hadd, map_add, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := fun b x => funext fun a => by
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, ρ.symm_apply_apply]
        rfl }
  have hs : (Fintype.linearCombination (limit T : CommRingCat.{u}) v).comp s = LinearMap.id := by
    refine LinearMap.ext fun x => lam.injective (Eq.trans ?_ (LinearMap.congr_fun hs' (lam x)))
    change lamA (Fintype.linearCombination (limit T : CommRingCat.{u}) v (s x)) =
      Fintype.linearCombination (limit R : CommRingCat.{u}) v' (s' (lam x))
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => (hsmul _ _).trans ?_
    exact congrArg₂ (fun (c : (limit R : CommRingCat.{u})) y => c • y)
      (ρ.apply_symm_apply _) (lam.apply_symm_apply _)
  refine ⟨sw326_16_of_split ((limitModules T).obj M) v s hs, fun i => ?_⟩
  let n : ℕ+ := max i.unop.1 i.unop.2
  let g : (Functor.diag ℕ+).op.obj (op n) ⟶ i :=
    Quiver.Hom.op (X := i.unop) (Y := (n, n))
      (homOfLE (le_max_left _ _), homOfLE (le_max_right _ _))
  obtain ⟨l₁, hl₁, hc₁⟩ := sw326_16_push (limit.π R (op n)).hom (limitReduction R M' (op n))
    (hred (op n)) v' s' hs'
  obtain ⟨l₂, hl₂, hc₂⟩ := sw326_16_push (T.map g).hom (ADIV.chartPullback T M g) (hM.2 g) _ l₁ hl₁
  have hproj (y : (limitModule R).obj M') :
      limitReduction R M' (op n)
        ((extendRestrictScalarsAdj (limit.π R (op n)).hom).unit.app _ y) =
          limit.π D' (op n) y :=
    ConcreteCategory.congr_hom
      (((extendRestrictScalarsAdj (limit.π R (op n)).hom).homEquiv _ _).apply_symm_apply
        (limit.π D' (op n))) y
  have hfac (x : (limitModules T).obj M) :
      reductionMap T M i ((extendRestrictScalarsAdj (limit.π T i).hom).unit.app _ x) =
        ADIV.chartPullback T M g ((extendRestrictScalarsAdj (T.map g).hom).unit.app _
          (limitReduction R M' (op n)
            ((extendRestrictScalarsAdj (limit.π R (op n)).hom).unit.app _ (lam x)))) := by
    refine (reductionMap_unit T M i x).trans ((sw326_16_proj_map T M g x).symm.trans ?_)
    refine Eq.trans ?_ (ADIV.chartPullback_one_tmul T M g _).symm
    exact congrArg (M.map g) ((hlam (op n) x).symm.trans (hproj (lam x)).symm)
  refine sw326_16_iso (limit.π T i).hom (reductionMap T M i) v _ s l₂ hs hl₂ (fun a => ?_)
    fun x a => ?_
  · refine (hfac (v a)).trans ?_
    rw [show lam (v a) = v' a from lam.apply_symm_apply _]
  · refine Eq.trans ?_ (congrArg (fun y => l₂ y a) (hfac x).symm)
    refine Eq.trans ?_ (hc₂ _ a).symm
    refine Eq.trans ?_ (congrArg (T.map g).hom (hc₁ (lam x) a).symm)
    refine (limit.w_apply T g (ρ.symm (s' (lam x) a))).symm.trans (congrArg (T.map g).hom ?_)
    exact (hρ (op n) _).symm.trans (congrArg (limit.π R (op n)).hom (ρ.apply_symm_apply _))

end Effective

end Modules

/-! ### The rings `B^{m,r}_{U,V,a}` and `ℰ^a_c` -/

section Charts

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The ring
`B^{m,r}_{U,V,a} = B^a_{U,V,r}/I^m B^a_{U,V,r}` of Equation (II.3.3.2.3), p. 179, for a chart
`c = (U, V)`, a degree `a` and `m, r ≥ 1`. -/
@[expose] def truncation (C : Chart f) (a : ℕ) (m r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (C.Level N k a r ⧸ (G.I ^ m.val).map (algebraMap A (C.Level N k a r)))

/-- The map from the Adams algebra `F^a_{U,V}` onto `B^{m,r}_{U,V,a}`. -/
@[expose] def truncationMk (C : Chart f) (a : ℕ) (m r : ℕ+) :
    ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a) →+* truncation N k C a m r :=
  (Ideal.Quotient.mk ((G.I ^ m.val).map (algebraMap A (C.Level N k a r)))).comp
    (Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r))

/-- The map from the Adams algebra onto `B^{m,r}_{U,V,a}` is surjective. -/
theorem truncationMk_surjective (C : Chart f) (a : ℕ) (m r : ℕ+) :
    Function.Surjective (truncationMk N k C a m r) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

/-- `B^{m,r}_{U,V,a} = F^a_{U,V}/(I^m F^a_{U,V} + G_r)`, as in Equation (II.3.3.2.3), p. 179. -/
theorem truncationMk_ker (C : Chart f) (a : ℕ) (m r : ℕ+) :
    RingHom.ker (truncationMk N k C a m r) =
      (G.I ^ m.val).map (algebraMap A
        (ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a))) ⊔
          N.factorialLevel k (C.ideal_le_kernel a) r := by
  let F := ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a)
  let L := N.factorialLevel k (C.ideal_le_kernel a) r
  have h : (G.I ^ m.val).map (algebraMap A (F ⧸ L)) =
      ((G.I ^ m.val).map (algebraMap A F)).map (Ideal.Quotient.mk L) := by
    rw [Ideal.map_map]
    rfl
  refine (RingHom.comap_ker _ _).symm.trans ?_
  refine (congrArg (Ideal.comap (Ideal.Quotient.mk L)) (Ideal.mk_ker.trans h)).trans ?_
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The transition map
`B^{m,r}_{U,V,a} → B^{m',r'}_{U,V,a}` for `m' ≤ m` and `r' ≤ r`, induced by the reduction
`B^a_{U,V,r} → B^a_{U,V,r'}`. -/
@[expose] def truncationMap (C : Chart f) (a : ℕ) {m m' r r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    truncation N k C a m r ⟶ truncation N k C a m' r' :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _
    (Chart.levelMap N k (𝟙 C) (𝟙 (SimplexCategory.mk a)) hr).hom (by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
      rw [AlgHom.commutes]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right hm hx)))

/-- The transition maps carry the class of a fraction to its class. -/
theorem truncationMap_mk (C : Chart f) (a : ℕ) {m m' r r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r)
    (x : ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a)) :
    (truncationMap N k C a hm hr).hom (truncationMk N k C a m r x) =
      truncationMk N k C a m' r' x := by
  refine congrArg (Ideal.Quotient.mk _) ((Chart.levelMap_mk N k _ _ hr x).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a)) x.val

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The tower of the rings `B^{m,r}_{U,V,a}` of a fixed
chart `c = (U, V)` and degree `a`, indexed by all pairs `(m, r)` with `m, r ≥ 1`. -/
@[expose] def chartTower (C : Chart f) (a : ℕ) : (ℕ+ × ℕ+)ᵒᵖ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (truncation N k C a i.unop.1 i.unop.2)
  map g := CommRingCat.ofHom
    (truncationMap N k C a (leOfHom g.unop.1) (leOfHom g.unop.2)).hom.toRingHom
  map_id i := CommRingCat.hom_ext (RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := truncationMk_surjective N k C a _ _ x
    exact truncationMap_mk N k C a le_rfl le_rfl x)
  map_comp g h := CommRingCat.hom_ext (RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := truncationMk_surjective N k C a _ _ x
    refine (truncationMap_mk N k C a (leOfHom (g ≫ h).unop.1) (leOfHom (g ≫ h).unop.2) x).trans
      (Eq.symm ?_)
    exact (congrArg (truncationMap N k C a (leOfHom h.unop.1) (leOfHom h.unop.2)).hom
      (truncationMap_mk N k C a (leOfHom g.unop.1) (leOfHom g.unop.2) x)).trans
        (truncationMap_mk N k C a (leOfHom h.unop.1) (leOfHom h.unop.2) x))

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The ring `ℰ^a_c`: "We denote by `ℰ^a_c` the inverse
limit of these rings over `m, r`". -/
@[expose] def completedRing (C : Chart f) (a : ℕ) : CommRingCat.{u} := limit (chartTower N k C a)

/-- The projection `ℰ^a_c → B^{m,r}_{U,V,a}`. -/
@[expose] def completedProjection (C : Chart f) (a : ℕ) (m r : ℕ+) :
    completedRing N k C a →+* truncation N k C a m r :=
  (limit.π (chartTower N k C a) (op (m, r))).hom

/-- Characterization of `ℰ^a_c`: compatible families of elements of the `B^{m,r}_{U,V,a}` are the
elements of `ℰ^a_c`. -/
theorem completedRing_existsUnique (C : Chart f) (a : ℕ) (c : ∀ m r : ℕ+, truncation N k C a m r)
    (hc : ∀ {m m' r r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r),
      (truncationMap N k C a hm hr).hom (c m r) = c m' r') :
    ∃! x : completedRing N k C a, ∀ m r, completedProjection N k C a m r x = c m r := by
  obtain ⟨x, hx⟩ := sw326_16_ring_lift (chartTower N k C a) (fun i => c i.unop.1 i.unop.2)
    fun g => hc (leOfHom g.unop.1) (leOfHom g.unop.2)
  refine ⟨x, fun m r => hx (op (m, r)), fun y hy => ?_⟩
  exact sw326_16_ring_ext (chartTower N k C a) _ _ fun i =>
    (hy i.unop.1 i.unop.2).trans (hx i).symm

/-! ### The augmentation `B^{m,r}_{U,V,a} → R` -/

private theorem sw326_16_chart [Smooth f] (C : Chart f) (a : ℕ) :
    (∃ ε : ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a) →+* C.U.left.unop,
      (∀ x, ε (algebraMap (MvPolynomial (C.Variables a) A) _ x) = C.evaluation a x) ∧
      (∀ m r : ℕ+, RingHom.ker (truncationMk N k C a m r) ≤ RingHom.ker ε) ∧
      (G.IsICrystalline → ∀ m r : ℕ+, ∀ y ∈ RingHom.ker ε, ∃ n : ℕ,
        y ^ n ∈ RingHom.ker (truncationMk N k C a m r))) ∧
    ∀ g₁ g₂ : ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a) →+* C.U.left.unop,
      (∀ x, g₁ (algebraMap (MvPolynomial (C.Variables a) A) _ x) = C.evaluation a x) →
      (∀ x, g₂ (algebraMap (MvPolynomial (C.Variables a) A) _ x) = C.evaluation a x) →
        g₁ = g₂ := by
  have hsm : (chartScalars f C.U).Smooth := by
    have : Etale C.U.hom := C.U.prop
    have h : Smooth (Spec.map (CommRingCat.ofHom (chartScalars f C.U))) := by
      rw [chartScalars_map]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  let _ : Algebra (A ⧸ G.I) C.U.left.unop := (chartScalars f C.U).toAlgebra
  let U₀ : ADIV.AllOrders.Presentation G C.U.left.unop (C.Variables a) :=
    { finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
      gen := fun i => i.2.val
      adjoin := by
        rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
        intro y _
        obtain ⟨z, hz⟩ := C.generates y
        refine ⟨MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables a)) z, ?_⟩
        exact (MvPolynomial.eval₂Hom_rename (chartScalars f C.U)
          (fun v : C.V => ((0, v) : C.Variables a)) (fun i => i.2.val) z).trans hz
      smooth := hsm }
  have hker (m r : ℕ+) : RingHom.ker (truncationMk N k C a m r) =
      (G.I ^ m.val).map (algebraMap A
        (ADIV.AllOrders.adams N (C.Variables a) k U₀.K)) ⊔ U₀.weighted N k r.val :=
    (truncationMk_ker N k C a m r).trans
      (congrArg _ (U₀.weighted_eq_factorialLevel N k r).symm)
  obtain ⟨ε, h₁, h₂, h₃⟩ := sw326_16_core U₀ N k
  exact ⟨⟨ε, h₁, fun m r => (hker m r).le.trans (h₂ m r), fun hc m r y hy =>
    (h₃ hc m r y hy).imp fun _ hn => (hker m r).ge hn⟩, sw326_16_ext U₀ N k⟩

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Evaluation on the diagonal extends uniquely to a ring
map `B^{m,r}_{U,V,a} → R`, `R = Γ(U, O_U)`. -/
theorem augmentation_existsUnique [Smooth f] (C : Chart f) (a : ℕ) (m r : ℕ+) :
    ∃! ε : truncation N k C a m r →+* C.U.left.unop, ∀ x : MvPolynomial (C.Variables a) A,
      ε (truncationMk N k C a m r (algebraMap _ _ x)) = C.evaluation a x := by
  obtain ⟨⟨ε, h₁, h₂, -⟩, hu⟩ := sw326_16_chart N k C a
  have hs := truncationMk_surjective N k C a m r
  let e := (truncationMk N k C a m r).liftOfSurjective hs ⟨ε, h₂ m r⟩
  have he (y) : e (truncationMk N k C a m r y) = ε y :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨ε, h₂ m r⟩ y
  refine ⟨e, fun x => (he _).trans (h₁ x), fun e' he' => ?_⟩
  have h := hu (e'.comp (truncationMk N k C a m r)) (e.comp (truncationMk N k C a m r)) he'
    fun x => (he _).trans (h₁ x)
  exact RingHom.ext fun y => by
    obtain ⟨y, rfl⟩ := hs y
    exact RingHom.congr_fun h y

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The map `B^{m,r}_{U,V,a} → R` of the lemma, for
`c = (Spec R, V)`: the unique ring map with `T_{j,v} ↦ v`. -/
def augmentation [Smooth f] (C : Chart f) (a : ℕ) (m r : ℕ+) :
    truncation N k C a m r →+* C.U.left.unop :=
  (augmentation_existsUnique N k C a m r).choose

/-- Characterizing lemma for `augmentation`: on polynomials it is evaluation on the diagonal. -/
theorem augmentation_polynomial [Smooth f] (C : Chart f) (a : ℕ) (m r : ℕ+)
    (x : MvPolynomial (C.Variables a) A) :
    augmentation N k C a m r (truncationMk N k C a m r (algebraMap _ _ x)) = C.evaluation a x :=
  (augmentation_existsUnique N k C a m r).choose_spec.1 x

/-- The augmentation is the only ring map extending evaluation on the diagonal. -/
theorem augmentation_unique [Smooth f] (C : Chart f) (a : ℕ) (m r : ℕ+)
    (ε : truncation N k C a m r →+* C.U.left.unop)
    (h : ∀ x : MvPolynomial (C.Variables a) A,
      ε (truncationMk N k C a m r (algebraMap _ _ x)) = C.evaluation a x) :
    ε = augmentation N k C a m r :=
  (augmentation_existsUnique N k C a m r).choose_spec.2 ε h

/-- The augmentations are compatible with the transition maps. -/
theorem augmentation_truncationMap [Smooth f] (C : Chart f) (a : ℕ) {m m' r r' : ℕ+}
    (hm : m' ≤ m) (hr : r' ≤ r) (x : truncation N k C a m r) :
    augmentation N k C a m' r' ((truncationMap N k C a hm hr).hom x) =
      augmentation N k C a m r x := by
  refine RingHom.congr_fun (augmentation_unique N k C a m r
    ((augmentation N k C a m' r').comp (truncationMap N k C a hm hr).hom.toRingHom) fun y => ?_) x
  exact (congrArg (augmentation N k C a m' r') (truncationMap_mk N k C a hm hr _)).trans
    (augmentation_polynomial N k C a m' r' y)

/-- The augmentation is surjective, since `V` generates `R`. -/
theorem augmentation_surjective [Smooth f] (C : Chart f) (a : ℕ) (m r : ℕ+) :
    Function.Surjective (augmentation N k C a m r) := by
  intro y
  obtain ⟨z, hz⟩ := C.generates y
  obtain ⟨w, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  let p : MvPolynomial (C.Variables a) A :=
    MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables a)) w
  refine ⟨truncationMk N k C a m r (algebraMap _ _ p), ?_⟩
  refine (augmentation_polynomial N k C a m r p).trans ?_
  exact (MvPolynomial.eval₂Hom_rename ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I))
    (fun v : C.V => ((0, v) : C.Variables a)) (fun i => i.2.val) w).trans
    ((MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm.trans hz)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. First clause: "For a fixed `c = (Spec(R), V)` and `a`
the kernel of the map `B^{m,r}_{U,V,a} → R` is nil." Here the base is a normalized `I`-crystalline
global prism, not assumed `I`-complete, `X` is smooth over `A₀`, and `m, r ≥ 1` are arbitrary. -/
theorem augmentation_ker_nil [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ)
    (m r : ℕ+) : ∀ x ∈ RingHom.ker (augmentation N k C a m r), IsNilpotent x := by
  obtain ⟨⟨ε, h₁, h₂, h₃⟩, hu⟩ := sw326_16_chart N k C a
  intro x hx
  obtain ⟨y, rfl⟩ := truncationMk_surjective N k C a m r x
  have h : (augmentation N k C a m r).comp (truncationMk N k C a m r) = ε :=
    hu _ _ (augmentation_polynomial N k C a m r) h₁
  obtain ⟨n, hn⟩ := h₃ hc m r y ((RingHom.congr_fun h y).symm.trans hx)
  exact ⟨n, (map_pow (truncationMk N k C a m r) y n).symm.trans hn⟩

/-! ### Compatible systems and the passage to the limit -/

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Compatible systems of finite projective modules over
the rings `B^{m,r}_{U,V,a}`: modules `N_{m,r}`, for all `m, r ≥ 1`, with transition maps which
induce isomorphisms `B^{m',r'} ⊗ N_{m,r} ≃ N_{m',r'}` for `m' ≤ m`, `r' ≤ r`. No bound on the
numbers of generators is imposed. -/
@[expose] def chartSystems (C : Chart f) (a : ℕ) :
    ObjectProperty (PresheafOfModules.{u} (chartTower N k C a ⋙ forget₂ CommRingCat RingCat)) :=
  compatibleSystems (chartTower N k C a)

private theorem sw326_16_diagonal_surjective (C : Chart f) (a : ℕ) :
    SurjectiveTransitions (diagonalTower (chartTower N k C a)) := by
  intro r x
  obtain ⟨x, rfl⟩ := truncationMk_surjective N k C a _ _ x
  exact ⟨truncationMk N k C a _ _ x, truncationMap_mk N k C a (PNat.lt_add_right r 1).le
    (PNat.lt_add_right r 1).le x⟩

private theorem sw326_16_diagonal_nil [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ) :
    ∀ r : ℕ+, ∀ x ∈ RingHom.ker
      ((diagonalTower (chartTower N k C a)).map (homOfLE (one_le : 1 ≤ r)).op).hom,
      IsNilpotent x := by
  intro r x hx
  refine augmentation_ker_nil N k hc C a r r x ?_
  refine (augmentation_truncationMap N k C a (one_le : 1 ≤ r) (one_le : 1 ≤ r) x).symm.trans ?_
  exact (congrArg (augmentation N k C a 1 1) hx).trans (map_zero _)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. "The inverse limit is finite projective": for every
compatible system the limit `lim_{m,r} N_{m,r}` is a finite projective `ℰ^a_c`-module. -/
theorem limit_finiteProjective [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ)
    (M : PresheafOfModules.{u} (chartTower N k C a ⋙ forget₂ CommRingCat RingCat))
    (hM : chartSystems N k C a M) :
    finiteProjective (completedRing N k C a) ((limitModules (chartTower N k C a)).obj M) :=
  (sw326_16_effective (chartTower N k C a) M (sw326_16_diagonal_surjective N k C a)
    (sw326_16_diagonal_nil N k hc C a) hM).1

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. "Its reductions recover the given system": for every
compatible system and all `m, r` the map `B^{m,r} ⊗_ℰ lim N → N_{m,r}` is an isomorphism. -/
theorem reductionMap_isIso [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ)
    (M : PresheafOfModules.{u} (chartTower N k C a ⋙ forget₂ CommRingCat RingCat))
    (hM : chartSystems N k C a M) (m r : ℕ+) :
    IsIso (reductionMap (chartTower N k C a) M (op (m, r))) :=
  (sw326_16_effective (chartTower N k C a) M (sw326_16_diagonal_surjective N k C a)
    (sw326_16_diagonal_nil N k hc C a) hM).2 _

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. "Passage to the inverse limit": the functor
`(N_{m,r}) ↦ lim_{m,r} N_{m,r}` from compatible systems of finite projective modules over the rings
`B^{m,r}_{U,V,a}` to finite projective `ℰ^a_c`-modules. -/
@[expose] def passageToLimit [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ) :
    (chartSystems N k C a).FullSubcategory ⥤
      (finiteProjective (completedRing N k C a)).FullSubcategory :=
  (finiteProjective (completedRing N k C a)).lift
    ((chartSystems N k C a).ι ⋙ limitModules (chartTower N k C a))
    fun M => limit_finiteProjective N k hc C a M.obj M.property

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Extension of scalars `L ↦ (B^{m,r} ⊗_ℰ L)_{m,r}`, from
finite projective `ℰ^a_c`-modules to compatible systems. -/
@[expose] def scalarExtension (C : Chart f) (a : ℕ) :
    (finiteProjective (completedRing N k C a)).FullSubcategory ⥤
      (chartSystems N k C a).FullSubcategory :=
  (chartSystems N k C a).lift
    ((finiteProjective (completedRing N k C a)).ι ⋙ extendSystem (chartTower N k C a))
    fun L => extendSystem_compatible (chartTower N k C a) L.obj L.property

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The equivalence of the second clause with both
functors and both comparison maps named: scalar extension and passage to the limit are
quasi-inverse, by `limitUnit : L → lim (B^{m,r} ⊗ L)` and
`reductionMap : B^{m,r} ⊗ lim N → N_{m,r}`. -/
theorem effectivity [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ) :
    ∃ e : (finiteProjective (completedRing N k C a)).FullSubcategory ≌
        (chartSystems N k C a).FullSubcategory,
      e.functor = scalarExtension N k C a ∧ e.inverse = passageToLimit N k hc C a ∧
      (∀ L : (finiteProjective (completedRing N k C a)).FullSubcategory,
        IsIso (limitUnit (chartTower N k C a) L.obj)) ∧
      ∀ (M : (chartSystems N k C a).FullSubcategory) (m r : ℕ+),
        IsIso (reductionMap (chartTower N k C a) M.obj (op (m, r))) := by
  let T := chartTower N k C a
  let P := finiteProjective (completedRing N k C a)
  let Q := chartSystems N k C a
  have hu (L : P.FullSubcategory) : IsIso (limitUnit T L.obj) :=
    limitUnit_isIso T L.obj L.property
  have hr (M : Q.FullSubcategory) (i) : IsIso (reductionMap T M.obj i) :=
    reductionMap_isIso N k hc C a M.obj M.property i.unop.1 i.unop.2
  let η : 𝟭 P.FullSubcategory ≅ scalarExtension N k C a ⋙ passageToLimit N k hc C a :=
    NatIso.ofComponents (fun L => P.isoMk (@asIso _ _ _ _ (limitUnit T L.obj) (hu L)))
      fun g => P.hom_ext (sw326_16_unit_natural T g.hom)
  let ε : passageToLimit N k hc C a ⋙ scalarExtension N k C a ≅ 𝟭 Q.FullSubcategory :=
    NatIso.ofComponents (fun M => Q.isoMk (sw326_16_counit T M.obj (hr M)))
      fun {M M'} g => Q.hom_ext (sw326_16_counit_natural T (hr M) (hr M') g.hom)
  exact ⟨CategoryTheory.Equivalence.mk _ _ η ε, rfl, rfl, hu, fun M m r => hr M (op (m, r))⟩

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Second clause: "Passage to the inverse limit
identifies compatible systems of finite projective modules over these rings with finite projective
modules over `ℰ^a_c`." For a fixed chart `c` and degree `a`, the functor `(N_{m,r}) ↦ lim_{m,r}
N_{m,r}` on systems indexed by all pairs `(m, r)` is an equivalence of categories. The base is a
normalized `I`-crystalline global prism, not assumed `I`-complete, and `X` is smooth over `A₀`. -/
theorem passageToLimit_isEquivalence [Smooth f] (hc : G.IsICrystalline) (C : Chart f) (a : ℕ) :
    (passageToLimit N k hc C a).IsEquivalence := by
  obtain ⟨e, -, h, -⟩ := effectivity N k hc C a
  exact h ▸ e.isEquivalence_inverse

end Charts

/-! ### Non-vacuity -/

section Witness
open Polynomial
open scoped TensorProduct

/-- A ring map carrying `K` into `I` detects the vanishing of rational jets along `K` modulo `Iⁿ`,
if `A/Iⁿ` is torsion-free. -/
private theorem sw326_16_jet {P A : Type u} [CommRing P] [CommRing A] {K : Ideal P} {I : Ideal A}
    (θ : P →+* A) (hK : K ≤ I.comap θ) (n : ℕ) [IsAddTorsionFree (A ⧸ I ^ n)] (x : P)
    (h : (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (K ^ n) x = 0) : θ x ∈ I ^ n := by
  have hp : K ^ n ≤ (I ^ n).comap θ := (Ideal.pow_right_mono hK n).trans (Ideal.le_comap_pow _ _)
  let q : (P ⧸ K ^ n) →+* A ⧸ I ^ n := Ideal.quotientMap _ θ hp
  let Q := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q.toIntAlgHom
  have h' : (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (I ^ n) (θ x) = 0 :=
    ((Algebra.TensorProduct.map_tmul (AlgHom.id ℤ ℚ) q.toIntAlgHom 1
      (Ideal.Quotient.mk (K ^ n) x)).symm.trans (congrArg Q h)).trans (map_zero Q)
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (ADIV.AllOrders.rational_includeRight_injective (A ⧸ I ^ n) (h'.trans (map_zero _).symm))

/-- If `R = A/I`, an element of `A` outside `I²` has nonzero class in `B^{2,2}_{U,V,a}`. -/
private theorem sw326_16_class_ne {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) (C : Chart f) (hb : Function.Bijective (chartScalars f C.U))
    (a : ℕ) (h : A) (hI : h ∉ G.I ^ 2) :
    truncationMk N k C a 2 2 (algebraMap (MvPolynomial (C.Variables a) A) _ (MvPolynomial.C h)) ≠
      0 := by
  intro h0
  let P := MvPolynomial (C.Variables a) A
  let φ : A →+* C.U.left.unop := (chartScalars f C.U).comp (Ideal.Quotient.mk G.I)
  have hφ : Function.Surjective φ := hb.2.comp Ideal.Quotient.mk_surjective
  choose c hc using fun i : C.Variables a => hφ i.2.val
  let θ : P →+* A := MvPolynomial.eval₂Hom (RingHom.id A) c
  have hθ : φ.comp θ = C.evaluation a := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) fun i => ?_
    · simp only [θ, φ, Chart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        RingHom.id_apply]
    · simp only [θ, Chart.evaluation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hc]
  have hK : C.kernel a ≤ G.I.comap θ := fun x hx => by
    have h1 : φ (θ x) = 0 := (RingHom.congr_fun hθ x).trans hx
    exact Ideal.mem_comap.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp (hb.1 (h1.trans (map_zero _).symm)))
  have hjet : RingHom.ker (truncationMk N k C a 2 2) ≤ N.orderIdeal k (C.ideal_le_kernel a) 2 := by
    rw [truncationMk_ker]
    refine sup_le ?_ Ideal.mul_le_right
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ADIV.AllOrders.Normalized.mem_orderIdeal_iff]
    have hx' : algebraMap A P x ∈ C.kernel a ^ (2 : ℕ+).val :=
      Ideal.pow_right_mono (C.ideal_le_kernel a) 2 (by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx)
    refine (N.evaluateJet_algebraMap (C.ideal_le_kernel a) 2 (algebraMap A P x)).trans ?_
    rw [ADIV.AllOrders.rationalJet_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx',
      TensorProduct.tmul_zero]
  have h1 := (N.mem_orderIdeal_iff k (C.ideal_le_kernel a) 2 _).mp (hjet h0)
  have h2 : ADIV.AllOrders.rationalJet (C.kernel a) 2 (MvPolynomial.C h) = 0 :=
    (N.evaluateJet_algebraMap (C.ideal_le_kernel a) 2 _).symm.trans h1
  have := ADIV.CompletionBridge.quotPow_torsionFree N 2
  have h3 := sw326_16_jet θ hK 2 (MvPolynomial.C h) h2
  rw [show θ (MvPolynomial.C h) = h from MvPolynomial.eval₂Hom_C (RingHom.id A) c h] at h3
  exact hI h3

/-- Joint non-vacuity witness for Lemma II.3.4.1.2, p. 182, on the cyclotomic prism `A = ℤ[q]`,
`I = (q - 1)`, with a chart of `X = Spec A₀`. All hypotheses hold together, the base is not
`I`-complete, and `R ≠ 0`. For both choices of the Adams algebra and every degree `a` the kernel of
`B^{2,2}_{U,V,a} → R` is nonzero (it contains `q - 1`), the ring `ℰ^a_c` is nonzero, and the unit
system is a compatible system of finite projective modules with nonzero limit. -/
theorem witness :
    ∃ (G : ADIV.AllOrders.Prism ℤ[X]) (N : ADIV.AllOrders.Normalized G) (S : Scheme)
      (f : S ⟶ Spec (CommRingCat.of (ℤ[X] ⧸ G.I))) (_ : Smooth f) (C : Chart f),
      G.IsICrystalline ∧ G.I = Ideal.span {X - 1} ∧ ¬ IsAdicComplete G.I ℤ[X] ∧
      Nontrivial C.U.left.unop ∧ ∀ (k : ADIV.AllOrders.Choice) (a : ℕ),
        (∃ x ∈ RingHom.ker (augmentation N k C a 2 2), x ≠ 0) ∧
        Nontrivial (completedRing N k C a) ∧
        chartSystems N k C a (PresheafOfModules.unit _) ∧
        Nontrivial ((limitModules (chartTower N k C a)).obj (PresheafOfModules.unit _)) := by
  obtain ⟨G, hJ, -, ⟨N⟩⟩ := exists_cyclotomicPrism
  have hI : G.I = Ideal.span {(X - 1 : ℤ[X])} := by rw [← G.J_one, hJ, cyclotomic_one]
  let B := CommRingCat.of (ℤ[X] ⧸ G.I)
  obtain ⟨C, hC⟩ := exists_chart (f := 𝟙 (Spec B)) (AffineEtale.whole B)
  have hev (p : ℤ[X]) (hp : p ∈ G.I) : p.eval 1 = 0 := by
    rw [hI, Ideal.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul]
  have hb : Function.Bijective (chartScalars (𝟙 (Spec B)) C.U) := by
    have h1 : IsIso C.U.hom := by
      rw [hC]
      exact inferInstanceAs (IsIso (𝟙 (Spec B)))
    have h2 : IsIso (Spec.map (CommRingCat.ofHom (chartScalars (𝟙 (Spec B)) C.U))) := by
      rw [chartScalars_map]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (IsIso.id _)
    exact isIso_SpecMap_iff.mp h2
  have hn : Nontrivial (ℤ[X] ⧸ G.I) := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    have := hev 1 (h ▸ Submodule.mem_top)
    rw [eval_one] at this
    exact one_ne_zero this
  have hR : Nontrivial C.U.left.unop := hb.1.nontrivial
  have hne : (X - 1 : ℤ[X]) ∉ G.I ^ 2 := by
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 : (X - 1 : ℤ[X]) * 1 = (X - 1) * ((X - 1) * c) := by
      rw [mul_one, ← mul_assoc, ← pow_two]; exact hc
    have h2 := congrArg (eval 1) (mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ)) h1)
    rw [eval_one, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul] at h2
    exact one_ne_zero h2
  have hc := ADIV.CompletionBridge.cyclotomicPrism_isICrystalline G hJ
  refine ⟨G, N, Spec B, 𝟙 _, inferInstance, C, hc, hI, ?_, hR, fun k a => ?_⟩
  · intro hcomp
    have h1 := (IsAdicComplete.le_jacobson G.I) (hI ▸ Ideal.mem_span_singleton_self _ :
      (X - 1 : ℤ[X]) ∈ G.I)
    have h2 := Ring.mem_jacobson_iff.mp h1 1
    rw [mul_one, sub_add_cancel] at h2
    exact not_isUnit_X h2
  · have hM : chartSystems N k C a (PresheafOfModules.unit _) := ADIV.finiteCartesian_unit _
    have haug : Nontrivial (completedRing N k C a) :=
      ((augmentation N k C a 1 1).comp (completedProjection N k C a 1 1)).domain_nontrivial
    refine ⟨⟨_, ?_, sw326_16_class_ne N k C hb a (X - 1) hne⟩, haug,
      hM, ?_⟩
    · refine (augmentation_polynomial N k C a 2 2 _).trans ?_
      exact C.ideal_le_kernel a (Ideal.mem_map_of_mem _ (hI ▸ Ideal.mem_span_singleton_self _))
    · by_contra hL
      rw [not_nontrivial_iff_subsingleton] at hL
      have hiso := reductionMap_isIso N k hc C a _ hM 1 1
      let T := chartTower N k C a
      let L := (limitModules T).obj (PresheafOfModules.unit _)
      have hz : 𝟙 ((ModuleCat.extendScalars (limit.π T (op (1, 1))).hom).obj L) = 0 :=
        extend_hom_ext fun x => (congrArg ((ModuleCat.extendRestrictScalarsAdj
          (limit.π T (op (1, 1))).hom).unit.app L) (Subsingleton.elim (α := L) x 0)).trans
            (map_zero ((ModuleCat.extendRestrictScalarsAdj
              (limit.π T (op (1, 1))).hom).unit.app L).hom)
      have hB : Nontrivial (truncation N k C a 1 1) :=
        (augmentation N k C a 1 1).domain_nontrivial
      obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
        (reductionMap T (PresheafOfModules.unit _) (op (1, 1)))).2
          (1 : truncation N k C a 1 1)
      have hy0 : y = 0 := ConcreteCategory.congr_hom hz y
      rw [hy0, map_zero] at hy
      exact zero_ne_one (α := truncation N k C a 1 1) hy

end Witness

end Masullo.PartII.Chapter3.EffectivityUncompleted
