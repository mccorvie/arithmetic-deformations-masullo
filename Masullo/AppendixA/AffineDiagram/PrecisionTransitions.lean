module

public import Masullo.AppendixA.AffineDiagram.LastObjectComparison
import Masullo.AppendixA.AffineDiagram.PrecisionTransitions_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–48: the canonical cochain-level precision transitions of Lemmas 4.2.8
and 4.2.10 (`D_{p,m+1} → D_{p,m}`, `W_{m+1} → W_m`, `F_{m+1}(σ) → F_m(σ)`), the compatibility of
the primewise evaluations with these transitions (`evalStep`), and the string extensions of
Lemmas 4.1.3 and 4.1.9 used by Definition 4.2.3 (`regularWithLifts`, `faceQuasiIso`).

Split from `Sec4l` to keep each file within the declaration budget. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

/-! ### Private helpers -/

section Sec4l2DpStepHelpers

/-- A map semilinear over `σ` with `σ(I) ⊆ J` sends `Iⁿ M` into `Jⁿ N`. -/
private theorem sec4l2_smul_top_le_comap {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I.map σ ≤ J) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] (f : M →ₛₗ[σ] N) (n : ℕ) :
    (I ^ n • ⊤ : Submodule A M) ≤ (J ^ n • ⊤ : Submodule B N).comap f := by
  refine Submodule.smul_le.2 fun r hr x _ ↦ ?_
  rw [Submodule.mem_comap, f.map_smulₛₗ]
  refine Submodule.smul_mem_smul (Ideal.pow_right_mono hIJ n ?_) Submodule.mem_top
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem σ hr

/-- The map of adic completions induced by a semilinear map `f` over `σ` with `σ(I) ⊆ J`: it
extends `f` through the completion maps and is continuous for the adic topologies. -/
private theorem sec4l2_exists_adicMap {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I.map σ ≤ J) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] (f : M →ₛₗ[σ] N) :
    ∃ F : AdicCompletion I M →ₛₗ[σ] AdicCompletion J N,
      (∀ y, F (AdicCompletion.of I M y) = AdicCompletion.of J N (f y)) ∧
      ∀ (x : AdicCompletion I M) (n : ℕ), x.val n = 0 → (F x).val n = 0 := by
  have h := sec4l2_smul_top_le_comap σ I J hIJ f
  have hval : ∀ (x : AdicCompletion I M) {a b : ℕ} (hab : a ≤ b),
      AdicCompletion.transitionMap J N hab
          (Submodule.mapQ (I ^ b • ⊤ : Submodule A M) (J ^ b • ⊤ : Submodule B N) f (h b)
            (x.val b)) =
        Submodule.mapQ (I ^ a • ⊤ : Submodule A M) (J ^ a • ⊤ : Submodule B N) f (h a)
          (x.val a) := by
    intro x a b hab
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
    have hx : x.val a = Submodule.Quotient.mk y := by
      rw [← x.property hab, ← hy]
      rfl
    rw [hx, ← hy]
    rfl
  refine ⟨{ toFun := fun x ↦ ⟨fun n ↦ Submodule.mapQ (I ^ n • ⊤ : Submodule A M)
              (J ^ n • ⊤ : Submodule B N) f (h n) (x.val n), fun hab ↦ hval x hab⟩
            map_add' := fun x y ↦ AdicCompletion.ext fun n ↦ by
              change Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f (h n)
                  ((x + y).val n) =
                Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f
                    (h n) (x.val n) +
                  Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f
                    (h n) (y.val n)
              rw [AdicCompletion.val_add_apply, map_add]
            map_smul' := fun c x ↦ AdicCompletion.ext fun n ↦ by
              change Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f (h n)
                  ((c • x).val n) =
                σ c • Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f
                  (h n) (x.val n)
              rw [AdicCompletion.val_smul_apply, LinearMap.map_smulₛₗ] },
    fun y ↦ AdicCompletion.ext fun n ↦ ?_,
    fun x n hx ↦ ?_⟩
  · change Submodule.mapQ (I ^ n • ⊤ : Submodule A M) (J ^ n • ⊤ : Submodule B N) f (h n)
        ((AdicCompletion.of I M y).val n) = (AdicCompletion.of J N (f y)).val n
    rw [AdicCompletion.of_apply, AdicCompletion.of_apply]
    rfl
  · exact (congrArg (Submodule.mapQ (I ^ n • ⊤ : Submodule A M)
      (J ^ n • ⊤ : Submodule B N) f (h n)) hx).trans (map_zero _)

/-- Additive maps of adic completions which agree on the image of the uncompleted module and are
both adically continuous are equal. -/
private theorem sec4l2_adic_ext {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] (G G' : AdicCompletion I M →+ AdicCompletion J N)
    (hof : ∀ y, G (AdicCompletion.of I M y) = G' (AdicCompletion.of I M y))
    (hG : ∀ (x : AdicCompletion I M) (n : ℕ), x.val n = 0 → (G x).val n = 0)
    (hG' : ∀ (x : AdicCompletion I M) (n : ℕ), x.val n = 0 → (G' x).val n = 0) : G = G' := by
  refine AddMonoidHom.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hz : (x - AdicCompletion.of I M y).val n = 0 := by
    rw [AdicCompletion.val_sub_apply, AdicCompletion.of_apply, Submodule.mkQ_apply, hy, sub_self]
  have h1 := hG _ n hz
  have h2 := hG' _ n hz
  rw [map_sub, AdicCompletion.val_sub_apply, sub_eq_zero] at h1 h2
  rw [h1, h2, hof]

/-- The induced maps of adic completions commute with the completions of linear maps commuting
with the underlying semilinear maps. -/
private theorem sec4l2_adicMap_comm {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    (I : Ideal A) (J : Ideal B) {M M' N N' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N']
    (f : M →ₛₗ[σ] N) (f' : M' →ₛₗ[σ] N') (d : M →ₗ[A] M') (e : N →ₗ[B] N')
    (hcomm : ∀ y, e (f y) = f' (d y))
    (F : AdicCompletion I M →ₛₗ[σ] AdicCompletion J N)
    (F' : AdicCompletion I M' →ₛₗ[σ] AdicCompletion J N')
    (hF : ∀ y, F (AdicCompletion.of I M y) = AdicCompletion.of J N (f y))
    (hF' : ∀ y, F' (AdicCompletion.of I M' y) = AdicCompletion.of J N' (f' y))
    (hc : ∀ (x : AdicCompletion I M) (n : ℕ), x.val n = 0 → (F x).val n = 0)
    (hc' : ∀ (x : AdicCompletion I M') (n : ℕ), x.val n = 0 → (F' x).val n = 0)
    (x : AdicCompletion I M) :
    AdicCompletion.map J e (F x) = F' (AdicCompletion.map I d x) := by
  refine DFunLike.congr_fun (sec4l2_adic_ext I J
    ((AdicCompletion.map J e).toAddMonoidHom.comp F.toAddMonoidHom)
    (F'.toAddMonoidHom.comp (AdicCompletion.map I d).toAddMonoidHom) (fun y ↦ ?_)
    (fun z n hz ↦ ?_) (fun z n hz ↦ ?_)) x
  · change AdicCompletion.map J e (F (AdicCompletion.of I M y)) =
      F' (AdicCompletion.map I d (AdicCompletion.of I M y))
    rw [hF, AdicCompletion.map_of, AdicCompletion.map_of, hF', hcomm]
  · change (AdicCompletion.map J e (F z)).val n = 0
    rw [AdicCompletion.map_val_apply, hc z n hz, map_zero]
  · refine hc' _ n ?_
    change (AdicCompletion.map I d z).val n = 0
    rw [AdicCompletion.map_val_apply, hz, map_zero]

end Sec4l2DpStepHelpers

section Sec4l2PiHelpers

/-- A limit-preserving functor: maps into the image of a product are determined by, and can be
prescribed on, the images of the projections. -/
private theorem sec4l2_existsUnique_pi {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {ι : Type} (Y : ι → C) [HasProduct Y] [PreservesLimit (Discrete.functor Y) G]
    {Z : D} (f : ∀ i, Z ⟶ G.obj (Y i)) :
    ∃! ψ : Z ⟶ G.obj (∏ᶜ Y), ∀ i, ψ ≫ G.map (Pi.π Y i) = f i := by
  have hl : IsLimit (G.mapCone (limit.cone (Discrete.functor Y))) :=
    isLimitOfPreserves G (limit.isLimit _)
  let c : Cone (Discrete.functor Y ⋙ G) :=
    { pt := Z, π := Discrete.natTrans fun j ↦ f j.as }
  refine ⟨hl.lift c, fun i ↦ hl.fac c ⟨i⟩, fun ψ hψ ↦ hl.uniq c ψ fun j ↦ hψ j.as⟩

end Sec4l2PiHelpers

section Sec4l2IsoHelpers

private theorem sec4l2_resStepDIso_conj (m : ℕ) {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (f : K ⟶ L) :
    (resStepDIso m).inv.app K ≫ (resStepD m).map (DerivedCategory.Q.map f) ≫
      (resStepDIso m).hom.app L = DerivedCategory.Q.map ((resStepZ m).map f) := by
  have h1 : (resStepD m).map (DerivedCategory.Q.map f) ≫ (resStepDIso m).hom.app L =
      (resStepDIso m).hom.app K ≫ DerivedCategory.Q.map ((resStepZ m).map f) :=
    (resStepDIso m).hom.naturality f
  rw [h1, Iso.inv_hom_id_app_assoc]

end Sec4l2IsoHelpers

section Sec4l2RatHelpers

/-- `N ⊗_ℤ ℚ` has no `ℤ`-torsion. -/
private theorem sec4l2_rat_smul_cancel {N : Type} [AddCommGroup N] (b : ℕ) (hb : b ≠ 0)
    {u v : N ⊗[ℤ] ℚ} (huv : (b : ℤ) • u = (b : ℤ) • v) : u = v := by
  have key : ∀ y : N ⊗[ℤ] ℚ,
      LinearMap.lTensor N (LinearMap.mulLeft ℤ ((b : ℚ)⁻¹)) ((b : ℤ) • y) = y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul n c =>
      rw [← TensorProduct.tmul_smul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
      congr 1
      have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hb', one_mul]
    | add y z hy hz => rw [smul_add, map_add, hy, hz]
  rw [← key u, huv, key v]

/-- Additive maps `M ⊗_ℤ ℚ → N ⊗_ℤ ℚ` agreeing on every `x ⊗ 1` are equal. -/
private theorem sec4l2_rat_ext {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f g : M ⊗[ℤ] ℚ →+ N ⊗[ℤ] ℚ}
    (hfg : ∀ x : M, f (x ⊗ₜ[ℤ] (1 : ℚ)) = g (x ⊗ₜ[ℤ] (1 : ℚ))) : f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul x c =>
    refine sec4l2_rat_smul_cancel c.den c.den_nz ?_
    have hc : ((c.den : ℤ) • (x ⊗ₜ[ℤ] c) : M ⊗[ℤ] ℚ) = c.num • (x ⊗ₜ[ℤ] (1 : ℚ)) := by
      rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul]
      congr 1
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast]
      exact Rat.den_mul_eq_num c
    rw [← map_zsmul f, ← map_zsmul g, hc, map_zsmul, map_zsmul, hfg]

/-- Rationalization of a semilinear additive map is semilinear. -/
private theorem sec4l2_rat_map_smul {R R' M N : Type} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] (f : R →+* R') (g : M →+ N)
    (hg : ∀ (c : R) (x : M), g (c • x) = f c • g x) (c : R) (t : M ⊗[ℤ] ℚ) :
    TensorProduct.map g.toIntLinearMap (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (c • t) =
      f c • TensorProduct.map g.toIntLinearMap (LinearMap.id : ℚ →ₗ[ℤ] ℚ) t := by
  induction t using TensorProduct.inductionOn with
  | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
  | tmul x q =>
    rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[ℤ] _) (hg c x)

end Sec4l2RatHelpers

section Sec4l2CoconeHelpers

open CochainComplex HomComplex

/-- A lift to the mapping cocone with zero homotopy is, degreewise, the map followed by the left
inclusion. -/
private theorem sec4l2_lift_zero_f {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (α : M ⟶ K)
    (hα : δ (-1) 0 (0 : Cochain M L (-1)) + Cochain.ofHom (α ≫ φ) = 0) (p : ℤ) :
    (mappingCocone.lift φ α 0 hα).f p = α.f p ≫ (mappingCocone.inl φ).v p p (add_zero p) := by
  have hid := mappingCocone.id_X φ p (p + -1) rfl
  calc (mappingCocone.lift φ α 0 hα).f p
      = (mappingCocone.lift φ α 0 hα).f p ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = α.f p ≫ (mappingCocone.inl φ).v p p (add_zero p) := by
        rw [← hid, Preadditive.comp_add, mappingCocone.lift_f_fst_f_assoc,
          mappingCocone.lift_f_snd_v_assoc, Cochain.zero_v, zero_comp, add_zero]

/-- The left inclusion of mapping cocones is natural for maps of cones induced by squares. -/
private theorem sec4l2_inl_map {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (p : ℤ) :
    (mappingCocone.inl φ₁).v p p (add_zero p) ≫
        ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
          (mappingCone.map φ₁ φ₂ a b comm)).f p =
      a.f p ≫ (mappingCocone.inl φ₂).v p p (add_zero p) := by
  simp [mappingCocone.inl, mappingCocone, mappingCone.map,
    Cochain.rightShift_v _ (-1) 0 (zero_add _) p p (add_zero p) (p + -1) rfl,
    shiftFunctorObjXIso]

/-- The left inclusion of mapping cocones is compatible with the comparison of the mapping cocone
of the image under an additive functor with the image of the mapping cocone. -/
private theorem sec4l2_inl_mapIso {C D : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [Category D] [Preadditive D] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p : ℤ) :
    (mappingCocone.inl ((H.mapHomologicalComplex (.up ℤ)).map φ)).v p p (add_zero p) ≫
        (((CategoryTheory.shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map
            (mappingCone.mapHomologicalComplexIso φ H).inv) ≫
          ((H.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).inv.app
            (mappingCone φ)).f p =
      H.map ((mappingCocone.inl φ).v p p (add_zero p)) := by
  simp [mappingCocone.inl, mappingCocone, mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq φ H (p + -1) p (by lia),
    Cochain.rightShift_v _ (-1) 0 (zero_add _) p p (add_zero p) (p + -1) rfl,
    shiftFunctorObjXIso]

/-- Lifts with zero homotopy to mapping cocones are compatible with the map of cocones induced
by a commutative square over an additive functor `H`, followed by the identification of the
mapping cocone of the image with the image of the mapping cocone. -/
private theorem sec4l2_lift_step {C D : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [Category D] [Preadditive D] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {K L M : CochainComplex C ℤ} {K₁ L₁ M₁ : CochainComplex D ℤ}
    (φ : K ⟶ L) (φ₁ : K₁ ⟶ L₁)
    (a : K₁ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj K)
    (b : L₁ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj L)
    (comm : φ₁ ≫ b = a ≫ (H.mapHomologicalComplex (.up ℤ)).map φ)
    (α : M ⟶ K) (α₁ : M₁ ⟶ K₁) (γ : M₁ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj M)
    (hα : δ (-1) 0 (0 : Cochain M L (-1)) + Cochain.ofHom (α ≫ φ) = 0)
    (hα₁ : δ (-1) 0 (0 : Cochain M₁ L₁ (-1)) + Cochain.ofHom (α₁ ≫ φ₁) = 0)
    (hsq : α₁ ≫ a = γ ≫ (H.mapHomologicalComplex (.up ℤ)).map α) :
    mappingCocone.lift φ₁ α₁ 0 hα₁ ≫
        ((CategoryTheory.shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map
            (mappingCone.map φ₁ ((H.mapHomologicalComplex (.up ℤ)).map φ) a b comm) ≫
          (CategoryTheory.shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map
            (mappingCone.mapHomologicalComplexIso φ H).inv ≫
          ((H.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).inv.app (mappingCone φ)) =
      γ ≫ (H.mapHomologicalComplex (.up ℤ)).map (mappingCocone.lift φ α 0 hα) := by
  ext p
  have h1 := sec4l2_inl_map φ₁ ((H.mapHomologicalComplex (.up ℤ)).map φ) a b comm p
  have h2 := sec4l2_inl_mapIso H φ p
  have h3 := congrArg (fun f ↦ f.f p) hsq
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h3 ⊢
  rw [sec4l2_lift_zero_f φ₁, sec4l2_lift_zero_f φ, H.map_comp, Category.assoc]
  refine (congrArg (α₁.f p ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans
    ((Category.assoc _ _ _).trans (congrArg (a.f p ≫ ·) h2)))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h3)).trans (Category.assoc _ _ _)

end Sec4l2CoconeHelpers

section Precision

variable (m : ℕ)

variable (Ch : Choices)

/-! ### Lemma 4.2.10: the canonical cochain-level precision transitions -/

/-- Paper: Complete Lemma A.4.2.9, p. 514, and Lemma 4.2.10, p. 48. The reduction
`D_{p,m+1}(R) → D_{p,m}(R)` of `p`-completed ordinary forms: the unique map over `S_{m+1} → S_m`
extending the reduction `dStep : D_{m+1}(R) → D_m(R)` through the completion maps which is
`p`-adically continuous (an element vanishing modulo `pⁿ` maps to one vanishing modulo `pⁿ`). -/
theorem exists_dpStep (p : Nat.Primes) (R : AffObj) :
    ∃! ψ : (dpFunctor (m + 1) p).obj R ⟶ (resStepN m).obj ((dpFunctor m p).obj R),
      pUnitC (m + 1) p ((dFunctor (m + 1)).obj R) ≫ ψ =
          dStep m R.ring ≫ (resStepN m).map (pUnitC m p ((dFunctor m).obj R)) ∧
        ∀ (r n : ℕ) (x : ((dpFunctor (m + 1) p).obj R).X r),
          (x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm (m + 1))})
              (((dFunctor (m + 1)).obj R).X r)).val n = 0 →
            ((ψ.f r x : ((dpFunctor m p).obj R).X r) : AdicCompletion
              (Ideal.span {((p.val : ℕ) : Sm m)}) (((dFunctor m).obj R).X r)).val n = 0 := by
  have hIJ : (Ideal.span {((p.val : ℕ) : Sm (m + 1))}).map (smStep m) ≤
      Ideal.span {((p.val : ℕ) : Sm m)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let f : ∀ r, ((dFunctor (m + 1)).obj R).X r →ₛₗ[smStep m] ((dFunctor m).obj R).X r := fun r ↦
    { toFun := fun x ↦ (dStep m R.ring).f r x
      map_add' := fun x y ↦ map_add ((dStep m R.ring).f r).hom x y
      map_smul' := fun c x ↦ map_smul ((dStep m R.ring).f r).hom c x }
  choose F hFof hFc using fun r ↦ sec4l2_exists_adicMap (smStep m) _ _ hIJ (f r)
  let g : ∀ r, ((dpFunctor (m + 1) p).obj R).X r ⟶
      ((resStepN m).obj ((dpFunctor m p).obj R)).X r := fun r ↦
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (smStep m)).obj (((dpFunctor m p).obj R).X r))
      { toFun := fun x ↦ F r x
        map_add' := fun x y ↦ (F r).map_add x y
        map_smul' := fun c x ↦ (F r).map_smulₛₗ c x }
  have hcomm : ∀ i j, g i ≫ ((resStepN m).obj ((dpFunctor m p).obj R)).d i j =
      ((dpFunctor (m + 1) p).obj R).d i j ≫ g j := fun i j ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      sec4l2_adicMap_comm (smStep m) _ _ (f i) (f j)
        (((dFunctor (m + 1)).obj R).d i j).hom (((dFunctor m).obj R).d i j).hom
        (fun y ↦ ConcreteCategory.congr_hom ((dStep m R.ring).comm i j) y)
        (F i) (F j) (hFof i) (hFof j) (hFc i) (hFc j) x)
  refine ⟨⟨g, fun i j _ ↦ hcomm i j⟩, ⟨?_, fun r n x hx ↦ hFc r x n hx⟩, ?_⟩
  · exact HomologicalComplex.hom_ext _ _ fun r ↦
      ModuleCat.hom_ext (LinearMap.ext fun y ↦ hFof r y)
  · rintro ψ' ⟨h1, h2⟩
    refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hof : ∀ y, (ψ'.f r).hom (AdicCompletion.of _ _ y) = AdicCompletion.of _ _ (f r y) :=
      fun y ↦ ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h1 r) y
    exact DFunLike.congr_fun (sec4l2_adic_ext (Ideal.span {((p.val : ℕ) : Sm (m + 1))})
      (Ideal.span {((p.val : ℕ) : Sm m)}) (ψ'.f r).hom.toAddMonoidHom (F r).toAddMonoidHom
      (fun y ↦ (hof y).trans (hFof r y).symm) (fun z n hz ↦ h2 r n z hz)
      (fun z n hz ↦ hFc r z n hz)) x

/-- Paper: Complete Lemma A.4.2.9, p. 514. The reduction `D_{p,m+1}(R) → D_{p,m}(R)`. -/
def dpStep (p : Nat.Primes) (R : AffObj) :
    (dpFunctor (m + 1) p).obj R ⟶ (resStepN m).obj ((dpFunctor m p).obj R) :=
  (exists_dpStep m p R).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `dpStep` extends `dStep` through the completion maps. -/
theorem pUnitC_dpStep (p : Nat.Primes) (R : AffObj) :
    pUnitC (m + 1) p ((dFunctor (m + 1)).obj R) ≫ dpStep m p R =
      dStep m R.ring ≫ (resStepN m).map (pUnitC m p ((dFunctor m).obj R)) :=
  (exists_dpStep m p R).exists.choose_spec.1

/-- Paper: Complete Lemma A.4.2.11, p. 516. Restriction of scalars along `S_{m+1} → S_m` preserves products
of complexes, so a family of transitions `X_i → Y_i` over `S_{m+1} → S_m` assembles uniquely into
a transition of products, characterized by its components. -/
theorem exists_piStep {ι : Type} (X : ι → CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ)
    (Y : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (φ : ∀ i, X i ⟶ (resStepN m).obj (Y i)) :
    ∃! ψ : ∏ᶜ X ⟶ (resStepN m).obj (∏ᶜ Y),
      ∀ i, ψ ≫ (resStepN m).map (Pi.π Y i) = Pi.π X i ≫ φ i := by
  have : PreservesLimit (Discrete.functor Y) (resStepN m) :=
    inferInstanceAs (PreservesLimit (Discrete.functor Y)
      ((ModuleCat.restrictScalars (smStep m)).mapHomologicalComplex (.up ℕ)))
  exact sec4l2_existsUnique_pi (resStepN m) Y fun i ↦ Pi.π X i ≫ φ i

/-- Paper: Complete Lemma A.4.2.11, p. 516. The product of a family of transitions. -/
def piStep {ι : Type} (X : ι → CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ)
    (Y : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (φ : ∀ i, X i ⟶ (resStepN m).obj (Y i)) :
    ∏ᶜ X ⟶ (resStepN m).obj (∏ᶜ Y) :=
  (exists_piStep m X Y φ).exists.choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `piStep` has the given components. -/
theorem piStep_π {ι : Type} (X : ι → CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ)
    (Y : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (φ : ∀ i, X i ⟶ (resStepN m).obj (Y i))
    (i : ι) : piStep m X Y φ ≫ (resStepN m).map (Pi.π Y i) = Pi.π X i ≫ φ i :=
  (exists_piStep m X Y φ).exists.choose_spec i

/-- Paper: Complete Lemma A.4.2.11, p. 516. Rationalization of a transition over `S_{m+1} → S_m`: the unique
map `X ⊗ ℚ → Y ⊗ ℚ` extending `φ : X → Y` through `x ↦ x ⊗ 1` (unique since the target is
uniquely divisible), i.e. `x ⊗ c ↦ φ(x) ⊗ c`. -/
theorem exists_ratStep {X : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : X ⟶ (resStepN m).obj Y) :
    ∃! ψ : (ratCC (m + 1)).obj X ⟶ (resStepN m).obj ((ratCC m).obj Y),
      ratUnitC (m + 1) X ≫ ψ = φ ≫ (resStepN m).map (ratUnitC m Y) := by
  let g : ∀ r : ℕ, X.X r →+ Y.X r := fun r ↦
    { toFun := fun x ↦ (φ.f r).hom x
      map_zero' := map_zero (φ.f r).hom
      map_add' := map_add (φ.f r).hom }
  have hg : ∀ (r : ℕ) (c : Sm (m + 1)) (x : X.X r), g r (c • x) = smStep m c • g r x :=
    fun r c x ↦ (φ.f r).hom.map_smul c x
  have hd : ∀ (i j : ℕ) (x : X.X i), (Y.d i j).hom (g i x) = g j ((X.d i j).hom x) :=
    fun i j x ↦ congrArg (fun k ↦ k.hom x) (φ.comm i j)
  let G : ∀ r : ℕ, X.X r ⊗[ℤ] ℚ →ₗ[ℤ] Y.X r ⊗[ℤ] ℚ := fun r ↦
    TensorProduct.map (g r).toIntLinearMap LinearMap.id
  refine ⟨{ f := fun r ↦ ModuleCat.ofHom
              (Y := (ModuleCat.restrictScalars (smStep m)).obj (((ratCC m).obj Y).X r))
              { toFun := G r, map_add' := map_add (G r)
                map_smul' := fun c t ↦ sec4l2_rat_map_smul (smStep m) (g r) (hg r) c t }
            comm' := ?_ }, ?_, fun ψ' hψ' ↦ ?_⟩
  · intro i j _
    refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
    change TensorProduct.AlgebraTensorModule.map (Y.d i j).hom LinearMap.id (G i t) =
      G j (TensorProduct.AlgebraTensorModule.map (X.d i j).hom LinearMap.id t)
    induction t using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
    | tmul x q => exact congrArg (· ⊗ₜ[ℤ] q) (hd i j x)
  · exact HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ rfl)
  · refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
    let F' : X.X r ⊗[ℤ] ℚ →+ Y.X r ⊗[ℤ] ℚ :=
      { toFun := fun t ↦ (ψ'.f r).hom t
        map_zero' := map_zero (ψ'.f r).hom
        map_add' := map_add (ψ'.f r).hom }
    have hF : F' = (G r).toAddMonoidHom := sec4l2_rat_ext fun x ↦
      congrArg (fun k ↦ (k.f r).hom x) hψ'
    exact DFunLike.congr_fun hF t

/-- Paper: Complete Lemma A.4.2.11, p. 516. The rationalization `φ ⊗ ℚ` of a transition. -/
def ratStep {X : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : X ⟶ (resStepN m).obj Y) :
    (ratCC (m + 1)).obj X ⟶ (resStepN m).obj ((ratCC m).obj Y) :=
  (exists_ratStep m φ).exists.choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `ratStep φ` extends `φ`. -/
theorem ratUnitC_ratStep {X : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : X ⟶ (resStepN m).obj Y) :
    ratUnitC (m + 1) X ≫ ratStep m φ = φ ≫ (resStepN m).map (ratUnitC m Y) :=
  (exists_ratStep m φ).exists.choose_spec

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.12). The reduction `W_{m+1}(R) → W_m(R)`: the
product over all primes of the reductions `D_{p,m+1}(R) → D_{p,m}(R)`, rationalized. -/
@[expose] def wStep (R : AffObj) : wComplex (m + 1) R ⟶ (resStepN m).obj (wComplex m R) :=
  ratStep m (piStep m _ _ fun p ↦ dpStep m p R)

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.12). The reduction `∏_p E_{p,m+1}(σ) → ∏_p E_{p,m}(σ)`
of the primewise entries: on each prime the precision step of `J_{p,•}` followed by the reduction
`S_{m+1} ⊗_S (−) → S_m ⊗_S (−)`. -/
@[expose] def prodEStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    prodE (m + 1) Ch σ hσ ⟶ (resStepN m).obj (prodE m Ch σ hσ) :=
  piStep m _ _ fun p ↦
    (toSmC (m + 1)).map (primeStep Ch p m σ hσ) ≫ (toSmStep m).app (primeComplex Ch p m σ hσ)

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (ADI 4.2.14). The reduction of the source
`(D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)` of the arithmetic fiber, entrywise. -/
@[expose] def fiberSourceStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiberSource (m + 1) Ch σ hσ ⟶ (resStepN m).obj (fiberSource m Ch σ hσ) :=
  biprod.desc (ratStep m (dStep m (last.obj σ).ring) ≫ (resStepN m).map biprod.inl)
    (prodEStep m Ch σ hσ ≫ (resStepN m).map biprod.inr)

/-- Paper: Complete Lemma A.4.2.11, p. 516 ("reduction from `m + 1` to `m` defines a natural map of the
diagrams"), with Lemma 4.2.8 (`evalStep`). The reductions of the three entries of (4.2.14)
commute strictly with `diag − e_σ`. -/
theorem fiberMap_step (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiberMap (m + 1) Ch σ hσ ≫ wStep m (last.obj σ) =
      fiberSourceStep m Ch σ hσ ≫ (resStepN m).map (fiberMap m Ch σ hσ) := by
  sorry

/-- Paper: Complete Lemma A.4.2.11, p. 516. `fiberMap_step` for the `ℤ`-indexed extensions by zero. -/
theorem extFiberMap_step (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (extZ (m + 1)).map (fiberMap (m + 1) Ch σ hσ) ≫
        ((extZ (m + 1)).map (wStep m (last.obj σ)) ≫ (extResIso m _).hom) =
      ((extZ (m + 1)).map (fiberSourceStep m Ch σ hσ) ≫ (extResIso m _).hom) ≫
        (resStepZ m).map ((extZ m).map (fiberMap m Ch σ hσ)) := by
  rw [← Category.assoc, ← Functor.map_comp, fiberMap_step, Functor.map_comp, Category.assoc,
    extResIso_hom_naturality, Category.assoc]

/-- Paper: Complete Lemma A.4.2.11, p. 516. The strict transition `F_{m+1}(σ) → F_m(σ)` over
`S_{m+1} → S_m`: the map of mapping fibers induced by the entrywise reductions of the commutative
square `fiberMap_step`, identified with the restriction of scalars of `F_m(σ)` through the
compatibility of mapping cones and of shifts with restriction of scalars. -/
@[expose] def faceFiberStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiber (m + 1) Ch σ hσ ⟶ (resStepZ m).obj (fiber m Ch σ hσ) :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
      ((extZ (m + 1)).map (fiberSourceStep m Ch σ hσ) ≫ (extResIso m _).hom)
      ((extZ (m + 1)).map (wStep m (last.obj σ)) ≫ (extResIso m _).hom)
      (extFiberMap_step m Ch σ hσ)) ≫
    (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.mapHomologicalComplexIso
      ((extZ m).map (fiberMap m Ch σ hσ)) (ModuleCat.restrictScalars (smStep m))).inv ≫
    (((ModuleCat.restrictScalars (smStep m)).mapHomologicalComplex (.up ℤ)).commShiftIso
      (-1 : ℤ)).inv.app _

section Sec4l2FaceStepHelpers

open CochainComplex in
/-- Naturality of the comparison `H(cone φ) ≅ cone(H φ)` in the commutative square. -/
private theorem sec4l2_coneIso_inv_naturality {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (hf' : (H.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map g =
      (H.mapHomologicalComplex (.up ℤ)).map f ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₂) :
    mappingCone.map _ _ ((H.mapHomologicalComplex (.up ℤ)).map f)
        ((H.mapHomologicalComplex (.up ℤ)).map g) hf' ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv =
      (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex (.up ℤ)).map (mappingCone.map φ₁ φ₂ f g hf) := by
  ext n
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl]
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp

/-- Abstract form of `faceFiberStep_face`: cone maps and the comparison isomorphisms. -/
private theorem sec4l2_cone_step_face {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {X₁ Y₁ X₂ Y₂ : CochainComplex D ℤ}
    {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (ψ₁ : X₁ ⟶ Y₁) (ψ₂ : X₂ ⟶ Y₂) (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂)
    (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (hu : ψ₁ ≫ v = u ≫ ψ₂)
    (a₁ : X₁ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj F₁)
    (b₁ : Y₁ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj G₁)
    (h₁ : ψ₁ ≫ b₁ = a₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₁)
    (a₂ : X₂ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj F₂)
    (b₂ : Y₂ ⟶ (H.mapHomologicalComplex (.up ℤ)).obj G₂)
    (h₂ : ψ₂ ≫ b₂ = a₂ ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₂)
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (ha : u ≫ a₂ = a₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map f)
    (hb : v ≫ b₂ = b₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map g) :
    (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map ψ₁ ψ₂ u v hu) ≫
      ((shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map ψ₂ _ a₂ b₂ h₂) ≫
        (shiftFunctor _ (-1 : ℤ)).map
          (CochainComplex.mappingCone.mapHomologicalComplexIso φ₂ H).inv ≫
        ((H.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).inv.app _) =
    ((shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map ψ₁ _ a₁ b₁ h₁) ≫
        (shiftFunctor _ (-1 : ℤ)).map
          (CochainComplex.mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        ((H.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).inv.app _) ≫
      (H.mapHomologicalComplex (.up ℤ)).map
        ((shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map φ₁ φ₂ f g hf)) := by
  have hf' : (H.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map g =
      (H.mapHomologicalComplex (.up ℤ)).map f ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₂ := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  have hnat := ((H.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).inv.naturality
    (CochainComplex.mappingCone.map φ₁ φ₂ f g hf)
  have hcone : CochainComplex.mappingCone.map ψ₁ ψ₂ u v hu ≫
      CochainComplex.mappingCone.map ψ₂ _ a₂ b₂ h₂ =
      CochainComplex.mappingCone.map ψ₁ _ a₁ b₁ h₁ ≫
        CochainComplex.mappingCone.map _ _ ((H.mapHomologicalComplex (.up ℤ)).map f)
          ((H.mapHomologicalComplex (.up ℤ)).map g) hf' := by
    rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
    congr 1
  have hiso := sec4l2_coneIso_inv_naturality H φ₁ φ₂ f g hf hf'
  simp only [Functor.comp_map] at hnat
  simp only [Category.assoc]
  rw [← hnat, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rw [hcone, Category.assoc, hiso]
  simp only [Functor.map_comp, Category.assoc]

/-- `ratUnitC` is natural. -/
private theorem sec4l2_ratUnitC_naturality (m : ℕ) {X Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (f : X ⟶ Y) : f ≫ ratUnitC m Y = ratUnitC m X ≫ (ratCC m).map f :=
  HomologicalComplex.hom_ext _ _ fun r ↦ (ratUnit m).naturality (f.f r)

/-- `ratStep` is natural in commutative squares over `S_{m+1} → S_m`. -/
private theorem sec4l2_ratStep_naturality (m : ℕ)
    {X X' : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {Y Y' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (α : X ⟶ X') (β : Y ⟶ Y')
    (φ : X ⟶ (resStepN m).obj Y) (φ' : X' ⟶ (resStepN m).obj Y')
    (hc : α ≫ φ' = φ ≫ (resStepN m).map β) :
    (ratCC (m + 1)).map α ≫ ratStep m φ' = ratStep m φ ≫ (resStepN m).map ((ratCC m).map β) := by
  refine (exists_ratStep m (φ ≫ (resStepN m).map β)).unique ?_ ?_
  · rw [← Category.assoc, ← sec4l2_ratUnitC_naturality, Category.assoc, ratUnitC_ratStep,
      ← Category.assoc, hc]
  · rw [← Category.assoc, ratUnitC_ratStep, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, sec4l2_ratUnitC_naturality]

/-- `piStep` is natural in families of commutative squares. -/
private theorem sec4l2_piStep_naturality (m : ℕ) {ι : Type}
    (X X' : ι → CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ)
    (Y Y' : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (α : ∀ i, X i ⟶ X' i)
    (β : ∀ i, Y i ⟶ Y' i) (φ : ∀ i, X i ⟶ (resStepN m).obj (Y i))
    (φ' : ∀ i, X' i ⟶ (resStepN m).obj (Y' i))
    (hc : ∀ i, α i ≫ φ' i = φ i ≫ (resStepN m).map (β i)) :
    Limits.Pi.map α ≫ piStep m X' Y' φ' =
      piStep m X Y φ ≫ (resStepN m).map (Limits.Pi.map β) := by
  refine (exists_piStep m X Y' fun i ↦ φ i ≫ (resStepN m).map (β i)).unique
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Category.assoc, piStep_π, ← Category.assoc, Pi.map_π, Category.assoc, hc]
  · rw [Category.assoc, ← Functor.map_comp, Pi.map_π, Functor.map_comp, ← Category.assoc,
      piStep_π, Category.assoc]

/-- The continuity clause of `dpStep` (uses the body of `dpStep`). -/
private theorem sec4l2_dpStep_cont (m : ℕ) (p : Nat.Primes) (R : AffObj) (r n : ℕ)
    (x : ((dpFunctor (m + 1) p).obj R).X r)
    (hx : (x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm (m + 1))})
      (((dFunctor (m + 1)).obj R).X r)).val n = 0) :
    (((dpStep m p R).f r x : ((dpFunctor m p).obj R).X r) : AdicCompletion
      (Ideal.span {((p.val : ℕ) : Sm m)}) (((dFunctor m).obj R).X r)).val n = 0 :=
  (exists_dpStep m p R).exists.choose_spec.2 r n x hx

/-- `rmStep` commutes with `rmMap`. -/
private theorem sec4l2_rmStep_rmMap (m : ℕ) {A B : Type} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] (f : A →ₐ[S] B) (b : Rm A (m + 1)) :
    rmStep B m (rmMap f (m + 1) b) = rmMap f m (rmStep A m b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rfl

/-- The reduction `dStep` of ordinary forms is natural in the algebra. -/
private theorem sec4l2_dStep_naturality (m : ℕ) {A B : Type} [CommRing A] [Algebra S A]
    [CommRing B] [Algebra S B] (f : A →ₐ[S] B) :
    dMap (m + 1) f ≫ dStep m B = dStep m A ≫ (resStepN m).map (dMap m f) := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := Sm (m + 1))
    (KaehlerDifferential.D (Sm (m + 1)) (Rm A (m + 1)))
    (KaehlerDifferential.span_range_derivation _ _) r) ?_
  rintro _ ⟨b, rfl⟩
  have h1 := dMap_spec (m + 1) f r (b 0) (fun i ↦ b i.succ)
  have h2 := dStep_spec m B r (rmMap f (m + 1) (b 0)) (fun i ↦ rmMap f (m + 1) (b i.succ))
  have h3 := dStep_spec m A r (b 0) (fun i ↦ b i.succ)
  have h4 := dMap_spec m f r (rmStep A m (b 0)) (fun i ↦ rmStep A m (b i.succ))
  simp only [sec4l2_rmStep_rmMap] at h2
  change (dStep m B).f r ((dMap (m + 1) f).f r _) = (dMap m f).f r ((dStep m A).f r _)
  exact (congrArg _ h1).trans (h2.trans ((congrArg _ h3).trans h4).symm)

/-- `pUnitC` is natural. -/
private theorem sec4l2_pUnitC_naturality (m : ℕ) (p : Nat.Primes)
    {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (f : K ⟶ L) :
    f ≫ pUnitC m p L = pUnitC m p K ≫ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map f :=
  HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (AdicCompletion.map_of _ (f.f r).hom x).symm)

/-- Additive maps out of an adic completion which agree on the image of the module and preserve
vanishing modulo each power are equal. -/
private theorem sec4l2_adic_ext_apply {A B M N : Type} [CommRing A] [CommRing B] (I : Ideal A)
    (J : Ideal B) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (ψ₁ ψ₂ : AdicCompletion I M →+ AdicCompletion J N)
    (hof : ∀ y : M, ψ₁ (AdicCompletion.of I M y) = ψ₂ (AdicCompletion.of I M y))
    (h₁ : ∀ (n : ℕ) (x : AdicCompletion I M), x.val n = 0 → (ψ₁ x).val n = 0)
    (h₂ : ∀ (n : ℕ) (x : AdicCompletion I M), x.val n = 0 → (ψ₂ x).val n = 0)
    (x : AdicCompletion I M) : ψ₁ x = ψ₂ x := by
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hz : (x - AdicCompletion.of I M y).val n = 0 := by
    rw [AdicCompletion.val_sub_apply, AdicCompletion.of_apply]
    exact sub_eq_zero.2 hy.symm
  have hx : x = (x - AdicCompletion.of I M y) + AdicCompletion.of I M y := (sub_add_cancel _ _).symm
  rw [hx, map_add, map_add, hof, AdicCompletion.val_add_apply, AdicCompletion.val_add_apply,
    h₁ n _ hz, h₂ n _ hz]

/-- Pasting of commutative squares along a common first map. -/
private theorem sec4l2_square_paste {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (G : ℬ ⥤ 𝒜)
    {X X' Xc Xc' : 𝒜} {Y Y' Yc Yc' : ℬ} (i : X ⟶ Xc) (i' : X' ⟶ Xc') (j : Y ⟶ Yc)
    (j' : Y' ⟶ Yc') (a : X ⟶ X') (ac : Xc ⟶ Xc') (b : Y ⟶ Y') (bc : Yc ⟶ Yc')
    (s : X ⟶ G.obj Y) (s' : X' ⟶ G.obj Y') (sc : Xc ⟶ G.obj Yc) (sc' : Xc' ⟶ G.obj Yc')
    (e1 : i ≫ ac = a ≫ i') (e2 : j ≫ bc = b ≫ j') (e3 : a ≫ s' = s ≫ G.map b)
    (hs : i ≫ sc = s ≫ G.map j) (hs' : i' ≫ sc' = s' ≫ G.map j') :
    i ≫ (ac ≫ sc') = i ≫ (sc ≫ G.map bc) := by
  rw [← Category.assoc, e1, Category.assoc, hs', ← Category.assoc, e3, Category.assoc,
    ← G.map_comp, ← e2, G.map_comp, ← Category.assoc, ← hs, Category.assoc]

/-- The reduction `dpStep` of `p`-completed forms is natural in the algebra. -/
private theorem sec4l2_dpStep_naturality (m : ℕ) (p : Nat.Primes) {R R' : AffObj} (f : R ⟶ R') :
    (dpFunctor (m + 1) p).map f ≫ dpStep m p R' =
      dpStep m p R ≫ (resStepN m).map ((dpFunctor m p).map f) := by
  have hof : pUnitC (m + 1) p ((dFunctor (m + 1)).obj R) ≫
        ((dpFunctor (m + 1) p).map f ≫ dpStep m p R') =
      pUnitC (m + 1) p ((dFunctor (m + 1)).obj R) ≫
        (dpStep m p R ≫ (resStepN m).map ((dpFunctor m p).map f)) := by
    have e1 : pUnitC (m + 1) p ((dFunctor (m + 1)).obj R) ≫ (dpFunctor (m + 1) p).map f =
        (dFunctor (m + 1)).map f ≫ pUnitC (m + 1) p ((dFunctor (m + 1)).obj R') :=
      (sec4l2_pUnitC_naturality (m + 1) p _).symm
    have e2 : pUnitC m p ((dFunctor m).obj R) ≫ (dpFunctor m p).map f =
        (dFunctor m).map f ≫ pUnitC m p ((dFunctor m).obj R') :=
      (sec4l2_pUnitC_naturality m p _).symm
    have e3 : (dFunctor (m + 1)).map f ≫ dStep m R'.ring =
        dStep m R.ring ≫ (resStepN m).map ((dFunctor m).map f) :=
      sec4l2_dStep_naturality m (toAlg f)
    exact sec4l2_square_paste (resStepN m) _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3
      (pUnitC_dpStep m p R) (pUnitC_dpStep m p R')
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine sec4l2_adic_ext_apply (Ideal.span {((p.val : ℕ) : Sm (m + 1))})
    (Ideal.span {((p.val : ℕ) : Sm m)})
    (M := ((dFunctor (m + 1)).obj R).X r) (N := ((dFunctor m).obj R').X r)
    (((dpFunctor (m + 1) p).map f ≫ dpStep m p R').f r).hom.toAddMonoidHom
    ((dpStep m p R ≫ (resStepN m).map ((dpFunctor m p).map f)).f r).hom.toAddMonoidHom
    (fun y ↦ ?_) (fun n x hx ↦ ?_) (fun n x hx ↦ ?_) x
  · exact congrArg (fun k ↦ (k.f r).hom y) hof
  · refine sec4l2_dpStep_cont m p R' r n _ ?_
    exact (AdicCompletion.map_val_apply _ _ _).trans (by rw [hx, map_zero])
  · have h1 := sec4l2_dpStep_cont m p R r n x hx
    exact (AdicCompletion.map_val_apply _ _ _).trans ((congrArg _ h1).trans (map_zero _))

/-- The reductions of `W` commute with the face maps. -/
private theorem sec4l2_faceW_step (m : ℕ) {τ σ : Str} (ι : τ ⟶ σ) :
    faceW (m + 1) ι ≫ wStep m (last.obj σ) =
      wStep m (last.obj τ) ≫ (resStepN m).map (faceW m ι) :=
  sec4l2_ratStep_naturality m _ _ _ _ (sec4l2_piStep_naturality m _ _ _ _ _ _ _ _
    fun p ↦ sec4l2_dpStep_naturality m p (last.map ι))

/-- A commutative square of precision steps, after extension of scalars. -/
private theorem sec4l2_toSm_step_square (m : ℕ) {K K' L L' : CochainComplex (ModuleCat.{0} S) ℕ}
    (s : K ⟶ L) (s' : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (hs : a ≫ s' = s ≫ b) :
    (toSmC (m + 1)).map a ≫ ((toSmC (m + 1)).map s' ≫ (toSmStep m).app L') =
      ((toSmC (m + 1)).map s ≫ (toSmStep m).app L) ≫ (resStepN m).map ((toSmC m).map b) := by
  rw [← Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((toSmStep m).naturality b)

/-- Entrywise reductions of a biproduct commute with entrywise maps. -/
private theorem sec4l2_biprod_step {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Preadditive 𝒜]
    [Preadditive ℬ] [HasBinaryBiproducts 𝒜] [HasBinaryBiproducts ℬ] (G : ℬ ⥤ 𝒜)
    {P Q P' Q' : 𝒜} {p q p' q' : ℬ} (A : P ⟶ P') (B : Q ⟶ Q') (A' : p ⟶ p') (B' : q ⟶ q')
    (U : P ⟶ G.obj p) (V : Q ⟶ G.obj q) (U' : P' ⟶ G.obj p') (V' : Q' ⟶ G.obj q')
    (hU : A ≫ U' = U ≫ G.map A') (hV : B ≫ V' = V ≫ G.map B') :
    biprod.map A B ≫ biprod.desc (U' ≫ G.map biprod.inl) (V' ≫ G.map biprod.inr) =
      biprod.desc (U ≫ G.map biprod.inl) (V ≫ G.map biprod.inr) ≫ G.map (biprod.map A' B') := by
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, Category.assoc,
      ← G.map_comp, biprod.inl_map, G.map_comp, reassoc_of% hU]
  · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, Category.assoc,
      ← G.map_comp, biprod.inr_map, G.map_comp, reassoc_of% hV]

/-- The reductions of the source of the fiber commute with the face maps. -/
private theorem sec4l2_faceSource_step (m : ℕ) (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) :
    faceSource (m + 1) Ch ι hσ ≫ fiberSourceStep m Ch σ hσ =
      fiberSourceStep m Ch τ (specialNonempty_face ι hσ) ≫
        (resStepN m).map (faceSource m Ch ι hσ) :=
  sec4l2_biprod_step (resStepN m) _ _ _ _ _ _ _ _
    (sec4l2_ratStep_naturality m _ _ _ _ (sec4l2_dStep_naturality m (toAlg (last.map ι))))
    (sec4l2_piStep_naturality m _ _ _ _ _ _ _ _ fun p ↦
      sec4l2_toSm_step_square m _ _ _ _ (primeStep_face Ch p m ι hσ))

/-- A commutative square over `S_{m+1} → S_m`, extended by zero. -/
private theorem sec4l2_ext_square (m : ℕ) {X X' : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {Y Y' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (u : X ⟶ X')
    (a : X ⟶ (resStepN m).obj Y) (a' : X' ⟶ (resStepN m).obj Y') (f : Y ⟶ Y')
    (hc : u ≫ a' = a ≫ (resStepN m).map f) :
    (extZ (m + 1)).map u ≫ ((extZ (m + 1)).map a' ≫ (extResIso m Y').hom) =
      ((extZ (m + 1)).map a ≫ (extResIso m Y).hom) ≫ (resStepZ m).map ((extZ m).map f) := by
  rw [← Category.assoc, ← Functor.map_comp, hc, Functor.map_comp, Category.assoc,
    extResIso_hom_naturality, Category.assoc]

end Sec4l2FaceStepHelpers

/-- Paper: Complete Lemma A.4.2.11, p. 516. The strict transitions commute with the face maps of fibers. -/
theorem faceFiberStep_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceFiber (m + 1) Ch ι hσ ≫ faceFiberStep m Ch σ hσ =
      faceFiberStep m Ch τ (specialNonempty_face ι hσ) ≫ (resStepZ m).map (faceFiber m Ch ι hσ) :=
  sec4l2_cone_step_face (ModuleCat.restrictScalars (smStep m)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sec4l2_ext_square m _ _ _ _ (sec4l2_faceSource_step m Ch ι hσ))
    (sec4l2_ext_square m _ _ _ _ (sec4l2_faceW_step m ι))

/-- Paper: Complete Lemma A.4.2.11, p. 516. The transitions `faceFiberStep` assemble into a unique natural
transformation `F_{m+1} → F_m` of strict diagrams after restriction of scalars (unique since the
diagrams vanish on strings with empty last special fiber). -/
theorem exists_fiberStep : ∃! φ : fiberFunctor (m + 1) Ch ⟶ fiberFunctor m Ch ⋙ resStepZ m,
    ∀ (σ : Str) (hσ : SpecialNonempty (last.obj σ)),
      φ.app σ = eqToHom (fiberFunctor_obj (m + 1) Ch σ hσ) ≫ faceFiberStep m Ch σ hσ ≫
        (resStepZ m).map (eqToHom (fiberFunctor_obj m Ch σ hσ).symm) := by
  classical
  have hz : ∀ σ : Str, ¬ SpecialNonempty (last.obj σ) →
      IsZero ((fiberFunctor m Ch ⋙ resStepZ m).obj σ) := fun σ hσ ↦
    Functor.map_isZero ((ModuleCat.restrictScalars (smStep m)).mapHomologicalComplex (.up ℤ))
      (isZero_fiberFunctor m Ch σ hσ)
  refine ⟨⟨fun σ ↦ (if hσ : SpecialNonempty (last.obj σ) then
      eqToHom (fiberFunctor_obj (m + 1) Ch σ hσ) ≫ faceFiberStep m Ch σ hσ ≫
        (resStepZ m).map (eqToHom (fiberFunctor_obj m Ch σ hσ).symm) else 0), ?_⟩, ?_, ?_⟩
  · intro τ σ ι
    by_cases hσ : SpecialNonempty (last.obj σ)
    · have hτ := specialNonempty_face ι hσ
      simp only [hσ, hτ, ↓reduceDIte]
      rw [fiberFunctor_map (m + 1) Ch ι hσ, Functor.comp_map, fiberFunctor_map m Ch ι hσ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        CategoryTheory.Functor.map_comp]
      rw [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc (faceFiber _ _ _ _),
        faceFiberStep_face, Category.assoc]
    · exact (hz σ hσ).eq_of_tgt _ _
  · intro σ hσ
    simp only [hσ, ↓reduceDIte]
  · intro ψ hψ
    ext σ : 2
    by_cases hσ : SpecialNonempty (last.obj σ)
    · rw [hψ σ hσ]
      simp only [hσ, ↓reduceDIte]
    · exact (hz σ hσ).eq_of_tgt _ _

/-- Paper: Complete Lemma A.4.2.11, p. 516. The strict transition `F_{m+1} → F_m` after restriction of
scalars along `S_{m+1} → S_m`. -/
def fiberStep : fiberFunctor (m + 1) Ch ⟶ fiberFunctor m Ch ⋙ resStepZ m :=
  (exists_fiberStep m Ch).exists.choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. On strings with nonempty last special fiber, `fiberStep` is the
cochain-level reduction `faceFiberStep`. -/
theorem fiberStep_app (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (fiberStep m Ch).app σ = eqToHom (fiberFunctor_obj (m + 1) Ch σ hσ) ≫
      faceFiberStep m Ch σ hσ ≫ (resStepZ m).map (eqToHom (fiberFunctor_obj m Ch σ hσ).symm) :=
  (exists_fiberStep m Ch).exists.choose_spec σ hσ

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("the section and the Taylor maps commute with reduction").
The map `lastObjectToSource` commutes strictly with reduction from `m + 1` to `m`. -/
theorem lastObjectToSource_step (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectToSource (m + 1) Ch σ hσ ≫ fiberSourceStep m Ch σ hσ =
      (toSmStep m).app (Ch.chart (last.obj σ)).complex ≫
        (resStepN m).map (lastObjectToSource m Ch σ hσ) := by
  sorry

/-- Paper: Complete Proposition A.4.2.18, p. 521. The canonical cochain maps
`L_m(t σ, g) → F_m(σ)` commute strictly with the transitions and the reduction
`L_{m+1}(R, g) → L_m(R, g)`. -/
theorem lastObjectMap_step (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectMap (m + 1) Ch σ hσ ≫ faceFiberStep m Ch σ hσ =
      lStep m (Ch.chart (last.obj σ)) ≫ (resStepZ m).map (lastObjectMap m Ch σ hσ) := by
  have hsq : (extZ (m + 1)).map (lastObjectToSource (m + 1) Ch σ hσ) ≫
      ((extZ (m + 1)).map (fiberSourceStep m Ch σ hσ) ≫ (extResIso m _).hom) =
      lStep m (Ch.chart (last.obj σ)) ≫
        (resStepZ m).map ((extZ m).map (lastObjectToSource m Ch σ hσ)) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (extResIso m _).hom)
      (((extZ (m + 1)).map_comp _ _).symm.trans (congrArg (extZ (m + 1)).map
        (lastObjectToSource_step m Ch σ hσ))))).trans ?_
    refine ((congrArg (· ≫ (extResIso m _).hom) ((extZ (m + 1)).map_comp _ _)).trans
      (Category.assoc _ _ _)).trans ?_
    refine (congrArg ((extZ (m + 1)).map ((toSmStep m).app (Ch.chart (last.obj σ)).complex) ≫ ·)
      (extResIso_hom_naturality m (lastObjectToSource m Ch σ hσ))).trans ?_
    exact (Category.assoc _ _ _).symm
  exact sec4l2_lift_step (ModuleCat.restrictScalars (smStep m))
    ((extZ m).map (fiberMap m Ch σ hσ)) ((extZ (m + 1)).map (fiberMap (m + 1) Ch σ hσ))
    _ _ (extFiberMap_step m Ch σ hσ)
    ((extZ m).map (lastObjectToSource m Ch σ hσ))
    ((extZ (m + 1)).map (lastObjectToSource (m + 1) Ch σ hσ))
    (lStep m (Ch.chart (last.obj σ))) _ _ hsq

/-- Paper: Complete Proposition A.4.2.18, p. 521. `η` intertwines the transitions
`F_{m+1} → F_m` with the reduction `L_{m+1} → L_m`. -/
theorem lastObjectIso_step (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (lastObjectIso (m + 1) Ch σ hσ).hom ≫ DerivedCategory.Q.map
        (eqToHom (fiberFunctor_obj (m + 1) Ch σ hσ).symm ≫ (fiberStep m Ch).app σ) =
      DerivedCategory.Q.map (lStep m (Ch.chart (last.obj σ))) ≫
        (resStepDIso m).inv.app _ ≫
        (resStepD m).map ((lastObjectIso m Ch σ hσ).hom ≫
          DerivedCategory.Q.map (eqToHom (fiberFunctor_obj m Ch σ hσ).symm)) ≫
        (resStepDIso m).hom.app ((fiberFunctor m Ch).obj σ) := by
  have h1 : (lastObjectIso m Ch σ hσ).hom ≫
      DerivedCategory.Q.map (eqToHom (fiberFunctor_obj m Ch σ hσ).symm) =
      DerivedCategory.Q.map (lastObjectMap m Ch σ hσ ≫
        eqToHom (fiberFunctor_obj m Ch σ hσ).symm) :=
    (DerivedCategory.Q.map_comp _ _).symm
  have h2 : lastObjectMap (m + 1) Ch σ hσ ≫
        (eqToHom (fiberFunctor_obj (m + 1) Ch σ hσ).symm ≫ (fiberStep m Ch).app σ) =
      lStep m (Ch.chart (last.obj σ)) ≫ (resStepZ m).map (lastObjectMap m Ch σ hσ ≫
        eqToHom (fiberFunctor_obj m Ch σ hσ).symm) := by
    rw [fiberStep_app, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
      lastObjectMap_step, Category.assoc, ← CategoryTheory.Functor.map_comp]
  rw [h1, sec4l2_resStepDIso_conj, lastObjectIso_hom, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg DerivedCategory.Q.map h2

/-- Paper: Complete Lemma A.4.2.11, p. 516. Non-vacuity: on the singleton string of the polynomial line the
transition `F₂ → F₁` is not the zero map in the derived category (it is the reduction
`L₂ → L₁`, which is surjective with nonzero target). -/
theorem fiberStep_witness : ∃ R : AffObj,
    DerivedCategory.Q.map ((fiberStep 1 Ch).app (singleton R)) ≠ 0 := by
  sorry

end Precision

section Pt318Helpers

/-! Lemma 4.1.3 for a polynomial ring whose variables are split into the block of the last
presentation and a complement, reduced to the two-endpoint lemmas of `Primewise`: the source
endpoint is the polynomial ring on the complementary variables. -/

/-- The polynomial ring on `n` variables, presented by itself with no equations. -/
private def pt318_pres (n : ℕ) : Presentation (MvPolynomial (Fin n) S) (MvPolynomial (Fin n) S) where
  lambda := (toric_polynomial (Fin n)).choose
  special := (toric_polynomial (Fin n)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin n)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S (MvPolynomial (Fin n) S))
  ε := AlgHom.id S (MvPolynomial (Fin n) S)
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private theorem pt318_isEmptyArity (n : ℕ) : IsEmpty (Fin (pt318_pres n).arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private theorem pt318_isEmptyAux (n : ℕ) :
    IsEmpty {j : Fin n // j ∉ Set.range (Function.Embedding.refl (Fin n))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

/-- The framed presentation of the polynomial ring on `n` variables with no normal variable. -/
private def pt318_frame (n : ℕ) : FramedPresentation (Graph.identityChart n) where
  toPolynomialPresentation := ⟨n, pt318_pres n, (toric_polynomial (Fin n)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ (pt318_isEmptyArity n) (pt318_isEmptyAux n)
  extendsChart := by
    change (AlgHom.id S (MvPolynomial (Fin n) S)).comp (MvPolynomial.rename id) =
      (Graph.identityChart n).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) S)
      (List.ofFn (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) S))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil _ _
  jacobian := by
    have := pt318_isEmptyArity n
    rw [Matrix.det_isEmpty]
    exact isUnit_one

/-- For every `n` there is a framed presentation with exactly `n` variables, whose algebra maps
to any `S`-algebra with prescribed images of the variables. -/
private theorem pt318_exists_frame (n : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra S R) (d : ℕ) (g : Chart S R d)
      (T : FramedPresentation g), T.vars = n ∧
        ∀ (R₂ : Type) [CommRing R₂] [Algebra S R₂] (w : Fin T.vars → R₂),
          ∃ f : R →ₐ[S] R₂, ∀ j, f (T.data.ε (MvPolynomial.X j)) = w j :=
  ⟨MvPolynomial (Fin n) S, inferInstance, inferInstance, n, Graph.identityChart n, pt318_frame n,
    rfl, fun _ _ _ w ↦ ⟨MvPolynomial.aeval w, fun j ↦ MvPolynomial.aeval_X w j⟩⟩

/-- Two injective families with complementary ranges concatenate to a bijection. -/
private theorem pt318_append_bijective {n m N : ℕ} (κ : Fin n ↪o Fin N) (β : Fin m ↪o Fin N)
    (split : ∀ j, j ∈ Set.range κ ↔ j ∉ Set.range β) :
    Function.Bijective (Fin.append κ β) := by
  refine ⟨Fin.append_injective_iff.mpr ⟨κ.injective, β.injective, fun i j hij ↦ ?_⟩, fun k ↦ ?_⟩
  · exact (split _).mp ⟨i, rfl⟩ ⟨j, hij.symm⟩
  · by_cases hk : k ∈ Set.range β
    · obtain ⟨j, rfl⟩ := hk
      exact ⟨Fin.natAdd n j, Fin.append_right _ _ _⟩
    · obtain ⟨i, rfl⟩ := (split k).mpr hk
      exact ⟨Fin.castAdd m i, Fin.append_left _ _ _⟩

/-- On the block of the last position the augmentation of the string graph is the chosen last
presentation. -/
private theorem pt318_aug_lastBlock (Ch : Choices) (σ : Str) (hs : SpecialNonempty (last.obj σ))
    (j : Fin (posVars Ch σ hs (Fin.last σ.len))) :
    aug Ch σ hs (MvPolynomial.X (blockEmb Ch σ hs (Fin.last σ.len) j)) =
      (posPres Ch σ hs (Fin.last σ.len)).data.ε (MvPolynomial.X j) := by
  rw [blockEmb_apply]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  refine (congrArg (fun s : (Σ i, Fin (posVars Ch σ hs i)) ↦
    toAlg (σ.arr.map (homOfLE (Fin.le_last s.1)))
      ((posPres Ch σ hs s.1).data.ε (MvPolynomial.X s.2)))
    (Equiv.symm_apply_apply finSigmaFinEquiv ⟨Fin.last σ.len, j⟩)).trans ?_
  have hid : σ.arr.map (homOfLE (Fin.le_last (Fin.last σ.len))) = 𝟙 _ := σ.arr.map_id _
  exact congrArg (fun F ↦ toAlg F ((posPres Ch σ hs (Fin.last σ.len)).data.ε
    (MvPolynomial.X j))) hid

/-- Koszul regularity modulo an ideal is transported by a ring isomorphism. -/
private theorem pt318_koszul_transport {A B : Type} [CommRing A] [CommRing B] (E : A ≃+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : J = I.map (E : A →+* B)) {r : ℕ} (u : Fin r → A)
    (hu : Koszul.IsKoszulRegular fun i ↦ Ideal.Quotient.mk I (u i)) :
    Koszul.IsKoszulRegular fun i ↦ Ideal.Quotient.mk J (E (u i)) := by
  let F : A ⧸ I ≃+* B ⧸ J := Ideal.quotientEquiv I J E hIJ
  let : Algebra (A ⧸ I) (B ⧸ J) := F.toRingHom.toAlgebra
  have : Module.Flat (A ⧸ I) (B ⧸ J) := RingHom.Flat.of_bijective F.bijective
  exact Koszul.isKoszulRegular_map_of_flat (fun i ↦ Ideal.Quotient.mk I (u i)) hu

/-- The list of Lemma A.4.1.3 for a polynomial ring over `S_(p)` whose variables are split into
a block `β` carrying a framed presentation and a complementary block `κ`, with arbitrary lifts
of the images of the `κ`-variables. -/
private theorem pt318_split_list (p : Nat.Primes) {R₂ : Type} [CommRing R₂] [Algebra S R₂] {d : ℕ}
    {g : Chart S R₂ d} (T : FramedPresentation g) {N n : ℕ} (κ : Fin n → Fin N)
    (β : Fin T.vars → Fin N) (hb : Function.Bijective (Fin.append κ β))
    (ψ : MvPolynomial (Fin N) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R₂)
    (hβ : ∀ j, ψ (MvPolynomial.X (β j)) = (1 : Sp p) ⊗ₜ[S] T.data.ε (MvPolynomial.X j))
    (w : Fin n → R₂) (hκ : ∀ j, ψ (MvPolynomial.X (κ j)) = (1 : Sp p) ⊗ₜ[S] w j)
    (a : Fin n → MvPolynomial (Fin T.vars) (Sp p))
    (ha : ∀ j, epsAt p T.toPolynomialPresentation (a j) = (1 : Sp p) ⊗ₜ[S] w j)
    (v : Fin (T.data.arity + n) → MvPolynomial (Fin N) (Sp p))
    (hv : v = Fin.append (fun i ↦ MvPolynomial.rename β (toSp p _ (T.data.equation i)))
      (fun j ↦ MvPolynomial.X (κ j) - MvPolynomial.rename β (a j))) :
    Ideal.span (Set.range v) = RingHom.ker ψ.toRingHom ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin N) (Sp p)) (List.ofFn v) ∧
    Koszul.IsKoszulRegular (fun i ↦ Ideal.Quotient.mk
      (Ideal.span {algebraMap S (MvPolynomial (Fin N) (Sp p)) h}) (v i)) ∧
    Koszul.IsKoszulRegular (fun i ↦ Ideal.Quotient.mk
      (phIdeal p (MvPolynomial (Fin N) (Sp p))) (v i)) := by
  obtain ⟨R₁, _, _, d₁, g₁, T₁, rfl, hT₁⟩ := pt318_exists_frame n
  obtain ⟨f, hf⟩ := hT₁ R₂ w
  have hlift : ∀ i, epsAt p T.toPolynomialPresentation (a i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i)) := fun i ↦ by rw [ha, hf]
  let E : MvPolynomial (Fin (T₁.vars + T.vars)) (Sp p) ≃ₐ[Sp p] MvPolynomial (Fin N) (Sp p) :=
    MvPolynomial.renameEquiv (Sp p) (Equiv.ofBijective _ hb)
  have hEX : ∀ k, E (MvPolynomial.X k) = MvPolynomial.X (Fin.append κ β k) := fun k ↦
    MvPolynomial.rename_X _ _
  have hEt : ∀ b, E (targetInclusion p T₁ T b) = MvPolynomial.rename β b := by
    have : E.toAlgHom.comp (targetInclusion p T₁ T) = MvPolynomial.rename β := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      change E (MvPolynomial.rename (Fin.natAdd T₁.vars) (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X, hEX, Fin.append_right, MvPolynomial.rename_X]
    exact fun b ↦ AlgHom.congr_fun this b
  have hvE : ∀ k, v k = E (graphList p T₁ T a k) := by
    intro k
    rw [hv, graphList]
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left, hEt]
    · rw [Fin.append_right, Fin.append_right, map_sub, hEt, hEX, Fin.append_left]
  have hψ : ∀ z, ψ (E z) = graphAug p T₁ T f z := by
    have : ψ.comp E.toAlgHom = graphAug p T₁ T f := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      change ψ (E (MvPolynomial.X k)) = _
      rw [hEX, graphAug, MvPolynomial.aeval_X]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [Fin.append_left, Fin.append_left, hκ, hf]
      · rw [Fin.append_right, Fin.append_right, hβ]
    exact fun z ↦ AlgHom.congr_fun this z
  obtain ⟨hspan, hreg⟩ := graphList_regular p T₁ T f a hlift
  have hmapS : ∀ s : S, E (algebraMap S _ s) = algebraMap S _ s := fun s ↦ by
    rw [IsScalarTower.algebraMap_apply S (Sp p) (MvPolynomial (Fin (T₁.vars + T.vars)) (Sp p)),
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  obtain rfl : v = fun k ↦ E (graphList p T₁ T a k) := funext hvE
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr : Ideal.span (Set.range fun k ↦ E (graphList p T₁ T a k)) =
        Ideal.map E (graphIdeal p T₁ T f) := by
      rw [← hspan, Ideal.map_span, ← Set.range_comp]
      rfl
    ext z
    rw [hr, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hψ x).trans hx
    · intro hz
      obtain ⟨x, rfl⟩ := E.surjective z
      exact ⟨x, (hψ x).symm.trans hz, rfl⟩
  · have hl : List.ofFn (fun k ↦ E (graphList p T₁ T a k)) =
        (List.ofFn (graphList p T₁ T a)).map E := List.map_ofFn.symm
    rw [hl]
    exact (E.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x ↦ map_mul E r x))).mp hreg
  · refine pt318_koszul_transport E.toRingEquiv _ _ ?_ _
      (graphList_koszul_mod_h p T₁ T f a hlift)
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z ↦ Ideal.span {z}) (hmapS h).symm
  · refine pt318_koszul_transport E.toRingEquiv _ _ ?_ _
      (graphList_koszul_mod_ph p T₁ T f a hlift)
    rw [phIdeal, phIdeal, Ideal.map_span, Set.image_pair]
    exact congrArg₂ (fun y z ↦ Ideal.span {y, z}) (map_natCast E _).symm (hmapS h).symm

end Pt318Helpers

/-! ### Compatibility of the evaluations with the precision transitions; string extensions of
Lemmas 4.1.3 and 4.1.9 -/

section Graphs

variable (Ch : Choices) (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.4.2.9, p. 514, `lem:affdiag-evaluation`, with Lemma 4.2.10,
p. 48. The evaluations `e_{p,m,σ}` (rationalized, in `D_{p,m}(R)[1/p]`) are compatible with
reduction from precision `m + 1` to `m`, where the reduction of the target is the canonical
continuous reduction `dpStep : D_{p,m+1}(R) → D_{p,m}(R)` (rationalized by `ratStep`), and the
reduction of the source is the precision step of `J_{p,•}` followed by `S_{m+1} ⊗ − → S_m ⊗ −`. -/
theorem evalStep (m : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ)) :
    evalSm (m+1) Ch p σ hs ≫ ratStep m (dpStep m p (last.obj σ)) =
      (toSmC (m+1)).map (primeStep Ch p m σ hs) ≫
        (toSmStep m).app (primeComplex Ch p m σ hs) ≫ (resStepN m).map (evalSm m Ch p σ hs) := by
  sorry

/-- Paper: Complete Lemma A.4.1.3, p. 506, `lem:i46-graph-list`, applied to the graph of
a string (Definition 4.2.3, p. 45). The printed regular list of the graph `P_σ → R_b`, with the
individual lifts: the chosen equations of the last presentation (in its block of variables)
followed, for the nonfinal variables `κ j` in increasing order, by the differences
`x_{κ j} − a_j` with `a_j` any polynomial in the last block lifting the augmentation of `x_{κ j}`.
This list generates `I_σ`, is regular, and remains Koszul regular modulo `h` and modulo `(p, h)`.
(An unspecified regular generating list, as in `idealAt_regular`, does not certify the printed
list for each choice of lifts.) -/
theorem regularWithLifts (σ : Str) (hs : SpecialNonempty (last.obj σ))
    {n : ℕ} (κ : Fin n ↪o Fin (vars Ch σ hs))
    (split : ∀ j, j ∈ Set.range κ ↔ j ∉ Set.range (blockEmb Ch σ hs (Fin.last σ.len)))
    (a : Fin n → Pₚ[posVars Ch σ hs (Fin.last σ.len)])
    (ha : ∀ j, epsAt p (posPres Ch σ hs (Fin.last σ.len)).toPolynomialPresentation (a j) =
      augAt Ch p σ hs (MvPolynomial.X (κ j))) :
    let B := MvPolynomial.rename (blockEmb Ch σ hs (Fin.last σ.len)) (R := Sp p)
    let T := posPres Ch σ hs (Fin.last σ.len)
    let v := Fin.append (fun i ↦ B (toSp p _ (T.data.equation i)))
      (fun j ↦ MvPolynomial.X (κ j) - B (a j))
    Ideal.span (Set.range v) = idealAt Ch p σ hs ∧
    RingTheory.Sequence.IsRegular Pₚ[vars Ch σ hs] (List.ofFn v) ∧
    Koszul.IsKoszulRegular (fun i ↦ Ideal.Quotient.mk
      (Ideal.span {algebraMap S Pₚ[vars Ch σ hs] h}) (v i)) ∧
    Koszul.IsKoszulRegular (fun i ↦ Ideal.Quotient.mk
      (phIdeal p Pₚ[vars Ch σ hs]) (v i)) := by
  have hX : ∀ k, augAt Ch p σ hs (MvPolynomial.X k) =
      (1 : Sp p) ⊗ₜ[S] aug Ch σ hs (MvPolynomial.X k) := fun k ↦ MvPolynomial.aeval_X _ k
  exact pt318_split_list p (posPres Ch σ hs (Fin.last σ.len)) κ
    (blockEmb Ch σ hs (Fin.last σ.len)) (pt318_append_bijective κ _ split) (augAt Ch p σ hs)
    (fun j ↦ (hX _).trans (congrArg _ (pt318_aug_lastBlock Ch σ hs j)))
    (fun j ↦ aug Ch σ hs (MvPolynomial.X (κ j))) (fun j ↦ hX _) a (fun j ↦ (ha j).trans (hX _))
    _ rfl

/-- Paper: Complete Lemma A.4.1.10, p. 509, `lem:primeaff-lastvertex`, applied to the
faces of Definition 4.2.3, p. 45. A face `ι : τ → σ` of strings inducing the identity on the last
algebra (the face may omit the last position, e.g. the first endpoint of `(1_R)`) induces
quasi-isomorphisms of the completed graph complexes `J_p(P_τ, I_τ) → J_p(P_σ, I_σ)` and of the
finite-precision complexes `J_{p,m}` for every printed precision `m ≥ 1` (before any
`(p, h)`-completion of the finite complexes). -/
theorem faceQuasiIso {τ σ : Str} (ι : τ ⟶ σ)
    (hs : SpecialNonempty (last.obj σ)) (e : last.obj τ = last.obj σ)
    (he : last.map ι = eqToHom e) :
    QuasiIso (faceComplete p _ (faceVars Ch ι hs) _ (idealAt_face Ch p ι hs)) ∧
      ∀ m, 1 ≤ m → QuasiIso (faceHPrecStr Ch p m ι hs) := by
  sorry

end Graphs

end Masullo.ADI.AffineDiagram
