module

public import Masullo.AppendixA.Globalisation.SmoothApproximation
import Masullo.AppendixA.Comparisons.CompletedBases_Imports

/-! Complete, Appendix A.

ADI v1, §6.1 "Specialization and completion", pp. 80–81 (TeX lines 5635–5669): Definition 6.1.1
(`def:i46-comparison-bases`), Definition 6.1.2 (`def:i46-p-completion`) and the base ring maps of
Definition 6.1.3 (`def:i46-frobenius-basechange`). The two local complexes of Definition 6.1.3 and
Lemma 6.1.4 are in `Sec6b`, Lemmas 6.1.5–6.1.6 and the comparison conditions of Theorem 6.1.7 in
`Sec6c`, and Theorem 6.1.7 through Proposition 6.1.9 in `Sec6`.

Conventions (all four files).
* Definition 6.1.1 introduces no new objects: `S_m = S/(hᵐ)` is `Sm m` (`Sec4f`), the thickening
  `X^{(m)} = X ×_{Spec S} Spec S_m` is `EtaleSite.thickening f (m - 1)` (`Sec3n`, indexed by `m - 1`),
  `X₀ = X^{(1)} = EtaleSite.thickening f 0`, `𝒦_X` is a model `M : GlobalModel f` (Proposition 5.6.2)
  and `C_q(X) = Cq M` (Definition 5.9.1). All comparisons are made on the small étale site of `X₀`.
* `D_p = ℤ_p[[h]]` is the `(p, h)`-adic completion `AdicCompletion (phIdeal p S) S` of `S`, the ring
  `A_p` of §4.1 (identified with `ℤ_p⟦X⟧`, `h ↦ X`, by `exists_apEquiv_adic`); `Ŝ → D_p` is `shToDp`.
* Derived `p`-completion (6.1.2) is the printed Milnor model `R lim_a cofib(pᵃ)` on complexes of
  `Ŝ`-modules (`pCompletion`), with its descent `pCompletionD` to `D(Ŝ)`. The `D_p`-action that the
  page puts on the completion ("we may take the derived limit in `D_p`-modules") is recorded by
  `DPCompletion`: a functor `D(Ŝ) → D(D_p)` lifting `pCompletionD` along restriction of scalars,
  receiving the universal arrow from `− ⊗^L_Ŝ D_p` to derived `p`-complete objects of `D(D_p)`.
* The Frobenius lift `φ` of `D_p` (`frobDp`) and `φ̄ : D_p/(h) → D_p/(d_p)` (`frobBar`), along which
  `𝔛_p^{(1)}` is formed, are constructed here. -/

public section
noncomputable section
namespace Masullo.ADI.Comparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI Masullo.ADI.AffineDiagram Masullo.ADI.Globalization Masullo.ADI.Primewise
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S

variable (p : Nat.Primes)

/-! ### Definition 6.1.2: the completed base `D_p` and derived `p`-completion -/

section CompletedBase

/-- Paper: Complete Definition A.6.1.2, p. 563. The ideal `(h)` of `S` lies in `(p, h)`. -/
theorem span_h_le_phIdeal : Ideal.span (Set.singleton h) ≤ phIdeal p S :=
  Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))

/-- Paper: Complete Definition A.6.1.2, p. 563. The reductions `Ŝ → S/(h)ⁿ → S/(p, h)ⁿ` are compatible. -/
theorem shToDp_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (phIdeal p S) hle).comp
        ((Ideal.Quotient.factor (Ideal.pow_right_mono (span_h_le_phIdeal p) n)).comp
          (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) n).toRingHom) =
      (Ideal.Quotient.factor (Ideal.pow_right_mono (span_h_le_phIdeal p) m)).comp
          (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m).toRingHom := by
  ext x
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  apply Ideal.Quotient.eq.mpr
  have ha : a.val m - a.val n ∈ (Ideal.span (Set.singleton h) ^ m • ⊤ : Ideal S) :=
    SModEq.sub_mem.mp (a.property hle)
  have hb : a.val n - a.val m ∈ Ideal.span (Set.singleton h) ^ m := by
    simpa only [smul_eq_mul, Ideal.mul_top, neg_sub] using
      (Ideal.span _ ^ m • ⊤ : Ideal S).neg_mem ha
  exact Ideal.pow_right_mono (span_h_le_phIdeal p) m hb

/-- Paper: Complete Definition A.6.1.2, p. 563 ("If `L` is a complex over `Ŝ`, this reduction is a complex over
`Ŝ/pᵃŜ = D_p/pᵃD_p`"). The completion map `Ŝ = ℤ[[h]] → D_p = ℤ_p[[h]]`, induced by the
compatible reductions `Ŝ → S/(p, h)ⁿ`. -/
def shToDp : Sh →+* Dp[p] :=
  AdicCompletion.liftRingHom (phIdeal p S)
    (fun n ↦ (Ideal.Quotient.factor (Ideal.pow_right_mono (span_h_le_phIdeal p) n)).comp
      (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) n).toRingHom)
    (fun hle ↦ shToDp_compat p hle)

/-- The completion map is the lift of the quotient maps from the Taylor completion. -/
theorem shToDp_def :
    shToDp p = AdicCompletion.liftRingHom (phIdeal p S)
      (fun n ↦ (Ideal.Quotient.factor (Ideal.pow_right_mono (span_h_le_phIdeal p) n)).comp
        (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) n).toRingHom)
      (fun hle ↦ shToDp_compat p hle) := by rfl

/-- Paper: Complete Definition A.6.1.2, p. 563, display (ADI 6.1.2). The derived reduction `cofib(p^{a+1} : L → L)`
modulo `p^{a+1}`, functorial in the complex `L` of `Ŝ`-modules (the printed index `a ≥ 1` is
`a + 1`). -/
@[expose] def pStage (a : ℕ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj L := CochainComplex.mappingCone (((p.val : Sh)) ^ (a + 1) • 𝟙 L)
  map φ := CochainComplex.mappingCone.map _ _ φ φ (by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id L := CochainComplex.mappingCone.map_id _
  map_comp φ ψ := CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- Paper: Complete Definition A.6.1.2, p. 563. The square defining the transition `cofib(p^{a+2}) → cofib(p^{a+1})`
(multiplication by `p` on the source, the identity on the target). -/
theorem pStep_comm (a : ℕ) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    (((p.val : Sh)) ^ (a + 1 + 1) • 𝟙 L) ≫ 𝟙 L =
      ((p.val : Sh) • 𝟙 L) ≫ (((p.val : Sh)) ^ (a + 1) • 𝟙 L) := by
  rw [Category.comp_id, Linear.comp_smul, Category.comp_id, smul_smul, ← pow_succ]

/-- Paper: Complete Definition A.6.1.2, p. 563. The transitions of the tower are natural in `L`. -/
theorem pStep_naturality (a : ℕ) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L') :
    (pStage p (a + 1)).map φ ≫
        CochainComplex.mappingCone.map _ _ ((p.val : Sh) • 𝟙 L') (𝟙 L') (pStep_comm p a L') =
      CochainComplex.mappingCone.map _ _ ((p.val : Sh) • 𝟙 L) (𝟙 L) (pStep_comm p a L) ≫
        (pStage p a).map φ := by
  dsimp only [pStage]
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Paper: Complete Definition A.6.1.2, p. 563, display (ADI 6.1.2). The transition
`cofib(p^{a+2}) → cofib(p^{a+1})` of the tower of derived reductions modulo powers of `p`. -/
@[expose] def pStep (a : ℕ) : pStage p (a + 1) ⟶ pStage p a where
  app L := CochainComplex.mappingCone.map _ _ ((p.val : Sh) • 𝟙 L) (𝟙 L) (pStep_comm p a L)
  naturality _ _ φ := pStep_naturality p a φ

/-- Paper: Complete Definition A.6.1.2, p. 563, display (ADI 6.1.2). The derived `p`-completion
`L^{∧,L}_p = R lim_{a ≥ 1} cofib(pᵃ : L → L)`, the Milnor model (`milnorFunctor`, Proposition 4.2.16)
of the derived limit of the tower of cones, as a functor on complexes of `Ŝ`-modules. Its
`D_p`-action is recorded by `DPCompletion`. -/
@[expose] def pCompletion :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (Functor.ofOpSequence (pStep p)).flip ⋙ milnorFunctor

end CompletedBase

section Sec6aCone

private theorem sec6a_quasiIso_cone_map {R : Type} [CommRing R]
    {K L K' L' : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (comm : f ≫ v = u ≫ g) [QuasiIso u] [QuasiIso v] :
    QuasiIso (CochainComplex.mappingCone.map f g u v comm) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let t := DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f g u v comm)
  exact Pretriangulated.isIso₃_of_isIso₁₂ t
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map u)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map v)))

end Sec6aCone

section CompletedBase

/-- Paper: Complete Definition A.6.1.2, p. 563. Derived `p`-completion preserves quasi-isomorphisms (cones,
countable products and mapping fibres do). -/
theorem pCompletion_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (ComplexShape.up ℤ)).IsInvertedBy
      (pCompletion p ⋙ DerivedCategory.Q) := by
  intro K L f hf
  have hq : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff _).mp hf
  let α := (Functor.ofOpSequence (pStep p)).flip.map f
  have hstage (n : ℕ) : QuasiIso (α.app (op n)) := by
    exact sec6a_quasiIso_cone_map _ _ f f
      (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  have hp : QuasiIso (Limits.Pi.map fun n : ℕ ↦ α.app (op n)) := by
    let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
      (A := ModuleCat.{0} Sh) (I := ℕ)
    let τ : Discrete.functor (fun n : ℕ ↦ ((Functor.ofOpSequence (pStep p)).flip.obj K).obj (op n)) ⟶
        Discrete.functor (fun n : ℕ ↦ ((Functor.ofOpSequence (pStep p)).flip.obj L).obj (op n)) :=
      Discrete.natTrans fun n ↦ α.app (op n.as)
    exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ (.up ℤ)) τ
      fun n ↦ (HomologicalComplex.mem_quasiIso_iff _).mpr (hstage n.as)
  have hc := @sec6a_quasiIso_cone_map Sh _ _ _ _ _ (towerShift _) (towerShift _)
    _ _ (towerShift_naturality α) hp hp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((CochainComplex.quasiIso_shift_iff _ (-1)).mpr hc)

/-- Paper: Complete Definition A.6.1.2, p. 563, display (ADI 6.1.2). Derived `p`-completion as an endofunctor of
`D(Ŝ)`, induced from `pCompletion`. -/
@[expose] def pCompletionD :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  Localization.lift (pCompletion p ⋙ DerivedCategory.Q) (pCompletion_inverts p) DerivedCategory.Q

/-- Paper: Complete Definition A.6.1.2, p. 563. `pCompletionD` is computed by `pCompletion` on complexes. -/
@[expose] def pCompletionDIso :
    DerivedCategory.Q ⋙ pCompletionD p ≅ pCompletion p ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

/-- Paper: Complete Definition A.6.1.2, p. 563 ("Thus we may take the derived limit in `D_p`-modules"). An object
`Y` of `D(D_p)` is derived `p`-complete: it receives no nonzero map from an object on which `p` acts
invertibly (equivalently `R Hom(ℤ[1/p], Y) = 0`, the shifts of such objects being of the same kind). -/
@[expose] def DpComplete (Y : DerivedCategory (ModuleCat.{0} Dp[p])) : Prop :=
  ∀ W : DerivedCategory (ModuleCat.{0} Dp[p]), IsIso (p.val • 𝟙 W) → Subsingleton (W ⟶ Y)

/-- Paper: Complete Definition A.6.1.2, p. 563. `u : A → Y` exhibits `Y` as the derived `p`-completion of `A` in
`D(D_p)`: `Y` is derived `p`-complete and every map from `A` to a derived `p`-complete object factors
uniquely through `u`. -/
@[expose] def Universal (A Y : DerivedCategory (ModuleCat.{0} Dp[p])) (u : A ⟶ Y) : Prop :=
  DpComplete p Y ∧ ∀ Z, DpComplete p Z → Function.Bijective (fun v : Y ⟶ Z ↦ u ≫ v)

/-- Paper: Complete Definition A.6.1.2, p. 563, display (ADI 6.1.2), with the sentence after it ("this reduction is a
complex over `Ŝ/pᵃŜ = D_p/pᵃD_p`. Thus we may take the derived limit in `D_p`-modules. This gives the
action of `D_p` on the completion"). The derived `p`-completion with its `D_p`-action: a functor
`F : D(Ŝ) → D(D_p)` whose restriction of scalars along `Ŝ → D_p` is `pCompletionD` (`res`), together
with the natural comparison `u : C ⊗^L_Ŝ D_p → F(C)` from extension of scalars, which is the universal
arrow to derived `p`-complete objects of `D(D_p)` (`spec`). This is the comparison map of
Lemma 6.1.8 and of Lemma 7.6.3 (p. 101), which extends (6.1.7) along maps from `D_p`. -/
structure DPCompletion where
  /-- The completion as a complex of `D_p`-modules. -/
  F : DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} Dp[p])
  /-- Its underlying complex over `Ŝ` is the Milnor model (6.1.2). -/
  res : F ⋙ (ModuleCat.restrictScalars (shToDp p)).mapDerivedCategory ≅ pCompletionD p
  /-- The comparison from extension of scalars. -/
  u : (totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).functor ⟶ F
  /-- The comparison is the universal arrow to derived `p`-complete objects. -/
  spec : ∀ C, Universal p _ _ (u.app C)

/-- Paper: Complete Definition A.6.1.2, p. 563 ("This gives the action of `D_p` on the completion"). The derived
`p`-completion carries its `D_p`-action: a `DPCompletion` exists. -/
theorem exists_dpCompletion : Nonempty (DPCompletion p) := by
  sorry

end CompletedBase

section Sec6aBaseRing

private theorem sec6a_phIdeal_fg : (phIdeal p S).FG :=
  Submodule.fg_span (Set.finite_singleton _ |>.insert _)

end Sec6aBaseRing

section CompletedBase

/-- Paper: Complete Definition A.6.1.2, p. 563. Non-vacuity of `DpComplete` and `Universal`: `D_p` in degree `0`
is a nonzero derived `p`-complete object, and its identity is a universal arrow. -/
theorem dpComplete_witness :
    let Y := DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{0} Dp[p])
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]))
    DpComplete p Y ∧ ¬ IsZero Y ∧ Universal p Y Y (𝟙 Y) := by
  dsimp only
  let R := Dp[p]
  let M := ModuleCat.of R R
  let Y := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M
  let J := (phIdeal p S).map (algebraMap S R)
  have : IsAdicComplete J R := AdicCompletion.isAdicComplete_self _ (sec6a_phIdeal_fg p)
  have hp : (p.val : R) ∈ J := by
    have hpS : (p.val : S) ∈ phIdeal p S := Ideal.subset_span (Set.mem_insert _ _)
    rw [← map_natCast (algebraMap S R)]
    exact Ideal.mem_map_of_mem _ hpS
  let := KoszulCompletion.derivedCountableProducts R
  have hc : IsDerivedCompleteAt Y (p.val : R) := by
    apply (DerivedCompleteRecurrence.isDerivedCompleteAt_single_iff_bijective_recurrence M _).mpr
    have he : DerivedCompleteRecurrence.recurrence (M := R) (p.val : R) =
        TauCeti.telescope R (p.val : R) := by
      ext x n
      rw [DerivedCompleteRecurrence.recurrence_apply, TauCeti.telescope_apply]
    change Function.Bijective (DerivedCompleteRecurrence.recurrence (M := R) (p.val : R))
    rw [he]
    exact (TauCeti.IsDerivedComplete.of_isAdicComplete (I := J) (M := R)).bijective hp
  have hY : DpComplete p Y := by
    intro W hW
    have : IsIso ((p.val : R) • 𝟙 W) := by
      rwa [Nat.cast_smul_eq_nsmul]
    have hbij : Function.Bijective (fun f : W ⟶ Y ↦ ((p.val : R) • 𝟙 W) ≫ f) :=
      ⟨fun _ _ he ↦ (cancel_epi _).mp he,
        fun f ↦ ⟨inv ((p.val : R) • 𝟙 W) ≫ f, IsIso.hom_inv_id_assoc _ _⟩⟩
    have hz (f : W ⟶ Y) : f = 0 :=
      DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc hbij f
    exact ⟨fun f g ↦ (hz f).trans (hz g).symm⟩
  change DpComplete p Y ∧ ¬ IsZero Y ∧ Universal p Y Y (𝟙 Y)
  refine ⟨hY, ?_, hY, fun Z _ ↦ ?_⟩
  · intro hz
    let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} R) 0).app M
    have hzM : IsZero M :=
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).map_isZero hz).of_iso e.symm
    obtain ⟨eR, _⟩ := exists_apEquiv_adic p
    have : Nontrivial Dp[p] := eR.toEquiv.nontrivial
    exact (zero_ne_one : (0 : Dp[p]) ≠ 1) ((ModuleCat.isZero_iff_subsingleton.mp hzM).elim 0 1)
  · simp only [Category.id_comp]
    exact Function.bijective_id

/-- Paper: Complete Definition A.6.1.2, p. 563. The closed fibre `Z ×_ℤ 𝔽_p` at `p` of a scheme `Z`. -/
def closedFibre (Z : Scheme.{0}) : Scheme.{0} :=
  pullback (specZIsTerminal.from Z) (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.val))))

/-- Paper: Complete Definition A.6.1.2, p. 563. The immersion `i_p : Z ×_ℤ 𝔽_p → Z` of the closed fibre. -/
def ip (Z : Scheme.{0}) : closedFibre p Z ⟶ Z := pullback.fst _ _

/-- Paper: Complete Definition A.6.1.2, p. 563. `i_p` is a closed immersion (base change of `Spec 𝔽_p → Spec ℤ`). -/
theorem isClosedImmersion_ip (Z : Scheme.{0}) : IsClosedImmersion (ip p Z) := by
  let f := CommRingCat.ofHom (Int.castRingHom (ZMod p.val))
  have : IsClosedImmersion (Spec.map f) :=
    IsClosedImmersion.spec_of_surjective f ZMod.intCast_surjective
  change IsClosedImmersion (pullback.fst (specZIsTerminal.from Z) (Spec.map f))
  infer_instance

end CompletedBase

section Sec6aCompletionWitness

open CochainComplex

private theorem sec6a_pStep_inr (n : ℕ) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    (mappingCone.inr ((p.val : Sh) ^ (n + 1 + 1) • 𝟙 L) :
      L ⟶ (pStage p (n + 1)).obj L) ≫ (pStep p n).app L =
    (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 L) :
      L ⟶ (pStage p n).obj L) := by
  dsimp only [pStage, pStep]
  rw [mappingCone.map_eq_mapOfHomotopy, mappingCone.triangleMapOfHomotopy_comm₂, Category.id_comp]

private theorem sec6a_milnor_lift {T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    {L : CochainComplex (ModuleCat.{0} Sh) ℤ} (ι : ∀ n : ℕ, L ⟶ T.obj (op n))
    (hι : ∀ n : ℕ, ι (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op = ι n) :
    ∃ i : L ⟶ milnor T, ∀ n, i ≫ milnorProj T n = ι n := by
  let l : L ⟶ towerProd T := Pi.lift ι
  have hl : l ≫ towerShift T = 0 := by
    dsimp only [l, towerShift, towerProd]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, Pi.lift_comp_π,
      ← Category.assoc, Pi.lift_comp_π, hι, sub_self]
    exact zero_comp.symm
  let i := mappingCocone.lift (towerShift T) l 0 (by
    simp only [hl, HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero, add_zero])
  refine ⟨i, fun n ↦ ?_⟩
  let π : towerProd T ⟶ T.obj (op n) := Pi.π (fun m : ℕ ↦ T.obj (op m)) n
  calc
    _ = (i ≫ mappingCocone.fst (towerShift T)) ≫ π := (Category.assoc i _ π).symm
    _ = l ≫ π := congrArg (· ≫ π) (mappingCocone.lift_fst _ _ _ _)
    _ = ι n := Pi.lift_comp_π ι n

private theorem sec6a_single_cone_inr_ne_zero {R k : Type} [CommRing R] [CommRing k] [Nontrivial k]
    (r : R →+* k) (a : R) (ha : r a = 0) :
    DerivedCategory.Q.map (mappingCone.inr (a • 𝟙
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R)))) ≠ 0 := by
  intro hz
  let M := ModuleCat.of R R
  let single := HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0
  let F := DerivedCategory.singleFunctor (ModuleCat.{0} R) 0
  let f : single.obj M ⟶ single.obj M := a • 𝟙 (single.obj M)
  let t := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht : 𝟙 t.obj₂ ≫ t.mor₂ = 0 := (Category.id_comp t.mor₂).trans hz
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ t
    (DerivedCategory.mappingCone_triangle_distinguished f) _ ht
  obtain ⟨u, hu⟩ := F.map_surjective (show F.obj M ⟶ F.obj M from g)
  have hf : single.map (a • 𝟙 M) = f :=
    (single.map_smul a (𝟙 M)).trans (congrArg (a • ·) (single.map_id M))
  have ht₁ : F.map (a • 𝟙 M) = t.mor₁ :=
    congrArg (fun v : single.obj M ⟶ single.obj M ↦ DerivedCategory.Q.map v) hf
  have hsplit : u ≫ (a • 𝟙 M) = 𝟙 M := F.map_injective (calc
    _ = F.map u ≫ F.map (a • 𝟙 M) := F.map_comp _ _
    _ = g ≫ t.mor₁ := congrArg₂ (· ≫ ·) hu ht₁
    _ = 𝟙 t.obj₂ := hg.symm
    _ = F.map (𝟙 M) := (F.map_id M).symm)
  have hone : a * u (1 : R) = 1 :=
    congrArg (fun v : M ⟶ M ↦ v (1 : R)) hsplit
  exact zero_ne_one (by
    simpa only [map_mul, ha, zero_mul, map_one] using congrArg r hone)

end Sec6aCompletionWitness

section CompletedBase

/-- Paper: Complete Definition A.6.1.2, p. 563. Non-vacuity: the derived `p`-completion of `Ŝ` (in degree `0`) is
nonzero, `Ŝ → D_p` does not kill `h`, and the closed fibre of `Spec ℤ` at `p` is nonempty. -/
theorem completion_witness :
    ¬ IsZero (DerivedCategory.Q.obj ((pCompletion p).obj
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of Sh Sh)))) ∧
      shToDp p (algebraMap S Sh h) ≠ 0 ∧ Nonempty ↥(closedFibre p (Spec (CommRingCat.of ℤ))) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨?_, ?_, ?_⟩
  · let L := (HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of Sh Sh)
    let T := (Functor.ofOpSequence (pStep p)).flip.obj L
    let ι (n : ℕ) : L ⟶ T.obj (op n) :=
      CochainComplex.mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 L)
    have hι (n : ℕ) : ι (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op = ι n := by
      change ι (n + 1) ≫ ((Functor.ofOpSequence (pStep p)).map
        (homOfLE (Nat.le_succ n)).op).app L = ι n
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact sec6a_pStep_inr p n L
    obtain ⟨i, hi⟩ := sec6a_milnor_lift ι hι
    intro hz
    let Q : CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
      DerivedCategory.Q
    have hz' : IsZero (Q.obj (milnor T)) := hz
    have hi₀ : Q.map i = 0 := hz'.eq_of_tgt _ _
    have hzero : Q.map (ι 0) = 0 := calc
      _ = Q.map (i ≫ milnorProj T 0) :=
        congrArg (fun v : L ⟶ T.obj (op 0) ↦ Q.map v) (hi 0).symm
      _ = Q.map i ≫ Q.map (milnorProj T 0) := Q.map_comp _ _
      _ = 0 := (congrArg (· ≫ Q.map (milnorProj T 0)) hi₀).trans zero_comp
    let r := (Int.castRingHom (ZMod p.val)).comp Masullo.ADII.completedBaseAug
    have hp : r ((p.val : Sh) ^ (0 + 1)) = 0 := by
      rw [zero_add, pow_one, map_natCast, ZMod.natCast_self]
    exact sec6a_single_cone_inr_ne_zero r _ hp hzero
  · have hmap : shToDp p (algebraMap S Sh h) = algebraMap S Dp[p] h := by
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [shToDp, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.factor_mk]
    obtain ⟨e, he⟩ := exists_apEquiv_adic p
    rw [hmap]
    intro hx
    have hX : (PowerSeries.X : PowerSeries (PadicInt p.val)) = 0 := by
      rw [← toAp_h p, ← he h, hx, map_zero]
    exact PowerSeries.X_ne_zero hX
  · let Z := Spec (CommRingCat.of ℤ)
    let B := Spec (CommRingCat.of (ZMod p.val))
    let f : Z ⟶ Z := specZIsTerminal.from Z
    let g : B ⟶ Z := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.val)))
    have hf : f = 𝟙 Z := specZIsTerminal.hom_ext f (𝟙 Z)
    have : IsIso f := hf ▸ inferInstanceAs (IsIso (𝟙 Z))
    have : IsIso (pullback.snd f g) := inferInstance
    have hB : Nonempty B := inferInstanceAs (Nonempty (PrimeSpectrum (ZMod p.val)))
    exact Nonempty.map (inv (pullback.snd f g)) hB

end CompletedBase

/-! ### Definition 6.1.3: the Frobenius lift and the base change `φ̄` -/

section Frobenius

/-- Paper: Complete Definition A.6.1.3, p. 563 ("the Frobenius lift `φ` which fixes `ℤ_p` and sends `q` to
`q^p`"). There is a unique ring endomorphism of `D_p` extending `q ↦ q^p` on `S` (it is automatically
`(p, h)`-adically continuous). -/
theorem exists_frobDp : ∃! φ : Dp[p] →+* Dp[p],
    ∀ s : S, φ (algebraMap S Dp[p] s) = algebraMap S Dp[p] (Polynomial.expand ℤ p.val s) := by
  let I := phIdeal p S
  let J := I.map (algebraMap S Dp[p])
  let f := (algebraMap S Dp[p]).comp (Polynomial.expand ℤ p.val).toRingHom
  have : IsAdicComplete J Dp[p] := AdicCompletion.isAdicComplete_self _ (sec6a_phIdeal_fg p)
  have hf : I.map f ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    change Ideal.span {(p.val : S), algebraMap S S h} ≤ J.comap f
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hpS : (p.val : S) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      change f (p.val : S) ∈ J
      rw [map_natCast f, ← map_natCast (algebraMap S Dp[p])]
      exact Ideal.mem_map_of_mem _ hpS
    · have hh : Polynomial.expand ℤ p.val h = h * qInt p.val := by
        rw [h_mul_qInt p]
        simp only [Masullo.ADII.h, map_sub, Polynomial.expand_X, map_one, add_sub_cancel]
      have hhS : h ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      change algebraMap S Dp[p] (Polynomial.expand ℤ p.val h) ∈ J
      rw [hh, map_mul]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ hhS)
  refine ⟨AdicCompletion.liftOfComplete f hf,
    fun s ↦ AdicCompletion.liftOfComplete_algebraMap f hf s, ?_⟩
  intro φ hφ
  have hcomp : φ.comp (algebraMap S Dp[p]) = f := RingHom.ext hφ
  apply AdicCompletion.liftOfComplete_unique (sec6a_phIdeal_fg p) f hf _ hcomp
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  change (φ.comp (algebraMap S Dp[p])) s ∈ J
  rw [hcomp]
  exact hf (Ideal.mem_map_of_mem f hs)

/-- Paper: Complete Definition A.6.1.3, p. 563. The Frobenius lift `φ` of `D_p`. -/
def frobDp : Dp[p] →+* Dp[p] := (exists_frobDp p).exists.choose

/-- Paper: Complete Definition A.6.1.3, p. 563. `φ` fixes `ℤ` and sends `q` to `q^p`. -/
theorem frobDp_algebraMap (s : S) :
    frobDp p (algebraMap S Dp[p] s) = algebraMap S Dp[p] (Polynomial.expand ℤ p.val s) :=
  (exists_frobDp p).exists.choose_spec s

/-- Paper: Complete Definition A.6.1.3, p. 563, and Example 6.1.1, p. 84. `φ(h) = q^p − 1 = h · d_p` with
`d_p = [p]_q`. -/
theorem frobDp_h :
    frobDp p (algebraMap S Dp[p] h) = algebraMap S Dp[p] h * algebraMap S Dp[p] (qInt p.val) := by
  rw [frobDp_algebraMap, ← map_mul, h_mul_qInt p]
  congr 1
  simp only [Masullo.ADII.h, map_sub, Polynomial.expand_X, map_one, add_sub_cancel]

/-- Paper: Complete Definition A.6.1.3, p. 563, display (A.6.1.3). The map `φ̄ : D_p/(h) → D_p/(d_p)` induced by
`φ`, along which `𝔛_p^{(1)} = 𝔛_p ×̂_{Spf(D_p/(h)), φ̄} Spf(D_p/(d_p))` is formed; it descends since
`φ(h) = h d_p` (`frobDp_h`). -/
def frobBar : Dp[p] ⧸ Ideal.span {algebraMap S Dp[p] h} →+*
    Dp[p] ⧸ Ideal.span {algebraMap S Dp[p] (qInt p.val)} :=
  Ideal.quotientMap _ (frobDp p) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, frobDp_h,
      Ideal.mem_span_singleton]
    exact Dvd.intro_left _ rfl)

/-- Paper: Complete Definition A.6.1.3, p. 563. Restriction of scalars along `Ŝ → D_p` on `ℤ`-indexed complexes
(used to compare complexes of `D_p`-modules with derived `p`-completions of complexes over `Ŝ`). -/
@[expose] def resDp :
    CochainComplex (ModuleCat.{0} Dp[p]) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ModuleCat.restrictScalars (shToDp p)).mapHomologicalComplex (.up ℤ)


/-- Paper: Complete Definition A.6.1.3, p. 563. `φ̄` is induced by `φ`: `φ̄(x mod h) = φ(x) mod d_p`. -/
theorem frobBar_mk (x : Dp[p]) :
    frobBar p (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (frobDp p x) := by
  simp only [frobBar, Ideal.quotientMap_mk]

end Frobenius

section Sec6aQuotient

private theorem sec6a_quotient_mk_ne_zero {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) {t x : R} (ht : f t = 0) (hx : f x ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {t}) x ≠ 0 := by
  intro hzero
  have hle : Ideal.span {t} ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  exact hx (hle (Ideal.Quotient.eq_zero_iff_mem.mp hzero))

end Sec6aQuotient

section Frobenius

/-- Paper: Complete Definition A.6.1.3, p. 563, display (A.6.1.3), and Example 6.1.1, p. 84. Joint non-vacuity
witness for the Frobenius data: `φ(h) = h d_p`, `φ̄` is induced by `φ`, `p ≠ 0` in `D_p/(h) = ℤ_p`,
and `φ̄(1) ≠ 0` (so `D_p/(d_p) ≠ 0` and the base change `𝔛_p^{(1)}` is not formed over the zero
ring). -/
theorem frobenius_joint :
    let d := algebraMap S Dp[p] (qInt p.val)
    let x := algebraMap S Dp[p] h
    frobDp p x = x * d ∧ (∀ y : Dp[p],
      frobBar p (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (frobDp p y)) ∧
      (p.val : Dp[p] ⧸ Ideal.span {x}) ≠ 0 ∧ frobBar p (Ideal.Quotient.mk _ 1) ≠ 0 := by
  dsimp only
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let c := (PowerSeries.constantCoeff (R := PadicInt p.val)).comp e.toRingHom
  refine ⟨frobDp_h p, frobBar_mk p, ?_, ?_⟩
  · have hx : c (algebraMap S Dp[p] h) = 0 := by
      change PowerSeries.constantCoeff (e (algebraMap S Dp[p] h)) = 0
      rw [he, toAp_h, PowerSeries.constantCoeff_X]
    rw [← map_natCast (Ideal.Quotient.mk _)]
    apply sec6a_quotient_mk_ne_zero c hx
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr p.property.ne_zero
  · let r := (PadicInt.toZMod (p := p.val)).comp c
    have hd : r (algebraMap S Dp[p] (qInt p.val)) = 0 := by
      change PadicInt.toZMod (PowerSeries.constantCoeff (e (algebraMap S Dp[p] (qInt p.val)))) = 0
      rw [he, toAp_qInt_constantCoeff, map_natCast, ZMod.natCast_self]
    rw [frobBar_mk, map_one]
    exact sec6a_quotient_mk_ne_zero r hd (by rw [map_one]; exact one_ne_zero)

end Frobenius

end Masullo.ADI.Comparison
