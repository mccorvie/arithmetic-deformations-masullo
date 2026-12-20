module

public import Masullo.PartII.Chapter3.PrimeBase.PrimeCompletionIdealsExact
import Masullo.PartII.Chapter3.PrimeBase.PrimePrismWaveExact_Imports

/-! Complete, §II.3.6.2, pp. 194–195. The bounded prism at a rational prime. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeDivisorData

open CategoryTheory TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]
variable (G : PrimeDivisorData A) (p : Nat.Primes)

local instance instFactPrimePrismWaveExact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "B" => AdicCompletion H A
local notation "D" => Ideal.map (algebraMap A B) (G.J p)
local notation "Q" => A ⧸ G.J p
local notation "Qhat" => AdicCompletion (Ideal.span {(p.val : Q)}) Q

section

open scoped Pointwise TensorProduct

private theorem ppw352_compareAdic (K L : Ideal A) (hK : K.FG) (hL : L.FG)
    (h : K.radical = L.radical) : Nonempty (AdicCompletion K A ≃ₐ[A] AdicCompletion L A) := by
  let : TopologicalSpace A := K.adicTopology
  let : IsTopologicalRing A := K.nonarchimedean.toIsTopologicalRing
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup (G := A)
  have h₀ : IsAdic K := rfl
  exact ⟨h₀.adicCompletionEquiv (h₀.of_radical_eq hK hL h) hK hL⟩

/-- The torsion bound controls the filtration induced on the Cartier ideal. -/
private theorem ppw352_filtrationShift (J : Ideal A) (c : ℕ)
    (hc : TorsionBound p c (A ⧸ J)) (n : ℕ) :
    let K := Ideal.span {(p.val : A)} ⊔ J
    (K ^ (n + (c + 1)) • (⊤ : Submodule A A)).comap J.subtype ≤
      K ^ n • (⊤ : Submodule A J) := by
  dsimp only
  let P := Ideal.span {(p.val : A)}
  let K := P ⊔ J
  have hpow (m : ℕ) : K ^ (m + 1) ≤ P ^ (m + 1) ⊔ K ^ m * J := by
    induction m with
    | zero => simp only [K, Nat.zero_add, pow_one, pow_zero, one_mul, le_rfl]
    | succ m ih =>
      calc
        K ^ (m + 2) = K ^ (m + 1) * P ⊔ K ^ (m + 1) * J := by
          rw [← Ideal.mul_sup, ← pow_succ]
        _ ≤ (P ^ (m + 1) ⊔ K ^ m * J) * P ⊔ K ^ (m + 1) * J := by
          exact sup_le_sup_right (Ideal.mul_mono_left ih) _
        _ ≤ P ^ (m + 2) ⊔ K ^ (m + 1) * J := by
          rw [Ideal.sup_mul, ← pow_succ, mul_right_comm (K ^ m) J P]
          have hKP : K ^ m * P ≤ K ^ (m + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mono_right le_sup_left
          exact sup_le (sup_le le_sup_left ((Ideal.mul_mono_left hKP).trans le_sup_right))
            le_sup_right
  intro x hx
  change (x : A) ∈ K ^ (n + (c + 1)) • (⊤ : Submodule A A) at hx
  rw [smul_eq_mul, Ideal.mul_top, ← Nat.add_assoc] at hx
  have htarget : (K ^ n • (⊤ : Submodule A J)).map J.subtype = K ^ n * J := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rfl
  suffices hm : (x : A) ∈ K ^ n * J by
    rw [← htarget] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact J.injective_subtype hyx ▸ hy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hpow (n + c) hx)
  have haJ : a ∈ J := (J.add_mem_iff_left (Ideal.mul_le_right hb)).mp (hab.symm ▸ x.property)
  change a ∈ Ideal.span {(p.val : A)} ^ (n + c + 1) at ha
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨z, rfl⟩ := ha
  let π := Ideal.Quotient.mk J
  have hkill := Ideal.Quotient.eq_zero_iff_mem.mpr haJ
  have hz : (p.val : A) ^ c * z ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz' : p.val ^ (n + c + 1) • π z = 0 := by
      simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, π] using hkill
    simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, π] using
      hc (π z) ⟨n + c + 1, Nat.succ_pos _, hz'⟩
  change (x : A) ∈ K ^ n * J
  rw [← hab]
  apply add_mem _ (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n c)) hb)
  rw [show n + c + 1 = (n + 1) + c by omega, pow_add, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right n.le_succ
    (Ideal.pow_mem_pow (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)) _)) hz

open AdicCompletion in
/-- Exactness at `(p,J_p)` gives the reduction isomorphism with its prescribed values. -/
private theorem ppw352_quotientAtCartier (c : ℕ) (hc : TorsionBound p c Q) :
    let J := G.J p
    let K := Ideal.span {(p.val : A)} ⊔ J
    let D' := J.map (algebraMap A (AdicCompletion K A))
    ∃ e : AdicCompletion K A ⧸ D' ≃+* Qhat, ∀ a : A,
      e (Ideal.Quotient.mk D' (algebraMap A (AdicCompletion K A) a)) = algebraMap Q Qhat
        (Ideal.Quotient.mk J a) := by
  let J := G.J p
  let K := Ideal.span {(p.val : A)} ⊔ J
  let P := Ideal.span {(p.val : Q)}
  let D' := J.map (algebraMap A (AdicCompletion K A))
  let f := Algebra.ofId A Q
  let F := mapₐ f (I := K) (I' := K.map f) Ideal.le_comap_map
  have he : Function.Exact (map K J.subtype) (map K J.mkQ) :=
    map_exact_of_comap_pow_smul_top_le (I := K) (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective
      (ppw352_filtrationShift p J c hc)
  have hF : RingHom.ker F.toRingHom = D' := by
    have : Module.Finite A J := Module.Finite.iff_fg.mpr (G.fg_J p)
    have hmem (y : AdicCompletion K J) : map K J.subtype y ∈ D' := by
      obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite K J y
      induction t using TensorProduct.inductionOn with
      | tmul b j =>
        rw [ofTensorProduct_tmul, map_smul, map_of]
        exact D'.mul_mem_left b (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion K A)) j.property)
      | add s t hs ht => simpa only [map_add] using D'.add_mem hs ht
    apply le_antisymm
    · intro x hx
      change F x = 0 at hx
      have hx' : mapAlgebraMapLinearEquiv K Q Q (map K (Algebra.linearMap A Q) x) = 0 :=
        (mapAlgebraMapLinearEquiv_map_algebraLinearMap K (S := Q) x).trans hx
      obtain ⟨y, hy⟩ := (he x).mp ((map_eq_zero_iff _
        (mapAlgebraMapLinearEquiv K Q Q).injective).mp hx')
      exact hy ▸ hmem y
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change F (algebraMap A (AdicCompletion K A) a) = 0
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A Q (AdicCompletion (K.map f) Q)]
      rw [show algebraMap A Q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, _root_.map_zero]
  have hmap : K.map f = P := by
    change K.map (Ideal.Quotient.mk J) = P
    simp only [K, P, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_quotient_self, sup_bot_eq]
    rfl
  let e := (Ideal.quotientEquivAlgOfEq A hF.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.mapₐ_ofId_quotient_surjective K J))
  let d : AdicCompletion (K.map f) Q ≃ₐ[A] Qhat :=
    congrₐ (AlgEquiv.refl : Q ≃ₐ[A] Q) (by
      change (K.map f).map (RingHom.id Q) = P
      rwa [Ideal.map_id])
  exact ⟨(e.trans d).toRingEquiv, fun a => (e.trans d).commutes a⟩

open AdicCompletion in
private theorem ppw352_cartierAfterCompletion (K J : Ideal A) [Module.Invertible A J]
    (hj : Function.Injective (map K J.subtype)) :
    Module.Invertible (AdicCompletion K A) (J.map (algebraMap A (AdicCompletion K A))) := by
  let R := AdicCompletion K A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A J
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hsplit : (f.baseChange R).comp (g.baseChange R) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  have hi : Function.Injective (ofTensorProduct K J) := by
    intro x y hxy
    have h := congrArg (map K g) hxy
    change (map K g ∘ₗ ofTensorProduct K J) x = (map K g ∘ₗ ofTensorProduct K J) y at h
    rw [ofTensorProduct_naturality] at h
    have hg' := (ofTensorProduct_bijective_of_pi_of_fintype K (Fin n)).injective h
    have he := congrArg (f.baseChange R) hg'
    change ((f.baseChange R).comp (g.baseChange R)) x =
      ((f.baseChange R).comp (g.baseChange R)) y at he
    simpa only [hsplit, LinearMap.id_apply] using he
  let l := (Algebra.idealMap R J).liftBaseChange R
  have hl : ((J.map (algebraMap A R)).subtype.restrictScalars A).comp
      (l.restrictScalars A) = (map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A := by
    apply TensorProduct.ext'
    intro b j
    change ((l (b ⊗ₜ j) : J.map (algebraMap A R)) : R) = map K J.subtype (ofTensorProduct K J (b ⊗ₜ j))
    rw [LinearMap.liftBaseChange_tmul, ofTensorProduct_tmul, map_smul, map_of]
    rfl
  have hlinj : Function.Injective l := by
    intro x y hxy
    apply hj.comp hi
    change ((map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A) x =
      ((map K J.subtype ∘ₗ ofTensorProduct K J).restrictScalars A) y
    rw [← hl]
    exact congrArg Subtype.val hxy
  exact Module.Invertible.congr (LinearEquiv.ofBijective l
    ⟨hlinj, Ideal.liftBaseChange_idealMap_surjective R J⟩)

end

section

/-- The comparison with ordinary completion for the ideal `(p,J_p)`. -/
private theorem ppw352_cartierDerivedCompletion (hb : ∃ c, TorsionBound p c Q) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let K := Ideal.span {(p.val : A)} ⊔ G.J p
    let hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
    let X := S.obj (ModuleCat.of A A)
    ∃ e : (completionFunctor K hK).obj X ≅ S.obj (ModuleCat.of A (AdicCompletion K A)),
      (completionUnit K hK).app X ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of K A)) := by
  -- TODO: compute the derived completion by the tower of derived p-completions of A/J_p^n.
  sorry

end

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c1): derived `(p,I)`-completion of
`A` is the ordinary `(p,I)`-adic completion placed in degree zero, compatibly with the
completion unit. -/
theorem boundedPrime_discrete (hb : ∃ c, TorsionBound p c Q) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
    let X := S.obj (ModuleCat.of A A)
    ∃ e : (completionFunctor H hH).obj X ≅ S.obj (ModuleCat.of A B),
      (completionUnit H hH).app X ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of H A)) := by
  dsimp only
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let X := S.obj (ModuleCat.of A A)
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨e, he, _⟩ := G.completionFunctor_iso p
  obtain ⟨q, hq⟩ := ppw352_cartierDerivedCompletion G p hb
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  refine ⟨e.app X ≪≫ q ≪≫ S.mapIso r.toLinearEquiv.toModuleIso, ?_⟩
  have heX : (completionUnit H hH).app X ≫ e.hom.app X = (completionUnit K hK).app X :=
    NatTrans.congr_app he X
  have hr : ModuleCat.ofHom (AdicCompletion.of K A) ≫ r.toLinearEquiv.toModuleIso.hom =
      ModuleCat.ofHom (AdicCompletion.of H A) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext r.commutes
  let t := r.toLinearEquiv.toModuleIso.hom
  change (completionUnit H hH).app X ≫ (e.hom.app X ≫ q.hom ≫ S.map t) = _
  calc
    _ = (((completionUnit H hH).app X ≫ e.hom.app X) ≫ q.hom) ≫ S.map t := by
      simp only [Category.assoc]
    _ = ((completionUnit K hK).app X ≫ q.hom) ≫ S.map t :=
      congrArg (fun k => (k ≫ q.hom) ≫ S.map t) heX
    _ = S.map (ModuleCat.ofHom (AdicCompletion.of K A)) ≫ S.map t :=
      congrArg (fun k => k ≫ S.map t) hq
    _ = _ := (S.map_comp _ _).symm.trans (congrArg S.map hr)

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c2): the canonical `p`-derivation of the
special λ-ring extends uniquely along the completion map. -/
theorem boundedPrime_uniqueDelta (_hb : ∃ c, TorsionBound p c Q) :
    ∃! d : DeltaRing p.val B, ∀ a : A,
      d.delta (algebraMap A B a) = algebraMap A B (canonicalDelta G.lambda p a) := by
  obtain ⟨d, hd⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  let := d
  have hp : (p.val : A) ∈ H := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  refine ⟨DeltaRing.adicCompletion hp, fun a => ?_, fun e he => ?_⟩
  · simp only [DeltaRing.delta_adicCompletion_algebraMap, hd]
  · exact DeltaRing.eq_adicCompletion
      ((Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg) hp e (by rwa [hd])

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c4): reduction of the completion unit
induces the ring isomorphism in (II.3.6.2.2). The equation specifies its composite with
`A → A/J_p → (A/J_p)^∧_p`. -/
theorem boundedPrime_quotient (hb : ∃ c, TorsionBound p c Q) :
    ∃! e : Qhat ≃+* B ⧸ D,
      e.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
        (Ideal.Quotient.mk D).comp (algebraMap A B) := by
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  let D' := (G.J p).map (algebraMap A (AdicCompletion K A))
  obtain ⟨c, hc⟩ := hb
  obtain ⟨g, hg⟩ := ppw352_quotientAtCartier G p c hc
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  have hr : D = D'.map r.toRingEquiv := by
    change D = D'.map r.toRingEquiv.toRingHom
    rw [Ideal.map_map]
    congr 1
    ext1 a
    exact (r.commutes a).symm
  let e := g.symm.trans (Ideal.quotientEquiv D' D r.toRingEquiv hr)
  have h (e' : Qhat ≃+* B ⧸ D)
      (he' : e'.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
      (Ideal.Quotient.mk D).comp (algebraMap A B)) (a : A) :
      e' (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)) =
        Ideal.Quotient.mk D (algebraMap A B a) := DFunLike.congr_fun he' a
  have he : e.toRingHom.comp ((algebraMap Q Qhat).comp (Ideal.Quotient.mk (G.J p))) =
      (Ideal.Quotient.mk D).comp (algebraMap A B) := by
    ext a
    change e (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)) =
      Ideal.Quotient.mk D (algebraMap A B a)
    rw [← hg a, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    exact congrArg (Ideal.Quotient.mk D) (r.commutes a)
  refine ⟨e, he, fun e' he' => ?_⟩
  let P := Ideal.span {(p.val : Q)}
  let f := e.symm.toRingHom.comp e'.toRingHom
  let := AdicCompletion.isAdicComplete (I := P) (M := Q)
    (Submodule.fg_span_singleton (p.val : Q))
  let P' := P.map (algebraMap Q Qhat)
  have hle (k : Qhat →+* Qhat) : P' ≤ P'.comap k := by
    change P.map (algebraMap Q Qhat) ≤ P'.comap k
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.mem_comap.mpr
    rw [map_natCast]
    simpa only [map_natCast] using
      Ideal.mem_map_of_mem (algebraMap Q Qhat) (Ideal.mem_span_singleton_self (p.val : Q))
  have hf : f = RingHom.id Qhat := by
    let : IsHausdorff P' Qhat := IsHausdorff.map_algebraMap_iff.mpr
      (show IsHausdorff P Qhat from inferInstance)
    apply AdicCompletion.ringHom_ext (J := P') (Submodule.fg_span_singleton (p.val : Q))
      (hle f) (hle (RingHom.id Qhat))
    apply RingHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change e.symm (e' (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a))) =
      algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)
    rw [h e' he' a, ← h e he a, e.symm_apply_apply]
  ext1 x
  exact e.symm.injective ((DFunLike.congr_fun hf x).trans (e.symm_apply_apply x).symm)

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c5): every exponent bounding the
`p`-power torsion of `A/J_p` also bounds the `p`-power torsion of `B_p/J_p B_p`. -/
theorem boundedPrime_torsionBound (c : ℕ) (hc : TorsionBound p c Q) :
    TorsionBound p c (B ⧸ D) := by
  obtain ⟨e, _, _⟩ := G.boundedPrime_quotient p ⟨c, hc⟩
  let P := Ideal.span {(p.val : ℤ)}
  have hP : P.map (algebraMap ℤ Q) = Ideal.span {(p.val : Q)} := by
    simp only [P, Ideal.map_span, Set.image_singleton, map_natCast]
  let g : AdicCompletion P Q ≃ₗ[ℤ] Qhat :=
    hP ▸ AdicCompletion.mapAlgebraMapLinearEquiv P Q Q
  let f := e.symm.toAddEquiv.trans g.symm.toAddEquiv
  intro x ⟨n, hn, hx⟩
  apply f.injective
  rw [map_nsmul, map_zero]
  apply torsionBound_pCompletion p Q c hc
  exact ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Clause (c3): the completion, with the extended
`p`-derivation and the ideal `J_p B_p`, is a bounded Bhatt–Scholze prism. -/
theorem boundedPrime_isPrism (hb : ∃ c, TorsionBound p c Q) :
    ∃ d : DeltaRing p.val B,
      (∀ a : A, d.delta (algebraMap A B a) = algebraMap A B (canonicalDelta G.lambda p a)) ∧
      (let := d
       ∃ P : Prism p.val B, P.ideal = D ∧ P.IsBounded) := by
  obtain ⟨d, hd, _⟩ := G.boundedPrime_uniqueDelta p hb
  refine ⟨d, hd, ?_⟩
  let := d
  let J := G.J p
  let K := Ideal.span {(p.val : A)} ⊔ J
  let f := algebraMap A B
  obtain ⟨c, hc⟩ := hb
  have hK := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  obtain ⟨r⟩ := ppw352_compareAdic K H hK hH (G.radical_eq p).symm
  let : Module.Invertible A J := G.cartier p
  have hcK := ppw352_cartierAfterCompletion K J
    (AdicCompletion.map_injective_of_comap_pow_smul_top_le (I := K)
      (ppw352_filtrationShift p J c hc))
  have hD : Module.Invertible B D := by
    apply (Ideal.invertible_map_iff B (I := J)).mpr
    intro b hb'
    apply r.symm.injective
    rw [map_zero]
    apply (Ideal.invertible_map_iff (AdicCompletion K A) (I := J)).mp hcK
    intro a ha
    apply r.injective
    rw [map_mul, r.apply_symm_apply, r.commutes, map_zero]
    exact hb' a ha
  have hmap : K.map f = Ideal.span {(p.val : B)} ⊔ D := by
    rw [show K = Ideal.span {(p.val : A)} ⊔ J from rfl, Ideal.map_sup, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hcomplete : TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)} ⊔ D) B := by
    let : IsAdicComplete K (AdicCompletion K A) := AdicCompletion.isAdicComplete hK
    have hB : IsAdicComplete K B := IsAdicComplete.of_linearEquiv r.toLinearEquiv
    let : IsAdicComplete (Ideal.span {(p.val : B)} ⊔ D) B :=
      hmap ▸ (IsAdicComplete.map_algebraMap_iff K B).mpr hB
    exact TauCeti.IsDerivedComplete.of_isAdicComplete
  have hφ : (DeltaRing.frobenius p.val B).comp f =
      f.comp (G.special.adamsRingHom p.property.ne_zero) := by
    ext1 a
    simp only [RingHom.comp_apply, DeltaRing.frobenius_apply, f, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special p a, map_add, map_pow, map_mul, map_natCast]
    exact congrArg (fun z : B => f a ^ p.val + (p.val : B) * z) (hd a)
  have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
  rw [Ideal.map_sup, Ideal.map_map, ← hφ, ← Ideal.map_map, map_natCast] at hp
  let P : Prism p.val B := ⟨D, hD, hcomplete, hp⟩
  refine ⟨P, rfl, P.isBounded_iff.mpr ⟨c, fun x ⟨n, hn⟩ => ?_⟩⟩
  have hz : p.val ^ (n + 1) • x = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, pow_succ', mul_assoc, hn, mul_zero]
  simpa only [nsmul_eq_mul, Nat.cast_pow] using
    G.boundedPrime_torsionBound p c hc x ⟨n + 1, Nat.succ_pos _, hz⟩

/-- Paper: Complete Example II.3.6.3.1, p. 195. The crystalline example at two satisfies all
the prime-divisor hypotheses and has torsion bound one. Its Cartier quotient has nonzero
2-torsion, and the canonical 2-derivation is nonzero. -/
example :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ G : PrimeDivisorData ℤ, G.I = ⊥ ∧ G.J p = Ideal.span {(2 : ℤ)} ∧
      TorsionBound p 1 (ℤ ⧸ G.J p) ∧ ¬ TorsionBound p 0 (ℤ ⧸ G.J p) ∧
      canonicalDelta G.lambda p 2 = -1 := by
  dsimp only
  obtain ⟨G, _, hI, _, hδ, hJ⟩ := crystallineGlobalPrism_exists
  let G' : PrimeDivisorData ℤ :=
    ⟨G.lambda, G.special, G.I, G.J, G.locallyPrincipal, G.cartier, G.map_I_le, G.le_radical,
      G.prime_mem⟩
  obtain ⟨hJ₂, _, hb, hb₀⟩ := hJ ⟨2, Nat.prime_two⟩
  exact ⟨G', hI, hJ₂, hb, hb₀, hδ⟩

end Masullo.ADIV.PrimeDivisorData
