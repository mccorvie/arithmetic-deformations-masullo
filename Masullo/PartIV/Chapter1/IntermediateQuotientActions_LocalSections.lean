module

public import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Bands
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_LocalSections_Imports

/-! Complete IV.1.8.2, p. 398. Descent of sections of a finite étale algebra
along the annular patches, using the clopen graph criterion of IV.1.1.3(i).
We use rank-one points only to test identities of sections and to apply
the graph criterion. No sheaf property of the tests is needed. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open AtlasTools TauCeti TauCeti.ValuationSpectrum Filter Topology
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D} {a : Generator D} {t : TowerParameter D.w M}
  {U W Z : X M B}

section Graph

open RankOneSpectrum Algebra.FormallyUnramified Algebra.TensorProduct

variable {B₀ : Type} [CommRing B₀] {S : UniformTateTest B₀} {π : S.carrier} {ρ : ℝ}
  {E : Type} [CommRing E] [Algebra S.carrier E]
local notation "Pt" => RankOneSpectrum S π ρ
local notation "Above" => RankOneSpectrumOver S π ρ E

-- Compare the tautological and prescribed points in a common normed field.
private theorem realize_pair (σ : ∀ x : Pt, letI := x.residueMap.toAlgebra
    E →ₐ[S.carrier] x.CompletedResidueField) (y : Above) :
    ∃ (K : Type) (_ : NormedField K) (_ : Algebra S.carrier K)
      (f g : E →ₐ[S.carrier] K), (∀ b, ‖f b‖ = y.seminorm b) ∧
      (∀ b r, ‖g b - algebraMap S.carrier K r‖ =
        ‖σ (Torsion.basePoint y) b - (Torsion.basePoint y).residueMap r‖) ∧
      (y ∈ sectionGraph σ ↔ f = g) := by
  obtain ⟨L,_,j,hj⟩ := Torsion.realize y.seminorm
  let K := UniformSpace.Completion L
  let v : E →+* K := UniformSpace.Completion.coeRingHom.comp j
  have hv (b) : ‖v b‖ = y.seminorm b :=
    (UniformSpace.Completion.norm_coe (j b)).trans (hj b)
  let x := Torsion.basePoint y
  let r := v.comp (algebraMap S.carrier E)
  obtain ⟨k,hk,hr⟩ := Torsion.extendResidue x r (fun a ↦ hv _)
  let := r.toAlgebra
  let := x.residueMap.toAlgebra
  let f : E →ₐ[S.carrier] K := { v with commutes' := fun _ ↦ rfl }
  let g : E →ₐ[S.carrier] K := { k.comp (σ x).toRingHom with
    commutes' := fun a ↦ (congrArg k ((σ x).commutes a)).trans (hr a) }
  have hkn := hk.norm_map_of_map_zero (map_zero k)
  refine ⟨K, inferInstance, inferInstance, f, g, hv, ?_, ?_⟩
  · intro b a
    change ‖k (σ x b) - r a‖ = _
    rw [← hr, ← map_sub, hkn]
  · have hx (z : Pt) (hz : z.liftPoint (σ z) = y) : z = x := by
      let := z.residueMap.toAlgebra
      apply RankOneSpectrum.ext
      apply MulRingSeminorm.ext
      intro a
      change z.seminorm a = y.seminorm (algebraMap S.carrier E a)
      rw [← hz, liftPoint_seminorm, (σ z).commutes]
      exact (z.norm_residueMap a).symm
    constructor
    · rintro ⟨z,hz⟩
      have hz' : x.liftPoint (σ x) = y := (hx z hz) ▸ hz
      exact AlgHom.ext (Torsion.ringMaps_eq_of_norms x v (σ x).toRingHom k hkn
        (fun a ↦ (hr a).symm) (σ x).commutes (fun b ↦ (hv b).trans
          ((congrArg (fun w : Above ↦ w.seminorm b) hz'.symm).trans (x.liftPoint_seminorm _ b))))
    · intro h
      refine ⟨x, RankOneSpectrumOver.ext (MulRingSeminorm.ext fun b ↦ ?_)⟩
      exact (x.liftPoint_seminorm _ _).trans ((hkn _).symm.trans
        ((congrArg norm (DFunLike.congr_fun h.symm b)).trans (hv b)))

-- Local approximation of one factor gives local approximation on the tensor product.
private theorem tensor_approx (K : Above → Type) [∀ y, NormedField (K y)]
    [∀ y, Algebra S.carrier (K y)] (f g : ∀ y, E →ₐ[S.carrier] K y)
    (hf : ∀ y b, ‖f y b‖ = y.seminorm b)
    (hg : ∀ (y : Above) b (ε : ℝ), 0 < ε → ∃ r : S.carrier,
      ∀ᶠ z in 𝓝 y, ‖g z b - algebraMap S.carrier (K z) r‖ < ε)
    (y : Above) (d : E ⊗[S.carrier] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : E, ∀ᶠ z in 𝓝 y, ‖productMap (f z) (g z) d - f z c‖ < ε := by
  induction d using TensorProduct.inductionOn generalizing ε with
  | tmul a b =>
    have hp := add_pos_of_nonneg_of_pos (apply_nonneg y.seminorm a) zero_lt_one
    obtain ⟨r,hr⟩ := hg y b _ (div_pos hε hp)
    have hc : Continuous (fun z : Above ↦ z.seminorm a) := (continuous_apply a).comp continuous_induced_dom
    refine ⟨a * algebraMap S.carrier E r, ?_⟩
    filter_upwards [hr,hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (y.seminorm a)))] with z hz ha
    change ‖f z a * g z b - f z (a * algebraMap S.carrier E r)‖ < ε
    rw [map_mul, (f z).commutes, ← mul_sub, norm_mul, hf]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt ha) (norm_nonneg _))
      ((lt_div_iff₀' hp).mp hz)
  | add a b ha hb =>
    obtain ⟨r,hr⟩ := ha _ (half_pos hε)
    obtain ⟨s,hs⟩ := hb _ (half_pos hε)
    refine ⟨r+s, ?_⟩
    filter_upwards [hr,hs] with z hz hw
    rw [map_add, map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hz hw).trans_eq (add_halves ε))

/-- The graph of fibre sections locally approximated by the base is clopen.
Evaluate the diagonal idempotent against the tautological point and the section.
Its norm lies in {0,1} and is locally approximated by continuous functions. -/
private theorem graph_clopen [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    (σ : ∀ x : Pt, letI := x.residueMap.toAlgebra
      E →ₐ[S.carrier] x.CompletedResidueField)
    (ha : ∀ (x : Pt) b (ε : ℝ), 0 < ε → ∃ r : S.carrier,
      ∀ᶠ z in 𝓝 x, ‖σ z b - z.residueMap r‖ < ε) :
    IsClopen (sectionGraph σ) := by
  choose K hK hA f g hf hg he using realize_pair σ
  let v (y : Above) := ‖equalizerIdempotent (f y) (g y)‖
  have hv (y) : v y = 0 ∨ v y = 1 := by
    rcases (isIdempotentElem_equalizerIdempotent (f y) (g y)).eq_zero_or_one with h | h <;>
      simp only [v,h,norm_zero,norm_one,true_or,or_true]
  have hσ : sectionGraph σ = {y | v y = 1} := by
    ext y
    rw [he, ← equalizerIdempotent_eq_one_iff]
    rcases (isIdempotentElem_equalizerIdempotent (f y) (g y)).eq_zero_or_one with h | h <;>
      simp only [Set.mem_ofPred_eq, v, h, norm_zero, norm_one, zero_ne_one, iff_self]
  have hc : Continuous (Torsion.basePoint : Above → Pt) := continuous_induced_rng.mpr
    (continuous_pi fun a ↦ (continuous_apply (algebraMap S.carrier E a)).comp continuous_induced_dom)
  rw [hσ]
  refine IsLocallyConstant.isClopen_fiber ((IsLocallyConstant.iff_eventually_eq v).mpr fun y ↦ ?_) 1
  have hh (z : Above) (b : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ r : S.carrier, ∀ᶠ w in 𝓝 z, ‖g w b - algebraMap S.carrier (K w) r‖ < ε := by
    obtain ⟨r,hr⟩ := ha (Torsion.basePoint z) b ε hε
    exact ⟨r,(hc.continuousAt.eventually hr).mono fun w hw ↦ (hg w b r).trans_lt hw⟩
  obtain ⟨c,hc'⟩ := tensor_approx K f g hf hh y (elem S.carrier E) (1/4) (by norm_num)
  have he' : ∀ᶠ z in 𝓝 y, |v z - z.seminorm c| < 1/4 :=
    hc'.mono fun z hz ↦ by
      rw [← hf]
      exact (abs_norm_sub_norm_le _ _).trans_lt hz
  have hcont : Continuous (fun z : Above ↦ z.seminorm c) := (continuous_apply c).comp continuous_induced_dom
  have hy := abs_lt.mp he'.self_of_nhds
  filter_upwards [he', Metric.tendsto_nhds.mp hcont.continuousAt (1/4) (by norm_num)] with z hz hz'
  rw [Real.dist_eq] at hz'
  have h₁ := abs_lt.mp hz
  have h₂ := abs_lt.mp hz'
  rcases hv z with h | h <;> rcases hv y with k | k <;> linarith

end Graph

section Residues

-- An arrow out of a restriction is determined by its factorization on test rings.
private theorem factor_one (f : Arrow (cyclic a B) U W) (hf : f.a = 1)
    (g : Arrow (cyclic a B) U Z) (k : W.test ⟶ Z.test) (hk : f.φ ≫ k = g.φ) :
    ∃ j : Arrow (cyclic a B) W Z, g.a = f.a * j.a ∧ g.φ = f.φ ≫ j.φ ∧ j.φ = k := by
  have hφ : k.toRingHom.comp f.φ.toRingHom = g.φ.toRingHom :=
    congrArg UniformTateTest.Hom.toRingHom hk
  have hp : U.pt.map f.φ = W.pt := f.point.trans (eq_of_heq (integral_point_heq
    ((congrArg (fun d ↦ translate D d W.toIntegralLocalTest) hf).trans (translate_identity _))))
  have hc : k.toRingHom.comp W.coeff = Z.coeff := by
    exact (congrArg k.toRingHom.comp f.coeff.symm).trans
      ((congrArg (fun e ↦ RingHom.comp e U.coeff) hφ).trans g.coeff)
  have ht : W.pt.map k = (translate D g.a Z.toIntegralLocalTest).pt := by
    rw [← hp, ← PuncturedTowerPoint.map_comp, hk, g.point]
  exact ⟨⟨g.a,g.allowed,k,hc,ht⟩, (by simp only [hf,one_mul]),hk.symm,rfl⟩

variable {ρ : ℝ}

private def pointArrow (a : Generator D) (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (x : RankOneSpectrum U.test (U.toV D.w.π) ρ) :
    Arrow (cyclic a B) U (pullTest U _ (x.residueFieldTestHom h₀ h₁)) :=
  pullArrow (cyclic a B) U _ (x.residueFieldTestHom h₀ h₁)

private theorem point_small (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (x : RankOneSpectrum U.test (U.toV D.w.π) ρ) :
    ∃ C : Annulus t B, Nonempty (Arrow (cyclic a B) C.chart
      (pullTest U _ (x.residueFieldTestHom h₀ h₁))) := by
  obtain ⟨Z,f,hf,_,h⟩ := nearby_patch t a hB U h₀ h₁ x
  obtain ⟨k,hk⟩ := h.self_of_nhds
  obtain ⟨j,_⟩ := factor_one f hf (pointArrow a h₀ h₁ x) k hk
  obtain ⟨C,⟨i⟩⟩ := Z.small
  obtain ⟨m,_⟩ := (arrow_laws (Q := cyclic a B) _).2 i j
  exact ⟨C,⟨m⟩⟩

private def atPoint (a : Generator D) (t : TowerParameter D.w M)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (x : RankOneSpectrum U.test (U.toV D.w.π) ρ) : Patch a t B :=
  ⟨_, point_small hB h₀ h₁ x⟩

-- Completed residues form a commutative square over every cyclic arrow.
private theorem point_square (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (f : Arrow (cyclic a B) U W) (y : RankOneSpectrum W.test (W.toV D.w.π) ρ) :
    ∃ (x : RankOneSpectrum U.test (U.toV D.w.π) ρ) (j : x.CompletedResidueField →+* y.CompletedResidueField)
      (k : Arrow (cyclic a B) (pullTest U _ (x.residueFieldTestHom h₀ h₁))
        (pullTest W _ (y.residueFieldTestHom h₀ h₁))),
      k.φ.toRingHom = j ∧ (∀ r, j (x.residueMap r) = y.residueMap (f.φ.toRingHom r)) ∧
      f.a * (pointArrow a h₀ h₁ y).a = (pointArrow a h₀ h₁ x).a * k.a ∧
      f.φ ≫ (pointArrow a h₀ h₁ y).φ = (pointArrow a h₀ h₁ x).φ ≫ k.φ := by
  have hc : f.φ.toRingHom.comp U.toV = W.toV := by
    exact (congrArg f.φ.toRingHom.comp U.comm.symm).trans
      ((congrArg (fun e ↦ RingHom.comp e B.ι) f.coeff).trans W.comm)
  let x : RankOneSpectrum U.test (U.toV D.w.π) ρ :=
    { seminorm :=
        { toFun := fun b ↦ y.seminorm (f.φ.toRingHom b)
          map_zero' := by rw [map_zero,map_zero]
          map_one' := by rw [map_one,map_one]
          map_mul' := fun _ _ ↦ by rw [map_mul,map_mul]
          neg' := fun _ ↦ by rw [map_neg,map_neg_eq_map]
          add_le' := fun _ _ ↦ by rw [map_add]; exact map_add_le_add _ _ _ }
      continuous_seminorm := y.continuous_seminorm.comp f.φ.continuous_toRingHom
      le_one_on_plus := fun r hr ↦ y.le_one_on_plus _ (f.φ.map_mem_plus _ hr)
      normalized := (congrArg y.seminorm (RingHom.congr_fun hc D.w.π)).trans y.normalized }
  obtain ⟨j,hj,hj'⟩ := Torsion.extendResidue x (y.residueMap.comp f.φ.toRingHom)
    (fun r ↦ y.norm_residueMap _)
  let m : x.residueFieldTest h₀ h₁ ⟶ y.residueFieldTest h₀ h₁ :=
    { toRingHom := j
      continuous_toRingHom := hj.continuous
      map_mem_plus := fun b hb ↦ (hj.norm_map_of_map_zero (map_zero j) b).trans_le hb
      commutes := RingHom.ext fun b ↦ (hj' (U.test.algebraMapB b)).trans
        (congrArg y.residueMap (RingHom.congr_fun f.φ.commutes b)) }
  obtain ⟨g,hg,hg'⟩ := (arrow_laws (Q := cyclic a B) _).2 f (pointArrow a h₀ h₁ y)
  have hm : (pointArrow a h₀ h₁ x).φ ≫ m = g.φ := by
    rw [hg']
    apply UniformTateTest.Hom.ext
    change j.comp (x.residueFieldTestHom h₀ h₁).toRingHom =
      (y.residueFieldTestHom h₀ h₁).toRingHom.comp f.φ.toRingHom
    rw [RankOneSpectrum.residueFieldTestHom_toRingHom,RankOneSpectrum.residueFieldTestHom_toRingHom]
    exact RingHom.ext hj'
  obtain ⟨k,hk,hk',hm'⟩ := factor_one (pointArrow a h₀ h₁ x) rfl g m hm
  exact ⟨x,j,k,congrArg UniformTateTest.Hom.toRingHom hm',hj',hg.symm.trans hk,hg'.symm.trans hk'⟩

end Residues

section PatchSections

open RankOneSpectrum

variable {E : Type} [CommRing E] [Algebra U.test.carrier E]

-- Approximate modulo a prescribed power of a unit times the plus ring.
private theorem dense_approx {A C : Type} [CommRing A] [CommRing C] [TopologicalSpace C]
    [IsTopologicalRing C] (φ : A →+* C) (hφ : DenseRange φ) (P : Subring C)
    (hP : IsOpen (P : Set C)) (q : Cˣ) (n : ℕ) (a : C) :
    ∃ b : A, ∃ c ∈ P, a - φ b = (q : C) ^ n * c := by
  let S := {x : C | (↑(q⁻¹ ^ n) : C) * (a-x) ∈ P}
  have hS : IsOpen S := hP.preimage (continuous_const.mul (continuous_const.sub continuous_id))
  have ha : a ∈ S := by change (↑(q⁻¹ ^ n) : C) * (a-a) ∈ P; rw [sub_self,mul_zero]; exact P.zero_mem
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := (show Dense (Set.range φ) from hφ).exists_mem_open hS ⟨a,ha⟩
  refine ⟨b,_,hb, ?_⟩
  rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
    Units.val_one, one_mul]

private theorem test_ext {p : U.test.carrier} (hp : Huber.IsPseudoUniformizer p)
    {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) {b c : U.test.carrier}
    (h : ∀ y : RankOneSpectrum U.test p ρ, y.residueMap b = y.residueMap c) : b = c := by
  have hz (y : RankOneSpectrum U.test p ρ) : y.seminorm (b-c) = 0 := by
    rw [← y.norm_residueMap, map_sub, h y, sub_self, norm_zero]
  have hzero : normalizedSpectralNorm U.test p ρ (b-c) = 0 := by
    exact le_antisymm (Real.iSup_le (fun y ↦ (hz y).le) le_rfl)
      (Real.iSup_nonneg (fun y : RankOneSpectrum U.test p ρ ↦ apply_nonneg y.seminorm _))
  exact sub_eq_zero.mp (((normalizedSpectralNorm_spec U.test p hp.isUnit hp.isTopologicallyNilpotent
    ρ h₀ h₁).2.2.2.2.2.2.1 _).mp hzero)

/-- Compatible sections of a finite étale algebra on all patches under a test
come from a section on the test. The graph criterion needs only local
approximation by the base on its normalized spectrum. -/
theorem glue_sections [Module.Finite U.test.carrier E] [Algebra.Etale U.test.carrier E]
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (p : ∀ Z : Patch a t B, Arrow (cyclic a B) U Z.test → E →+* Z.test.test.carrier)
    (hb : ∀ Z f r, p Z f (algebraMap _ _ r) = f.φ.toRingHom r)
    (hn : ∀ (Z V : Patch a t B) (f : Arrow (cyclic a B) U Z.test)
      (h : Arrow (cyclic a B) Z.test V.test) (j : Arrow (cyclic a B) U V.test),
      j.a = f.a * h.a → j.φ = f.φ ≫ h.φ → ∀ b, p V j b = h.φ.toRingHom (p Z f b)) :
    ∃ s : E →ₐ[U.test.carrier] U.test.carrier, ∀ Z f b, f.φ.toRingHom (s b) = p Z f b := by
  let ρ : ℝ := 1/2
  have h₀ : 0 < ρ := by norm_num [ρ]
  have h₁ : ρ < 1 := by norm_num [ρ]
  let R := RankOneSpectrum U.test (U.toV D.w.π) ρ
  let P (x : R) := atPoint a t hB h₀ h₁ x
  let u (x : R) : Arrow (cyclic a B) U (P x).test := pointArrow a h₀ h₁ x
  let σ (x : R) : letI := x.residueMap.toAlgebra
      E →ₐ[U.test.carrier] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    { p (P x) (u x) with
      commutes' := fun r ↦ (hb (P x) (u x) r).trans
        (RingHom.congr_fun (x.residueFieldTestHom_toRingHom h₀ h₁) r) }
  have hp := pi_pseudo hB U
  -- Density gives a base approximation modulo π^n on the whole patch.
  -- Factoring the residue arrows makes that estimate uniform near x.
  have hc : IsClopen (sectionGraph σ) := by
    refine graph_clopen σ fun x b ε hε ↦ ?_
    obtain ⟨Z,f,hf,hd,he⟩ := nearby_patch t a hB U h₀ h₁ x
    obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one hε h₁
    obtain ⟨q,hq⟩ := hp.isUnit.map f.φ.toRingHom
    obtain ⟨r,c,hc,h⟩ := dense_approx f.φ.toRingHom hd Z.test.test.plus Z.test.test.isOpen_plus q n
      (p Z f b)
    refine ⟨r, ?_⟩
    filter_upwards [he] with y hy
    obtain ⟨k,hk⟩ := hy
    obtain ⟨j,hj,hj',hk'⟩ := factor_one f hf (u y) k hk
    let l : Z.test.test.carrier →+* y.CompletedResidueField := k.toRingHom
    have hv (z) : l (f.φ.toRingHom z) = y.residueMap z :=
      RingHom.congr_fun ((congrArg UniformTateTest.Hom.toRingHom hk).trans
        (y.residueFieldTestHom_toRingHom h₀ h₁)) z
    have hm : σ y b - y.residueMap r = l (q.val ^ n * c) := by
      have hb' : σ y b = l (p Z f b) :=
        (hn Z (P y) f j (u y) hj hj' b).trans (congrArg (fun m ↦ UniformTateTest.Hom.toRingHom m _) hk')
      rw [hb', ← h, map_sub, hv]
    have hkc : ‖(l c : y.CompletedResidueField)‖ ≤ 1 := k.map_mem_plus _ hc
    rw [hm, map_mul, map_pow, hq, hv, norm_mul, norm_pow, y.norm_residueMap, y.normalized]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg h₀.le n) hkc) hn'
  -- Compare the resulting section with each prescribed section after
  -- evaluation at all completed residue fields of that patch.
  obtain ⟨s,hs,_⟩ := existsUnique_section_of_isClopen_graph hp h₀ h₁ σ hc
  refine ⟨s, fun Z f b ↦ test_ext (U := Z.test) (pi_pseudo hB _) h₀ h₁ fun y ↦ ?_⟩
  obtain ⟨x,j,k,hk,hj,ha,hφ⟩ := point_square h₀ h₁ f y
  let Y := atPoint a t hB h₀ h₁ y
  let v : Arrow (cyclic a B) Z.test Y.test := pointArrow a h₀ h₁ y
  obtain ⟨m,hm,hm'⟩ := (arrow_laws (Q := cyclic a B) _).2 f v
  have h1 := hn Z Y f v m hm hm' b
  have h2 := hn (P x) Y (u x) k m (hm.trans ha) (hm'.trans hφ) b
  have h3 : (y.residueMap (p Z f b)) = j (σ x b) :=
    (RingHom.congr_fun (y.residueFieldTestHom_toRingHom h₀ h₁).symm _).trans
      (h1.symm.trans (h2.trans (RingHom.congr_fun hk _)))
  exact (hj _).symm.trans ((congrArg j (hs x b)).trans h3.symm)

private theorem scalar_after_pull {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] (l : A →ₗ[R] R) {x y : A}
    (he : (1 : S) ⊗ₜ[R] x = (1 : S) ⊗ₜ[R] y) :
    algebraMap R S (l x) = algebraMap R S (l y) := by
  have h := congrArg (fun z ↦ TensorProduct.rid R S (l.baseChange S z)) he
  simpa only [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_one] using h

/-- The pullbacks to annular patches are jointly injective on sections of a cover. -/
theorem patches_ext (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (T : Cover M (cyclic a B)) {x y : (T.alg U).obj}
    (h : ∀ (Z : Patch a t B) (f : Arrow (cyclic a B) U Z.test), T.pull f x = T.pull f y) :
    x = y := by
  have : Module.FinitePresentation U.test.carrier (T.alg U).obj :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective U.test.carrier (T.alg U).obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n,_,i,_,hi,_⟩ := Module.Finite.exists_comp_eq_id_of_projective U.test.carrier (T.alg U).obj
  apply hi
  funext k
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1 : ℝ)/2 < 1 := by norm_num
  apply test_ext (U := U) (pi_pseudo hB _) h₀ h₁
  intro z
  let Z := atPoint a t hB h₀ h₁ z
  let f : Arrow (cyclic a B) U Z.test := pointArrow a h₀ h₁ z
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e,he⟩ := T.descent.cartesian f
  have hh : (1 : Z.test.test.carrier) ⊗ₜ[U.test.carrier] x = (1 : Z.test.test.carrier) ⊗ₜ[U.test.carrier] y :=
    e.injective ((he x).trans ((h Z f).trans (he y).symm))
  have hz : f.φ.toRingHom (i x k) = f.φ.toRingHom (i y k) :=
    scalar_after_pull ((LinearMap.proj k).comp i) hh
  exact (RingHom.congr_fun (z.residueFieldTestHom_toRingHom h₀ h₁).symm _).trans
    (hz.trans (RingHom.congr_fun (z.residueFieldTestHom_toRingHom h₀ h₁) _))

end PatchSections

end Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands
