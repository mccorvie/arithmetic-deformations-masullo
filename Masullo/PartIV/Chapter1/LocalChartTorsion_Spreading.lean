module

public import Masullo.PartIV.Chapter1.LocalChartTorsion_Comparison
public import Masullo.PartIV.Chapter1.LocalChartTorsion_Sections
import Masullo.PartIV.Chapter1.LocalChartTorsion_Spreading_Imports

/-! Complete IV.1.4.2.1, pp. 386–387. Extend a graph across classical zeros.
Compare a fixed point of the cover with the given section at a moving
Gauss point. A finite tensor expression for the diagonal has norm zero
or one at radius zero. At positive radii this norm varies continuously,
and near zero the intermediate value theorem keeps it on one side of 1/2.
This replaces splitting the cover over a tilted ball. -/

public section
noncomputable section
namespace Masullo.PartIV.Chapter1.Torsion
open Filter Topology RankOneSpectrum TauCeti
open scoped TensorProduct ENNReal
universe u

section Topology

variable {Y : Type u} [TopologicalSpace Y]

private theorem constant_side {ρ : ℝ} (hρ : 0 < ρ) (d : Y × ℝ → ℝ)
    (hc : ∀ p : Y × ℝ, p.2 ∈ Set.Ioo 0 ρ → ContinuousAt d p)
    (hg : ∀ y : Y, ∀ᶠ p in 𝓝 y ×ˢ 𝓝[>] (0 : ℝ), d p ≠ 1/2) :
    IsClopen {y | ∀ᶠ r in 𝓝[>] (0 : ℝ), 1/2 < d (y,r)} := by
  let V := {y | ∀ᶠ r in 𝓝[>] (0 : ℝ), 1/2 < d (y,r)}
  have hloc (y : Y) : (y ∈ V → V ∈ 𝓝 y) ∧ (y ∉ V → Vᶜ ∈ 𝓝 y) := by
    obtain ⟨U, hU, W, hW, h⟩ := eventually_prod_iff.mp (hg y)
    obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (show {r | W r} ∈ 𝓝[>] (0 : ℝ) from hW)
    let b := min a ρ
    have hb : 0 < b := lt_min ha hρ
    obtain ⟨r, hr, hr'⟩ := exists_between hb
    have hrb : r ∈ Set.Ioo 0 b := ⟨hr, hr'⟩
    have he (z) (hz : U z) (s) (hs : s ∈ Set.Ioo 0 b) : d (z,s) ≠ 1/2 :=
      h hz (hsub ⟨hs.1, (lt_min_iff.mp hs.2).1⟩)
    have hs (z) (hz : U z) (s) (t) (hs : s ∈ Set.Ioo 0 b) (ht : t ∈ Set.Ioo 0 b)
        (h₁ : 1/2 < d (z,s)) : 1/2 < d (z,t) := by
      by_contra! h₂
      have hv : ContinuousOn (fun r ↦ d (z,r)) (Set.Ioo 0 b) :=
        fun u hu ↦ ((hc (z,u) ⟨hu.1, (lt_min_iff.mp hu.2).2⟩).comp
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
      obtain ⟨u, hu, heq⟩ := isPreconnected_Ioo.intermediate_value ht hs hv ⟨h₂, h₁.le⟩
      exact he z hz u hu heq
    have iffV (z) (hz : U z) : z ∈ V ↔ 1/2 < d (z,r) := by
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb
      constructor
      · intro hV
        obtain ⟨s, hs', h₁⟩ := (hev.and hV).exists
        exact hs z hz s r hs' hrb h₁
      · exact fun h₁ ↦ hev.mono fun s hs' ↦ hs z hz r s hrb hs' h₁
    have hcy : ContinuousAt (fun z ↦ d (z,r)) y :=
      (hc (y,r) ⟨hr, (lt_min_iff.mp hr').2⟩).comp (f := fun z ↦ (z,r))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    have hy := hU.self_of_nhds
    constructor
    · intro hV
      filter_upwards [hU, hcy.eventually_const_lt ((iffV y hy).mp hV)] with z hz hh
      exact (iffV z hz).mpr hh
    · intro hV
      have hlt := lt_of_le_of_ne (le_of_not_gt (mt (iffV y hy).mpr hV)) (he y hy r hrb)
      filter_upwards [hU, hcy.eventually_lt_const hlt] with z hz hh
      exact mt (iffV z hz).mp (not_lt.mpr hh.le)
  exact ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y ↦ (hloc y).2),
    isOpen_iff_mem_nhds.mpr fun y ↦ (hloc y).1⟩

end Topology

section Limit
variable {I : Type u} (K : I → Type u) [∀ i, NormedField (K i)]

private def coord (i : I) : lp K ∞ →+* K i where
  toFun f := f i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def boundedNorm (f : lp K ∞) (i : I) : Set.Icc (0 : ℝ) ‖f‖ :=
  ⟨‖f i‖, norm_nonneg _, lp.norm_apply_le_norm ENNReal.top_ne_zero f i⟩

private theorem limit_norm (q : Ultrafilter I) (f : lp K ∞) :
    Tendsto (fun i ↦ ‖coord K i f‖) q
      (𝓝 (Ultrafilter.extend (boundedNorm K f) q).val) := by
  have h := ((continuous_ultrafilter_extend (boundedNorm K f)).subtypeVal.tendsto q).comp
    q.tendsto_pure_self
  simp only [Function.comp_def, ultrafilter_extend_pure] at h
  exact h

private def limitValue (q : Ultrafilter I) : MulRingSeminorm (lp K ∞) where
  toFun f := (Ultrafilter.extend (boundedNorm K f) q).val
  map_zero' := tendsto_nhds_unique (limit_norm K q 0) (by
    simp only [map_zero, norm_zero]; exact tendsto_const_nhds)
  map_one' := tendsto_nhds_unique (limit_norm K q 1) (by
    simp only [map_one, norm_one]; exact tendsto_const_nhds)
  map_mul' f g := tendsto_nhds_unique (limit_norm K q (f * g)) (by
    simp only [map_mul, norm_mul]; exact (limit_norm K q f).mul (limit_norm K q g))
  neg' f := tendsto_nhds_unique (limit_norm K q (-f)) (by
    simp only [map_neg, norm_neg]; exact limit_norm K q f)
  add_le' f g := le_of_tendsto_of_tendsto (limit_norm K q (f + g))
    ((limit_norm K q f).add (limit_norm K q g))
    (Eventually.of_forall fun i ↦ by dsimp only; rw [map_add]; exact norm_add_le _ _)

private theorem limit_field [∀ i, IsUltrametricDist (K i)] (q : Ultrafilter I) :
    ∃ (L : Type u) (_ : NormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (k : lp K ∞ →+* L), ∀ a, Tendsto (fun i ↦ ‖coord K i a‖) q (𝓝 ‖k a‖) := by
  have hn (n : ℕ) : limitValue K q n ≤ 1 :=
    le_of_tendsto (limit_norm K q n) (Eventually.of_forall fun i ↦ by
      rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one _ _)
  obtain ⟨L, _, _, _, k, hk⟩ := completeRealization _ hn
  exact ⟨L, inferInstance, inferInstance, inferInstance, k, fun a ↦ by
    rw [hk]; exact limit_norm K q a⟩

end Limit

section Graph

variable {B F E : Type u} [CommRing B] [Field F] {S : UniformTateTest B}
    [CommRing E] [Algebra S.carrier E] {ρ : ℝ} {D : Coordinates S.carrier F}
    {ℓ : S.carrier}

local notation "Y" => RankOneSpectrumOver S (D.t 0) ρ E
local notation "X" => RankOneSpectrum S (D.t 0) ρ
local notation "ι" => algebraMap S.carrier E

/-- A graph over the nonvanishing locus, closed where the absolute value
of the defining function is bounded below by a positive constant. -/
structure PartialGraph (S : UniformTateTest B) (D : Coordinates S.carrier F) (ρ : ℝ)
    (E : Type u) [CommRing E] [Algebra S.carrier E] (ℓ : S.carrier)
    (G : Set (RankOneSpectrumOver S (D.t 0) ρ E)) : Prop where
  closed : ∀ δ : ℝ, 0 < δ → IsClosed {y | y ∈ G ∧ δ ≤ y.seminorm (algebraMap S.carrier E ℓ)}
  fibre : ∀ x : RankOneSpectrum S (D.t 0) ρ, x.seminorm ℓ ≠ 0 →
    ∃ s : (letI := x.residueMap.toAlgebra; E →ₐ[S.carrier] x.CompletedResidueField),
      ∀ y, overPoint y x → (x.liftPoint s = y ↔ y ∈ G)

/-- A positive Gauss displacement does not land on a zero. -/
@[expose] def Avoids (S : UniformTateTest B) (D : Coordinates S.carrier F) (ρ : ℝ)
    (E : Type u) [CommRing E] [Algebra S.carrier E] (ℓ : S.carrier) : Prop :=
  ∀ (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (f : E →+* K) (g : S.carrier →+* K)
    (y : RankOneSpectrumOver S (D.t 0) ρ E) (x : RankOneSpectrum S (D.t 0) ρ),
    (∀ b, ‖f b‖ = y.seminorm b) → (∀ a, ‖g a‖ = x.seminorm a) → Motion D f g →
    0 < ‖g (D.t 0) - f (algebraMap S.carrier E (D.t 0))‖ → g ℓ ≠ 0

/-- For each point and each small positive radius, the moved chart is
realizable in a common valued field with the initial point. -/
@[expose] def Movable (S : UniformTateTest B) (D : Coordinates S.carrier F) (ρ : ℝ)
    (E : Type u) [CommRing E] [Algebra S.carrier E] : Prop :=
  ∀ (y : RankOneSpectrumOver S (D.t 0) ρ E) (r : ℝ), 0 < r → r < ρ →
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (f : E →+* K) (g : S.carrier →+* K) (x : RankOneSpectrum S (D.t 0) ρ),
      (∀ b, ‖f b‖ = y.seminorm b) ∧ (∀ a, ‖g a‖ = x.seminorm a) ∧ Motion D f g ∧
      ‖g (D.t 0) - f (algebraMap S.carrier E (D.t 0))‖ = r

private structure Pair (S : UniformTateTest B) (D : Coordinates S.carrier F) (ρ : ℝ)
    (E : Type u) [CommRing E] [Algebra S.carrier E] where
  K : Type u
  [norm : NormedField K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  f : E →+* K
  z : E →+* K
  y : RankOneSpectrumOver S (D.t 0) ρ E
  w : RankOneSpectrumOver S (D.t 0) ρ E
  left : ∀ a, ‖f a‖ = y.seminorm a
  right : ∀ a, ‖z a‖ = w.seminorm a
  move : Motion D f (z.comp (algebraMap S.carrier E))

attribute [local instance] Pair.norm Pair.ultra Pair.complete

local notation "PairAt" => Pair S D ρ E

private def Pair.radius (P : PairAt) := ‖P.z (ι (D.t 0)) - P.f (ι (D.t 0))‖

private def Pair.value (P : PairAt) (d : Finset (E × E)) :=
  ‖∑ b ∈ d, P.f b.1 * P.z b.2‖

/-- Continuity on the base ring follows from the norm realization of the point. -/
theorem cont_base {K : Type u} [NormedField K] {y : Y} {f : E →+* K}
    (hf : ∀ b, ‖f b‖ = y.seminorm b) : Continuous (f.comp ι) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hc := y.continuous_comap.tendsto 0
  simp only [map_zero] at hc
  exact hc.congr fun a ↦ (hf _).symm

/-- Extend an isometric realization of a point to its completed residue field. -/
theorem extendResidue {B K : Type*} [CommRing B] [NormedField K] [CompleteSpace K]
    {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}
    (x : RankOneSpectrum S ϖ ρ) (f : S.carrier →+* K)
    (hf : ∀ a, ‖f a‖ = x.seminorm a) :
    ∃ g : x.CompletedResidueField →+* K,
      Isometry g ∧ ∀ a, g (x.residueMap a) = f a := by
  have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
  let R := S.carrier ⧸ x.kerIdeal
  let p : S.carrier →+* R := Ideal.Quotient.mk _
  let q : R →+* K := Ideal.Quotient.lift x.kerIdeal f
    (fun a ha ↦ norm_eq_zero.mp ((hf a).trans ((x.mem_kerIdeal_iff a).mp ha)))
  have hq (a : S.carrier) : q (p a) = f a := Ideal.Quotient.lift_mk _ _ _
  have hqi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    intro ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (x.mem_kerIdeal_iff a).mpr
    rw [← hf, ← hq, ha, norm_zero]
  let F := FractionRing R
  let qF : F →+* K := IsFractionRing.lift hqi
  have hqF (a : S.carrier) : qF (algebraMap R F (p a)) = f a :=
    (IsFractionRing.lift_algebraMap hqi _).trans (hq a)
  have hn (v : F) : ‖qF v‖ = x.residueAbs v := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [map_div₀, norm_div, map_div₀, hqF, hqF, hf, hf,
      x.residueAbs_apply, x.residueAbs_apply]
  let g₀ : WithAbs x.residueAbs →+* K := qF.comp (WithAbs.equiv _).toRingHom
  have hg₀ : Isometry g₀ := (AddMonoidHomClass.isometry_iff_norm g₀).mpr fun a ↦
    (hn a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  let j : WithAbs x.residueAbs →+* x.CompletedResidueField :=
    x.residueFracMap.comp (WithAbs.equiv _).toRingHom
  have hj : Isometry j := (AddMonoidHomClass.isometry_iff_norm j).mpr fun a ↦
    (x.norm_residueFracMap a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  have hd : DenseRange j := by
    show Dense (Set.range (x.residueFracMap ∘ WithAbs.equiv x.residueAbs))
    rw [(WithAbs.equiv x.residueAbs).surjective.range_comp]
    exact x.denseRange_residueFracMap
  let g := IsDenseInducing.extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hgc := IsDenseInducing.continuous_extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hspec := IsDenseInducing.extendRingHom_eq hj.isUniformInducing hd hg₀.uniformContinuous
  refine ⟨g, (AddMonoidHomClass.isometry_iff_norm g).mpr ?_, fun a ↦ ?_⟩
  · have h : (fun a ↦ ‖g a‖) = (fun a ↦ ‖a‖) :=
      hd.equalizer (continuous_norm.comp hgc) continuous_norm (funext fun a ↦
        (congrArg norm (hspec a)).trans ((hg₀.norm_map_of_map_zero (map_zero g₀) a).trans
          (hj.norm_map_of_map_zero (map_zero j) a).symm))
    exact congrFun h
  · rw [← x.residueFracMap_mk a]
    exact (hspec (WithAbs.toAbs _ (algebraMap R F (p a)))).trans (hqF a)

variable {G : Set (RankOneSpectrumOver S (D.t 0) ρ E)}

private theorem pair_exists (hG : PartialGraph S D ρ E ℓ G)
    (hm : Movable S D ρ E) (ha : Avoids S D ρ E ℓ)
    (y : Y) (r : ℝ) (hr : 0 < r) (hr' : r < ρ) :
    ∃ P : PairAt, P.y = y ∧ P.radius = r ∧ P.w ∈ G := by
  obtain ⟨K, _, _, _, f, g, x, hf, hg, hfg, hd⟩ := hm y r hr hr'
  have hn := ha K f g y x hf hg hfg (hr.trans_eq hd.symm)
  obtain ⟨s, hs⟩ := hG.fibre x ((hg ℓ) ▸ norm_ne_zero_iff.mpr hn)
  obtain ⟨k, hk, he⟩ := extendResidue x g hg
  let := x.residueMap.toAlgebra
  let z := k.comp s.toRingHom
  have hz (a) : ‖z a‖ = (x.liftPoint s).seminorm a :=
    (hk.norm_map_of_map_zero (map_zero k) _).trans (x.liftPoint_seminorm s a).symm
  have hzg : z.comp ι = g := RingHom.ext fun a ↦
    (congrArg k (show s (ι a) = x.residueMap a from s.commutes a)).trans (he a)
  have hh : Motion D f (z.comp ι) := hzg.symm ▸ hfg
  exact ⟨{ K := K, f := f, z := z, y := y, w := x.liftPoint s,
           left := hf, right := hz, move := hh }, rfl,
    (congrArg (fun v ↦ ‖v - f (ι (D.t 0))‖) (RingHom.congr_fun hzg _)).trans hd,
    (hs _ (over_lift _ _)).mp rfl⟩

private theorem realize_section (P : PairAt) (x : X) (h : overPoint P.w x)
    (s : letI := x.residueMap.toAlgebra; E →ₐ[S.carrier] x.CompletedResidueField)
    (hs : x.liftPoint s = P.w) :
    ∃ k : x.CompletedResidueField →+* P.K, Isometry k ∧
      (∀ a, k (x.residueMap a) = P.z (ι a)) ∧ ∀ b, P.z b = k (s b) := by
  let := x.residueMap.toAlgebra
  obtain ⟨k, hk, he⟩ := extendResidue x (P.z.comp ι) (fun a ↦ (P.right _).trans (h a))
  refine ⟨k, hk, he, ringMaps_eq_of_norms x P.z s.toRingHom k
    (hk.norm_map_of_map_zero (map_zero k)) (fun a ↦ (he a).symm) s.commutes ?_⟩
  intro b
  rw [P.right, ← hs, liftPoint_seminorm]
  rfl

private theorem Pair.avoid (P : PairAt) (ha : Avoids S D ρ E ℓ) (h : 0 < P.radius) :
    P.w.seminorm (ι ℓ) ≠ 0 := by
  rw [← P.right, norm_ne_zero_iff]
  exact ha P.K P.f (P.z.comp ι) P.y (basePoint P.w) P.left (fun _ ↦ P.right _) P.move h

-- A point of the moving graph is rational in the residue field of the
-- moving base. Its mixed evaluations with the initial point are thus
-- determined by their common Gauss radius.
private theorem compare_pair (hG : PartialGraph S D ρ E ℓ G)
    (P Q : PairAt) (hp : P.w ∈ G) (hq : Q.w ∈ G)
    (he : P.y = Q.y) (hr : P.radius = Q.radius) (hn : P.w.seminorm (ι ℓ) ≠ 0)
    (d : Finset (E × E)) : P.value d ≤ Q.value d := by
  have h (b) : ‖P.f b‖ = ‖Q.f b‖ := by rw [P.left, Q.left, he]
  have ht : ‖P.z (ι (D.t 0))‖ = ‖Q.z (ι (D.t 0))‖ := by
    rw [P.right, Q.right, P.w.normalized, Q.w.normalized]
  obtain ⟨R, hf, hg, hl⟩ := P.move.compare Q.move h ht hr.le
  obtain ⟨_, _, hj, hl'⟩ := Q.move.compare P.move (fun b ↦ (h b).symm) ht.symm hr.ge
  have hz (a) : ‖P.z (ι a)‖ = ‖Q.z (ι a)‖ := le_antisymm (hl _ (hg a)) (hl' _ (hj a))
  let x := basePoint P.w
  have hq' : overPoint Q.w x := fun a ↦
    (Q.right _).symm.trans ((hz a).symm.trans (P.right _))
  obtain ⟨s, hs⟩ := hG.fibre x hn
  obtain ⟨k, hk, hka, hkb⟩ := realize_section P x (fun _ ↦ rfl) s ((hs _ (fun _ ↦ rfl)).mpr hp)
  obtain ⟨l, hL, hla, hlb⟩ := realize_section Q x hq' s ((hs _ hq').mpr hq)
  obtain ⟨W, hW, hab, hle⟩ := compare_residue R hl x k l hk hL
    (fun a ↦ by rw [hka, hla]; exact hg a)
  have hm (b) : (P.z b, Q.z b) ∈ W := by rw [hkb, hlb]; exact hab _
  have hw := W.sum_mem (t := d) fun b _ ↦ W.mul_mem (hW (hf b.1)) (hm b.2)
  simpa only [Pair.value, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] using hle _ hw

open Algebra.FormallyUnramified

-- Fix one expression for the diagonal idempotent as a sum of pure
-- tensors. Only at radius zero need the two maps agree on the base.
-- At positive radii we evaluate the same finite sum in the common field.
private theorem diagonal [Module.Finite S.carrier E] [Algebra.Etale S.carrier E] :
    ∃ d : Finset (E × E), ∀ P : PairAt, P.radius = 0 →
      (P.value d = 0 ∨ P.value d = 1) ∧ (P.value d = 1 ↔ P.f = P.z) := by
  obtain ⟨d, hd⟩ := TensorProduct.exists_finset (elem S.carrier E)
  refine ⟨d, fun P h ↦ ?_⟩
  let := (P.f.comp ι).toAlgebra
  let f : E →ₐ[S.carrier] P.K := { P.f with commutes' := fun _ ↦ rfl }
  let z : E →ₐ[S.carrier] P.K :=
    { P.z with commutes' := P.move.zero (cont_base P.left) h }
  have he : P.value d = ‖equalizerIdempotent f z‖ := by
    rw [equalizerIdempotent, hd, map_sum]
    rfl
  have hi : f = z ↔ P.f = P.z :=
    ⟨fun e ↦ RingHom.ext fun a ↦ DFunLike.congr_fun e a,
      fun e ↦ AlgHom.ext fun a ↦ RingHom.congr_fun e a⟩
  rw [he, ← hi, ← equalizerIdempotent_eq_one_iff]
  rcases (isIdempotentElem_equalizerIdempotent f z).eq_zero_or_one with e | e <;> simp [e]

private theorem at_center (hG : PartialGraph S D ρ E ℓ G)
    (P : PairAt) (h : P.radius = 0) (hn : P.y.seminorm (ι ℓ) ≠ 0) (hp : P.w ∈ G) :
    P.f = P.z ↔ P.y ∈ G := by
  have ha (a) : P.z (ι a) = P.f (ι a) := P.move.zero (cont_base P.left) h a
  let x := basePoint P.y
  have hh : overPoint P.w x := fun a ↦
    (P.right _).symm.trans ((congrArg norm (ha a)).trans (P.left _))
  obtain ⟨s, hs⟩ := hG.fibre x hn
  have he := (hs _ hh).mpr hp
  constructor
  · intro e
    have eq : P.w = P.y := RankOneSpectrumOver.ext (MulRingSeminorm.ext fun a ↦
      (P.right _).symm.trans ((congrArg (fun f : E →+* P.K ↦ ‖f a‖) e.symm).trans (P.left _)))
    exact eq ▸ hp
  · intro hy
    let := x.residueMap.toAlgebra
    obtain ⟨k, hk, hka, hkb⟩ := realize_section P x hh s he
    have hy' := (hs P.y (fun _ ↦ rfl)).mpr hy
    refine RingHom.ext fun b ↦ Eq.trans ?_ (hkb b).symm
    refine ringMaps_eq_of_norms x P.f s.toRingHom k (hk.norm_map_of_map_zero (map_zero k))
      (fun a ↦ ((hka a).trans (ha a)).symm) s.commutes (fun a ↦ ?_) b
    rw [P.left, ← hy', liftPoint_seminorm]
    rfl

private theorem Pair.center (P : PairAt) (h : P.radius = 0) :
    P.w.seminorm (ι ℓ) = P.y.seminorm (ι ℓ) := by
  rw [← P.right, ← P.left]
  exact congrArg (fun z : P.K ↦ ‖z‖) (P.move.zero (cont_base P.left) h ℓ)

private theorem eval_cont (a : E) : Continuous fun y : Y ↦ y.seminorm a :=
  (continuous_apply a).comp continuous_induced_dom

section Products
variable {I : Type u}

private theorem bounded_map [CompactSpace Y] (K : I → Type u) [∀ i, NormedField (K i)]
    (f : ∀ i, E →+* K i) (y : I → Y) (h : ∀ i b, ‖f i b‖ = (y i).seminorm b) :
    ∃ u : E →+* lp K ∞, ∀ i, (coord K i).comp u = f i := by
  have hb (b) : RingHom.pi f b ∈ lpInftySubring K := by
    obtain ⟨C, hC⟩ := (isCompact_range (eval_cont (S := S) (D := D) (ρ := ρ) b)).bddAbove
    refine memℓp_infty_iff.mpr ⟨C, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (h i b).trans_le (hC (Set.mem_range_self (y i)))
  exact ⟨(RingHom.pi f).codRestrict (lpInftySubring K) hb, fun _ ↦ RingHom.ext fun _ ↦ rfl⟩

private theorem limit_gauss {K : I → Type u} [∀ i, NormedField (K i)] {L : Type u}
    [NormedField L] {q : Ultrafilter I} {k : lp K ∞ →+* L}
    (hk : ∀ a, Tendsto (fun i ↦ ‖coord K i a‖) q (𝓝 ‖k a‖))
    (u : E →+* lp K ∞) (a : lp K ∞)
    (h : ∀ i, Gauss ((coord K i).comp u) (coord K i a)) :
    Gauss (k.comp u) (k a) := by
  intro P n
  rw [RingHom.comp_apply, ← Polynomial.hom_eval₂]
  refine le_of_tendsto_of_tendsto ((hk _).mul ((hk _).pow n)) (hk _) <|
    Eventually.of_forall fun i ↦ ?_
  dsimp only
  rw [Polynomial.hom_eval₂]
  exact h i P n

-- Realize an ultrafilter limit in a single field. Both seminorms and
-- the finite-level Gauss inequalities survive the limit.
private theorem limit_pair [CompactSpace Y] (hG : PartialGraph S D ρ E ℓ G)
    (P : I → PairAt) (q : Ultrafilter I) {y : Y} {r : ℝ}
    (hy : Tendsto (fun i ↦ (P i).y) q (𝓝 y))
    (hr : Tendsto (fun i ↦ (P i).radius) q (𝓝 r))
    (h : ∀ i, (P i).w ∈ G) (d : Finset (E × E)) :
    ∃ Q : PairAt, Q.y = y ∧ Q.radius = r ∧ (Q.w.seminorm (ι ℓ) ≠ 0 → Q.w ∈ G) ∧
      Tendsto (fun i ↦ (P i).value d) q (𝓝 (Q.value d)) := by
  let K := fun i ↦ (P i).K
  let _ (i) : NormedField (K i) := (P i).norm
  have _ (i) : IsUltrametricDist (K i) := (P i).ultra
  obtain ⟨L, _, _, _, k, hk⟩ := limit_field K q
  obtain ⟨u, hu⟩ := bounded_map K (fun i ↦ (P i).f) (fun i ↦ (P i).y) (fun i ↦ (P i).left)
  obtain ⟨v, hv⟩ := bounded_map K (fun i ↦ (P i).z) (fun i ↦ (P i).w) (fun i ↦ (P i).right)
  have hu' (i b) : coord K i (u b) = (P i).f b := RingHom.congr_fun (hu i) b
  have hv' (i b) : coord K i (v b) = (P i).z b := RingHom.congr_fun (hv i) b
  obtain ⟨w, _, hw⟩ := isCompact_univ.ultrafilter_le_nhds'
    (q.map (fun i ↦ (P i).w)) (Filter.univ_mem)
  have hw' : Tendsto (fun i ↦ (P i).w) q (𝓝 w) := hw
  have hf (b) : ‖(k.comp u) b‖ = y.seminorm b :=
    tendsto_nhds_unique (hk (u b)) (((eval_cont b).tendsto y |>.comp hy).congr fun i ↦
      ((P i).left b).symm.trans (congrArg norm (hu' i b).symm))
  have hz (b) : ‖(k.comp v) b‖ = w.seminorm b :=
    tendsto_nhds_unique (hk (v b)) (((eval_cont b).tendsto w |>.comp hw').congr fun i ↦
      ((P i).right b).symm.trans (congrArg norm (hv' i b).symm))
  have hb (z) : v (ι (D.c z)) = u (ι (D.c z)) := by
    refine lp.ext (funext fun i ↦ ?_)
    exact (hv' i _).trans (((P i).move.base z).trans (hu' i _).symm)
  have hm : Motion D (k.comp u) ((k.comp v).comp ι) := by
    refine ⟨fun z ↦ congrArg k (hb z), cont_base hz, fun n ↦ ?_⟩
    simp only [RingHom.comp_apply, ← map_sub]
    apply limit_gauss hk
    intro i
    rw [hu, map_sub, hv', hu']
    exact (P i).move.gauss n
  let Q : PairAt := { K := L, f := k.comp u, z := k.comp v, y := y, w := w,
                       left := hf, right := hz, move := hm }
  refine ⟨Q, rfl, ?_, ?_, ?_⟩
  · have ht := hk (v (ι (D.t 0)) - u (ι (D.t 0)))
    simp only [map_sub, hu', hv'] at ht
    exact tendsto_nhds_unique ht hr
  · intro hn
    have hp : 0 < w.seminorm (ι ℓ) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hn)
    obtain ⟨δ, hδ, hd⟩ := exists_between hp
    refine ((hG.closed δ hδ).mem_of_tendsto hw' ?_).1
    exact (((eval_cont _).tendsto w |>.comp hw').eventually_const_lt hd).mono
      (fun i hi ↦ ⟨h i, hi.le⟩)
  · have ht := hk (∑ b ∈ d, u b.1 * v b.2)
    simp only [map_sum, map_mul, hu', hv'] at ht
    exact ht

end Products

private theorem continuous_pair [CompactSpace Y] (hG : PartialGraph S D ρ E ℓ G)
    (ha : Avoids S D ρ E ℓ) (P : Y × ℝ → PairAt)
    (hy : ∀ p, (P p).y = p.1)
    (hr : ∀ p, p.2 ∈ Set.Ioo 0 ρ → (P p).radius = p.2)
    (hg : ∀ p, (P p).w ∈ G) (d : Finset (E × E))
    (p : Y × ℝ) (hp : p.2 ∈ Set.Ioo 0 ρ) : ContinuousAt (fun p ↦ (P p).value d) p := by
  refine continuousAt_iff_ultrafilter.mpr fun q hq ↦ ?_
  have ht : Tendsto Prod.snd q (𝓝 p.2) := (continuous_snd.tendsto p).mono_left hq
  have ht' := ht.congr' ((ht.eventually (isOpen_Ioo.mem_nhds hp)).mono
    (fun i hi ↦ (hr i hi).symm))
  obtain ⟨Q, hQ, hR, hw, hv⟩ := limit_pair hG P q
    (((continuous_fst.tendsto p).mono_left hq).congr fun i ↦ (hy i).symm) ht' hg d
  have hn := Q.avoid ha (hp.1.trans_eq hR.symm)
  have hn' := (P p).avoid ha (hp.1.trans_eq (hr p hp).symm)
  have he := hQ.trans (hy p).symm
  have h := hR.trans (hr p hp).symm
  have eq := le_antisymm (compare_pair hG Q (P p) (hw hn) (hg p) he h hn d)
    (compare_pair hG (P p) Q (hg p) (hw hn) he.symm h.symm hn' d)
  rw [eq] at hv
  exact hv

private theorem near_zero [CompactSpace Y] (hρ : 0 < ρ) (hG : PartialGraph S D ρ E ℓ G)
    (P : Y × ℝ → PairAt)
    (hy : ∀ p, (P p).y = p.1)
    (hr : ∀ p, p.2 ∈ Set.Ioo 0 ρ → (P p).radius = p.2)
    (hg : ∀ p, (P p).w ∈ G) (d : Finset (E × E))
    (hd : ∀ Q : PairAt, Q.radius = 0 →
      (Q.value d = 0 ∨ Q.value d = 1) ∧ (Q.value d = 1 ↔ Q.f = Q.z))
    (y : Y) :
    ∀ᶠ p in 𝓝 y ×ˢ 𝓝[>] (0 : ℝ), (P p).value d ≠ 1/2 ∧
      (y.seminorm (ι ℓ) ≠ 0 → (1/2 < (P p).value d ↔ y ∈ G)) := by
  refine Filter.mem_iff_ultrafilter.mpr fun q hq ↦ ?_
  have hfst : Tendsto Prod.fst q (𝓝 y) := (tendsto_fst (g := 𝓝[>] (0 : ℝ))).mono_left hq
  have hsnd : Tendsto Prod.snd q (𝓝[>] (0 : ℝ)) := (tendsto_snd (f := 𝓝 y)).mono_left hq
  have ht : Tendsto (fun p ↦ (P p).radius) q (𝓝 0) :=
    (hsnd.mono_right nhdsWithin_le_nhds).congr' <|
      (hsnd.eventually (Ioo_mem_nhdsGT hρ)).mono (fun i hi ↦ (hr i hi).symm)
  obtain ⟨Q, hQ, hR, hw, hv⟩ := limit_pair hG P q
    (hfst.congr fun i ↦ (hy i).symm) ht hg d
  have hiff (hn : y.seminorm (ι ℓ) ≠ 0) : Q.value d = 1 ↔ y ∈ G := by
    subst y
    exact (hd Q hR).2.trans (at_center hG Q hR hn (hw ((Q.center hR).trans_ne hn)))
  rcases (hd Q hR).1 with h | h
  · have he : ∀ᶠ p in q, (P p).value d < 1/2 :=
      hv.eventually_lt_const (h.trans_lt (by norm_num))
    exact he.mono fun p hp ↦ ⟨hp.ne, fun hn ↦ iff_of_false (not_lt.mpr hp.le)
      (fun hy ↦ zero_ne_one (h.symm.trans ((hiff hn).mpr hy)))⟩
  · have he : ∀ᶠ p in q, 1/2 < (P p).value d :=
      hv.eventually_const_lt (lt_of_lt_of_eq (by norm_num) h.symm)
    exact he.mono fun p hp ↦ ⟨hp.ne', fun hn ↦ iff_of_true hp ((hiff hn).mp h)⟩

/-- Paper: Complete IV.1.4.2.1, pp. 386–387. Extend the prescribed graph
as a clopen on the finite étale algebra using Gauss motions off its exceptional locus. -/
theorem extend_graph [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    (ht : Huber.IsPseudoUniformizer (D.t 0)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hG : PartialGraph S D ρ E ℓ G) (hm : Movable S D ρ E) (ha : Avoids S D ρ E ℓ) :
    ∃ V : Set Y, IsClopen V ∧ ∀ y, y.seminorm (ι ℓ) ≠ 0 → (y ∈ V ↔ y ∈ G) := by
  have : CompactSpace X := compactSpace_rankOneSpectrum ht hρ hρ'
  have : CompactSpace Y := compactSpace_spectrumOver
  have he (p : Y × ℝ) : ∃ P : PairAt, P.y = p.1 ∧
      (p.2 ∈ Set.Ioo 0 ρ → P.radius = p.2) ∧ P.w ∈ G := by
    by_cases hp : p.2 ∈ Set.Ioo 0 ρ
    · obtain ⟨P, hy, hr, hw⟩ := pair_exists hG hm ha p.1 p.2 hp.1 hp.2
      exact ⟨P, hy, fun _ ↦ hr, hw⟩
    · obtain ⟨r, hr, hr'⟩ := exists_between hρ
      obtain ⟨P, hy, _, hw⟩ := pair_exists hG hm ha p.1 r hr hr'
      exact ⟨P, hy, fun h ↦ (hp h).elim, hw⟩
  choose P hy hr hw using he
  obtain ⟨d, hd⟩ := diagonal (S := S) (D := D) (ρ := ρ) (E := E)
  have hn := near_zero hρ hG P hy hr hw d hd
  refine ⟨_, constant_side hρ (fun p ↦ (P p).value d) (continuous_pair hG ha P hy hr hw d)
    (fun y ↦ (hn y).mono fun _ h ↦ h.1), fun y h ↦ ?_⟩
  obtain ⟨U, hU, W, hW, h'⟩ := eventually_prod_iff.mp (hn y)
  constructor
  · intro hv
    obtain ⟨r, hr, h₁⟩ := (hW.and hv).exists
    exact ((h' hU.self_of_nhds hr).2 h).mp h₁
  · exact fun hy' ↦ hW.mono fun r hr ↦ ((h' hU.self_of_nhds hr).2 h).mpr hy'

end Graph
end Masullo.PartIV.Chapter1.Torsion
