module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Residue
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_SpecialEnvelope
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.CechEnvelopeProducts

/-!
# The universal property of the ordinary PD quotients

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `T` be a divided power ring over `(S, pS, γ)` in which `pⁿ⁺¹ = 0`. A morphism from
`Dᵃ/pⁿ⁺¹` to `T` over `S` is the same as a family of elements `t (i, v)` of `T`, for `i ≤ a` and `v`
in the generating set of the chart, which lifts the generators modulo the divided power ideal.

The proof goes through the envelope of the special fibre. Its universal property gives the
morphism, which factors through the quotient by `pⁿ⁺¹`. Then `specialLevelIso` gives the result for
`Dᵃ/pⁿ⁺¹`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

section Factor

/-- A morphism of divided power rings factors through the quotient by a power of `p` which
vanishes in the target. -/
theorem levelFactor_exists {E : Type u} [CommRing E] {J : Ideal E} {ε : DividedPowers J} {q m : ℕ}
    (hl : IsPAdicLevel J ε q m) {T : DividedPowerRing.{u}} (b : DividedPowerRing.of E J ε ⟶ T)
    (h : (q : T) ^ m = 0) : ∃ l : pAdicLevelRing J ε q hl ⟶ T, pAdicLevelProj J ε q hl ≫ l = b := by
  let l : E ⧸ Ideal.span {(q : E)} ^ m →+* T :=
    Ideal.Quotient.lift _ (show E →+* T from b.toRingHom) (by
      intro x hx
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [map_mul, map_pow, map_natCast, h, zero_mul])
  have e : l.comp (pAdicLevelProj J ε q hl).toRingHom = b.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  have hd : ε.IsDPMorphism T.dividedPowers (l.comp (pAdicLevelProj J ε q hl).toRingHom) :=
    e ▸ b.isDPMorphism
  exact ⟨DividedPowers.DPMorphism.mk' (f := l) (DividedPowers.IsDPMorphism.of_comp _ _ _
      (pAdicLevelProj J ε q hl).toRingHom _ rfl (pAdicLevelProj J ε q hl).isDPMorphism hd),
    DividedPowers.DPMorphism.ext (funext fun x => RingHom.congr_fun e x)⟩

end Factor

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "γ" => crystallineBasePowers p N
local notation:max "Rk" C:arg => Finite.sections C ⧸ pI (Finite.sections C)

attribute [local instance] crystallineBaseFactPrime

section Coordinates

variable (C : DiagonalChart f) (a n : ℕ)

local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C a)
local notation "E" => DividedPowerEnvelope.object (fibreEnvelope p N C a)
local notation "projE" => pAdicLevelProj (DividedPowerRing.ideal E) (DividedPowerRing.dividedPowers E)
  p.val (fibre_level p N C a n)

/-- The class in `Dᵃ/pⁿ⁺¹` of the generator `v` at the vertex `i`. -/
@[expose] def levelVariable (i : Fin (a+1) × C.V) : levelRing p N C a n :=
  levelClass p N C a n ((C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.X i))

/-- In the functions on the chart modulo `p` it is the generator. -/
theorem levelAugmentation_variable (i : Fin (a+1) × C.V) :
    levelAugmentation p N C a n (levelVariable p N C a n i) =
      Ideal.Quotient.mk (pI (Finite.sections C)) i.2.val :=
  (levelAugmentation_class p N C a n _).trans (congrArg (Ideal.Quotient.mk _)
    ((augmentation_polynomial C a _).trans (evaluation_X C a i)))

/-- In the envelope of the special fibre it is the class of the variable. -/
theorem specialLevelHom_variable (i : Fin (a+1) × C.V) :
    (specialLevelHom p N C a n).toRingHom (levelVariable p N C a n i) =
      Ideal.Quotient.mk (pI E ^ (n+1))
        ((fibreEnvelope p N C a).algebraMap.toRingHom (MvPolynomial.X i)) :=
  (specialLevelHom_class p N C a n _).trans (congrArg (Ideal.Quotient.mk _)
    ((toFibre_polynomial p N C a _).trans (congrArg _ (MvPolynomial.map_X _ _))))

/-- On scalars the comparison with the special fibre is the structure of its envelope. -/
theorem specialLevelHom_base (s : S) :
    (specialLevelHom p N C a n).toRingHom (baseMap p N C a n s) =
      Ideal.Quotient.mk (pI E ^ (n+1)) ((fibreEnvelope p N C a).structureMap.toRingHom s) := by
  let q := Ideal.Quotient.mk (pI E ^ (n+1))
  let c : S →+* E := (fibreEnvelope p N C a).structureMap.toRingHom
  have hE : (p.val : E ⧸ pI E ^ (n+1)) ^ (n+1) = 0 := by
    rw [← map_natCast q, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  have h : RingHom.comp (specialLevelHom p N C a n).toRingHom (baseMap p N C a n) = q.comp c :=
    base_ext p N n hE fun b =>
      (congrArg (specialLevelHom p N C a n).toRingHom (baseMap_scalar p N C a n b)).trans
        ((specialLevelHom_class p N C a n _).trans (congrArg q (toFibre_scalar p N C a b)))
  exact RingHom.congr_fun h s

variable {T : DividedPowerRing.{u}}

/-- A morphism out of `Dᵃ/pⁿ⁺¹` over `S` is determined by the images of the generators. -/
theorem level_hom_ext {g g' : levelRing p N C a n ⟶ T}
    (hb : baseHom p N C a n ≫ g = baseHom p N C a n ≫ g')
    (h : ∀ i, g.toRingHom (levelVariable p N C a n i) = g'.toRingHom (levelVariable p N C a n i)) :
    g = g' := by
  let e := specialLevelIso p N C a n
  have he (z : levelRing p N C a n) : e.inv.toRingHom ((specialLevelHom p N C a n).toRingHom z) = z :=
    congrArg (fun t : levelRing p N C a n ⟶ levelRing p N C a n => t.toRingHom z)
      ((congrArg (· ≫ e.inv) (specialLevelIso_hom p N C a n).symm).trans e.hom_inv_id)
  have hs (k : levelRing p N C a n ⟶ T) (s : S) :
      k.toRingHom (e.inv.toRingHom (Ideal.Quotient.mk (pI E ^ (n+1))
        ((fibreEnvelope p N C a).structureMap.toRingHom s))) = k.toRingHom (baseMap p N C a n s) :=
    congrArg k.toRingHom ((congrArg e.inv.toRingHom (specialLevelHom_base p N C a n s).symm).trans (he _))
  have hv (k : levelRing p N C a n ⟶ T) (i : Fin (a+1) × C.V) :
      k.toRingHom (e.inv.toRingHom (Ideal.Quotient.mk (pI E ^ (n+1))
        ((fibreEnvelope p N C a).algebraMap.toRingHom (MvPolynomial.X i)))) =
          k.toRingHom (levelVariable p N C a n i) :=
    congrArg k.toRingHom ((congrArg e.inv.toRingHom (specialLevelHom_variable p N C a n i).symm).trans
      (he _))
  have hb' (s : S) : g.toRingHom (baseMap p N C a n s) = g'.toRingHom (baseMap p N C a n s) :=
    congrArg (fun t : DividedPowerRing.of S (pI S) γ ⟶ T => t.toRingHom s) hb
  let θ (k : levelRing p N C a n ⟶ T) : E ⟶ T := projE ≫ e.inv ≫ k
  have ht : θ g = θ g' := by
    refine envelopeHom_ext (fibreEnvelope p N C a) T (θ g) (θ g') ?_ ?_
    · exact DividedPowers.DPMorphism.ext (funext fun s =>
        (hs g s).trans ((hb' s).trans (hs g' s).symm))
    · refine MvPolynomial.ringHom_ext (fun s => ?_) fun i =>
        (hv g i).trans ((h i).trans (hv g' i).symm)
      have hc := RingHom.congr_fun (fibreEnvelope p N C a).algebraMap_comp s
      refine (congrArg (θ g).toRingHom hc).trans (Eq.trans ?_ (congrArg (θ g').toRingHom hc).symm)
      exact (hs g s).trans ((hb' s).trans (hs g' s).symm)
  refine DividedPowers.DPMorphism.ext (funext fun z => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((specialLevelHom p N C a n).toRingHom z)
  have hz : e.inv.toRingHom (Ideal.Quotient.mk (pI E ^ (n+1)) y) = z :=
    (congrArg e.inv.toRingHom hy).trans (he z)
  have h₁ := congrArg (fun t : E ⟶ T => t.toRingHom y) ht
  exact (congrArg g.toRingHom hz).symm.trans (h₁.trans (congrArg g'.toRingHom hz))

/-- A family of lifts of the generators defines a morphism out of `Dᵃ/pⁿ⁺¹` over `S`. Here the
generators are compared in a ring `W` under `T` and under the functions on the chart modulo `p`,
where the kernel of `T → W` is contained in the divided power ideal. -/
theorem level_hom_exists (b : DividedPowerRing.of S (pI S) γ ⟶ T) (hT : (p.val : T) ^ (n+1) = 0)
    {W : Type u} [CommRing W] (q : T →+* W) (hq : RingHom.ker q ≤ T.ideal)
    (r : Rk C →+* W)
    (hr : ∀ s : S, q (b.toRingHom s) = r (fibreScalars p N C (Ideal.Quotient.mk (pI S) s)))
    (t : Fin (a+1) × C.V → T)
    (ht : ∀ i, q (t i) = r (Ideal.Quotient.mk (pI (Finite.sections C)) i.2.val)) :
    ∃ g : levelRing p N C a n ⟶ T, baseHom p N C a n ≫ g = b ∧
      ∀ i, g.toRingHom (levelVariable p N C a n i) = t i := by
  let s₀ := CrystallineFibre.situation N (Finite.fibre p N C)
  let ε := CrystallineFibre.presentation N (Finite.fibre p N C) (Finite.chart N C)
  let π := tensorPowerPresentation s₀ ε a
  have hW : (Finite.fibre p N C).powers = γ := crystallineBasePowers_unique p N _
  let b' : DividedPowers.DPMorphism (Finite.fibre p N C).powers T.dividedPowers :=
    DividedPowers.DPMorphism.mk' (f := b.toRingHom)
      ((congrArg (fun k : DividedPowers (pI S) => k.IsDPMorphism T.dividedPowers b.toRingHom)
        hW).mpr b.isDPMorphism)
  let φ : MvPolynomial (Fin (a+1) × C.V) S →+* T := MvPolynomial.eval₂Hom b.toRingHom t
  have hφ : q.comp φ = r.comp π.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun i => ?_
    · refine (congrArg q (MvPolynomial.eval₂Hom_C _ _ _)).trans ((hr s).trans (congrArg r ?_))
      exact (π.commutes s).symm
    · refine (congrArg q (MvPolynomial.eval₂Hom_X' _ _ _)).trans ((ht i).trans (congrArg r ?_))
      exact ((congrArg π (MvPolynomial.map_X ρ i)).symm.trans
        ((fibrePresentation_map p N C a (MvPolynomial.X i)).trans
          (congrArg (Ideal.Quotient.mk _) (evaluation_X C a i)))).symm
  have hJ : (RingHom.ker π.toRingHom).map φ ≤ T.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => hq ?_
    exact (RingHom.congr_fun hφ x).trans ((congrArg r hx).trans (map_zero r))
  have hc : φ.comp (algebraMap S (MvPolynomial (Fin (a+1) × C.V) S)) = b'.toRingHom :=
    RingHom.ext fun s => MvPolynomial.eval₂Hom_C _ _ _
  let ψ : E ⟶ T := GlobalCrystallineSituation.CechEnvelope.envLift (fibreEnvelope p N C a) T b' φ hJ hc
  have hψs (s : S) : ψ.toRingHom ((fibreEnvelope p N C a).structureMap.toRingHom s) = b.toRingHom s :=
    congrArg (fun k => DividedPowers.DPMorphism.toRingHom k s)
      (GlobalCrystallineSituation.CechEnvelope.envLift_comp_structureMap
        (fibreEnvelope p N C a) T b' φ hJ hc)
  have hψX (i : Fin (a+1) × C.V) : ψ.toRingHom ((fibreEnvelope p N C a).algebraMap.toRingHom
      (MvPolynomial.X i)) = t i :=
    (RingHom.congr_fun (GlobalCrystallineSituation.CechEnvelope.envLift_comp_algebraMap
      (fibreEnvelope p N C a) T b' φ hJ hc) _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  obtain ⟨l, hl⟩ := levelFactor_exists (fibre_level p N C a n) ψ hT
  have hl' (y : E) : l.toRingHom (Ideal.Quotient.mk (pI E ^ (n+1)) y) = ψ.toRingHom y :=
    congrArg (fun k : E ⟶ T => k.toRingHom y) hl
  refine ⟨specialLevelHom p N C a n ≫ l, DividedPowers.DPMorphism.ext (funext fun s => ?_), fun i => ?_⟩
  · exact (congrArg l.toRingHom (specialLevelHom_base p N C a n s)).trans ((hl' _).trans (hψs s))
  · exact (congrArg l.toRingHom (specialLevelHom_variable p N C a n i)).trans ((hl' _).trans (hψX i))

/-- A morphism out of `Dᵃ/pⁿ⁺¹` over `S` which lifts the generators induces on the closed fibres
the given map from the functions on the chart modulo `p`. -/
theorem level_hom_fibre (g : levelRing p N C a n ⟶ T) {W : Type u} [CommRing W] (q : T →+* W)
    (hq : T.ideal ≤ RingHom.ker q) (r : Rk C →+* W)
    (hr : ∀ s : S, q (g.toRingHom (baseMap p N C a n s)) =
      r (fibreScalars p N C (Ideal.Quotient.mk (pI S) s)))
    (ht : ∀ i, q (g.toRingHom (levelVariable p N C a n i)) =
      r (Ideal.Quotient.mk (pI (Finite.sections C)) i.2.val)) (z : levelRing p N C a n) :
    q (g.toRingHom z) = r (levelAugmentation p N C a n z) := by
  let l : levelRing p N C a n →+* W := q.comp g.toRingHom
  let l' : levelRing p N C a n →+* W := r.comp (levelAugmentation p N C a n)
  let P₀ : MvPolynomial (Fin (a+1) × C.V) A₀ →+* levelRing p N C a n :=
    (levelClass p N C a n).comp (C.pdEnvelope a).algebraMap.toRingHom
  have h₁ : l.comp P₀ = l'.comp P₀ := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_
    · have hb : P₀ (MvPolynomial.C b) = baseMap p N C a n (ρ b) :=
        (congrArg (levelClass p N C a n)
          (RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp b)).trans (baseMap_scalar p N C a n b).symm
      refine (congrArg l hb).trans (Eq.trans ?_ (congrArg l' hb).symm)
      exact (hr (ρ b)).trans
        (congrArg r (RingHom.congr_fun (levelAugmentation_base p N C a n) (ρ b))).symm
    · exact (ht i).trans (congrArg r (levelAugmentation_variable p N C a n i)).symm
  obtain ⟨x, rfl⟩ := levelClass_surjective p N C a n z
  obtain ⟨y, hy⟩ := polynomial_add_ideal C a x
  have hm : levelClass p N C a n (x - (C.pdEnvelope a).algebraMap.toRingHom y) ∈
      (levelRing p N C a n).ideal := mk_mem_fullIdeal _ _ _ hy
  let L : D →+* W := l.comp (levelClass p N C a n)
  let L' : D →+* W := l'.comp (levelClass p N C a n)
  have e : L (x - (C.pdEnvelope a).algebraMap.toRingHom y) = 0 :=
    hq (g.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hm))
  have e' : L' (x - (C.pdEnvelope a).algebraMap.toRingHom y) = 0 :=
    (congrArg r (RingHom.mem_ker.mp ((ker_levelAugmentation p N C a n).ge hm))).trans (map_zero r)
  rw [map_sub, sub_eq_zero] at e e'
  exact e.trans ((RingHom.congr_fun h₁ y).trans e'.symm)

end Coordinates

section Transitions

variable {i j : DiagonalChart f × SimplexCategory} {m n : ℕ}

/-- A change of precision, chart and simplex sends the generator `v` at the vertex `k` to the
restriction of `v` at the image of `k`. -/
theorem levelHom_variable (h : n ≤ m) (t : i ⟶ j) (k : Fin (i.2.len+1) × i.1.V) :
    (levelHom p N h t).toRingHom (levelVariable p N i.1 i.2.len m k) =
      levelVariable p N j.1 j.2.len n (t.2.toOrderHom k.1,
        ⟨X.presheaf.map (homOfLE (DiagonalChart.Refines.subset (leOfHom t.1))).op k.2.val,
          DiagonalChart.Refines.members (leOfHom t.1) _ k.2.property⟩) :=
  (levelMap_class p N h t _).trans (congrArg (levelClass p N j.1 j.2.len n)
    (ordinaryPDMap_X (leOfHom t.1) t.2 k))

end Transitions

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
