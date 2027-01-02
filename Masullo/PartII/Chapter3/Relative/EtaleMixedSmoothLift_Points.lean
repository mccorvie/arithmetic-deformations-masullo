module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Extension
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Envelope

/-!
# Evaluation of a relative envelope of a polynomial ring

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15650, 15690–15700).

Let `(V, J)` be a divided power ring, let `V[Z_t] → S` be a presentation, and let `E` be its divided
power envelope relative to `(V, J)`. Let `T` be a divided power ring over `V` with `T/J_T = S`. A family
of lifts `l_t ∈ T` of the values of the variables gives exactly one map `E → T` of divided power rings
over `V` with `Z_t ↦ l_t` (`pointMap`, `pointMap_unique`). It is compatible with maps of `T`
(`pointMap_comp`) and with renaming of the variables and change of `V` (`pointMap_change`).

If `n! J_T^{[n]} = 0`, then the map factors through the quotient of `E` by `n! J_E^{[n]}`
(`order_le_ker_of_order`).

The evaluation is defined for all families of lifts. So on a simplicial set of variables any finite
number of families of lifts form the vertices of one simplex.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmoothLift

open Crystalline DividedPowers SpecialDiagonal

universe u

section Points

variable {V T : DividedPowerRing.{u}} {τ : Type u}

/-- A family of lifts of the values of the variables carries the kernel of the presentation into the
divided power ideal. -/
theorem ker_le_comap_eval {S : Type u} [CommRing S] {ev : MvPolynomial τ V →+* S} {q : T →+* S}
    (hq : RingHom.ker q = T.ideal) (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (hC : ∀ v, q (a.toRingHom v) = ev (MvPolynomial.C v)) (hX : ∀ t, q (l t) = ev (MvPolynomial.X t)) :
    RingHom.ker ev ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l) := fun x hx => by
  have h : q.comp (MvPolynomial.eval₂Hom a.toRingHom l) = ev := by
    refine MvPolynomial.ringHom_ext (fun v => ?_) fun t => ?_
    · exact (congrArg q (MvPolynomial.eval₂Hom_C _ _ v)).trans (hC v)
    · exact (congrArg q (MvPolynomial.eval₂Hom_X' _ _ t)).trans (hX t)
  exact hq.le ((RingHom.congr_fun h x).trans hx)

variable {K : Ideal (MvPolynomial τ V)}

/-- The evaluation `E → T`, `Z_t ↦ l_t`, of the relative envelope of a polynomial ring. -/
@[expose] def pointMap {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l)) :
    DPMorphism E.object.dividedPowers T.dividedPowers :=
  ((E.homEquiv T a).symm ⟨.ofRingHom (MvPolynomial.eval₂Hom a.toRingHom l)
      (Ideal.map_le_iff_le_comap.mpr h),
    IdealPair.Hom.ext_toRingHom _ _ (RingHom.ext fun v => MvPolynomial.eval₂Hom_C _ _ v)⟩).val

/-- The evaluation is a map over `V`. -/
theorem pointMap_structure {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l)) :
    (pointMap E a l h).comp E.structureMap = a :=
  ((E.homEquiv T a).symm _).property

/-- The evaluation on polynomials. -/
theorem pointMap_algebraMap {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l)) (x : MvPolynomial τ V) :
    (pointMap E a l h).toRingHom (E.algebraMap.toRingHom x) =
      MvPolynomial.eval₂Hom a.toRingHom l x := by
  have h₁ := congrArg (fun t => t.val.toRingHom x) ((E.homEquiv T a).apply_symm_apply
    ⟨.ofRingHom (MvPolynomial.eval₂Hom a.toRingHom l) (Ideal.map_le_iff_le_comap.mpr h),
      IdealPair.Hom.ext_toRingHom _ _ (RingHom.ext fun v => MvPolynomial.eval₂Hom_C _ _ v)⟩)
  rw [E.homEquiv_apply] at h₁
  exact h₁

/-- The evaluation sends `Z_t` to `l_t`. -/
theorem pointMap_X {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l)) (t : τ) :
    (pointMap E a l h).toRingHom (E.algebraMap.toRingHom (MvPolynomial.X t)) = l t :=
  (pointMap_algebraMap E a l h _).trans (MvPolynomial.eval₂Hom_X' _ _ t)

/-- The evaluation is the only map of divided power rings over `V` with `Z_t ↦ l_t`. -/
theorem pointMap_unique {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    (a : DPMorphism V.dividedPowers T.dividedPowers) (l : τ → T)
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l))
    (q : DPMorphism E.object.dividedPowers T.dividedPowers)
    (hq : ∀ v, q.toRingHom (E.algebraMap.toRingHom (MvPolynomial.C v)) = a.toRingHom v)
    (hX : ∀ t, q.toRingHom (E.algebraMap.toRingHom (MvPolynomial.X t)) = l t) :
    q = pointMap E a l h := by
  refine relative_hom_ext E fun x => ?_
  have h₁ : q.toRingHom.comp E.algebraMap.toRingHom = MvPolynomial.eval₂Hom a.toRingHom l :=
    MvPolynomial.ringHom_ext (fun v => (hq v).trans (MvPolynomial.eval₂Hom_C _ _ v).symm)
      fun t => (hX t).trans (MvPolynomial.eval₂Hom_X' _ _ t).symm
  exact (RingHom.congr_fun h₁ x).trans (pointMap_algebraMap E a l h x).symm

/-- The evaluation is natural in the divided power ring `T`. -/
theorem pointMap_comp {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    {T₁ : DividedPowerRing.{u}} (a : DPMorphism V.dividedPowers T.dividedPowers)
    (l : τ → T) (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom a.toRingHom l))
    (q : DPMorphism T.dividedPowers T₁.dividedPowers) {a₁ : DPMorphism V.dividedPowers T₁.dividedPowers}
    (ha : ∀ v, q.toRingHom (a.toRingHom v) = a₁.toRingHom v) {l₁ : τ → T₁}
    (hl : ∀ t, q.toRingHom (l t) = l₁ t)
    (h₁ : K ≤ T₁.ideal.comap (MvPolynomial.eval₂Hom a₁.toRingHom l₁)) :
    q.comp (pointMap E a l h) = pointMap E a₁ l₁ h₁ :=
  pointMap_unique E a₁ l₁ h₁ _
    (fun v => (congrArg q.toRingHom ((pointMap_algebraMap E a l h _).trans
      (MvPolynomial.eval₂Hom_C _ _ v))).trans (ha v))
    fun t => (congrArg q.toRingHom (pointMap_X E a l h t)).trans (hl t)

/-- The evaluation is natural for a change of `V` with a renaming of the variables. On variables the
family of lifts is restricted along the renaming. -/
theorem pointMap_change {hK : V.ideal.map (MvPolynomial.C (σ := τ)) ≤ K}
    (E : DividedPowerEnvelope V (MvPolynomial.C (σ := τ)) K hK)
    {V₁ : DividedPowerRing.{u}} {τ₁ : Type u} {K₁ : Ideal (MvPolynomial τ₁ V₁)}
    {hK₁ : V₁.ideal.map (MvPolynomial.C (σ := τ₁)) ≤ K₁}
    (E₁ : DividedPowerEnvelope V₁ (MvPolynomial.C (σ := τ₁)) K₁ hK₁)
    (δ : DPMorphism V.dividedPowers V₁.dividedPowers) (ρ : τ → τ₁)
    (m : DPMorphism E.object.dividedPowers E₁.object.dividedPowers)
    (hm : ∀ x, m.toRingHom (E.algebraMap.toRingHom x) =
      E₁.algebraMap.toRingHom (MvPolynomial.rename ρ (MvPolynomial.map δ.toRingHom x)))
    (a₁ : DPMorphism V₁.dividedPowers T.dividedPowers) (l₁ : τ₁ → T)
    (h₁ : K₁ ≤ T.ideal.comap (MvPolynomial.eval₂Hom a₁.toRingHom l₁))
    (h : K ≤ T.ideal.comap (MvPolynomial.eval₂Hom (a₁.comp δ).toRingHom (l₁ ∘ ρ))) :
    (pointMap E₁ a₁ l₁ h₁).comp m = pointMap E (a₁.comp δ) (l₁ ∘ ρ) h := by
  refine pointMap_unique E _ _ h _ (fun v => ?_) fun t => ?_
  · refine (congrArg (pointMap E₁ a₁ l₁ h₁).toRingHom (hm _)).trans ?_
    rw [MvPolynomial.map_C, MvPolynomial.rename_C, pointMap_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · refine (congrArg (pointMap E₁ a₁ l₁ h₁).toRingHom (hm _)).trans ?_
    rw [MvPolynomial.map_X, MvPolynomial.rename_X]
    exact pointMap_X E₁ a₁ l₁ h₁ (ρ t)

/-- If the factorial ideal of order `n` of `T` vanishes, then every map of divided power rings to `T`
factors through the quotient by the factorial ideal of order `n`. -/
theorem order_le_ker_of_order {U : DividedPowerRing.{u}} (q : DPMorphism U.dividedPowers
    T.dividedPowers) {n : ℕ} (hT : order T n = ⊥) : order U n ≤ RingHom.ker q.toRingHom := fun _ hx =>
  Ideal.mem_bot.mp (hT.le (order_map_le q n (Ideal.mem_map_of_mem _ hx)))

end Points

end Masullo.PartII.Chapter3.EtaleMixed.SmoothLift
