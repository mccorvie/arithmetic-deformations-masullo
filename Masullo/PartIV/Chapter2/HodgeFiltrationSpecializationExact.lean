module

public import Masullo.PartIV.Chapter2.HodgeFiltrationSpecialization

public section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

variable {p : ℕ} [Fact p.Prime]
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {R : DeRhamPeriods p}
variable {U : DivisionTower G v w p} {J : PeriodEvaluation R U} {d : DiscPeriods J}
variable {j r : ℕ} {k : DiscFields d j} {X : Shtuka G (𝓞 F) r}
variable {b : HodgeReduction k X}

local notation "τ[" k "]" => AlgHom.comp (DiscFields.ι k) (DiscFields.step k)
local notation "T[" k "," X "]" => PullbackModule (DiscFields.specialize k) (Shtuka.carrier X)
local notation "V[" k "," X "]" => PullbackModule (DiscFields.factor k τ[k]) T[k,X]
local notation "Ξ₀[" k "," S "]" => Submodule.map
  (LinearMap.restrictScalars R.B (LinearMap.comp (LinearMap.proj (R := R.K) τ[k])
    (LinearEquiv.toLinearMap (HodgeSpecialization.split S))))
  (FarguesPair.Ξ (HodgeSpecialization.pair S))

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. Projecting the local shtuka's lattice
to the chosen embedding gives the Rees lattice of (IV.2.7.2.2). -/
theorem HodgeSpecialization.chosenFactor_eq_rees (S : HodgeSpecialization b) :
    Ξ₀[k,S] = reesLattice b S.lift := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((S.components x).mp hx).1
  · intro hy
    classical
    let components : (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) →
        PullbackModule (k.factor τ) T[k,X] := Pi.single τ[k] y
    refine ⟨S.split.symm components, (S.components _).mpr ?_, ?_⟩
    · rw [S.split.apply_symm_apply]
      refine ⟨?_, fun τ hτ => ?_⟩
      · simpa only [components, Pi.single_eq_same] using hy
      · have hzero : components τ = 0 := by simp only [components, Pi.single_eq_of_ne hτ]
        rw [hzero]
        exact Submodule.zero_mem _
    · simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearEquiv.coe_toLinearMap, S.split.apply_symm_apply, components, Pi.single_eq_same]

section LiftedBasis

private theorem sw339_06_baseChange_apply {O A I M : Type*} [CommRing O] [CommRing A]
    [AddCommGroup M] [Module O M] (f : O →+* A) (e : Module.Basis I O M) (i : I) :
    (e.baseChange (ScalarTarget f) : Module.Basis I A (PullbackModule f M)) i =
      PullbackModule.toBase f M (e i) := by
  rw [PullbackModule.toBase_apply]
  exact Module.Basis.baseChange_apply (ScalarTarget f) e i

-- A semilinear map with integral coefficients preserves the span under a change of basis.
private theorem sw339_06_span_lifted_basis {A K E W M I : Type*} [CommRing A] [CommRing K]
    [CommRing E] [Algebra A K] [AddCommGroup W] [Module E W]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M] [Fintype I]
    (f : E →+* A) (l : W →ₛₗ[(algebraMap A K).comp f] M) (e : Module.Basis I E W) :
    Submodule.span A (Set.range l) = Submodule.span A (Set.range fun i => l (e i)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, rfl⟩
    rw [← e.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [l.map_smulₛₗ, RingHom.comp_apply, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self (e i)

local notation "a[" k "]" => RingHom.comp (AlgHom.toRingHom (DiscFields.step k)) (DiscFields.incl k)
local notation "W[" k "," X "]" => PullbackModule a[k] T[k,X]

private theorem sw339_06_lifted_basis (S : HodgeSpecialization b)
    (e : Module.Basis (Fin r) k.E W[k,X]) :
    ∃ eK : Module.Basis (Fin r) R.K V[k,X],
      (∀ i, eK i = S.lift (e i)) ∧
      Submodule.span R.B (Set.range (PullbackModule.toBase (k.factor τ[k]) T[k,X])) =
        Submodule.span R.B (Set.range fun i => S.lift (e i)) := by
  let f := (R.lift k.ι).toRingHom
  let q := (algebraMap R.B R.K).comp f
  have hlift : R.lift τ[k] = (R.lift k.ι).comp k.step :=
    (R.lift_unique τ[k]).unique (R.res_lift τ[k]) (by rw [← AlgHom.comp_assoc, R.res_lift])
  have hq : q.comp a[k] = k.factor τ[k] := by
    rw [DiscFields.factor, hlift]
    rfl
  let φ := (PullbackModule.compEquiv a[k] q T[k,X]).trans (PullbackModule.congr hq T[k,X])
  have hl : φ.toLinearMap.comp (PullbackModule.toBase q W[k,X]) = S.lift := by
    apply PullbackModule.semilinear_ext
    intro t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply,
      φ, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      S.lift_tmul, one_mul, map_one]
  let eQ : Module.Basis (Fin r) R.K (PullbackModule q W[k,X]) := e.baseChange (ScalarTarget q)
  let eK := eQ.map φ
  refine ⟨eK, fun i => ?_, ?_⟩
  · have hmap : eK i = φ (eQ i) := Module.Basis.map_apply eQ φ i
    have hbase : eQ i = PullbackModule.toBase q W[k,X] (e i) :=
      sw339_06_baseChange_apply q e i
    rw [hmap, hbase]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using DFunLike.congr_fun hl (e i)
  · let eE : Module.Basis (Fin r) k.E W[k,X] := S.basis.baseChange (ScalarTarget a[k])
    have h (i : Fin r) :
        S.lift (eE i) = PullbackModule.toBase (k.factor τ[k]) T[k,X] (S.basis i) := by
      have hbase : eE i = PullbackModule.toBase a[k] T[k,X] (S.basis i) :=
        sw339_06_baseChange_apply a[k] S.basis i
      rw [hbase, PullbackModule.toBase_apply, S.lift_tmul, map_one, PullbackModule.toBase_apply]
    calc
      _ = Submodule.span R.B (Set.range fun i => S.lift (eE i)) := by
        rw [funext h]
        exact sw339_06_span_lifted_basis ((R.lift τ[k]).toRingHom.comp k.incl) _ S.basis
      _ = Submodule.span R.B (Set.range S.lift) :=
        (sw339_06_span_lifted_basis f S.lift eE).symm
      _ = _ := sw339_06_span_lifted_basis f S.lift e

end LiftedBasis

section Rees

-- For a ≤ λᵢ the generator at level a is an integral multiple of the one at level λᵢ.
private theorem sw339_06_diagonal_rees_span {A K E W M I : Type*}
    [CommRing A] [Field K] [Field E] [Algebra A K] [AddCommGroup W] [Module E W]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M]
    (f : E →+* A) (l : W →ₛₗ[(algebraMap A K).comp f] M) (t : A) (z : Kˣ)
    (hz : (z : K) = algebraMap A K t) (e : Module.Basis I E W) (jumps : I → ℤ) :
    (⨆ a : ℤ, Submodule.span A ((fun x => (↑(z ^ (-a)) : K) • l x) ''
      (Submodule.span E (e '' {i | a ≤ jumps i}) : Set W))) =
      Submodule.span A (Set.range fun i => (↑(z ^ (-jumps i)) : K) • l (e i)) := by
  let L := Submodule.span A (Set.range fun i => (↑(z ^ (-jumps i)) : K) • l (e i))
  refine le_antisymm (iSup_le fun a => Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change (↑(z ^ (-a)) : K) • l x ∈ L
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' : 0 ≤ jumps i - a := sub_nonneg.mpr hi
      have hp : (↑(z ^ (jumps i - a)) : K) = algebraMap A K (t ^ (jumps i - a).toNat) := by
        nth_rw 1 [← Int.toNat_of_nonneg hi']
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hz, map_pow]
      have ha : jumps i - a + -jumps i = -a := by omega
      have hscale : (↑(z ^ (-a)) : K) • l (e i) =
          (↑(z ^ (jumps i - a)) : K) • ((↑(z ^ (-jumps i)) : K) • l (e i)) := by
        rw [smul_smul, ← Units.val_mul, ← zpow_add, ha]
      rw [hscale, hp, algebraMap_smul]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    | zero => rw [map_zero, smul_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact L.add_mem hx hy
    | smul s x _ hx =>
      rw [l.map_smulₛₗ, RingHom.comp_apply, smul_comm, algebraMap_smul]
      exact L.smul_mem _ hx
  · rintro _ ⟨i, rfl⟩
    apply le_iSup (fun a : ℤ => Submodule.span A ((fun x => (↑(z ^ (-a)) : K) • l x) ''
      (Submodule.span E (e '' {j | a ≤ jumps j}) : Set W))) (jumps i)
    exact Submodule.subset_span
      ⟨e i, Submodule.subset_span ⟨i, show jumps i ≤ jumps i from le_rfl, rfl⟩, rfl⟩

end Rees

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. Clause c4. On the chosen embedding,
the relative position of the local shtuka's lattice and the completed trivial lattice has
jumps given by the elementary divisors of the edge comparison. The Lean source index `j`
corresponds to the paper's pair `(w, j + 1)`. -/
theorem HodgeSpecialization.chosenFactor_relativePosition (S : HodgeSpecialization b) :
    let ξ := (IsLocalization.Away.algebraMap_isUnit (S := R.K) (R.inc R.ξ)).unit
    ∃ e : Module.Basis (Fin r) R.K V[k,X],
      Submodule.span R.B (Set.range (PullbackModule.toBase (k.factor τ[k]) T[k,X])) =
        Submodule.span R.B (Set.range e) ∧
      Ξ₀[k,S] = Submodule.span R.B
        (Set.range fun i => (↑(ξ ^ (-hodgeType X U.hw j i)) : R.K) • e i) := by
  obtain ⟨e, he⟩ := hodge_jumps b
  obtain ⟨eK, heK, hspan⟩ := sw339_06_lifted_basis S e
  let z := (IsLocalization.Away.algebraMap_isUnit (S := R.K) (R.inc R.ξ)).unit
  have hz : (z : R.K) = algebraMap R.B R.K (R.inc R.ξ) := IsUnit.unit_spec _
  refine ⟨eK, ?_, ?_⟩
  · rw [show (⇑eK : Fin r → V[k,X]) = _ from funext heK]
    exact hspan
  · rw [S.chosenFactor_eq_rees]
    simpa only [reesLattice, he, heK, Units.val_zpow_eq_zpow_val, z, IsUnit.unit_spec] using
      sw339_06_diagonal_rees_span (R.lift k.ι).toRingHom S.lift (R.inc R.ξ) z hz e
        (hodgeType X U.hw j)

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The first-factor twist has a
nonzero chosen lattice and a jump at one in rank one. -/
theorem hodge_specialization_chosenFactor_witness (d : DiscPeriods J) :
    let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
    ∃ (k : DiscFields d 0) (b : HodgeReduction k X) (S : HodgeSpecialization b),
      (∀ i, hodgeType X U.hw 0 i = 1) ∧ b.fil 1 ≠ ⊥ ∧ b.fil 2 = ⊥ ∧ Ξ₀[k,S] ≠ ⊥ := by
  dsimp only
  obtain ⟨k, b, S, _, ht, h₁, h₂, _⟩ := hodge_specialization_witness d
  refine ⟨k, b, S, ht, h₁, h₂, ?_⟩
  rw [S.chosenFactor_eq_rees]
  intro h
  have hspan := S.full.span_eq_top
  rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
  let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
  let e : V[k,X] ≃ₗ[R.K] R.K :=
    (PullbackModule.compEquiv k.specialize (k.factor τ[k]) (GlobalDisc F H (𝓞 F))).trans
      (PullbackModule.selfEquiv _)
  have hm : e.symm 1 ∈ (⊥ : Submodule R.K _) := hspan.symm ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hm
  exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e hm)

end Masullo.PartIV.Shtukas
