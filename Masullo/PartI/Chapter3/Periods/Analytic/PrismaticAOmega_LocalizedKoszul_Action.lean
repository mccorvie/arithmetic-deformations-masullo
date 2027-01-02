module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Topology

/-!
# The localized Kummer representation on `𝔸_inf`

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii) and Proposition 9.14. For every
principal open `b` the Kummer group acts on the value at `b` of the presheaf `𝔸_inf` of the
localized Kummer limit. With the weak topology the action is jointly continuous: modulo `p` every
element of the completed limit comes from a finite level, so its stabilizer is open. Restriction to
a smaller principal open is continuous and equivariant. Thus the values form a presheaf of
topological representations over `𝔸_inf(𝒪_C)`, on all principal opens including the empty one.

The scalars `𝔸_inf(𝒪_C)` have the discrete topology, as for the representation
`kummerRepresentation` of the global tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Filter Topology Ideal KummerTorus EtaleKummerTower
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg
open scoped TensorProduct NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic scalarTopology scalarDiscrete

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "Γ" => gamma q d O
local notation "W₀" => WittVector q (PreTilt O q)

section Ring

variable {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {G : Type} [Group G] [TopologicalSpace G]

/-- The topological representation on a topological `k`-algebra given by a jointly continuous action
through ring automorphisms fixing the scalars. The scalars have the discrete topology. -/
@[expose] def ringRepresentation (S : Type) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] (φ : k →+* S) (ρ : G → S →+* S) (hφ : ∀ t r, ρ t (φ r) = φ r)
    (h1 : ∀ x, ρ 1 x = x) (hm : ∀ s t x, ρ (s * t) x = ρ s (ρ t x))
    (hc : Continuous fun z : G × S => ρ z.1 z.2) : TopRep.{0} k G := by
  letI := φ.toAlgebra
  let : ContinuousSMul k S := continuousSMul_of_algebraMap _ _ continuous_of_discreteTopology
  exact TopRep.of (X := S) (ContRepresentation.ofMonoidHom
    { toFun := fun t =>
        { toFun := ρ t
          map_add' := map_add _
          map_smul' := fun r x => (map_mul (ρ t) (φ r) x).trans (congrArg (· * ρ t x) (hφ t r))
          cont := hc.comp (continuous_const.prodMk continuous_id) }
      map_one' := ContinuousLinearMap.ext h1
      map_mul' := fun s t => ContinuousLinearMap.ext (hm s t) })

/-- An equivariant continuous ring homomorphism over the scalars is a map of representations. -/
@[expose] def ringRepresentationMap {S T : Type} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {φ : k →+* S} {ρ : G → S →+* S} (hφ : ∀ t r, ρ t (φ r) = φ r)
    (h1 : ∀ x, ρ 1 x = x) (hm : ∀ s t x, ρ (s * t) x = ρ s (ρ t x))
    (hc : Continuous fun z : G × S => ρ z.1 z.2)
    {ψ : k →+* T} {τ : G → T →+* T} (hψ : ∀ t r, τ t (ψ r) = ψ r)
    (h1' : ∀ x, τ 1 x = x) (hm' : ∀ s t x, τ (s * t) x = τ s (τ t x))
    (hc' : Continuous fun z : G × T => τ z.1 z.2)
    (f : S →+* T) (hf : Continuous f) (hs : ∀ r, f (φ r) = ψ r)
    (he : ∀ t x, f (ρ t x) = τ t (f x)) :
    ringRepresentation S φ ρ hφ h1 hm hc ⟶ ringRepresentation T ψ τ hψ h1' hm' hc' :=
  ConcreteCategory.ofHom (C := TopRep.{0} k G)
    (X := ringRepresentation S φ ρ hφ h1 hm hc) (Y := ringRepresentation T ψ τ hψ h1' hm' hc')
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r x => (map_mul f (φ r) x).trans (congrArg (· * f x) (hs r))
      cont := hf
      isIntertwining' := fun t => ContinuousLinearMap.ext fun x => he t x }

end Ring

section Orbit

/-- The Kummer action on the value of the completed limit on a principal open. -/
@[expose] def openAction (b : (BasisOpens 𝓑)ᵒᵖ) (t : Γ) :
    (limitPresheaf c d g).obj b →+* (limitPresheaf c d g).obj b :=
  ((limitPresheafAction c d g t).app b).hom

private theorem openAction_eq (b : (BasisOpens 𝓑)ᵒᵖ) (t : Γ) :
    openAction c d g b t =
      (localLimitAction c d g (equation c b.unop) t).toAlgHom.toRingHom :=
  (localLimitAction_eq c d g (equation c b.unop) t).symm

/-- Paper: BMS Proposition 9.14, pp. 77–80. Modulo `p` the action on an element of the localized
limit only depends on the action on some finite level. -/
theorem openAction_finite (b : (BasisOpens 𝓑)ᵒᵖ) (x : ModP ((limitPresheaf c d g).obj b) q) :
    ∃ n, ∀ s t : Γ, s.val n = t.val n →
      ModP.map q (openAction c d g b s) x = ModP.map q (openAction c d g b t) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, y, h⟩ := localApprox c d g (equation c b.unop) 1 x
  rw [pow_one] at h
  refine ⟨n, fun s t e => ?_⟩
  have key (u : Γ) : (q : LocalLimit c d g (equation c b.unop)) ∣
      localLimitAction c d g (equation c b.unop) u x -
        localInto c d g (equation c b.unop) n
          (localStageAction c d g (equation c b.unop) n (u.val n) y) := by
    have h' := map_dvd (localLimitAction c d g (equation c b.unop) u) h
    refine (dvd_of_eq (map_natCast (localLimitAction c d g (equation c b.unop) u) q).symm).trans
      (h'.trans (dvd_of_eq ?_))
    exact (map_sub (localLimitAction c d g (equation c b.unop) u) x _).trans
      (congrArg (localLimitAction c d g (equation c b.unop) u x - ·)
        (localLimitAction_into c d g (equation c b.unop) u n y))
  have hst : (q : LocalLimit c d g (equation c b.unop)) ∣
      localLimitAction c d g (equation c b.unop) s x -
        localLimitAction c d g (equation c b.unop) t x := by
    have h' := dvd_sub (key s) (key t)
    rwa [e, sub_sub_sub_cancel_right] at h'
  refine (ModP.map_mk _ _ x).trans (Eq.trans ?_ (ModP.map_mk _ _ x).symm)
  rw [openAction_eq, openAction_eq]
  exact Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hst)

/-- The action on each element of the reduction modulo `p` is locally constant. -/
theorem openAction_locallyConstant (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : ModP ((limitPresheaf c d g).obj b) q) (s : Γ) :
    ∀ᶠ t in 𝓝 s, ModP.map q (openAction c d g b t) x = ModP.map q (openAction c d g b s) x := by
  obtain ⟨n, hn⟩ := openAction_finite c d g b x
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : DiscreteTopology (Fin d → rootsOfUnity (q ^ n) O) := inferInstance
  have hc : Continuous (fun t : Γ => t.val n) := (continuous_apply n).comp continuous_subtypeVal
  filter_upwards [(hc.tendsto s) ((isOpen_discrete {s.val n}).mem_nhds (Set.mem_singleton _))]
    with t ht using hn t s ht

end Orbit

section Representation

/-- The weak topology on the value of `𝔸_inf` on a principal open. -/
@[expose, instance_reducible] def ainfWeakTopology (b : (BasisOpens 𝓑)ᵒᵖ) :
    TopologicalSpace ((ainfPresheaf c d g).obj b) :=
  tiltWeakTopology q ((limitPresheaf c d g).obj b)

theorem ainfWeak_isTopologicalRing (b : (BasisOpens 𝓑)ᵒᵖ) :
    letI := ainfWeakTopology c d g b
    IsTopologicalRing ((ainfPresheaf c d g).obj b) :=
  tiltWeak_isTopologicalRing q ((limitPresheaf c d g).obj b)

theorem ainfAction_scalar (b : (BasisOpens 𝓑)ᵒᵖ) (t : Γ) (r : W₀) :
    ((ainfAction c d g t).app b).hom (ainfConstants c d g b.unop r) =
      ainfConstants c d g b.unop r :=
  DFunLike.congr_fun (ainfConstants_action c d g t b.unop) r

theorem ainfAction_one_apply (b : (BasisOpens 𝓑)ᵒᵖ) (x : (ainfPresheaf c d g).obj b) :
    ((ainfAction c d g 1).app b).hom x = x :=
  ConcreteCategory.congr_hom (congrArg (fun u => u.app b) (ainfAction_one c d g)) x

theorem ainfAction_mul_apply (b : (BasisOpens 𝓑)ᵒᵖ) (s t : Γ) (x : (ainfPresheaf c d g).obj b) :
    ((ainfAction c d g (s * t)).app b).hom x =
      ((ainfAction c d g s).app b).hom (((ainfAction c d g t).app b).hom x) :=
  ConcreteCategory.congr_hom (congrArg (fun u => u.app b) (ainfAction_mul c d g s t)) x

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii). The Kummer action on the value of
`𝔸_inf` on a principal open is jointly continuous for the weak topology. -/
theorem ainfAction_continuous (b : (BasisOpens 𝓑)ᵒᵖ) :
    letI := ainfWeakTopology c d g b
    Continuous fun z : Γ × (ainfPresheaf c d g).obj b => ((ainfAction c d g z.1).app b).hom z.2 :=
  tiltWeak_continuous_action q (openAction c d g b) (openAction_locallyConstant c d g b)

/-- Restriction to a smaller principal open is continuous for the weak topologies. -/
theorem ainfRestriction_continuous (b : (BasisOpens 𝓑)ᵒᵖ) {V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    letI := ainfWeakTopology c d g b
    letI := ainfWeakTopology c d g V
    Continuous ((ainfPresheaf c d g).map i).hom :=
  tiltWeak_continuous_map q ((limitPresheaf c d g).map i).hom

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii) and Proposition 9.14. The Kummer
representation on the value of `𝔸_inf` on a principal open, with the weak topology. -/
@[expose] def localizedRepresentation (b : (BasisOpens 𝓑)ᵒᵖ) : TopRep.{0} W₀ Γ :=
  letI := ainfWeakTopology c d g b
  letI : IsTopologicalRing ((ainfPresheaf c d g).obj b) := ainfWeak_isTopologicalRing c d g b
  ringRepresentation ((ainfPresheaf c d g).obj b) (ainfConstants c d g b.unop)
    (fun t => ((ainfAction c d g t).app b).hom) (ainfAction_scalar c d g b)
    (ainfAction_one_apply c d g b) (ainfAction_mul_apply c d g b) (ainfAction_continuous c d g b)

theorem localizedRepresentation_apply (b : (BasisOpens 𝓑)ᵒᵖ) (t : Γ)
    (x : (ainfPresheaf c d g).obj b) :
    (localizedRepresentation c d g b).ρ t x = ((ainfAction c d g t).app b).hom x := rfl

theorem localizedRepresentation_continuous (b : (BasisOpens 𝓑)ᵒᵖ) :
    Continuous fun z : Γ × (localizedRepresentation c d g b).V =>
      (localizedRepresentation c d g b).ρ z.1 z.2 :=
  ainfAction_continuous c d g b

/-- Paper: BMS Lemma 7.3(ii). The localized representation is a limit of discrete groups killed by
powers of `p`. -/
def localizedRepresentation_limit (b : (BasisOpens 𝓑)ᵒᵖ) :
    DiscreteLimit q (localizedRepresentation c d g b).V :=
  tiltWeakLimit q ((limitPresheaf c d g).obj b)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized Kummer representations form a presheaf of
topological representations on the principal opens. -/
@[expose] def localizedRepresentations : (BasisOpens 𝓑)ᵒᵖ ⥤ TopRep.{0} W₀ Γ where
  obj b := localizedRepresentation c d g b
  map {b V} i :=
    letI := ainfWeakTopology c d g b
    letI := ainfWeakTopology c d g V
    letI : IsTopologicalRing ((ainfPresheaf c d g).obj b) := ainfWeak_isTopologicalRing c d g b
    letI : IsTopologicalRing ((ainfPresheaf c d g).obj V) := ainfWeak_isTopologicalRing c d g V
    ringRepresentationMap (ainfAction_scalar c d g b) (ainfAction_one_apply c d g b)
      (ainfAction_mul_apply c d g b) (ainfAction_continuous c d g b) (ainfAction_scalar c d g V)
      (ainfAction_one_apply c d g V) (ainfAction_mul_apply c d g V) (ainfAction_continuous c d g V)
      ((ainfPresheaf c d g).map i).hom (ainfRestriction_continuous c d g b i)
      (fun r => DFunLike.congr_fun (ainfConstants_restrict c d g i) r)
      (fun t x => (ConcreteCategory.congr_hom ((ainfAction c d g t).naturality i) x).symm)
  map_id b := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((ainfPresheaf c d g).map_id b) x))
  map_comp i j := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((ainfPresheaf c d g).map_comp i j) x))

end Representation

end Masullo.Foundations.PrismaticSite.LocalizedTower
