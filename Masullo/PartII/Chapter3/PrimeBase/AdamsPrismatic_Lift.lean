module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Delta
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# The universal marked δ-map

Paper: Complete Theorem II.3.6.4.1, p. 197. Extend the map from the formal factor using derived completeness alone.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G) (p : Nat.Primes)

local notation "F" => Q.fractions N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HF" => Ideal.map (ground Q N) H
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HF F

local instance instFactPrimeAdamsPrismaticLift (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

private theorem extend_factor
    (δD : DeltaRing p.val D) (i : Pp →+* D)
    (e : AdicCompletion ((HP).map (algebraMap P (Q.formalFactor N p))) (Q.formalFactor N p) ≃+* D)
    (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : TauCeti.Prism p.val T)
    (f : Pp →+* T)
    (hZ : Z.ideal = Ideal.span {f (algebraMap P Pp (algebraMap A P (N.d p.val)))}) :
    letI := Q.factorDelta N p
    let C := Q.formalFactor N p
    let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
    DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) →
    ∀ b : C →+* T, DeltaRing.IsDeltaMap p.val b → b.comp (algebraMap P C) = f.comp (algebraMap P Pp) →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ g.comp i = f ∧ g.comp k = b := by
  let := Q.factorDelta N p
  let C := Q.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  let k := e.toRingHom.comp (algebraMap C (AdicCompletion HC C))
  change DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) → _
  intro hk hki b hb hb₀
  let c := (f.comp (algebraMap P Pp)).comp (algebraMap A P)
  have hZ' : (Ideal.span {(p.val : A)} ⊔ G.J p.val).map c = Ideal.span {(p.val : T)} ⊔ Z.ideal := by
    rw [Ideal.map_sup, ← N.generates p.val p.property.one_lt, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, map_natCast, hZ]
    rfl
  have hT : TauCeti.IsDerivedComplete ((H).map c) T := by
    apply (derived_radical Z.isDerivedComplete).of_le
    rw [← hZ']
    exact (Ideal.map_mono (show H ≤ (Ideal.span {(p.val : A)} ⊔ G.J p.val).radical by
      rw [← (show (H).radical = (Ideal.span {(p.val : A)} ⊔ G.J p.val).radical from G.toPrimeDivisorData.radical_eq p)]; exact Ideal.le_radical)).trans (Ideal.map_radical_le ..)
  have hc : c = (b.comp (algebraMap P C)).comp (algebraMap A P) := congrArg (·.comp (algebraMap A P)) hb₀.symm
  let v := fromFactor Q N p
  obtain ⟨a,ha⟩ := Q.factor_lift_fractions N p b c hc hT.le_jacobson
  have hva : c = a.comp ((algebraMap P F).comp (algebraMap A P)) := by
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun hc x).trans ((RingHom.congr_fun ha (algebraMap P C (algebraMap A P x))).symm.trans
      (congrArg a (v.commutes _)))
  obtain ⟨g₀,hg₀⟩ := joint_lift Q N p a c hva hT
  obtain ⟨e₀,he₀⟩ := factorCompletion_equiv Q N p
  let g := (g₀.comp e₀.toRingEquiv.toRingHom).comp e.symm.toRingHom
  have hgk : g.comp k = b := by
    apply RingHom.ext
    intro x
    change g₀ (e₀ (e.symm (e (AdicCompletion.of HC C x)))) = b x
    rw [e.symm_apply_apply, he₀]
    exact (RingHom.congr_fun hg₀ (v x)).trans (RingHom.congr_fun ha x)
  have hJ : HC.map b = (H).map c := by
    dsimp only [HC]
    rw [Ideal.map_map, hb₀, Ideal.map_map]
  have hfg : (HP).FG := Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _
  have hp : (p.val : C) ∈ HC := by
    have hP : (p.val : P) ∈ HP := by
      simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap A P)
        (show (p.val : A) ∈ H from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap P C) hP
  have hh : (g.comp e.toRingHom).comp (algebraMap C _) = b := hgk
  have hg := derived_delta_dense (hfg.map _) hp e g hk (hh.symm ▸ hb) (hh.symm ▸ hJ.symm ▸ hT)
  have hgP : (g.comp i).comp (algebraMap P Pp) = f.comp (algebraMap P Pp) := by
    rw [RingHom.comp_assoc, ← hki, ← RingHom.comp_assoc, hgk, hb₀]
  have hP : (HP).map (f.comp (algebraMap P Pp)) = (H).map c := Ideal.map_map _ _
  refine ⟨g, ⟨hg, derived_completion_ext hfg _ _ hgP (hP.symm ▸ hT), hgk⟩, ?_⟩
  rintro l ⟨_,_,hl⟩
  have eq := derived_completion_ext (hfg.map (algebraMap P C)) (l.comp e.toRingHom) (g.comp e.toRingHom)
    (hl.trans hgk.symm) (hh.symm ▸ hJ.symm ▸ hT)
  exact RingHom.ext fun x => by
    obtain ⟨y,rfl⟩ := e.surjective x
    exact RingHom.congr_fun eq y

/-- The universal δ-map to each prism in which the whole marked ideal vanishes modulo the prism ideal. -/
theorem lift_marked_delta_map
    (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (i : Pp →+* D)
    (hP : ∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta Q.lambda p x))
    (e : AdicCompletion ((HP).map (algebraMap P (Q.formalFactor N p))) (Q.formalFactor N p) ≃+* D)
    (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : TauCeti.Prism p.val T)
    (f : Pp →+* T) (hf : DeltaRing.IsDeltaMap p.val f)
    (hm : ((Ideal.span {algebraMap A P (N.d p.val)} ⊔ Q.K.map (Q.phi p)).map
      (algebraMap P Pp)).map f ≤ Z.ideal) :
    letI := Q.factorDelta N p
    let C := Q.formalFactor N p
    let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
    DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ g.comp i = f := by
  let := Q.factorDelta N p
  let C := Q.formalFactor N p
  let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
  change DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) → _
  intro hk hki
  let f₀ := f.comp (algebraMap P Pp)
  have hf₀ (x : P) : f₀ (canonicalDelta Q.lambda p x) = DeltaRing.delta p.val (f₀ x) :=
    (congrArg f (hP x).symm).trans (hf.map_delta _)
  let M := Ideal.span {algebraMap A P (N.d p.val)} ⊔ Q.K.map (Q.phi p)
  have hm₀ : M.map f₀ ≤ Z.ideal := (Ideal.map_map (algebraMap P Pp) f (I := M)) ▸ hm
  have hZ := marked_target_orientation Q N p Z f₀ hf₀ hm₀
  let o : Z.Orientation := ⟨_, hZ⟩
  have hy (j : Fin Q.equations.length) : f₀ (algebraMap A P (N.d p.val)) ∣ f₀ (Q.phi p (Q.equations.get j)) := by
    have hx : Q.equations.get j ∈ Q.K := by
      rw [Q.K_def, Q.kernel]; exact Ideal.mem_sup_right (Ideal.subset_span (List.get_mem _ _))
    apply Ideal.mem_span_singleton.mp
    rw [← hZ]
    have he := hm₀ (Ideal.mem_map_of_mem f₀ (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem (Q.phi p) hx)))
    exact he
  obtain ⟨b, ⟨hb, hb₀⟩, hbuni⟩ := Q.factor_maps_of_divisions N p f₀ hf₀ o.isRegular.left hy
  obtain ⟨g, ⟨hg, hgi, hgk⟩, huni⟩ := extend_factor Q N p δD i e T Z f hZ hk hki b hb hb₀
  refine ⟨g, ⟨hg, hgi⟩, fun g' ⟨hg', hgi'⟩ => huni g' ⟨hg', hgi', hbuni _ ⟨hg'.comp hk, ?_⟩⟩⟩
  rw [RingHom.comp_assoc, hki, ← RingHom.comp_assoc, hgi']


end Masullo.ADIV.AllOrders.AdamsCompletion
