module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Pointed
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Envelope
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Imports

/-!
# Complete flatness of the pointed toric envelope

The classical fibre alone does not compute derived specialization for a
general q-PD pair. Instead construct a completely flat comparison test with
the same rank-one coordinates. The evaluation and envelope universal
properties exhibit the given test as a retract over the base. This kills
higher Tor modulo (p,h). In degree zero use the divided monomial basis
from the classical specialization, then pass to the cofinal joint ideal.
-/

noncomputable section

namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory CategoryTheory.Limits TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open scoped TensorProduct

section Retract

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E] [Algebra A D] [Algebra A E]

private theorem tor_retract {K L : Ideal A} (hle : K ≤ L)
    (i : E →+* D) (r : D →+* E)
    (hi : i.comp (algebraMap A E) = algebraMap A D)
    (hr : r.comp (algebraMap A D) = algebraMap A E)
    (h : r.comp i = RingHom.id E)
    (hf : IsCompletelyFlatModule A K (ModuleCat.of A D)) :
    ∀ n : ℕ, 0 < n →
      IsZero (((Tor (ModuleCat A) n).obj (ModuleCat.of A E)).obj (ModuleCat.of A (A ⧸ L))) := by
  let s : E →ₐ[A] D := { i with commutes' := RingHom.congr_fun hi }
  let t : D →ₐ[A] E := { r with commutes' := RingHom.congr_fun hr }
  have he : t.toLinearMap.comp s.toLinearMap = LinearMap.id := LinearMap.ext (RingHom.congr_fun h)
  intro n hn
  let F := (Tor (ModuleCat A) n).flip.obj (ModuleCat.of A (A ⧸ L))
  let u : ModuleCat.of A E ⟶ ModuleCat.of A D := ModuleCat.ofHom s.toLinearMap
  let v : ModuleCat.of A D ⟶ ModuleCat.of A E := ModuleCat.ofHom t.toLinearMap
  have huv : u ≫ v = 𝟙 _ := ModuleCat.hom_ext he
  have hz : IsZero (F.obj (ModuleCat.of A D)) := ChRetraction.tor_reduction hle hf n hn
  change IsZero (F.obj (ModuleCat.of A E))
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← huv, F.map_comp, hz.eq_of_tgt (F.map u) 0, zero_comp]

end Retract

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

section Pointed

open Ch ChToric ChRetraction
local instance instPrimeToricFlat (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {T : Test p R} {F : ZFrame d R}
local notation "Dp" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "qT(" T ")" => qElt p B(T)
local notation "X(" W "," i ")" => Pointed.series W (MvPowerSeries.X i)
local notation "x(" W "," i ")" =>
  X(W,i) + ρ(Pointed.base W) (DifferencePresentation.coord (Pointed.presentation W) i)
local notation "L(" T ")" => Ideal.span {(p.val : B(T)), hElt p B(T)}

private theorem rank_one (W : Pointed T F) (i : Fin d) :
    W.U.pair.delta.delta (x(W,i)) = 0 := by
  rw [← W.series_C, ← map_add, ← W.series_delta, W.toric, map_zero]

private theorem base_retract (W : Pointed T F) {V : Test p R} (v : T ⟶ V) (w : V ⟶ W.U)
    (hw : v ≫ w = W.base) (y : Fin d → B(V))
    (ht : ∀ i, V.pair.delta.delta (y i) = 0)
    (hm : ∀ i, y i - ρ(v) (W.presentation.coord i) ∈ V.pair.ideal)
    (hy : ∀ i, ρ(w) (y i) = x(W,i)) :
    ∃ u : W.U ⟶ V, W.base ≫ u = v ∧ u ≫ w = 𝟙 W.U := by
  let z i := y i - ρ(v) (W.presentation.coord i)
  obtain ⟨k,⟨kd,kc,kx⟩,_⟩ := W.evaluate V v z hm (fun i => by
    dsimp only [z]; rw [sub_add_cancel]; exact ht i)
  obtain ⟨u,⟨hu,hk⟩,_⟩ := W.universal V v k kd kc (fun i => by rw [kx]; exact hm i)
  have h : W.base ≫ (u ≫ w) = W.base := by rw [← Category.assoc, hu, hw]
  refine ⟨u,hu,?_⟩
  refine (W.universal W.U W.base W.series W.series_delta W.series_C W.series_X).unique
    ⟨h,?_⟩ ⟨Category.comp_id _, rfl⟩
  refine (W.evaluate W.U W.base (fun i => X(W,i)) W.series_X (rank_one W)).unique
    ?_ ⟨W.series_delta,W.series_C,fun _ => rfl⟩
  refine ⟨fun a => ?_, fun a => ?_, fun i => ?_⟩
  · rw [RingHom.comp_apply, W.series_delta]
    exact (u ≫ w).hom.map_delta _
  · rw [RingHom.comp_apply, W.series_C]
    exact RingHom.congr_fun (show ρ(u ≫ w).comp ρ(W.base) = ρ(W.base) from
      congrArg (fun j : T ⟶ W.U => ρ(j)) h) _
  · have hw' : ρ(w).comp ρ(v) = ρ(W.base) := congrArg (fun j : T ⟶ W.U => ρ(j)) hw
    change ρ(w) (ρ(u) (X(W,i))) = _
    rw [← RingHom.comp_apply ρ(u) W.series, hk, kx]
    dsimp only [z]
    rw [map_sub, hy, ← RingHom.comp_apply ρ(w) ρ(v), hw', add_sub_cancel_right]

/-- Paper: Complete I.3.5.7.3, p. 113. The derived fibre at (p,h)
is discrete, even when multiplication by h on the test is not injective. -/
public theorem Pointed.tor_special (W : Pointed T F) :
    letI := ρ(W.base).toAlgebra
    ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat B(T)) n).obj (ModuleCat.of B(T) B(W.U))).obj
      (ModuleCat.of B(T) (B(T) ⧸ L(T)))) := by
  let := T.pair.delta
  let := W.U.pair.delta
  let b : B(T) →+* B(W.U) := ρ(W.base)
  have he : IsQPD (prismOfTest W.U) (ρ(W.base) (qT(T))) W.U.pair.ideal := by
    rw [show ρ(W.base) (qT(T)) = qT(W.U) from W.base.hom.map.hom.commutes _]
    exact test_pair W.U
  have hc := ChRetraction.joint_cofinal T
  rw [h_eq] at hc
  have hcomp : IsAdicComplete ((ChRetraction.joint T).map ρ(W.base)) B(W.U) := by
    rw [ChRetraction.joint_map]
    exact ChRetraction.joint_complete _
  obtain ⟨Z,L,f,g,y,hq,fd,fi,gd,gi,gc,gy,yd,ym,hf⟩ :=
    @flat_comparison p.val _ d (prismOfTest T) (prismOfTest W.U) (qT(T)) T.pair.ideal
      W.U.pair.ideal b (test_pair T) he
      ⟨W.base.hom.map_delta⟩ W.base.hom.map_ideal
      W.presentation.coord (fun i => x(W,i)) (rank_one W)
      (fun i => by
        change X(W,i) + b (W.presentation.coord i) - b (W.presentation.coord i) ∈ W.U.pair.ideal
        rw [add_sub_cancel_right]; exact W.series_X i) hc.1 hc.2 hcomp
  let j : B(T) →+* Z.obj.carrier := f
  let s := Ideal.quotientMap (I := T.pair.ideal) L j fi
  let V := induced T Z L j fd.map_delta fi s (fun _ => rfl) hq
  let a : B(T) →ₐ[Dp] B(V) := { j with commutes' := fun _ => rfl }
  let v : T ⟶ V :=
    ⟨⟨CommAlgCat.ofHom (X := B(T)) (Y := B(V)) a,fd.map_delta,fi,fun _ _ h => congrArg s h⟩,
      fun _ _ h => congrArg s h⟩
  let w := arrowOver (T := (⟨T,W.point⟩ : ChTest p R)) v W.base g gd.map_delta gi gc
  obtain ⟨u,hu,hw⟩ := base_retract W v w (arrow_inj gc) y yd ym gy
  let := ρ(W.base).toAlgebra
  let := ρ(v).toAlgebra
  exact tor_retract (joint_cofinal T).1 ρ(u) ρ(w)
    (congrArg (fun j : T ⟶ V => ρ(j)) hu) gc
    (congrArg (fun j : W.U ⟶ W.U => ρ(j)) hw) hf

/-- Paper: BS Lemma 16.5(2), p. 107. Derived reduction at (p,h)
is concentrated in degree zero and free there. -/
public theorem Pointed.completelyFlat_special (W : Pointed T F) :
    letI := ρ(W.base).toAlgebra
    IsCompletelyFlatModule B(T) L(T) (ModuleCat.of B(T) B(W.U)) := by
  let := ρ(W.base).toAlgebra
  have : Module.Free (B(T) ⧸ L(T)) ((B(T) ⧸ L(T)) ⊗[B(T)] B(W.U)) := W.special_free
  exact ⟨W.tor_special, inferInstanceAs (Module.Flat (B(T) ⧸ L(T))
    ((B(T) ⧸ L(T)) ⊗[B(T)] B(W.U)))⟩

end Pointed

/-- Paper: Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. The pointed
toric q-PD envelope is completely flat over the base at (p, [p]q),
as in Bhatt–Scholze, Lemma 16.10(1)–(2), p. 110. -/
public theorem bs_16_10_toric_completelyFlat_proved
    {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
    {T : Test p R} {F : ZFrame d R} (W : Pointed T F) :
    letI := ρ(W.base).toAlgebra
    IsCompletelyFlatModule B(T) (ChRetraction.joint T)
      (ModuleCat.of B(T) B(W.U)) := by
  let := ρ(W.base).toAlgebra
  exact completelyFlat_of_pow_le (ChRetraction.joint_cofinal T).2 W.completelyFlat_special

end Masullo.ADII.Scholze.PComplete.ChEnvelope
