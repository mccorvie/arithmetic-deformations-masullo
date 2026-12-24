module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Amplitude_Imports

/-!
# Finite complete Tor-amplitude of the classical fibre under base change

Multiplication by p is injective on each classical fibre. We may therefore
test finite amplitude after also killing p. The resulting module is killed
by the ideal of definition, so complete flatness suffices for derived base
change. This avoids any regularity assumption on q − 1.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Masullo.Foundations.PrismaticSite RingTheory.TorIndependence
open scoped TensorProduct

section Reduction

variable {A : Type} [CommRing A] {p : ℕ} {I K : Ideal A}
local notation "S" => (A ⧸ I)
local notation "L" => (Ideal.span {(p : A)} ⊔ I)

private theorem exact_factor :
    Function.Exact ((p : A) • LinearMap.id : S →ₗ[A] S)
      (Submodule.factor (show I ≤ L from le_sup_right)) := by
  let g := Submodule.factor (show I ≤ L from le_sup_right)
  intro x
  constructor
  · obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    intro h
    have hy : y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨I.mkQ z, ?_⟩
    rw [map_add, Submodule.mkQ_apply I b, (Submodule.Quotient.mk_eq_zero I).mpr hb, add_zero]
    exact (map_smul I.mkQ (p : A) z).symm
  · rintro ⟨y, rfl⟩
    change g ((p : A) • y) = 0
    rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show (p : A) ∈ L from
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), zero_mul]

private theorem amplitude_mod_p (hp : IsLeftRegular (p : S)) (hk : (p : A) ∈ K) :
    finiteCompleteTor A K (ModuleCat.of A S) ↔
      finiteCompleteTor A K (ModuleCat.of A (A ⧸ L)) := by
  let X := ModuleCat.of A S
  let f : S →ₗ[A] S := (p : A) • LinearMap.id
  have hi : Function.Injective f := by
    intro x y h
    apply hp
    change (p : A) • x = (p : A) • y at h
    simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using h
  let C := ModuleCat.shortComplexOfCompEqZero _ _ (exact_factor (p := p) (I := I)).linearMap_comp_eq_zero
  have hC := ModuleCat.shortComplex_shortExact C exact_factor hi (Submodule.factor_surjective (show I ≤ L from le_sup_right))
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k + 1, fun N hN n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (torShortComplexExact₃ C hC N m).isZero_X₂
      ((h N hN _ (by omega : k < m + 1)).eq_of_src _ _)
      ((h N hN _ (by omega : k < m)).eq_of_tgt _ _)
  rintro ⟨k, h⟩
  refine ⟨k, fun N hN n hn => ?_⟩
  apply (torShortComplexExact C hC N n).isZero_X₂ _ ((h N hN n hn).eq_of_tgt _ _)
  change ((Tor (ModuleCat A) n).map ((p : A) • 𝟙 X)).app N = 0
  rw [tor_map_smul_id]
  obtain ⟨e⟩ := tor_symm_canonically_iso A n
  have hz := mem_annihilator_of_moduleCat_iso ((e.app X).app N).symm
    (mem_annihilator_tor_of_mem_annihilator N X n (Module.mem_annihilator.mpr (hN _ hk)))
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Module.mem_annihilator.mp hz x)

end Reduction

section Change

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "G" => ModuleCat.restrictScalars (algebraMap A B)

private def projectTensor (N : ModuleCat.{0} B) :
    baseChangeFunctor A B ⋙ tensorLeft N ⋙ G ≅ tensorLeft ((G).obj N) := by
  letI : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  let e (M : ModuleCat.{0} A) := TensorProduct.AlgebraTensorModule.cancelBaseChange A B B N M
  let g (M : ModuleCat.{0} A) :
      (G).obj ((tensorLeft N).obj ((baseChangeFunctor A B).obj M)) ≃ₗ[A]
        (tensorLeft ((G).obj N)).obj M :=
    { toFun := e M
      invFun := (e M).symm
      left_inv := (e M).symm_apply_apply
      right_inv := (e M).apply_symm_apply
      map_add' := map_add _
      map_smul' := fun r x =>
        ((e M).map_smul (algebraMap A B r) x).trans (algebraMap_smul B r _) }
  refine NatIso.ofComponents (fun M => (g M).toModuleIso) ?_
  intro M M' f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ z : N ⊗[B] (B ⊗[A] M),
    (e M') ((f.hom.baseChange B).lTensor N z) = f.hom.lTensor N (e M z)
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x t =>
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
    | tmul b m => simp [e]

private theorem tor_change (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (ht : ∀ n, 0 < n → IsZero (((Tor (ModuleCat A) n).obj (ModuleCat.of A B)).obj M))
    (n : ℕ) (h : IsZero (((Tor (ModuleCat A) n).obj ((G).obj N)).obj M)) :
    IsZero (((Tor (ModuleCat B) n).obj N).obj ((baseChangeFunctor A B).obj M)) := by
  let P := projectiveResolution M
  let Q := baseChangeProjectiveResolution P ht
  let C := ((tensorLeft N).mapHomologicalComplex _).obj Q.complex
  have hi : IsZero ((G).obj (C.homology n)) :=
    h.of_iso ((ShortComplex.mapHomologyIso (C.sc n) G).symm ≪≫
      HomologicalComplex.homologyMapIso
        ((NatIso.mapHomologicalComplex (projectTensor (A := A) N) (ComplexShape.down ℕ)).app
          P.complex) n ≪≫ (P.isoLeftDerivedObj (tensorLeft ((G).obj N)) n).symm)
  have hc : IsZero (C.homology n) := by
    rw [ModuleCat.isZero_iff_subsingleton] at hi ⊢
    exact hi
  exact hc.of_iso (Q.isoLeftDerivedObj (tensorLeft N) n)

private theorem amplitude_change {K L : Ideal A} (hle : K ≤ L)
    (hf : IsCompletelyFlatModule A K (ModuleCat.of A B))
    (ht : finiteCompleteTor A K (ModuleCat.of A (A ⧸ L))) :
    finiteCompleteTor B (K.map (algebraMap A B))
      (ModuleCat.of B (B ⧸ L.map (algebraMap A B))) := by
  obtain ⟨k,h⟩ := ht
  refine ⟨k, fun N hN n hn => ?_⟩
  obtain ⟨e⟩ := tor_symm_canonically_iso B n
  obtain ⟨e'⟩ := tor_symm_canonically_iso A n
  let M := ModuleCat.of A (A ⧸ L)
  let i := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B L).toLinearEquiv.toModuleIso
  apply IsZero.of_iso _ (((e.app _).app N) ≪≫ ((Tor (ModuleCat B) n).obj N).mapIso i)
  apply tor_change M N
  · refine tor_vanish_of_completelyFlat_of_pow_annihilates _ M 1 le_rfl hf ?_
    rw [pow_one]
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun x hx y _ => ?_)
    change x • (y : A ⧸ L) = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx), zero_mul]
  · exact (h ((G).obj N) (fun x hx y => hN _ (Ideal.mem_map_of_mem _ hx) y) n hn).of_iso
      ((e'.app M).app _).symm

/-- Paper: BS Lemma 16.5(5), pp. 107–108. Transport the finite complete
Tor-amplitude condition through completely flat base change. -/
public theorem finiteTor_of_flat {K : Ideal A} (t : A) (p : ℕ)
    (hk : (p : A) ∈ K) (hle : K ≤ Ideal.span {(p : A)} ⊔ Ideal.span {t})
    (hp : IsLeftRegular (p : A ⧸ Ideal.span {t}))
    (hp' : IsLeftRegular (p : B ⧸ Ideal.span {algebraMap A B t}))
    (hf : IsCompletelyFlatModule A K (ModuleCat.of A B))
    (ht : finiteCompleteTor A K (ModuleCat.of A (A ⧸ Ideal.span {t}))) :
    finiteCompleteTor B (K.map (algebraMap A B))
      (ModuleCat.of B (B ⧸ Ideal.span {algebraMap A B t})) := by
  have hk' : (p : B) ∈ K.map (algebraMap A B) := by
    rw [← map_natCast (algebraMap A B)]
    exact Ideal.mem_map_of_mem _ hk
  apply (amplitude_mod_p hp' hk').mpr
  have H := amplitude_change hle hf ((amplitude_mod_p hp hk).mp ht)
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, map_natCast] at H
  exact H

end Change

end Masullo.ADII.Scholze.PComplete.ChEnvelope
