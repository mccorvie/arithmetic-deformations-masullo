module

public import Masullo.PartI.Chapter3.PrimeComparison.CompletedPrimeComplex
public import Masullo.AppendixA.Primewise.LastAlgebraComparison

/-! # Identification of `primeJackson` with direct `(p, h)`-adic completion

Complete Corollary I.3.3.2.1, p. 90.

Assembles `ADII.Scholze.primeJackson_term` into a natural `S`-linear isomorphism of cochain
complexes between the direct degreewise `(p, h)`-adic completion
`(ADI.Primewise.phCompletion p).mapHomologicalComplex (.up ℕ)` applied to `E.L` and the iterated
completion `ADII.Scholze.primeJackson p E` after scalar restriction to `S`.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze

open CategoryTheory Limits

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S

section PrimeJacksonBridgeHelpers

private theorem adicCompletion_separated_mod {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (hI : I.FG) :
    ∀ x : AdicCompletion I M, (∀ n : ℕ, x ∈ (I ^ n • (⊤ : Submodule R (AdicCompletion I M)))) →
      x = 0 := by
  intro x hx
  apply AdicCompletion.ext
  intro n
  have hmem := hx n
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI] at hmem
  exact hmem

private theorem adicCompletion_linearMap_ext {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (I : Ideal R) (hI : I.FG)
    (hsep : ∀ y : N, (∀ n : ℕ, y ∈ (I ^ n • (⊤ : Submodule R N))) → y = 0)
    (f g : AdicCompletion I M →ₗ[R] N)
    (hfg : ∀ x : M, f (AdicCompletion.of I M x) = g (AdicCompletion.of I M x)) :
    f = g := by
  apply LinearMap.ext
  intro z
  apply sub_eq_zero.mp
  apply hsep
  intro n
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M n z)
  have hker : z - AdicCompletion.of I M x ∈ I ^ n • (⊤ : Submodule R (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, ← hx]
    exact sub_self _
  have hdiff : f z - g z =
      f (z - AdicCompletion.of I M x) - g (z - AdicCompletion.of I M x) := by
    rw [map_sub, map_sub, hfg x]
    abel
  rw [hdiff]
  have hf : f (z - AdicCompletion.of I M x) ∈ I ^ n • (⊤ : Submodule R N) := by
    have h1 : f (z - AdicCompletion.of I M x) ∈
        (I ^ n • (⊤ : Submodule R (AdicCompletion I M))).map f :=
      Submodule.mem_map_of_mem hker
    rw [Submodule.map_smul''] at h1
    exact Submodule.smul_mono le_rfl le_top h1
  have hg : g (z - AdicCompletion.of I M x) ∈ I ^ n • (⊤ : Submodule R N) := by
    have h1 : g (z - AdicCompletion.of I M x) ∈
        (I ^ n • (⊤ : Submodule R (AdicCompletion I M))).map g :=
      Submodule.mem_map_of_mem hker
    rw [Submodule.map_smul''] at h1
    exact Submodule.smul_mono le_rfl le_top h1
  exact (I ^ n • (⊤ : Submodule R N)).sub_mem hf hg

end PrimeJacksonBridgeHelpers

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. For every étale framing `E`, the unique termwise
identifications of `primeJackson_term` assemble into an `S`-linear isomorphism of cochain complexes
between the direct degreewise `(p, h)`-adic completion of `E.L` and `primeJackson p E`, compatible
with the canonical completion maps from `E.L`. -/
theorem primeJackson_iso_phCompletion (p : Nat.Primes) {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (E : EtaleFrame d R) :
    let Ap := AdicCompletion (ADI.Primewise.phIdeal p S) S
    let direct := ((ModuleCat.restrictScalars (algebraMap S Ap)).mapHomologicalComplex (.up ℕ)).obj
      (((ADI.Primewise.phCompletion p).mapHomologicalComplex (.up ℕ)).obj E.L)
    let iter := ((ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex (.up ℕ)).obj
      (primeJackson p E)
    ∃ e : direct ≅ iter,
      ∀ (n : ℕ) (x : E.L.X n),
        (e.hom.f n) (AdicCompletion.of (Ideal.span {(p.val : S), h}) (E.L.X n) x) =
          AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)})
            (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X n)
            (AdicCompletion.of Ih (E.L.X n) x) := by
  intro Ap direct iter
  let I : Ideal S := ADI.Primewise.phIdeal p S
  have hI_fg : I.FG := Submodule.fg_span (Set.toFinite _)
  let i (n : ℕ) := (primeJackson_term p E n).exists.choose
  have hi_lin (n : ℕ) := ((primeJackson_term p E n).exists.choose_spec).1
  have hi_of (n : ℕ) := ((primeJackson_term p E n).exists.choose_spec).2
  let eDir (n : ℕ) : direct.X n ≃ₗ[S] AdicCompletion I (E.L.X n) :=
    { toAddEquiv := AddEquiv.refl (AdicCompletion I (E.L.X n))
      map_smul' := fun s (z : AdicCompletion I (E.L.X n)) => algebraMap_smul Ap s z }
  let eRaw (n : ℕ) : AdicCompletion I (E.L.X n) ≃ₗ[S] iter.X n :=
    { toAddEquiv := i n
      map_smul' := fun s z => hi_lin n s z }
  let eLin (n : ℕ) : direct.X n ≃ₗ[S] iter.X n := (eDir n).trans (eRaw n)
  let eIso (n : ℕ) : direct.X n ≅ iter.X n := LinearEquiv.toModuleIso (eLin n)
  have hcomm (n : ℕ) :
      (eIso n).hom ≫ iter.d n (n + 1) =
        direct.d n (n + 1) ≫ (eIso (n + 1)).hom := by
    apply ModuleCat.hom_ext
    have hsep : ∀ y : iter.X (n + 1),
        (∀ k : ℕ, y ∈ (I ^ k • (⊤ : Submodule S (iter.X (n + 1))))) → y = 0 := by
      intro y hy
      have hpre : ∀ k : ℕ, (eRaw (n + 1)).symm y ∈
          (I ^ k • (⊤ : Submodule S (AdicCompletion I (E.L.X (n + 1))))) := by
        intro k
        have h1 : (eRaw (n + 1)).symm y ∈
            (I ^ k • (⊤ : Submodule S (iter.X (n + 1)))).map (eRaw (n + 1)).symm.toLinearMap :=
          Submodule.mem_map_of_mem (hy k)
        rw [Submodule.map_smul''] at h1
        exact Submodule.smul_mono le_rfl le_top h1
      have h0 : (eRaw (n + 1)).symm y = 0 := adicCompletion_separated_mod I hI_fg _ hpre
      exact (eRaw (n + 1)).symm.injective (h0.trans (map_zero _).symm)
    let fL : direct.X n ⟶ iter.X (n + 1) := (eIso n).hom ≫ iter.d n (n + 1)
    let fR : direct.X n ⟶ iter.X (n + 1) := direct.d n (n + 1) ≫ (eIso (n + 1)).hom
    let lhs : AdicCompletion I (E.L.X n) →ₗ[S] iter.X (n + 1) :=
      fL.hom.comp (eDir n).symm.toLinearMap
    let rhs : AdicCompletion I (E.L.X n) →ₗ[S] iter.X (n + 1) :=
      fR.hom.comp (eDir n).symm.toLinearMap
    have hlr : lhs = rhs := adicCompletion_linearMap_ext I hI_fg hsep lhs rhs fun x => by
      have hdir : (direct.d n (n + 1)) (AdicCompletion.of I (E.L.X n) x) =
          AdicCompletion.of I (E.L.X (n + 1)) (E.L.d n (n + 1) x) :=
        AdicCompletion.map_of I (E.L.d n (n + 1)).hom x
      have hiter1 : (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).d n (n + 1))
          (AdicCompletion.of Ih (E.L.X n) x) =
          AdicCompletion.of Ih (E.L.X (n + 1)) (E.L.d n (n + 1) x) :=
        AdicCompletion.map_of Ih (E.L.d n (n + 1)).hom x
      have hiter2 : (iter.d n (n + 1))
          (AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)})
            (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X n)
            (AdicCompletion.of Ih (E.L.X n) x)) =
          AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)})
            (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X (n + 1))
            (AdicCompletion.of Ih (E.L.X (n + 1)) (E.L.d n (n + 1) x)) :=
        (AdicCompletion.map_of (Ideal.span {((p : ℕ) : Sh)})
          (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).d n (n + 1)).hom
          (AdicCompletion.of Ih (E.L.X n) x)).trans (congrArg _ hiter1)
      have hl : lhs (AdicCompletion.of I (E.L.X n) x) =
          AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)})
            (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X (n + 1))
            (AdicCompletion.of Ih (E.L.X (n + 1)) (E.L.d n (n + 1) x)) :=
        (congrArg (iter.d n (n + 1)) (hi_of n x)).trans hiter2
      have hr : rhs (AdicCompletion.of I (E.L.X n) x) =
          AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)})
            (((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj E.L).X (n + 1))
            (AdicCompletion.of Ih (E.L.X (n + 1)) (E.L.d n (n + 1) x)) :=
        (congrArg (i (n + 1)) hdir).trans (hi_of (n + 1) (E.L.d n (n + 1) x))
      exact hl.trans hr.symm
    apply LinearMap.ext
    intro z
    exact LinearMap.congr_fun hlr (eDir n z)
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n => eIso n)
    (fun m n hmn => by
      have h : m + 1 = n := hmn
      subst h
      exact hcomm m), fun n x => hi_of n x⟩

end Masullo.ADII.Scholze

end
end
