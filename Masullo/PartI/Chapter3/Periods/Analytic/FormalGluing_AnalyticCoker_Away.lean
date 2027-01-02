module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Kernel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rational
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Sections

/-!
# Idempotents of a localized sheaf of rings

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `F` be a sheaf of rings on a
site with a global section `s`, and let `F[1/s]` be the sheafification of `U ↦ F(U)[1/s]`.

* `away_idempotents`: the idempotents of `F[1/s]` are locally `0` or `1` if this holds without
  denominators for the solutions of `r ^ 2 = s ^ N r` in `F`.
* `away_nontrivial`: `F[1/s]` is nonzero on objects which are not covered by the empty sieve if no
  power of `s` is zero on such objects.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits Opposite AnalyticASRoot
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech (ring_separated)

section Cover
variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}

/-- A property of morphisms to `U` which is stable under composition and holds after two successive
coverings holds on a covering. -/
theorem covering_trans {U : E} {P : ∀ ⦃V : E⦄, (V ⟶ U) → Prop}
    (hP : ∀ ⦃V W : E⦄ (g : V ⟶ U) (h : W ⟶ V), P g → P (h ≫ g)) {R : Sieve U} (hR : R ∈ J U)
    (H : ∀ ⦃V : E⦄ (g : V ⟶ U), R g → ∃ R' ∈ J V, ∀ ⦃W : E⦄ (h : W ⟶ V), R' h → P (h ≫ g)) :
    ∃ R' ∈ J U, ∀ ⦃V : E⦄ (g : V ⟶ U), R' g → P g := by
  let Q : Sieve U := { arrows := fun V g ↦ P g, downward_closed := fun {V W g} hg h ↦ hP g h hg }
  refine ⟨Q, J.transitive hR Q fun V g hg ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨R', hR', h⟩ := H g hg
  exact J.superset_covering (fun W k hk ↦ h k hk) hR'

end Cover

section Away
variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E} [HasSheafify J CommRingCat.{1}]
  (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

private theorem nat {P Q : Eᵒᵖ ⥤ CommRingCat.{1}} (α : P ⟶ Q) {X Y : Eᵒᵖ} (f : X ⟶ Y) (x : P.obj X) :
    (Q.map f).hom ((α.app X).hom x) = (α.app Y).hom ((P.map f).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (α.naturality f).symm) x

private theorem map_comp_apply (P : Eᵒᵖ ⥤ CommRingCat.{1}) {U V W : E} (g : V ⟶ U) (h : W ⟶ V)
    (x : P.obj (op U)) :
    (P.map (h ≫ g).op).hom x = (P.map h.op).hom ((P.map g.op).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (P.map_comp g.op h.op)) x

private theorem clear_idempotent {A : Type*} [CommRing A] (t : A) (e : Localization.Away t)
    (he : e * e = e) : ∃ (N : ℕ) (r : A), r ^ 2 = t ^ N * r ∧
      e * algebraMap A (Localization.Away t) t ^ N = algebraMap A (Localization.Away t) r := by
  obtain ⟨M, r, hr⟩ := IsLocalization.Away.surj t e
  have h : algebraMap A (Localization.Away t) (r ^ 2) =
      algebraMap A (Localization.Away t) (t ^ M * r) := by
    rw [map_pow, map_mul, map_pow, ← hr]
    linear_combination (algebraMap A (Localization.Away t) t ^ (2 * M)) * he
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers t) h
  change t ^ k * r ^ 2 = t ^ k * (t ^ M * r) at hk
  refine ⟨M + k, t ^ k * r, ?_, ?_⟩
  · linear_combination t ^ k * hk
  · rw [map_mul, map_pow, ← hr]
    ring

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Idempotents of `F[1/s]` are
locally trivial if this holds without denominators in `F`. -/
theorem away_idempotents [J.WEqualsLocallyBijective CommRingCat.{1}]
    (H : ∀ (U : E) (r : F.obj.obj (op U)) (N : ℕ), r ^ 2 = s.val (op U) ^ N * r →
      ∃ R ∈ J U, ∀ ⦃V : E⦄ (g : V ⟶ U), R g →
        s.val (op V) ^ N * (F.obj.map g.op).hom r = 0 ∨
          s.val (op V) ^ N * (s.val (op V) ^ N - (F.obj.map g.op).hom r) = 0) :
    LocallyTrivialIdempotents (awaySheaf F s) := by
  intro U e he
  let P := awayPresheaf F.obj s
  let u : P ⟶ (awaySheaf F s).obj := awayToSheaf F s
  have : Presheaf.IsLocallySurjective J u := Presheaf.isLocallySurjective_toSheafify' J P
  have : Presheaf.IsLocallyInjective J u := Presheaf.isLocallyInjective_toSheafify' J P
  have stable ⦃V W : E⦄ (g : V ⟶ U) (h : W ⟶ V)
      (hg : ((awaySheaf F s).obj.map g.op).hom e = 0 ∨ ((awaySheaf F s).obj.map g.op).hom e = 1) :
      ((awaySheaf F s).obj.map (h ≫ g).op).hom e = 0 ∨
        ((awaySheaf F s).obj.map (h ≫ g).op).hom e = 1 := by
    rw [map_comp_apply]
    exact hg.imp (fun h' ↦ by rw [h', map_zero]) (fun h' ↦ by rw [h', map_one])
  refine covering_trans stable (Presheaf.imageSieve_mem J u e) ?_
  rintro V g ⟨e₀, he₀⟩
  change (u.app (op V)).hom e₀ = ((awaySheaf F s).obj.map g.op).hom e at he₀
  have h₀ : (u.app (op V)).hom (e₀ * e₀) = (u.app (op V)).hom e₀ := by
    rw [map_mul, he₀, ← map_mul, he]
  refine covering_trans (fun W X k l ↦ by rw [Category.assoc]; exact stable _ l)
    (Presheaf.equalizerSieve_mem J u _ _ h₀) ?_
  intro W k hk
  change (P.map k.op).hom (e₀ * e₀) = (P.map k.op).hom e₀ at hk
  rw [map_mul] at hk
  have h₁ : ((awaySheaf F s).obj.map (k ≫ g).op).hom e = (u.app (op W)).hom ((P.map k.op).hom e₀) := by
    rw [map_comp_apply, ← he₀, nat u]
  generalize (P.map k.op).hom e₀ = e₁ at hk h₁
  change Localization.Away (s.val (op W)) at e₁
  obtain ⟨N, r, hr, hre⟩ := clear_idempotent (s.val (op W)) e₁ hk
  obtain ⟨R, hR, hl⟩ := H W r N hr
  refine ⟨R, hR, fun X l hl' ↦ ?_⟩
  have h₂ : ((awaySheaf F s).obj.map ((l ≫ k) ≫ g).op).hom e =
      (u.app (op X)).hom (awayMap F.obj s l.op e₁) := by
    rw [Category.assoc, map_comp_apply]
    exact (congrArg _ h₁).trans (nat u l.op e₁)
  rw [h₂]
  have hv : awayMap F.obj s l.op e₁ * algebraMap _ (Localization.Away (s.val (op X)))
      (s.val (op X)) ^ N = algebraMap _ (Localization.Away (s.val (op X)))
        ((F.obj.map l.op).hom r) := by
    have h' := congrArg (awayMap F.obj s l.op) hre
    rw [map_mul, map_pow, awayMap_algebraMap, awayMap_algebraMap, s.map_val] at h'
    exact h'
  have hu : IsUnit (algebraMap _ (Localization.Away (s.val (op X))) (s.val (op X)) ^ (N + N)) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow _
  generalize awayMap F.obj s l.op e₁ = e₂ at hv
  have hz : e₂ = 0 ∨ e₂ = 1 := by
    refine (hl l hl').imp (fun h ↦ ?_) (fun h ↦ ?_)
    · have h' := congrArg (algebraMap _ (Localization.Away (s.val (op X)))) h
      rw [map_mul, map_pow, map_zero, ← hv] at h'
      refine hu.mul_left_cancel ?_
      rw [mul_zero, ← h', pow_add]
      ring
    · have h' := congrArg (algebraMap _ (Localization.Away (s.val (op X)))) h
      rw [map_mul, map_sub, map_pow, map_zero, ← hv] at h'
      refine hu.mul_left_cancel ?_
      rw [pow_add]
      linear_combination -h'
  exact hz.imp (fun h ↦ (congrArg (u.app (op X)).hom h).trans (map_zero _))
    (fun h ↦ (congrArg (u.app (op X)).hom h).trans (map_one _))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The sheaf `F[1/s]` is nonzero
on objects which are not covered by the empty sieve, if this holds for the powers of `s`. -/
theorem away_nontrivial [J.WEqualsLocallyBijective CommRingCat.{1}]
    (H : ∀ (U : E) (N : ℕ), s.val (op U) ^ N = 0 → (⊥ : Sieve U) ∈ J U) :
    LocallyNontrivial (awaySheaf F s) := by
  intro U h
  let P := awayPresheaf F.obj s
  let u : P ⟶ (awaySheaf F s).obj := awayToSheaf F s
  have : Presheaf.IsLocallyInjective J u := Presheaf.isLocallyInjective_toSheafify' J P
  have h₀ : (u.app (op U)).hom 1 = (u.app (op U)).hom 0 := by rw [map_one, map_zero]; exact h
  refine J.transitive (Presheaf.equalizerSieve_mem J u _ _ h₀) ⊥ fun V g hg ↦ ?_
  change (P.map g.op).hom 1 = (P.map g.op).hom 0 at hg
  rw [map_one, map_zero] at hg
  have h₁ : algebraMap (F.obj.obj (op V)) (Localization.Away (s.val (op V))) 1 =
      algebraMap (F.obj.obj (op V)) (Localization.Away (s.val (op V))) 0 := by
    rw [map_one, map_zero]
    exact hg
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (s.val (op V))) h₁
  change s.val (op V) ^ k * 1 = s.val (op V) ^ k * 0 at hk
  rw [mul_one, mul_zero] at hk
  exact J.superset_covering bot_le (H V k hk)

/-- A number which is zero in `F` is zero in `F[1/s]`. -/
theorem away_natCast {n : ℕ} (h : ∀ U : Eᵒᵖ, (n : F.obj.obj U) = 0) (U : Eᵒᵖ) :
    (n : (awaySheaf F s).obj.obj U) = 0 := by
  have h' := congrArg ((toAwaySheaf F s).hom.app U).hom (h U)
  rwa [map_natCast, map_zero] at h'

end Away
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
