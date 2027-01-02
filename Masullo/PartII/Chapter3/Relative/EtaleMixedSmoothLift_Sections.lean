module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Smooth
public import StacksFrontier.Topology.Algebra.AdicTopology.EtaleLiftWeakIdealOfDefinitionRefined

/-!
# Sections of a surjection with nil kernel

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15670–15680).

Let `p : D → R` be a surjective map of algebras over `A₀` with nil kernel `J`, and let `R` be smooth over
`A₀`. The ideal `J` is not assumed to be nilpotent. We lift the generators of a finite presentation of
`R` to `D`. The errors in the finitely many relations generate a nilpotent ideal `K ⊆ J`, so the lifts
define a map `R → D/K` (`exists_errorIdeal`). Formal smoothness lifts it to `D` (`exists_nilLift`).

* `NilSection α i p`: the sections `R → D` of `p` over `A₀`, and their existence `nonempty_nilSection`.
* `existsUnique_etaleLift`: along an étale map `R → R'` the lift of a map to `D'/J'` is unique.
* `NilSection.existsUnique_extend`: a section for `R` determines one for `R'`, if `R → R'` is étale.
* `NilSection.extend`: this section. Composition is treated in `EtaleMixedSmoothLift_Charts`.

A section is a choice. Nothing in this file compares the sections for different quotients of `D`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmoothLift

universe u

/-! ### Lifts along a nil ideal -/

section Lifts

variable {A R D C : Type*} [CommRing A] [CommRing R] [CommRing D] [CommRing C]

/-- An ideal contained in the nilradical is locally nilpotent. -/
theorem isLocallyNilpotent_of_le {I : Ideal D} (h : I ≤ nilradical D) : I.IsLocallyNilpotent :=
  fun _ hx => mem_nilradical.mp (h hx)

/-- The extension of a nil ideal is nil. -/
theorem map_le_nilradical {I : Ideal D} (h : I ≤ nilradical D) (q : D →+* C) :
    I.map q ≤ nilradical C :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx => mem_nilradical.mpr ((mem_nilradical.mp (h hx)).map q)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The errors in its finitely many relations
generate a nilpotent ideal in `D_n`, since each error is nilpotent. Modulo that ideal the lifts define a
homomorphism." The ideal `K` of the errors is finitely generated and nilpotent, while the kernel of
`p` is only assumed to be nil. -/
theorem exists_errorIdeal {α : A →+* R} (hα : α.FinitePresentation) (i : A →+* D) (p : D →+* C)
    (hp : Function.Surjective p) (hn : RingHom.ker p ≤ nilradical D) (g : R →+* C)
    (hg : g.comp α = p.comp i) :
    ∃ (K : Ideal D) (hK : K ≤ RingHom.ker p) (r : R →+* D ⧸ K), K.FG ∧ IsNilpotent K ∧
      r.comp α = (Ideal.Quotient.mk K).comp i ∧ (Ideal.Quotient.lift K p hK).comp r = g := by
  let : Algebra A R := α.toAlgebra
  let : Algebra A D := i.toAlgebra
  have : Algebra.FinitePresentation A R := hα
  let e := RingHom.quotientKerEquivOfSurjective hp
  have he (x : D) : e (Ideal.Quotient.mk _ x) = p x :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hp x
  let r₀ : R →ₐ[A] D ⧸ RingHom.ker p :=
    { (e.symm : C →+* D ⧸ RingHom.ker p).comp g with
      commutes' := fun x => (congrArg e.symm ((RingHom.congr_fun hg x).trans (he (i x)).symm)).trans
        (e.symm_apply_apply _) }
  obtain ⟨K, hK, r, hfg, hr⟩ := exists_lift_through_fg_subideal (RingHom.ker p) r₀
  refine ⟨K, hK, r.toRingHom, hfg, isNilpotent_of_fg (isLocallyNilpotent_of_le hn) hK hfg,
    RingHom.ext fun x => r.commutes x, RingHom.ext fun x => ?_⟩
  have h₁ : e (Ideal.Quotient.factor hK (r x)) = g x :=
    (congrArg e (AlgHom.congr_fun hr x)).trans (e.apply_symm_apply (g x))
  have h₂ (y : D ⧸ K) : e (Ideal.Quotient.factor hK y) = Ideal.Quotient.lift K p hK y := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact he y
  exact (h₂ (r x)).symm.trans h₁

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Modulo that ideal the lifts define a
homomorphism, which formal smoothness lifts to `D_n`." A map from a smooth algebra lifts along a
surjection with nil kernel. -/
theorem exists_nilLift {α : A →+* R} (hα : α.Smooth) (i : A →+* D) (p : D →+* C)
    (hp : Function.Surjective p) (hn : RingHom.ker p ≤ nilradical D) (g : R →+* C)
    (hg : g.comp α = p.comp i) : ∃ f : R →+* D, f.comp α = i ∧ p.comp f = g := by
  obtain ⟨K, hK, r, -, hnil, hr, hrg⟩ := exists_errorIdeal hα.finitePresentation i p hp hn g hg
  let : Algebra A R := α.toAlgebra
  let : Algebra A D := i.toAlgebra
  have : Algebra.Smooth A R := hα
  let r₁ : R →ₐ[A] D ⧸ K := { r with commutes' := fun x => RingHom.congr_fun hr x }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift K hnil r₁
  refine ⟨f.toRingHom, RingHom.ext fun x => f.commutes x, RingHom.ext fun x => ?_⟩
  exact (congrArg (Ideal.Quotient.lift K p hK) (AlgHom.congr_fun hf x)).trans
    (RingHom.congr_fun hrg x)

/-- Two maps from an étale algebra which agree on the base and modulo a nil ideal are equal. -/
theorem etaleLift_unique {α : A →+* R} (hα : α.Etale) (p : D →+* C)
    (hn : RingHom.ker p ≤ nilradical D) {f f₁ : R →+* D} (h : f.comp α = f₁.comp α)
    (hp : p.comp f = p.comp f₁) : f = f₁ :=
  RingHom.Etale.ringHom_ext_of_isLocallyNilpotent hα (f₁.comp α) (isLocallyNilpotent_of_le hn) h rfl
    (RingHom.ext fun x => Ideal.Quotient.eq.mpr (RingHom.mem_ker.mpr
      ((map_sub p _ _).trans (sub_eq_zero.mpr (RingHom.congr_fun hp x)))))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The lift along an étale map "with prescribed
reduction" exists and is unique, for a nil kernel. -/
theorem existsUnique_etaleLift {α : A →+* R} (hα : α.Etale) (i : A →+* D) (p : D →+* C)
    (hp : Function.Surjective p) (hn : RingHom.ker p ≤ nilradical D) (g : R →+* C)
    (hg : g.comp α = p.comp i) : ∃! f : R →+* D, f.comp α = i ∧ p.comp f = g := by
  have hs : α.Smooth := by
    let : Algebra A R := α.toAlgebra
    have : Algebra.Etale A R := hα
    exact inferInstanceAs (Algebra.Smooth A R)
  obtain ⟨f, hf, hg⟩ := exists_nilLift hs i p hp hn g hg
  exact ⟨f, ⟨hf, hg⟩, fun f₁ h₁ => etaleLift_unique hα p hn (h₁.1.trans hf.symm) (h₁.2.trans hg.symm)⟩

end Lifts

/-! ### Sections -/

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. An "`A₀`-algebra section `R → D_n`" of a map
`p : D → R` of algebras over `A₀`. -/
@[ext] structure NilSection {A R D : Type*} [CommRing A] [CommRing R] [CommRing D] (α : A →+* R)
    (i : A →+* D) (p : D →+* R) where
  hom : R →+* D
  scalars : hom.comp α = i
  reduce : p.comp hom = RingHom.id R

section Sections

variable {A R D : Type*} [CommRing A] [CommRing R] [CommRing D] {α : A →+* R} {i : A →+* D}
  {p : D →+* R}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Smoothness of `R` over `A₀` gives an
`A₀`-algebra section `R → D_n`." The kernel of `D → R` is only assumed to be nil. -/
theorem nonempty_nilSection (hα : α.Smooth) (hp : Function.Surjective p)
    (hn : RingHom.ker p ≤ nilradical D) (hi : p.comp i = α) : Nonempty (NilSection α i p) := by
  obtain ⟨f, hf, hg⟩ := exists_nilLift hα i p hp hn (RingHom.id R) ((RingHom.id_comp α).trans hi.symm)
  exact ⟨⟨f, hf, hg⟩⟩

/-- The composite of a section with the reduction is the identity. -/
theorem NilSection.reduce_apply (s : NilSection α i p) (x : R) : p (s.hom x) = x :=
  RingHom.congr_fun s.reduce x

/-- A section is the given structure map on scalars. -/
theorem NilSection.scalars_apply (s : NilSection α i p) (x : A) : s.hom (α x) = i x :=
  RingHom.congr_fun s.scalars x

end Sections

/-! ### Sections along an étale map -/

namespace NilSection

section Extend

variable {A R D R₁ D₁ : Type*} [CommRing A] [CommRing R] [CommRing D] [CommRing R₁] [CommRing D₁]
  {α : A →+* R} {i : A →+* D} {p : D →+* R} {α₁ : A →+* R₁} {i₁ : A →+* D₁} {p₁ : D₁ →+* R₁}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For a map `D_n → D'_n` over an étale map `R → R'`
the composite `R → D_n → D'_n` "lifts along the étale map `R → R'` to `R' → D'_n` with prescribed
reduction". The lift is the unique section for `R'` compatible with the given one. -/
theorem existsUnique_extend (s : NilSection α i p) (ρ : R →+* R₁) (δ : D →+* D₁) (hρ : ρ.Etale)
    (hp₁ : Function.Surjective p₁) (hn : RingHom.ker p₁ ≤ nilradical D₁) (hα : ρ.comp α = α₁)
    (hi : δ.comp i = i₁) (hp : p₁.comp δ = ρ.comp p) :
    ∃! s₁ : NilSection α₁ i₁ p₁, s₁.hom.comp ρ = δ.comp s.hom := by
  have h : (RingHom.id R₁).comp ρ = p₁.comp (δ.comp s.hom) := by
    rw [← RingHom.comp_assoc, hp, RingHom.comp_assoc, s.reduce, RingHom.comp_id, RingHom.id_comp]
  obtain ⟨f, ⟨hf, hr⟩, hu⟩ := existsUnique_etaleLift hρ (δ.comp s.hom) p₁ hp₁ hn (RingHom.id R₁) h
  refine ⟨⟨f, ?_, hr⟩, hf, fun s₁ h₁ => NilSection.ext (hu s₁.hom ⟨h₁, s₁.reduce⟩)⟩
  rw [← hα, ← RingHom.comp_assoc, hf, RingHom.comp_assoc, s.scalars, hi]

/-- The section for `R'` determined by a section for `R`. -/
def extend (s : NilSection α i p) (ρ : R →+* R₁) (δ : D →+* D₁) (hρ : ρ.Etale)
    (hp₁ : Function.Surjective p₁) (hn : RingHom.ker p₁ ≤ nilradical D₁) (hα : ρ.comp α = α₁)
    (hi : δ.comp i = i₁) (hp : p₁.comp δ = ρ.comp p) : NilSection α₁ i₁ p₁ :=
  (s.existsUnique_extend ρ δ hρ hp₁ hn hα hi hp).choose

/-- The section for `R'` extends the section for `R`. -/
theorem extend_comp (s : NilSection α i p) (ρ : R →+* R₁) (δ : D →+* D₁) (hρ : ρ.Etale)
    (hp₁ : Function.Surjective p₁) (hn : RingHom.ker p₁ ≤ nilradical D₁) (hα : ρ.comp α = α₁)
    (hi : δ.comp i = i₁) (hp : p₁.comp δ = ρ.comp p) :
    (s.extend ρ δ hρ hp₁ hn hα hi hp).hom.comp ρ = δ.comp s.hom :=
  (s.existsUnique_extend ρ δ hρ hp₁ hn hα hi hp).choose_spec.1

/-- The section for `R'` is determined by its compatibility with the section for `R`. -/
theorem eq_extend (s : NilSection α i p) (ρ : R →+* R₁) (δ : D →+* D₁) (hρ : ρ.Etale)
    (hp₁ : Function.Surjective p₁) (hn : RingHom.ker p₁ ≤ nilradical D₁) (hα : ρ.comp α = α₁)
    (hi : δ.comp i = i₁) (hp : p₁.comp δ = ρ.comp p) {s₁ : NilSection α₁ i₁ p₁}
    (h : s₁.hom.comp ρ = δ.comp s.hom) : s₁ = s.extend ρ δ hρ hp₁ hn hα hi hp :=
  (s.existsUnique_extend ρ δ hρ hp₁ hn hα hi hp).choose_spec.2 s₁ h

end Extend

end NilSection

end Masullo.PartII.Chapter3.EtaleMixed.SmoothLift
