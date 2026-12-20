module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Coefficients
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolDescent
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolReduction_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. Regularity of the parameter on the
specialized terms, via the torsion-free special fibre of the algebra of fractions. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols

open scoped Pointwise
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "B[" A "]" => common habiroData A
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

local notation "W[" p "," A "]" => bockstein t[Subtype.val p] E[A]
  (habiro_nerve_regular A (Nat.Prime.one_lt (Subtype.property p))
    (isCyclOrQInt_cycl (Subtype.val p)))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

section Terms

variable (p : Nat.Primes)

private theorem parameter_cancel {R : Type} [CommRing R] (g : S →+* R)
    (hh : IsLeftRegular (g h)) (hf : IsAddTorsionFree (R ⧸ Ideal.span {g h})) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {g (cycl p.val)}) (g h)) := by
  let I := Ideal.span {g h}
  let q := Ideal.Quotient.mk I
  have hq : q (g (cycl p.val)) = (p.val : R ⧸ I) := by
    let u := q.comp g
    have he : u = (Int.castRingHom _).comp (Polynomial.evalRingHom 1) := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim ..) ?_
      rw [RingHom.comp_apply (Int.castRingHom _), Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
      apply sub_eq_zero.mp
      rw [← u.map_one, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have : Fact p.val.Prime := ⟨p.property⟩
    change u (cycl p.val) = _
    rw [he, RingHom.comp_apply, Polynomial.coe_evalRingHom, cycl,
      Polynomial.eval_one_cyclotomic_prime, map_natCast]
  change IsSMulRegular (R ⧸ Ideal.span {g (cycl p.val)}) (Ideal.Quotient.mk (Ideal.span {g (cycl p.val)}) (g h))
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨b, hb⟩ := hx
  have hz : q b = 0 := by
    apply eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _)
    rw [smul_zero, nsmul_eq_mul, ← hq, ← map_mul, ← hb, map_mul,
      show q (g h) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z, hh ?_⟩)
  dsimp only
  rw [hb, hz, mul_left_comm]

private theorem reduce_cancel {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (s t : R) (hb : Function.Bijective (Ideal.quotientMap (Ideal.span {φ t}) φ
      (show Ideal.span {t} ≤ (Ideal.span {φ t}).comap φ from
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))))
    (hs : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {t}) s)) (x y : T)
    (he : φ s * x = φ t * y) : ∃ z, φ t * z = x := by
  let q := Ideal.Quotient.mk (Ideal.span {φ t})
  let f := Ideal.quotientMap (Ideal.span {φ t}) φ
    (show Ideal.span {t} ≤ (Ideal.span {φ t}).comap φ from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))
  obtain ⟨u, hu⟩ := hb.surjective (q x)
  change f u = q x at hu
  have h0 : u = 0 := by
    apply hs
    apply hb.injective
    change f (_ * u) = f (_ * 0)
    rw [mul_zero, map_zero, map_mul, hu, show f (Ideal.Quotient.mk _ s) = q (φ s) from rfl,
      ← map_mul, he, map_mul,
      show q (φ t) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul]
  rw [h0, map_zero] at hu
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu.symm)
  exact ⟨z, hz.symm⟩

private theorem envelope_cancel {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (x y : U.habiroEnvelope)
    (he : algebraMap S Habiro h • x = t[p.val] • y) : ∃ z, t[p.val] • z = x := by
  let g := (algebraMap (MvPolynomial (Fin e) S) (U.toAmbient.Bf U.J)).comp
    (algebraMap S (MvPolynomial (Fin e) S))
  have hf : IsAddTorsionFree ((U.toAmbient.Bf U.J) ⧸ Ideal.span {g h}) := by
    have htr := local_trunc_torsionFree U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ 0
    change IsAddTorsionFree ((U.toAmbient.Bf U.J) ⧸ Ideal.span {g h} ^ 1) at htr
    rwa [pow_one] at htr
  have hr := parameter_cancel p g (local_h_regular_B U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩) hf
  have hb := habiroEnvelope_quotient_bijective U p.property.one_lt (isCyclOrQInt_cycl p.val) 1
  rw [pow_one] at hb
  rw [Algebra.smul_def, Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap,
    ← U.toHabiroEnvelope_algebraMap] at he
  obtain ⟨z, hz⟩ := reduce_cancel U.toHabiroEnvelope (g h) (g (cycl p.val)) hb hr x y he
  exact ⟨z, by rw [Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap]; exact hz⟩

private theorem common_cancel (A : SmoothZ) (m : ℕ) (x y : (B[A]).obj ⦋m⦌)
    (he : algebraMap S Habiro h • x = t[p.val] • y) : ∃ z, t[p.val] • z = x := by
  let := generatingSets_filtered A
  let F := stages habiroData A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋m⦌
  let G := ev ⋙ forget (CommAlgCat.{0} Habiro)
  have hc : IsColimit (G.mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  obtain ⟨V, (a : (F.obj V).obj ⦋m⦌), ha⟩ := Types.jointly_surjective _ hc x
  obtain ⟨W, (b : (F.obj W).obj ⦋m⦌), hb⟩ := Types.jointly_surjective _ hc y
  change ((colimit.ι F V).app ⦋m⦌).hom a = x at ha
  change ((colimit.ι F W).app ⦋m⦌).hom b = y at hb
  erw [← ha, ← hb, ← map_smul, ← map_smul] at he
  obtain ⟨T, i, j, hij⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc
    (i := V) (j := W) (xi := algebraMap S Habiro h • a) (xj := t[p.val] • b)).mp he
  change ((F.map i).app ⦋m⦌).hom (algebraMap S Habiro h • a) =
    ((F.map j).app ⦋m⦌).hom (t[p.val] • b) at hij
  rw [map_smul, map_smul] at hij
  obtain ⟨z, hz⟩ := envelope_cancel p ((stage A T).blocks m) _ _ hij
  refine ⟨((colimit.ι F T).app ⦋m⦌).hom z, ?_⟩
  erw [← ha, ← colimit.w F i, ← map_smul, hz]
  rfl

private theorem nerve_cancel (A : SmoothZ) (i : ℤ) (x y : E[A].X i)
    (he : algebraMap S Habiro h • x = t[p.val] • y) : ∃ z, t[p.val] • z = x := by
  by_cases hi : ∃ m, (upN).f m = i
  · obtain ⟨m, hm⟩ := hi
    let e := ((totalComplex habiroData A).extendXIso upN hm).toLinearEquiv
    obtain ⟨z, hz⟩ := common_cancel p A m (e x) (e y)
      ((map_smul e _ x).symm.trans ((congrArg e he).trans (map_smul e _ y)))
    exact ⟨e.symm z, e.injective ((map_smul e _ _).trans
      ((congrArg (t[p.val] • ·) (e.apply_symm_apply z)).trans hz))⟩
  · have := ModuleCat.subsingleton_of_isZero
      ((totalComplex habiroData A).isZero_extend_X upN i (not_exists.mp hi))
    exact ⟨0, Subsingleton.elim ..⟩

end Terms

section Flat

variable {R L : Type} [CommRing R] [CommRing L]

private theorem quotient_regular (t r : R) (M : ModuleCat.{0} R)
    (hc : ∀ x y : M, r • x = t • y → ∃ z, t • z = x) :
    IsSMulRegular ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).obj M)
      (Ideal.Quotient.mk (Ideal.span {t}) r) := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  let q := Ideal.Quotient.mk (Ideal.span {t})
  obtain ⟨y, rfl⟩ := (StageDecalage.unit_exact t M).2 x
  let u := (ModuleCat.extendRestrictScalarsAdj q).unit.app M
  have hy : u (r • y) = 0 := (map_smul u.hom r y).trans hx
  obtain ⟨w, hw⟩ := ((StageDecalage.unit_exact t M).1 _).mp hy
  exact ((StageDecalage.unit_exact t M).1 y).mpr (hc y w hw.symm)

private theorem flat_regular (g : R →+* L) (hg : g.Flat) (t : R) (M : ModuleCat.{0} R)
    (h : IsSMulRegular M t) :
    IsSMulRegular ((ModuleCat.extendScalars g).obj M) (g t) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : Mono (t • 𝟙 M) := (ModuleCat.mono_iff_injective _).mpr h
  have hm := (ModuleCat.extendScalars g).map_mono (t • 𝟙 M)
  rw [StageDecalage.map_scalar] at hm
  exact (ModuleCat.mono_iff_injective _).mp hm

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The parameter acts regularly on every
term of the original nerve modulo the prime divisor and after any flat scalar extension. -/
theorem term_regular (p : Nat.Primes) (A : SmoothZ) (f : Habiro →+* L)
    (hf : ∃ g : (Habiro ⧸ Ideal.span {t[p.val]}) →+* L, g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = f) (i : ℤ) :
    IsSMulRegular ((G[f].obj E[A]).X i) (f (algebraMap S Habiro h)) := by
  obtain ⟨g, hg, rfl⟩ := hf
  let q := Ideal.Quotient.mk (Ideal.span {t[p.val]})
  let e := ((ModuleCat.extendScalarsComp q g).app (E[A].X i)).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective
    (flat_regular g hg _ _ (quotient_regular t[p.val] _ (E[A].X i) (nerve_cancel p A i)))

end Flat

section Reduction

variable {O : Type} [CommRing O] (π : O) (K : CochainComplex (ModuleCat.{0} O) ℤ)
local notation "DZ[" i "]" => decalageCycles π K i
local notation "DQ[" i "]" => (decalageCycles π K i ⧸ bocksteinRel π K i)

private theorem bocksteinRel_iff {R : Type} [CommRing R] (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (x : decalageCycles t K i) :
    x ∈ bocksteinRel t K i ↔ ∃ y : K.X (i - 1), ∃ w : K.X i, t • w = x.val - K.d (i - 1) i y := by
  have hd : ⨆ j, LinearMap.range (K.d j i).hom = LinearMap.range (K.d (i - 1) i).hom := by
    refine le_antisymm (iSup_le fun j => ?_)
      (le_iSup (fun j => LinearMap.range (K.d j i).hom) (i - 1))
    by_cases hj : j + 1 = i
    · obtain rfl : j = i - 1 := by omega
      exact le_rfl
    · rw [K.shape j i hj]
      rintro _ ⟨a, rfl⟩
      exact Submodule.zero_mem _
  rw [bocksteinRel, hd, Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, _, ⟨y, rfl⟩, hx⟩
    exact ⟨y, w, eq_sub_iff_add_eq.mpr hx⟩
  · rintro ⟨y, w, hx⟩
    exact ⟨_, ⟨w, rfl⟩, _, ⟨y, rfl⟩, eq_sub_iff_add_eq.mp hx⟩

private def reduction (i : ℤ) : K.cycles i →ₗ[O] DZ[i] :=
  (K.iCycles i).hom.codRestrict _ fun z => (mem_decalageCycles_iff ..).mpr
    ⟨0, by rw [smul_zero]; exact (ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) z).symm⟩

private theorem classes (i : ℤ) :
    ∃ v : K.homology i →ₗ[O] DQ[i], ∀ z, v (K.homologyπ i z) =
      Submodule.Quotient.mk (reduction π K i z) := by
  let q := (K.homologyπ i).hom
  let a := (bocksteinRel π K i).mkQ.comp (reduction π K i)
  have h : LinearMap.ker q ≤ LinearMap.ker a := by
    intro z hz
    obtain ⟨y, hy⟩ := (CochainComplex.KFlat.homologyπ_eq_zero_iff K i z).mp hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (bocksteinRel_iff π K i _).mpr ⟨y, 0, by
      change π • (0 : K.X i) = K.iCycles i z - K.d (i-1) i y
      rw [smul_zero, hy, sub_self]⟩
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine ⟨((LinearMap.ker q).liftQ a h).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap, ?_⟩
  intro z
  change (LinearMap.ker q).liftQ a h ((q.quotKerEquivOfSurjective hq).symm (q z)) = _
  rw [q.quotKerEquivOfSurjective_symm_apply hq z]
  rfl

private theorem lift_cocycle (i : ℤ)
    (hv : Function.Surjective ((bocksteinRel π K i).mkQ.comp (reduction π K i)))
    (x : K.X i) (hx : ∃ y, π • y = K.d i (i+1) x) :
    ∃ w, K.d i (i+1) x = π • K.d i (i+1) w := by
  let z : DZ[i] := ⟨x, (mem_decalageCycles_iff ..).mpr hx⟩
  obtain ⟨c, hc⟩ := hv (Submodule.Quotient.mk z)
  have h : z - reduction π K i c ∈ bocksteinRel π K i := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact (map_sub (bocksteinRel π K i).mkQ _ _).trans (sub_eq_zero.mpr hc.symm)
  obtain ⟨y, w, hw⟩ := (bocksteinRel_iff π K i _).mp h
  change π • w = (x - K.iCycles i c) - K.d (i-1) i y at hw
  refine ⟨w, ?_⟩
  rw [← map_smul, hw, map_sub, map_sub,
    show K.d i (i+1) (K.iCycles i c) = 0 from ConcreteCategory.congr_hom (K.iCycles_d i (i+1)) c,
    show K.d i (i+1) (K.d (i-1) i y) = 0 from ConcreteCategory.congr_hom (K.d_comp_d _ _ _) y,
    sub_zero, sub_zero]

private theorem regular_homology (i : ℤ) (hr : IsSMulRegular (K.X i) π)
    (hv : Function.Surjective ((bocksteinRel π K (i-1)).mkQ.comp (reduction π K (i-1)))) :
    IsSMulRegular (K.homology i) π := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance z
  rw [← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff] at hz
  obtain ⟨x, hx⟩ := hz
  rw [map_smul] at hx
  obtain ⟨w, hw⟩ := lift_cocycle π K (i-1) hv x (by
    rw [sub_add_cancel]; exact ⟨_, hx.symm⟩)
  rw [sub_add_cancel] at hw
  exact (CochainComplex.KFlat.homologyπ_eq_zero_iff _ _ _).mpr
    ⟨w, hr (hw.symm.trans hx)⟩

end Reduction

section Cartier

variable {O : Type} [CommRing O] (p : Nat.Primes) (f : Habiro →+* O) (A : SmoothZ) (π : O)

local notation "Y" => (Functor.obj G[f] E[A])
local notation "X" => (HomologicalComplex.extend (deRhamComplexOver O A) upN)
local notation "Z[" i "]" => decalageCycles t[Subtype.val p] E[A] (Int.ofNat i)
local notation "Q[" i "]" => (decalageCycles π Y i ⧸ bocksteinRel π Y i)

/-- Special-fibre comparison (I.3.1.4.5) followed by Cartier, in the direction from
cohomology to forms. In the lift description of cohomology modulo the uniformizer
the class of a symbol is obtained by reducing its ordinary specialization. -/
@[expose] def CartierAt (m : ℕ) : Prop :=
  ∃ c : Q[(m : ℤ)] ≃ₗ[O] ((X).X m ⧸ multiples π ((X).X m)),
    ∀ (a : A.obj) (x : Fin m → A.obj), ∃ (y : Z[m]) (z : decalageCycles π Y m),
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x ∧
      z.val = (1 : O) ⊗ₜ[Habiro,f] y.val ∧
      c (Submodule.Quotient.mk z) = Submodule.Quotient.mk ((F[O,A,m]).inv (form O A m a x))

private theorem from_form (m : ℕ) (hc : CartierAt p f A π m)
    (ρ : (G[f].obj (W[p,A])).X m ≅ (Y).homology m)
    (hρ : ∀ y : Z[m], ∃ w : (Y).cycles m,
      (Y).iCycles m w = (1 : O) ⊗ₜ[Habiro,f] y.val ∧
      ρ.hom ((1 : O) ⊗ₜ[Habiro,f]
        (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) y)) = (Y).homologyπ m w) :
    Function.Surjective ((bocksteinRel π Y m).mkQ.comp (reduction π Y m)) ∧
    ∃ v : (G[f].obj (W[p,A])).X m →ₗ[O] ((X).X m ⧸ multiples π ((X).X m)),
      ∀ (a : A.obj) (x : Fin m → A.obj), ∃ y : Z[m],
        (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x ∧
        v ((1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) y)) =
          Submodule.Quotient.mk ((F[O,A,m]).inv (form O A m a x)) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨v, hv⟩ := classes π Y m
  let q := (bocksteinRel π Y m).mkQ.comp (reduction π Y m)
  have get (a : A.obj) (x : Fin m → A.obj) :
      ∃ (y : Z[m]) (w : (Y).cycles m),
        (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x ∧
        ρ.hom ((1 : O) ⊗ₜ[Habiro,f]
          (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) y)) = (Y).homologyπ m w ∧
        c (q w) = Submodule.Quotient.mk ((F[O,A,m]).inv (form O A m a x)) := by
    obtain ⟨y, z, hy, hz, h⟩ := hc a x
    obtain ⟨w, hw, h'⟩ := hρ y
    have eq : reduction π Y m w = z := Subtype.ext (hw.trans hz.symm)
    exact ⟨y, w, hy, h', (congrArg (fun b => c (Submodule.Quotient.mk b)) eq).trans h⟩
  constructor
  · let r := LinearMap.range (c.toLinearMap.comp q)
    let u := (multiples π ((X).X m)).mkQ.comp (F[O,A,m]).inv.hom
    have hu : r.mkQ.comp u = 0 := by
      apply form_ext (A := A) (m := m)
      intro a x
      obtain ⟨_, w, _, _, hw⟩ := get a x
      exact (Submodule.Quotient.mk_eq_zero r).mpr ⟨w, hw⟩
    intro z
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (multiples π ((X).X m)) (c z)
    obtain ⟨x, rfl⟩ := (F[O,A,m]).toLinearEquiv.symm.surjective b
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero r).mp (LinearMap.congr_fun hu x)
    exact ⟨w, c.injective (hw.trans hb)⟩
  · refine ⟨c.toLinearMap.comp (v.comp ρ.hom.hom), fun a x => ?_⟩
    obtain ⟨y, w, hy, hw, hw'⟩ := get a x
    exact ⟨y, hy, (congrArg c ((congrArg v hw).trans (hv w))).trans hw'⟩

/-- Paper: Complete Theorem I.3.1.4.1, p. 80, (I.3.1.4.6). Lifts of the inverse Cartier
classes exhaust cohomology modulo the uniformizer. The connecting homomorphism is
therefore zero, which rules out uniformizer torsion in the next degree. -/
theorem residue_of_cartier (hf : ∃ g : (Habiro ⧸ Ideal.span {t[p.val]}) →+* O, g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = f) (hπ : f (algebraMap S Habiro h) = π)
    (hc : ∀ m, CartierAt p f A π m) : Residue p f A π := by
  choose ρ hρ using fun i => bockstein_flat_specialization t[p.val] E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) f hf i
  have hi (m : ℕ) := from_form p f A π m (hc m) (ρ m) (hρ m)
  refine ⟨fun i => IsSMulRegular.of_injective (ρ i).toLinearEquiv
    (ρ i).toLinearEquiv.injective (regular_homology π Y i ?_ ?_), fun m => (hi m).2⟩
  · exact hπ ▸ term_regular p A f hf i
  generalize i - 1 = j
  by_cases hj : ∃ m : ℕ, (m : ℤ) = j
  · obtain ⟨m, rfl⟩ := hj
    exact (hi m).1
  have hz := (totalComplex habiroData A).isZero_extend_X upN j
    (fun m hm => hj ⟨m, hm⟩)
  have : Subsingleton ((Y).X j) := ModuleCat.subsingleton_of_isZero
    ((ModuleCat.extendScalars f).map_isZero hz)
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel π Y j) z
  exact ⟨0, congrArg (Submodule.Quotient.mk (p := bocksteinRel π Y j))
    (show reduction π Y j 0 = x from Subtype.ext (Subsingleton.elim ..))⟩

end Cartier

section SpecialFibre

variable {R K : Type} [CommRing R] [CommRing K]

private theorem reduce_iso (π : R) (M N : ModuleCat.{0} R) (hM : ∀ x : M, π • x = 0)
    (e : (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {π}))).obj M ≅
      (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {π}))).obj N) :
    let q := Ideal.Quotient.mk (Ideal.span {π})
    let k := R ⧸ Ideal.span {π}
    ∃ u : M ≃ₗ[R] N ⧸ multiples π N, ∀ (x : M) (y : N),
      e.hom ((1 : k) ⊗ₜ[R,q] x) = (1 : k) ⊗ₜ[R,q] y → u x = Submodule.Quotient.mk y := by
  intro q k
  let f := ((ModuleCat.extendRestrictScalarsAdj q).unit.app M).hom
  let g := ((ModuleCat.extendRestrictScalarsAdj q).unit.app N).hom
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx => ?_, (StageDecalage.unit_exact π M).2⟩
    obtain ⟨y, rfl⟩ := ((StageDecalage.unit_exact π M).1 x).mp hx
    exact hM y
  have hg : LinearMap.ker g = multiples π N := by
    ext x
    exact (StageDecalage.unit_exact π N).1 x
  let v := g.quotKerEquivOfSurjective (StageDecalage.unit_exact π N).2
  let w := (Submodule.quotEquivOfEq (LinearMap.ker g) (multiples π N) hg)
  let a := ((ModuleCat.restrictScalars q).mapIso e).toLinearEquiv
  refine ⟨(LinearEquiv.ofBijective f hf).trans (a.trans (v.symm.trans w)), fun x y h => ?_⟩
  change w (v.symm (a (f x))) = _
  change a (f x) = g y at h
  rw [h, show v.symm (g y) = _ from
    g.quotKerEquivOfSurjective_symm_apply (StageDecalage.unit_exact π N).2 y]
  rfl

variable (p : Nat.Primes) (A : SmoothZ)
local notation "Z[" m "]" => decalageCycles t[Subtype.val p] E[A] (Int.ofNat m)
local notation "D[" L "]" => HomologicalComplex.extend (deRhamComplexOver L A) upN

/-- Paper: Complete Theorem I.3.1.4.1, p. 80, (I.3.1.4.5). In the original nerve
specialized to a characteristic-p coefficient ring, an elementary form maps to
the class of its ordered product of divided differences. -/
@[expose] def SpecialAt (g : Habiro →+* K) (m : ℕ) : Prop :=
  let Y := G[g].obj E[A]
  ∃ c : (D[K]).X m ≅ Y.homology m,
    ∀ (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
      (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
      ∃ z : Y.cycles m, Y.iCycles m z = (1 : K) ⊗ₜ[Habiro,g] y.val ∧
        c.hom ((F[K,A,m]).inv (form K A m a x)) = Y.homologyπ m z

private theorem flat_cycles (g : R →+* K) (hg : g.Flat)
    (Y : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    let F := ModuleCat.extendScalars g
    let T := G[g].obj Y
    ∃ e : F.obj (Y.homology i) ≅ T.homology i, ∀ z : Y.cycles i, ∃ z' : T.cycles i,
      T.iCycles i z' = (1 : K) ⊗ₜ[R,g] (Y.iCycles i z) ∧
      e.hom ((1 : K) ⊗ₜ[R,g] (Y.homologyπ i z)) = T.homologyπ i z' := by
  intro F T
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let d := (ShortComplex.LeftHomologyData.canonical (Y.sc i)).map F
  refine ⟨d.homologyIso.symm, fun z => ?_⟩
  let u : F.obj (Y.cycles i) := (1 : K) ⊗ₜ[R,g] z
  refine ⟨d.cyclesIso.inv u, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom d.cyclesIso_inv_comp_iCycles u).trans
      (ModuleCat.ExtendScalars.map_tmul g (Y.iCycles i) 1 z)
  · have hπ : F.map (Y.homologyπ i) ≫ d.homologyIso.inv =
        d.cyclesIso.inv ≫ T.homologyπ i :=
      ShortComplex.LeftHomologyData.π_comp_homologyIso_inv _ d
    exact ConcreteCategory.congr_hom hπ u

/-- Extend the special-fibre comparison along any flat map of coefficient rings,
retaining the class of each specified cycle. -/
theorem SpecialAt.baseChange {f : Habiro →+* R} {m : ℕ} (hf : SpecialAt p A f m)
    (g : R →+* K) (hg : g.Flat) : SpecialAt p A (g.comp f) m := by
  obtain ⟨c, hc⟩ := hf
  let Y := G[f].obj E[A]
  obtain ⟨s, hs⟩ := scalar_forms_extended g A
  obtain ⟨b, hb⟩ := flat_cycles g hg Y m
  obtain ⟨d, hd⟩ := compose_scalars f g (g.comp f) (.up ℤ) rfl E[A]
  let F := ModuleCat.extendScalars g
  refine ⟨(eval _ _ (m : ℤ)).mapIso s ≪≫ F.mapIso c ≪≫ b ≪≫ homologyMapIso d.symm m, ?_⟩
  intro a x y hy
  obtain ⟨z, hz, hπ⟩ := hc a x y hy
  obtain ⟨w, hw, hwπ⟩ := hb z
  refine ⟨cyclesMap d.inv (m : ℤ) w, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (cyclesMap_i d.inv (m : ℤ)) w).trans ?_
    let v := (ModuleCat.extendRestrictScalarsAdj g).unit.app (Y.X m)
    have he := (hw.trans (congrArg v hz)).trans (hd m y.val).symm
    exact (congrArg (d.inv.f m) he).trans (ModuleCat.inv_hom_apply
      ((eval _ _ (m : ℤ)).mapIso d) _)
  · let u := (ModuleCat.extendRestrictScalarsAdj g).unit.app (Y.homology m)
    have he : F.map c.hom (s.hom.f m ((F[K,A,m]).inv (form K A m a x))) =
        (1 : K) ⊗ₜ[R,g] (Y.homologyπ m z) :=
      (congrArg (F.map c.hom) (hs m a x)).trans
        ((ModuleCat.ExtendScalars.map_tmul g c.hom 1 _).trans (congrArg u hπ))
    exact (congrArg (homologyMap d.inv (m : ℤ)) ((congrArg b.hom he).trans hwπ)).trans
      (ConcreteCategory.congr_hom (homologyπ_naturality d.inv (m : ℤ)) w)

private theorem annihilate (π : R) (Y : CochainComplex (ModuleCat.{0} R) ℤ)
    (hY : ∀ i, IsSMulRegular (Y.X i) π) (i : ℤ) (x : (bockstein π Y hY).X i) :
    π • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel π Y i) x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (show π • y.val ∈ LinearMap.range
    (LinearMap.lsmul R (Y.X i) π) from ⟨y.val, rfl⟩)

/-- Pass from the ordinary comparison on the special fibre to the lifted-cycle
description used in the saturation argument. -/
theorem cartier_of_special (f : Habiro →+* R) (π : R)
    (hf : ∃ g : (Habiro ⧸ Ideal.span {t[p.val]}) →+* R, g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = f)
    (hπ : f (algebraMap S Habiro h) = π) (m : ℕ)
    (hs : SpecialAt p A ((Ideal.Quotient.mk (Ideal.span {π})).comp f) m) :
    CartierAt p f A π m := by
  let Y := G[f].obj E[A]
  let k := R ⧸ Ideal.span {π}
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let T := G[q].obj Y
  have hY : ∀ i, IsSMulRegular (Y.X i) π := fun i => hπ ▸ term_regular p A f hf i
  let M := (bockstein π Y hY).X m
  obtain ⟨ρ, hρ⟩ := bockstein_flat_specialization π Y hY q
    ⟨RingHom.id _, RingHom.Flat.id _, rfl⟩ m
  obtain ⟨d, hd⟩ := compose_scalars f q (q.comp f) (.up ℤ) rfl E[A]
  obtain ⟨c, hc⟩ := hs
  let b : (D[k]).X m ≅ T.homology m := c ≪≫ homologyMapIso d m
  obtain ⟨s, hs⟩ := scalar_forms_extended q A
  let e := ρ ≪≫ b.symm ≪≫ (eval _ _ (m : ℤ)).mapIso s
  obtain ⟨u, hu⟩ := reduce_iso π M ((D[R]).X m) (annihilate π Y hY m) e
  refine ⟨u, fun a x => ?_⟩
  obtain ⟨y, hy⟩ := symbol_exists A p m a x
  obtain ⟨_, h⟩ := bockstein_flat_specialization t[p.val] E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) f hf m
  obtain ⟨v, hv, _⟩ := h y
  let z := reduction π Y m v
  have hz : z.val = (1 : R) ⊗ₜ[Habiro,f] y.val := hv
  refine ⟨y, z, hy, hz, hu (Submodule.Quotient.mk (p := bocksteinRel π Y m) z) _ ?_⟩
  obtain ⟨w, hw, hwπ⟩ := hρ z
  obtain ⟨w', hw', hwπ'⟩ := hc a x y hy
  have he : cyclesMap d.hom (m : ℤ) w' = w := by
    apply (ModuleCat.mono_iff_injective (T.iCycles m)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i d.hom (m : ℤ)) w').trans ?_
    let v := (ModuleCat.extendRestrictScalarsAdj q).unit.app (Y.X m)
    exact (congrArg (d.hom.f m) hw').trans ((hd m y.val).trans ((congrArg v hz.symm).trans hw.symm))
  let l := (F[k,A,m]).inv (form k A m a x)
  have hb : b.hom l = T.homologyπ m w :=
    (congrArg (homologyMap d.hom (m : ℤ)) hwπ').trans
      ((ConcreteCategory.congr_hom (homologyπ_naturality d.hom (m : ℤ)) w').trans
        (congrArg (T.homologyπ m) he))
  exact (congrArg (s.hom.f m) ((congrArg b.inv (hwπ.trans hb.symm)).trans
    (ModuleCat.inv_hom_apply b l))).trans (hs m a x)

open TaylorNerve

private theorem through_aug (f : Habiro →+* R) (hf : f (algebraMap S Habiro h) = 0) :
    f = (algebraMap ℤ R).comp aug := by
  apply RingHom.ext
  intro x
  have hx : x - (aug x : Habiro) ∈ RingHom.ker aug := by
    rw [RingHom.mem_ker, map_sub, map_intCast, Int.cast_id, sub_self]
  rw [aug_quotient.2] at hx
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
  have he := congrArg f hu
  rw [map_sub, map_intCast, map_mul, hf, zero_mul, sub_eq_zero] at he
  exact he

/-- The double specialization factors through evaluation at 1 modulo p.
The coefficient extension is automatically flat over the prime field. -/
theorem cartier_of_mod_p (f : Habiro →+* R) (π : R)
    (hf : ∃ g : (Habiro ⧸ Ideal.span {t[p.val]}) →+* R, g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = f)
    (hπ : f (algebraMap S Habiro h) = π) (m : ℕ)
    (hs : SpecialAt p A ((algebraMap ℤ (ZMod p.val)).comp aug) m) :
    CartierAt p f A π m := by
  have : Fact p.val.Prime := ⟨p.property⟩
  apply cartier_of_special p A f π hf hπ m
  let k := R ⧸ Ideal.span {π}
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have e := through_aug (q.comp f) (by
    rw [RingHom.comp_apply, hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have ht : f t[p.val] = 0 := by
    obtain ⟨g, _, rfl⟩ := hf
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero]
  have ha : aug t[p.val] = p.val := by
    rw [aug_polynomial, cycl, Polynomial.cyclotomic_prime, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hp : (p.val : k) = 0 := by
    have he := RingHom.congr_fun e t[p.val]
    rw [RingHom.comp_apply, ht, map_zero, RingHom.comp_apply, ha, map_natCast] at he
    exact he.symm
  let g : ZMod p.val →+* k := ZMod.castHom (ringChar.dvd hp) k
  have he : q.comp f = g.comp ((algebraMap ℤ (ZMod p.val)).comp aug) := by
    rw [e, ← RingHom.comp_assoc, Subsingleton.elim (g.comp _) (algebraMap ℤ k)]
    rfl
  rw [he]
  exact SpecialAt.baseChange p A hs g (RingHom.Flat.of_isField (Field.toIsField _) _)

end SpecialFibre

end Masullo.ADII.Hab.PrimePower.Symbols
