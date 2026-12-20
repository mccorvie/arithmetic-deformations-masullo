module

public import Masullo.AppendixA.AffineDiagram.ArithmeticFibre
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.AppendixA.AffineDiagram.LastObjectComparison_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–48: Lemma 4.2.11 and the compatibility of Lemmas 4.2.8 and 4.2.10 with
reduction from `m + 1` to `m` (first part; the canonical transitions of Lemma 4.2.10 are in
`Sec4l2`).

The complex `L_m(R, g) = q-Ω^•_{R,g}/hᵐ` at the last object of a string, the rational entry
`T_g⁻¹` of its comparison with the arithmetic fiber, the named term comparison
`η_{σ,m} : L_m(t σ, g) ≃ F_m(σ)` of Lemma 4.2.11 (used by Definition 4.2.17 and
Proposition 4.2.20), the precision steps of the primewise complexes and evaluations of
Lemma 4.2.8, and the strict transitions `F_{m+1}(σ) → F_m(σ)` of Lemma 4.2.10.

Both are constructed explicitly at the cochain level, following the printed proofs: `η` is induced
by the strict cochain map `L_m(t σ, g) → F_m(σ)` lifting `T_g⁻¹` and the sections `j_{R,p,m}`
into the mapping fiber with the zero homotopy ("the square commutes at the chain level", p. 49),
and the transitions are the reductions of the three entries of the fiber (4.2.14). The section
and Taylor maps of Lemma 4.2.11 commute with reduction (proof of Proposition 4.2.16, p. 51), so
the two are compatible. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

/-! ### Private helpers: extension by zero commutes with termwise functors -/

section Sec4lExtend

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroObject C]
  [HasZeroMorphisms D] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

open scoped Classical in
/-- The termwise identification `ext(F K)ⁿ ≅ F (ext K)ⁿ`: transport along the two `extendXIso` on
the image of the embedding, and the isomorphism of zero objects off it. -/
private def sec4l_extendMapXIso (i' : ι') :
    (((F.mapHomologicalComplex c).obj K).extend e).X i' ≅
      ((F.mapHomologicalComplex c').obj (K.extend e)).X i' :=
  if h : ∃ i, e.f i = i' then
    (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec) ≪≫
      F.mapIso ((K.extendXIso e h.choose_spec).symm)
  else
    IsZero.iso (HomologicalComplex.isZero_extend_X _ e i' (fun i hi ↦ h ⟨i, hi⟩))
      (F.map_isZero (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩)))

private theorem sec4l_extendMapXIso_hom {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4l_extendMapXIso e F K i').hom =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) := by
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  have key : ∀ (j : ι) (hj : e.f j = i'),
      (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom ≫
          F.map ((K.extendXIso e hj).inv) =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
          F.map ((K.extendXIso e hi).inv) := by
    intro j hj
    obtain rfl : j = i := e.injective_f (hj.trans hi.symm)
    rfl
  rw [sec4l_extendMapXIso, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _

/-- Extension by zero along an embedding commutes with a termwise functor. -/
private def sec4l_extendMapIso :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (sec4l_extendMapXIso e F K) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨j, rfl⟩ := hj
        rw [sec4l_extendMapXIso_hom e F K rfl, sec4l_extendMapXIso_hom e F K rfl,
          HomologicalComplex.extend_d_eq _ e rfl rfl, Functor.mapHomologicalComplex_obj_d,
          Functor.mapHomologicalComplex_obj_d, HomologicalComplex.extend_d_eq K e rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X e j' (fun j hj' ↦ hj ⟨j, hj'⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _)

private theorem sec4l_extendMapIso_hom_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4l_extendMapIso e F K).hom.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) :=
  (HomologicalComplex.Hom.isoOfComponents_hom_f _ _ _).trans (sec4l_extendMapXIso_hom e F K hi)

/-- Any two families of maps `ext(F K) → F(ext K)` given by the `extendXIso` on the image of the
embedding are natural with respect to extended maps. -/
private theorem sec4l_extend_naturality {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (a : ((F.mapHomologicalComplex c).obj X).extend e ⟶
      (F.mapHomologicalComplex c').obj (X.extend e))
    (b : ((F.mapHomologicalComplex c).obj Y).extend e ⟶
      (F.mapHomologicalComplex c').obj (Y.extend e))
    (ha : ∀ i, a.f (e.f i) = (((F.mapHomologicalComplex c).obj X).extendXIso e rfl).hom ≫
      F.map ((X.extendXIso e rfl).inv))
    (hb : ∀ i, b.f (e.f i) = (((F.mapHomologicalComplex c).obj Y).extendXIso e rfl).hom ≫
      F.map ((Y.extendXIso e rfl).inv)) :
    HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map f) e ≫ b =
      a ≫ (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap f e) := by
  refine HomologicalComplex.hom_ext _ _ fun i' ↦ ?_
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ha, hb,
      HomologicalComplex.extendMap_f _ e rfl, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.extendMap_f f e rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _

end Sec4lExtend

/-! ### Private helpers: coefficientwise maps of Jackson complexes and the precision step -/

section Sec4lCoeffHom

variable {d : ℕ} {M₁ N₁ : Type} [AddCommGroup M₁] [AddCommGroup N₁] [Module S M₁] [Module S N₁]
  {u : Fin d → M₁ →ₗ[S] M₁} {v : Fin d → N₁ →ₗ[S] N₁}

private def sec4l_coeffWedge (g : M₁ →ₗ[S] N₁) (n : ℕ) :
    ((Fin n ↪o Fin d) → M₁) →ₗ[S] ((Fin n ↪o Fin d) → N₁) :=
  LinearMap.pi fun I ↦ g.comp (LinearMap.proj I)

/-- An `S`-linear map of coefficients commuting with the operators induces a map of Jackson
complexes, acting on the coefficient of every wedge. -/
private def sec4l_jacksonMap (hu : ∀ i j, Function.Commute (u i) (u j))
    (hv : ∀ i j, Function.Commute (v i) (v j)) (g : M₁ →ₗ[S] N₁)
    (hg : ∀ i x, g (u i x) = v i (g x)) : ADII.jacksonComplex u hu ⟶ ADII.jacksonComplex v hv :=
  CochainComplex.ofHom
  (fun n ↦ ModuleCat.ofHom (sec4l_coeffWedge (d := d) g n)) (fun n ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have hd (n : ℕ) : (ADII.jacksonComplex u hu).d n (n + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential u n) := by
      simp only [ADII.jacksonComplex, CochainComplex.of_d]
    have he (n : ℕ) : (ADII.jacksonComplex v hv).d n (n + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential v n) := by
      simp only [ADII.jacksonComplex, CochainComplex.of_d]
    rw [hd, he]
    let z : (Fin n ↪o Fin d) → M₁ := x
    change g (Masullo.ADII.jacksonDifferential u n z I) =
      Masullo.ADII.jacksonDifferential v n (sec4l_coeffWedge g n z) I
    simp only [LinearMap.comp_apply, sec4l_coeffWedge, Masullo.ADII.jacksonDifferential,
      LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      map_sum, map_zsmul, hg])

end Sec4lCoeffHom

section Sec4lPrecStep

variable (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem sec4l_hPrecStep_val (m : ℕ) (z : envelopeHPrec p I (m + 1)) (a : ℕ)
    (y : envelopeAlg p I) (hy : z.val a = Ideal.Quotient.mk _ y) :
    (hPrecStep p I m z).val a = Ideal.Quotient.mk _ y := by
  change Ideal.quotientMap _ (RingHom.id _) _ (z.val a) = _
  rw [hy]
  rfl

private theorem sec4l_hPrecStep_jackson (m : ℕ) (i : Fin e) (x : envelopeHPrec p I (m + 1)) :
    hPrecStep p I m (jacksonHPrec p I (m + 1) i x) =
      jacksonHPrec p I m i (hPrecStep p I m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4l_hPrecStep_val p I m _ a _ (jacksonHPrec_spec p I (m + 1) i x a y hy.symm),
    jacksonHPrec_spec p I m i _ a y (sec4l_hPrecStep_val p I m x a y hy.symm)]

private theorem sec4l_hPrecStep_algebraMap (m : ℕ) (s : S) :
    hPrecStep p I m (algebraMap S (envelopeHPrec p I (m + 1)) s) =
      algebraMap S (envelopeHPrec p I m) s :=
  Subtype.ext (funext fun a ↦
    sec4l_hPrecStep_val p I m _ a (algebraMap S (envelopeAlg p I) s) rfl)

/-- The precision step `E_{p,m+1} → E_{p,m}` as an `S`-linear map. -/
private def sec4l_hPrecStepLin (m : ℕ) : envelopeHPrec p I (m + 1) →ₗ[S] envelopeHPrec p I m where
  toFun := hPrecStep p I m
  map_add' := (hPrecStep p I m).map_add
  map_smul' s x := by
    have h1 : s • x = algebraMap S (envelopeHPrec p I (m + 1)) s * x := Algebra.smul_def s x
    have h2 : s • hPrecStep p I m x = algebraMap S (envelopeHPrec p I m) s * hPrecStep p I m x :=
      Algebra.smul_def s _
    exact (congrArg (hPrecStep p I m) h1).trans (((hPrecStep p I m).map_mul _ _).trans
      ((congrArg (· * hPrecStep p I m x) (sec4l_hPrecStep_algebraMap p I m s)).trans h2.symm))

/-- The precision step of the complexes `J_{p,m+1}(P, I) → J_{p,m}(P, I)`, coefficientwise. -/
private theorem sec4l_exists_precStep (m : ℕ) :
    ∃ φ : hPrecComplex p I (m + 1) ⟶ hPrecComplex p I m,
      ∀ (r : ℕ) (x : (hPrecComplex p I (m + 1)).X r) (J : Fin r ↪o Fin e),
        φ.f r x J = hPrecStep p I m (x J) :=
  ⟨sec4l_jacksonMap (jacksonHPrec_commute p I (m + 1)) (jacksonHPrec_commute p I m)
    (sec4l_hPrecStepLin p I m) (fun i x ↦ sec4l_hPrecStep_jackson p I m i x), fun _ _ _ ↦ rfl⟩

variable {e' : ℕ}

private theorem sec4l_envelopeHPrecMap_val (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

/-- The precision step commutes with the maps of Lemma 4.1.5 induced by a polynomial factor
inclusion. -/
private theorem sec4l_hPrecStep_envelopeHPrecMap (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I (m + 1)) :
    hPrecStep p I' m (envelopeHPrecMap p I ι I' hI (m + 1) x) =
      envelopeHPrecMap p I ι I' hI m (hPrecStep p I m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4l_hPrecStep_val p I' m _ a _
      (sec4l_envelopeHPrecMap_val p I ι I' hI (m + 1) x a y hy.symm),
    sec4l_envelopeHPrecMap_val p I ι I' hI m _ a y (sec4l_hPrecStep_val p I m x a y hy.symm)]

/-- Coefficientwise precision steps commute with the exterior maps of Lemma 4.1.8. -/
private theorem sec4l_precStep_face (ι : Fin e ↪o Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (φ : hPrecComplex p I (m + 1) ⟶ hPrecComplex p I m)
    (φ' : hPrecComplex p I' (m + 1) ⟶ hPrecComplex p I' m)
    (hφ : ∀ (r : ℕ) (x : (hPrecComplex p I (m + 1)).X r) (J : Fin r ↪o Fin e),
      φ.f r x J = hPrecStep p I m (x J))
    (hφ' : ∀ (r : ℕ) (x : (hPrecComplex p I' (m + 1)).X r) (J : Fin r ↪o Fin e'),
      φ'.f r x J = hPrecStep p I' m (x J)) :
    faceHPrec p I ι I' (m + 1) hI ≫ φ' = φ ≫ faceHPrec p I ι I' m hI := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  change φ'.f r ((faceHPrec p I ι I' (m + 1) hI).f r x) K =
    (faceHPrec p I ι I' m hI).f r (φ.f r x) K
  rw [hφ']
  by_cases hK : ∃ J : Fin r ↪o Fin e, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' (m + 1) hI).1 r x J, (faceHPrec_spec p I ι I' m hI).1 r _ J, hφ,
      sec4l_hPrecStep_envelopeHPrecMap]
  · rw [(faceHPrec_spec p I ι I' (m + 1) hI).2 r x K (fun J hJ ↦ hK ⟨J, hJ⟩),
      (faceHPrec_spec p I ι I' m hI).2 r _ K (fun J hJ ↦ hK ⟨J, hJ⟩), map_zero]

end Sec4lPrecStep

/-! ### Primewise face comparisons at finite precision -/

section
variable (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ)
local notation "E" => (envelopeHPrec p I m : Type)
local notation "A" => (envelopeAlg p I)

private theorem sw339_35_row_h_zero :
    (algebraMap S E h) ^ m = 0 := by
  rw [← map_pow]
  refine Subtype.ext (funext fun a ↦ ?_)
  change Ideal.Quotient.mk (rectIdeal p A a m) (algebraMap S A (h ^ m)) = 0
  rw [map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem sw339_35_row_kernel (a : ℕ)
    (hs : Function.Surjective (completeToHPrec p I m))
    (hk : RingHom.ker (completeToRect p I a m) = rectIdeal p (envelopeComplete p I) a m) :
    RingHom.ker (hPrecToRect p I m a) = Ideal.span {(p.val : E) ^ a} := by
  rw [← Ideal.map_comap_of_surjective _ hs (RingHom.ker (hPrecToRect p I m a)),
    RingHom.comap_ker]
  change (RingHom.ker (completeToRect p I a m)).map (completeToHPrec p I m) = _
  rw [hk, rectIdeal, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, map_pow, map_natCast,
    completeToHPrec_algebraMap, sw339_35_row_h_zero]
  rw [Set.pair_comm, Ideal.span_insert_zero]

/-- The rectangular residue kernels give completeness for the cofinal `(p, h)` filtration. -/
private theorem sw339_35_row_complete
    (hk : ∀ a, RingHom.ker (hPrecToRect p I m a) = Ideal.span {(p.val : E) ^ a}) :
    IsAdicComplete (phIdeal p S) E := by
  rw [← (IsAdicComplete.map_algebraMap_iff (phIdeal p S) E :
    IsAdicComplete ((phIdeal p S).map (algebraMap S E)) E ↔ IsAdicComplete (phIdeal p S) E)]
  have hmap : (phIdeal p S).map (algebraMap S E) = phIdeal p E := by
    rw [phIdeal, phIdeal, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hmap]
  let J := phIdeal p E
  let K : ℕ → Ideal E := fun a ↦ RingHom.ker (hPrecToRect p I m a)
  have hJ : J = Ideal.span {(p.val : E)} ⊔ Ideal.span {algebraMap S E h} :=
    Ideal.span_insert _ _
  have hlo (a : ℕ) : K a ≤ J ^ a := by
    rw [show K a = _ from hk a, ← Ideal.span_singleton_pow, hJ]
    exact Ideal.pow_right_mono le_sup_left _
  have hhi (a : ℕ) : J ^ (a + m) ≤ K a := by
    rw [show K a = _ from hk a, hJ]
    refine (Ideal.sup_pow_add_le_pow_sup_pow (I := Ideal.span {(p.val : E)})
      (J := Ideal.span {algebraMap S E h}) (n := a) (m := m)).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, sw339_35_row_h_zero,
      Ideal.span_singleton_zero, sup_bot_eq]
  have htest (a : ℕ) (x y : E) :
      x ≡ y [SMOD (K a : Submodule E E)] ↔ x.val a = y.val a := by
    have e : (hPrecToRect p I m a) (x - y) = (hPrecToRect p I m a) x - (hPrecToRect p I m a) y :=
      (hPrecToRect p I m a).map_sub x y
    exact SModEq.sub_mem.trans ((RingHom.mem_ker).trans (e ▸ sub_eq_zero))
  change IsAdicComplete J E
  rw [isAdicComplete_iff]
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro x hx
    refine Subtype.ext (funext fun a ↦ (htest a x 0).mp ?_)
    apply SModEq.mono (hhi a)
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hx (a + m)
  · intro f hf
    have he {a b : ℕ} (hab : a ≤ b) : (f (a + m)).val a = (f (b + m)).val a := by
      apply (htest a _ _).mp
      apply SModEq.mono (hhi a)
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hf (Nat.add_le_add_right hab m)
    let G := rectSystem p A m
    let L : E :=
      ⟨fun a ↦ (f (a + m)).val a, TauCeti.mem_ringTowerLimit.mpr fun a ↦
        (G.compat (f (a + 1 + m)) (Nat.le_succ a)).trans (he (Nat.le_succ a)).symm⟩
    refine ⟨L, fun a ↦ ?_⟩
    apply (hf (Nat.le_add_right a m)).trans
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact SModEq.mono (hlo a) ((htest a _ _).mpr rfl)

private theorem sw339_35_row_killed (r : ℕ) (x : (hPrecComplex p I m).X r) :
    (h ^ m : S) • x = 0 := by
  funext J
  change (h ^ m : S) • x J = 0
  rw [Algebra.smul_def, map_pow, sw339_35_row_h_zero, zero_mul]

private theorem sw339_35_row_term_complete (r : ℕ) (hc : IsAdicComplete (phIdeal p S) E) :
    IsAdicComplete (phIdeal p S) ((hPrecComplex p I m).X r) := by
  classical
  let J := phIdeal p S
  let W := Fin r ↪o Fin e
  let D := AdicCompletion.piEquivOfFintype J (fun _ : W ↦ E)
  have hD (x : W → E) (i : W) :
      D (AdicCompletion.of J (W → E) x) i = AdicCompletion.of J E (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of J (LinearMap.proj i : (W → E) →ₗ[S] E) x
  change IsAdicComplete J (W → E)
  apply AdicCompletion.of_bijective_iff.mp
  let h : Function.Bijective (AdicCompletion.of J E) := AdicCompletion.of_bijective_iff.mpr hc
  constructor
  · intro x y hxy
    funext i
    apply h.1
    rw [← hD, ← hD, hxy]
  · intro z
    choose x hx using fun i ↦ h.2 (D z i)
    exact ⟨x, D.injective (funext fun i ↦ (hD x i).trans (hx i))⟩

end

section
variable (m : ℕ)

private theorem sw339_35_isIso_toSmUnitC (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hh : ∀ r (x : K.X r), (h ^ m : S) • x = 0) :
    IsIso (toSmUnitC m K) := by
  have hcomp (r : ℕ) : IsIso ((toSmUnitC m K).f r) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let M := K.X r
    let J : Ideal S := Ideal.span {h ^ m}
    have hbot : (J • (⊤ : Submodule S M)) = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro s hs x _
      rw [Submodule.mem_bot]
      rw [Ideal.mem_span_singleton] at hs
      obtain ⟨c, rfl⟩ := hs
      rw [mul_comm, mul_smul, hh r x, smul_zero]
    let e : Sm m ⊗[S] M ≃ₗ[S] M :=
      (TensorProduct.quotTensorEquivQuotSMul M J).trans
        ((Submodule.quotEquivOfEq _ ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
    have he (x : M) : e ((toSmUnitC m K).f r x) = x := by
      change (Submodule.quotEquivOfEqBot ⊥ rfl)
        ((Submodule.quotEquivOfEq _ ⊥ hbot)
          ((TensorProduct.quotTensorEquivQuotSMul M J) ((1 : S ⧸ J) ⊗ₜ[S] x))) = x
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk]
      rfl
    have hu : ⇑((toSmUnitC m K).f r) = ⇑e.symm := funext fun x ↦
      e.injective ((he x).trans (e.apply_symm_apply x).symm)
    exact hu ▸ e.symm.bijective
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sw339_35_toSmUnitC_natural {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L) :
    toSmUnitC m K ≫ (resC m).map ((toSmC m).map f) = f ≫ toSmUnitC m L := by
  ext r : 1
  exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality (f.f r)).symm

variable (p : Nat.Primes)
local notation "P" => (Functor.mapHomologicalComplex (phCompletion p) (ComplexShape.up ℕ))
local notation "restrictP" => (Functor.mapHomologicalComplex (ModuleCat.restrictScalars
    (algebraMap S (AdicCompletion (phIdeal p S) S))) (ComplexShape.up ℕ))

private def sw339_35_phUnit (K : CochainComplex (ModuleCat.{0} S) ℕ) : K ⟶ (restrictP).obj ((P).obj K) where
  f r := ModuleCat.ofHom (X := K.X r) (Y := ((restrictP).obj ((P).obj K)).X r)
    (AdicCompletion.of (phIdeal p S) (K.X r))
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (AdicCompletion.map_of _ _ x).symm)

private theorem sw339_35_phUnit_natural {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L) :
    sw339_35_phUnit p K ≫ (restrictP).map ((P).map f) = f ≫ sw339_35_phUnit p L := by
  ext r : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.map_of _ _ x)

private theorem sw339_35_phUnit_isIso (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hc : ∀ r, IsAdicComplete (phIdeal p S) (K.X r)) :
    IsIso (sw339_35_phUnit p K) := by
  have (r : ℕ) : IsIso ((sw339_35_phUnit p K).f r) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (AdicCompletion.of_bijective_iff.mpr (hc r))
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sw339_35_quasiIso_toSmC {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L)
    (hk : IsIso (toSmUnitC m K)) (hl : IsIso (toSmUnitC m L))
    (hf : QuasiIso f) : QuasiIso ((toSmC m).map f) := by
  have hres : QuasiIso ((resC m).map ((toSmC m).map f)) := by
    rw [← quasiIso_iff_comp_left (toSmUnitC m K) _, sw339_35_toSmUnitC_natural]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap S (Sm m)))).1 hres

/-- On the graph terms, the scalar-extension and completion units are isomorphisms. The
quasi-isomorphism after completion thus gives one after extension to `S_m`. -/
private theorem sw339_35_quasiIso_prime_from_completion {K L : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : K ⟶ L) (hk : IsIso (toSmUnitC m K)) (hl : IsIso (toSmUnitC m L))
    (hK : ∀ r, IsAdicComplete (phIdeal p S) (K.X r))
    (hL : ∀ r, IsAdicComplete (phIdeal p S) (L.X r))
    (hf : IsIso ((overApMod p m).map f)) : QuasiIso ((toSmC m).map f) := by
  have hq : QuasiIso ((P).map ((resC m).map ((toSmC m).map f))) := by
    have hf' : IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap
        ((P).map ((resC m).map ((toSmC m).map f))) ComplexShape.embeddingUpNat)) := hf
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff] at hf'
  have hq' : QuasiIso ((restrictP).map ((P).map ((resC m).map ((toSmC m).map f)))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have hK' := sw339_35_phUnit_isIso p K hK
  have hL' := sw339_35_phUnit_isIso p L hL
  have hnat : (sw339_35_phUnit p K ≫ (restrictP).map ((P).map (toSmUnitC m K))) ≫
      (restrictP).map ((P).map ((resC m).map ((toSmC m).map f))) =
      f ≫ (sw339_35_phUnit p L ≫ (restrictP).map ((P).map (toSmUnitC m L))) := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sw339_35_toSmUnitC_natural,
      Functor.map_comp, Functor.map_comp, ← Category.assoc, sw339_35_phUnit_natural,
      Category.assoc]
  apply sw339_35_quasiIso_toSmC m f hk hl
  rw [← quasiIso_iff_comp_right _ (sw339_35_phUnit p L ≫ (restrictP).map ((P).map (toSmUnitC m L))), ← hnat]
  infer_instance

private theorem sw339_35_prime_term_complete (Ch : Choices) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (r : ℕ) :
    IsAdicComplete (phIdeal p S) ((primeComplex Ch p m σ hσ).X r) := by
  let I := idealAt Ch p σ hσ
  obtain ⟨_, v, hgen, _, hh, hph⟩ := idealAt_regular Ch p σ hσ
  have hs := (envelope_quotient_h_of_koszul p I v hgen hh hph m).1
  exact sw339_35_row_term_complete p I m r
    (sw339_35_row_complete p I m fun a ↦ sw339_35_row_kernel p I m a hs
      (envelope_quotient_rect_of_koszul p I v hgen hh hph a m).2)

private theorem sw339_35_quasiIso_prime_face (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) (e : last.obj τ = last.obj σ)
    (he : last.map ι = eqToHom e) :
    QuasiIso ((toSmC m).map (faceHPrecStr Ch p m ι hσ)) := by
  let hτ := specialNonempty_face ι hσ
  exact sw339_35_quasiIso_prime_from_completion m p _
    (sw339_35_isIso_toSmUnitC m _ (sw339_35_row_killed p (idealAt Ch p τ hτ) m))
    (sw339_35_isIso_toSmUnitC m _ (sw339_35_row_killed p (idealAt Ch p σ hσ) m))
    (sw339_35_prime_term_complete m p Ch τ hτ) (sw339_35_prime_term_complete m p Ch σ hσ)
    (quasiIso_faceHPrecStr_of_last Ch p m ι hσ e he)
end

section
variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ
local notation "PD" => (Discrete Nat.Primes ⥤ C)
local notation "Lim" => (Functor.mapHomologicalComplex
  (lim : (Discrete Nat.Primes ⥤ C) ⥤ C) (ComplexShape.up ℕ))

/-- View a family of primewise complexes as a complex of diagrams over the discrete primes. -/
private def sw339_35_primeFamily (K : Nat.Primes → CC) : CochainComplex PD ℕ where
  X n := Discrete.functor fun p ↦ (K p).X n
  d i j := Discrete.natTrans fun p ↦ (K p.as).d i j
  shape i j hij := NatTrans.ext (funext fun p ↦ (K p.as).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun p ↦ (K p.as).d_comp_d i j k)

private def sw339_35_primeFamilyMap {K L : Nat.Primes → CC} (g : ∀ p, K p ⟶ L p) :
    sw339_35_primeFamily m K ⟶ sw339_35_primeFamily m L where
  f i := Discrete.natTrans fun p ↦ (g p.as).f i
  comm' i j _ := NatTrans.ext (funext fun p ↦ (g p.as).comm i j)

/-- The degreewise product computes the limit of the complex of discrete diagrams. -/
private def sw339_35_primeFamilyComparison (K : Nat.Primes → CC) :
    ∏ᶜ K ⟶ (Lim).obj (sw339_35_primeFamily m K) where
  f i := piComparison (HomologicalComplex.eval C (.up ℕ) i) K
  comm' i j _ := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    change piComparison (HomologicalComplex.eval C (.up ℕ) i) K ≫
      limMap ((sw339_35_primeFamily m K).d i j) ≫ limit.π ((sw339_35_primeFamily m K).X j) ⟨p⟩ =
      (∏ᶜ K).d i j ≫ piComparison (HomologicalComplex.eval C (.up ℕ) j) K ≫
        limit.π ((sw339_35_primeFamily m K).X j) ⟨p⟩
    have hi : piComparison (HomologicalComplex.eval C (.up ℕ) i) K ≫
        limit.π ((sw339_35_primeFamily m K).X i) ⟨p⟩ = (Pi.π K p).f i :=
      piComparison_comp_π (HomologicalComplex.eval C (.up ℕ) i) K p
    have hj : piComparison (HomologicalComplex.eval C (.up ℕ) j) K ≫
        limit.π ((sw339_35_primeFamily m K).X j) ⟨p⟩ = (Pi.π K p).f j :=
      piComparison_comp_π (HomologicalComplex.eval C (.up ℕ) j) K p
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun q ↦
      piComparison (HomologicalComplex.eval C (.up ℕ) i) K ≫ q)
        (limMap_π ((sw339_35_primeFamily m K).d i j) ⟨p⟩)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (K p).d i j) hi).trans
        (((Pi.π K p).comm i j).trans (congrArg ((∏ᶜ K).d i j ≫ ·) hj.symm)))))

private theorem sw339_35_primeFamilyComparison_naturality {K L : Nat.Primes → CC}
    (g : ∀ p, K p ⟶ L p) :
    Limits.Pi.map g ≫ sw339_35_primeFamilyComparison m L =
      sw339_35_primeFamilyComparison m K ≫ (Lim).map (sw339_35_primeFamilyMap m g) := by
  let f := sw339_35_primeFamilyMap m g
  refine HomologicalComplex.hom_ext _ _ fun i ↦ Pi.hom_ext _ _ fun p ↦ ?_
  change ((Limits.Pi.map g).f i ≫ piComparison (HomologicalComplex.eval C (.up ℕ) i) L) ≫
      limit.π ((sw339_35_primeFamily m L).X i) ⟨p⟩ =
    (piComparison (HomologicalComplex.eval C (.up ℕ) i) K ≫ limMap (f.f i)) ≫
      limit.π ((sw339_35_primeFamily m L).X i) ⟨p⟩
  have hK : piComparison (HomologicalComplex.eval C (.up ℕ) i) K ≫
      limit.π ((sw339_35_primeFamily m K).X i) ⟨p⟩ = (Pi.π K p).f i :=
    piComparison_comp_π (HomologicalComplex.eval C (.up ℕ) i) K p
  have hL : piComparison (HomologicalComplex.eval C (.up ℕ) i) L ≫
      limit.π ((sw339_35_primeFamily m L).X i) ⟨p⟩ = (Pi.π L p).f i :=
    piComparison_comp_π (HomologicalComplex.eval C (.up ℕ) i) L p
  have hleft := (Category.assoc ((Limits.Pi.map g).f i)
    (piComparison (HomologicalComplex.eval C (.up ℕ) i) L)
    (limit.π ((sw339_35_primeFamily m L).X i) ⟨p⟩)).trans (congrArg (_ ≫ ·) hL)
  have hmap : (Limits.Pi.map g).f i ≫ (Pi.π L p).f i = (Pi.π K p).f i ≫ (g p).f i :=
    congrArg (fun a ↦ a.f i) (Limits.Pi.map_π g p)
  have hright := (Category.assoc (piComparison (HomologicalComplex.eval C (.up ℕ) i) K)
    (limMap (f.f i)) (limit.π ((sw339_35_primeFamily m L).X i) ⟨p⟩)).trans
    ((congrArg (_ ≫ ·) (limMap_π (f.f i) ⟨p⟩)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (g p).f i) hK)))
  exact hleft.trans (hmap.trans hright.symm)

/-- Products of modules are exact, so primewise quasi-isomorphisms give a product
quasi-isomorphism. -/
private theorem sw339_35_quasiIso_pi_map {K L : Nat.Primes → CC}
    (g : ∀ p, K p ⟶ L p) (hg : ∀ p, QuasiIso (g p)) :
    QuasiIso (Limits.Pi.map g) := by
  let f := sw339_35_primeFamilyMap m g
  have hf : QuasiIso f := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    suffices ∀ p, IsIso ((HomologicalComplex.homologyMap f i).app p) from NatIso.isIso_of_isIso_app _
    intro p
    let U := (evaluation (Discrete Nat.Primes) C).obj p
    have hq : QuasiIsoAt ((U.mapHomologicalComplex (.up ℕ)).map f) i := (hg p.as).quasiIsoAt i
    have hiso : IsIso ((U.mapShortComplex ⋙ ShortComplex.homologyFunctor C).map
      ((HomologicalComplex.shortComplexFunctor PD (.up ℕ) i).map f)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ i).mp hq
    let e := ShortComplex.homologyFunctorIso U
    have he := e.hom.naturality ((HomologicalComplex.shortComplexFunctor PD (.up ℕ) i).map f)
    exact IsIso.of_isIso_fac_left he.symm
  have : (lim : PD ⥤ C).Additive :=
    { map_add := by
        intro X Y f g
        refine limit.hom_ext fun p ↦ ?_
        change limMap (f + g) ≫ limit.π Y p = (limMap f + limMap g) ≫ limit.π Y p
        rw [Preadditive.add_comp, limMap_π, limMap_π, limMap_π, NatTrans.app_add, Preadditive.comp_add] }
  have hf' : QuasiIso ((Lim).map f) := HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have hi (A : Nat.Primes → CC) : IsIso (sw339_35_primeFamilyComparison m A) := by
    have (i : ℕ) : IsIso ((sw339_35_primeFamilyComparison m A).f i) :=
      inferInstanceAs (IsIso (piComparison (HomologicalComplex.eval C (.up ℕ) i) A))
    exact HomologicalComplex.Hom.isIso_of_components _
  rw [← quasiIso_iff_comp_right _ (sw339_35_primeFamilyComparison m L),
    sw339_35_primeFamilyComparison_naturality]
  infer_instance

private theorem sw339_35_quasiIso_biprod {A A' B B' : CC}
    (a : A ⟶ A') (b : B ⟶ B') (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (biprod.map a b) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C (.up ℕ) i
  have : IsIso (H.map a) := (quasiIsoAt_iff_isIso_homologyMap a i).mp (ha.quasiIsoAt i)
  have : IsIso (H.map b) := (quasiIsoAt_iff_isIso_homologyMap b i).mp (hb.quasiIsoAt i)
  have : H.Additive := inferInstanceAs ((HomologicalComplex.homologyFunctor C (.up ℕ) i).Additive)
  have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have hi (X Y : CC) : IsIso (Functor.biprodComparison H X Y) := by
    have : PreservesBinaryBiproduct X Y H := inferInstance
    exact inferInstanceAs (IsIso (H.mapBiprod X Y).hom)
  have h : H.map (biprod.map a b) ≫ Functor.biprodComparison H A' B' =
      Functor.biprodComparison H A B ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext
    · simp only [Category.assoc, Functor.biprodComparison_fst, Functor.biprodComparison_fst_assoc,
        biprod.map_fst, ← H.map_comp]
    · simp only [Category.assoc, Functor.biprodComparison_snd, Functor.biprodComparison_snd_assoc,
        biprod.map_snd, ← H.map_comp]
  have := hi A B
  have := hi A' B'
  have : IsIso (biprod.map (H.map a) (H.map b)) :=
    inferInstanceAs (IsIso (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).hom)
  have : IsIso (H.map (biprod.map a b) ≫ Functor.biprodComparison H A' B') := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (biprod.map a b)) (Functor.biprodComparison H A' B')

private theorem sw339_35_isIso_shifted_cone_map
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (v₁ : K₁ ⟶ L₁) (v₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : v₁ ≫ b = a ≫ v₂)
    (ha : QuasiIso a) (hb : IsIso b) :
    IsIso (DerivedCategory.Q.map ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).map
      (CochainComplex.mappingCone.map v₁ v₂ a b w))) := by
  let g := CochainComplex.mappingCone.map v₁ v₂ a b w
  have h₁ : IsIso (DerivedCategory.Q.map a) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact ha
  have h₂ : IsIso (DerivedCategory.Q.map b) := inferInstance
  have : IsIso (DerivedCategory.Q.map g) :=
    Pretriangulated.isIso₃_of_isIso₁₂
      (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap v₁ v₂ a b w))
      (DerivedCategory.mappingCone_triangle_distinguished v₁)
      (DerivedCategory.mappingCone_triangle_distinguished v₂) h₁ h₂
  have h := (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.naturality g
  have hs : IsIso ((DerivedCategory.Q ⋙ CategoryTheory.shiftFunctor
      (DerivedCategory C) (-1 : ℤ)).map g) :=
    inferInstanceAs (IsIso ((CategoryTheory.shiftFunctor (DerivedCategory C) (-1 : ℤ)).map
      (DerivedCategory.Q.map g)))
  have hh : IsIso ((CategoryTheory.shiftFunctor _ (-1 : ℤ) ⋙ DerivedCategory.Q).map g ≫
      (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone v₂)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right ((CategoryTheory.shiftFunctor _ (-1 : ℤ) ⋙ DerivedCategory.Q).map g)
    ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone v₂))

end

/-! ### Lemma 4.2.11: the complex at the last object -/

section LastObject

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.16). `L_m(R, g) = q-Ω^•_{R,g}/hᵐ q-Ω^•_{R,g}`, the
reduction modulo `hᵐ` of the completed Aomoto–Jackson complex of a chart, as `S_m ⊗_S (−)`. -/
@[expose] def lComplex {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (toSmC m).obj g.complex

section LastTaylor

open KaehlerDifferential

private theorem last_rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

/-- Base change of the étale chart gives an exact basis of differentials modulo `hᵐ`.
Flatness over the integers also makes localization at `m!` injective. -/
private theorem last_basis {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ b : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]),
      (∀ i, b i = KaehlerDifferential.D (Sm m) (Rm R m)
        (rmMk R m (g.map (MvPolynomial.X i)))) ∧
      Module.Flat ℤ (Rm R m) ∧ Function.Injective (rmLocOf R m) := by
  let P := MvPolynomial (Fin d) S
  let B := Rm R m
  let : Algebra P R := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P R := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P R := g.etale.toAlgebra
  let : Algebra R B := (rmMk R m).toRingHom.toAlgebra
  let : IsScalarTower S R B := IsScalarTower.of_algHom (rmMk R m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) R B := last_rm_pushout R m rfl
  let : Algebra.Smooth S R := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) R B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  have : Module.IsTorsionFree ℤ B := inferInstance
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P R
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange R).map e
  have hb (i : Fin d) : b i = KaehlerDifferential.D S R (g.map (MvPolynomial.X i)) := by
    apply e.symm.injective
    simp only [b, Module.Basis.map_apply, e.symm_apply_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, e]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      S P R (MvPolynomial.X i)).symm
  refine ⟨(b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) R B), ?_,
    inferInstance, ?_⟩
  · intro i
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
    rfl
  · apply IsLocalization.injective (M := Submonoid.powers ((m.factorial : ℕ) : B))
    rw [Submonoid.powers_le]
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    exact (smul_right_injective B (show (m.factorial : ℤ) ≠ 0 by
      exact_mod_cast Nat.factorial_ne_zero m)) (by
      change (m.factorial : ℤ) • x = (m.factorial : ℤ) • (0 : B)
      rw [smul_zero, zsmul_eq_mul, Int.cast_natCast]
      exact hx)

variable {d : ℕ}

private def last_wedgeBasis {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) :
    Module.Basis (Fin p ↪o Fin d) A (⋀[A]^p M) :=
  (B.exteriorPower p).reindex Set.powersetCard.ofFinEmbEquiv.symm

private theorem last_wedgeBasis_apply {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) :
    last_wedgeBasis B p I = exteriorPower.ιMulti A p (fun i => B (I i)) := by
  simp only [last_wedgeBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
    Function.comp_def]

private theorem last_wedgeBasis_repr {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) (v : Fin p → M) :
    (last_wedgeBasis B p).repr (exteriorPower.ιMulti A p v) I =
      (Matrix.of fun i j => B.coord (I j) (v i)).det := by
  simp only [last_wedgeBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply]

private theorem last_deRham_coord_summand {C A : Type} [CommRing C] [CommRing A] [Algebra C A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄C])) (hB : ∀ i, B i = D C A (t i))
    (p : ℕ) (K : Fin p ↪o Fin d) (J : Fin (p+1) ↪o Fin d) (x : A) :
    (last_wedgeBasis B (p+1)).repr (deRhamDifferential (A := C) p (x • last_wedgeBasis B p K)) J =
      ∑ j, (-1 : ℤ) ^ j.val •
        B.coord (J j) (D C A ((last_wedgeBasis B p).repr (x • last_wedgeBasis B p K)
          (j.succAboveOrderEmb.trans J))) := by
  classical
  let c : Fin (p+1) → A := Fin.cons x (fun i => t (K i))
  have hd := deRhamDifferential_smul_ιMulti_D (A := C) p c
  simp only [c, Fin.cons_zero, Fin.cons_succ, ← hB, ← last_wedgeBasis_apply] at hd
  rw [hd, last_wedgeBasis_repr, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  let I := j.succAboveOrderEmb.trans J
  have hminor : ((Matrix.of fun i l => B.coord (J l) (D C A (c i))).submatrix Fin.succ j.succAbove).det =
      (last_wedgeBasis B p).repr (last_wedgeBasis B p K) I := by
    rw [last_wedgeBasis_apply B p K, last_wedgeBasis_repr]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, c, Fin.cons_succ, ← hB]
    rfl
  rw [hminor]
  change (-1 : A) ^ j.val * B.coord (J j) (D C A x) * _ =
    (-1 : ℤ) ^ j.val • B.coord (J j) (D C A ((last_wedgeBasis B p).repr (x • last_wedgeBasis B p K) I))
  by_cases e : K = I
  · subst K
    simp [Module.Basis.repr_self, zsmul_eq_mul]
  · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm e), I]

/-- In a basis of exact one-forms the de Rham differential differentiates the coefficients
and inserts the omitted basis element with its exterior sign. -/
private theorem last_deRham_coord {C A : Type} [CommRing C] [CommRing A] [Algebra C A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄C])) (hB : ∀ i, B i = D C A (t i))
    (p : ℕ) (J : Fin (p+1) ↪o Fin d) (w : ⋀[A]^p (Ω[A⁄C])) :
    (last_wedgeBasis B (p+1)).repr (deRhamDifferential (A := C) p w) J =
      ∑ j, (-1 : ℤ) ^ j.val • B.coord (J j)
        (D C A ((last_wedgeBasis B p).repr w (j.succAboveOrderEmb.trans J))) := by
  classical
  conv_lhs => rw [← (last_wedgeBasis B p).sum_repr w]
  simp only [map_sum, Finsupp.finsetSum_apply, last_deRham_coord_summand t B hB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, ← Finsupp.finsetSum_apply, ← map_sum,
    Module.Basis.sum_repr]


private theorem last_partial {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (B : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]))
    (hB : ∀ i, B i = D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X i))))
    (i : Fin d) (x : Rm R m) :
    rmLocOf R m (B.coord i (D (Sm m) (Rm R m) x)) =
      ordPartialLoc g m i (rmLocOf R m x) := by
  let A := Rm R m
  let L := RmLoc R m
  let : Algebra (Sm m) L := ((algebraMap A L).comp (algebraMap (Sm m) A)).toAlgebra
  let : IsScalarTower (Sm m) A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower S (Sm m) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower S (Sm m) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let δ₀ := (ordPartialLoc g m i).compAlgebraMap A
  let δ : Derivation (Sm m) A L := Derivation.mk'
    { toFun := δ₀
      map_add' := map_add δ₀
      map_smul' := fun a b ↦ by
        obtain ⟨s, rfl⟩ := algebraMap_Sm_surjective m a
        rw [RingHom.id_apply, algebraMap_smul]
        exact δ₀.toLinearMap.map_smul s b } δ₀.leibniz
  let q := (Algebra.linearMap A L).comp (B.coord i)
  have he : q = δ.liftKaehlerDifferential := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      hB, Derivation.liftKaehlerDifferential_comp_D]
    change algebraMap A L (if j = i then 1 else 0) =
      ordPartialLoc g m i (coordLoc g m j)
    rw [ordPartialLoc_coord]
    split_ifs <;> simp only [map_one, map_zero]
  exact (LinearMap.congr_fun he (D (Sm m) A x)).trans
    (Derivation.liftKaehlerDifferential_comp_D δ x)

private def last_resPi {R : Type} [CommRing R] [Algebra S R] {m : ℕ} {ι : Type}
    {X : ModuleCat.{0} (Sm m)} (v : ι → (X ⟶ ModuleCat.of (Sm m) (Rm R m))) :
    (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj X ⟶ ModuleCat.of S (ι → RmLoc R m) :=
  letI : Module S X := Module.compHom X (algebraMap S (Sm m))
  ModuleCat.ofHom
    { toFun := fun x i ↦ rmLocOf R m (v i x)
      map_add' := fun x y ↦ funext fun i ↦ by
        let f : X →ₗ[Sm m] Rm R m := (v i).hom
        exact (congrArg (rmLocOf R m) (map_add f x y)).trans (map_add (rmLocOf R m) _ _)
      map_smul' := fun a x ↦ funext fun i ↦ by
        let : IsScalarTower S (Sm m) (Rm R m) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        let f : X →ₗ[Sm m] Rm R m := (v i).hom
        change rmLocOf R m (f (algebraMap S (Sm m) a • (x : X))) =
          a • rmLocOf R m (f (x : X))
        rw [map_smul, algebraMap_smul, map_smul] }

/-- Taking wedge coordinates and localizing intertwines the two ordinary differentials. -/
private theorem last_ordinaryMap {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (B : Module.Basis (Fin d) (Rm R m) (Ω[Rm R m⁄Sm m]))
    (hB : ∀ i, B i = D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X i)))) :
    ∃ u : (resC m).obj (dComplex m R) ⟶ ordinaryFormsLoc g m,
      ∀ r x I, u.f r x I = rmLocOf R m ((last_wedgeBasis B r).repr x I) := by
  let : IsScalarTower S (Sm m) (Rm R m) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u (r : ℕ) : ((resC m).obj (dComplex m R)).X r ⟶ (ordinaryFormsLoc g m).X r :=
    last_resPi (R := R) (m := m) (X := (dComplex m R).X r) fun I : Fin r ↪o Fin d ↦
      ModuleCat.ofHom (((last_wedgeBasis B r).coord I).restrictScalars (Sm m))
  refine ⟨⟨u, ?_⟩, fun _ _ _ ↦ rfl⟩
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  have key (x : ⋀[Rm R m]^i (Ω[Rm R m⁄Sm m])) (J : Fin (i + 1) ↪o Fin d) :
      ADII.jacksonDifferential (fun k ↦ (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m))
        i (fun I ↦ rmLocOf R m ((last_wedgeBasis B i).repr x I)) J =
      rmLocOf R m ((last_wedgeBasis B (i + 1)).repr
        (deRhamDifferential (A := Sm m) i x) J) := by
    rw [last_deRham_coord _ B hB, map_sum]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_zsmul,
      last_partial g m B hB, Derivation.coeFn_coe]
  have hd : (ordinaryFormsLoc g m).d i (i + 1) = ModuleCat.ofHom
      (ADII.jacksonDifferential (fun k ↦ (ordPartialLoc g m k : RmLoc R m →ₗ[S] RmLoc R m))
        i) := by simp only [ordinaryFormsLoc, ADII.jacksonComplex, CochainComplex.of_d]
  rw [hd]
  simp only [resC, dComplex, Functor.mapHomologicalComplex_obj_d, deRhamComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext (key x))

private theorem last_lift {A : Type} [CommRing A]
    {K L T : CochainComplex (ModuleCat.{0} A) ℕ} (u : L ⟶ T) (f : K ⟶ T)
    (hi : ∀ r, Function.Injective (u.f r))
    (hf : ∀ r (x : K.X r), ∃ y, u.f r y = f.f r x) :
    ∃ p : K ⟶ L, ∀ r (x : K.X r), u.f r (p.f r x) = f.f r x := by
  choose p hp using hf
  let q (r : ℕ) : K.X r ⟶ L.X r := ModuleCat.ofHom
    { toFun := p r
      map_add' := fun x y ↦ hi r (by rw [hp, map_add, map_add, hp, hp])
      map_smul' := fun a x ↦ hi r (by rw [hp, map_smul, map_smul, hp]; rfl) }
  have he (r) (x : K.X r) : u.f r (q r x) = f.f r x := hp r x
  have hc (i j : ℕ) : q i ≫ L.d i j = K.d i j ≫ q j := by
    have : Mono (u.f j) := (ModuleCat.mono_iff_injective _).mpr (hi j)
    have he' (r) : q r ≫ u.f r = f.f r := ModuleCat.hom_ext (LinearMap.ext (he r))
    rw [← cancel_mono (u.f j), Category.assoc, Category.assoc, ← u.comm, ← Category.assoc,
      he', he', f.comm]
  exact ⟨⟨q, fun i j _ ↦ hc i j⟩, he⟩

private theorem last_transpose_unique (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (g : K ⟶ (resC m).obj L) :
    ∃! e : (toSmC m).obj K ⟶ L, toSmUnitC m K ≫ (resC m).map e = g := by
  refine ⟨{ f := fun r ↦ ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv
      (K.X r) (L.X r)).symm (g.f r), comm' := ?_ }, ?_, ?_⟩
  · intro i j _
    have h1 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_left_symm
      (K.d i j) (g.f j)
    have h2 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_right_symm
      (g.f i) (L.d i j)
    have h3 : g.f i ≫ (ModuleCat.restrictScalars (algebraMap S (Sm m))).map (L.d i j) =
        K.d i j ≫ g.f j := g.comm i j
    exact (h2.symm.trans (congrArg _ h3)).trans h1
  · ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro e' he'
    ext r : 1
    have h : (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv _ _ (e'.f r) =
        g.f r :=
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).trans
        (HomologicalComplex.congr_hom he' r)
    exact (Equiv.eq_symm_apply _).2 h

private def last_ratUnitWith (m : ℕ) (q : ℚ) :
    𝟭 (CochainComplex (ModuleCat.{0} (Sm m)) ℕ) ⟶ ratCC m where
  app _K :=
    { f := fun _r ↦ ModuleCat.ofHom
        { toFun := fun x ↦ x ⊗ₜ[ℤ] q
          map_add' := fun x y ↦ TensorProduct.add_tmul x y q
          map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x q).symm }
      comm' := fun _ _ _ ↦ rfl }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

private theorem last_commute_inv {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (F : RmLoc R m →ₗ[S] RmLoc R m) (j : Fin d)
    (hF : Commute F (taylorChart g m j)) : Commute F (taylorChartInv g m j) := by
  change Commute F (∑ k ∈ Finset.range m, (1 - taylorChart g m j) ^ k)
  exact Commute.sum_right _ _ _ fun k _ ↦
    ((Commute.one_right _).sub_right hF).pow_right k

private theorem last_taylorSet_mul_inv {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) {r : ℕ} (I : Fin r ↪o Fin d) :
    taylorSet g m I * taylorSetInv g m I = 1 := by
  have hcomm (i j : Fin d) : Commute (taylorChart g m i) (taylorChartInv g m j) :=
    last_commute_inv g m _ j (taylorChart_commute g m i j)
  have hp (l : List (Fin d)) : (l.map (taylorChart g m)).prod *
      (l.map (taylorChartInv g m)).prod = 1 := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (l.map (taylorChart g m)).prod (taylorChartInv g m i) := by
        apply Commute.list_prod_left
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hcomm j i
      rw [mul_assoc, ← mul_assoc (l.map (taylorChart g m)).prod, hc.eq, mul_assoc,
        ih, mul_one]
      exact (taylorChart_inv g m i).1
  rw [taylorSet, taylorSetInv, List.ofFn_comp' (fun k ↦ I k) (taylorChart g m),
    List.ofFn_comp' (fun k ↦ I k) (taylorChartInv g m)]
  exact hp (List.ofFn fun k ↦ I k)

private theorem last_jacksonReduction {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ u : g.complex ⟶ jacksonFormsLoc g m,
      ∀ r x I, u.f r x I = rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I)) := by
  let π : AdicCompletion (hIdeal R) R →ₗ[S] RmLoc R m :=
    (rmLocOf R m).toLinearMap.comp ((AdicCompletion.evalₐ (hIdeal R) m).restrictScalars S).toLinearMap
  let u (r : ℕ) : g.complex.X r ⟶ (jacksonFormsLoc g m).X r :=
    ModuleCat.ofHom (sec4l_coeffWedge (d := d) π r)
  refine ⟨⟨u, ?_⟩, fun _ _ _ ↦ rfl⟩
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  have key (x : (Fin i ↪o Fin d) → AdicCompletion (hIdeal R) R) (J : Fin (i + 1) ↪o Fin d) :
      ADII.jacksonDifferential (jacksonLoc g m) i (fun I ↦ π (x I)) J =
      π (g.differential i x J) := by
    rw [g.differential_apply, map_sum]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact congrArg ((-1 : S) ^ a.val • ·) (jacksonLoc_spec g m _ _)
  have hd : (jacksonFormsLoc g m).d i (i + 1) =
      ModuleCat.ofHom (ADII.jacksonDifferential (jacksonLoc g m) i) := by
    simp only [jacksonFormsLoc, ADII.jacksonComplex, CochainComplex.of_d]
  have he : g.complex.d i (i + 1) = ModuleCat.ofHom (g.differential i) := by
    simp only [Chart.complex, CochainComplex.of_d]
  rw [hd, he]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext (key x))

/-- Apply the inverse Taylor isomorphism to the reduced coefficients, then clear denominators. -/
private theorem last_scaledTaylor {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ t : g.complex ⟶ ordinaryFormsLoc g m,
      ∀ r (x : g.complex.X r) (I : Fin r ↪o Fin d), t.f r x I = (taylorDenom m : RmLoc R m) *
        taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I))) := by
  obtain ⟨v, hv⟩ := last_jacksonReduction g m
  obtain ⟨e, he⟩ := exists_taylorIso g m
  have he' (r : ℕ) (z : (jacksonFormsLoc g m).X r) (I : Fin r ↪o Fin d) :
      e.inv.f r z I = taylorSetInv g m I (z I) := by
    have hbij : Function.Injective (e.hom.f r) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let z' : (ordinaryFormsLoc g m).X r := fun I ↦ taylorSetInv g m I (z I)
    have hz : e.hom.f r z' = z := by
      funext J
      refine (he r z' J).trans ?_
      exact LinearMap.congr_fun (last_taylorSet_mul_inv g m J) (z J)
    have h : e.inv.f r z = z' := hbij (by
      rw [hz, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
      rfl)
    exact congrFun h I
  let t := (taylorDenom m : ℤ) • (v ≫ e.inv)
  have ht (r : ℕ) (x : g.complex.X r) (I : Fin r ↪o Fin d) :
      t.f r x I = (taylorDenom m : RmLoc R m) *
        taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (x I))) := by
    change (taylorDenom m : ℤ) • e.inv.f r (v.f r x) I = _
    rw [he', hv, zsmul_eq_mul, Int.cast_natCast]
  exact ⟨t, ht⟩

open scoped Classical in
/-- Lift the scaled inverse Taylor map through the injective map of ordinary complexes.
The uniform denominator ensures every coordinate has an integral lift. -/
private theorem last_integralTaylor {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) :
    ∃ f : g.complex ⟶ (resC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
          taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b)) →
        f.f r (fun K ↦ if K = I then b else 0) =
          y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ D (Sm m) (Rm R m)
            (rmMk R m (g.map (MvPolynomial.X (I k))))) := by
  classical
  obtain ⟨B, hB, _, hinj⟩ := last_basis g m
  obtain ⟨u, hu⟩ := last_ordinaryMap g m B hB
  obtain ⟨t, ht⟩ := last_scaledTaylor g m
  have hi (r : ℕ) : Function.Injective (u.f r) := by
    intro a b hab
    apply (last_wedgeBasis B r).repr.injective
    ext I
    apply hinj
    exact (hu r a I).symm.trans ((congrFun hab I).trans (hu r b I))
  have hr (r : ℕ) (x : g.complex.X r) : ∃ y, u.f r y = t.f r x := by
    choose y hy using fun I : Fin r ↪o Fin d ↦
      (taylorDenom_clears g m I (AdicCompletion.evalₐ (hIdeal R) m (x I))).2
    let w : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m]) := ∑ I, y I • last_wedgeBasis B r I
    refine ⟨w, funext fun I ↦ (hu r w I).trans ((Eq.trans ?_ (ht r x I).symm))⟩
    simp only [w, map_sum, Finsupp.finsetSum_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hy I).symm
  obtain ⟨f, hf⟩ := last_lift u t hi hr
  refine ⟨f, fun r I b y hy ↦ hi r ((hf r _).trans ?_)⟩
  funext J
  refine (ht r _ J).trans (Eq.trans ?_ (hu r _ J).symm)
  have hW : exteriorPower.ιMulti (Rm R m) r (fun k ↦ D (Sm m) (Rm R m)
      (rmMk R m (g.map (MvPolynomial.X (I k))))) = last_wedgeBasis B r I := by
    rw [last_wedgeBasis_apply]
    exact congrArg _ (funext fun k ↦ (hB (I k)).symm)
  change (taylorDenom m : RmLoc R m) * taylorSetInv g m J
      (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m (if J = I then b else 0))) =
    rmLocOf R m ((last_wedgeBasis B r).repr (y • exteriorPower.ιMulti (Rm R m) r
      (fun k ↦ D (Sm m) (Rm R m) (rmMk R m (g.map (MvPolynomial.X (I k)))))) J)
  rw [hW, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  by_cases hJI : J = I
  · subst J
    rw [ite_eq_left (rfl : I = I), ite_eq_left (rfl : I = I)]
    exact hy.symm
  · have h0 : rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m 0) = 0 :=
      (congrArg (rmLocOf R m) (map_zero (AdicCompletion.evalₐ (hIdeal R) m))).trans
        (map_zero (rmLocOf R m))
    rw [ite_eq_right hJI, ite_eq_right (Ne.symm hJI), h0, map_zero, mul_zero, map_zero]

open scoped Classical in
/-- A cochain map out of the scalar extension is determined by single wedge symbols. -/
private theorem last_symbol_ext {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) {T : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (f k : lComplex m g ⟶ T)
    (hk : ∀ r (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R),
      f.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
      k.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R))) :
    f = k := by
  classical
  apply HomologicalComplex.hom_ext
  intro r
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let z : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R := x
  let b (I : Fin r ↪o Fin d) : g.complex.X r := fun J ↦ if J = I then z I else 0
  have hx : (∑ I, b I) = x := by
    change ∑ I, (fun K ↦ if K = I then z I else 0) = z
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  let u := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.app (g.complex.X r)
  let t (I : Fin r ↪o Fin d) : (lComplex m g).X r := u (b I)
  have h : ∑ I, t I = (u x : (lComplex m g).X r) :=
    (map_sum u.hom b Finset.univ).symm.trans (congrArg u hx)
  refine (congrArg (f.f r).hom h.symm).trans (Eq.trans ?_ (congrArg (k.f r).hom h))
  refine (map_sum (f.f r).hom t Finset.univ).trans
    (Eq.trans ?_ (map_sum (k.f r).hom t Finset.univ).symm)
  exact Finset.sum_congr rfl fun I _ ↦ hk r I (z I)

end LastTaylor

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.12, p. 517 ("on the rational entry use `T_g⁻¹`"). The rational entry of the
term comparison: the cochain map `L_m(R, g) → D_m(R) ⊗ ℚ` sending the form `b dx_I` (`b ∈ R̂`) to
`T_I⁻¹(b̄) · dg(x_{I₁}) ∧ ⋯ ∧ dg(x_{I_r})`. The coefficient `T_I⁻¹(b̄)` is written `c_m⁻¹ · y` with
`y` integral and `c_m = taylorDenom m` of (4.2.19) (`taylorDenom_clears`). -/
theorem exists_taylorEvalQ {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : lComplex m g ⟶ (ratCC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
            taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) →
          φ.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
              (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
            ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
                (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ]
              ((taylorDenom m : ℚ)⁻¹)) := by
  obtain ⟨f, hf⟩ := last_integralTaylor g m
  obtain ⟨p, hp, _⟩ := last_transpose_unique m _ _ f
  let φ := p ≫ (last_ratUnitWith m (taylorDenom m : ℚ)⁻¹).app (dComplex m R)
  have hφ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m)
      (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) * taylorSetInv g m I
        (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b))) :
      φ.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
          (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
        ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
          (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ]
            ((taylorDenom m : ℚ)⁻¹)) := by
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.congr_hom hp r)) (fun K ↦ if K = I then b else 0)
    change p.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
      f.f r (fun K ↦ if K = I then b else 0) at he
    exact congrArg (fun z : (dComplex m R).X r ↦ z ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))
      (he.trans (hf r I b y hy))
  refine ⟨φ, hφ, fun ψ hψ ↦ last_symbol_ext g m ψ φ fun r I b ↦ ?_⟩
  obtain ⟨y, hy⟩ := (taylorDenom_clears g m I (AdicCompletion.evalₐ (hIdeal R) m b)).2
  exact (hψ r I b y hy.symm).trans (hφ r I b y hy.symm).symm

/-- Paper: Complete Lemma A.4.2.12, p. 517. The rational entry `T_g⁻¹ : L_m(R, g) → D_m(R) ⊗ ℚ`. -/
def taylorEvalQ {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    lComplex m g ⟶ (ratCC m).obj (dComplex m R) :=
  (exists_taylorEvalQ m g).exists.choose

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.12, p. 517. `taylorEvalQ` applies `T_I⁻¹` and evaluates the wedge. -/
theorem taylorEvalQ_spec {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) (r : ℕ)
    (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m)
    (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) *
      taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m))) :
    (taylorEvalQ m g).f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
      ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
          (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ]
        ((taylorDenom m : ℚ)⁻¹)) :=
  (exists_taylorEvalQ m g).exists.choose_spec r I b y hy

/-- Paper: Complete Lemma A.4.2.12, p. 517. Every face inclusion inducing the identity on the last algebra
acts by an equivalence on the arithmetic fibers (4.2.14). -/
theorem isIso_faceFiber_of_last (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) (e : last.obj τ = last.obj σ)
    (he : last.map ι = eqToHom e) :
    IsIso (DerivedCategory.Q.map (faceFiber m Ch ι hσ)) := by
  have hLast : IsIso (last.map ι) := he ▸ inferInstanceAs (IsIso (eqToHom e))
  have hw : IsIso (faceW m ι) := by
    change IsIso ((ratCC m).map (Limits.Pi.map fun p ↦ (dpFunctor m p).map (last.map ι)))
    infer_instance
  have hSource : QuasiIso (faceSource m Ch ι hσ) :=
    sw339_35_quasiIso_biprod m _ _ inferInstance
      (sw339_35_quasiIso_pi_map m _ fun p ↦ sw339_35_quasiIso_prime_face m p Ch ι hσ e he)
  have hSourceZ : QuasiIso ((extZ m).map (faceSource m Ch ι hσ)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).2 hSource
  exact sw339_35_isIso_shifted_cone_map m _ _ _ _ (fiberMap_face m Ch ι hσ) hSourceZ
    (Functor.map_isIso (extZ m) (faceW m ι))

end LastObject

/-! ### Lemma 4.2.8: compatibility with reduction from `m + 1` to `m` -/

section PrimePrecision

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.9, p. 514, with Definition 4.1.4, p. 40. The transition
`J_{p,m+1}(P_σ, I_σ) → J_{p,m}(P_σ, I_σ)`, applying `hPrecStep : E_{p,m+1} → E_{p,m}` to the
coefficient of each wedge. -/
theorem exists_primeStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! φ : primeComplex Ch p (m + 1) σ hσ ⟶ primeComplex Ch p m σ hσ,
      ∀ (r : ℕ) (x : (primeComplex Ch p (m + 1) σ hσ).X r) (J : Fin r ↪o Fin (vars Ch σ hσ)),
        φ.f r x J = hPrecStep p (idealAt Ch p σ hσ) m (x J) := by
  obtain ⟨φ, hφ⟩ := sec4l_exists_precStep p (idealAt Ch p σ hσ) m
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact funext fun J ↦ (hψ r x J).trans (hφ r x J).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514. The precision step of primewise graph complexes. -/
def primeStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    primeComplex Ch p (m + 1) σ hσ ⟶ primeComplex Ch p m σ hσ :=
  (exists_primeStep Ch p m σ hσ).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `primeStep` applies `hPrecStep` coefficientwise. -/
theorem primeStep_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (r : ℕ)
    (x : (primeComplex Ch p (m + 1) σ hσ).X r) (J : Fin r ↪o Fin (vars Ch σ hσ)) :
    (primeStep Ch p m σ hσ).f r x J = hPrecStep p (idealAt Ch p σ hσ) m (x J) :=
  (exists_primeStep Ch p m σ hσ).exists.choose_spec r x J

/-- Paper: Complete Lemma A.4.2.9, p. 514, with display (A.4.2.5). The precision steps commute with the face
maps of graphs. -/
theorem primeStep_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p (m + 1) ι hσ ≫ primeStep Ch p m σ hσ =
      primeStep Ch p m τ (specialNonempty_face ι hσ) ≫ faceHPrecStr Ch p m ι hσ :=
  sec4l_precStep_face p _ (faceVars Ch ι hσ) _ (idealAt_face Ch p ι hσ) m _ _
    (primeStep_spec Ch p m τ (specialNonempty_face ι hσ)) (primeStep_spec Ch p m σ hσ)

end PrimePrecision

/-! ### Change of precision -/

section Precision

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.11, p. 516. Extension by zero commutes with restriction of scalars along
`S_{m+1} → S_m`: in each degree `n ≥ 0` both sides are the restriction of the term in degree
`n`, and both vanish in negative degrees. -/
theorem exists_extResIso (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    ∃ e : (extZ (m + 1)).obj ((resStepN m).obj Y) ≅ (resStepZ m).obj ((extZ m).obj Y),
      ∀ n : ℕ, e.hom.f (n : ℤ) =
        (((resStepN m).obj Y).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫
          (ModuleCat.restrictScalars (smStep m)).map
            ((Y.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv) :=
  ⟨sec4l_extendMapIso ComplexShape.embeddingUpNat (ModuleCat.restrictScalars (smStep m)) Y,
    fun _ ↦ sec4l_extendMapIso_hom_f ComplexShape.embeddingUpNat _ Y rfl⟩

/-- Paper: Complete Lemma A.4.2.11, p. 516. The identification `ext(res Y) ≅ res(ext Y)`. -/
def extResIso (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    (extZ (m + 1)).obj ((resStepN m).obj Y) ≅ (resStepZ m).obj ((extZ m).obj Y) :=
  (exists_extResIso m Y).choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `extResIso` is the identity on the terms of nonnegative degree. -/
theorem extResIso_hom_f (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (n : ℕ) :
    (extResIso m Y).hom.f (n : ℤ) =
      (((resStepN m).obj Y).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫
        (ModuleCat.restrictScalars (smStep m)).map
          ((Y.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv) :=
  (exists_extResIso m Y).choose_spec n

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("the section and the Taylor maps commute with reduction").
The reduction `L_{m+1}(R, g) → L_m(R, g)` of `ℤ`-indexed complexes over `S_{m+1} → S_m`. -/
@[expose] def lStep {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (extZ (m + 1)).obj (lComplex (m + 1) g) ⟶ (resStepZ m).obj ((extZ m).obj (lComplex m g)) :=
  (extZ (m + 1)).map ((toSmStep m).app g.complex) ≫ (extResIso m (lComplex m g)).hom

/-- Paper: Complete Lemma A.4.2.11, p. 516. Restriction of scalars `D(S_m) → D(S_{m+1})` along the precision
step (an exact functor). -/
@[expose] def resStepD :
    DerivedCategory (ModuleCat.{0} (Sm m)) ⥤ DerivedCategory (ModuleCat.{0} (Sm (m + 1))) :=
  (ModuleCat.restrictScalars (smStep m)).mapDerivedCategory

/-- Paper: Complete Lemma A.4.2.11, p. 516. `resStepD` is induced by termwise restriction of scalars. -/
@[expose] def resStepDIso : DerivedCategory.Q ⋙ resStepD m ≅ resStepZ m ⋙ DerivedCategory.Q :=
  (ModuleCat.restrictScalars (smStep m)).mapDerivedCategoryFactors

/-- Paper: Complete Lemma A.4.2.11, p. 516. Extension by zero commutes with restriction of scalars naturally:
`extResIso` is natural in the complex. -/
theorem extResIso_hom_naturality {X Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (f : X ⟶ Y) :
    (extZ (m + 1)).map ((resStepN m).map f) ≫ (extResIso m Y).hom =
      (extResIso m X).hom ≫ (resStepZ m).map ((extZ m).map f) := by
  exact sec4l_extend_naturality ComplexShape.embeddingUpNat (ModuleCat.restrictScalars (smStep m)) f
    _ _ (extResIso_hom_f m X) (extResIso_hom_f m Y)

variable (Ch : Choices)

/-! ### Lemma 4.2.11: the canonical cochain-level term comparison -/

/-- Paper: Complete Lemma A.4.2.12, p. 517. The map `L_m(t σ, g) → (D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)` into
the source of the arithmetic fiber (4.2.14), given by `T_g⁻¹` (`taylorEvalQ`) on the rational entry
and by the section `j_{R,p,m}` of Lemma 4.1.9 into the block of the last position on each
primewise entry (`g` the chosen coordinates of the last algebra `R = t(σ)`). -/
@[expose] def lastObjectToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lComplex m (Ch.chart (last.obj σ)) ⟶ fiberSource m Ch σ hσ :=
  biprod.lift (taylorEvalQ m (Ch.chart (last.obj σ)))
    (Pi.lift fun p ↦ (toSmC m).map
      (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
        (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ)))

section Sec4kIntegralForms
/-- The exterior powers of differentials at precision `hᵐ` are torsion-free over `ℤ`. -/
private theorem last_forms_torsionFree (A : AffObj) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])) := by
  obtain ⟨d, ⟨g⟩⟩ := A.admits
  obtain ⟨b, _, hflat, _⟩ := last_basis g m
  let B := Rm A.ring m
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

end Sec4kIntegralForms

section Sec4kCompletion

open Submodule

private theorem last_completion_prime_eq_zero {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) (q : ℕ) (hq : q.Prime)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : q • x = 0) : x = 0 := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      ∃ y : M, p.val ^ n • y = x := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  apply AdicCompletion.ext
  intro n
  have he (k : ℕ) : q • AdicCompletion.eval I M k x = 0 := by rw [← map_nsmul, hx, map_zero]
  by_cases hqp : q = p.val
  · -- A residue killed by p at precision n + 1 vanishes at precision n.
    subst q
    obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective
      (AdicCompletion.eval I M (n + 1) x)
    have hy' : p.val • y ∈ (I ^ (n + 1) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hy]
      exact he _
    obtain ⟨z, hz⟩ := (hmem (n + 1) _).1 hy'
    have hz' : p.val ^ n • z = y := by
      have : HasUniqueDiv M := HasUniqueDiv.of_isTorsionFree ℤ M
      apply nsmul_right_injective p.prop.ne_zero
      simpa only [pow_succ', mul_smul] using hz
    have hy0 : (I ^ n • (⊤ : Submodule R M)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨z, hz'⟩)
    have htransition := congrArg (AdicCompletion.transitionMap I M (Nat.le_succ n)) hy
    simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at htransition
    exact htransition.symm.trans hy0
  · -- A prime distinct from p is invertible on each residue module by Bézout.
    have hc : q.Coprime (p.val ^ n) :=
      p.prop.coprime_pow_of_not_dvd (fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq p.prop hq).1 hd).symm)
    obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective (AdicCompletion.eval I M n x)
    have hp0 : p.val ^ n • AdicCompletion.eval I M n x = 0 := by
      rw [← hy, ← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨y, rfl⟩)
    have hb := Nat.gcd_eq_gcd_ab q (p.val ^ n)
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    have hv := congrArg (fun a : ℤ ↦ a • AdicCompletion.eval I M n x) hb
    rw [one_smul, add_smul, mul_comm (q : ℤ), mul_smul, mul_comm ((p.val ^ n : ℕ) : ℤ),
      mul_smul, natCast_zsmul, natCast_zsmul, he, hp0, smul_zero, smul_zero, add_zero] at hv
    exact hv

/-- Completion at a prime preserves integer torsion-freeness. -/
private theorem last_completion_torsionFree {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(p.val : R)}) M) := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hnat (q : ℕ) : q ≠ 0 → Function.Injective (q • · : AdicCompletion I M → AdicCompletion I M) := by
    induction q using Nat.recOnMul with
    | zero => exact fun hn ↦ (hn rfl).elim
    | one =>
        intro _ x y hxy
        simpa only [one_nsmul] using hxy
    | prime q hq =>
        exact fun _ ↦ IsSMulRegular.of_right_eq_zero_of_smul (last_completion_prime_eq_zero p q hq)
    | mul a b ha hb =>
        intro hab x y hxy
        apply hb (right_ne_zero_of_mul hab)
        apply ha (left_ne_zero_of_mul hab)
        simpa only [mul_smul] using hxy
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (hnat a.natAbs (Int.natAbs_ne_zero.mpr ha) ?_)
  have hx' : a.natAbs • x = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rwa [← h]
    · rwa [h, neg_smul, neg_eq_zero] at hx
  exact hx'.trans (nsmul_zero _).symm

end Sec4kCompletion

section Sec4kRationalProduct

private theorem last_rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

/-- A common denominator reduces joint injectivity to the integral projections. -/
private theorem last_rat_jointly_injective {ι : Type} (m : ℕ)
    (M : ModuleCat.{0} (Sm m)) (N : ι → ModuleCat.{0} (Sm m))
    (f : ∀ i, M ⟶ N i) (hN : ∀ i, Module.IsTorsionFree ℤ (N i))
    (hf : ∀ y : M, (∀ i, f i y = 0) → y = 0)
    (x : (ratC m).obj M) (hx : ∀ i, (ratC m).map (f i) x = 0) : x = 0 := by
  let z : M ⊗[ℤ] ℚ := x
  let c := TensorProduct.comm ℤ M ℚ
  let u := TensorProduct.mk ℤ ℚ M 1
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) u (c z)
  have hz : (s : ℤ) • z = y ⊗ₜ[ℤ] (1 : ℚ) := by
    apply c.injective
    rw [map_zsmul]
    exact hs.trans (TensorProduct.comm_tmul ℤ M ℚ y 1).symm
  have hs' : (s : ℤ) • x = (ratUnit m).app M y := hz
  have hy : y = 0 := hf y fun i ↦ by
    have := hN i
    apply last_rat_unit_injective m (N i)
    have hn := congrArg (fun g : M ⟶ (ratC m).obj (N i) ↦ g y)
      ((ratUnit m).naturality (f i))
    change (ratUnit m).app (N i) (f i y) = (ratC m).map (f i) ((ratUnit m).app M y) at hn
    rw [hn, ← hs', map_zsmul, hx i, smul_zero]
  have hzero : c z = 0 := (IsLocalizedModule.smul_inj u s _ _).1 (by
    rw [smul_zero]
    exact hs.trans (hy ▸ map_zero u))
  exact c.injective (hzero.trans (map_zero c).symm)

private theorem last_product_degree_jointly_injective {ι : Type} (m r : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (y : (∏ᶜ K).X r)
    (hy : ∀ i, (Pi.π K i).f r y = 0) : y = 0 := by
  let F := HomologicalComplex.eval (ModuleCat.{0} (Sm m)) (.up ℕ) r
  let cmp := piComparison F K
  have : IsIso cmp := inferInstanceAs (IsIso (piComparison F K))
  let e := ModuleCat.piIsoPi (fun i ↦ (K i).X r)
  apply (ModuleCat.mono_iff_injective (cmp ≫ e.hom)).1 inferInstance
  funext i
  have hi : cmp ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (Pi.π K i).f r := by
    rw [ModuleCat.piIsoPi_hom_ker_subtype]
    exact piComparison_comp_π F K i
  have hy' := congrArg (fun g : (∏ᶜ K).X r ⟶ (K i).X r ↦ g y) hi
  rw [map_zero, Pi.zero_apply]
  exact hy'.trans (hy i)

private theorem last_rat_product_mono {ι : Type} (m : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (hK : ∀ i r, Module.IsTorsionFree ℤ ((K i).X r)) :
    Mono (piComparison (ratCC m) K) := by
  apply HomologicalComplex.mono_of_mono_f
  intro r
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  refine last_rat_jointly_injective m ((∏ᶜ K).X r) (fun i ↦ (K i).X r)
    (fun i ↦ (Pi.π K i).f r) (fun i ↦ hK i r)
    (last_product_degree_jointly_injective m r K) x (fun i ↦ ?_)
  have hi := HomologicalComplex.congr_hom (piComparison_comp_π (ratCC m) K i) r
  rw [HomologicalComplex.comp_f] at hi
  have hi' := congrArg (fun g : ((ratCC m).obj (∏ᶜ K)).X r ⟶ ((ratCC m).obj (K i)).X r ↦ g x) hi
  rw [ModuleCat.comp_apply, hx, map_zero] at hi'
  exact hi'.symm

end Sec4kRationalProduct

section

/-- Torsion-freeness lets us check the square after projecting to each rationalized completion. -/
private theorem last_square_of_prime (m : ℕ) (Ch : Choices) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ))
    (hcompat : ∀ p : Nat.Primes,
      (toSmC m).map
        (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
          (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ)) ≫ evalSm m Ch p σ hσ =
        taylorEvalQ m (Ch.chart (last.obj σ)) ≫
          (ratCC m).map (pUnitC m p ((dFunctor m).obj (last.obj σ)))) :
    lastObjectToSource m Ch σ hσ ≫ fiberMap m Ch σ hσ = 0 := by
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj (last.obj σ)
  let E := fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)
  let j : ∀ p, lComplex m (Ch.chart (last.obj σ)) ⟶ E p := fun p ↦ (toSmC m).map
    (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
      (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ))
  have : Mono (piComparison (ratCC m) D) := last_rat_product_mono m D fun p r ↦ by
    have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
      last_forms_torsionFree (last.obj σ) m r
    exact last_completion_torsionFree p
  let t : lComplex m (Ch.chart (last.obj σ)) ⟶
      (ratCC m).obj ((dFunctor m).obj (last.obj σ)) := taylorEvalQ m (Ch.chart (last.obj σ))
  let e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ D) := evalProd m Ch σ hσ
  let d : (ratCC m).obj ((dFunctor m).obj (last.obj σ)) ⟶ (ratCC m).obj (∏ᶜ D) :=
    diagW m (last.obj σ)
  let u : ∀ p, (dFunctor m).obj (last.obj σ) ⟶ D p :=
    fun p ↦ pUnitC m p ((dFunctor m).obj (last.obj σ))
  let v : ∀ p, E p ⟶ (ratCC m).obj (D p) := fun p ↦ evalSm m Ch p σ hσ
  have he : e ≫ piComparison (ratCC m) D = Limits.Pi.map v :=
    evalProd_spec m Ch σ hσ
  have hd : d = (ratCC m).map (Pi.lift u) := rfl
  have h : t ≫ d =
      Pi.lift j ≫ e := by
    apply (cancel_mono (piComparison (ratCC m) D)).1
    rw [Category.assoc, Category.assoc, he, hd]
    apply Pi.hom_ext
    intro p
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π,
      Pi.lift_comp_π_assoc, ← Functor.map_comp, Pi.lift_comp_π]
    exact (hcompat p).symm
  change biprod.lift t (Pi.lift j) ≫ biprod.desc d (-e) = 0
  rw [biprod.lift_desc, Preadditive.comp_neg, h, add_neg_cancel]

end

section LastPermutation

private theorem last_taylorChartInv_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i j : Fin d) :
    Commute (taylorChartInv g m i) (taylorChartInv g m j) := by
  exact last_commute_inv g m _ j (last_commute_inv g m _ i (taylorChart_commute g m j i)).symm

end LastPermutation

section LastSection

open Filter
open scoped Classical
open MulOpposite
local notation "P[" n "]" => MvPolynomial (Fin n) S

private def last_dual {A C : Type} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (f : A →ₐ[S] C) (D : Derivation S A A) : A →ₐ[S] TrivSqZeroExt C C where
  toFun a := TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (f (D a))
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    rw [map_add, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  map_mul' a b := by
    apply TrivSqZeroExt.ext <;> simp [D.leibniz, mul_comm]
  commutes' a := by simp [TrivSqZeroExt.algebraMap_eq_inl']

private theorem last_dual_apply {A C : Type} [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (f : A →ₐ[S] C) (D : Derivation S A A) (a : A) :
    last_dual f D a = TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (f (D a)) := by rfl

private theorem last_nil {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)
    (hf : IsNilpotent (RingHom.ker f)) (J : Ideal C) (hJ : IsNilpotent J) :
    IsNilpotent (J.comap f) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hJ
  have hle : (J.comap f) ^ n ≤ (⊥ : Ideal C).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (Ideal.map_comap_le) n).trans (le_of_eq hn)
  have hk : (J.comap f) ^ n ≤ RingHom.ker f := hle
  exact ⟨n * m, by rw [pow_mul]; exact bot_unique ((Ideal.pow_right_mono hk m).trans (le_of_eq hm))⟩

private theorem last_map_inverse {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (N : ℕ)
    (hu : IsUnit (N : A)) : φ (Ring.inverse (N : A)) = Ring.inverse (N : B) := by
  have h1 : φ (Ring.inverse (N : A)) * (N : B) = 1 := by
    rw [← map_natCast φ, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have hu' : IsUnit (N : B) := by
    rw [← map_natCast φ]
    exact hu.map φ
  exact hu'.mul_right_cancel (h1.trans (Ring.inverse_mul_cancel _ hu').symm)

private def last_red (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :=
  (rmLocOf A m).comp (rmMk A m)

variable {R : Type} [CommRing R] [Algebra S R] {d e : ℕ} {g : Chart S R d}
    (T : FramedPresentation g) (κ : Fin T.vars ↪o Fin e) (m : ℕ)

local notation "A" => RmLoc P[e] m
local notation "B" => RmLoc R m
local notation "X" => coordLoc (Graph.identityChart e) m
local notation "Y" => coordLoc g m
local notation "ρ" => AlgHom.comp (last_red P[e] m) (MvPolynomial.rename (R := S) κ)

/-- A sequence of polynomial coefficients agrees eventually with a chart coefficient
under every pair of evaluations into a nilpotent thickening fixing the frame. -/
private def last_matches (x : ℕ → A) (y : B) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra S C] (f : A →ₐ[S] C) (u : B →ₐ[S] C)
    (J : Ideal C), IsNilpotent J → algebraMap S C h ∈ J →
      (∀ p, f (ρ p) - u (last_red R m (T.data.ε p)) ∈ J) → (∀ j, f (X (κ (T.coord j))) = u (Y j)) →
      ∀ᶠ n in atTop, f (x n) = u y

variable {T κ m}
local notation "M" => last_matches T κ m

/-- Test on dual numbers and read off the second component to differentiate a matching pair. -/
private theorem last_deriv (i : Fin d) {x : ℕ → A} {y : B} (hxy : M x y) :
    M (fun n ↦ ordPartialLoc (Graph.identityChart e) m (κ (T.coord i)) (x n))
      (ordPartialLoc g m i y) := by
  intro C _ _ f u J hJ hh hp hc
  let F := last_dual f (ordPartialLoc (Graph.identityChart e) m (κ (T.coord i)))
  let U := last_dual u (ordPartialLoc g m i)
  let pr := TrivSqZeroExt.fstHom S C C
  have hnil := last_nil pr.toRingHom ⟨2, TrivSqZeroExt.kerIdeal_sq C C⟩ J hJ
  have hf (a : A) : pr (F a) = f a := by simp [F, last_dual_apply, pr]
  have hu (b : B) : pr (U b) = u b := by simp [U, last_dual_apply, pr]
  have hcoord (j : Fin d) : F (X (κ (T.coord j))) = U (Y j) := by
    apply TrivSqZeroExt.ext
    · exact (hf _).trans ((hc j).trans (hu _).symm)
    · by_cases hji : j = i <;> simp [F, U, last_dual_apply, ordPartialLoc_coord,
        κ.injective.eq_iff, T.coord.injective.eq_iff, hji]
  have ha := hxy _ F U _ hnil (by
    change pr (algebraMap S (TrivSqZeroExt C C) h) ∈ J
    rw [pr.commutes]; exact hh) (fun p ↦ by
    change pr (F (ρ p) - U (last_red R m (T.data.ε p))) ∈ J
    rw [map_sub, hf, hu]; exact hp p) hcoord
  filter_upwards [ha] with n hn
  have he := congrArg TrivSqZeroExt.snd hn
  simpa [F, U, last_dual_apply] using he

private theorem last_power (D : A →ₗ[S] A) (E : B →ₗ[S] B)
    (hd : ∀ x y, M x y → M (fun n ↦ D (x n)) (E y)) (k : ℕ)
    {x : ℕ → A} {y : B} (hx : M x y) : M (fun n ↦ (D ^ k) (x n)) ((E ^ k) y) := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hx
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact hd _ _ ih

private theorem last_taylor (i : Fin d) {x : ℕ → A} {y : B} (hx : M x y) :
    M (fun n ↦ taylorChart (Graph.identityChart e) m (κ (T.coord i)) (x n))
      (taylorChart g m i y) := by
  let D : A →ₗ[S] A := ordPartialLoc (Graph.identityChart e) m (κ (T.coord i))
  let E : B →ₗ[S] B := ordPartialLoc g m i
  intro C _ _ f u J hJ hh hp hc
  have hpow (a : ℕ) : ∀ᶠ n in atTop, f ((D ^ a) (x n)) = u ((E ^ a) y) :=
    last_power D E (T := T) (κ := κ) (fun _ _ ↦ last_deriv i) a hx _ f u J hJ hh hp hc
  filter_upwards [(eventually_all_finset (Finset.range m)).mpr (fun a _ ↦ hpow a)] with n hn
  simp only [taylorChart, taylor, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_sum, map_mul, map_pow, AlgHom.commutes, hc]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hi := last_map_inverse f.toRingHom _ (taylor_factorial_isUnit P[e] m a (Finset.mem_range.mp ha))
  have hj := last_map_inverse u.toRingHom _ (taylor_factorial_isUnit R m a (Finset.mem_range.mp ha))
  exact congrArg₂ (· * ·) (congrArg (fun z ↦ z * algebraMap S C h ^ a * u (Y i) ^ a)
    (hi.trans hj.symm)) (hn a ha)

private theorem last_inverse (i : Fin d) {x : ℕ → A} {y : B} (hx : M x y) :
    M (fun n ↦ taylorChartInv (Graph.identityChart e) m (κ (T.coord i)) (x n))
      (taylorChartInv g m i y) := by
  let D := 1 - taylorChart (Graph.identityChart e) m (κ (T.coord i))
  let E := 1 - taylorChart g m i
  have hd (z : ℕ → A) (w : B) (hz : M z w) : M (fun n ↦ D (z n)) (E w) := by
    intro C _ _ f u J hJ hh hp hc
    filter_upwards [hz C f u J hJ hh hp hc, last_taylor i hz C f u J hJ hh hp hc] with n hn ht
    simp only [D, E, LinearMap.sub_apply, one_apply_eq_self, map_sub, hn, ht]
  intro C _ _ f u J hJ hh hp hc
  have hpow (a : ℕ) : ∀ᶠ n in atTop, f ((D ^ a) (x n)) = u ((E ^ a) y) :=
    last_power D E hd a hx C f u J hJ hh hp hc
  filter_upwards [(eventually_all_finset (Finset.range m)).mpr (fun a _ ↦ hpow a)] with n hn
  simp only [taylorChartInv, taylorInv, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl hn

private theorem last_eval_ker_map {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  rw [← Ideal.map_pow]
  ext x
  have he : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  have he' : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq he.symm), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq he), hx, map_zero]
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [he', ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map]
  rfl

private theorem last_factor_eval {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  apply Ideal.Quotient.eq.mpr
  have ha : a.val m - a.val n ∈ (I ^ m • ⊤ : Ideal R) := SModEq.sub_mem.mp (a.property hmn)
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top, neg_sub] using
    (I ^ m • (⊤ : Ideal R)).neg_mem ha

local notation "Rhat" => AdicCompletion (hIdeal R) R

private theorem last_reduce {C : Type} [CommRing C] [Algebra S C] (v : Rhat →ₐ[S] C)
    (hC : algebraMap S C h ^ m = 0) (x : Rhat) (y : R)
    (hy : AdicCompletion.evalₐ (hIdeal R) m x = Ideal.Quotient.mk _ y) :
    v x = v (algebraMap R Rhat y) := by
  have hmem : x - algebraMap R Rhat y ∈ RingHom.ker (AdicCompletion.evalₐ (hIdeal R) m).toRingHom := by
    rw [RingHom.mem_ker]
    change AdicCompletion.evalₐ (hIdeal R) m (x - algebraMap R Rhat y) = 0
    rw [map_sub, hy, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, sub_self]
  have he : (hIdeal R).map (algebraMap R Rhat) =
      Ideal.span {algebraMap R Rhat (algebraMap S R h)} :=
    (Ideal.map_span (algebraMap R Rhat) {algebraMap S R h}).trans (by rw [Set.image_singleton])
  rw [last_eval_ker_map (hIdeal R) (Submodule.fg_span_singleton _), he,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [← sub_eq_zero, ← map_sub, ← hc, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply S R Rhat, AlgHom.commutes, hC, mul_zero]

private theorem last_ext (g : Chart S R d) {C : Type} [CommRing C] [Algebra S C]
    (v w : R →ₐ[S] C) (J : Ideal C) (hJ : IsNilpotent J)
    (hc : ∀ i, v (g.map (MvPolynomial.X i)) = w (g.map (MvPolynomial.X i)))
    (hp : ∀ a, v a - w a ∈ J) : v = w := by
  have hcomp : v.comp g.map = w.comp g.map := MvPolynomial.algHom_ext hc
  let : Algebra P[d] R := g.map.toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := g.etale.toAlgebra
  let : Algebra P[d] C := (v.comp g.map).toRingHom.toAlgebra
  let v' : R →ₐ[P[d]] C := { v.toRingHom with commutes' := fun _ ↦ rfl }
  let w' : R →ₐ[P[d]] C :=
    { w.toRingHom with commutes' := fun p ↦ (AlgHom.congr_fun hcomp p).symm }
  have hv : v' = w' := Algebra.FormallyUnramified.ext J hJ fun a ↦ Ideal.Quotient.eq.mpr (hp a)
  exact AlgHom.ext fun a ↦ AlgHom.congr_fun hv a

/-- Formal unramifiedness identifies the section with any lift fixing the frame in a
nilpotent thickening. The test factors through the quotient at each sufficient precision. -/
private theorem last_section (T : FramedPresentation g) {C : Type} [CommRing C] [Algebra S C]
    (f : P[T.vars] →ₐ[S] C) (w : R →ₐ[S] C) (J : Ideal C) (hJ : IsNilpotent J)
    (hh : algebraMap S C h ∈ J) (hp : ∀ p, f p - w (T.data.ε p) ∈ J)
    (hc : ∀ i, f (MvPolynomial.X (T.coord i)) = w (g.map (MvPolynomial.X i)))
    (n : ℕ) (hn : 1 ≤ n) (hz : J ^ n ≤ ⊥) :
    ∃ v : Rhat →ₐ[S] C, (∀ r, v (algebraMap R Rhat r) = w r) ∧
      ∀ x p, AdicCompletion.evalₐ T.ordinaryIdeal n (T.sectionMap x) =
        Ideal.Quotient.mk _ p → v x = f p := by
  have hle : T.ordinaryIdeal ≤ J.comap f := by
    refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
    · change f (algebraMap S P[T.vars] h) ∈ J
      rw [f.commutes]; exact hh
    · intro p hker
      have he : T.data.ε p = 0 := hker
      simpa only [Ideal.mem_comap, he, map_zero, sub_zero] using hp p
  have hpow : T.ordinaryIdeal ^ n ≤ (⊥ : Ideal C).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) n).trans hz
  let q := Ideal.Quotient.liftₐ (T.ordinaryIdeal ^ n) f (fun _ ha ↦ hpow ha)
  let v := (q.comp ((AdicCompletion.evalₐ T.ordinaryIdeal n).restrictScalars S)).comp T.sectionMap
  have hv (x : Rhat) (p : P[T.vars]) (hx : AdicCompletion.evalₐ T.ordinaryIdeal n
      (T.sectionMap x) = Ideal.Quotient.mk _ p) : v x = f p := congrArg q hx
  refine ⟨v, ?_, hv⟩
  have he : v.comp (IsScalarTower.toAlgHom S R Rhat) = w := by
    apply last_ext g _ _ J hJ
    · intro i
      refine (hv (g.coord i) _ ?_).trans (hc i)
      rw [T.sectionMap_spec.1, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.evalₐ_of]
    · intro a
      obtain ⟨p, rfl⟩ := T.data.onto a
      let x := algebraMap R Rhat (T.data.ε p)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ T.ordinaryIdeal n
        (T.sectionMap x))
      have hbp : b - p ∈ T.ordinaryIdeal := by
        apply Ideal.Quotient.eq.mp
        rw [← T.sectionMap_spec.2 p, ← AdicCompletion.factorₐ_evalₐ_one,
          ← last_factor_eval _ hn, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
      change v x - w (T.data.ε p) ∈ J
      rw [hv x b hb.symm, ← sub_add_sub_cancel (f b) (f p)]
      exact J.add_mem (by rw [← map_sub]; exact hle hbp) (hp p)
  exact fun a ↦ AlgHom.congr_fun he a

private theorem last_hpow (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    algebraMap S (RmLoc R m) h ^ m = 0 := by
  rw [← map_pow, IsScalarTower.algebraMap_apply S (Rm R m) (RmLoc R m)]
  have h0 : algebraMap S (Rm R m) (h ^ m) = 0 := by
    change Ideal.Quotient.mk (hIdeal R ^ m) (algebraMap S R (h ^ m)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
  rw [h0, map_zero]

variable (T κ m)

private theorem last_approx
    (x : Rhat) (a : ℕ → P[T.vars])
    (ha : ∀ n, Ideal.Quotient.mk _ (a n) = AdicCompletion.evalₐ T.ordinaryIdeal n (T.sectionMap x)) :
    last_matches T κ m (fun n ↦ ρ (a n)) (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m x)) := by
  intro C _ _ f u J hJ hh hp hc
  have hcoord (i : Fin d) :
      (f.comp ρ) (MvPolynomial.X (T.coord i)) =
      (u.comp (last_red R m)) (g.map (MvPolynomial.X i)) := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X]
    have he := hc i
    rw [coordLoc, Graph.identityChart_map] at he
    exact he
  obtain ⟨N, hN⟩ := hJ
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  obtain ⟨v, hv, hsec⟩ := last_section T (f.comp ρ) (u.comp (last_red R m)) J ⟨N, hN⟩
    hh hp hcoord n ((le_max_right N 1).trans hn)
    ((Ideal.pow_le_pow_right ((le_max_left N 1).trans hn)).trans (le_of_eq hN))
  have hz : algebraMap S C h ^ m = 0 := by
    rw [← u.commutes, ← map_pow, last_hpow, map_zero]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) m x)
  refine (hsec x _ (ha n).symm).symm.trans ((last_reduce v hz x y hy.symm).trans ?_)
  rw [hv, ← hy]
  rfl

/-- Commutativity allows the inverse Taylor factors to be applied in the sorted frame order. -/
private theorem last_product {r : ℕ} (I : Fin r ↪o Fin d) (K : Fin r ↪o Fin e)
    (s : Equiv.Perm (Fin r)) (hs : ∀ i, κ (T.coord (I i)) = K (s i))
    {x : ℕ → A} {y : B} (hx : M x y) :
    M (fun n ↦ taylorSetInv (Graph.identityChart e) m K (x n)) (taylorSetInv g m I y) := by
  let F := taylorChartInv (Graph.identityChart e) m
  let G := fun i ↦ F (κ (T.coord i))
  have he : taylorSetInv (Graph.identityChart e) m K = ((List.ofFn I).map G).prod := by
    have heq : G ∘ I = (F ∘ K) ∘ s := funext fun i ↦ congrArg F (hs i)
    rw [List.map_ofFn, heq]
    refine (s.ofFn_comp_perm (F ∘ K)).symm.prod_eq' (List.pairwise_of_forall_mem_list ?_)
    intro x hx y hy
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
    exact last_taylorChartInv_commute _ _ _ _
  have aux (l : List (Fin d)) :
      M (fun n ↦ (l.map G).prod (x n)) ((l.map (taylorChartInv g m)).prod y) := by
    induction l with
    | nil => exact hx
    | cons i l ih => exact last_inverse i ih
  rw [he, taylorSetInv, List.ofFn_comp' (fun i ↦ I i) (taylorChartInv g m)]
  exact aux (List.ofFn I)

/-- Use the graph augmentation as a test, with nilpotent ideal generated by `h`. -/
private theorem last_augmented (ε : P[e] →ₐ[S] R)
    (hε : ∀ a, ε (MvPolynomial.rename κ a) = T.data.ε a)
    {x : ℕ → A} {y : B} (hx : M x y) :
    ∀ᶠ n in atTop, rmLocMap ε m (x n) = y := by
  let f : A →ₐ[S] B :=
    { toRingHom := rmLocMap ε m
      commutes' := fun a ↦ by
        change rmLocMap ε m (algebraMap S A a) = algebraMap S B a
        rw [← (rmLocOf P[e] m).commutes a, rmLocMap_of, (rmMap _ m).commutes,
          (rmLocOf R m).commutes] }
  have hp (p : P[T.vars]) : f (ρ p) = last_red R m (T.data.ε p) := by
    change rmLocMap ε m (rmLocOf P[e] m (rmMk _ m (MvPolynomial.rename κ p))) =
      rmLocOf R m (rmMk R m (T.data.ε p))
    rw [rmLocMap_of, rmMap_mk, hε]
  have hc (j : Fin d) : f (X (κ (T.coord j))) = Y j := by
    have ht := hp (MvPolynomial.X (T.coord j))
    have hc0 := AlgHom.congr_fun T.extendsChart (MvPolynomial.X j)
    rw [AlgHom.comp_apply, MvPolynomial.rename_X] at hc0
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, hc0] at ht
    rw [coordLoc, Graph.identityChart_map]
    exact ht
  have hn : IsNilpotent (hIdeal B) := by
    refine ⟨m, ?_⟩
    rw [hIdeal, Ideal.span_singleton_pow, last_hpow, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  exact hx B f (AlgHom.id S B) _ hn (Ideal.subset_span rfl)
    (fun p ↦ by rw [hp, AlgHom.id_apply, sub_self]; exact zero_mem _) hc

end LastSection

section LastEval

open Filter
open scoped Classical
local notation "P[" n "]" => MvPolynomial (Fin n) S

private theorem last_tensor_zsmul_injective (M : Type) [AddCommGroup M] {N : ℕ} (hN : 0 < N) :
    Function.Injective ((AddCommGroup.toIntModule (M := M ⊗[ℤ] ℚ)).smul (N : ℤ)) := by
  intro y z hyz
  let c := TensorProduct.comm ℤ M ℚ
  let s : nonZeroDivisors ℤ := ⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hN.ne')⟩
  apply c.injective
  apply IsLocalizedModule.smul_injective (TensorProduct.mk ℤ ℚ M 1) s
  change (N : ℤ) • c y = (N : ℤ) • c z
  rw [← map_smul c, ← map_smul c]
  exact congrArg c ((int_smul_eq_zsmul _ _ _).trans (hyz.trans (int_smul_eq_zsmul _ _ _).symm))

private theorem last_exists_sort {r n : ℕ} {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    exact hv (congrArg Subtype.val (e.symm.injective hab))
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

variable (Ch : Choices)

private theorem last_aug_X_block (σ : Str) (hσ : SpecialNonempty (Functor.obj last σ))
    (i : Fin (σ.len + 1)) (j : Fin (posVars Ch σ hσ i)) :
    aug Ch σ hσ (MvPolynomial.X (block Ch σ hσ i j)) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i)))
        ((posPres Ch σ hσ i).data.ε (MvPolynomial.X j)) := by
  refine (MvPolynomial.aeval_X _ _).trans ?_
  exact congrArg (fun s : (Σ i, Fin (posVars Ch σ hσ i)) ↦
    toAlg (σ.arr.map (homOfLE (Fin.le_last s.1)))
      ((posPres Ch σ hσ s.1).data.ε (MvPolynomial.X s.2)))
    (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)

private theorem last_aug_rename_block (σ : Str) (hσ : SpecialNonempty (Functor.obj last σ))
    (i : Fin (σ.len + 1)) (a : P[posVars Ch σ hσ i]) :
    aug Ch σ hσ (MvPolynomial.rename (block Ch σ hσ i) a) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i))) ((posPres Ch σ hσ i).data.ε a) := by
  have key : (aug Ch σ hσ).comp (MvPolynomial.rename (block Ch σ hσ i)) =
      (toAlg (σ.arr.map (homOfLE (Fin.le_last i)))).comp (posPres Ch σ hσ i).data.ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change aug Ch σ hσ (MvPolynomial.rename (block Ch σ hσ i) (MvPolynomial.X j)) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i)))
        ((posPres Ch σ hσ i).data.ε (MvPolynomial.X j))
    rw [MvPolynomial.rename_X]
    exact last_aug_X_block Ch σ hσ i j
  exact AlgHom.congr_fun key a

variable (σ : Str) (hs : SpecialNonempty (Functor.obj last σ)) (p : Nat.Primes) (m : ℕ)
local notation "R" => AffObj.ring (Functor.obj last σ)
local notation "T" => posPres Ch σ hs (Fin.last σ.len)
local notation "κ" => blockEmb Ch σ hs (Fin.last σ.len)
local notation "P₀" => P[PolynomialPresentation.vars (FramedPresentation.toPolynomialPresentation T)]
local notation "G" => Choices.chart Ch (Functor.obj last σ)
local notation "Iₚ" => idealAt Ch p σ hs
local notation "H" => AdicCompletion (PolynomialPresentation.ordinaryIdeal (FramedPresentation.toPolynomialPresentation T)) P₀
local notation "E" => primeComplex Ch p m σ hs
local notation "D" => Functor.obj (dFunctor m) (Functor.obj last σ)
local notation "V" => Functor.obj (dpFunctor m p) (Functor.obj last σ)
local notation "U" => CategoryTheory.Functor.map (ratCC m) (pUnitC m p D)
local notation "K" => kComplete p T κ Iₚ (lastBlock_mem Ch p σ hs) ≫ toHPrecComplex p Iₚ m

private theorem last_aug (a : P₀) : aug Ch σ hs (MvPolynomial.rename κ a) = (T).data.ε a := by
  have he : (κ : Fin _ → Fin _) = block Ch σ hs (Fin.last σ.len) :=
    funext (blockEmb_apply Ch σ hs _)
  have hid : σ.arr.map (homOfLE (Fin.le_last (Fin.last σ.len))) = 𝟙 _ := σ.arr.map_id _
  rw [he]
  have h := last_aug_rename_block Ch σ hs (Fin.last σ.len) a
  rw [hid] at h
  exact h

/-- Clear a fixed power of `p` and test equality of the integral evaluations at each
precision. This passes an eventual evaluation formula to the limit of the input forms. -/
private theorem last_continuous (r : ℕ) (x : (E).X r) (w : ℕ → (E).X r)
    (hclose : ∀ b, ∀ᶠ n in atTop, ∀ j, hPrecToRect p Iₚ m b ((x - w n) j) = 0)
    (y : ((ratCC m).obj V).X r) (hy : ∀ᶠ n in atTop, (evalP Ch p m σ hs).f r (w n) = y) :
    (evalP Ch p m σ hs).f r x = y := by
  obtain ⟨_, k, _, F, hF, hcont⟩ := evalP_spec Ch p m σ hs
  let c := p.val ^ k
  let u := (ratUnit m).app ((V).X r)
  let f := (evalP Ch p m σ hs).f r
  have he (z : (E).X r) : (c : ℤ) • f z = u (F.f r z) :=
    congrArg (fun g ↦ g.f r z) hF
  have : Module.IsTorsionFree ℤ ((D).X r) := last_forms_torsionFree (Functor.obj last σ) m r
  have : Module.IsTorsionFree ℤ ((V).X r) := last_completion_torsionFree p
  obtain ⟨l, hl⟩ := hy.exists
  have heq : F.f r x = F.f r (w l) := by
    refine AdicCompletion.ext fun a ↦ ?_
    obtain ⟨b, hb⟩ := hcont a
    obtain ⟨n, hn, hn'⟩ := ((hclose b).and hy).exists
    have hn'' : F.f r (w n) = F.f r (w l) := by
      apply sub_eq_zero.mp
      apply last_rat_unit_injective m ((V).X r)
      have eq : f (w n) = f (w l) := hn'.trans hl.symm
      change u (F.f r (w n) - F.f r (w l)) = 0
      exact (map_sub u.hom (F.f r (w n)) (F.f r (w l))).trans
        (sub_eq_zero.mpr ((he _).symm.trans ((congrArg ((c : ℤ) • ·) eq).trans (he _))))
    have h := hb r (x - w n) hn
    rw [map_sub, hn''] at h
    exact sub_eq_zero.mp h
  have hcy : (c : ℤ) • f x = (c : ℤ) • f (w l) := by rw [he, he, heq]
  exact (last_tensor_zsmul_injective ((V).X r) (pow_pos p.property.pos k) hcy).trans hl

/-- Polynomial lifts of one completed coefficient approximate its image in each rectangular quotient. -/
private theorem last_close {r : ℕ} (J : Fin r ↪o Fin (T).vars) (x : H) (a : ℕ → P₀)
    (ha : ∀ n, Ideal.Quotient.mk _ (a n) = AdicCompletion.evalₐ (T).ordinaryIdeal n x) (b : ℕ) :
    ∀ᶠ n in atTop, ∀ j, hPrecToRect p Iₚ m b
      ((HSub.hSub (α := ((E).X r)) (β := ((E).X r)) ((K).f r (fun L ↦ if L = J then x else 0))
        (polyForm Ch p m σ hs (MvPolynomial.rename κ (a n)) (J.trans κ))) j) = 0 := by
  let c := coeffComplete p T κ Iₚ (lastBlock_mem Ch p σ hs)
  obtain ⟨hc, hcont⟩ := coeffComplete_spec p T κ Iₚ (lastBlock_mem Ch p σ hs)
  obtain ⟨q, hq⟩ := hcont (b + m)
  filter_upwards [eventually_ge_atTop q] with n hn j
  let z : (T).ordinaryComplex.X r := fun L ↦ if L = J then x else 0
  let k := kComplete p T κ Iₚ (lastBlock_mem Ch p σ hs)
  let y := polyForm Ch p m σ hs (MvPolynomial.rename κ (a n)) (J.trans κ)
  change hPrecToRect p Iₚ m b ((toHPrecComplex p Iₚ m).f r (k.f r z) j - y j) = 0
  rw [toHPrecComplex_apply]
  have hk := kComplete_spec p T κ Iₚ (lastBlock_mem Ch p σ hs)
  by_cases hj : j = J.trans κ
  · subst j
    have hkj : k.f r z (J.trans κ) = c x := (hk.1 r z J).trans (congrArg c (ite_eq_left rfl))
    have hy : y (J.trans κ) = completeToHPrec p Iₚ m (c (algebraMap P₀ H (a n))) := by
      dsimp only [y, polyForm, c]
      have hren : toSp p _ (MvPolynomial.rename κ (a n)) =
          MvPolynomial.rename κ (toSp p _ (a n)) := MvPolynomial.map_rename _ _ _
      erw [ite_eq_left rfl, hc, hren]
      rfl
    rw [hkj, hy]
    have ht := (completeToHPrec p Iₚ m).map_sub (c x) (c (algebraMap P₀ H (a n)))
    rw [← ht, ← c.map_sub]
    have hz : (x - algebraMap P₀ H (a n)).val q = 0 := by
      change AdicCompletion.eval (T).ordinaryIdeal P₀ q (x - algebraMap P₀ H (a n)) = 0
      rw [← AdicCompletion.factor_evalₐ_eq_eval _ _ (le_of_eq (Ideal.mul_top _).symm),
        map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        AdicCompletion.evalₐ_of, ← last_factor_eval _ hn x, ← ha, Ideal.Quotient.factor_mk,
        sub_self, map_zero]
    have hh := hq _ hz
    change Ideal.quotientMap _ (RingHom.id (envelopeAlg p Iₚ))
      (rectIdeal_anti p (envelopeAlg p Iₚ) (Nat.le_add_right b m) (Nat.le_add_left m b))
      ((coeffComplete p T κ Iₚ (lastBlock_mem Ch p σ hs)
        (x - algebraMap P₀ H (a n))).val (b + m)) = 0
    rw [hh, map_zero]
  · have hkj : k.f r z j = 0 := by
      by_cases hex : ∃ L : Fin r ↪o Fin (T).vars, j = L.trans κ
      · obtain ⟨L, rfl⟩ := hex
        have hL : L ≠ J := fun h ↦ hj (h ▸ rfl)
        exact (hk.1 r z L).trans ((congrArg c (ite_eq_right hL)).trans (map_zero c))
      exact hk.2 r z j fun L h ↦ hex ⟨L, h⟩
    have hy : y j = 0 := ite_eq_right hj
    rw [hkj, hy, map_zero, sub_zero, map_zero]

/-- Apply the polynomial evaluation formula to the lifts and descend the coefficient
identity through the injective localization. -/
private theorem last_eval_coeff {r : ℕ} (I : Fin r ↪o Fin (Ch.dim (last.obj σ)))
    (J : Fin r ↪o Fin (T).vars) (s : Equiv.Perm (Fin r))
    (hsort : ∀ i, (T).coord (I i) = J (s i))
    (x : AdicCompletion (hIdeal R) R) (y : Rm R m)
    (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) * taylorSetInv G m I
      (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m x))) :
    (evalP Ch p m σ hs).f r ((K).f r (fun L ↦ if L = J then (T).sectionMap x else 0)) =
      (U).f r (((y • exteriorPower.ιMulti (Rm R m) r (fun i ↦ KaehlerDifferential.D (Sm m)
        (Rm R m) (rmMk R m ((G).map (MvPolynomial.X (I (s.symm i))))))) :
        ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := by
  choose a ha using fun n ↦ Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (T).ordinaryIdeal n ((T).sectionMap x))
  have hm := last_approx T κ m x a ha
  have ht := last_product T κ m I (J.trans κ) s (fun i ↦ congrArg κ (hsort i)) hm
  have he := last_augmented T κ m (aug Ch σ hs) (last_aug Ch σ hs) ht
  refine last_continuous Ch σ hs p m r _
    (fun n ↦ polyForm Ch p m σ hs (MvPolynomial.rename κ (a n)) (J.trans κ))
    (last_close Ch σ hs p m J _ a ha) _ ?_
  filter_upwards [he] with n hn
  let b := MvPolynomial.rename κ (a n)
  obtain ⟨z, hz⟩ := (taylorDenom_clears (Graph.identityChart (vars Ch σ hs)) m
    (J.trans κ) (rmMk _ m b)).2
  have hzy : rmMap (aug Ch σ hs) m z = y := by
    apply (last_basis G m).choose_spec.2.2
    rw [← rmLocMap_of, ← hz, map_mul, map_natCast, hy]
    exact congrArg ((taylorDenom m : RmLoc R m) * ·) hn
  have hv (i : Fin r) : rmMap (aug Ch σ hs) m (rmMk _ m (MvPolynomial.X ((J.trans κ) i))) =
      rmMk R m ((G).map (MvPolynomial.X (I (s.symm i)))) := by
    have h := last_aug Ch σ hs (MvPolynomial.X ((T).coord (I (s.symm i))))
    have h' := AlgHom.congr_fun (T).extendsChart (MvPolynomial.X (I (s.symm i)))
    erw [AlgHom.comp_apply, MvPolynomial.rename_X] at h'
    erw [MvPolynomial.rename_X, h', hsort, Equiv.apply_symm_apply] at h
    exact (rmMap_mk _ _ _).trans (congrArg (rmMk R m) h)
  refine ((evalP_spec Ch p m σ hs).1 _ b _ z hz.symm).trans ?_
  apply congrArg ((ratC m).map ((pUnitC m p D).f r))
  apply congrArg (fun w : (D).X r ↦ w ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))
  exact congrArg₂ (fun c v ↦ c • exteriorPower.ιMulti (Rm R m) r v) hzy
    (funext fun i ↦ congrArg (KaehlerDifferential.D (Sm m) (Rm R m)) (hv i))

/-- The sign from sorting the frame coordinates in the section cancels with the sign
from reordering the exterior product after evaluation. -/
private theorem last_prime :
    (toSmC m).map (jHPrec p T κ Iₚ m (lastBlock_mem Ch p σ hs)) ≫ evalSm m Ch p σ hs =
      taylorEvalQ m G ≫ U := by
  apply last_symbol_ext G m
  intro r I b
  obtain ⟨J, s, hJ⟩ := last_exists_sort ((T).coord.injective.comp I.injective)
  obtain ⟨y, hy⟩ := (taylorDenom_clears G m I (AdicCompletion.evalₐ (hIdeal R) m b)).2
  let j : (G).complex ⟶ E := jHPrec p T κ Iₚ m (lastBlock_mem Ch p σ hs)
  let z : (G).complex.X r := fun L ↦ if L = I then b else 0
  have hmap : toSmUnitC m (G).complex ≫ (resC m).map ((toSmC m).map j ≫ evalSm m Ch p σ hs) =
      j ≫ evalP Ch p m σ hs := by
    rw [Functor.map_comp, ← Category.assoc, sw339_35_toSmUnitC_natural, Category.assoc,
      evalSm_spec]
  refine (congrArg (fun f ↦ f.f r z) hmap).trans ?_
  refine Eq.trans ?_ (congrArg ((U).f r) (taylorEvalQ_spec m G r I b y hy.symm).symm)
  let t := (Equiv.Perm.sign s : ℤ)
  let w : (T).ordinaryComplex.X r := fun L ↦ if L = J then (T).sectionMap b else 0
  have hw : (T).ell.f r z = t • w := by
    have hv : (T).ell.f r z = wedgeForm ((T).coord ∘ I) ((T).sectionMap b) :=
      funext fun L ↦ (T).ell_apply r I L b
    rw [hv, hJ]
    have hp : wedgeForm (J ∘ s) ((T).sectionMap b) =
        (t : S) • wedgeForm J ((T).sectionMap b) := by
      funext L
      rw [Pi.smul_apply, wedgeForm_apply, wedgeForm_apply, ← mul_smul, ← Matrix.det_permute']
      rfl
    rw [hp, wedgeForm_orderEmb, Int.cast_smul_eq_zsmul]
    rfl
  let v := fun i ↦ KaehlerDifferential.D (Sm m) (Rm R m)
    (rmMk R m ((G).map (MvPolynomial.X (I (s.symm i)))))
  have hv : t • (y • exteriorPower.ιMulti (Rm R m) r v) =
      y • exteriorPower.ιMulti (Rm R m) r (fun i ↦ KaehlerDifferential.D (Sm m) (Rm R m)
        (rmMk R m ((G).map (MvPolynomial.X (I i))))) := by
    have he := (exteriorPower.ιMulti (Rm R m) r).map_perm v s
    simp only [Units.smul_def, Function.comp_def, v, Equiv.symm_apply_apply] at he
    rw [smul_comm]
    exact congrArg (y • ·) he.symm
  change (evalP Ch p m σ hs).f r ((K).f r ((T).ell.f r z)) = _
  rw [hw]
  refine (congrArg ((evalP Ch p m σ hs).f r) (map_zsmul ((K).f r).hom t w)).trans ?_
  refine (map_zsmul ((evalP Ch p m σ hs).f r).hom t ((K).f r w)).trans ?_
  have he := last_eval_coeff Ch σ hs p m I J s (congrFun hJ) b y hy.symm
  refine (congrArg (t • ·) he).trans ?_
  refine (map_zsmul ((U).f r).hom t _).symm.trans ?_
  let L := (TensorProduct.mk ℤ ((D).X r) ℚ).flip ((taylorDenom m : ℚ)⁻¹)
  exact congrArg ((U).f r) ((map_zsmul L t (y • exteriorPower.ιMulti (Rm R m) r v)).symm.trans
    (congrArg L hv))

end LastEval

/-- Paper: Complete Lemma A.4.2.12, p. 517 ("The square commutes at the chain level"). The rational and
primewise entries of `lastObjectToSource` have the same image in `W_m(R)`: the composite with
`diag − e_σ` vanishes strictly, because the section fixes the chosen étale coordinates, so the
Taylor operators in those coordinates commute with it, and ordinary graph evaluation after the
section is the identity. -/
theorem lastObjectToSource_comp_fiberMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectToSource m Ch σ hσ ≫ fiberMap m Ch σ hσ = 0 := by
  exact last_square_of_prime m Ch σ hσ (fun p ↦ last_prime Ch σ hσ p m)

/-- Paper: Complete Lemma A.4.2.12, p. 517. The canonical strict cochain map `L_m(t σ, g) → F_m(σ)`: the
lift of `lastObjectToSource` to the mapping fiber of `diag − e_σ` with the zero homotopy, which is
legitimate since the square into `W_m(R)` commutes at the chain level. -/
@[expose] def lastObjectMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (extZ m).obj (lComplex m (Ch.chart (last.obj σ))) ⟶ fiber m Ch σ hσ :=
  CochainComplex.mappingCocone.lift ((extZ m).map (fiberMap m Ch σ hσ))
    ((extZ m).map (lastObjectToSource m Ch σ hσ)) 0 (by
      rw [CochainComplex.HomComplex.δ_zero, zero_add, ← Functor.map_comp,
        lastObjectToSource_comp_fiberMap, Functor.map_zero,
        CochainComplex.HomComplex.Cochain.ofHom_zero])

/-! ### The arithmetic comparison of Lemma A.4.2.12

The integral map is the inverse Taylor operator multiplied by the common denominator.
It controls both rational entries of (A.4.2.18). The section at each prime factors through
the p-adic unit, so the arithmetic sequence compares directly to the specified mapping fiber. -/

section LastChartBound
open KaehlerDifferential

private theorem last_unit_surj (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ) (r : ℕ) :
    Function.Surjective ((toSmUnitC m K).f r) := by
  let I := Ideal.span {h ^ m}
  let e := TensorProduct.quotTensorEquivQuotSMul (K.X r) I
  intro y
  obtain ⟨x, hx⟩ := (I • (⊤ : Submodule S (K.X r))).mkQ_surjective (e y)
  exact ⟨x, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x).trans hx)⟩

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) (m : ℕ)

private theorem last_eval_zero (x : AdicCompletion (hIdeal R) R)
    (hx : AdicCompletion.evalₐ (hIdeal R) m x = 0) : ∃ y, (h ^ m : S) • y = x := by
  let A := AdicCompletion (hIdeal R) R
  have hmem : x ∈ RingHom.ker (AdicCompletion.evalₐ (hIdeal R) m).toRingHom := hx
  have he : (hIdeal R).map (algebraMap R A) = Ideal.span {algebraMap R A (algebraMap S R h)} :=
    (Ideal.map_span (algebraMap R A) {algebraMap S R h}).trans (by rw [Set.image_singleton])
  rw [last_eval_ker_map (hIdeal R) (Submodule.fg_span_singleton _), he,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, by rw [Algebra.smul_def, map_pow, IsScalarTower.algebraMap_apply S R A, mul_comm, hc]⟩

private theorem last_chart_zero (r : ℕ) (x : g.complex.X r)
    (hx : ∀ I, AdicCompletion.evalₐ (hIdeal R) m (x I) = 0) :
    (toSmUnitC m g.complex).f r x = 0 := by
  choose y hy using fun I ↦ last_eval_zero m (x I) (hx I)
  have hy' : (h ^ m : S) • (y : g.complex.X r) = x := funext hy
  rw [← hy']
  refine (map_smul ((toSmUnitC m g.complex).f r).hom (h ^ m) (y : g.complex.X r)).trans ?_
  let z : (lComplex m g).X r := (toSmUnitC m g.complex).f r y
  change algebraMap S (Sm m) (h ^ m) • z = 0
  rw [show algebraMap S (Sm m) (h ^ m) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]

private theorem last_taylorSet_inv_mul {r : ℕ} (I : Fin r ↪o Fin d) :
    taylorSetInv g m I * taylorSet g m I = 1 := by
  have hc : Commute (taylorSet g m I) (taylorSetInv g m I) := by
    refine Commute.list_prod_left _ _ fun T hT ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    refine Commute.list_prod_right _ _ fun U hU ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hU
    exact last_commute_inv g m _ _ (taylorChart_commute g m _ _)
  exact hc.eq.symm.trans (last_taylorSet_mul_inv g m I)

private theorem last_pi_coordinate {A M N ι : Type} [CommRing A] [AddCommGroup M]
    [AddCommGroup N] [Module A N] [Fintype ι] [DecidableEq ι] (B : Module.Basis ι A N)
    (f : (ι → M) →+ N) (x : ι → M) (y : ι → A)
    (hf : ∀ I, f (fun J ↦ if J = I then x I else 0) = y I • B I) (I : ι) :
    B.repr (f x) I = y I := by
  have hx : x = ∑ J, (fun K ↦ if K = J then x J else 0) := by
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  calc B.repr (f x) I
      = B.repr (∑ J, y J • B J) I := by
        exact congrArg (fun u ↦ B.repr u I) ((congrArg f hx).trans
          ((map_sum f _ _).trans (Finset.sum_congr rfl fun J _ ↦ hf J)))
    _ = y I := by
        simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Module.Basis.repr_self,
          Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

local notation "H" => AdicCompletion (hIdeal R) R
local notation "B" => Rm R m
local notation "c" => taylorDenom m
local notation "π" => rmLocOf R m
local notation "ρ" => AdicCompletion.evalₐ (hIdeal R) m
local notation "u" => toSmUnitC m (Chart.complex g)
local notation "L" => lComplex m g
local notation "D₀" => dComplex m R

open scoped Classical in
/-- Transpose the integral Taylor lift to precision m and compute its coordinates
on arbitrary sums of wedge symbols. -/
private theorem last_integral_coordinates
    (b : Module.Basis (Fin d) B (Ω[B⁄Sm m]))
    (hb : ∀ i, b i = D (Sm m) B (rmMk R m (g.map (MvPolynomial.X i)))) :
    ∃ F : L ⟶ D₀, (∀ r x, c • (taylorEvalQ m g).f r x = (ratUnitC m D₀).f r (F.f r x)) ∧
      ∀ r (x : g.complex.X r) (I : Fin r ↪o Fin d),
        π ((last_wedgeBasis b r).repr (F.f r ((u).f r x)) I) =
          c • taylorSetInv g m I (π (ρ (x I))) := by
  obtain ⟨f, hf⟩ := last_integralTaylor g m
  obtain ⟨F, hF, _⟩ := last_transpose_unique m _ _ f
  have hu (r : ℕ) (x : g.complex.X r) : F.f r ((u).f r x) = f.f r x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hF r)) x
  refine ⟨F, ?_, ?_⟩
  · have eq : taylorEvalQ m g = F ≫ (last_ratUnitWith m (c : ℚ)⁻¹).app D₀ := by
      apply last_symbol_ext
      intro r I a
      obtain ⟨y, hy⟩ := (taylorDenom_clears g m I (ρ a)).2
      let z : g.complex.X r := fun K ↦ if K = I then a else 0
      refine (taylorEvalQ_spec m g r I a y hy.symm).trans ?_
      exact congrArg (fun w : (D₀).X r ↦ w ⊗ₜ[ℤ] (c : ℚ)⁻¹)
        ((hu r z).trans (hf r I a y hy.symm)).symm
    intro r x
    rw [eq]
    change c • (F.f r x ⊗ₜ[ℤ] (c : ℚ)⁻¹) = F.f r x ⊗ₜ[ℤ] (1 : ℚ)
    rw [← natCast_zsmul, ← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (taylorDenom_witness.2 m).ne')]
  · intro r x I
    choose y hy using fun J : Fin r ↪o Fin d ↦ (taylorDenom_clears g m J (ρ (x J))).2
    let k : ((Fin r ↪o Fin d) → H) →+ (⋀[B]^r (Ω[B⁄Sm m])) := (f.f r).hom.toAddMonoidHom
    have hk (J : Fin r ↪o Fin d) : k (fun K ↦ if K = J then x J else 0) =
        y J • last_wedgeBasis b r J := by
      refine (hf r J (x J) _ (hy J).symm).trans ?_
      rw [last_wedgeBasis_apply]
      exact congrArg (fun z ↦ y J • exteriorPower.ιMulti B r z)
        (funext fun i ↦ (hb (J i)).symm)
    have he : F.f r ((u).f r x) = k x := hu r x
    refine (congrArg (fun v ↦ π ((last_wedgeBasis b r).repr v I)) he).trans ?_
    exact (congrArg π (last_pi_coordinate (last_wedgeBasis b r) k x y hk I)).trans
      ((hy I).symm.trans (nsmul_eq_mul _ _).symm)

/-- The integral map is injective. Clearing the forward Taylor operator as well gives
a preimage of c² times any ordinary form, with c as in (A.4.2.19). -/
private theorem last_integral_bound :
    ∃ F : L ⟶ D₀, (∀ r x, c • (taylorEvalQ m g).f r x = (ratUnitC m D₀).f r (F.f r x)) ∧
      (∀ r, Function.Injective (F.f r)) ∧ ∀ r y, ∃ x, F.f r x = (c * c) • y := by
  obtain ⟨b, hb, hflat, hinj⟩ := last_basis g m
  obtain ⟨F, ht, hf⟩ := last_integral_coordinates g m b hb
  refine ⟨F, ht, ?_, ?_⟩
  · intro r
    apply (injective_iff_map_eq_zero (F.f r).hom).mpr
    intro z hz
    obtain ⟨x, hx⟩ := last_unit_surj m g.complex r z
    have h0 : F.f r ((u).f r x) = 0 := (congrArg (F.f r) hx).trans hz
    refine hx.symm.trans (last_chart_zero g m r x fun I ↦ ?_)
    have he : c • taylorSetInv g m I (π (ρ (x I))) = 0 := by
      refine (hf r x I).symm.trans ?_
      rw [h0]
      change π ((last_wedgeBasis b r).repr (0 : ⋀[B]^r (Ω[B⁄Sm m])) I) = 0
      rw [map_zero, Finsupp.zero_apply, map_zero]
    let z' : B := ρ (x I)
    have hy : c • z' = 0 := by
      apply hinj
      rw [map_nsmul, map_zero]
      have hT : taylorSet g m I (taylorSetInv g m I (π (ρ (x I)))) = π (ρ (x I)) :=
        LinearMap.congr_fun (last_taylorSet_mul_inv g m I) _
      exact (congrArg (c • ·) hT.symm).trans
        ((map_nsmul (taylorSet g m I) c _).symm.trans
          ((congrArg (taylorSet g m I) he).trans (map_zero _)))
    have : HasUniqueDiv B := HasUniqueDiv.of_isTorsionFree ℤ _
    have hcan : Function.Injective (c • · : B → B) := nsmul_right_injective (taylorDenom_witness.2 m).ne'
    exact hcan (hy.trans (nsmul_zero _).symm)
  · intro r y
    let a := (last_wedgeBasis b r).repr y
    choose v hv using fun I : Fin r ↪o Fin d ↦ (taylorDenom_clears g m I (a I)).1
    choose x hx using fun I ↦ AdicCompletion.surjective_evalₐ (hIdeal R) m (v I)
    refine ⟨(u).f r x, (last_wedgeBasis b r).repr.injective ?_⟩
    ext I
    apply hinj
    refine (hf r x I).trans ?_
    have hv' : π (ρ (x I)) = c • taylorSet g m I (π (a I)) :=
      (congrArg π (hx I)).trans ((hv I).symm.trans (nsmul_eq_mul _ _).symm)
    have hT : taylorSetInv g m I (taylorSet g m I (π (a I))) = π (a I) :=
      LinearMap.congr_fun (last_taylorSet_inv_mul g m I) _
    rw [hv', map_nsmul, hT, ← mul_smul]
    let k := (π).toAddMonoidHom.comp (((last_wedgeBasis b r).coord I).toAddMonoidHom)
    exact (map_nsmul k (c * c) y).symm

end LastChartBound

section LastRow
variable (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m : ℕ)

/-- Each compatible row has a diagonal lift. Subtract the accumulated hᵐ errors
in successive differences, as in the row construction of Lemma A.4.1.6. -/
private theorem last_row_surj : Function.Surjective (completeToHPrec p I m) := by
  let A := envelopeAlg p I
  let t := algebraMap S A h
  let F := diagSystem p A
  let G := rectSystem p A m
  intro x
  choose u hu using fun n ↦ Ideal.Quotient.mk_surjective (x.val n)
  have hc (i j : ℕ) (hij : i ≤ j) : Ideal.Quotient.mk (G.level i) (u j) = x.val i :=
    (Ideal.Quotient.factor_mk (G.anti hij) (u j)).symm.trans
      ((congrArg (Ideal.Quotient.factor (G.anti hij)) (hu j)).trans (G.compat x hij))
  have hd (n : ℕ) : u (n+1) - u n ∈ rectIdeal p A n m :=
    Ideal.Quotient.eq.mp ((hc _ _ (Nat.le_succ n)).trans (hu n).symm)
  choose f g hfg using fun n ↦ Ideal.mem_span_pair.mp (hd n)
  let w (n : ℕ) := u n - (∑ j ∈ Finset.range n, g j) * t ^ m
  have hw (n : ℕ) : w (n+1) - w n ∈ F.level n := by
    apply Ideal.mem_span_pair.mpr
    refine ⟨f n, 0, ?_⟩
    dsimp only [w]
    rw [Finset.sum_range_succ, zero_mul, add_zero, add_mul]
    rw [show f n * (p.val : A) ^ n = u (n+1) - u n - g n * t ^ m from eq_sub_of_add_eq (hfg n)]
    abel
  let y : F.limit := ⟨fun n ↦ Ideal.Quotient.mk _ (w n), TauCeti.mem_ringTowerLimit.mpr
    fun n ↦ (Ideal.Quotient.factor_mk _ _).trans (Ideal.Quotient.eq.mpr (hw n))⟩
  refine ⟨y, Subtype.ext (funext fun a ↦ ?_)⟩
  have hl : F.level (a+m) ≤ (G.level a).comap (RingHom.id A) :=
    rectIdeal_anti p A (Nat.le_add_right a m) (Nat.le_add_left m a)
  change Ideal.quotientMap _ (RingHom.id _) hl (Ideal.Quotient.mk _ (w (a+m))) = _
  refine (Ideal.quotientMap_mk.trans ?_).trans (hc _ _ (Nat.le_add_right a m))
  apply Ideal.Quotient.eq.mpr
  refine Ideal.mem_span_pair.mpr ⟨0, -(∑ j ∈ Finset.range (a+m), g j), ?_⟩
  dsimp only [w, RingHom.id_apply]
  rw [zero_mul, zero_add, neg_mul, sub_right_comm, sub_self, zero_sub]

private theorem last_row_complete (r : ℕ) :
    IsAdicComplete (phIdeal p S) ((hPrecComplex p I m).X r) :=
  sw339_35_row_term_complete p I m r (sw339_35_row_complete p I m fun a ↦
    sw339_35_row_kernel p I m a (last_row_surj p I m) (KoszulReduction.rect p I a m).2)

end LastRow

section LastArithmetic
variable (m : ℕ) (Ch : Choices) (σ : Str)
local notation "R" => Functor.obj last σ
local notation "G" => Choices.chart Ch R
local notation "L" => lComplex m G
local notation "D" => Functor.obj (dFunctor m) R
local notation "Dp" p:arg => Functor.obj (dpFunctor m p) R
local notation "K" p:arg => Functor.obj (Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ)) L
local notation "E" hs:arg p:arg => Functor.obj (toSmC m) (primeComplex Ch p m σ hs)
local notation "j₀" hs:arg p:arg => CategoryTheory.Functor.map (toSmC m)
  (jHPrec p (posPres Ch σ hs (Fin.last σ.len)) (blockEmb Ch σ hs (Fin.last σ.len))
    (idealAt Ch p σ hs) m (lastBlock_mem Ch p σ hs))

/-- The completed section, with the original map as its restriction along the p-adic unit. -/
private theorem last_completed_section (hs : SpecialNonempty (last.obj σ)) (p : Nat.Primes) :
    ∃ j : K p ⟶ E hs p, QuasiIso j ∧ pUnitC m p L ≫ j = j₀ hs p := by
  let B := primeComplex Ch p m σ hs
  let P := (phCompletion p).mapHomologicalComplex (.up ℕ)
  let V := (ModuleCat.restrictScalars (algebraMap S (AdicCompletion (phIdeal p S) S))).mapHomologicalComplex
    (.up ℕ)
  have hq : QuasiIso (P.map ((resC m).map (j₀ hs p))) := by
    have hi : IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (P.map ((resC m).map (j₀ hs p))) ComplexShape.embeddingUpNat)) :=
      quasiIso_jHPrec_string Ch p m σ hs
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff] at hi
  have hq' : QuasiIso (V.map (P.map ((resC m).map (j₀ hs p)))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  have h₁ : IsIso (toSmUnitC m B) :=
    sw339_35_isIso_toSmUnitC m B (sw339_35_row_killed p (idealAt Ch p σ hs) m)
  have h₂ := sw339_35_phUnit_isIso p B (last_row_complete p (idealAt Ch p σ hs) m)
  have h₃ : IsIso (sw339_35_phUnit p ((resC m).obj (E hs p))) := by
    have hcomp : IsIso (toSmUnitC m B ≫ sw339_35_phUnit p ((resC m).obj ((toSmC m).obj B))) := by
      rw [← sw339_35_phUnit_natural]
      infer_instance
    exact IsIso.of_isIso_comp_left (toSmUnitC m B) _
  exact LastObjectComparison.exists_completed_factor m p (j₀ hs p) hq' _ h₃ (fun _ _ ↦ rfl)

private theorem last_eval_bound (hs : SpecialNonempty (last.obj σ)) (p : Nat.Primes)
    (j : K p ⟶ E hs p) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ g : K p ⟶ Dp p,
      (n : ℤ) • (j ≫ evalSm m Ch p σ hs) = g ≫ ratUnitC m _ := by
  obtain ⟨N, hN, hb⟩ := evalP_bounded Ch m
  obtain ⟨f, hf⟩ := hb σ hs p
  obtain ⟨t, ht, _⟩ := last_transpose_unique m _ _ f
  have : (resC m).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
  have he : (N : ℤ) • evalSm m Ch p σ hs = t ≫ ratUnitC m _ := by
    refine (last_transpose_unique m _ _ ((N : ℤ) • evalP Ch p m σ hs)).unique ?_ ?_
    · rw [Functor.map_zsmul, Preadditive.comp_zsmul, evalSm_spec]
    · rw [Functor.map_comp, ← Category.assoc, ht, hf]
  exact ⟨N, hN.ne', j ≫ t, by rw [← Preadditive.comp_zsmul, he, Category.assoc]⟩

private theorem last_integral_inj (M : ModuleCat.{0} (Sm m)) (hM : Module.IsTorsionFree ℤ M) :
    Function.Injective ((ratUnit m).app M) :=
  (injective_iff_map_eq_zero ((ratUnit m).app M).hom).mpr (last_rat_unit_injective m M)

private theorem last_desc_exact {X A P Q W : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (t : X ⟶ A ⊞ P) (a : P ⟶ Q) (d : A ⟶ W) (e : Q ⟶ W)
    (hz : t ≫ biprod.map (𝟙 A) a ≫ biprod.desc d (-e) = 0)
    (h : ∀ hz', (ShortComplex.mk t (biprod.desc d (-(a ≫ e))) hz').ShortExact) :
    (ShortComplex.mk _ _ hz).ShortExact := by
  have hd : biprod.map (𝟙 A) a ≫ biprod.desc d (-e) = biprod.desc d (-(a ≫ e)) := by
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc, Category.id_comp]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc, Preadditive.comp_neg]
  revert hz
  rw [hd]
  exact h

/-- After precomposing the primewise evaluations with the completed sections, the
difference defining the fiber is the last arrow of a short exact sequence. -/
private theorem last_comparison_exact (hs : SpecialNonempty (last.obj σ))
    (j : ∀ p, K p ⟶ E hs p) (hw : ∀ p, pUnitC m p L ≫ j p = j₀ hs p)
    (hz : biprod.lift (taylorEvalQ m G) (Pi.lift fun p ↦ pUnitC m p L) ≫
      (biprod.map (𝟙 ((ratCC m).obj D)) (Limits.Pi.map j) ≫ fiberMap m Ch σ hs) = 0) :
    (ShortComplex.mk _ _ hz).ShortExact := by
  let E' := fun p ↦ E hs p
  let D' := fun p ↦ Dp p
  let e₀ : ∏ᶜ E' ⟶ (ratCC m).obj (∏ᶜ D') := evalProd m Ch σ hs
  let a : ∀ p, E' p ⟶ (ratCC m).obj (D' p) := fun p ↦ evalSm m Ch p σ hs
  let e := Limits.Pi.map j ≫ e₀
  let v := fun p ↦ j p ≫ a p
  let δ := diagW m R
  have he₀ : e₀ ≫ piComparison (ratCC m) D' = Limits.Pi.map a := evalProd_spec m Ch σ hs
  have he : e ≫ piComparison (ratCC m) D' = Limits.Pi.map v := by
    dsimp only [e, v]
    rw [Category.assoc, he₀, Limits.Pi.map_comp_map]
  refine last_desc_exact m _ (Limits.Pi.map j) δ e₀ hz ?_
  intro hz'
  obtain ⟨F, ht, hi, hs'⟩ := last_integral_bound G m
  have hD (r) : Module.IsTorsionFree ℤ ((D).X r) := last_forms_torsionFree R m r
  have hp (p r) : Module.IsTorsionFree ℤ ((Dp p).X r) := by
    have := hD r
    exact last_completion_torsionFree p
  have hL (p r) : Module.IsTorsionFree ℤ ((K p).X r) := by
    have : Module.IsTorsionFree ℤ ((dComplex m (R).ring).X r) := hD r
    have : Module.IsTorsionFree ℤ ((L).X r) :=
      (hi r).moduleIsTorsionFree _ (fun n x ↦ map_zsmul (F.f r).hom n x)
    exact last_completion_torsionFree p
  have hn := (taylorDenom_witness.2 m).ne'
  exact LastObjectComparison.arithmetic_shortExact m F (taylorEvalQ m G)
    (taylorDenom m) _ (mul_ne_zero hn hn) hi hs' ht
    (fun r ↦ last_integral_inj m _ (hD r)) (fun p r ↦ last_integral_inj m _ (hp p r))
    hL v (fun p ↦ (Category.assoc (pUnitC m p L) (j p) (a p)).symm.trans
      ((congrArg (· ≫ a p) (hw p)).trans (last_prime Ch σ hs p m)))
    (fun p ↦ last_eval_bound m Ch σ hs p (j p)) e δ
    (last_rat_product_mono m D' hp) he hz'

end LastArithmetic

section LastCocone

open CochainComplex HomComplex

/-- A lift to the mapping cocone with zero homotopy is, degreewise, the map followed by the left
inclusion. -/
private theorem last_lift_zero_f {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (α : M ⟶ K)
    (hα : δ (-1) 0 (0 : Cochain M L (-1)) + Cochain.ofHom (α ≫ φ) = 0) (p : ℤ) :
    (mappingCocone.lift φ α 0 hα).f p = α.f p ≫ (mappingCocone.inl φ).v p p (add_zero p) := by
  have hid := mappingCocone.id_X φ p (p + -1) rfl
  calc (mappingCocone.lift φ α 0 hα).f p
      = (mappingCocone.lift φ α 0 hα).f p ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = α.f p ≫ (mappingCocone.inl φ).v p p (add_zero p) := by
        rw [← hid, Preadditive.comp_add, mappingCocone.lift_f_fst_f_assoc,
          mappingCocone.lift_f_snd_v_assoc, Cochain.zero_v, zero_comp, add_zero]

/-- The left inclusion of mapping cocones is natural for maps of cones induced by squares. -/
private theorem last_inl_map {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (p : ℤ) :
    (mappingCocone.inl φ₁).v p p (add_zero p) ≫
        ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map
          (mappingCone.map φ₁ φ₂ a b comm)).f p =
      a.f p ≫ (mappingCocone.inl φ₂).v p p (add_zero p) := by
  simp [mappingCocone.inl, mappingCocone, mappingCone.map,
    Cochain.rightShift_v _ (-1) 0 (zero_add _) p p (add_zero p) (p + -1) rfl,
    shiftFunctorObjXIso]

variable (m : ℕ)
local notation "C" => (ModuleCat (Sm m) : Type 1)
local notation "CC" => CochainComplex C ℕ

private theorem last_extend_exact {T : ShortComplex CC} (hT : T.ShortExact) :
    (T.map (extZ m)).ShortExact := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    exact ShortComplex.shortExact_of_iso (T.mapNatIso (e.extendFunctorCompEvalIso C (i := i) rfl).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT i)
  · have hz (K : CC) : IsZero ((K.extend e).X j) :=
      K.isZero_extend_X e j (fun i hi ↦ hj ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
      ⟨fun _ _ _ ↦ (hz _).eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ (hz _).eq_of_src _ _⟩

/-- Compare the lift from an exact sequence with the strict lift in the second fiber. -/
private theorem last_cocone_compare {L X Y W : CC} (u : L ⟶ X) (a : X ⟶ Y)
    (v : Y ⟶ W) (t : L ⟶ Y) (w : u ≫ a = t) (ha : QuasiIso a)
    (hz : u ≫ a ≫ v = 0) (he : (ShortComplex.mk u (a ≫ v) hz).ShortExact)
    (ht : δ (-1) 0 (0 : Cochain ((extZ m).obj L) ((extZ m).obj W) (-1)) +
      Cochain.ofHom ((extZ m).map t ≫ (extZ m).map v) = 0) :
    IsIso (DerivedCategory.Q.map (mappingCocone.lift ((extZ m).map v) ((extZ m).map t) 0 ht)) := by
  let T := (ShortComplex.mk u (a ≫ v) hz).map (extZ m)
  let i := mappingCocone.liftShortComplex T
  have hi : QuasiIso i := mappingCocone.quasiIso_lift_of_shortExact
    («S» := T) (last_extend_exact m he)
  have hc : T.g ≫ 𝟙 _ = (extZ m).map a ≫ (extZ m).map v := by
    rw [Category.comp_id, ← Functor.map_comp]
    rfl
  let g : mappingCocone T.g ⟶ mappingCocone ((extZ m).map v) := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map
    (mappingCone.map T.g ((extZ m).map v) ((extZ m).map a) (𝟙 _) hc)
  have hg : IsIso (DerivedCategory.Q.map g) :=
    sw339_35_isIso_shifted_cone_map m _ _ _ _ hc
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).2 ha) inferInstance
  have hh : i ≫ g = mappingCocone.lift ((extZ m).map v) ((extZ m).map t) 0 ht := by
    ext r : 1
    have hta : T.f ≫ (extZ m).map a = (extZ m).map t :=
      ((extZ m).map_comp u a).symm.trans (congrArg (extZ m).map w)
    have hgr : (mappingCocone.inl T.g).v r r (add_zero r) ≫ g.f r =
        ((extZ m).map a).f r ≫ (mappingCocone.inl ((extZ m).map v)).v r r (add_zero r) :=
      last_inl_map _ _ _ _ hc r
    rw [HomologicalComplex.comp_f]
    dsimp only [i, mappingCocone.liftShortComplex]
    rw [last_lift_zero_f, last_lift_zero_f, Category.assoc, hgr, ← Category.assoc,
      ← HomologicalComplex.comp_f, hta]
  have : IsIso (DerivedCategory.Q.map i) := by
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]
  rw [← hh, Functor.map_comp]
  infer_instance

private theorem last_section_factor {L D : CC} {K E : Nat.Primes → CC} (d : L ⟶ D)
    (u : ∀ p, L ⟶ K p) (j : ∀ p, K p ⟶ E p) (k : ∀ p, L ⟶ E p)
    (hw : ∀ p, u p ≫ j p = k p) :
    biprod.lift d (Pi.lift u) ≫ biprod.map (𝟙 D) (Limits.Pi.map j) =
      biprod.lift d (Pi.lift k) := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.map_fst, Category.comp_id, biprod.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, biprod.lift_snd]
    apply Pi.hom_ext
    intro p
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π, hw]

end LastCocone

/-- Paper: Complete Lemma A.4.2.12, p. 517. The canonical cochain map `lastObjectMap` is a quasi-isomorphism,
i.e. becomes an isomorphism in `D(S_m)`. -/
theorem isIso_lastObjectMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    IsIso (DerivedCategory.Q.map (lastObjectMap m Ch σ hσ)) := by
  choose j hj hw using last_completed_section m Ch σ hσ
  let L := lComplex m (Ch.chart (last.obj σ))
  let K := fun p ↦ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj L
  let u : ∀ p, L ⟶ K p := fun p ↦ pUnitC m p L
  let t := biprod.lift (taylorEvalQ m (Ch.chart (last.obj σ))) (Pi.lift u)
  let a : (ratCC m).obj (dComplex m (last.obj σ).ring) ⊞ ∏ᶜ K ⟶ fiberSource m Ch σ hσ :=
    biprod.map (𝟙 ((ratCC m).obj (dComplex m (last.obj σ).ring))) (Limits.Pi.map j)
  have w : t ≫ a = lastObjectToSource m Ch σ hσ :=
    last_section_factor m (taylorEvalQ m (Ch.chart (last.obj σ))) u j _ hw
  have hz : t ≫ a ≫ fiberMap m Ch σ hσ = 0 := by
    rw [← Category.assoc, w, lastObjectToSource_comp_fiberMap]
  have hi (D : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) : QuasiIso (𝟙 D) := by
    rw [quasiIso_iff]
    intro r
    rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_id]
    infer_instance
  have ha : QuasiIso a := sw339_35_quasiIso_biprod m
    (𝟙 ((ratCC m).obj (dComplex m (last.obj σ).ring))) (Limits.Pi.map j) (hi _)
    (sw339_35_quasiIso_pi_map m j hj)
  have he := last_comparison_exact m Ch σ hσ j hw hz
  exact last_cocone_compare m t a (fiberMap m Ch σ hσ) _ w ha hz he (by
    rw [CochainComplex.HomComplex.δ_zero, zero_add, ← Functor.map_comp, lastObjectToSource_comp_fiberMap,
      Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero])

/-- Paper: Complete Lemma A.4.2.12, p. 517. The term comparison `η_{σ,m} : L_m(t σ, g) ≃ F_m(σ)` in `D(S_m)`,
induced by the strict cochain map `lastObjectMap`. On the singleton string `(R)` this is the
comparison `η_{R,m}` of Definition 4.2.17. -/
@[expose] def lastObjectIso (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    DerivedCategory.Q.obj ((extZ m).obj (lComplex m (Ch.chart (last.obj σ)))) ≅
      DerivedCategory.Q.obj (fiber m Ch σ hσ) :=
  @asIso _ _ _ _ (DerivedCategory.Q.map (lastObjectMap m Ch σ hσ)) (isIso_lastObjectMap m Ch σ hσ)

/-- Paper: Complete Lemma A.4.2.12, p. 517. `η` is induced by the cochain map `lastObjectMap`. -/
theorem lastObjectIso_hom (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (lastObjectIso m Ch σ hσ).hom = DerivedCategory.Q.map (lastObjectMap m Ch σ hσ) :=
  rfl

/-- Paper: Complete Lemma A.4.2.12, p. 517. The projection of the canonical cochain map
`L_m(t σ, g) → F_m(σ)` to the source of the fiber is `lastObjectToSource`. -/
theorem lastObjectMap_fiberToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectMap m Ch σ hσ ≫ fiberToSource m Ch σ hσ =
      (extZ m).map (lastObjectToSource m Ch σ hσ) :=
  CochainComplex.mappingCocone.lift_fst _ _ _ _

/-- Paper: Complete Lemma A.4.2.12, p. 517. On each primewise entry `η` is the section `j_{R,p,m}`. -/
theorem lastObjectIso_prime (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (p : Nat.Primes) :
    (lastObjectIso m Ch σ hσ).hom ≫ DerivedCategory.Q.map (fiberToSource m Ch σ hσ ≫
        (extZ m).map (biprod.snd ≫ Pi.π _ p)) =
      DerivedCategory.Q.map ((extZ m).map ((toSmC m).map
        (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
          (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ)))) := by
  rw [lastObjectIso_hom, ← Functor.map_comp, ← Category.assoc, lastObjectMap_fiberToSource]
  exact congrArg DerivedCategory.Q.map (((extZ m).map_comp _ _).symm.trans
    (congrArg (extZ m).map ((biprod.lift_snd_assoc _ _ _).trans (Pi.lift_comp_π _ _))))

/-- Paper: Complete Lemma A.4.2.12, p. 517. On the rational entry `η` is `T_g⁻¹`. -/
theorem lastObjectIso_rational (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (lastObjectIso m Ch σ hσ).hom ≫
        DerivedCategory.Q.map (fiberToSource m Ch σ hσ ≫ (extZ m).map biprod.fst) =
      DerivedCategory.Q.map ((extZ m).map (taylorEvalQ m (Ch.chart (last.obj σ)))) := by
  rw [lastObjectIso_hom, ← Functor.map_comp, ← Category.assoc, lastObjectMap_fiberToSource]
  exact congrArg DerivedCategory.Q.map (((extZ m).map_comp _ _).symm.trans
    (congrArg (extZ m).map (biprod.lift_fst _ _)))

end Precision

end Masullo.ADI.AffineDiagram
