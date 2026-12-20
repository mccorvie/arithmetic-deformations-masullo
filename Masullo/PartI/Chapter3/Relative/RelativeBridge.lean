module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Corollary
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Masullo.AppendixA.Relative.RelativeCohomology
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Lifting
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.ModelWitness
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107–109, and Proposition A.7.3.12,
p. 581. Relative `q`-de Rham cohomology tied to the printed derived limit, and its connection
tied to the Gauss–Manin connection of Katz and Oda.

* `Homological`: connecting homomorphisms on hypercohomology for a short exact sequence whose left
  term is a shift by minus one, computed by graded lifts (`hyperConnecting_lift`).
* `KatzOda`: for a smooth `R`-algebra `E`, the subcomplex `F²` of `Ω^•_{E/ℤ}` spanned by forms with
  two differentials from `R`, and the exact sequence (I.3.5.5.5)
  `0 ⟶ ⨁ᵢ Ω^•_{E/R}[-1] ⟶ Ω^•_{E/ℤ}/F² ⟶ Ω^•_{E/R} ⟶ 0`, natural in `E`. No `q` occurs here.
* `Global`: the connection `katzOdaConnection` on `Hʲ_dR(X/R)`, the `q`-connection `qConnection`
  on `Hʲ_q(X/R)` and the reduction `deRhamReduction` between them.
* `Connection`: `qOmegaRel_gaussManin`, the corollary.
* `Derived`, `FramedIso`, `Spec`: the functor `qOmegaRel` and the theorem `qOmegaRel_spec`.
* `Witness`: `relativeBridge_witness`, over `ℤ[t]`.

The operators `gaussManin`, `globalConnection` and `reduceH` of `GaussManin/Corollary.lean` have
unexposed bodies. The maps `qConnection` and `deRhamReduction` are built here by the same formulas
from the same public data, and `katzOdaOperator_eq_roof` writes out the formula of
`ordinaryOperator`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeBridge

section Homological

open CategoryTheory Limits HomologicalComplex CochainComplex
open CategoryTheory.Pretriangulated DerivedCategory
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "extN" => ComplexShape.embeddingUpNat

section Abstract

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- `N` is the shift `M[-1]` of a nonnegative complex: `N⁰ = 0`, `Nⁿ⁺¹ = Mⁿ`, and the
differential of `N` is the negative of that of `M`. -/
structure IsDesuspension (N M : CochainComplex C ℕ) where
  /-- Degree zero of the shifted complex vanishes. -/
  zero : IsZero (N.X 0)
  /-- The terms agree after the degree shift. -/
  iso (n : ℕ) : N.X (n + 1) ≅ M.X n
  /-- The shift changes the sign of the differential. -/
  comm (n : ℕ) : N.d (n + 1) (n + 2) ≫ (iso (n + 1)).hom = -((iso n).hom ≫ M.d n (n + 1))

/-- Additive functors preserve shifts by minus one. -/
@[expose] def IsDesuspension.map {N M : CochainComplex C ℕ} (u : IsDesuspension N M) (A : C ⥤ D)
    [A.Additive] : IsDesuspension ((A.mapHomologicalComplex (.up ℕ)).obj N)
      ((A.mapHomologicalComplex (.up ℕ)).obj M) where
  zero := A.map_isZero u.zero
  iso n := A.mapIso (u.iso n)
  comm n := by
    have h := congrArg A.map (u.comm n)
    rw [Functor.map_comp, Functor.map_neg, Functor.map_comp] at h
    exact h

section Shift

variable {N M : CochainComplex C ℕ} (u : IsDesuspension N M)

private def p28rel_shiftF : (m : ℤ) → ((N.extend extN)⟦(1 : ℤ)⟧).X m ⟶ (M.extend extN).X m
  | Int.ofNat n => (N.extendXIso extN (i := n + 1) (i' := (n : ℤ) + 1) (by rfl)).hom ≫
      (u.iso n).hom ≫ (M.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).inv
  | Int.negSucc _ => 0

private theorem p28rel_neg (K : CochainComplex C ℕ) (n : ℕ) :
    IsZero ((K.extend extN).X (Int.negSucc n)) :=
  K.isZero_extend_X extN _ fun i hi => by
    have : ((i : ℕ) : ℤ) = Int.negSucc n := hi
    omega

/-- The comparison `N[1] ⟶ M` after extension by zero to all integer degrees. -/
def shiftMap : (N.extend extN)⟦(1 : ℤ)⟧ ⟶ M.extend extN where
  f := p28rel_shiftF u
  comm' m m' h := by
    obtain rfl : m + 1 = m' := h
    rcases m with n | n
    · change _ ≫ (M.extend extN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
        ((N.extend extN)⟦(1 : ℤ)⟧).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫ p28rel_shiftF u ((n + 1 : ℕ) : ℤ)
      rw [CochainComplex.shiftFunctor_obj_d']
      change (_ ≫ _ ≫ _) ≫ _ = ((1 : ℤ).negOnePow • (N.extend extN).d ((n : ℤ) + 1) (((n + 1 : ℕ) : ℤ) + 1)) ≫
        (_ ≫ (u.iso (n + 1)).hom ≫ _)
      rw [N.extend_d_eq extN (i := n + 1) (j := n + 2) (by rfl) (by rfl),
        M.extend_d_eq extN (i := n) (j := n + 1) (by rfl) (by rfl)]
      have hc := u.comm n
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Int.negOnePow_one, Units.neg_smul, one_smul,
        Preadditive.neg_comp]
      rw [reassoc_of% hc]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc]
    · rcases n with _ | n
      · refine IsZero.eq_of_src ?_ _ _
        exact u.zero.of_iso (N.extendXIso extN (i := 0) (by rfl))
      · exact IsZero.eq_of_src (p28rel_neg N n) _ _

theorem shiftMap_f (n : ℕ) : (shiftMap u).f (n : ℤ) =
    (N.extendXIso extN (i := n + 1) (i' := (n : ℤ) + 1) (by rfl)).hom ≫
      (u.iso n).hom ≫ (M.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).inv := by rfl

theorem shiftMap_isIso : IsIso (shiftMap u) := by
  have (m : ℤ) : IsIso ((shiftMap u).f m) := by
    rcases m with n | n
    · change IsIso ((shiftMap u).f (n : ℤ))
      rw [shiftMap_f]
      infer_instance
    · refine ⟨0, IsZero.eq_of_src ?_ _ _, IsZero.eq_of_src (p28rel_neg M n) _ _⟩
      rcases n with _ | n
      · exact u.zero.of_iso (N.extendXIso extN (i := 0) (by rfl))
      · exact p28rel_neg N n
  exact HomologicalComplex.Hom.isIso_of_components _

end Shift

section Connecting

/-- Extension by zero preserves short exact sequences. -/
private theorem p28rel_extend_exact {T : ShortComplex (CochainComplex C ℕ)} (hT : T.ShortExact) :
    (T.map ((extN).extendFunctor C)).ShortExact := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    exact ShortComplex.shortExact_of_iso (T.mapNatIso (e.extendFunctorCompEvalIso C (i := i) rfl).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT i)
  · have hz (K : CochainComplex C ℕ) : IsZero ((K.extend e).X j) :=
      K.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
      ⟨fun _ _ _ => (hz _).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz _).eq_of_src _ _⟩

variable {T : ShortComplex (CochainComplex C ℕ)} {M : CochainComplex C ℕ}

/-- The connecting morphism `T₃ ⟶ T₁[1] ≅ M` in the derived category of a short exact
sequence `0 ⟶ T₁ ⟶ T₂ ⟶ T₃ ⟶ 0` with `T₁ = M[-1]`. The first arrow is Mathlib's
connecting homomorphism `DerivedCategory.triangleOfSESδ`. -/
def derivedConnecting (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    DerivedCategory.Q.obj (T.X₃.extend extN) ⟶ DerivedCategory.Q.obj (M.extend extN) :=
  triangleOfSESδ (p28rel_extend_exact hT) ≫
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app (T.X₁.extend extN) ≫
      DerivedCategory.Q.map (shiftMap u)

theorem derivedConnecting_def (hT : T.ShortExact) (u : IsDesuspension T.X₁ M)
    (hT' : (T.map ((extN).extendFunctor C)).ShortExact) :
    derivedConnecting hT u = triangleOfSESδ hT' ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app (T.X₁.extend extN) ≫
        DerivedCategory.Q.map (shiftMap u) := by rfl

section Lift

variable {K : CochainComplex C ℕ}

private def p28rel_gr (l : ∀ n, K.X n ⟶ T.X₂.X n) : (m : ℤ) → (K.extend extN).X m ⟶ (T.X₂.extend extN).X m
  | Int.ofNat n => (K.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).hom ≫ l n ≫
      (T.X₂.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).inv
  | Int.negSucc _ => 0

private def p28rel_co (u : IsDesuspension T.X₁ M) (c : K ⟶ M) :
    (m : ℤ) → (K.extend extN).X m ⟶ (T.X₁.extend extN).X (m + 1)
  | Int.ofNat n => (K.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).hom ≫ c.f n ≫
      (u.iso n).inv ≫ (T.X₁.extendXIso extN (i := n + 1) (i' := (n : ℤ) + 1) (by rfl)).inv
  | Int.negSucc _ => 0

private theorem p28rel_co_shift (u : IsDesuspension T.X₁ M) (c : K ⟶ M) (m : ℤ) :
    p28rel_co u c m ≫ (shiftMap u).f m = (extendMap c extN).f m := by
  rcases m with n | n
  · change (_ ≫ _ ≫ _ ≫ _) ≫ (shiftMap u).f (n : ℤ) = (extendMap c extN).f (n : ℤ)
    rw [shiftMap_f, extendMap_f c extN (i := n) (by rfl)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact IsZero.eq_of_src (p28rel_neg K n) _ _

variable (u : IsDesuspension T.X₁ M) (v : K ⟶ T.X₃) (c : K ⟶ M)

private theorem p28rel_co_hom (m : ℤ) :
    p28rel_co u c m ≫ (T.X₁.extend extN).d (m + 1) (m + 1 + 1) =
      -((K.extend extN).d m (m + 1) ≫ p28rel_co u c (m + 1)) := by
  have := shiftMap_isIso u
  have hi : IsIso ((shiftMap u).f (m + 1)) := inferInstance
  apply (cancel_mono ((shiftMap u).f (m + 1))).mp
  have h := (shiftMap u).comm m (m + 1)
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul,
    Preadditive.neg_comp] at h
  rw [Preadditive.neg_comp, Category.assoc, Category.assoc, p28rel_co_shift]
  have h' := congrArg (p28rel_co u c m ≫ ·) h
  simp only [Preadditive.comp_neg] at h'
  rw [← Category.assoc, p28rel_co_shift, (extendMap c extN).comm] at h'
  exact (neg_eq_iff_eq_neg.mp h'.symm)

private theorem p28rel_gr_d (l : ∀ n, K.X n ⟶ T.X₂.X n)
    (hc : ∀ n, l n ≫ T.X₂.d n (n + 1) - K.d n (n + 1) ≫ l (n + 1) =
      c.f n ≫ (u.iso n).inv ≫ T.f.f (n + 1)) (m : ℤ) :
    p28rel_gr l m ≫ (T.X₂.extend extN).d m (m + 1) -
        (K.extend extN).d m (m + 1) ≫ p28rel_gr l (m + 1) =
      p28rel_co u c m ≫ (extendMap T.f extN).f (m + 1) := by
  rcases m with n | n
  · change (_ ≫ _ ≫ _) ≫ (T.X₂.extend extN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) -
        (K.extend extN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫ p28rel_gr l ((n + 1 : ℕ) : ℤ) =
      (_ ≫ _ ≫ _ ≫ _) ≫ (extendMap T.f extN).f ((n + 1 : ℕ) : ℤ)
    change _ - _ ≫ (_ ≫ l (n + 1) ≫ _) = _
    rw [T.X₂.extend_d_eq extN (i := n) (j := n + 1) (by rfl) (by rfl),
      K.extend_d_eq extN (i := n) (j := n + 1) (by rfl) (by rfl),
      extendMap_f T.f extN (i := n + 1) (by rfl)]
    have h := congrArg (fun z => (K.extendXIso extN (i := n) (i' := (n : ℤ)) (by rfl)).hom ≫ z ≫
      (T.X₂.extendXIso extN (i := n + 1) (i' := ((n + 1 : ℕ) : ℤ)) (by rfl)).inv) (hc n)
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc] at h
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact h
  · exact IsZero.eq_of_src (p28rel_neg K n) _ _

open CochainComplex.HomComplex in
private theorem p28rel_exists_section (l : ∀ n, K.X n ⟶ T.X₂.X n)
    (hv : ∀ n, l n ≫ T.g.f n = v.f n)
    (hc : ∀ n, l n ≫ T.X₂.d n (n + 1) - K.d n (n + 1) ≫ l (n + 1) =
      c.f n ≫ (u.iso n).inv ≫ T.f.f (n + 1)) :
    let S := T.map ((extN).extendFunctor C)
    ∃ s : K.extend extN ⟶ mappingCone S.f,
      s ≫ mappingCone.descShortComplex S = extendMap v extN ∧
      s ≫ (mappingCone.triangle S.f).mor₃ ≫ shiftMap u = extendMap c extN := by
  intro S
  let a : Cochain (K.extend extN) S.X₁ 1 := Cochain.mk fun p q hpq =>
    -(p28rel_co u c p ≫ eqToHom (by subst hpq; rfl))
  have ha (p : ℤ) : a.v p (p + 1) rfl = -p28rel_co u c p := by
    change -(p28rel_co u c p ≫ eqToHom _) = _
    rw [eqToHom_refl, Category.comp_id]
  let α : Cocycle (K.extend extN) S.X₁ 1 := Cocycle.mk a 2 (by omega) (by
    ext p q hpq
    obtain rfl : q = p + 1 + 1 := by omega
    rw [δ_v 1 2 (by omega) _ p (p + 1 + 1) (by omega) (p + 1) (p + 1) (by omega) rfl, ha,
      ha, Preadditive.neg_comp, Preadditive.comp_neg]
    change -(p28rel_co u c p ≫ (T.X₁.extend extN).d _ _) + (2 : ℤ).negOnePow • _ = 0
    rw [p28rel_co_hom, show (2 : ℤ).negOnePow = 1 from Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul,
      neg_neg, add_neg_cancel])
  let β : Cochain (K.extend extN) S.X₂ 0 := Cochain.ofHoms (p28rel_gr l)
  have hαβ : δ 0 1 β + α.val.comp (Cochain.ofHom S.f) (add_zero 1) = 0 := by
    ext p q hpq
    obtain rfl : q = p + 1 := by omega
    rw [Cochain.add_v, δ_v 0 1 (by omega) β p (p + 1) rfl p (p + 1) (by omega) rfl,
      Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHoms_v, Cochain.ofHoms_v]
    change _ + a.v p (p + 1) rfl ≫ _ = 0
    rw [ha, Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]
    refine (congrArg (fun z : (K.extend extN).X p ⟶ S.X₂.X (p + 1) => z + _)
      (p28rel_gr_d u c l hc p)).trans ?_
    rw [Preadditive.neg_comp]
    exact add_neg_cancel _
  refine ⟨mappingCone.lift S.f α β hαβ, ?_, ?_⟩
  · ext p
    rw [HomologicalComplex.comp_f, mappingCone.lift_f _ _ _ _ p (p + 1) rfl, Preadditive.add_comp,
      Category.assoc, Category.assoc, mappingCone.inl_v_descShortComplex_f,
      mappingCone.inr_f_descShortComplex_f, comp_zero, zero_add, Cochain.ofHoms_v]
    change p28rel_gr l p ≫ (extendMap T.g extN).f p = _
    rcases p with n | n
    · change (_ ≫ _ ≫ _) ≫ (extendMap T.g extN).f (n : ℤ) = (extendMap v extN).f (n : ℤ)
      rw [extendMap_f T.g extN (i := n) (by rfl), extendMap_f v extN (i := n) (by rfl), ← hv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact IsZero.eq_of_src (p28rel_neg K n) _ _
  · ext p
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      mappingCone.lift_f _ _ _ _ p (p + 1) rfl, Preadditive.add_comp,
      Category.assoc, Category.assoc, mappingCone.inl_v_triangle_mor₃_f_assoc,
      mappingCone.inr_f_triangle_mor₃_f_assoc, zero_comp, comp_zero, add_zero]
    change a.v p (p + 1) rfl ≫ _ = _
    rw [ha, ← p28rel_co_shift u c p, Preadditive.neg_comp, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_neg]
    apply congrArg (p28rel_co u c p ≫ ·)
    exact Category.id_comp _

/-- Compute the connecting morphism on a resolution `v : K ⟶ T₃` by lifting and
differentiating: if `l` is a graded lift of `v` to `T₂` and `d l - l d` is the image of the
cochain map `c : K ⟶ M`, then the connecting morphism restricts to `c` along `v`. -/
theorem derivedConnecting_lift (l : ∀ n, K.X n ⟶ T.X₂.X n) (hT : T.ShortExact)
    (hv : ∀ n, l n ≫ T.g.f n = v.f n)
    (hc : ∀ n, l n ≫ T.X₂.d n (n + 1) - K.d n (n + 1) ≫ l (n + 1) =
      c.f n ≫ (u.iso n).inv ≫ T.f.f (n + 1)) :
    DerivedCategory.Q.map (extendMap v extN) ≫ derivedConnecting hT u =
      DerivedCategory.Q.map (extendMap c extN) := by
  obtain ⟨s, hs, hs'⟩ := p28rel_exists_section u v c l hv hc
  rw [← hs, ← hs', derivedConnecting, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc]
  apply congrArg (DerivedCategory.Q.map s ≫ ·)
  erw [descShortComplex_triangleOfSESδ_assoc, Iso.hom_inv_id_app_assoc]

end Lift

variable (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ)

/-- The connecting morphism in the bounded below derived category. -/
def plusConnecting (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    (bounded C ⋙ DerivedCategory.Plus.Q).obj T.X₃ ⟶ (bounded C ⋙ DerivedCategory.Plus.Q).obj M :=
  (DerivedCategory.Plus.ι (C := C)).preimage (derivedConnecting hT u)

theorem plusConnecting_ι (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    (DerivedCategory.Plus.ι (C := C)).map (plusConnecting hT u) = derivedConnecting hT u :=
  Functor.map_preimage _ _

/-- The connecting homomorphism `ℍʲ(T₃) ⟶ ℍʲ⁺¹(T₁) = ℍʲ(M)` in hypercohomology. -/
def hyperConnecting (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    (hyper G j).obj T.X₃ ⟶ (hyper G j).obj M :=
  (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor D j).map (plusConnecting hT u)

theorem hyperConnecting_def (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    hyperConnecting G j hT u = (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor D j).map (plusConnecting hT u) := by rfl

/-- `derivedConnecting_lift` in hypercohomology. -/
theorem hyperConnecting_lift (hT : T.ShortExact) (u : IsDesuspension T.X₁ M)
    {K : CochainComplex C ℕ} (l : ∀ n, K.X n ⟶ T.X₂.X n) (v : K ⟶ T.X₃) (c : K ⟶ M)
    (hv : ∀ n, l n ≫ T.g.f n = v.f n)
    (hc : ∀ n, l n ≫ T.X₂.d n (n + 1) - K.d n (n + 1) ≫ l (n + 1) =
      c.f n ≫ (u.iso n).inv ≫ T.f.f (n + 1)) :
    (hyper G j).map v ≫ hyperConnecting G j hT u = (hyper G j).map c := by
  have h : (bounded C ⋙ DerivedCategory.Plus.Q).map v ≫ plusConnecting hT u =
      (bounded C ⋙ DerivedCategory.Plus.Q).map c := by
    apply (DerivedCategory.Plus.ι (C := C)).map_injective
    rw [Functor.map_comp, plusConnecting_ι]
    exact derivedConnecting_lift u v c l hT hv hc
  exact ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor D j).map_comp _ _).symm.trans (congrArg _ h)

/-- The long exact sequence of hypercohomology at `T₃`: the kernel of the connecting
homomorphism is the image of `ℍʲ(T₂)`. -/
theorem hyperConnecting_exact (hT : T.ShortExact) (u : IsDesuspension T.X₁ M) :
    ∃ w : (hyper G j).map T.g ≫ hyperConnecting G j hT u = 0,
      (ShortComplex.mk _ _ w).Exact := by
  have := shiftMap_isIso u
  let I := DerivedCategory.Plus.ι (C := C)
  let Q₀ := bounded C ⋙ DerivedCategory.Plus.Q
  let B := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let δ : I.obj (Q₀.obj T.X₃) ⟶ (I.obj (Q₀.obj T.X₁))⟦(1 : ℤ)⟧ :=
    triangleOfSESδ (p28rel_extend_exact hT)
  let b := I.preimage (δ ≫ (I.commShiftIso 1).inv.app (Q₀.obj T.X₁))
  have hb : Triangle.mk (Q₀.map T.f) (Q₀.map T.g) b ∈ distTriang (DerivedCategory.Plus C) := by
    change I.mapTriangle.obj (Triangle.mk (Q₀.map T.f) (Q₀.map T.g) b) ∈
      distTriang (DerivedCategory C)
    refine isomorphic_distinguished _ (triangleOfSES_distinguished (p28rel_extend_exact hT)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp]
      change I.map b ≫ (I.commShiftIso 1).hom.app (Q₀.obj T.X₁) = δ
      erw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  -- the isomorphism `T₁[1] ≅ M` in the bounded below derived category
  let a' : I.obj ((Q₀.obj T.X₁)⟦(1 : ℤ)⟧) ⟶ I.obj (Q₀.obj M) :=
    (I.commShiftIso 1).hom.app (Q₀.obj T.X₁) ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app (T.X₁.extend extN) ≫
        DerivedCategory.Q.map (shiftMap u)
  have ha' : IsIso a' :=
    have h₁ : IsIso ((I.commShiftIso (1 : ℤ)).hom.app (Q₀.obj T.X₁)) := inferInstance
    have h₂ : IsIso ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app (T.X₁.extend extN)) :=
      inferInstance
    have h₃ : IsIso (DerivedCategory.Q.map (shiftMap u)) := inferInstance
    IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₂ h₃)
  let a := I.preimage a'
  have hIa : I.map a = a' := I.map_preimage _
  have ha : IsIso a := by
    have : IsIso (I.map a) := by rw [hIa]; exact ha'
    exact isIso_of_fully_faithful I a
  let ae : (Q₀.obj T.X₁)⟦(1 : ℤ)⟧ ≅ Q₀.obj M := asIso a
  have hba : b ≫ a = plusConnecting hT u := by
    apply I.map_injective
    rw [Functor.map_comp, hIa, plusConnecting_ι, Functor.map_preimage, derivedConnecting,
      Category.assoc]
    exact congrArg (δ ≫ ·) (Iso.inv_hom_id_app_assoc _ _ _)
  have hr := B.map_distinguished _ (rot_of_distTriang _ hb)
  have hex := HomologySequence.exact₂ _ hr j
  let J := B ⋙ DerivedCategory.homologyFunctor D j
  have hw : (hyper G j).map T.g ≫ hyperConnecting G j hT u = 0 := by
    have hz : Q₀.map T.g ≫ b = 0 := comp_distTriang_mor_zero₂₃ _ hb
    have : Q₀.map T.g ≫ plusConnecting hT u = 0 := by
      rw [← hba, ← Category.assoc, hz, zero_comp]
    have h' := congrArg J.map this
    rw [J.map_comp, J.map_zero] at h'
    exact h'
  refine ⟨hw, ShortComplex.exact_of_iso ?_ hex⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (J.mapIso ae) ?_ ?_
  · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · erw [Iso.refl_hom, Category.id_comp]
    change J.map (plusConnecting hT u) = J.map b ≫ J.map a
    rw [← J.map_comp, hba]

end Connecting

end Abstract

end Homological

section KatzOda

open CategoryTheory KaehlerDifferential HomologicalComplex Limits
open SpecialComparison.GaussManin Crystalline

variable {R : Type} [CommRing R]
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "Ωr[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))

section Filtration

/-- The absolute differential on `E` of an element of the base `R`. -/
@[expose] def baseD (E : Sm) (a : R) : KaehlerDifferential ℤ E.obj :=
  D ℤ E.obj (algebraMap R E.obj a)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The second step `F²Ωⁿ_{E/ℤ}` of the
filtration of the absolute de Rham complex by the number of differentials from the base:
the `E`-span of the forms `da ∧ db ∧ w` with `a, b ∈ R`. It involves no framing of `R`. -/
@[expose] def baseSquare (E : Sm) : (n : ℕ) → Submodule E.obj Ω[E,n]
  | 0 => ⊥
  | 1 => ⊥
  | n + 2 => Submodule.span E.obj (Set.range fun t : R × R × Ω[E,n] =>
      leftWedge (n + 1) (baseD E t.1) (leftWedge n (baseD E t.2.1) t.2.2))

theorem baseSquare_wedge (E : Sm) (n : ℕ) (a b : R) (w : Ω[E,n]) :
    leftWedge (n + 1) (baseD E a) (leftWedge n (baseD E b) w) ∈ baseSquare E (n + 2) :=
  Submodule.subset_span ⟨(a, b, w), rfl⟩

private theorem p28rel_square_induction (E : Sm) (n : ℕ) {A : Type} [AddCommGroup A]
    (B : AddSubgroup A) (g : Ω[E,n + 2] →+ A)
    (h : ∀ a b w, g (leftWedge (n + 1) (baseD E a) (leftWedge n (baseD E b) w)) ∈ B)
    (x : Ω[E,n + 2]) (hx : x ∈ baseSquare E (n + 2)) : g x ∈ B := by
  suffices h' : ∀ c : E.obj, g (c • x) ∈ B by
    have := h' 1
    rwa [one_smul] at this
  change x ∈ Submodule.span _ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b, w⟩, rfl⟩ := hx
    intro c
    change g (c • leftWedge (n + 1) (baseD E a) (leftWedge n (baseD E b) w)) ∈ B
    rw [← map_smul, ← map_smul]
    exact h a b _
  | zero => intro c; rw [smul_zero, map_zero]; exact B.zero_mem
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact B.add_mem (hx c) (hy c)
  | smul e x _ hx => intro c; rw [smul_smul]; exact hx _

/-- The differential of `Ω^•_{E/ℤ}` preserves the second step of the base filtration. -/
theorem baseSquare_d (E : Sm) (n : ℕ) (x : Ω[E,n]) (hx : x ∈ baseSquare E n) :
    deRhamDifferential (A := ℤ) n x ∈ baseSquare E (n + 1) := by
  match n, x, hx with
  | 0, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]; exact Submodule.zero_mem _
  | 1, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]; exact Submodule.zero_mem _
  | n + 2, x, hx =>
    refine p28rel_square_induction E n (baseSquare E (n + 3)).toAddSubgroup
      (deRhamDifferential (A := ℤ) (B := E.obj) (n + 2)).toAddMonoidHom (fun a b w => ?_) x hx
    change deRhamDifferential (A := ℤ) (n + 2) (leftWedge (n + 1) (D ℤ E.obj _)
      (leftWedge n (D ℤ E.obj _) w)) ∈ baseSquare E (n + 3)
    rw [d_wedge, d_wedge, map_neg, neg_neg]
    exact baseSquare_wedge E (n + 1) a b _

theorem pull_leftWedge {E E' : Sm} (g : E ⟶ E') (n : ℕ) (a : R) (w : Ω[E,n]) :
    pull (n + 1) g (leftWedge n (baseD E a) w) = leftWedge n (baseD E' a) (pull n g w) := by
  let : Algebra E.obj E'.obj := g.hom.hom.toRingHom.toAlgebra
  have ha : KaehlerDifferential.map ℤ ℤ E.obj E'.obj (baseD E a) = baseD E' a := by
    rw [baseD, map_D]
    exact congrArg (D ℤ E'.obj) (g.hom.hom.commutes a)
  let p : Ω[E,n] →+ Ω[E',n + 1] := (pull (n + 1) g).comp (leftWedge n (baseD E a)).toAddMonoidHom
  let q : Ω[E,n] →+ Ω[E',n + 1] := (leftWedge n (baseD E' a)).toAddMonoidHom.comp (pull n g)
  suffices h : p = q from DFunLike.congr_fun h w
  have hp (c : E.obj) (x : Ω[E,n]) : p (c • x) = g.hom.hom c • p x := by
    change mapExteriorPower ℤ E.obj E'.obj (n + 1) (leftWedge n _ (c • x)) = _
    rw [map_smul, map_smul]
    exact (algebraMap_smul E'.obj c _).symm
  have hq (c : E.obj) (x : Ω[E,n]) : q (c • x) = g.hom.hom c • q x := by
    change leftWedge n _ (mapExteriorPower ℤ E.obj E'.obj n (c • x)) = _
    rw [map_smul, ← algebraMap_smul E'.obj c, map_smul]
    rfl
  refine AddMonoidHom.ext fun x => ?_
  have hx : x ∈ Submodule.span E.obj (Set.range (exteriorPower.ιMulti E.obj n)) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    change mapExteriorPower ℤ E.obj E'.obj (n + 1) (leftWedge n _ _) =
      leftWedge n _ (mapExteriorPower ℤ E.obj E'.obj n _)
    rw [leftWedge_ιMulti, mapExteriorPower_ιMulti, mapExteriorPower_ιMulti, leftWedge_ιMulti]
    apply congrArg (exteriorPower.ιMulti E'.obj (n + 1))
    funext i
    cases i using Fin.cases
    · exact ha
    · rfl
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [hp, hq, hx]

/-- Pullback of absolute forms preserves the second step of the base filtration. -/
theorem baseSquare_pull {E E' : Sm} (g : E ⟶ E') (n : ℕ) (x : Ω[E,n]) (hx : x ∈ baseSquare E n) :
    pull n g x ∈ baseSquare E' n := by
  match n, x, hx with
  | 0, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]; exact Submodule.zero_mem _
  | 1, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]; exact Submodule.zero_mem _
  | n + 2, x, hx =>
    refine p28rel_square_induction E n (baseSquare E' (n + 2)).toAddSubgroup (pull (n + 2) g)
      (fun a b w => ?_) x hx
    rw [pull_leftWedge, pull_leftWedge]
    exact baseSquare_wedge E' n a b _

theorem pull_d {E E' : Sm} (g : E ⟶ E') (n : ℕ) (x : Ω[E,n]) :
    pull (n + 1) g (deRhamDifferential (A := ℤ) n x) =
      deRhamDifferential (A := ℤ) n (pull n g x) := by
  let : Algebra E.obj E'.obj := g.hom.hom.toRingHom.toAlgebra
  exact mapExteriorPower_deRhamDifferential ℤ E.obj E'.obj n x

/-- Additive maps out of absolute forms are determined by the forms `a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
private theorem p28rel_ext {E : Sm} {n : ℕ} {A : Type} [AddCommGroup A] (p q : Ω[E,n] →+ A)
    (h : ∀ a : Fin (n + 1) → E.obj, p (ordered n E a) = q (ordered n E a)) (x : Ω[E,n]) :
    p x = q x := by
  have hx : x ∈ Submodule.span ℤ (Set.range fun a : Fin (n + 1) → E.obj => ordered n E a) := by
    refine (Submodule.eq_top_iff'.mp ?_) x
    exact span_range_smul_ιMulti_eq_top (R := ℤ) (D ℤ E.obj) (span_range_derivation ℤ E.obj) n
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z x _ hx =>
    have hz := Int.cast_smul_eq_zsmul ℤ z x
    rw [Int.cast_id] at hz
    rw [hz, map_zsmul, map_zsmul, hx]

theorem pull_ordered {E E' : Sm} (g : E ⟶ E') (n : ℕ) (a : Fin (n + 1) → E.obj) :
    pull n g (ordered n E a) = ordered n E' (fun i => g.hom.hom (a i)) := by
  let : Algebra E.obj E'.obj := g.hom.hom.toRingHom.toAlgebra
  change mapExteriorPower ℤ E.obj E'.obj n _ = _
  rw [ordered, map_smul, mapExteriorPower_ιMulti, ← algebraMap_smul E'.obj (a 0)]
  simp only [map_D]
  rfl

theorem pull_id (E : Sm) (n : ℕ) (x : Ω[E,n]) : pull n (𝟙 E) x = x :=
  p28rel_ext (pull n (𝟙 E)) (AddMonoidHom.id _) (fun a => pull_ordered (𝟙 E) n a) x

theorem pull_comp {E E' E'' : Sm} (g : E ⟶ E') (g' : E' ⟶ E'') (n : ℕ) (x : Ω[E,n]) :
    pull n (g ≫ g') x = pull n g' (pull n g x) :=
  p28rel_ext (pull n (g ≫ g')) ((pull n g').comp (pull n g)) (fun a => by
    rw [pull_ordered, AddMonoidHom.comp_apply, pull_ordered, pull_ordered]
    rfl) x

theorem project_ordered (E : Sm) (n : ℕ) (a : Fin (n + 1) → E.obj) :
    project n E (ordered n E a) =
      a 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (a i.succ)) := by
  rw [ordered, map_smul, project, exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def, map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- Pullback commutes with projection to relative forms. -/
theorem project_pull {E E' : Sm} (g : E ⟶ E') (n : ℕ) (x : Ω[E,n]) :
    project n E' (pull n g x) = ((relDeRham R).map g).f n (project n E x) :=
  p28rel_ext ((project n E').toAddMonoidHom.comp (pull n g))
    ((((relDeRham R).map g).f n).hom.toAddMonoidHom.comp (project n E).toAddMonoidHom) (fun a => by
      change project n E' (pull n g (ordered n E a)) =
        ((relDeRham R).map g).f n (project n E (ordered n E a))
      rw [pull_ordered, project_ordered, project_ordered]
      refine Eq.symm ?_
      change (relDeRhamMap g).f n _ = _
      rw [relDeRhamMap_choice]
      exact (exists_relDeRhamMap g).exists.choose_spec n (a 0) (fun i => a i.succ)) x

end Filtration

section Frame
variable {d : ℕ} (F : ZFrame d R)

theorem project_zero_injective (E : Sm) : Function.Injective (project (R := R) 0 E) := by
  have : Algebra.Smooth R E.obj := E.property
  obtain ⟨s,hs⟩ := (KaehlerDifferential.map ℤ R E.obj E.obj).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (map_surjective ℤ R E.obj))
  have h : (exteriorPower.map 0 s).comp (project 0 E) = LinearMap.id := by
    rw [project, ← exteriorPower.map_comp]
    apply LinearMap.ext_on (exteriorPower.ιMulti_span E.obj 0 (Ω[E.obj⁄ℤ]))
    rintro _ ⟨a,rfl⟩
    rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply]
    exact congrArg _ (funext fun i => Fin.elim0 i)
  exact Function.LeftInverse.injective (g := exteriorPower.map 0 s) (fun x => LinearMap.congr_fun h x)

theorem project_baseD (E : Sm) (n : ℕ) (a : R) (w : Ω[E,n]) :
    project (n + 1) E (leftWedge n (baseD E a) w) = 0 := by
  have ha : KaehlerDifferential.map ℤ R E.obj E.obj (baseD E a) = 0 := by
    rw [baseD, map_D, Algebra.algebraMap_self, RingHom.id_apply, Derivation.map_algebraMap]
  suffices h : (project (n + 1) E).comp (leftWedge n (baseD E a)) = 0 from LinearMap.congr_fun h w
  refine LinearMap.ext_on (exteriorPower.ιMulti_span E.obj n _) ?_
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.comp_apply, leftWedge_ιMulti, project, exteriorPower.map_apply_ιMulti,
    LinearMap.zero_apply]
  exact AlternatingMap.map_coord_zero _ 0 ha

/-- In a frame of the base, the intrinsic `F²` agrees with the sums of a leading `dtᵢ` wedged
with a form projecting to zero. -/
theorem baseSquare_eq_second (E : Sm) (n : ℕ) : baseSquare E (n + 1) = second F E n := by
  rcases n with _ | n
  · symm
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := hx
    have h (i : Fin d) : w i = 0 := project_zero_injective E
      ((congrFun (LinearMap.mem_ker.mp hw) i).trans (map_zero _).symm)
    rw [show w = 0 from funext h, map_zero]
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b, w⟩, rfl⟩
      obtain ⟨s, u, hs, -, hu⟩ := frame_split F E
      have ha : baseD E a = ∑ i, u i (baseD E a) • D ℤ E.obj (scalar F E (MvPolynomial.X i)) := by
        apply hu
        rw [baseD, map_D, Algebra.algebraMap_self, RingHom.id_apply, Derivation.map_algebraMap]
      refine ⟨fun i => u i (baseD E a) • leftWedge n (baseD E b) w, ?_, ?_⟩
      · refine LinearMap.mem_ker.mpr (funext fun i => ?_)
        change project (n + 1) E (u i (baseD E a) • leftWedge n (baseD E b) w) = 0
        rw [map_smul, project_baseD, smul_zero]
      · rw [baseWedge_apply]
        change _ = leftWedge (n + 1) (baseD E a) (leftWedge n (baseD E b) w)
        rw [ha, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ha, map_smul, map_smul, LinearMap.smul_apply]
        rfl
    · rintro _ ⟨w, hw, rfl⟩
      rw [baseWedge_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨w', hw'⟩ := (project_kernel F E n (w i)).mp (congrFun (LinearMap.mem_ker.mp hw) i)
      rw [← hw', baseWedge_apply, map_sum]
      exact Submodule.sum_mem _ fun k _ => baseSquare_wedge E n _ _ _

end Frame

section Complexes

local notation "upN" => ComplexShape.up ℕ
open scoped ZeroObject

/-- An additive map, as a morphism of `ℤ`-modules. -/
@[expose] def intHom {M N : ModuleCat.{0} ℤ} (g : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom (X := M) (Y := N)
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun z x => by
        have hx := Int.cast_smul_eq_zsmul ℤ z x
        have hy := Int.cast_smul_eq_zsmul ℤ z (g x)
        simp only [Int.cast_id] at hx hy
        exact (congrArg g hx).trans ((map_zsmul g z x).trans hy.symm) }

theorem intHom_apply {M N : ModuleCat.{0} ℤ} (g : M →+ N) (x : M) : intHom g x = g x := by rfl

/-- The shift `K[-1]` of a nonnegative complex, with the sign `-d` on the differential. -/
@[expose] def desuspend {C : Type*} [Category* C] [Abelian C] :
    CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj K :=
    { X := fun n => match n with
        | 0 => 0
        | n + 1 => K.X n
      d := fun i j => match i, j with
        | i + 1, j + 1 => -K.d i j
        | 0, _ => 0
        | _ + 1, 0 => 0
      shape := fun i j hij => by
        rcases i with _ | i <;> rcases j with _ | j
        · rfl
        · rfl
        · rfl
        · change -K.d i j = 0
          rw [K.shape i j (fun h => hij (congrArg (· + 1) h)), neg_zero]
      d_comp_d' := fun i j k _ _ => by
        rcases i with _ | i
        · exact zero_comp
        · rcases j with _ | j
          · exact zero_comp
          · rcases k with _ | k
            · exact comp_zero
            · change (-K.d i j) ≫ (-K.d j k) = 0
              rw [Preadditive.neg_comp, Preadditive.comp_neg, K.d_comp_d, neg_zero, neg_zero] }
  map {K L} g :=
    { f := fun n => match n with
        | 0 => 0
        | n + 1 => g.f n
      comm' := fun i j _ => by
        rcases i with _ | i
        · exact (isZero_zero C).eq_of_src _ _
        · rcases j with _ | j
          · exact (isZero_zero C).eq_of_tgt _ _
          · change g.f i ≫ (-L.d i j) = (-K.d i j) ≫ g.f j
            rw [Preadditive.comp_neg, Preadditive.neg_comp, g.comm] }
  map_id K := by
    ext n
    rcases n with _ | n
    · exact (isZero_zero C).eq_of_src _ _
    · rfl
  map_comp g g' := by
    ext n
    rcases n with _ | n
    · exact (isZero_zero C).eq_of_src _ _
    · rfl

/-- `d`-tuples of elements, as an endofunctor of `ℤ`-modules. This is the functor
`Ω¹_{R/ℤ} ⊗_R -` in the basis `dt₁, …, dt_d` supplied by a framing. -/
@[expose] def tuples (d : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ (Fin d → M)
  map {M N} g := intHom (M := ModuleCat.of ℤ (Fin d → M)) (N := ModuleCat.of ℤ (Fin d → N))
    { toFun := fun x i => g (x i)
      map_zero' := funext fun i => map_zero g.hom
      map_add' := fun x y => funext fun i => map_add g.hom (x i) (y i) }

instance tuplesAdditive (d : ℕ) : (tuples d).Additive where
  map_add := rfl

/-- The `i`th entry of a tuple. -/
@[expose] def entry {d : ℕ} (i : Fin d) : tuples d ⟶ 𝟭 (ModuleCat.{0} ℤ) where
  app M := intHom (M := ModuleCat.of ℤ (Fin d → M)) (N := M) (Pi.evalAddMonoidHom (fun _ => M) i)

variable (R)

/-- The relative de Rham complex `Ω^•_{E/R}` with its additive structure. -/
@[expose] def relForms : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  relDeRham R ⋙ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ R)).mapHomologicalComplex upN

/-- The complex `⨁ᵢ Ω^•_{E/R}`, one copy for each `dtᵢ`. -/
@[expose] def relFormsTuples (d : ℕ) : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  relForms R ⋙ (tuples d).mapHomologicalComplex upN

variable {R}

/-- The differential of `Ω^•_{E/ℤ}/F²`. -/
@[expose] def absD (E : Sm) (n : ℕ) :
    ModuleCat.of ℤ (Ω[E,n] ⧸ (baseSquare E n).toAddSubgroup) ⟶
      ModuleCat.of ℤ (Ω[E,n + 1] ⧸ (baseSquare E (n + 1)).toAddSubgroup) :=
  intHom (QuotientAddGroup.map (baseSquare E n).toAddSubgroup (baseSquare E (n + 1)).toAddSubgroup
    (deRhamDifferential (A := ℤ) (B := E.obj) n).toAddMonoidHom (baseSquare_d E n))

theorem absD_comp (E : Sm) (n : ℕ) : absD E n ≫ absD E (n + 1) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (deRhamDifferential (A := ℤ) (n + 1)
    (deRhamDifferential (A := ℤ) n x)) = 0
  rw [deRhamDifferential_comp_self]
  rfl

/-- The complex `Ω^•_{E/ℤ}/F²` of absolute forms modulo two base differentials. -/
@[expose] def absQuotient (E : Sm) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (Ω[E,n] ⧸ (baseSquare E n).toAddSubgroup))
    (absD E) (absD_comp E)

/-- The class of an absolute form modulo `F²`. -/
@[expose] def absMk (E : Sm) (n : ℕ) : Ω[E,n] →+ (absQuotient E).X n :=
  QuotientAddGroup.mk' (baseSquare E n).toAddSubgroup

theorem absMk_surjective (E : Sm) (n : ℕ) : Function.Surjective (absMk E n) :=
  QuotientAddGroup.mk_surjective

theorem absMk_eq_zero (E : Sm) (n : ℕ) (x : Ω[E,n]) : absMk E n x = 0 ↔ x ∈ baseSquare E n :=
  QuotientAddGroup.eq_zero_iff x

theorem absQuotient_d (E : Sm) (n : ℕ) (x : Ω[E,n]) :
    (absQuotient E).d n (n + 1) (absMk E n x) =
      absMk E (n + 1) (deRhamDifferential (A := ℤ) n x) := by
  have h : (absQuotient E).d n (n + 1) = absD E n :=
    CochainComplex.of_d (fun n => ModuleCat.of ℤ (Ω[E,n] ⧸ (baseSquare E n).toAddSubgroup))
      (absD E) n
  rw [h]
  rfl

/-- Pullback of classes modulo `F²` in one degree. -/
@[expose] def absPull {E E' : Sm} (g : E ⟶ E') (n : ℕ) :
    (absQuotient E).X n →+ (absQuotient E').X n :=
  QuotientAddGroup.map (baseSquare E n).toAddSubgroup (baseSquare E' n).toAddSubgroup
    (pull n g) (baseSquare_pull g n)

theorem absPull_mk {E E' : Sm} (g : E ⟶ E') (n : ℕ) (x : Ω[E,n]) :
    absPull g n (absMk E n x) = absMk E' n (pull n g x) := by rfl

/-- Pullback of absolute forms modulo `F²` along a map of smooth `R`-algebras. -/
@[expose] def absQuotientMap {E E' : Sm} (g : E ⟶ E') : absQuotient E ⟶ absQuotient E' where
  f n := intHom (absPull g n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := absMk_surjective E i x
    change (absQuotient E').d i (i + 1) (absPull g i (absMk E i x)) =
      absPull g (i + 1) ((absQuotient E).d i (i + 1) (absMk E i x))
    rw [absPull_mk, absQuotient_d, absQuotient_d, absPull_mk, ← pull_d]

theorem absQuotientMap_mk {E E' : Sm} (g : E ⟶ E') (n : ℕ) (x : Ω[E,n]) :
    (absQuotientMap g).f n (absMk E n x) = absMk E' n (pull n g x) := by rfl

variable (R) in
/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109, display (I.3.5.5.5). The complex
`Ω^•_{E/ℤ}/F²` of absolute forms modulo two base differentials, functorial in `E`. -/
@[expose] def absModSquare : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj := absQuotient
  map := absQuotientMap
  map_id E := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := absMk_surjective E n x
    exact (absQuotientMap_mk (𝟙 E) n x).trans (congrArg (absMk E n) (pull_id E n x))
  map_comp {E E' E''} g g' := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := absMk_surjective E n x
    exact (absQuotientMap_mk (g ≫ g') n x).trans (congrArg (absMk E'' n) (pull_comp g g' n x))

theorem project_baseSquare (E : Sm) (n : ℕ) (x : Ω[E,n]) (hx : x ∈ baseSquare E n) :
    project n E x = 0 := by
  match n, x, hx with
  | 0, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]
  | 1, x, hx => rw [(Submodule.mem_bot _).mp hx, map_zero]
  | n + 2, x, hx =>
    exact p28rel_square_induction E n ⊥ (project (n + 2) E).toAddMonoidHom
      (fun a b w => project_baseD E (n + 1) a _) x hx

/-- Projection of classes modulo `F²` to relative forms in one degree. -/
@[expose] def absProject (E : Sm) (n : ℕ) : (absQuotient E).X n →+ Ωr[E,n] :=
  QuotientAddGroup.lift (baseSquare E n).toAddSubgroup (project n E).toAddMonoidHom
    (project_baseSquare E n)

theorem absProject_mk (E : Sm) (n : ℕ) (x : Ω[E,n]) :
    absProject E n (absMk E n x) = project n E x := by rfl

variable (R) in
/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109, display (I.3.5.5.5). The projection
`Ω^•_{E/ℤ}/F² ⟶ Ω^•_{E/R}`, natural in `E`. -/
@[expose] def toRelative : absModSquare R ⟶ relForms R where
  app E :=
    { f := fun n => intHom (M := (absQuotient E).X n) (N := ((relForms R).obj E).X n)
        (absProject E n)
      comm' := fun i j hij => by
        obtain rfl : i + 1 = j := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := absMk_surjective E i x
        change (deRhamComplex R E.obj).d i (i + 1) (project i E x) =
          absProject E (i + 1) ((absQuotient E).d i (i + 1) (absMk E i x))
        rw [absQuotient_d, deRhamComplex_d, absProject_mk]
        exact (project_d E i x).symm }
  naturality E E' g := by
    ext n : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := absMk_surjective E n x
    exact project_pull g n x

theorem toRelative_mk (E : Sm) (n : ℕ) (x : Ω[E,n]) :
    ((toRelative R).app E).f n (absMk E n x) = project n E x := by rfl

variable {d : ℕ} (F : ZFrame d R)

private theorem p28rel_wedge_mk (E : Sm) (n : ℕ) (w w' : Fin d → Ω[E,n])
    (h : ∀ i, project n E (w i) = project n E (w' i)) :
    absMk E (n + 1) (baseWedge F E n w) = absMk E (n + 1) (baseWedge F E n w') := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, absMk_eq_zero, baseSquare_eq_second F]
  refine ⟨w - w', LinearMap.mem_ker.mpr (funext fun i => ?_), rfl⟩
  change project n E (w i - w' i) = 0
  rw [map_sub, h, sub_self]

/-- The map `(wᵢ) ↦ ∑ᵢ dtᵢ ∧ wᵢ` from tuples of relative forms to absolute forms modulo `F²`,
computed with any absolute lifts of the `wᵢ` (`wedgeBase_project`). -/
@[expose] def wedgeBase (E : Sm) (n : ℕ) : (Fin d → Ωr[E,n]) →+ (absQuotient E).X (n + 1) :=
  AddMonoidHom.mk' (fun w => absMk E (n + 1)
    (baseWedge F E n fun i => Function.surjInv (project_surjective E n) (w i))) fun w w' => by
      rw [← map_add, ← map_add]
      refine p28rel_wedge_mk F E n _ _ fun i => ?_
      have e (y : Ωr[E,n]) : project n E (Function.surjInv (project_surjective E n) y) = y :=
        Function.surjInv_eq _ y
      change _ = project n E (_ + _)
      rw [map_add, e, e, e]
      rfl

theorem wedgeBase_project (E : Sm) (n : ℕ) (w : Fin d → Ω[E,n]) :
    wedgeBase F E n (fun i => project n E (w i)) = absMk E (n + 1) (baseWedge F E n w) :=
  p28rel_wedge_mk F E n _ _ fun _ => Function.surjInv_eq _ _

theorem wedgeBase_d (E : Sm) (n : ℕ) (w : Fin d → Ωr[E,n]) :
    (absQuotient E).d (n + 1) (n + 2) (wedgeBase F E n w) =
      -wedgeBase F E (n + 1) (fun i => deRhamDifferential (A := R) n (w i)) := by
  choose v hv using fun i => project_surjective E n (w i)
  obtain rfl : (fun i => project n E (v i)) = w := funext hv
  simp only [← project_d]
  rw [wedgeBase_project, wedgeBase_project, absQuotient_d, d_baseWedge, map_neg]

theorem wedgeBase_pull {E E' : Sm} (g : E ⟶ E') (n : ℕ) (w : Fin d → Ωr[E,n]) :
    (absQuotientMap g).f (n + 1) (wedgeBase F E n w) =
      wedgeBase F E' n (fun i => ((relDeRham R).map g).f n (w i)) := by
  choose v hv using fun i => project_surjective E n (w i)
  obtain rfl : (fun i => project n E (v i)) = w := funext hv
  have h : (fun i => ((relDeRham R).map g).f n (project n E (v i))) =
      fun i => project n E' (pull n g (v i)) := funext fun i => (project_pull g n (v i)).symm
  rw [h, wedgeBase_project, wedgeBase_project, absQuotientMap_mk, baseWedge_apply,
    baseWedge_apply, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => pull_leftWedge g n _ _)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109, display (I.3.5.5.5). The inclusion
`Ω¹_{R/ℤ} ⊗_R Ω^•_{E/R}[-1] ⟶ Ω^•_{E/ℤ}/F²`, `dtᵢ ⊗ w ↦ dtᵢ ∧ w`, natural in `E`. -/
@[expose] def fromBase : relFormsTuples R d ⋙ desuspend ⟶ absModSquare R where
  app E :=
    { f := fun n => match n with
        | 0 => 0
        | n + 1 => intHom (M := ModuleCat.of ℤ (Fin d → ((relForms R).obj E).X n))
            (N := (absQuotient E).X (n + 1)) (wedgeBase F E n)
      comm' := fun i j hij => by
        obtain rfl : i + 1 = j := hij
        rcases i with _ | i
        · exact (isZero_zero _).eq_of_src _ _
        · refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
          change (absQuotient E).d (i + 1) (i + 2) (wedgeBase F E i w) =
            wedgeBase F E (i + 1) (-fun k => (deRhamComplex R E.obj).d i (i + 1) (w k))
          refine (wedgeBase_d F E i w).trans ?_
          rw [deRhamComplex_d]
          exact (map_neg (wedgeBase F E (i + 1)) _).symm }
  naturality E E' g := by
    ext n : 1
    rcases n with _ | n
    · exact (isZero_zero _).eq_of_src _ _
    · refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
      exact (wedgeBase_pull F g n w).symm

theorem fromBase_toRelative : fromBase F ≫ toRelative R = 0 := by
  ext E n : 3
  rcases n with _ | n
  · exact (isZero_zero _).eq_of_src _ _
  · refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    choose v hv using fun i => project_surjective E n (w i)
    obtain rfl : (fun i => project n E (v i)) = w := funext hv
    change ((toRelative R).app E).f (n + 1) (wedgeBase F E n _) = 0
    rw [wedgeBase_project, toRelative_mk]
    exact project_baseWedge F E n v

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109, display (I.3.5.5.5). The Katz–Oda
sequence `0 ⟶ ⨁ᵢ Ω^•_{E/R}[-1] ⟶ Ω^•_{E/ℤ}/F² ⟶ Ω^•_{E/R} ⟶ 0` of functors of the
smooth `R`-algebra `E`. -/
@[expose] def katzOdaSequence : ShortComplex (Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (fromBase F) (toRelative R) (fromBase_toRelative F)

/-- Exactness of the Katz–Oda sequence in each positive degree. -/
theorem wedgeBase_exact (E : Sm) (n : ℕ) :
    Function.Injective (wedgeBase F E n) ∧
      (∀ x, ((toRelative R).app E).f (n + 1) x = 0 ↔ ∃ w, wedgeBase F E n w = x) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    choose v hv using fun i => project_surjective E n (w i)
    obtain rfl : (fun i => project n E (v i)) = w := funext hv
    rw [wedgeBase_project, absMk_eq_zero, baseSquare_eq_second F, mem_second] at hw
    exact funext fun i => (component_baseWedge F E n i v).symm.trans (hw.2 i)
  · intro x
    obtain ⟨x, rfl⟩ := absMk_surjective E (n + 1) x
    rw [toRelative_mk]
    constructor
    · intro h
      obtain ⟨v, rfl⟩ := (project_kernel F E n x).mp h
      exact ⟨_, wedgeBase_project F E n v⟩
    · rintro ⟨w, hw⟩
      choose v hv using fun i => project_surjective E n (w i)
      obtain rfl : (fun i => project n E (v i)) = w := funext hv
      rw [← toRelative_mk, ← hw, wedgeBase_project, toRelative_mk]
      exact project_baseWedge F E n v

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109, display (I.3.5.5.5). The Katz–Oda
sequence is a short exact sequence of complexes for every smooth `R`-algebra. -/
theorem katzOdaSequence_shortExact (E : Sm) (n : ℕ) :
    ((katzOdaSequence F).map ((evaluation _ _).obj E ⋙ HomologicalComplex.eval _ upN n)).ShortExact := by
  have hs : Function.Surjective (((toRelative R).app E).f n) := fun y => by
    obtain ⟨x, rfl⟩ := project_surjective E n y
    exact ⟨absMk E n x, rfl⟩
  rcases n with _ | n
  · refine ModuleCat.shortComplex_shortExact _ (fun x => ?_) (fun x y _ => ?_) hs
    · constructor
      · intro hx
        obtain ⟨x, rfl⟩ := absMk_surjective E 0 x
        refine ⟨0, ?_⟩
        have h : x = 0 := project_zero_injective E
          ((toRelative_mk E 0 x).symm.trans (hx.trans (map_zero _).symm))
        rw [h]
        exact (map_zero _).trans (map_zero _).symm
      · rintro ⟨y, rfl⟩
        exact ConcreteCategory.congr_hom
          ((isZero_zero _).eq_of_src (((fromBase F).app E).f 0 ≫ ((toRelative R).app E).f 0) 0) y
    · exact (ModuleCat.subsingleton_of_isZero (isZero_zero (ModuleCat ℤ))).elim x y
  · obtain ⟨hi, he⟩ := wedgeBase_exact F E n
    exact ModuleCat.shortComplex_shortExact _ he hi hs

end Complexes


end KatzOda

section Global

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry KaehlerDifferential
open SpecialComparison SpecialComparison.GaussManin GlobalFibre RelativeTotal RelativeNerve

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "upN" => ComplexShape.up ℕ
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ R)) upN
local notation "K" => relChartComplex f (specialModules F ⋙ normalization R)
local notation "L" => relChartComplex f (relDeRham R)
local notation "R₁" => ModuleCat.restrictScalars (algebraMap ℤ R)

/-- The Katz–Oda sequence on the affine étale charts of `X`. -/
@[expose] def chartSequence :
    ShortComplex (CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (chartMap f (fromBase F)) (chartMap f (toRelative R)) (by
    ext n : 1
    apply NatTrans.ext
    funext V
    exact HomologicalComplex.congr_hom
      (congr_app (fromBase_toRelative F) ((relChartRings f).obj V)) n)

theorem chartSequence_shortExact : (chartSequence F f).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ShortComplex.shortExact_of_app
  intro V
  exact katzOdaSequence_shortExact F ((relChartRings f).obj V) n

/-- The Katz–Oda sequence of complexes of étale sheaves on `X`. -/
@[expose] def sheafSequence :=
  (chartSequence F f).map ((sheafify X ℤ).mapHomologicalComplex upN)

theorem sheafSequence_shortExact : (sheafSequence F f).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (chartSequence_shortExact F f) n).map_of_exact (sheafify X ℤ)

/-- The left term on charts is the shift by minus one of the tuples of relative forms. -/
@[expose] def chartDesuspension (d : ℕ) :
    IsDesuspension (relChartComplex f (relFormsTuples R d ⋙ desuspend))
      (relChartComplex f (relFormsTuples R d)) where
  zero := Functor.isZero _ fun V => isZero_zero _
  iso n := Iso.refl ((relChartComplex f (relFormsTuples R d)).X n)
  comm n := by
    apply NatTrans.ext
    funext V
    exact (Category.comp_id _).trans (congrArg Neg.neg (Category.id_comp _).symm)

/-- Relative forms on charts, with additive structure. -/
theorem chart_relForms : (U).obj (L) = relChartComplex f (relForms R) := by rfl

/-- The `i`th entry of a tuple of relative forms, as a map of complexes natural in `E`. -/
@[expose] def entryForms (i : Fin d) : relFormsTuples R d ⟶ relForms R :=
  Functor.whiskerLeft (relForms R) (NatTrans.mapHomologicalComplex (entry i) upN) ≫
    Functor.whiskerLeft (relForms R) (Functor.mapHomologicalComplexIdIso _ upN).hom

theorem entryForms_apply (i : Fin d) (E : ObjectProperty.FullSubcategory (smoothAlgebras R)) (n : ℕ)
    (w : Fin d → ((relForms R).obj E).X n) :
    ((entryForms (d := d) i).app E).f n w = w i := by rfl

/-- The connecting homomorphism `ℍʲ(X, Ω^•_{X/R}) ⟶ ℍʲ⁺¹(X, ⨁ᵢ Ω^•_{X/R}[-1])` of the Katz–Oda
sequence, with the target written as `ℍʲ(X, ⨁ᵢ Ω^•_{X/R})`. -/
def katzOdaTotal : (chartH X j).obj ((U).obj (L)) ⟶
    (chartH X j).obj (relChartComplex f (relFormsTuples R d)) :=
  hyperConnecting (sectionsFunctor X ℤ) j (sheafSequence_shortExact F f)
    ((chartDesuspension f d).map (sheafify X ℤ))

theorem katzOdaTotal_def : katzOdaTotal F f j =
    hyperConnecting (sectionsFunctor X ℤ) j (sheafSequence_shortExact F f)
      ((chartDesuspension f d).map (sheafify X ℤ)) := by rfl

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The `i`th component of the Katz–Oda connecting
homomorphism on `Hʲ_dR(X/R)`. -/
def katzOdaOperator (i : Fin d) : (R₁).obj (relDeRhamCoh f j) ⟶ (R₁).obj (relDeRhamCoh f j) :=
  let e := (deRham_identification F f j).val
  e.hom ≫ katzOdaTotal F f j ≫ (chartH X j).map (chartMap f (entryForms i)) ≫ e.inv

theorem katzOdaOperator_def (i : Fin d) : katzOdaOperator F f j i =
    (deRham_identification F f j).val.hom ≫ katzOdaTotal F f j ≫
      (chartH X j).map (chartMap f (entryForms i)) ≫
        (deRham_identification F f j).val.inv := by rfl

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The ordinary Gauss–Manin connection of Katz and
Oda on `Hʲ_dR(X/R)`, in the direction `∂/∂tᵢ` of the base. It is the `dtᵢ`-component of the
connecting homomorphism of `0 ⟶ Ω¹_{R/ℤ} ⊗ Ω^•_{X/R}[-1] ⟶ Ω^•_{X/ℤ}/F² ⟶ Ω^•_{X/R} ⟶ 0`. -/
def katzOdaConnection (i : Fin d) : relDeRhamCoh f j →+ relDeRhamCoh f j :=
  (katzOdaOperator F f j i).hom.toAddMonoidHom

local notation "W" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (RingHom.comp (constIncl R) (algebraMap ℤ R))) upN
local notation "P" => relChartComplex f (RelativeNerve.normalized F)
local notation "Hq" => relCoh f (relativeComplex F) j
local notation "HdR" => relDeRhamCoh f j
local notation "A₁" => ModuleCat.restrictScalars (RingHom.comp (constIncl R) (algebraMap ℤ R))

/-- The operator `Dᵢ` of the `q`-connection on the normalized expanded nerves of the affine
étale charts of `X`. -/
@[expose] def jacksonOperator (i : Fin d) : (W).obj (P) ⟶ (W).obj (P) where
  f n :=
    { app := fun V => intHom (M := (((W).obj (P)).X n).obj V) (N := (((W).obj (P)).X n).obj V)
        (((normalizedConnection F ((relChartRings f).obj V)).term n).D i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (normalized_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (normalizedConnection F ((relChartRings f).obj V)).comm_d m n i x)

/-- The connecting cocycle in all base directions, as a map of chart complexes. -/
private def p28rel_cocycle : (U).obj (K) ⟶ relChartComplex f (relFormsTuples R d) where
  f n :=
    { app := fun V => intHom (M := (((U).obj (K)).X n).obj V)
        (N := ((relChartComplex f (relFormsTuples R d)).X n).obj V)
        (AddMonoidHom.pi fun i => connecting F ((relChartRings f).obj V) n i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
        (connecting_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
      connecting_d F ((relChartRings f).obj V) m n i x)

/-- The graded absolute lift of special cochains, modulo `F²`. -/
private def p28rel_lift (n : ℕ) : ((U).obj (K)).X n ⟶ (chartSequence F f).X₂.X n where
  app V := intHom (M := (((U).obj (K)).X n).obj V)
    (N := ((chartSequence F f).X₂.X n).obj V)
    ((absMk ((relChartRings f).obj V) n).comp (specialLift F ((relChartRings f).obj V) n))
  naturality _ V₂ g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (absMk ((relChartRings f).obj V₂) n)
      (specialLift_natural F n ((relChartRings f).map g) x))

private theorem p28rel_lift_project (n : ℕ) :
    p28rel_lift F f n ≫ (chartSequence F f).g.f n =
      ((U).map (chartMap f (specialToForms F))).f n := by
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    specialLift_project F ((relChartRings f).obj V) n x)

private theorem p28rel_lift_obstruction (E : ObjectProperty.FullSubcategory (smoothAlgebras R))
    (n : ℕ) (x : ((specialModules F ⋙ normalization R).obj E).X n) :
    (absQuotient E).d n (n + 1) (absMk E n (specialLift F E n x)) -
        absMk E (n + 1) (specialLift F E (n + 1)
          (((specialModules F ⋙ normalization R).obj E).d n (n + 1) x)) =
      wedgeBase F E n (fun i => connecting F E n i x) := by
  have h : (fun i => connecting F E n i x) =
      fun i => project n E (specialLift F E n (specialD F E n i x)) := funext fun i =>
    (connecting_apply F E n i x).trans (specialLift_project F E n _).symm
  rw [h, wedgeBase_project, absQuotient_d, ← map_sub, specialLift_d, add_sub_cancel_left,
    baseWedge_apply]

private theorem p28rel_lift_d (n : ℕ) :
    p28rel_lift F f n ≫ (chartSequence F f).X₂.d n (n + 1) -
        ((U).obj (K)).d n (n + 1) ≫ p28rel_lift F f (n + 1) =
      (p28rel_cocycle F f).f n ≫ ((chartDesuspension f d).iso n).inv ≫
        (chartSequence F f).f.f (n + 1) := by
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    p28rel_lift_obstruction F ((relChartRings f).obj V) n x)

private theorem p28rel_total :
    (chartH X j).map ((U).map (chartMap f (specialToForms F))) ≫ katzOdaTotal F f j =
      (chartH X j).map (p28rel_cocycle F f) := by
  refine hyperConnecting_lift (sectionsFunctor X ℤ) j (sheafSequence_shortExact F f)
    ((chartDesuspension f d).map (sheafify X ℤ))
    (fun n => (sheafify X ℤ).map (p28rel_lift F f n))
    (((sheafify X ℤ).mapHomologicalComplex upN).map ((U).map (chartMap f (specialToForms F))))
    (((sheafify X ℤ).mapHomologicalComplex upN).map (p28rel_cocycle F f)) (fun n => ?_) (fun n => ?_)
  · exact ((sheafify X ℤ).map_comp _ _).symm.trans
      (congrArg (sheafify X ℤ).map (p28rel_lift_project F f n))
  · have h := congrArg (sheafify X ℤ).map (p28rel_lift_d F f n)
    rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    exact h.trans (congrArg (_ ≫ ·) ((sheafify X ℤ).map_comp _ _))

/-- On charts, reduction followed by the connecting cocycle is `Dᵢ` followed by reduction. -/
private theorem p28rel_chart_square (i : Fin d) :
    chartReduction F f ≫ p28rel_cocycle F f ≫ chartMap f (entryForms i) =
      jacksonOperator F f i ≫ chartReduction F f ≫ (U).map (chartMap f (specialToForms F)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let E := (relChartRings f).obj V
  change connecting F E n i (((chartReduction F f).f n).app V x) =
    ((specialToForms F).app E).f n (((chartReduction F f).f n).app V
      (((normalizedConnection F E).term n).D i x))
  erw [chartReduction_apply, chartReduction_apply, connecting_apply, specialD_reduce]

/-- The connecting cocycle `connecting F` of `GaussManin/Cocycle.lean` in the direction `i`, as a
map of complexes on the affine étale charts of `X`. -/
@[expose] def connectingCocycle (i : Fin d) : (U).obj (K) ⟶ (U).obj (L) where
  f n :=
    { app := fun V => intHom (M := (((U).obj (K)).X n).obj V) (N := (((U).obj (L)).X n).obj V)
        (connecting F ((relChartRings f).obj V) n i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (connecting_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      connecting_d F ((relChartRings f).obj V) m n i x)

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The Katz–Oda operator is computed by the roof
`Ω^•_{X/R} ⟵ K ⟶ Ω^•_{X/R}`, where `K` is the special fibre of the normalized expanded nerve, the
left arrow is the comparison with forms and the right arrow is the connecting cocycle.
Deviation: the right side is the formula by which `SpecialComparison.GaussManin.ordinaryOperator`
is defined. That definition is not exposed by its module, so the operator is written out here. -/
theorem katzOdaOperator_eq_roof (i : Fin d) :
    haveI := chart_forms_iso F f j
    katzOdaOperator F f j i = (deRham_identification F f j).val.hom ≫
      inv ((chartH X j).map ((U).map (chartMap f (specialToForms F)))) ≫
        (chartH X j).map (connectingCocycle F f i) ≫ (deRham_identification F f j).val.inv := by
  have := chart_forms_iso F f j
  have h : p28rel_cocycle F f ≫ chartMap f (entryForms i) = connectingCocycle F f i := by
    ext n : 1
    apply NatTrans.ext
    funext V
    rfl
  have ht : katzOdaTotal F f j = inv ((chartH X j).map ((U).map (chartMap f (specialToForms F)))) ≫
      (chartH X j).map (p28rel_cocycle F f) := (IsIso.eq_inv_comp _).mpr (p28rel_total F f j)
  have h' := congrArg (chartH X j).map h
  rw [Functor.map_comp] at h'
  simp only [katzOdaOperator, ht, Category.assoc]
  let e := (deRham_identification F f j).val
  let v := inv ((chartH X j).map ((U).map (chartMap f (specialToForms F))))
  exact (congrArg (fun z => e.hom ≫ v ≫ z) (Category.assoc _ _ _).symm).trans
    (congrArg (fun z => e.hom ≫ v ≫ z ≫ e.inv) h')

/-- The additive operator `Dᵢ` on `Hʲ_q(X/R)`, the hypercohomology of `jacksonOperator`. -/
@[expose] def qOperator (i : Fin d) : (A₁).obj (Hq) ⟶ (A₁).obj (Hq) :=
  let e := (taylor_identification F f j).val
  e.hom ≫ (chartH X j).map (jacksonOperator F f i) ≫ e.inv

/-- Reduction modulo `h`, `Hʲ_q(X/R) ⟶ Hʲ_dR(X/R)`: the map on hypercohomology induced by
specializing normalized cochains at `h = 0` and mapping them to relative forms. -/
@[expose] def reduction₀ : (A₁).obj (Hq) ⟶ (R₁).obj (HdR) :=
  let a := (taylor_identification F f j).val
  let e := (deRham_identification F f j).val
  a.hom ≫ (chartH X j).map (chartReduction F f) ≫
    (chartH X j).map ((U).map (chartMap f (specialToForms F))) ≫ e.inv

theorem reduction₀_square (i : Fin d) :
    reduction₀ F f j ≫ katzOdaOperator F f j i = qOperator F f j i ≫ reduction₀ F f j := by
  let H := chartH X j
  let v := (U).map (chartMap f (specialToForms F))
  have h : H.map (chartReduction F f) ≫ H.map v ≫ katzOdaTotal F f j ≫
        H.map (chartMap f (entryForms i)) =
      H.map (jacksonOperator F f i) ≫ H.map (chartReduction F f) ≫ H.map v := by
    have h₁ := congrArg (fun z => H.map (chartReduction F f) ≫ z ≫
      H.map (chartMap f (entryForms i))) (p28rel_total F f j)
    have h₂ := congrArg H.map (p28rel_chart_square F f i)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (h₁.trans ?_)
    refine (congrArg (_ ≫ ·) (H.map_comp _ _).symm).trans ((H.map_comp _ _).symm.trans ?_)
    exact h₂.trans ((H.map_comp _ _).trans (congrArg (_ ≫ ·) (H.map_comp _ _)))
  have h' := congrArg (fun z => (taylor_identification F f j).val.hom ≫ z ≫
    (deRham_identification F f j).val.inv) h
  simp only [Category.assoc] at h'
  simp only [reduction₀, katzOdaOperator, qOperator, Category.assoc, Iso.inv_hom_id_assoc]
  exact h'

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)

theorem jacksonOperator_commute (i k : Fin d) :
    jacksonOperator F f k ≫ jacksonOperator F f i =
      jacksonOperator F f i ≫ jacksonOperator F f k := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).comm i k x)

theorem jacksonOperator_leibniz (i : Fin d) (r : Ah(R)) :
    (W).map (chartScalar X (P) r) ≫ jacksonOperator F f i =
      (W).map (chartScalar X (P) (F.lift.partialOp i r)) +
        jacksonOperator F f i ≫ (W).map (chartScalar X (P) (F.lift.shift i r)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).leibniz i r x)

private theorem p28rel_scalar (r : Ah(R)) :
    (taylor_identification F f j).val.hom ≫ (chartH X j).map ((W).map (chartScalar X (P) r)) ≫
      (taylor_identification F f j).val.inv = (A₁).map (r • 𝟙 (Hq)) := by
  rw [← Category.assoc, ← (taylor_identification F f j).property r, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem qOperator_commute (i k : Fin d) :
    qOperator F f j k ≫ qOperator F f j i = qOperator F f j i ≫ qOperator F f j k := by
  have h := congrArg (chartH X j).map (jacksonOperator_commute F f i k)
  rw [Functor.map_comp, Functor.map_comp] at h
  simp only [qOperator, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h]

theorem qOperator_leibniz (i : Fin d) (r : Ah(R)) :
    (A₁).map (r • 𝟙 (Hq)) ≫ qOperator F f j i =
      (A₁).map (F.lift.partialOp i r • 𝟙 (Hq)) +
        qOperator F f j i ≫ (A₁).map (F.lift.shift i r • 𝟙 (Hq)) := by
  have h := congrArg (chartH X j).map (jacksonOperator_leibniz F f i r)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp] at h
  rw [← p28rel_scalar, ← p28rel_scalar, ← p28rel_scalar]
  simp only [qOperator, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The `q`-connection on `Hʲ_q(X/R)`: the operators
induced on hypercohomology by the base Jackson derivatives of the normalized expanded nerves. -/
@[expose] def qConnection : QConnection F (Hq) where
  D i := (qOperator F f j i).hom.toAddMonoidHom
  comm i k x := ConcreteCategory.congr_hom (qOperator_commute F f j i k) x
  leibniz i r x := ConcreteCategory.congr_hom (qOperator_leibniz F f j i r) x

theorem reduction₀_smul (r : Ah(R)) :
    (A₁).map (r • 𝟙 (Hq)) ≫ reduction₀ F f j =
      reduction₀ F f j ≫ (R₁).map (constAug R r • 𝟙 (HdR)) := by
  let H := chartH X j
  let e := (deRham_identification F f j).val
  let v := chartMap f (specialToForms F)
  let x := (U).map (chartScalar X (K) (constAug R r))
  let y := (U).map (chartScalar X (L) (constAug R r))
  have hv : H.map x ≫ H.map ((U).map v) = H.map ((U).map v) ≫ H.map y := by
    unfold x y
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, scalar_natural,
      Functor.map_comp]
  have hw := congrArg H.map (chartReduction_scalar F f r)
  rw [Functor.map_comp, Functor.map_comp] at hw
  have he : H.map y ≫ e.inv = e.inv ≫ (R₁).map (constAug R r • 𝟙 (HdR)) := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← (deRham_identification F f j).property (constAug R r),
      Category.assoc, e.hom_inv_id, Category.comp_id, e.hom_inv_id_assoc]
  unfold reduction₀
  rw [← Category.assoc, (taylor_identification F f j).property,
    Category.assoc, ← Category.assoc (H.map _), hw, Category.assoc, ← Category.assoc (H.map x),
    hv, Category.assoc, he]
  simp only [Category.assoc]
  rfl

/-- Reduction modulo `h` on `Hʲ_q(X/R)`, linear along `R⟦h⟧ → R`, `h ↦ 0`. -/
@[expose] def deRhamReduction : (Hq) ⟶ (ModuleCat.restrictScalars (constAug R)).obj (HdR) :=
  ModuleCat.ofHom (X := Hq) (Y := (ModuleCat.restrictScalars (constAug R)).obj (HdR))
    { toFun := fun x => reduction₀ F f j x
      map_add' := fun x y => map_add (reduction₀ F f j).hom x y
      map_smul' := fun r x => ConcreteCategory.congr_hom (reduction₀_smul F f j r) x }

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. Reduction modulo `h` carries the operators of the
`q`-connection on `Hʲ_q(X/R)` to the Katz–Oda connection on `Hʲ_dR(X/R)`. -/
theorem deRhamReduction_qConnection (i : Fin d) (x : Hq) :
    (show HdR from deRhamReduction F f j ((qConnection F f j).D i x)) =
      katzOdaConnection F f j i (deRhamReduction F f j x) :=
  (ConcreteCategory.congr_hom (reduction₀_square F f j i) x).symm

local notation "t" => algebraMap S Ah(R) h
local notation "adj" => ModuleCat.extendRestrictScalarsAdj (constAug R)

private theorem p28rel_mono (hr : IsSMulRegular (Hq) t) :
    Mono ((chartH X j).map ((W).map (chartScalar X (P) t))) := by
  let a := (taylor_identification F f j).val
  let g := (A₁).map (t • 𝟙 (Hq))
  have hg : Mono g := (ModuleCat.mono_iff_injective _).mpr hr
  have : (chartH X j).map ((W).map (chartScalar X (P) t)) = a.inv ≫ g ≫ a.hom := by
    rw [(taylor_identification F f j).property t, a.inv_hom_id_assoc]
  rw [this]
  infer_instance

private theorem p28rel_surjective (hr : IsSMulRegular (relCoh f (relativeComplex F) (j + 1)) t) :
    Function.Surjective (deRhamReduction F f j) := by
  have he := (chart_exact F f j).2 (p28rel_mono F f (j + 1) hr)
  have := chart_forms_iso F f j
  have hs : Epi (reduction₀ F f j) := by
    unfold reduction₀
    infer_instance
  exact (ModuleCat.epi_iff_surjective (reduction₀ F f j)).mp hs

private theorem p28rel_kernel (y : Hq) (hy : deRhamReduction F f j y = 0) :
    ∃ x : Hq, t • x = y := by
  let u := (taylor_identification F f j).val
  have := chart_forms_iso F f j
  let v := asIso ((chartH X j).map ((U).map (chartMap f (specialToForms F)))) ≪≫
    (deRham_identification F f j).val.symm
  have hv : Function.Injective v.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hu : Function.Injective u.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hy' : v.hom ((chartH X j).map (chartReduction F f) (u.hom y)) = 0 := hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (chart_exact F f j).1 (u.hom y)
    (hv (hy'.trans (map_zero v.hom.hom).symm))
  obtain ⟨x, hx⟩ := u.toLinearEquiv.surjective z
  exact ⟨x, hu ((ConcreteCategory.congr_hom ((taylor_identification F f j).property t) x).trans
    ((congrArg ((chartH X j).map ((W).map (chartScalar X (P) t))) hx).trans hz))⟩

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. For `f` proper with finite projective relative
de Rham cohomology, reduction modulo `h` identifies `Hʲ_q(X/R) ⊗ R` with `Hʲ_dR(X/R)`. -/
theorem deRhamReduction_isIso [IsProper f]
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    IsIso (((adj).homEquiv (Hq) (HdR)).symm (deRhamReduction F f j)) := by
  have ht : constAug R t = 0 := by
    change t ∈ RingHom.ker (constAug R)
    rw [Projectivity.ker_constAug R]
    exact Ideal.subset_span rfl
  exact Projectivity.isIso_specialFibre t (constAug R)
    (fun r => ⟨constIncl R r, RelativeTotal.constAug_constIncl r⟩) ht (deRhamReduction F f j)
    (p28rel_surjective F f j (proper_regular F f (j + 1) hp)) (p28rel_kernel F f j)

end Global

section Connection

open CategoryTheory AlgebraicGeometry RelativeTotal SpecialComparison.GaussManin

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)
local notation "Hq" => relCoh f (relativeComplex F) j
local notation "HdR" => relDeRhamCoh f j

theorem katzOdaConnection_apply (i : Fin d) (x : HdR) :
    katzOdaConnection F f j i x = katzOdaOperator F f j i x := by rfl

theorem deRhamReduction_smul (r : Ah(R)) (x : Hq) :
    (show HdR from deRhamReduction F f j (r • x)) =
      constAug R r • (show HdR from deRhamReduction F f j x) :=
  (deRhamReduction F f j).hom.map_smul r x

theorem deRhamReduction_add (x y : Hq) :
    (show HdR from deRhamReduction F f j (x + y)) =
      (show HdR from deRhamReduction F f j x) + (show HdR from deRhamReduction F f j y) :=
  (deRhamReduction F f j).hom.map_add x y

private theorem p28rel_shift_mod (i : Fin d) (a : Ah(R)) :
    constAug R (F.lift.shift i a) = constAug R a := by
  have hdiff := congrArg (constAug R) (F.lift.partial_difference i a)
  have ht : constAug R (algebraMap S _ h) = 0 := by
    apply RingHom.mem_ker.mp
    rw [Projectivity.ker_constAug R]
    exact Ideal.subset_span rfl
  rw [map_mul, map_mul, map_sub, ht, zero_mul, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff.symm

private theorem p28rel_partial_t (i : Fin d) : F.lift.partialOp i (F.lift.t i) = 1 := by
  have hh : algebraMap S Ah(R) h = algebraMap S Ah(R) Polynomial.X - 1 :=
    (map_sub (algebraMap S Ah(R)) Polynomial.X 1).trans (by rw [map_one])
  apply F.lift.ht_regular i
  beta_reduce
  rw [F.lift.partial_difference, F.lift.shift_t, ite_eq_left rfl, hh, sub_mul, one_mul, mul_one]

/-- The Leibniz rule of the Katz–Oda connection on reductions of `q`-classes. -/
theorem katzOdaConnection_reduction_smul (i : Fin d) (r : Ah(R)) (x : Hq) :
    katzOdaConnection F f j i (constAug R r • (show HdR from deRhamReduction F f j x)) =
      constAug R (F.lift.partialOp i r) • (show HdR from deRhamReduction F f j x) +
        constAug R r • katzOdaConnection F f j i (deRhamReduction F f j x) := by
  have h := deRhamReduction_qConnection F f j i (r • x)
  rw [(qConnection F f j).leibniz, deRhamReduction_add, deRhamReduction_smul,
    deRhamReduction_smul, p28rel_shift_mod, deRhamReduction_qConnection] at h
  exact (congrArg (katzOdaConnection F f j i) (deRhamReduction_smul F f j r x)).symm.trans h.symm

section Proper

variable [IsProper f]

theorem deRhamReduction_surjective
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    Function.Surjective (deRhamReduction F f j) :=
  p28rel_surjective F f j (proper_regular F f (j + 1) hp)

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The Katz–Oda connection is flat: its components
in the coordinate directions of the base commute. -/
theorem katzOdaConnection_comm
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (i k : Fin d) (v : HdR) :
    katzOdaConnection F f j i (katzOdaConnection F f j k v) =
      katzOdaConnection F f j k (katzOdaConnection F f j i v) := by
  obtain ⟨x, rfl⟩ := deRhamReduction_surjective F f j hp v
  have h := congrArg (fun y => (show HdR from deRhamReduction F f j y))
    ((qConnection F f j).comm i k x)
  simp only [deRhamReduction_qConnection] at h
  exact h

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The ordinary Leibniz rule of the Katz–Oda
connection over `R`. The coefficient is the derivative `∂r/∂tᵢ`, written as the value at `h = 0`
of the Jackson derivative of the constant lift of `r`. -/
theorem katzOdaConnection_leibniz
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (i : Fin d) (r : R) (v : HdR) :
    katzOdaConnection F f j i (r • v) =
      constAug R (F.lift.partialOp i (constIncl R r)) • v + r • katzOdaConnection F f j i v := by
  obtain ⟨x, rfl⟩ := deRhamReduction_surjective F f j hp v
  have h := katzOdaConnection_reduction_smul F f j i (constIncl R r) x
  rw [RelativeTotal.constAug_constIncl] at h
  exact h

/-- The Katz–Oda connection is nonzero in every base direction as soon as `Hʲ_dR(X/R)` is. -/
theorem katzOdaConnection_ne_zero
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    [Nontrivial (HdR)] (i : Fin d) : katzOdaConnection F f j i ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : HdR)
  obtain ⟨x, rfl⟩ := deRhamReduction_surjective F f j hp v
  have h := katzOdaConnection_reduction_smul F f j i (F.lift.t i) x
  rw [p28rel_partial_t, map_one, one_smul, h0] at h
  have h' : (0 : HdR) = (show HdR from deRhamReduction F f j x) +
    constAug R (F.lift.t i) • (0 : HdR) := h
  rw [smul_zero, add_zero] at h'
  exact hv h'.symm

/-- Paper: Complete Corollary I.3.5.5.2 and Proposition A.7.3.12, pp. 109, 581. Let `X` be proper
and smooth over `R` with every `Hⁿ_dR(X/R)` finite projective. The operators of `qConnection`
commute and satisfy `Dᵢ(rv) = Dᵢ(r)v + γᵢ(r)Dᵢ(v)` on `Hʲ_q(X/R)`; this is the type of
`qConnection`. Reduction modulo `h` induces an isomorphism `Hʲ_q(X/R) ⊗ R ≅ Hʲ_dR(X/R)` which
carries `Dᵢ` to the `dtᵢ`-component of the connecting map of
`0 ⟶ Ω¹_{R/ℤ} ⊗ Ω^•_{X/R}[-1] ⟶ Ω^•_{X/ℤ}/F² ⟶ Ω^•_{X/R} ⟶ 0`, the ordinary Gauss–Manin
connection, which is itself flat and satisfies the ordinary Leibniz rule.
Deviation: the sequence is the one of Katz and Oda for forms on `X`. The print first writes it for
a divided power envelope and then evaluates on `X`. -/
theorem qOmegaRel_gaussManin
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    let η := (ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (Hq)
    (∃ e : (ModuleCat.extendScalars (constAug R)).obj (Hq) ≅ HdR,
      (∀ x : Hq, e.hom (η x) = deRhamReduction F f j x) ∧
      ∀ (i : Fin d) (x : Hq), e.hom (η ((qConnection F f j).D i x)) =
        katzOdaConnection F f j i (e.hom (η x))) ∧
    (∀ (i k : Fin d) (v : HdR), katzOdaConnection F f j i (katzOdaConnection F f j k v) =
      katzOdaConnection F f j k (katzOdaConnection F f j i v)) ∧
    ∀ (i : Fin d) (r : R) (v : HdR), katzOdaConnection F f j i (r • v) =
      constAug R (F.lift.partialOp i (constIncl R r)) • v + r • katzOdaConnection F f j i v := by
  intro η
  have := deRhamReduction_isIso F f j hp
  let a := ModuleCat.extendRestrictScalarsAdj (constAug R)
  let e := asIso ((a.homEquiv (Hq) (HdR)).symm (deRhamReduction F f j))
  have he (x : Hq) : e.hom (η x) = deRhamReduction F f j x :=
    congrArg (fun g : Hq ⟶ (ModuleCat.restrictScalars (constAug R)).obj (HdR) => g x)
      ((a.homEquiv (Hq) (HdR)).apply_symm_apply (deRhamReduction F f j))
  refine ⟨⟨e, he, fun i x => ?_⟩, katzOdaConnection_comm F f j hp,
    katzOdaConnection_leibniz F f j hp⟩
  exact (he _).trans ((deRhamReduction_qConnection F f j i x).trans
    (congrArg (katzOdaConnection F f j i) (he x).symm))

end Proper

end Connection

section Derived

open CategoryTheory Limits Pretriangulated AlgebraicGeometry HomologicalComplex Hab
open RelativeNerve RelativeTotal Higher
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "U" => ModuleCat.restrictScalars (ground R)
local notation "D" => CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars
  (constAug R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The functor `E ↦ qΩ_{E/R}` of (I.3.5.5.1) on smooth
`R`-algebras, with values in the derived category of `R⟦h⟧`-modules. -/
@[expose] def qOmegaRel : Sm ⥤ DerivedCategory (ModuleCat.{0} (A)) := relativeDerived F

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The underlying object of the functorial
`E_∞`-`R⟦h⟧`-algebra `chainModel F` is `qΩ_{E/R}`, naturally in `E`. -/
def qOmegaAlgebra :
    chainModel F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅ qOmegaRel F := by
  let u := Functor.whiskerRight (chainModel_comparison F).choose DerivedCategory.Q
  have hu (E : Sm) : IsIso (u.app E) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((chainModel_comparison F).choose_spec E)
  have := NatIso.isIso_of_isIso_app u
  let v := asIso u
  exact v

/-- The identification with the algebra model is induced by a natural map of complexes. -/
theorem qOmegaAlgebra_hom (E : Sm) : (qOmegaAlgebra F).hom.app E =
    DerivedCategory.Q.map ((chainModel_comparison F).choose.app E) := by rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The natural derived special fibre
`qΩ_{E/R} ⊗ᴸ R ≅ Ω^•_{E/R}`, along `R⟦h⟧ → R`, `h ↦ 0`. -/
@[expose] def qOmegaSpecialFibre : qOmegaRel F ⋙ (D).functor ≅
    relDeRham R ⋙ (emb).extendFunctor (ModuleCat.{0} R) ⋙ DerivedCategory.Q :=
  (Functor.isoWhiskerRight (qOmegaAlgebra F) (D).functor).symm ≪≫ relativeSpecialFibre F

end Derived

section FramedIso

open CategoryTheory HomologicalComplex RelativeTotal
attribute [local instance] AffineCris.cochainSigns HasDerivedCategory.standard
variable {d e : ℕ} {R : Type} [CommRing R] (E : (smoothAlgebras R).FullSubcategory)
  (L : RelFrame d e R E.obj)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "D" => CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars
  (constAug R)

private theorem p28rel_zigzag {C : Type*} [Category* C] {X Y Z : C} (a : X ⟶ Y) (b : Z ⟶ Y)
    [IsIso a] [IsIso b] : (asIso a ≪≫ (asIso b).symm).hom ≫ b = a := by
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

private def p28rel_framed : {a : DerivedCategory.Q.obj (((relativeComplex L.base).obj E).extend emb) ≅
      DerivedCategory.Q.obj (L.relComplex.extend emb) //
    a.hom ≫ DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb) =
      DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb)} :=
  haveI := Framed.fromNerve_quasiIso E L
  haveI := Framed.toTotal_quasiIso L
  ⟨_, p28rel_zigzag (DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb))
    (DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb))⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For relative étale coordinates `L` on `E`, the
comparison of `qΩ_{E/R}` with the relative Aomoto–Jackson complex: the zigzag
`qΩ_{E/R} ⟶ Tot ⟵ q-Ω_{E/R,L}` of quasi-isomorphisms through the double complex. -/
def framedComparison : (qOmegaRel L.base).obj E ≅
    DerivedCategory.Q.obj (L.relComplex.extend emb) := (p28rel_framed E L).val

/-- The defining property of `framedComparison`. Since `toTotal` is a quasi-isomorphism it
determines the isomorphism. -/
theorem framedComparison_toTotal : (framedComparison E L).hom ≫
      DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb) =
    DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb) := (p28rel_framed E L).property

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The framed computation of the derived special fibre:
reduce `framedComparison` and identify the reduced Jackson complex with relative forms. -/
@[expose] def framedSpecialFibre : (D).functor.obj ((qOmegaRel L.base).obj E) ≅
    DerivedCategory.Q.obj (((relDeRham R).obj E).extend emb) :=
  (D).functor.mapIso (framedComparison E L) ≪≫ L.derivedReductionIso

end FramedIso

section Spec

open CategoryTheory Limits Pretriangulated AlgebraicGeometry HomologicalComplex Hab
open RelativeNerve RelativeTotal Higher SpecialComparison.GaussManin
open Projectivity.GlobalRational
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "U" => ModuleCat.restrictScalars (ground R)
local notation "D" => CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars
  (constAug R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. In relative étale coordinates the Aomoto–Jackson
complex itself realizes the derived limits of (I.3.5.5.1). -/
theorem framed_limits {e : ℕ} (E : Sm) (L : RelFrame d e R E.obj) :
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline L.base).obj E))
      ((U).mapDerivedCategory.obj (DerivedCategory.Q.obj (L.relComplex.extend emb))) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total L.base).obj E))
      ((U).mapDerivedCategory.obj (DerivedCategory.Q.obj (L.relComplex.extend emb))) :=
  ⟨transportLimit (Iso.refl _) ((U).mapDerivedCategory.mapIso (framedComparison E L).symm)
      (relativeDerived_limits L.base E).1,
    transportLimit (Iso.refl _) ((U).mapDerivedCategory.mapIso (framedComparison E L).symm)
      (relativeDerived_limits L.base E).2⟩

/-- Paper: Complete Theorem I.3.5.5.1, pp. 107–108. All clauses concern the one functor
`qOmegaRel F`, whose value at `E` is `qΩ_{E/R}`.
* It is the derived limit (I.3.5.5.1) of `C_ℋ(E/A₀) ⊗ᴸ S/hᵐ`, where `crystalline F` is
  `C_ℋ(E/A₀)`. The same holds before the cyclotomic completion.
* The action of `R⟦h⟧` extends the action of `A₀` through the fixed frame, on the derived limit
  and on normalized cochains.
* `chainModel F` is a functorial `E_∞`-algebra over `R⟦h⟧`, the homotopy limit of the expanded
  nerve of algebras, and `qOmegaAlgebra F` identifies its underlying object with `qΩ_{E/R}`.
* The derived special fibre is `Ω^•_{E/R}`, naturally in `E`, by `qOmegaSpecialFibre F`. On the
  algebra model it is a comparison which respects units and products.
* For relative étale coordinates `L` with base frame `F = L.base`, `framedComparison E L` is
  the isomorphism of `qΩ_{E/R}` with the relative Aomoto–Jackson complex given by the two
  quasi-isomorphisms `fromNerve` and `toTotal`; that complex then realizes the same limits.
* For smooth `X` over `R` the complex computes the sections of `qΩ_{X/R}` on affine étale charts.
* For `X` proper and smooth with every `Pⁱ = Hⁱ_dR(X/R)` finite projective, `Hⁱ_q(X/R)` is finite
  projective over `R⟦h⟧`, and reduction modulo `h` identifies `Hⁱ_q(X/R) ⊗ R` with `Pⁱ`. -/
theorem qOmegaRel_spec :
    (∀ E : Sm, IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
        ((U).mapDerivedCategory.obj ((qOmegaRel F).obj E)) ∧
      IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
        ((U).mapDerivedCategory.obj ((qOmegaRel F).obj E))) ∧
    (∀ r : (baseSystem d).limit,
      (taylorScalars F r).asHom ≫ (relativeIso F).hom ≫ (underlyingIso F).hom =
        ((relativeIso F).hom ≫ (underlyingIso F).hom) ≫ (modelScalars F (baseTaylor F r)).asHom) ∧
    (∀ (E : Sm) (n : ℕ) (r : A) (x : ((relativeComplex F).obj E).X n),
      ((restrictionIso F).hom.app E).f n (r • x) =
        ((strictScalars F r).asHom.app E).f n (((restrictionIso F).hom.app E).f n x)) ∧
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences (A)) (Sm))
      (relativeNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete (A)).embed).flip (chainModel F) ∧
    (∀ E : Sm, (qOmegaAlgebra F).hom.app E =
        DerivedCategory.Q.map ((chainModel_comparison F).choose.app E) ∧
      (D).functor.map ((qOmegaAlgebra F).hom.app E) ≫ (qOmegaSpecialFibre F).hom.app E =
        (D).comparison.app (((chainModel F).obj E).level (FintypeCat.of (Fin 1))) ≫
          (deRhamIso F).hom.app E ∧
      RespectsProducts E ((reduced F).obj E) ((deRhamIso F).app E)) ∧
    (∀ (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj),
      QuasiIso (Framed.fromNerve E L) ∧ QuasiIso (Framed.toTotal L) ∧
      (framedComparison E L).hom ≫ DerivedCategory.Q.map (extendMap (Framed.toTotal L) emb) =
        DerivedCategory.Q.map (extendMap (Framed.fromNerve E L) emb) ∧
      IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline L.base).obj E))
        ((U).mapDerivedCategory.obj (DerivedCategory.Q.obj (L.relComplex.extend emb)))) ∧
    (∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f],
      AffineComparison f (relativeComplex F) (exists_relResolution f (relativeComplex F)).choose) ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
      (∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) →
      ∀ j : ℤ, Module.Finite (A) (relCoh f (relativeComplex F) j) ∧
        Module.Projective (A) (relCoh f (relativeComplex F) j) ∧
        ∃ a : (ModuleCat.extendScalars (constAug R)).obj (relCoh f (relativeComplex F) j) ≅
          relDeRhamCoh f j, ∀ x, a.hom ((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app
            (relCoh f (relativeComplex F) j) x) = deRhamReduction F f j x := by
  refine ⟨relativeDerived_limits F, relativeIso_base_linear F, restrictionIso_smul F,
    RelativeAlgebra.limit_family (A) (relativeNerve F),
    fun E => ⟨qOmegaAlgebra_hom F E, ?_, deRhamIso_products F E⟩,
    fun E _ L => ⟨Framed.fromNerve_quasiIso E L, Framed.toTotal_quasiIso L,
      framedComparison_toTotal E L, (framed_limits E L).1⟩,
    fun _ f _ => relative_affine_etale F f, fun X f _ _ hp j => ?_⟩
  · exact ((D).functor.mapIso ((qOmegaAlgebra F).app E)).hom_inv_id_assoc
      ((relativeSpecialFibre F).hom.app E)
  · obtain ⟨hf, hm, _⟩ := (chainModel_and_properProjective F).2 X f hp j
    obtain ⟨a, ha, _⟩ := (qOmegaRel_gaussManin F f j hp).1
    exact ⟨hf, hm, a, ha⟩

end Spec

section Witness

open CategoryTheory AlgebraicGeometry RelativeTotal SpecialComparison.GaussManin

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)

/-- For proper `f` with finite projective de Rham cohomology, a nonzero `Hʲ_q(X/R)` has nonzero
reduction, by Nakayama's lemma. -/
theorem nontrivial_relDeRhamCoh {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] (j : ℤ)
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    [Nontrivial (relCoh f (relativeComplex F) j)] : Nontrivial (relDeRhamCoh f j) := by
  by_contra hn
  have hs := not_nontrivial_iff_subsingleton.mp hn
  let M := relCoh f (relativeComplex F) j
  have : Module.Finite Ah(R) M := ((chainModel_and_properProjective F).2 X f hp j).1
  have : IsAdicComplete (Ideal.span {algebraMap S Ah(R) h}) Ah(R) := Projectivity.complete_base R
  have h : (⊤ : Submodule Ah(R) M) ≤ Ideal.span {algebraMap S Ah(R) h} • ⊤ := fun y _ => by
    obtain ⟨x, rfl⟩ := p28rel_kernel F f j y (Subsingleton.elim (α := relDeRhamCoh f j) _ _)
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top h
    (IsAdicComplete.le_jacobson _))

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109. Non-vacuity witness,
over `R = ℤ[t]` with its identity frame. For `X = Spec R` and `j = 0` all hypotheses of the global
statements hold, `H⁰_q(X/R)` and `H⁰_dR(X/R)` are nonzero, and both the `q`-connection and the
Katz–Oda connection are nonzero. The polynomial line over `R` has relative étale coordinates with
this base frame and a nonzero relative Jackson differential. -/
theorem relativeBridge_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let f := 𝟙 (Spec (CommRingCat.of R))
    IsProper f ∧
    (∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) ∧
    Nontrivial (relCoh f (relativeComplex F) 0) ∧ Nontrivial (relDeRhamCoh f 0) ∧
    (qConnection F f 0).D 0 ≠ 0 ∧ katzOdaConnection F f 0 0 ≠ 0 ∧
    ∃ (E : (smoothAlgebras R).FullSubcategory) (L : RelFrame 1 1 R E.obj),
      L.base = F ∧ L.relDifferential 0 ≠ 0 := by
  intro R F f
  have hm := (chainModel_and_properProjective F).1
  obtain ⟨C, _, _, hf, hp, hq, _⟩ := hm.relative_joint_witness
  have hd := nontrivial_relDeRhamCoh F f 0 hp
  have hk := katzOdaConnection_ne_zero F f 0 hp 0
  obtain ⟨E, L, _, _, hL, hL', _⟩ := hm.relative_line_witness
  refine ⟨hf, hp, hq, hd, fun h0 => hk ?_, hk, E, L, hL, hL'⟩
  refine AddMonoidHom.ext fun v => ?_
  obtain ⟨x, rfl⟩ := deRhamReduction_surjective F f 0 hp v
  refine (deRhamReduction_qConnection F f 0 0 x).symm.trans ?_
  rw [h0]
  exact (deRhamReduction F f 0).hom.map_zero

end Witness

end Masullo.ADII.Scholze.RelativeBridge
