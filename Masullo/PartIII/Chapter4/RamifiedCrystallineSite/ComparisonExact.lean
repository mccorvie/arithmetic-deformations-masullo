module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic

import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory AlgebraicGeometry

section ScalarFactorials

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}

/-- Paper: Complete Theorem III.4.2.3.1, p. 316. The scalar factorials of the crystalline
site, computed from the constant terms in §III.4.1.1 and the exponents in (III.4.2.1.3). -/
def arithmeticScalarFactorial (c : CoherentGenerators g) (n : ℕ) : 𝓞 H :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    ∏ j ∈ Finset.Icc 1 n,
      RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ (j - 1)) (c.pi v) ^
        (n / v.asIdeal.absNorm ^ j)

/-- The arithmetic product giving the scalar factorial at each index. -/
theorem arithmeticScalarFactorial_def (c : CoherentGenerators g) (n : ℕ) :
    arithmeticScalarFactorial c n =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ∏ j ∈ Finset.Icc 1 n,
          RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ (j - 1)) (c.pi v) ^
            (n / v.asIdeal.absNorm ^ j) := by
  rfl

private theorem sw328_63_factorialSeries_finiteSupport {c : CoherentGenerators g}
    (M : IntegralModel c) (n : ℕ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)).Finite := by
  apply (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) n).subset
  intro v hv
  change v.asIdeal.absNorm ≤ n
  by_contra! hn
  apply hv
  apply Finset.prod_eq_one
  intro j hj
  have hle := le_self_pow₀ (HeightOneSpectrum.one_lt_absNorm v).le
    (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [Nat.div_eq_of_lt (hn.trans_le hle), pow_zero]

/-- Specializing the formal factorial at zero gives the arithmetic scalar factorial used in
the divided-power identities and the local factorial bounds of the site. -/
theorem scalarFactorial_eq_arithmeticScalarFactorial {c : CoherentGenerators g}
    (M : IntegralModel c) (n : ℕ) :
    scalarFactorial M n = arithmeticScalarFactorial c n := by
  rw [scalarFactorial, factorialSeries, arithmeticScalarFactorial_def]
  rw [map_finprod PowerSeries.constantCoeff (sw328_63_factorialSeries_finiteSupport M n)]
  apply finprod_congr
  intro v
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [map_pow, M.divisionFactor_constantCoeff, Nat.succ_sub_one]

end ScalarFactorials

section Transport

open Limits Opposite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g g' : Ground F H} {c : CoherentGenerators g} {c' : CoherentGenerators g'}
variable {M : IntegralModel c} {N : IntegralModel c'}
variable {X : Over (specB H)}

private theorem rce351_mulCoeff (h : scalarFactorial M = scalarFactorial N) (n m : ℕ) :
    ramifiedMulCoeff M n m = ramifiedMulCoeff N n m := by
  apply mul_right_cancel₀ (mul_ne_zero (scalarFactorial_ne_zero N n) (scalarFactorial_ne_zero N m))
  rw [← congrFun h n, ← congrFun h m, ramifiedMulCoeff_spec, h, ramifiedMulCoeff_spec]

private theorem rce351_addCoeff (h : scalarFactorial M = scalarFactorial N) (n m : ℕ) :
    ramifiedAddCoeff M n m = ramifiedAddCoeff N n m := by
  apply mul_right_cancel₀ (scalarFactorial_ne_zero N (n + m))
  rw [← congrFun h (n + m), ramifiedAddCoeff_spec, h, ramifiedAddCoeff_spec]

private theorem rce351_compCoeff (h : scalarFactorial M = scalarFactorial N) (n m : ℕ)
    (hm : 1 ≤ m) : ramifiedCompCoeff M n m hm = ramifiedCompCoeff N n m hm := by
  apply mul_right_cancel₀ (mul_ne_zero (scalarFactorial_ne_zero N n)
    (pow_ne_zero n (scalarFactorial_ne_zero N m)))
  rw [← congrFun h n, ← congrFun h m, ramifiedCompCoeff_spec, h, ramifiedCompCoeff_spec]

private def rce351_changePowers (h : scalarFactorial M = scalarFactorial N)
    {T : Type*} [CommRing T] [Algebra (𝓞 H) T] {I : Ideal T}
    (γ : RamifiedDividedPowers M I) : RamifiedDividedPowers N I where
  dpow := γ.dpow
  dpow_null := γ.dpow_null
  dpow_zero := γ.dpow_zero
  dpow_one := γ.dpow_one
  dpow_mem := γ.dpow_mem
  dpow_mul := γ.dpow_mul
  mul_dpow := by
    intro n m x hx
    simpa only [rce351_mulCoeff h] using γ.mul_dpow (n := n) (m := m) hx
  dpow_add := by
    intro r x y hx hy
    simpa only [rce351_addCoeff h] using γ.dpow_add (r := r) hx hy
  dpow_comp := by
    intro n m x hm hx
    simpa only [rce351_compCoeff h] using γ.dpow_comp (n := n) hm hx

private theorem rce351_filtration (h : scalarFactorial M = scalarFactorial N)
    {T : Type*} [CommRing T] [Algebra (𝓞 H) T] {I : Ideal T}
    (γ : RamifiedDividedPowers M I) (r : ℕ) :
    (rce351_changePowers h γ).factorialFiltration r = γ.factorialFiltration r := by
  rw [RamifiedDividedPowers.factorialFiltration, RamifiedDividedPowers.factorialFiltration,
    ← congrFun h r]
  rfl

private def rce351_changeSite (h : scalarFactorial M = scalarFactorial N) :
    RamifiedCrisObj M X ⥤ RamifiedCrisObj N X where
  obj T :=
    { U := T.U
      T := T.T
      i := T.i
      isClosed := T.isClosed
      overBase := T.overBase
      dpow := fun V ↦
        letI : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
        rce351_changePowers h (T.dpow V)
      dpow_restrict := fun k ↦ T.dpow_restrict k
      local_bound := by
        intro x
        obtain ⟨V, hx, hV, r, hr⟩ := T.local_bound x
        let : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
        exact ⟨V, hx, hV, r, (rce351_filtration h (T.dpow V) r.val).trans hr⟩ }
  map f := ⟨f.u, f.t, f.comm, f.dp_compat⟩
  map_id _ := by apply RamifiedCrisHom.ext <;> rfl
  map_comp _ _ := by apply RamifiedCrisHom.ext <;> rfl

private def rce351_roundtripIso (h : scalarFactorial M = scalarFactorial N)
    (T : RamifiedCrisObj M X) : T ≅
      ((rce351_changeSite h) ⋙ (rce351_changeSite h.symm)).obj T where
  hom := ⟨𝟙 T.U, 𝟙 T.T, (Category.comp_id T.i).trans (Category.id_comp T.i).symm,
    ramifiedCrisHom_id_dp M T⟩
  inv := ⟨𝟙 T.U, 𝟙 T.T, (Category.comp_id T.i).trans (Category.id_comp T.i).symm,
    ramifiedCrisHom_id_dp M T⟩
  hom_inv_id := RamifiedCrisHom.ext (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := RamifiedCrisHom.ext (Category.id_comp _) (Category.id_comp _)

private def rce351_siteEquiv (h : scalarFactorial M = scalarFactorial N) :
    RamifiedCrisObj M X ≌ RamifiedCrisObj N X where
  functor := rce351_changeSite h
  inverse := rce351_changeSite h.symm
  unitIso := NatIso.ofComponents (rce351_roundtripIso h) (by
    intro T S f
    exact RamifiedCrisHom.ext ((Category.comp_id f.u).trans (Category.id_comp f.u).symm)
      ((Category.comp_id f.t).trans (Category.id_comp f.t).symm))
  counitIso := (NatIso.ofComponents (rce351_roundtripIso h.symm) (by
    intro T S f
    exact RamifiedCrisHom.ext ((Category.comp_id f.u).trans (Category.id_comp f.u).symm)
      ((Category.comp_id f.t).trans (Category.id_comp f.t).symm))).symm
  functor_unitIso_comp T :=
    RamifiedCrisHom.ext (Category.id_comp _) (Category.id_comp _)

private theorem rce351_coverPreserving (h : scalarFactorial M = scalarFactorial N) :
    CoverPreserving (ramifiedCrisTopology M X) (ramifiedCrisTopology N X)
      (rce351_siteEquiv h).functor := by
  let G : RamifiedCrisObj M X ⥤ RamifiedCrisObj N X := (rce351_siteEquiv h).functor
  let J := ramifiedCrisTopology N X
  suffices hle : ramifiedCrisTopology M X ≤ G.inducedTopology J from
    ⟨fun hs ↦ (Functor.mem_inducedTopology_iff_of_isCoverDense G J _).mp (hle _ hs)⟩
  rw [ramifiedCrisTopology]
  apply sInf_le
  intro T S hS
  apply (Functor.mem_inducedTopology_iff_of_isCoverDense G J _).mpr
  apply (GrothendieckTopology.mem_sInf _ _).mpr
  intro K hK
  apply hK
  intro x
  obtain ⟨T', f, hf, he, hx⟩ := hS x
  exact ⟨G.obj T', G.map f, ⟨T', f, 𝟙 _, hf, (Category.id_comp _).symm⟩, he, hx⟩

private theorem rce351_dense (h : scalarFactorial M = scalarFactorial N) :
    (rce351_siteEquiv (X := X) h).inverse.IsDenseSubsite
      (ramifiedCrisTopology N X) (ramifiedCrisTopology M X) := by
  let e := rce351_siteEquiv (X := X) h
  have : e.functor.IsCocontinuous (ramifiedCrisTopology M X) (ramifiedCrisTopology N X) :=
    (e.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr (rce351_coverPreserving h.symm)
  have : e.inverse.IsCocontinuous (ramifiedCrisTopology N X) (ramifiedCrisTopology M X) :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr (rce351_coverPreserving h)
  exact e.isDenseSubsite_inverse_of_isCocontinuous _ _

end Transport

section DerivedComparison

open Limits

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
variable [Abelian C] [Abelian D] [Abelian A]

private def rce351_mapResolution (E : C ⥤ D) [E.IsEquivalence] [E.Additive]
    {P : C} {Q : D} (e : E.obj P ≅ Q) (I : InjectiveResolution P) :
    InjectiveResolution Q where
  cocomplex := (E.mapHomologicalComplex _).obj I.cocomplex
  ι := (CochainComplex.single₀ D).map e.inv ≫
    (HomologicalComplex.singleMapHomologicalComplex E (.up ℕ) 0).inv.app P ≫
      (E.mapHomologicalComplex _).map I.ι
  injective n := E.injective_obj_of_injective (I.injective n)
  quasiIso := inferInstance

private def rce351_compareResolutions [HasDerivedCategory A]
    (E : C ⥤ D) [E.IsEquivalence] [E.Additive]
    (Γ : C ⥤ A) (Γ' : D ⥤ A) [Γ.Additive] [Γ'.Additive] (η : E ⋙ Γ' ≅ Γ)
    {P : C} {Q : D} (e : E.obj P ≅ Q) (I : InjectiveResolution P)
    (J : InjectiveResolution Q) :
    (DerivedCategory.Q (C := A)).obj (((Γ.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅
      (DerivedCategory.Q (C := A)).obj (((Γ'.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extend
        ComplexShape.embeddingUpNat) := by
  let J' := rce351_mapResolution E e I
  let k := Γ'.mapHomotopyEquiv (J'.homotopyEquiv J)
  let l := ((Functor.mapHomologicalComplexCompIso η (.up ℕ)).app I.cocomplex).symm
  let QF := ComplexShape.embeddingUpNat.extendFunctor A ⋙ DerivedCategory.Q
  have : QuasiIso k.hom := k.quasiIso_hom
  have : QuasiIso (HomologicalComplex.extendMap k.hom ComplexShape.embeddingUpNat) := inferInstance
  let f : (Γ'.mapHomologicalComplex (.up ℕ)).obj J'.cocomplex ⟶
      (Γ'.mapHomologicalComplex (.up ℕ)).obj J.cocomplex := k.hom
  have hiso : IsIso (QF.map f) := by
    change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap k.hom ComplexShape.embeddingUpNat))
    infer_instance
  exact QF.mapIso l ≪≫ @asIso _ _ _ _ (QF.map f) hiso

end DerivedComparison

section CohomologyComparison

open Limits Opposite

attribute [local instance] HasDerivedCategory.standard

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g g' : Ground F H} {c : CoherentGenerators g} {c' : CoherentGenerators g'}
variable {M : IntegralModel c} {N : IntegralModel c'}

private theorem rce351_compareCohomology (X : Over (specB H))
    (h : scalarFactorial M = scalarFactorial N) :
    Nonempty (ramifiedCrisCohomology M X ≅ ramifiedCrisCohomology N X) := by
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let J := ramifiedCrisTopology M X
  let K := ramifiedCrisTopology N X
  let e := rce351_siteEquiv (X := X) h
  have : e.inverse.IsDenseSubsite K J := rce351_dense h
  let E := e.sheafCongr J K A
  have : E.functor.Additive := by
    dsimp only [E, Equivalence.sheafCongr, Equivalence.sheafCongr.functor]
    infer_instance
  let Γ := sheafToPresheaf J A ⋙ lim
  let Γ' := sheafToPresheaf K A ⋙ lim
  have : Γ.Additive := Functor.additive_of_preserves_binary_products Γ
  have : Γ'.Additive := Functor.additive_of_preserves_binary_products Γ'
  let P := ramifiedCrisStructureSheaf M X
  let Q := ramifiedCrisStructureSheaf N X
  have η : E.functor ⋙ Γ' ≅ Γ :=
    Functor.isoWhiskerLeft (sheafToPresheaf J A) (Functor.Initial.limIso e.inverse.op)
  have q : E.functor.obj P ≅ Q := by
    apply ObjectProperty.isoMk
    apply eqToIso
    apply Functor.hext
    · intro T
      exact (ramifiedCrisStructureSheaf_obj_def M X (e.inverse.op.obj T)).trans
        (ramifiedCrisStructureSheaf_obj_def N X T).symm
    · intro T S f
      exact (ramifiedCrisStructureSheaf_map_def M X (e.inverse.op.map f)).trans
        (ramifiedCrisStructureSheaf_map_def N X f).symm
  let I₀ := exists_ramifiedCris_injectiveResolution M X P
  let I₁ := exists_ramifiedCris_injectiveResolution N X Q
  let R₀ : InjectiveResolution P :=
    ⟨I₀.choose, I₀.choose_spec.choose_spec.2, I₀.choose_spec.choose, I₀.choose_spec.choose_spec.1⟩
  let R₁ : InjectiveResolution Q :=
    ⟨I₁.choose, I₁.choose_spec.choose_spec.2, I₁.choose_spec.choose, I₁.choose_spec.choose_spec.1⟩
  rw [ramifiedCrisCohomology_eq M X, ramifiedCrisCohomology_eq N X,
    ramifiedCrisSheafCohomology_eq M X P, ramifiedCrisSheafCohomology_eq N X Q]
  exact ⟨rce351_compareResolutions E.functor Γ Γ' η q R₀ R₁⟩

end CohomologyComparison

section Independence

open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem III.4.2.3.1, p. 316. The rule
`RΓ(Cris_A(X/B), 𝒪)` on smooth `B`-schemes takes only the arithmetic scalar factorials
of `A ⊆ B` and the scheme as inputs. Its value agrees with the derived global sections
of the ramified crystalline site for every integral formal model. -/
theorem ramifiedCrisCohomology_independent_of_parameter
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] :
    ∃ cohomology :
        Set.range (fun d : Σ g : Ground F H, CoherentGenerators g ↦
          arithmeticScalarFactorial d.2) →
        (smoothBSchemes H).FullSubcategory → DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))),
      ∀ (g : Ground F H) (c : CoherentGenerators g) (M : IntegralModel c)
        (X : (smoothBSchemes H).FullSubcategory),
        Nonempty (cohomology ⟨arithmeticScalarFactorial c, ⟨⟨g, c⟩, rfl⟩⟩ X ≅
          ramifiedCrisCohomology M X.obj) := by
  classical
  let Model := Σ (g : Ground F H), Σ (c : CoherentGenerators g), IntegralModel c
  let factorial : Model → ℕ → 𝓞 H := fun d ↦ arithmeticScalarFactorial d.2.1
  -- Some factorial sequences in the range may have no integral model.
  refine ⟨fun a X ↦ if h : ∃ d, factorial d = a.val then
    ramifiedCrisCohomology h.choose.2.2 X.obj else 0, ?_⟩
  intro g c M X
  let d : Model := ⟨g, c, M⟩
  have h : ∃ d', factorial d' = arithmeticScalarFactorial c := ⟨d, rfl⟩
  change Nonempty ((if h' : ∃ d', factorial d' = arithmeticScalarFactorial c then
    ramifiedCrisCohomology h'.choose.2.2 X.obj else 0) ≅ ramifiedCrisCohomology M X.obj)
  rw [dite_eq_left h]
  apply rce351_compareCohomology
  funext n
  rw [scalarFactorial_eq_arithmeticScalarFactorial, scalarFactorial_eq_arithmeticScalarFactorial]
  exact congrFun h.choose_spec n

/-- Over the rational integers the smooth base scheme is nonempty and its second scalar
factorial is nonzero and noninvertible. -/
theorem arithmeticScalarFactorial_nonvacuity_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (X : (smoothBSchemes ℚ).FullSubcategory),
      X.obj = Over.mk (𝟙 (specB ℚ)) ∧ Nonempty X.obj.left ∧
      scalarFactorial M 2 = arithmeticScalarFactorial c 2 ∧
      arithmeticScalarFactorial c 2 ≠ 0 ∧ ¬ IsUnit (arithmeticScalarFactorial c 2) := by
  obtain ⟨g, c, M, _, _, hne, hunit, _⟩ :=
    ramifiedDividedPowers_nonvacuity_witness 2 Nat.prime_two
  let X : (smoothBSchemes ℚ).FullSubcategory := ⟨Over.mk (𝟙 (specB ℚ)), by
    change Smooth (𝟙 (specB ℚ))
    infer_instance⟩
  have hspec : Nonempty (specB ℚ) := inferInstanceAs (Nonempty (Spec (CommRingCat.of (𝓞 ℚ))))
  have hscalar := scalarFactorial_eq_arithmeticScalarFactorial M 2
  refine ⟨g, c, M, X, rfl, hspec, hscalar, ?_, ?_⟩
  · rwa [← hscalar]
  · rwa [← hscalar]

end Independence

end Masullo.ADIII
