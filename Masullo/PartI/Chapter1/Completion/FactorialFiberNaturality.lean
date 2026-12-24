module

public import Masullo.PartI.Chapter1.Completion.FactorialCompletionSpecial
import Masullo.PartI.Chapter1.Completion.FactorialFiberNaturality_Imports

/-!
# Naturality of the factorial special fibre

Complete, Theorem I.1.4.2.1, p. 39, clause c11. Both arrows in (I.1.4.2.3)
use the isomorphisms characterized in clauses c7 and c8. The ambient Λ-map
need only preserve the presenting ideal after reduction modulo h.
-/

public section
noncomputable section

namespace Masullo.ADII.Presentation

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "B(" U ")" => Ambient.Bf (Presentation.toAmbient U) (Presentation.J U)

universe u v v'
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
variable {P' : Type u} [CommRing P'] [Algebra S P'] {R' : Type v'} [CommRing R'] [Algebra S R']
variable {U : Presentation P R} {V : Presentation P' R'}

section Envelope

private theorem special_lift (U : Presentation P R) (T : DividedPowerRing.{u}) (p : P →+* T)
    (hh : p (algebraMap S P h) = 0) (hp : U.J ≤ T.ideal.comap p) :
    ∃ g : U.specialEnvelope.object ⟶ T, g.toRingHom.comp (algebraMap P U.C) = p := by
  let A := trunc (CommAlgCat.of P P) 1
  have hker : level (parameter (CommAlgCat.of P P)) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh
  let b : A →+* T := Ideal.Quotient.lift _ p hker
  have hb : b.comp (algebraMap P A) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P A)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    exact hp
  have hd : (botDPRing A).dividedPowers.IsDPMorphism T.dividedPowers b := by
    refine IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · exact fun x hx => (Set.notMem_empty x hx).elim
    · exact fun x hx => (Set.notMem_empty x hx).elim
  let t := DPMorphism.mk' hd
  let E := U.specialEnvelope
  let y : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A)
      ((Ideal.map_bot (f := RingHom.id A)).le.trans (bot_le : ⊥ ≤ U.J.map (algebraMap P A))))
      (IdealPair.Hom.ofDPMorphism t) :=
    ⟨IdealPair.Hom.ofRingHom b hc, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (E.homEquiv T t).symm y
  have hg : g.val.toRingHom.comp E.algebraMap.toRingHom = b := by
    have he := congrArg Subtype.val ((E.homEquiv T t).apply_symm_apply y)
    rw [E.homEquiv_apply] at he
    exact congrArg IdealPair.Hom.toRingHom he
  exact ⟨g.val, (congrArg (fun a : A →+* T => a.comp (algebraMap P A)) hg).trans hb⟩

private theorem special_parameter (U : Presentation P R) :
    algebraMap P U.C (algebraMap S P h) = 0 := by
  let A := CommAlgCat.of P P
  have hz : reduction A 1 (algebraMap S P h) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg U.specialEnvelope.algebraMap.toRingHom hz).trans (map_zero _)

private theorem exists_pdMap (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    ∃ g : U.specialEnvelope.object ⟶ V.specialEnvelope.object,
      g.toRingHom.comp (algebraMap P U.C) = (algebraMap P' V.C).comp f.toRingHom := by
  apply special_lift
  · exact (congrArg (algebraMap P' V.C) (f.over h)).trans (special_parameter V)
  · have hle : V.J ⊔ Ideal.span {algebraMap S P' h} ≤
        V.specialEnvelope.object.ideal.comap (algebraMap P' V.C) := by
      refine sup_le (fun _ hx => V.specialEnvelope.algebraMap.ideal_comp
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))) ?_
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact (congrArg (fun z : V.C => z ∈ V.specialEnvelope.object.ideal)
        (special_parameter V)).mpr (Ideal.zero_mem _)
    intro x hx
    exact hle (f.carries ((le_sup_left : U.J ≤ U.J ⊔ Ideal.span {algebraMap S P h}) hx))

end Envelope

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The reduction of the ambient map
induces a divided power morphism between the classical envelopes. -/
def pdMap (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.specialEnvelope.object ⟶ V.specialEnvelope.object :=
  (exists_pdMap (U := U) (V := V) f).choose

/-- The induced PD morphism extends the ambient map on coefficients. -/
theorem pdMap_algebraMap (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P) :
    pdMap (U := U) (V := V) f (algebraMap P U.C x) = algebraMap P' V.C (f.toRingHom x) :=
  RingHom.congr_fun (exists_pdMap (U := U) (V := V) f).choose_spec x

section Reduction

-- Both classes of presentations admit the same rational realization of C.
-- It gives a common denominator in the source and cancellation in the target.
private theorem fiber_embedding (U : Presentation P R) (hU : U.HasFactorialEquations) :
    let A := trunc (CommAlgCat.of P P) 1
    ∃ i : U.C →+* ℚ ⊗[ℤ] A, Function.Injective i ∧
      i.comp (algebraMap P U.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P A) := by
  cases hU with
  | regular W => exact integral_fiber_embedding W
  | locallyRegular => exact local_integral_fiber_embedding U (by assumption)

private theorem fiber_torsionFree (U : Presentation P R) (hU : U.HasFactorialEquations) :
    IsAddTorsionFree U.C := by
  obtain ⟨i, hi, -⟩ := fiber_embedding U hU
  let := HasUniqueDiv.of_module_rat (ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1)
  exact Function.Injective.isAddTorsionFree i.toAddMonoidHom hi

private theorem integral_multiple {A : Type u} [CommRing A] (x : ℚ ⊗[ℤ] A) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ b : A, n • x = 1 ⊗ₜ[ℤ] b := by
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    refine ⟨t.den, t.den_nz, t.num • a, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm _ t, Rat.mul_den_eq_num]
  | add x y hx hy =>
    obtain ⟨n, hn, b, hb⟩ := hx
    obtain ⟨m, hm, c, hc⟩ := hy
    refine ⟨m * n, Nat.mul_ne_zero hm hn, m • b + n • c, ?_⟩
    rw [smul_add, mul_smul, hb, Nat.mul_comm m n, mul_smul, hc, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

private theorem fiber_multiple (U : Presentation P R) (hU : U.HasFactorialEquations) (x : U.C) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ p : P, n • x = algebraMap P U.C p := by
  obtain ⟨i, hi, hp⟩ := fiber_embedding U hU
  obtain ⟨n, hn, b, hb⟩ := integral_multiple (i x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨n, hn, p, hi ((map_nsmul i n x).trans (hb.trans (RingHom.congr_fun hp p).symm))⟩

private theorem reduction_factors (U : Presentation P R) (hU : U.HasFactorialEquations) :
    ∃ e : trunc (B(U)) 1 ≃ₐ[P] U.C,
      U.factorialFiberReduction hU = e.toRingHom.comp (reduction (B(U)) 1) := by
  unfold factorialFiberReduction
  exact ⟨_, rfl⟩

private theorem reduction_coeff (U : Presentation P R) (hU : U.HasFactorialEquations) (p : P) :
    U.factorialFiberReduction hU (algebraMap P (B(U)) p) = algebraMap P U.C p := by
  obtain ⟨e, he⟩ := reduction_factors U hU
  rw [he]
  exact e.commutes p

-- Equality after reduction is equality modulo h, independently of the
-- chosen algebra equivalences from the two truncations to their PD envelopes.
private theorem reduction_congr (hU : U.HasFactorialEquations) (hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) {x y : B(U)}
    (hxy : U.factorialFiberReduction hU x = U.factorialFiberReduction hU y) :
    V.factorialFiberReduction hV (f.tensorMap x) =
      V.factorialFiberReduction hV (f.tensorMap y) := by
  have hle : level (U.factorialScalar h) 1 ≤ (level (V.factorialScalar h) 1).comap f.tensorMap := by
    rw [level, level, pow_one, pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      show f.tensorMap (U.factorialScalar h) = V.factorialScalar h from f.tensorMap_scalar h]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨e, he⟩ := reduction_factors U hU
  obtain ⟨e', he'⟩ := reduction_factors V hV
  rw [he] at hxy
  rw [he']
  exact congrArg e' (congrArg (Ideal.quotientMap _ f.tensorMap hle) (e.injective hxy))

end Reduction

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Reduction to the classical PD
envelope commutes with the map on the prime-wise tensor product. -/
theorem rho_map (hU : U.HasFactorialEquations) (hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (b : B(U)) :
    pdMap (U := U) (V := V) f (U.factorialFiberReduction hU b) =
      V.factorialFiberReduction hV (f.tensorMap b) := by
  let g : U.C →+* V.C := (pdMap (U := U) (V := V) f).toRingHom
  change g (U.factorialFiberReduction hU b) = _
  obtain ⟨n, hn, p, hp⟩ := fiber_multiple U hU (U.factorialFiberReduction hU b)
  have hred : U.factorialFiberReduction hU (n • b) =
      U.factorialFiberReduction hU (algebraMap P (B(U)) p) := by
    rw [map_nsmul, hp, reduction_coeff]
  let := fiber_torsionFree V hV
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  rw [← map_nsmul, hp, ← map_nsmul, ← map_nsmul, reduction_congr hU hV f hred,
    f.tensorMap_algebraMap, reduction_coeff]
  exact pdMap_algebraMap (U := U) (V := V) f p

section Coordinates

private theorem map_val {A A' : Type*} [CommRing A] [CommRing A']
    (F : Masullo.System A) (G : Masullo.System A') (f : A →+* A')
    (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (z : F.limit) (n : ℕ) (b : A) (hb : z.val n = Ideal.Quotient.mk _ b) :
    (F.map G f id monotone_id hf z).val n = Ideal.Quotient.mk _ (f b) := by
  change Ideal.quotientMap _ f (hf n) (z.val n) = _
  rw [hb]
  rfl

private theorem envelopeMap_val (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (z : U.factorialHabiroEnvelope) (n : ℕ) (b : B(U)) (hb : z.val n = Ideal.Quotient.mk _ b) :
    (factorialHabiroEnvelopeMap (U := U) (V := V) f z).val n =
      Ideal.Quotient.mk _ (f.tensorMap b) := by
  unfold factorialHabiroEnvelopeMap
  exact map_val U.factorialGSystem V.factorialGSystem f.tensorMap _ z n b hb

private theorem scalar_val (U : Presentation P R) (a : Hab.Habiro) (n : ℕ) (s : S)
    (hs : a.val n = Ideal.Quotient.mk _ s) :
    (U.factorialHabiroMap a).val n = Ideal.Quotient.mk _ (U.factorialScalar s) := by
  unfold factorialHabiroMap
  exact map_val Hab.habiroSystem U.factorialGSystem _ _ a n s hs

end Coordinates

/-- The coordinate maps of clause c11 commute with the entire Habiro action. -/
theorem factorialHabiroEnvelopeMap_commutes
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (a : Hab.Habiro) :
    factorialHabiroEnvelopeMap (U := U) (V := V) f (U.factorialHabiroMap a) =
      V.factorialHabiroMap a := by
  apply Subtype.ext
  funext n
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (a.val n)
  exact (envelopeMap_val (U := U) (V := V) f _ n _ (scalar_val U a n s hs.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (f.tensorMap_scalar s)).trans (scalar_val V a n s hs.symm).symm)

section Modules

/-- The Habiro action with the universe lift of clause c7. -/
@[expose, instance_reducible] def liftedHabiroAlgebra (U : Presentation P R) :
    Algebra (ULift.{u} Hab.Habiro) U.factorialHabiroEnvelope :=
  (U.factorialHabiroMap.comp
    (ULift.ringEquiv : ULift.{u} Hab.Habiro ≃+* Hab.Habiro).toRingHom).toAlgebra

attribute [local instance] liftedHabiroAlgebra

/-- The completed envelope as a module over the lifted Habiro ring. -/
@[expose] def moduleH (U : Presentation P R) : ModuleCat.{u} (ULift.{u} Hab.Habiro) :=
  ModuleCat.of _ U.factorialHabiroEnvelope

/-- The principal ideal generated by the image of h in the completed envelope. -/
@[expose] def factorialHIdeal (U : Presentation P R) : Ideal U.factorialHabiroEnvelope :=
  Ideal.span {U.toFactorialHabiroEnvelope (U.factorialScalar h)}

/-- The ordinary quotient by h as a module over the lifted Habiro ring. -/
@[expose] def quotientH (U : Presentation P R) : ModuleCat.{u} (ULift.{u} Hab.Habiro) :=
  ModuleCat.of _ (U.factorialHabiroEnvelope ⧸ U.factorialHIdeal)

/-- The quotient map used to normalize the derived comparison. -/
@[expose] def quotientHπ (U : Presentation P R) : U.moduleH ⟶ U.quotientH :=
  ModuleCat.ofHom (Ideal.Quotient.mkₐ (ULift.{u} Hab.Habiro) U.factorialHIdeal).toLinearMap

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The Habiro-linear map on
completed envelopes induced by a map of presentations. -/
@[expose] def Dmap (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.moduleH ⟶ V.moduleH :=
  let g : U.factorialHabiroEnvelope →ₐ[ULift.{u} Hab.Habiro] V.factorialHabiroEnvelope :=
    { factorialHabiroEnvelopeMap (U := U) (V := V) f with
      commutes' := fun a => factorialHabiroEnvelopeMap_commutes (U := U) (V := V) f a.down }
  ModuleCat.ofHom g.toLinearMap

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The Habiro-linear map on the
quotients by h is the specialization of the scalar quotient map at h. -/
@[expose] def qmap (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.quotientH ⟶ V.quotientH :=
  let g : (U.factorialHabiroEnvelope ⧸ U.factorialHIdeal) →ₐ[ULift.{u} Hab.Habiro]
      (V.factorialHabiroEnvelope ⧸ V.factorialHIdeal) :=
    { factorialScalarTargetMap (U := U) (V := V) f h with
      commutes' := fun a => congrArg (Ideal.Quotient.mk V.factorialHIdeal)
        (factorialHabiroEnvelopeMap_commutes (U := U) (V := V) f a.down) }
  ModuleCat.ofHom g.toLinearMap

/-- The quotient maps intertwine the induced maps on completed envelopes and residues. -/
theorem quotientHπ_natural (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    Dmap (U := U) (V := V) f ≫ V.quotientHπ = U.quotientHπ ≫ qmap (U := U) (V := V) f :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

end Modules

section SpecialFiber

/-- The map of factorial PD limits induced by a morphism of PD rings. -/
@[expose] def completeMap {D E : DividedPowerRing.{u}} (g : D ⟶ E) :
    (pdSystem D.dividedPowers).limit →+* (pdSystem E.dividedPowers).limit :=
  Masullo.pdMap g.isDPMorphism

/-- On a representative at level n the map of PD limits applies the original morphism. -/
theorem completeMap_val {D E : DividedPowerRing.{u}} (g : D ⟶ E)
    (z : (pdSystem D.dividedPowers).limit) (n : ℕ) (x : D)
    (hx : z.val n = Ideal.Quotient.mk _ x) :
    (completeMap g z).val n = Ideal.Quotient.mk _ (g x) :=
  map_val _ _ g.toRingHom (pd_le g.isDPMorphism) z n x hx

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The isomorphism of clause c8,
normalized by reduction of the representatives at each G-coordinate. -/
def fib (U : Presentation P R) (hU : U.HasFactorialEquations) :
    (U.factorialHabiroEnvelope ⧸ U.factorialHIdeal) ≃+*
      (pdSystem U.specialEnvelope.object.dividedPowers).limit :=
  (U.factorialHabiroEnvelope_specialFiber hU).exists.choose

/-- The defining coordinate equation of the special fibre isomorphism. -/
theorem fib_val (U : Presentation P R) (hU : U.HasFactorialEquations)
    (z : U.factorialHabiroEnvelope) (n : ℕ) (b : B(U)) (hb : z.val n = Ideal.Quotient.mk _ b) :
    (U.fib hU (Ideal.Quotient.mk U.factorialHIdeal z)).val n =
      Ideal.Quotient.mk (R := U.specialEnvelope.object) _ (U.factorialFiberReduction hU b) :=
  (U.factorialHabiroEnvelope_specialFiber hU).exists.choose_spec z n b hb

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c11 for the second arrow
of (I.1.4.2.3). The identification with the factorial PD limit intertwines the
map modulo h and the completion of the induced PD morphism. -/
theorem special_natural (hU : U.HasFactorialEquations) (hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (z : U.quotientH) :
    completeMap (pdMap (U := U) (V := V) f) (U.fib hU z) =
      V.fib hV (qmap (U := U) (V := V) f z) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := U.factorialHIdeal) z
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (a.val n)
  have hb' := envelopeMap_val (U := U) (V := V) f a n b hb.symm
  exact (completeMap_val (pdMap (U := U) (V := V) f) _ n _ (U.fib_val hU a n b hb.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (rho_map hU hV f b)).trans
      (V.fib_val hV _ n _ hb').symm)

end SpecialFiber

section Derived

open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. Derived tensoring on the
right with ℤ via the Habiro augmentation, with the universe lift of c7. -/
@[expose] def tensorRightZ :
    DerivedCategory (ModuleCat.{u} (ULift.{u} Hab.Habiro)) ⥤
      DerivedCategory (ModuleCat.{u} (ULift.{u} Hab.Habiro)) :=
  let K := ULift.{u} Hab.Habiro
  letI := (RingHom.ulift factorialHabiroAugmentation : K →+* ULift.{u} ℤ).toAlgebra
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
  (canonicalDerivedTensorProductFunctor K).flip.obj (single.obj (ModuleCat.of K (ULift.{u} ℤ)))

/-- The base-change arrow of clause c7 uses the inverse right unitor followed
by the map induced by the augmentation in the second factor. -/
@[expose] def factorialBaseChange (M : ModuleCat.{u} (ULift.{u} Hab.Habiro)) :
    (DerivedCategory.singleFunctor _ 0).obj M ⟶
      tensorRightZ.obj ((DerivedCategory.singleFunctor _ 0).obj M) :=
  let K := ULift.{u} Hab.Habiro
  letI := (RingHom.ulift factorialHabiroAugmentation : K →+* ULift.{u} ℤ).toAlgebra
  let single := DerivedCategory.singleFunctor (ModuleCat.{u} K) 0
  (derivedTensorProductRightUnitorIso (single.obj M)).inv ≫
    ((canonicalDerivedTensorProductFunctor K).obj (single.obj M)).map
      (single.map (ModuleCat.ofHom (Algebra.linearMap K (ULift.{u} ℤ))))

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The specified isomorphism of
clause c7 from the derived fibre to the ordinary quotient in degree zero. -/
def der (U : Presentation P R) (hU : U.HasFactorialEquations) :
    tensorRightZ.obj ((DerivedCategory.singleFunctor _ 0).obj U.moduleH) ≅
      (DerivedCategory.singleFunctor _ 0).obj U.quotientH :=
  (U.factorialHabiroEnvelope_derivedFiber hU).exists.choose

/-- The specified derived isomorphism takes base change to the quotient map. -/
theorem der_spec (U : Presentation P R) (hU : U.HasFactorialEquations) :
    factorialBaseChange U.moduleH ≫ (U.der hU).hom =
      (DerivedCategory.singleFunctor _ 0).map U.quotientHπ :=
  (U.factorialHabiroEnvelope_derivedFiber hU).exists.choose_spec

section DerivedHelpers

private theorem baseChange_natural {M N : ModuleCat.{u} (ULift.{u} Hab.Habiro)} (a : M ⟶ N) :
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} (ULift.{u} Hab.Habiro)) 0
    factorialBaseChange M ≫ tensorRightZ.map (single.map a) =
      single.map a ≫ factorialBaseChange N := by
  intro single
  let K := ULift.{u} Hab.Habiro
  let := (RingHom.ulift factorialHabiroAugmentation : K →+* ULift.{u} ℤ).toAlgebra
  let aug := single.map (ModuleCat.ofHom (Algebra.linearMap K (ULift.{u} ℤ)))
  let T := canonicalDerivedTensorProductFunctor K
  let g := single.map a
  let e := (canonicalDerivedTensorProduct K).rightUnitor
  have hu : g ≫ e.inv.app (single.obj N) =
      e.inv.app (single.obj M) ≫ (T.map g).app (single.obj (ModuleCat.of K K)) :=
    e.inv.naturality g
  change (e.inv.app (single.obj M) ≫ (T.obj (single.obj M)).map aug) ≫
      (T.map g).app _ = g ≫ e.inv.app (single.obj N) ≫ (T.obj (single.obj N)).map aug
  rw [Category.assoc, (T.map g).naturality, ← Category.assoc, ← hu, Category.assoc]

-- A surjection of modules can be cancelled between objects in degree zero.
-- Transport the source by the chosen isomorphism before using full faithfulness.
private theorem cancel_baseChange {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {M Q N : C} {X : D}
    (π : M ⟶ Q) [Epi π] (e : X ≅ F.obj Q) (b : F.obj M ⟶ X) (hb : b ≫ e.hom = F.map π)
    {f g : X ⟶ F.obj N} (hfg : b ≫ f = b ≫ g) : f = g := by
  apply (cancel_epi e.inv).mp
  obtain ⟨f', hf⟩ := F.map_surjective (e.inv ≫ f)
  obtain ⟨g', hg⟩ := F.map_surjective (e.inv ≫ g)
  rw [← hf, ← hg]
  apply congrArg F.map
  apply (cancel_epi π).mp
  apply F.map_injective
  rw [Functor.map_comp, Functor.map_comp, hf, hg, ← hb, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, hfg]

end DerivedHelpers

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Clause c11 for the first arrow
of (I.1.4.2.3). Derived base change of the map on completed envelopes agrees
under the specified comparisons with its map modulo h in degree zero. -/
theorem derived_natural (hU : U.HasFactorialEquations) (hV : V.HasFactorialEquations)
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} (ULift.{u} Hab.Habiro)) 0
    tensorRightZ.map (single.map (Dmap (U := U) (V := V) f)) ≫ (V.der hV).hom =
      (U.der hU).hom ≫ single.map (qmap (U := U) (V := V) f) := by
  intro single
  have : Epi U.quotientHπ := (ModuleCat.epi_iff_surjective _).mpr
    (fun z => Ideal.Quotient.mk_surjective (I := U.factorialHIdeal) z)
  apply cancel_baseChange single U.quotientHπ (U.der hU) _ (U.der_spec hU)
  rw [← Category.assoc, baseChange_natural, Category.assoc, V.der_spec,
    ← Category.assoc (factorialBaseChange U.moduleH) (U.der hU).hom, U.der_spec,
    ← Functor.map_comp, ← Functor.map_comp, quotientHπ_natural]

end Derived

end Masullo.ADII.Presentation
