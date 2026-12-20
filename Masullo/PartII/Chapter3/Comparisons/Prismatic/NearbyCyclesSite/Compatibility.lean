module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.LaurentUnit

/-! # Compatibility on charts and under coefficient reduction -/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits TauCeti Opposite CochainComplex
attribute [local instance] HasDerivedCategory.standard
universe u

section Reduction

variable {C : Type*} [Category* C] [Abelian C] {A B Z : CochainComplex C ℤ}

open HomComplex

private theorem lift_inl (f : A ⟶ B) (a : Z ⟶ A)
    (h : δ (-1) 0 (0 : Cochain Z B (-1)) + Cochain.ofHom (a ≫ f) = 0) (i : ℤ) :
    (mappingCocone.lift f a 0 h).f i =
      a.f i ≫ (mappingCocone.inl f).v i i (add_zero i) := by
  rw [← Category.comp_id ((mappingCocone.lift f a 0 h).f i),
    ← mappingCocone.id_X f i (i + -1) rfl, Preadditive.comp_add,
    ← Category.assoc, mappingCocone.lift_f_fst_f, ← Category.assoc _ ((mappingCocone.snd f).v _ _ _),
    mappingCocone.lift_f_snd_v]
  simp

private theorem inl_map {A' B' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) (i : ℤ) :
    (mappingCocone.inl f).v i i (add_zero _) ≫
      ((mappingCone.map f g a b h)⟦(-1 : ℤ)⟧').f i =
    a.f i ≫ (mappingCocone.inl g).v i i (add_zero _) := by
  unfold mappingCocone.inl
  erw [HomComplex.Cochain.rightShift_v _ _ _ _ _ _ _ (i + -1) rfl,
    HomComplex.Cochain.rightShift_v (mappingCone.inl g) _ _ _ _ _ _ (i + -1) rfl]
  simp [mappingCone.map]
  erw [mappingCone.inl_v_desc_f]
  simp
  rfl

private theorem lift_square {A' B' Z' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g)
    (t : Z ⟶ A) (s : Z' ⟶ A') (c : Z ⟶ Z') (w : t ≫ a = c ≫ s)
    (ht : δ (-1) 0 (0 : Cochain Z B (-1)) + Cochain.ofHom (t ≫ f) = 0)
    (hs : δ (-1) 0 (0 : Cochain Z' B' (-1)) + Cochain.ofHom (s ≫ g) = 0) :
    mappingCocone.lift f t 0 ht ≫ (mappingCone.map f g a b h)⟦(-1 : ℤ)⟧' =
      c ≫ mappingCocone.lift g s 0 hs := by
  ext i
  have hi := HomologicalComplex.congr_hom w i
  simp only [HomologicalComplex.comp_f] at hi
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, lift_inl, lift_inl, Category.assoc,
    inl_map, ← Category.assoc, hi, Category.assoc]
  rfl

/-- The comparison of sections commutes with coefficient reduction already
on complexes. Both inclusions use the same zero homotopy. -/
theorem finiteSection_step (p m : ℕ) (a : Z ⟶ A) (f : A ⟶ B) (ha : a ≫ f = 0) :
    finiteSection (m * p) a f ha ≫ finiteFibreStep p m f =
      coeffStep p m Z ≫ finiteSection m a f ha := by
  unfold finiteSection finiteFibreStep
  exact lift_square _ _ _ _ (reduceMap_step p m f) _ _ _ (reduceMap_step p m a) _ _

end Reduction

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

/-- The generator rule in the actual lifted modules occurring in
`laurentFamilies`, in every degree and on every model. -/
theorem generatorChange_model (M : ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))
    (o o' : P.obj.prism.Orientation) (v : P.obj.carrierˣ) (hv : o'.gen = v.val * o.gen)
    (x : M) (n : ℕ) :
    LocalizedModule.mk (S := denominators P) x
        (⟨ULift.up o.gen, gen_mem_finiteDenoms P.obj.prism o⟩ ^ n) =
      LocalizedModule.mk (S := denominators P) ((ULift.up.{u+1} v.val) ^ n • x)
        (⟨ULift.up o'.gen, gen_mem_finiteDenoms P.obj.prism o'⟩ ^ n) := by
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  rw [one_smul, one_smul]
  change (ULift.up.{u+1} o'.gen) ^ n • x =
    (ULift.up.{u+1} o.gen) ^ n • (ULift.up.{u+1} v.val) ^ n • x
  rw [show ULift.up.{u+1} o'.gen = ULift.up v.val * ULift.up o.gen from congrArg ULift.up hv,
    mul_pow, mul_comm, mul_smul]

/-- The identity of a plus ring presents the whole rational open. -/
theorem rationalChart_id (S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (h : PlusRing p S) : RationalChart (P := P) (𝟙 S) := by
  refine ⟨h, 0, Fin.elim0, 1, 0, ?_, fun i => Fin.elim0 i, ?_⟩
  · rw [pow_zero]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · intro B _ g _
    exact ⟨g, Category.id_comp _, fun l hl => (Category.id_comp l).symm.trans hl⟩

/-- The identity also gives a finite étale chart. -/
theorem finiteEtaleChart_id (S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (h : PlusRing p S) : FiniteEtaleChart (P := P) (𝟙 S) :=
  ⟨h, RingHom.isIntegral_of_surjective _ Function.surjective_id, RingHom.id _, rfl,
    RingHom.Finite.id _, RingHom.Etale.of_bijective Function.bijective_id⟩

/-- Every formal affine open whose ring already is a plus ring yields
an object of the analytic basis with its given structure map. -/
theorem eta_basis_of_plusRing (S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (h : PlusRing p S) (j : (models P).obj (op S) ⟶ X)
    (hj : ∀ n, AlgebraicGeometry.IsOpenImmersion (j.app n)) :
    (eta X).basis ((eta X).points.elementsMk S j) := by
  refine ⟨S, S, S, j, h.1, hj, 𝟙 _, 𝟙 _, 𝟙 _, rationalChart_id P S h,
    finiteEtaleChart_id P S h, rationalChart_id P S h, ?_⟩
  erw [Category.id_comp, Category.id_comp, op_id, (models P).map_id, Category.id_comp]

section Steps

variable {D : Type*} [Category* D] [Abelian D]
    (L : AddCommGrpCat.{0} ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Reduction on the finite constant sheaves, computed on their integral
two-term resolutions. -/
@[expose] def constantStep (p M m : ℕ) [NeZero M] [NeZero m] (hm : M = m * p) :
    (DerivedCategory.singleFunctor D 0).obj (L.obj (AddCommGrpCat.of (ZMod M))) ⟶
      (DerivedCategory.singleFunctor D 0).obj (L.obj (AddCommGrpCat.of (ZMod m))) := by
  subst M
  exact (constantConeIso L (m * p)).inv ≫ DerivedCategory.Q.map (coeffStep p m _) ≫
    (constantConeIso L m).hom

variable {A B : CochainComplex D ℤ}

@[expose] def fibreStep (p M m : ℕ) (hm : M = m * p) (f : A ⟶ B) :
    finiteFibre M f ⟶ finiteFibre m f := by
  subst M
  exact finiteFibreStep p m f

theorem constantStep_section (p M m : ℕ) [NeZero M] [NeZero m] (hm : M = m * p)
    (a : (singleFunctor D 0).obj (L.obj (AddCommGrpCat.of ℤ)) ⟶ A) (f : A ⟶ B)
    (ha : a ≫ f = 0) :
    ((constantConeIso L M).inv ≫ DerivedCategory.Q.map (finiteSection M a f ha)) ≫
      DerivedCategory.Q.map (fibreStep p M m hm f) =
    constantStep L p M m hm ≫
      (constantConeIso L m).inv ≫ DerivedCategory.Q.map (finiteSection m a f ha) := by
  subst M
  dsimp only [constantStep, fibreStep]
  rw [Category.assoc, ← DerivedCategory.Q.map_comp, finiteSection_step, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc, DerivedCategory.Q.map_comp]

end Steps


/-- Reduction on the model of the finite constant presheaf. -/
@[expose] def modelConstantStep (r : ℕ+) :
    (DerivedCategory.singleFunctor _ 0).obj ((modelConstant P X).obj
        (AddCommGrpCat.of (ZMod (p ^ (r + 1).val)))) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((modelConstant P X).obj
        (AddCommGrpCat.of (ZMod (p ^ r.val)))) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constantStep (modelConstant P X) p _ _ (pow_succ p r.val)

/-- The map from exponent r+1 to r on the prismatic fixed points. -/
@[expose] def fixedPresheafStep (r : ℕ+) :
    fixedPresheaf P X (r + 1) ⟶ fixedPresheaf P X r := by
  dsimp only [fixedPresheaf]
  exact fibreStep p _ _ (pow_succ p r.val) _

theorem fixedUnit_step (r : ℕ+) :
    fixedUnit P X (r + 1) ≫ DerivedCategory.Q.map (fixedPresheafStep P X r) =
      modelConstantStep P X r ≫ fixedUnit P X r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  dsimp only [fixedUnit, fixedPresheafStep, modelConstantStep]
  apply constantStep_section

section Comparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem quasiIso_resolution_map {M : C} (I J : InjectiveResolution M)
    (f : I.cocomplex ⟶ J.cocomplex) (hf : I.ι ≫ f = J.ι) (F : C ⥤ D) [F.Additive] :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map f) := by
  let g := InjectiveResolution.desc (𝟙 M) I J
  have hg : J.ι ≫ g = I.ι := by
    rw [show g = _ from rfl, InjectiveResolution.desc_commutes, CategoryTheory.Functor.map_id,
      Category.id_comp]
  let e : HomotopyEquiv I.cocomplex J.cocomplex :=
    { hom := f
      inv := g
      homotopyHomInvId := InjectiveResolution.descHomotopy (𝟙 M) (I := I) (J := I) _ _
        (by rw [← Category.assoc, hf, hg, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp])
      homotopyInvHomId := InjectiveResolution.descHomotopy (𝟙 M) (I := J) (J := J) _ _
        (by rw [← Category.assoc, hg, hf, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]) }
  exact (F.mapHomotopyEquiv e).quasiIso_hom

private theorem quasiIso_twist_map (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (hT : ∀ Y, Injective Y → Injective (T.obj Y))
    {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
    (F : C ⥤ D) [F.Additive] :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map (twistComparison T I J)) :=
  let I' : InjectiveResolution (T.obj M) :=
    { cocomplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
      injective := fun i => hT _ (I.injective i)
      ι := twistAugmentation T I }
  quasiIso_resolution_map I' J _ (twistComparison_comm T I J) F

private theorem injective_twist {R : Type u} [CommRing R] (σ : R →+* R)
    (hσ : Function.Bijective σ) {B : Type u} [SmallCategory B] (K : GrothendieckTopology B)
    (Y : Sheaf K (ModuleCat.{u} R)) (hY : Injective Y) :
    Injective ((sheafCompose K (ModuleCat.restrictScalars σ)).obj Y) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} (RingEquiv.ofBijective σ hσ)
  exact (Sheaf.adjunction K e.symm.toAdjunction).map_injective Y hY

attribute [local instance] instTwistNearbyAdd instTwistNearbyLim instTwistNearbyColim

/-- When the base is perfect, the backwards arrow in the presentation of
Frobenius is a quasi-isomorphism even on the simultaneous localized diagram.
Indeed the twist preserves injectives, so comparison is a homotopy
equivalence before and after applying any additive functor. -/
theorem laurent_twist_quasiIso (hp : DeltaRing.IsPerfect p P.obj.carrier) :
    let τ := (DeltaRing.frobenius p P.obj.carrier).ulift.{u+1,u+1}
    let T := sheafCompose (flatTopology P X) (ModuleCat.restrictScalars.{u+1} τ)
    let I := InjectiveResolution.of (deltaO P X)
    let I' := InjectiveResolution.of (T.obj (deltaO P X))
    let F := laurentFamilies X _ (denominators P)
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map (twistComparison T I I')) := by
  let τ := (DeltaRing.frobenius p P.obj.carrier).ulift.{u+1,u+1}
  have hτ : Function.Bijective τ :=
    ULift.ringEquiv.symm.bijective.comp (hp.bijective.comp ULift.ringEquiv.bijective)
  exact quasiIso_twist_map _ (injective_twist τ hτ (flatTopology P X)) _ _ _

end Comparison

end Masullo.Foundations.PrismaticSite
