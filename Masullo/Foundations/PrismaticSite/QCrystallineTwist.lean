module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite

/-!
# The test functor for the twisted comparison

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 16.18.
For the constant smooth family the twist at precision n has factors
Spec((D/d)/p^(n+1)) and Spec R over Spec ℤ. The scalar factor is forced.
On the second factor we must apply Frobenius to the given point.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory

section Twist

variable {p : ℕ} [Fact p.Prime] (P : BP.{0} p)

/-- Paper: BS Theorem 16.18, p. 113. Levelwise p-completed base change
of the constant family along V → D/d. Products of schemes are over Spec ℤ. -/
@[expose] def twistedTarget (R : SmoothZ) : PadicFormalTarget P where
  level n := Limits.prod (baseLevel P n) (Spec R.obj)
  proj _ := prod.fst
  step n := prod.map (baseStep P n) (𝟙 _)
  cartesian n := (IsPullback.of_prod_fst_with_id (baseStep P n) (Spec R.obj)).flip

/-- The morphism of twists induced by a map of integral algebras. -/
@[expose] def twistMap {R S : SmoothZ} (f : R ⟶ S) :
    twistedTarget P S ⟶ twistedTarget P R where
  app _ := prod.map (𝟙 _) (Spec.map f.hom)
  over _ := by dsimp only [twistedTarget]; rw [prod.map_fst, Category.comp_id]
  naturality _ := by
    dsimp only [twistedTarget]
    apply prod.hom_ext <;> simp

/-- Functoriality of the formal target before taking sections. -/
@[expose] def twistFunctor : SmoothZᵒᵖ ⥤ PadicFormalTarget P where
  obj R := twistedTarget P R.unop
  map f := twistMap P f.unop
  map_id R := by
    apply PadicFormalTarget.Hom.ext
    funext n
    change prod.map (𝟙 (baseLevel P n)) (Spec.map (𝟙 R.unop.obj)) = 𝟙 _
    rw [Spec.map_id]
    apply prod.hom_ext <;> simp
  map_comp {R S T} f g := by
    apply PadicFormalTarget.Hom.ext
    funext n
    change prod.map (𝟙 (baseLevel P n)) (Spec.map (g.unop.hom ≫ f.unop.hom)) =
      prod.map (𝟙 _) (Spec.map f.unop.hom) ≫ prod.map (𝟙 _) (Spec.map g.unop.hom)
    rw [Spec.map_comp]
    apply prod.hom_ext <;> simp

end Twist

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) {R S : SmoothZ}

/-- Inclusion of the integral variables into the completed target. -/
@[expose] def integralInput (R : SmoothZ) : R.obj →+* (qTarget b).obj R :=
  (algebraMap (b.V ⊗[ℤ] R.obj)
    (AdicCompletion (Ideal.span {(p.val : b.V ⊗[ℤ] R.obj)}) (b.V ⊗[ℤ] R.obj))).comp
      Algebra.TensorProduct.includeRight.toRingHom

theorem integralInput_map (f : R ⟶ S) (r : R.obj) :
    ((qTarget b).map f).hom (integralInput b R r) = integralInput b S (f.hom.hom r) := by
  let g := Algebra.TensorProduct.map (AlgHom.id b.V b.V) f.hom.hom.toIntAlgHom
  refine (AdicCompletion.mapₐ_of g (preserves_p p.val g) (1 ⊗ₜ[ℤ] r)).trans ?_
  exact congrArg (AdicCompletion.of (Ideal.span {(p.val : b.V ⊗[ℤ] S.obj)}) (b.V ⊗[ℤ] S.obj))
    (Algebra.TensorProduct.map_tmul (AlgHom.id b.V b.V) f.hom.hom.toIntAlgHom 1 r)

/-- Paper: BS Theorem 16.18, p. 113. Frobenius descends from E/J to E/d.
No identification of T with E/J is assumed. -/
@[expose] def QTest.residuePhi (E : QTest b) :
    E.U.right.obj.carrier ⧸ E.J →+* E.U.right.obj.carrier ⧸ E.U.right.obj.prism.ideal :=
  Ideal.quotientMap _ (DeltaRing.frobenius p.val _) (by
    rw [E.pair.prismIdeal]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact QCrys.mem_frobeniusPreimageIdeal.mp (E.pair.frobenius hx))

theorem QTest.residuePhi_mk (E : QTest b) (x : E.U.right.obj.carrier) :
    E.residuePhi b (Ideal.Quotient.mk E.J x) =
      Ideal.Quotient.mk _ (DeltaRing.frobenius p.val _ x) :=
  Ideal.quotientMap_mk

/-- The second component of the twisted point, reduced to precision n. -/
@[expose] def twistValue (E : QTest b) (x : ((qPoints b).obj (op R)).obj E) (n : ℕ) :
    R.obj →+* E.U.right.obj.carrier ⧸ testIdeal E.U.right n :=
  (Ideal.Quotient.factor (show E.U.right.obj.prism.ideal ≤ testIdeal E.U.right n from
    le_sup_left)).comp ((E.residuePhi b).comp
      ((qPointHom b (R := R) (E := E) x).toRingHom.comp (integralInput b R)))

theorem twistValue_mk (E : QTest b) (x : ((qPoints b).obj (op R)).obj E) (n : ℕ)
    (r : R.obj) (a : E.U.right.obj.carrier)
    (h : qPointHom b (R := R) (E := E) x (integralInput b R r) = Ideal.Quotient.mk E.J a) :
    twistValue b (R := R) E x n r =
      Ideal.Quotient.mk _ (DeltaRing.frobenius p.val _ a) := by
  exact congrArg (Ideal.Quotient.factor (show E.U.right.obj.prism.ideal ≤
    testIdeal E.U.right n from le_sup_left))
    ((congrArg (E.residuePhi b) h).trans (QTest.residuePhi_mk b E a))

theorem twistValue_step (E : QTest b) (x : ((qPoints b).obj (op R)).obj E) (n : ℕ) :
    testStep E.U.right n ≫ Spec.map (CommRingCat.ofHom (twistValue b (R := R) E x (n+1))) =
      Spec.map (CommRingCat.ofHom (twistValue b (R := R) E x n)) := by
  unfold testStep
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := E.J)
    (qPointHom b (R := R) (E := E) x (integralInput b R r))
  rw [RingHom.comp_apply, twistValue_mk b E x _ r a ha.symm, Ideal.Quotient.factor_mk,
    twistValue_mk b E x _ r a ha.symm]

section Product

variable {A B C D Y Z : Scheme.{0}}

theorem product_step (a : A ⟶ B) (c : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    (x : A ⟶ Y) (y : B ⟶ Y) (h : a ≫ g = f ≫ c) (k : a ≫ y = x) :
    a ≫ prod.lift g y = prod.lift f x ≫ prod.map c (𝟙 Y) := by
  apply prod.hom_ext <;> simp [h, k]

theorem product_pre (a : A ⟶ B) (f : A ⟶ C) (g : B ⟶ C) (x : A ⟶ Y) (y : B ⟶ Y)
    (h : a ≫ g = f) (k : a ≫ y = x) : a ≫ prod.lift g y = prod.lift f x := by
  apply prod.hom_ext <;> simp [h, k]

theorem product_post (a : Y ⟶ Z) (f : A ⟶ C) (x : A ⟶ Y) (y : A ⟶ Z)
    (k : x ≫ a = y) : prod.lift f x ≫ prod.map (𝟙 C) a = prod.lift f y := by
  apply prod.hom_ext <;> simp [k]

end Product

/-- Paper: BS Theorem 16.18, p. 113. The induced point of the twisted
formal scheme at all precisions. -/
@[expose] def twistPoint (E : QTest b) (x : ((qPoints b).obj (op R)).obj E) :
    testPoint b.P (twistedTarget b.P R) E.U where
  app n := prod.lift (testMap E.U.hom n ≫ testProjection b.P n)
    (Spec.map (CommRingCat.ofHom (twistValue b (R := R) E x n)))
  over n := prod.lift_fst _ _
  naturality n := product_step _ _ _ _ _ _ (by
    rw [← Category.assoc, testMap_step, Category.assoc, testProjection_step, Category.assoc])
    (twistValue_step b E x n)

theorem twistValue_map {E F : QTest b} (f : E ⟶ F)
    (x : ((qPoints b).obj (op R)).obj E) (n : ℕ) :
    testMap f.map.right n ≫ Spec.map (CommRingCat.ofHom (twistValue b (R := R) E x n)) =
      Spec.map (CommRingCat.ofHom
        (twistValue b (R := R) F (((qPoints b).obj (op R)).map f x) n)) := by
  unfold testMap
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g => Spec.map (CommRingCat.ofHom g))
  apply RingHom.ext
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := E.J)
    (qPointHom b (R := R) (E := E) x (integralInput b R r))
  have h : qPointHom b (R := R) (E := F) (((qPoints b).obj (op R)).map f x)
      (integralInput b R r) = Ideal.Quotient.mk F.J (f.map.right.hom.toRingHom a) :=
    (congrArg (QTest.modJ b f) ha.symm).trans (QTest.modJ_mk b f a)
  rw [RingHom.comp_apply, twistValue_mk b E x _ r a ha.symm, Ideal.quotientMap_mk,
    twistValue_mk b F _ _ r _ h]
  exact congrArg (Ideal.Quotient.mk _) (f.map.right.hom.map_frobenius a)

/-- The map of point functors over the forgetful functor to prisms. -/
@[expose] def twistPoints (R : SmoothZ) :
    (qPoints b).obj (op R) ⟶ QTest.forget b ⋙ points b.P (twistedTarget b.P R) where
  app E := TypeCat.ofHom (twistPoint b (R := R) E)
  naturality E F f := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply testPoint.ext
    funext n
    symm
    exact product_pre (testMap f.map.right n) (testMap F.U.hom n ≫ testProjection b.P n)
      (testMap E.U.hom n ≫ testProjection b.P n) _ _
      (by rw [← Category.assoc, ← testMap_comp, Under.w]) (twistValue_map b f x n)

theorem twistValue_pre (f : R ⟶ S) (E : QTest b)
    (x : ((qPoints b).obj (op S)).obj E) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (twistValue b (R := S) E x n)) ≫ Spec.map f.hom =
      Spec.map (CommRingCat.ofHom (twistValue b (R := R) E
        (((qPoints b).map f.op).app E x) n)) := by
  erw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have h := integralInput_map b f r
  exact congrArg (fun z => Ideal.Quotient.factor
    (show E.U.right.obj.prism.ideal ≤ testIdeal E.U.right n from le_sup_left)
    (E.residuePhi b (qPointHom b (R := S) (E := E) x z))) h.symm

/-- The twisted point commutes with changes of smooth algebra. -/
theorem twistPoints_natural (f : R ⟶ S) :
    (qPoints b).map f.op ≫ twistPoints b R =
      twistPoints b S ≫ Functor.whiskerLeft (QTest.forget b) (pointMap (twistMap b.P f)) := by
  apply NatTrans.ext
  funext E
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext x
  apply testPoint.ext
  funext n
  symm
  exact product_post (Spec.map f.hom) (testMap E.U.hom n ≫ testProjection b.P n) _ _
    (twistValue_pre b f E x n)

/-- Paper: BS Theorem 16.18, p. 113. The test functor in ring variance. -/
@[expose] def prismTests (R : SmoothZ) :
    (QSite b R)ᵒᵖ ⥤ (Site b.P (twistedTarget b.P R))ᵒᵖ :=
  (opOpEquivalence _).functor ⋙ AsSmall.down ⋙ (twistPoints b R).mapElements ⋙
    Functor.Elements.precomp (QTest.forget b) _ ⋙ AsSmall.up ⋙ (opOpEquivalence _).inverse

theorem prismTests_natural (f : R ⟶ S) :
    (onPoints ((qPoints b).map f.op)).op ⋙ prismTests b R =
      prismTests b S ⋙ (siteMap (twistMap b.P f)).op := by
  have h := congrArg (fun η : (qPoints b).obj (op S) ⟶
      QTest.forget b ⋙ points b.P (twistedTarget b.P R) =>
    (opOpEquivalence _).functor ⋙ AsSmall.down ⋙
      η.mapElements ⋙ Functor.Elements.precomp (QTest.forget b) _ ⋙
      AsSmall.up.{0,1,1} ⋙ (opOpEquivalence _).inverse) (twistPoints_natural b f)
  exact h

end Masullo.Foundations.PrismaticSite
