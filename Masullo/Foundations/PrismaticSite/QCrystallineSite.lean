module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
public import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The affine q-crystalline site

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §16.2.
The only covering sieves are maximal. We compute additive derived sections
as the right derived limit in the category of all module-valued diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

/-- Smooth ℤ-algebras, in the same universe as the two bases. -/
@[expose] def smoothZ : ObjectProperty CommRingCat.{0} := fun R => Algebra.Smooth ℤ R

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)

/-- Paper: BS Definition 16.12, p. 111. An unpointed q-PD pair over the
base. The structure map on E/J is determined on every scalar by the
surjectivity of D → V and the commutation condition. -/
structure QTest where
  U : Under b.P
  J : Ideal U.right.obj.carrier
  pair : IsQPD U.right (U.hom.hom.toRingHom b.q) J
  over : b.H ≤ J.comap U.hom.hom.toRingHom
  scalar : b.V →+* U.right.obj.carrier ⧸ J
  scalar_reduce : ∀ x, scalar (b.reduce x) = Ideal.Quotient.mk J (U.hom.hom.toRingHom x)

namespace QTest

variable {b}

/-- Paper: BS Definition 16.12, p. 111. Arrows in ring variance preserve
the q-PD ideal as well as the underlying map of δ-algebras. -/
@[ext] structure Hom (E F : QTest b) where
  map : E.U ⟶ F.U
  ideal_le : E.J ≤ F.J.comap map.right.hom.toRingHom

instance instCategoryQTest : Category.{0} (QTest b) where
  Hom := Hom
  id E := ⟨𝟙 _, fun x hx => by
    change (Prism.Hom.id _).toRingHom x ∈ E.J
    exact (Prism.Hom.id_apply E.U.right.obj.prism x).symm ▸ hx⟩
  comp f g := ⟨f.map ≫ g.map, fun x hx => by
    rw [Ideal.mem_comap]
    exact (Prism.Hom.comp_apply g.map.right.hom f.map.right.hom x).symm ▸ g.ideal_le (f.ideal_le hx)⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

variable (b)

/-- The underlying pointed prism without a target. -/
@[expose] def forget : QTest b ⥤ Under b.P where
  obj E := E.U
  map f := f.map

/-- The quotient E/J with its induced V-algebra structure. -/
@[expose] def residue (E : QTest b) : CommAlgCat.{0} b.V :=
  letI := E.scalar.toAlgebra
  CommAlgCat.of b.V (E.U.right.obj.carrier ⧸ E.J)

/-- Bundle a quotient map with its scalar compatibility. -/
@[expose] def overHom {V : Type} [CommRing V] {A B : CommAlgCat.{0} V}
    (f : A →+* B) (h : ∀ v, f (algebraMap V A v) = algebraMap V B v) : A ⟶ B :=
  CommAlgCat.ofHom { f with commutes' := h }

/-- Reduction of a morphism modulo its q-PD ideals. -/
@[expose] def modJ {E F : QTest b} (f : E ⟶ F) :
    E.U.right.obj.carrier ⧸ E.J →+* F.U.right.obj.carrier ⧸ F.J :=
  Ideal.quotientMap (I := E.J) F.J f.map.right.hom.toRingHom f.ideal_le

theorem modJ_mk {E F : QTest b} (f : E ⟶ F) (x : E.U.right.obj.carrier) :
    modJ b f (Ideal.Quotient.mk E.J x) = Ideal.Quotient.mk F.J (f.map.right.hom.toRingHom x) :=
  Ideal.quotientMap_mk

theorem modJ_scalar {E F : QTest b} (f : E ⟶ F) (v : b.V) :
    modJ b f (E.scalar v) = F.scalar v := by
  obtain ⟨x, rfl⟩ := b.onto v
  rw [E.scalar_reduce, F.scalar_reduce, modJ_mk]
  exact congrArg (Ideal.Quotient.mk F.J)
    ((Prism.Hom.comp_apply f.map.right.hom E.U.hom.hom x).symm.trans
      (congrArg (fun g : b.P ⟶ F.U.right => g.hom.toRingHom x) (Under.w f.map)))

/-- The map on quotients is linear over the specified scalar map. -/
@[expose] def residueMap {E F : QTest b} (f : E ⟶ F) : residue b E ⟶ residue b F :=
  overHom (A := residue b E) (B := residue b F) (modJ b f) (modJ_scalar b f)

/-- The functor of residue algebras. -/
@[expose] def residues : QTest b ⥤ CommAlgCat.{0} b.V where
  obj := residue b
  map := residueMap b
  map_id E := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.J) y
    change modJ b (𝟙 E) (Ideal.Quotient.mk E.J x) = Ideal.Quotient.mk E.J x
    rw [modJ_mk]
    exact congrArg (Ideal.Quotient.mk E.J) (Prism.Hom.id_apply E.U.right.obj.prism x)
  map_comp {E F G} f g := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.J) y
    change modJ b (f ≫ g) (Ideal.Quotient.mk E.J x) = modJ b g (modJ b f (Ideal.Quotient.mk E.J x))
    rw [modJ_mk, modJ_mk, modJ_mk]
    exact congrArg (Ideal.Quotient.mk G.J) (Prism.Hom.comp_apply g.map.right.hom f.map.right.hom x)

end QTest

section Completion

/-- Scalar extension of a smooth integral algebra to the residue base. -/
@[expose] def qScalarExtension : SmoothZ ⥤ CommAlgCat.{0} b.V where
  obj R := CommAlgCat.of b.V (b.V ⊗[ℤ] R.obj)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id b.V b.V) f.hom.hom.toIntAlgHom)
  map_id _ := CommAlgCat.hom_ext Algebra.TensorProduct.map_id
  map_comp f g := CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp
    (AlgHom.id b.V b.V) (AlgHom.id b.V b.V) g.hom.hom.toIntAlgHom f.hom.hom.toIntAlgHom)

theorem preserves_p {V A B : Type} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] (n : ℕ) (f : A →ₐ[V] B) :
    Ideal.span {(n : A)} ≤ (Ideal.span {(n : B)}).comap f := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

/-- p-adic completion on V-algebras. -/
@[expose] def qCompletion : CommAlgCat.{0} b.V ⥤ CommAlgCat.{0} b.V where
  obj S := CommAlgCat.of b.V (AdicCompletion (Ideal.span {(p.val : S)}) S)
  map f := CommAlgCat.ofHom (AdicCompletion.mapₐ f.hom (preserves_p p.val f.hom))
  map_id S := CommAlgCat.hom_ext (AdicCompletion.mapₐ_id
    (preserves_p p.val (AlgHom.id b.V S)))
  map_comp f g := CommAlgCat.hom_ext (AdicCompletion.mapₐ_comp g.hom
    (preserves_p p.val g.hom) f.hom (preserves_p p.val f.hom)).symm

/-- Paper: BS Definition 16.12, p. 111. Specialization to the completed
constant smooth family T = (V ⊗ℤ R)∧ₚ. -/
@[expose] def qTarget : SmoothZ ⥤ CommAlgCat.{0} b.V :=
  qScalarExtension b ⋙ qCompletion b

/-- Paper: BS Definition 16.12, p. 111. The functor of actual V-algebra
maps T → E/J. An arrow of smooth rings acts by precomposition. -/
@[expose] def qPoints : SmoothZᵒᵖ ⥤ QTest b ⥤ Type :=
  (qTarget b).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (QTest.residues b)

/-- Unwrap the point as an algebra homomorphism on the completed ring. -/
@[expose] def qPointHom {R : SmoothZ} {E : QTest b}
    (x : ((qPoints b).obj (op R)).obj E) :
    ((qTarget b).obj R) →ₐ[b.V] ((QTest.residues b).obj E) :=
  CommAlgCat.Hom.hom x

end Completion

/-- Paper: BS Definition 16.12, p. 111. The site has geometric variance. -/
@[expose] def QSite (R : SmoothZ) := (AsSmall.{1} ((qPoints b).obj (op R)).Elements)ᵒᵖ

instance instSmallCategoryQSite (R : SmoothZ) : SmallCategory (QSite b R) :=
  inferInstanceAs (SmallCategory (AsSmall.{1} ((qPoints b).obj (op R)).Elements)ᵒᵖ)

/-- Paper: BS Definition 16.12, p. 111. Only maximal sieves cover. -/
@[expose] def qTopology (R : SmoothZ) : GrothendieckTopology (QSite b R) := ⊥

/-- Forget the point and q-PD ideal, retaining the D-algebra test. -/
@[expose] def qUnder (R : SmoothZ) : (QSite b R)ᵒᵖ ⥤ Under b.P :=
  (forgetPoint ((qPoints b).obj (op R))).leftOp ⋙ QTest.forget b

/-- Paper: BS Definition 16.12, p. 111. The structure presheaf of D-algebras. -/
@[expose] def qRings (R : SmoothZ) : (QSite b R)ᵒᵖ ⥤ CommAlgCat.{0} b.ring :=
  qUnder b R ⋙ underAlgebras b.P

/-- The additive structure sheaf on the indiscrete site. -/
@[expose] def qO (R : SmoothZ) : Sheaf (qTopology b R) (ModuleCat.{1} (ULift.{1} b.ring)) :=
  ⟨qUnder b R ⋙ testModules b.P, Presheaf.isSheaf_bot _⟩

section Diagram

open DerivedCategory

variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {A : Type 1} [CommRing A]

/-- The additive derived limit of a diagram in degree zero. -/
@[expose] def diagramSections (M : C ⥤ ModuleCat.{1} A) : Plus (ModuleCat.{1} A) :=
  lim.rightDerivedFunctorPlus.obj (Plus.Q.obj (inDegreeZero M))

/-- Restrict the ordinary sections cone along F. -/
@[expose] def coneRestriction (A : Type 1) [CommRing A] (F : C ⥤ D) :
    lim ⟶ (Functor.whiskeringLeft C D (ModuleCat.{1} A)).obj F ⋙ lim where
  app M := limit.pre M F
  naturality M N f := by
    change lim.map f ≫ limit.pre N F = limit.pre M F ≫ limMap (Functor.whiskerLeft F f)
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc,
      lim_map, limMap_π, Functor.whiskerLeft_app]

/-- Restrict the derived sections cone by exact precomposition of diagrams. -/
@[expose] def diagramRestriction (M : D ⥤ ModuleCat.{1} A) (F : C ⥤ D) :
    diagramSections M ⟶ diagramSections (F ⋙ M) :=
  transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F) (coneRestriction A F)
    (M := M) (𝟙 _)

theorem diagramRestriction_id (M : C ⥤ ModuleCat.{1} A) :
    diagramRestriction M (𝟭 C) = 𝟙 _ := by
  have h : coneRestriction A (𝟭 C) = 𝟙 lim := by
    exact NatTrans.ext (funext fun N => (limit.pre_id N).trans (lim.map_id N))
  unfold diagramRestriction
  rw [h]
  exact transferZero_id _ _

theorem diagramRestriction_comp (M : E ⥤ ModuleCat.{1} A) (F : C ⥤ D) (G : D ⥤ E) :
    diagramRestriction M (F ⋙ G) =
      diagramRestriction M G ≫ diagramRestriction (G ⋙ M) F := by
  let L := (Functor.whiskeringLeft D E (ModuleCat.{1} A)).obj G
  let U := (Functor.whiskeringLeft C D (ModuleCat.{1} A)).obj F
  have h : coneRestriction A (F ⋙ G) =
      coneRestriction A G ≫ Functor.whiskerLeft L (coneRestriction A F) :=
    NatTrans.ext (funext fun N => (limit.pre_pre N G F).symm)
  have e := transferZero_comp lim lim L (coneRestriction A G) lim U (coneRestriction A F)
    (𝟙 (L.obj M)) (𝟙 (U.obj (L.obj M)))
  rw [U.map_id, Category.id_comp (𝟙 (U.obj (L.obj M)))] at e
  unfold diagramRestriction
  rw [h]
  exact e

/-- Derived sections of a coefficient diagram pulled back to pointed tests,
contravariant in the functor of points. -/
@[expose] def pointedSections {K : Type 1} [Category.{0} K] (M : K ⥤ ModuleCat.{1} A) :
    (K ⥤ Type)ᵒᵖ ⥤ Plus (ModuleCat.{1} A) where
  obj F := diagramSections ((forgetPoint F.unop).leftOp ⋙ M)
  map {F _} f := diagramRestriction ((forgetPoint F.unop).leftOp ⋙ M) (onPoints f.unop).op
  map_id F := diagramRestriction_id ((forgetPoint F.unop).leftOp ⋙ M)
  map_comp {F _ _} f g := diagramRestriction_comp ((forgetPoint F.unop).leftOp ⋙ M)
    (onPoints g.unop).op (onPoints f.unop).op

/-- Return to the original coefficient ring without shrinking modules. -/
@[expose] def lowerSections (D : Type) [CommRing D] :
    Plus (ModuleCat.{1} (ULift.{1} D)) ⥤ DerivedCategory (ModuleCat.{1} D) :=
  Plus.ι ⋙ (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := D)).symm.toRingHom).mapDerivedCategory

end Diagram

/-- Paper: BS Definition 16.12, p. 111. Additive derived sections of the
q-crystalline structure sheaf, functorial in smooth ℤ-algebras. -/
@[expose] def qSections : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} b.ring) :=
  (qPoints b).rightOp ⋙ pointedSections (QTest.forget b ⋙ testModules b.P) ⋙ lowerSections b.ring

theorem qSections_obj (R : SmoothZ) : (qSections b).obj R =
    (lowerSections b.ring).obj (diagramSections (qO b R).obj) := by rfl

end Masullo.Foundations.PrismaticSite
