module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Cochains
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! # Cup products through ordinary reduction

A morphism respecting multiplication on cochains induces the corresponding
map on classes. This applies also after reduction by a second ideal.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard extendScalars_additive
universe u w
variable {S : Type u} [CommRing S]

section Classes
variable {K L : CochainComplex (ModuleCat.{w} S) ℕ}

private theorem paste {C : Type*} [Category* C] {X Y Z X' Y' Z' : C}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h : x ≫ f' = f ≫ y) (i : y ≫ g' = g ≫ z) :
    x ≫ f' ≫ g' = (f ≫ g) ≫ z := by rw [← Category.assoc, h, Category.assoc, i, Category.assoc]

private theorem map_class (f : K ⟶ L) {n : ℕ}
    {x : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)} (h : HasClass K x ξ) :
    HasClass L ((f.f n).hom x) (((cohomologyAt n).map (representedBy.map f)).hom ξ) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨(cyclesMap f n).hom z, ConcreteCategory.congr_hom (cyclesMap_i f n) z, ?_⟩
  have hn : (cohomologyAt n).map (representedBy.map f) ≫ (cohomologyIso L n).hom =
      (cohomologyIso K n).hom ≫ homologyMap f n :=
    paste ((DerivedCategory.homologyFunctorFactors _ (n : ℤ)).hom.naturality
      (extendMap f ComplexShape.embeddingUpNat))
      (extendHomologyIso_hom_naturality f ComplexShape.embeddingUpNat (j := n) rfl)
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f n).symm z).trans
    ((congrArg (homologyMap f n).hom hz).trans (ConcreteCategory.congr_hom hn.symm ξ))

private theorem class_unique {n : ℕ} {x : K.X n}
    {ξ η : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K x η) : ξ = η := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨t, ht, he⟩ := hy
  obtain rfl := (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance ht
  exact (ModuleCat.mono_iff_injective (cohomologyIso K n).hom).mp inferInstance (hz.symm.trans he)

/-- Multiplicativity on the nose, in all pairs of degrees. -/
@[expose] def Multiplicative (f : K ⟶ L) (P : CochainProduct K) (Q : CochainProduct L) : Prop :=
  ∀ i j (x : K.X i) (y : K.X j),
    (f.f (i+j)).hom (P.mul rfl x y) = Q.mul rfl ((f.f i).hom x) ((f.f j).hom y)

/-- A multiplicative map preserves the product defined using cocycle representatives. -/
theorem cup_of_mul {f : K ⟶ L} {P : CochainProduct K} {Q : CochainProduct L}
    (h : Multiplicative f P Q) : PreservesCup (representedBy.map f) P.cup Q.cup := by
  intro i j ξ η
  obtain ⟨x, hx⟩ := exists_hasClass _ ξ
  obtain ⟨y, hy⟩ := exists_hasClass _ η
  have a := map_class f (P.hasClass_cup hx hy)
  rw [h i j x y] at a
  exact class_unique a (Q.hasClass_cup (map_class f hx) (map_class f hy))

/-- Zeroth cocycles commute with all cochain maps. -/
theorem zero_natural (f : K ⟶ L) :
    (cohomologyAt 0).map (representedBy.map f) ≫ zerothCocycle L = zerothCocycle K ≫ f.f 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
  obtain ⟨x, hx⟩ := exists_hasClass K ξ
  exact (zerothCocycle_of_hasClass _ (map_class f hx)).trans
    (congrArg (f.f 0).hom (zerothCocycle_of_hasClass _ hx).symm)

end Classes

section Reduction

variable {K L : CochainComplex (ModuleCat.{u+1} S) ℕ}
variable (I : Ideal S)
local notation "q" => Ideal.Quotient.mk I

private theorem onto (M : ModuleCat.{u+1} S) :
    Function.Surjective (extendOne q M) := fun z => TensorProduct.exists_one_tmul_eq I z

private theorem map_one (f : K ⟶ L) (i : ℕ) (x : K.X i) :
    (((extendCochains q).map f).f i).hom (extendOne q (K.X i) x) =
      extendOne q (L.X i) ((f.f i).hom x) :=
  (ConcreteCategory.congr_hom
    ((ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).unit.naturality (f.f i)) x).symm

/-- Reduction by any ideal preserves multiplicativity on cochains. -/
theorem mul_mod {f : K ⟶ L} {P : CochainProduct K} {Q : CochainProduct L}
    (h : Multiplicative f P Q) :
    Multiplicative ((extendCochains q).map f) (P.extend q) (Q.extend q) := by
  intro i j x y
  obtain ⟨x, rfl⟩ := onto I (K.X i) x
  obtain ⟨y, rfl⟩ := onto I (K.X j) y
  let g := (extendCochains q).map f
  exact (congrArg (g.f (i+j)).hom
    (extendBilinear_one q (P.mul (i := i) (j := j) rfl) x y)).trans
    ((map_one I f _ _).trans ((congrArg (extendOne q (L.X (i+j))) (h i j x y)).trans
      ((extendBilinear_one q (Q.mul (i := i) (j := j) rfl) _ _).symm.trans
        (congrArg₂ (fun a b => (Q.extend q).mul (i := i) (j := j) rfl a b)
          (map_one I f i x).symm (map_one I f j y).symm))))

end Reduction


section Transport

variable {X Y Z : DerivedCategory (ModuleCat.{w} S)}
  {a : X ⟶ Y} {b : Y ⟶ Z} {p : CohomologyProduct X} {r : CohomologyProduct Y}
  {t : CohomologyProduct Z}

/-- Composition of product preserving maps. -/
theorem cup_comp (ha : PreservesCup a p r) (hb : PreservesCup b r t) :
    PreservesCup (a ≫ b) p t := by
  intro i j x y
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ha i j, hb i j]

/-- Detect a product equality by a multiplicative isomorphism. -/
theorem cup_cancel [IsIso b] (hb : PreservesCup b r t) (hab : PreservesCup (a ≫ b) p t) :
    PreservesCup a p r := by
  intro i j x y
  apply (ModuleCat.mono_iff_injective ((cohomologyAt (i+j)).map b)).mp inferInstance
  rw [hb]
  simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using hab i j x y

end Transport


section Image

variable {J : Type*} [Category* J]
variable {D : DerivedCategory (ModuleCat.{w} S)}
variable (F : J ⥤ DerivedCategory (ModuleCat.{w} S))
  (a : ∀ v, F.obj v ⟶ D) (p : ∀ v, CohomologyProduct (F.obj v))

private theorem move_product
    (ha : ∀ (v w : J) (f : v ⟶ w), F.map f ≫ a w = a v)
    (hp : ∀ (v w : J) (f : v ⟶ w), PreservesCup (F.map f) (p v) (p w))
    {v w : J} (f : v ⟶ w)
    (i j : ℕ) (x : (cohomologyAt i).obj (F.obj v)) (y : (cohomologyAt j).obj (F.obj v)) :
    ((cohomologyAt (i+j)).map (a v)).hom (p v i j x y) =
      ((cohomologyAt (i+j)).map (a w)).hom
        (p w i j (((cohomologyAt i).map (F.map f)).hom x)
          (((cohomologyAt j).map (F.map f)).hom y)) := by
  rw [← hp v w f, ← ha v w f, Functor.map_comp]
  rfl

/-- If the transition maps preserve products and the legs are isomorphisms,
then computing a product at any common stage gives the product at the vertex. -/
theorem image_leg [IsFiltered J] (hi : ∀ v, IsIso (a v))
    (ha : ∀ (v w : J) (f : v ⟶ w), F.map f ≫ a w = a v)
    (hp : ∀ (v w : J) (f : v ⟶ w), PreservesCup (F.map f) (p v) (p w))
    (v : J) : PreservesCup (a v) (p v) (CohomologyProduct.image F.obj a p) := by
  classical
  intro i j x y
  have hex : ∃ z : (cohomologyAt (i+j)).obj D, ∃ (w : J)
      (x' : (cohomologyAt i).obj (F.obj w)) (y' : (cohomologyAt j).obj (F.obj w)),
      ((cohomologyAt i).map (a w)).hom x' = ((cohomologyAt i).map (a v)).hom x ∧
      ((cohomologyAt j).map (a w)).hom y' = ((cohomologyAt j).map (a v)).hom y ∧
      ((cohomologyAt (i+j)).map (a w)).hom (p w i j x' y') = z :=
    ⟨_, v, x, y, rfl, rfl, rfl⟩
  obtain ⟨w, x', y', hx, hy, hz⟩ := hex.choose_spec
  let z := IsFiltered.max v w
  let f : v ⟶ z := IsFiltered.leftToMax v w
  let g : w ⟶ z := IsFiltered.rightToMax v w
  have h := hi z
  have he (n : ℕ) (b : (cohomologyAt n).obj (F.obj v)) (c : (cohomologyAt n).obj (F.obj w))
      (eq : ((cohomologyAt n).map (a w)).hom c = ((cohomologyAt n).map (a v)).hom b) :
      ((cohomologyAt n).map (F.map f)).hom b = ((cohomologyAt n).map (F.map g)).hom c := by
    apply (ModuleCat.mono_iff_injective ((cohomologyAt n).map (a z))).mp inferInstance
    rw [← ha v z f, ← ha w z g, Functor.map_comp, Functor.map_comp] at eq
    exact eq.symm
  rw [CohomologyProduct.image, dite_eq_left hex, ← hz,
    move_product F a p ha hp f, move_product F a p ha hp g, he i x x' hx, he j y y' hy]

end Image

section Normalized

variable {C : Type*} [Category* C] (E : C ⥤ CosimplicialObject (CommAlgCat.{u} S))

/-- Naturality of the product on a cosimplicial algebra. -/
theorem frontBack_natural {X Y : CosimplicialObject (CommAlgCat.{w} S)} (g : X ⟶ Y)
    (i j : ℕ) (x : X.obj ⦋i⦌) (y : X.obj ⦋j⦌) :
    (g.app ⦋i+j⦌).hom (frontBack X rfl x y) =
      frontBack Y rfl ((g.app ⦋i⦌).hom x) ((g.app ⦋j⦌).hom y) := by
  rw [frontBack_apply, frontBack_apply, map_mul]
  exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom (g.naturality _) x)
    (ConcreteCategory.congr_hom (g.naturality _) y)

/-- The normalized product is functorial, including after raising the universe. -/
theorem normalized_mul {c d : C} (g : c ⟶ d) :
    Multiplicative (((ModuleCat.uliftFunctor.{u+1,u} S).mapHomologicalComplex
      (ComplexShape.up ℕ)).map ((normalizedCochains (E ⋙ cosimplicialModule)).asFunctor.map g))
      (normalizedProduct E c).lift (normalizedProduct E d).lift := by
  intro i j x y
  exact ULift.ext (Subtype.ext (frontBack_natural (E.map g) i j x.down.val y.down.val))

end Normalized


section Comparison
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "F" => Presentation.completedAlgebras N k
local notation "q" => Ideal.Quotient.mk G.I

private theorem specialize_product (V : Presentation (A ⧸ G.I)) (i j : ℕ)
    (x : ((F).obj V).obj ⦋i⦌) (y : ((F).obj V).obj ⦋j⦌) :
    specialize N k V ⦋i+j⦌ (frontBack ((F).obj V) rfl x y) =
      frontBack ((diagram G).obj V) rfl (specialize N k V ⦋i⦌ x) (specialize N k V ⦋j⦌ y) := by
  rw [frontBack_apply, frontBack_apply, map_mul, specialize_simplex, specialize_simplex]

/-- The comparison with the alternating PD nerve preserves products already on cochains. -/
theorem comparison_mul (hc : G.IsICrystalline) (V : Presentation (A ⧸ G.I)) :
    Multiplicative (comparison N k hc V) ((normalizedProduct (F) V).lift.extend q)
      (alternatingProduct ((diagram G).obj V)).lift := by
  intro i j x y
  let K := ((ModuleCat.uliftFunctor.{u+1,u} A).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((presentationCochains N k).asFunctor.obj V)
  obtain ⟨x, rfl⟩ := onto G.I (K.X i) x
  obtain ⟨y, rfl⟩ := onto G.I (K.X j) y
  let P := (normalizedProduct (F) V).lift
  let Q := (alternatingProduct ((diagram G).obj V)).lift
  exact (congrArg ((comparison N k hc V).f (i+j)).hom
    (extendBilinear_one q (P.mul (i := i) (j := j) rfl) x y)).trans
    ((comparison_one N k hc V (i+j) (P.mul rfl x y).down).trans
      ((congrArg ULift.up (specialize_product N k V i j x.down.val y.down.val)).trans
        (congrArg₂ (fun a b => Q.mul (i := i) (j := j) rfl a b)
          (comparison_one N k hc V i x.down).symm (comparison_one N k hc V j y.down).symm)))

end Comparison
end Masullo.PartII.Chapter2.FactorialNerve
