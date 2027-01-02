module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
public import StacksFrontier.Homology.DerivedCategory.MapDerivedCategorySquare
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact

import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams_Imports

/-!
# Diagrams for primewise evaluation

The cosimplicial replacement, the markings on its chart diagram, and
the inclusion of tests along an étale map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v

section Replacement

variable {R : Type u} [CommRing R] {I : Type (u + 1)} [Category.{v} I]
  (D : I ⥤ CommAlgCat.{u} R)

/-- The cosimplicial replacement of a diagram of algebras. At a string of
arrows take the value at its last vertex. A simplex operator acts by the
map from the last selected vertex to the last vertex of the string. -/
@[expose] def replacement :
    CosimplicialObject (CommAlgCat.{max (u+1) v} R) where
  obj a := CommAlgCat.of R
    (∀ s : Fin (a.len + 1) ⥤ I, D.obj (s.obj (Fin.last a.len)))
  map {a b} θ := CommAlgCat.ofHom
    { toFun := fun x s => (D.map (s.map (homOfLE
        (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))).hom (x (θ.toOrderHom.toFunctor ⋙ s))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    change (D.map (s.map (𝟙 (Fin.last a.len)))).hom (x s) = x s
    rw [s.map_id, D.map_id]
    rfl
  map_comp {a b c} θ η := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    let i := θ.toOrderHom (Fin.last a.len)
    let h := homOfLE (Fin.le_last (η.toOrderHom (Fin.last b.len)))
    let g := η.toOrderHom.toFunctor.map (homOfLE (Fin.le_last i))
    let y := x ((θ ≫ η).toOrderHom.toFunctor ⋙ s)
    change (D.map (s.map (g ≫ h))).hom y =
      (D.map (s.map h)).hom ((D.map (s.map g)).hom y)
    rw [s.map_comp, D.map_comp]
    rfl

/-- Evaluation of every cochain on strings coming from the test functor.
It preserves the whole cosimplicial commutative algebra. -/
@[expose] def evaluateStrings {T : Type (u + 1)} [SmallCategory T]
    {L : Type (u + 1)} [Category.{u} L] (E : T ⥤ CommAlgCat.{u} R) (v : L ⥤ T) :
    replacement E ⟶ replacement (v ⋙ E) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ v)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := by
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Underlying complex of a cosimplicial commutative algebra, using the
alternating coface complex in nonnegative cohomological degrees. -/
@[expose] def total (R : Type u) [CommRing R] :
    CosimplicialObject (CommAlgCat.{u+1} R) ⥤ DerivedCategory (ModuleCat.{u+1} R) :=
  (Functor.whiskeringRight _ _ _).obj (forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
    forget₂ _ (ModuleCat.{u+1} R)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

end Replacement

section Marked

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "Δ" => SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "T" => PrismTest (J.structureMap f) J.normalization p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The evaluation functor of
(II.3.7.1.7)–(II.3.7.1.8), with the underlying rings identified with the
joint completions of the original Adams algebras. The polynomial maps
specify both the marking and all substitutions on the unraised variables.
The point is checked at every finite stage of the formal scheme. -/
structure MarkedCharts where
  test : ℭ × Δ ⥤ T
  space (i : ℭ × Δ) : (test.obj i).space ≅ (Scheme.AffineEtale.Spec X).obj i.1.U
  space_map {i j : ℭ × Δ} (g : i ⟶ j) :
    (PrismTest.Hom.space (test.map g)) ≫ (space i).hom =
      (space j).hom ≫ (Scheme.AffineEtale.Spec X).map g.1.base
  ring (i : ℭ × Δ) : AdicCompletion H(i) F(i) ≃+* (test.obj i).ring
  poly (i : ℭ × Δ) : P(i) →+* (test.obj i).ring
  poly_eq (i : ℭ × Δ) (x : P(i)) :
    poly i x = ring i (algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap P(i) F(i) x))
  base (i : ℭ × Δ) (a : A) :
    poly i (algebraMap A P(i) a) = algebraMap B (test.obj i).ring
      (toCompletedBase J.prism p (algebraMap A (AdicCompletion G.I A) a))
  substitution {i j : ℭ × Δ} (g : i ⟶ j) (x : P(i)) :
    (PrismTest.Hom.ring (test.map g)).hom (poly i x) =
      poly j (MvPolynomial.rename (Masullo.PartII.Chapter2.Chart.substitute g.1 g.2) x)
  mark (i : ℭ × Δ) :
    i.1.U.left.unop →+* (test.obj i).ring ⧸ cartierIdeal J.prism p (test.obj i).ring
  point (i : ℭ × Δ) (n : ℕ) :
    (test.obj i).point n ≫ (space i).hom.left =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.factor
        (show cartierIdeal J.prism p (test.obj i).ring ≤ residueIdeal p (test.obj i).ring n
          from le_sup_left)).comp (mark i)))
  residue (i : ℭ × Δ) (x : P(i)) :
    mark i (i.1.evaluation i.2.len x) =
      Ideal.Quotient.mk _ (poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x))
  frobenius (i : ℭ × Δ) (x : P(i)) :
    poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x) =
      (poly i x) ^ p.val + p.val * (test.obj i).delta.delta (poly i x)

end Marked

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (p : Nat.Primes) (J : JointCompletion N)

local notation "tests(" g ")" => PrismTest (JointCompletion.structureMap J g) J.normalization p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A prism over the Adams
pullback of Y is a prism over that of X by composing the étale label
with π. The ring, p-derivation and all finite stages remain unchanged. -/
@[expose] def includeTests : tests(π ≫ f) ⥤ tests(f) where
  obj S :=
    { space := MorphismProperty.Over.mk ⊤ (S.space.hom ≫ π)
        (by have : Etale S.space.hom := S.space.prop
            infer_instance)
      ring := S.ring
      delta := S.delta
      prism := S.prism
      bounded := S.bounded
      ideal_eq := S.ideal_eq
      base_delta := S.base_delta
      point := S.point
      point_compatible := S.point_compatible
      «over» := fun n => by
        change S.point n ≫ (S.space.hom ≫ π) ≫ J.structureMap f = _
        simpa only [JointCompletion.structureMap, Category.assoc] using S.over n }
  map g :=
    { space := MorphismProperty.Over.homMk g.space.left (by
        change g.space.left ≫ _ ≫ π = _ ≫ π
        rw [← Category.assoc]
        exact congrArg (· ≫ π) g.space.w)
      ring := g.ring
      delta := g.delta
      point := g.point }
  map_id _ := PrismTest.Hom.ext rfl rfl
  map_comp _ _ := PrismTest.Hom.ext rfl rfl

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Restriction of prismatic
cochains along an étale map on the original base. -/
@[expose] def restrictTests :
    replacement (PrismTest.rings (J.structureMap f) J.normalization p) ⟶
      replacement (PrismTest.rings (J.structureMap (π ≫ f)) J.normalization p) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ includeTests π f N p J)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

end Tests

section

open SSet
open scoped Simplicial

variable {R : Type u} [CommRing R] {T : Type (u+1)} [SmallCategory T]
  {L : Type (u+1)} [Category.{u} L] (E : T ⥤ CommAlgCat.{u} R) {v w : L ⥤ T}

-- At each vertex choose a functor identified with w. Transport the arrows
-- of the w-string along these identifications, independently at both ends.
private def kp352_string {n : ℕ} (s : Fin (n+1) ⥤ L)
    (c : Fin (n+1) → Σ F : L ⥤ T, F ≅ w) : Fin (n+1) ⥤ T where
  obj i := (c i).1.obj (s.obj i)
  map {i j} h := (c i).2.hom.app _ ≫ w.map (s.map h) ≫ (c j).2.inv.app _
  map_id i := by
    rw [s.map_id, w.map_id, Category.id_comp, Iso.hom_inv_id_app]
  map_comp {i j k} g h := by
    rw [s.map_comp, w.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app_assoc]

private theorem kp352_const {n : ℕ} (s : Fin (n+1) ⥤ L) (ρ : v ≅ w) :
    kp352_string s (w := w) (fun _ => ⟨v, ρ⟩) = s ⋙ v := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j h
  change ρ.hom.app (s.obj i) ≫ w.map (s.map h) ≫ ρ.inv.app (s.obj j) =
    𝟙 _ ≫ v.map (s.map h) ≫ 𝟙 _
  rw [← ρ.hom.naturality_assoc, Iso.hom_inv_id_app, Category.id_comp]

private def kp352_slide (a : SimplexCategory)
    (c : Fin (a.len+1) → Σ F : L ⥤ T, F ≅ w) :
    (replacement E).obj a ⟶ (replacement (w ⋙ E)).obj a :=
  CommAlgCat.ofHom
    { toFun := fun x s => (E.map ((c (Fin.last a.len)).2.hom.app
        (s.obj (Fin.last a.len)))).hom (x (kp352_string s c))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }

private theorem kp352_slide_const (a : SimplexCategory) (ρ : v ≅ w)
    (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L) :
    (kp352_slide E a (w := w) (fun _ => ⟨v, ρ⟩)).hom x s =
      (E.map (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v)) := by
  have hx : ∀ t t' : Fin (a.len+1) ⥤ T, t = t' → HEq (x t) (x t') := by
    rintro t _ rfl
    rfl
  exact congrArg (E.map (ρ.hom.app (s.obj (Fin.last a.len)))).hom
    (eq_of_heq (hx _ _ (kp352_const s ρ)))

private theorem kp352_slide_natural {a b : SimplexCategory} (θ : a ⟶ b)
    (c : Fin (b.len+1) → Σ F : L ⥤ T, F ≅ w) :
    (replacement E).map θ ≫ kp352_slide E b c =
      kp352_slide E a (fun i => c (θ.toOrderHom i)) ≫ (replacement (w ⋙ E)).map θ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
  let i := θ.toOrderHom (Fin.last a.len)
  let j := Fin.last b.len
  let h : i ⟶ j := homOfLE (Fin.le_last i)
  let t := kp352_string s c
  let y := x (θ.toOrderHom.toFunctor ⋙ t)
  have he : t.map h ≫ (c j).2.hom.app (s.obj j) =
      (c i).2.hom.app (s.obj i) ≫ w.map (s.map h) := by
    simp only [t, kp352_string, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hm := (E.map_comp (t.map h) ((c j).2.hom.app (s.obj j))).symm.trans
    ((congrArg E.map he).trans (E.map_comp ((c i).2.hom.app (s.obj i)) (w.map (s.map h))))
  exact congrArg (fun f : E.obj (t.obj i) ⟶ E.obj (w.obj (s.obj j)) => f.hom y) hm

/-- A cosimplicial homotopy through algebra maps becomes equality of totalizations. -/
theorem total_eq_of_algebra_homotopy {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
    (f g : C ⟶ D) (h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) →
      (C.obj a ⟶ D.obj a))
    (hn : ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
      C.map θ ≫ h b z = h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ D.map θ)
    (hf : ∀ a, h a (stdSimplex.const 1 0 (op a)) = f.app a)
    (hg : ∀ a, h a (stdSimplex.const 1 1 (op a)) = g.app a) :
    (total R).map f = (total R).map g := by
  let U := forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
    forget₂ _ (ModuleCat.{u+1} R)
  refine DerivedCategory.Q_map_eq_of_homotopy _ (Homotopy.extend
    (AlgebraicTopology.homotopic_alternatingCofaceMapComplex_map
      (a := Functor.whiskerRight f U) (b := Functor.whiskerRight g U) ?_).some
      ComplexShape.embeddingUpNat)
  refine Relation.EqvGen.rel _ _ ⟨fun a z => U.map (h a z), ?_, fun a => congrArg U.map (hf a),
    fun a => congrArg U.map (hg a)⟩
  intro a b θ z
  exact (U.map_comp _ _).symm.trans ((congrArg U.map (hn θ z)).trans (U.map_comp _ _))

end

section RestrictComparison
open SSet
open scoped Simplicial

/-- Isomorphic functors induce homotopic pullbacks on the cosimplicial
replacement. Here the map on the last coefficient of a string is written
out to account for the change of functor. -/
theorem evaluateStrings_homotopy {R : Type u} [CommRing R]
    {T : Type (u+1)} [SmallCategory T] {L : Type (u+1)} [Category.{u} L]
    (E : T ⥤ CommAlgCat.{u} R) (v w : L ⥤ T) (ρ : v ≅ w)
    (g : replacement E ⟶ replacement (w ⋙ E))
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L),
      (g.app a).hom x s = (E.map (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v))) :
    ∃ h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) →
        ((replacement E).obj a ⟶ (replacement (w ⋙ E)).obj a),
      (∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
        (replacement E).map θ ≫ h b z =
          h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ (replacement (w ⋙ E)).map θ) ∧
      (∀ a, h a (stdSimplex.const 1 0 (op a)) = g.app a) ∧
      (∀ a, h a (stdSimplex.const 1 1 (op a)) = (evaluateStrings E w).app a) := by
  let c : Fin 2 → Σ F : L ⥤ T, F ≅ w :=
    fun i => if i = 0 then ⟨v, ρ⟩ else ⟨w, Iso.refl w⟩
  refine ⟨(fun a z => kp352_slide E a
    (fun i => c ((SSet.stdSimplex.objEquiv z).toOrderHom i))), ?_, ?_, ?_⟩
  · intro a b θ z
    exact kp352_slide_natural E θ (fun i => c ((SSet.stdSimplex.objEquiv z).toOrderHom i))
  · intro a
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s =>
      (kp352_slide_const E a ρ x s).trans (hg a x s).symm)
  · intro a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s =>
      (kp352_slide_const E a (Iso.refl w) x s).trans ?_)
    rw [Iso.refl_hom, NatTrans.id_app, E.map_id]
    rfl

/-- The two evaluations at isomorphic functors agree on the underlying
derived totalizations. -/
theorem evaluateStrings_iso {R : Type u} [CommRing R]
    {T : Type (u+1)} [SmallCategory T] {L : Type (u+1)} [Category.{u} L]
    (E : T ⥤ CommAlgCat.{u} R) (v w : L ⥤ T) (ρ : v ≅ w)
    (g : replacement E ⟶ replacement (w ⋙ E))
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L),
      (g.app a).hom x s = (E.map (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v))) :
    (total R).map g = (total R).map (evaluateStrings E w) := by
  obtain ⟨h, hn, hf, hg'⟩ := evaluateStrings_homotopy E v w ρ g hg
  exact total_eq_of_algebra_homotopy _ _ h hn hf hg'

end RestrictComparison

end Masullo.ADIV.PrimewiseComparisonUncompleted
