module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Maps
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Derived sections of a tower of diagrams

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `C` be a small category and let `X` be a diagram of modules over `V` on `C`. We write
`diagramSections K` for the derived limit of `X` over `C`, computed by an injective resolution
`K` of `X`, and `largeSections K` for the same object in the next module universe.
The index category `C` stays visible in both.

If `X` is on every object of `C` the inverse limit of a tower of modules over `V/Iⁿ⁺¹` with
surjective transitions, then the derived sections of `X` and of the tower form a Milnor
triangle. Its projections and its transitions are the maps `largeProjection` and `largeStep`
induced by the maps of diagrams, for arbitrary choices of resolutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard products exactProducts

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

section Squares

-- Formal squares for a functor `L`, applied below to the change of module universe.
variable {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B)

private theorem cancel_middle {x y z : A} {o r : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (e : f ≫ g = h) (i : L.obj y ≅ o) (k : L.obj z ⟶ r) :
    (L.map f ≫ i.hom) ≫ i.inv ≫ L.map g ≫ k = L.map h ≫ k := by
  rw [Category.assoc, i.hom_inv_id_assoc, ← L.map_comp_assoc, e]

private theorem move_target {x y y' : A} {o r : B} {f : x ⟶ y} {g : y ⟶ y'} {h : x ⟶ y'}
    (e : f ≫ g = h) {k : L.obj y ⟶ o} {k' : L.obj y' ⟶ r} {m : o ⟶ r}
    (n : L.map g ≫ k' = k ≫ m) : (L.map f ≫ k) ≫ m = L.map h ≫ k' := by
  rw [Category.assoc, ← n, ← L.map_comp_assoc, e]

private theorem move_square {x x' y y' : A} {o o' r r' : B} {f : x ⟶ y} {f' : x' ⟶ y'}
    {g : x ⟶ x'} {h : y ⟶ y'} (e : f ≫ h = g ≫ f') {i : o ⟶ L.obj x} {i' : o' ⟶ L.obj x'}
    {k : L.obj y ⟶ r} {k' : L.obj y' ⟶ r'} {l : o ⟶ o'} {m : r ⟶ r'}
    (n₁ : L.map h ≫ k' = k ≫ m) (n₂ : l ≫ i' = i ≫ L.map g) :
    (i ≫ L.map f ≫ k) ≫ m = l ≫ i' ≫ L.map f' ≫ k' := by
  rw [Category.assoc, Category.assoc, ← n₁, ← L.map_comp_assoc, e, ← Category.assoc l, n₂,
    L.map_comp, Category.assoc, Category.assoc]

private theorem leg_square {x y z : A} {o o' r : B} {a : o ⟶ o'} (c : o ≅ L.obj x)
    (c' : o' ≅ L.obj y) {t : x ⟶ y} (n : a ≫ c'.hom = c.hom ≫ L.map t) (b : y ≅ z)
    {s : x ⟶ z} (h : t ≫ b.hom = s) (i : L.obj z ≅ r) :
    a ≫ (c' ≪≫ L.mapIso b ≪≫ i).hom = c.hom ≫ L.map s ≫ i.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, L.mapIso_hom, reassoc_of% n, ← L.map_comp_assoc, h]

private theorem step_square {x y z w : A} {o o' r r' : B} {a : o ⟶ o'} (c : o ≅ L.obj x)
    (c' : o' ≅ L.obj y) {t : x ⟶ y} (n : a ≫ c'.hom = c.hom ≫ L.map t) (b : x ≅ z) (b' : y ≅ w)
    {g : z ⟶ w} (h : b.hom ≫ g = t ≫ b'.hom) (i : L.obj z ≅ r) (i' : L.obj w ≅ r') :
    a ≫ (c' ≪≫ L.mapIso b' ≪≫ i').hom =
      (c ≪≫ L.mapIso b ≪≫ i).hom ≫ i.inv ≫ L.map g ≫ i'.hom := by
  simp only [Iso.trans_hom, L.mapIso_hom, Category.assoc, i.hom_inv_id_assoc]
  rw [reassoc_of% n, ← L.map_comp_assoc, ← L.map_comp_assoc, h]

end Squares

section Sections

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

/-- The derived limit `RΓ(C, F)` over the whole index category `C` of a diagram `F` of
`R`-modules, computed by an injective resolution of the diagram. -/
@[expose] def diagramSections {F : C ⥤ ModuleCat.{u} R} (K : InjectiveResolution F) :
    DerivedCategory (ModuleCat.{u} R) :=
  Q.obj ((limC).obj K.cochainComplex)

/-- The derived limit `RΓ(C, F)` in the module universe of the small crystalline site. -/
@[expose] def largeSections {F : C ⥤ ModuleCat.{u} R} (K : InjectiveResolution F) :
    DerivedCategory (ModuleCat.{u+1} R) :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj (diagramSections K)

variable {F F' : C ⥤ ModuleCat.{u} R}

/-- The map of derived limits given by a map of resolutions. -/
@[expose] def largeMap {g : F ⟶ F'} {K : InjectiveResolution F} {K' : InjectiveResolution F'}
    (x : InjectiveResolution.Hom K K' g) : largeSections K ⟶ largeSections K' :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (Q.map ((limC).map x.hom'))

/-- A map of resolutions over an isomorphism of diagrams is an isomorphism on derived limits. -/
theorem largeMap_isIso {g : F ⟶ F'} [IsIso g] {K : InjectiveResolution F}
    {K' : InjectiveResolution F'} (x : InjectiveResolution.Hom K K' g) : IsIso (largeMap x) := by
  have := CochainComplex.isKInjective_of_injective K.cochainComplex 0
  have := CochainComplex.isKInjective_of_injective K'.cochainComplex 0
  have hq : QuasiIso (K.ι' ≫ x.hom') := by
    rw [x.ι'_comp_hom']
    infer_instance
  have hx : QuasiIso x.hom' := (quasiIso_iff_comp_left K.ι' x.hom').mp hq
  have := (lim (J := C) (C := ModuleCat.{u} R)).additive_of_preserves_binary_products
  have hl : QuasiIso ((limC).map x.hom') := homotopyEquivalences_le_quasiIso _ _ _
    ((lim (J := C) (C := ModuleCat.{u} R)).homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKInjective.quasiIso_iff x.hom').mp hx))
  have hi : IsIso (Q.map ((limC).map x.hom')) := inferInstance
  exact Functor.map_isIso (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory
    (Q.map ((limC).map x.hom'))

/-- Isomorphic diagrams have isomorphic derived limits, for arbitrary resolutions. The
isomorphism is induced by any extension of the isomorphism to the resolutions. -/
@[expose] def largeIso (e : F ≅ F') (K : InjectiveResolution F) (K' : InjectiveResolution F') :
    largeSections K ≅ largeSections K' :=
  letI := largeMap_isIso (g := e.hom) (K := K) (K' := K')
    ⟨InjectiveResolution.desc e.hom K' K,
      congr($(InjectiveResolution.desc_commutes e.hom K' K).f 0)⟩
  asIso (largeMap (g := e.hom) (K := K) (K' := K')
    ⟨InjectiveResolution.desc e.hom K' K,
      congr($(InjectiveResolution.desc_commutes e.hom K' K).f 0)⟩)

end Sections

section Semilinear

variable {C : Type u} [SmallCategory C] {V W T : Type u} [CommRing V] [CommRing W] [CommRing T]

/-- The map `RΓ(C, X) → RΓ(C, Y)` induced by a map of diagrams which is semilinear
for `q : V → W`, as a map of complexes of `V`-modules. -/
@[expose] def largeProjection (q : V →+* W) {X : C ⥤ ModuleCat.{u} V} {Y : C ⥤ ModuleCat.{u} W}
    (a : X ⟶ Y ⋙ ModuleCat.restrictScalars q) (K : InjectiveResolution X)
    (H : InjectiveResolution Y) : largeSections K ⟶ (res q).obj (largeSections H) :=
  (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.map (sectionMap q a K H) ≫ (liftRestrictIso q).hom.app _

/-- The map `RΓ(C, X) → RΓ(C, Y)` induced by a semilinear map for `s : W → T`, after
restriction to `V` along `q : V → W`. -/
@[expose] def largeTransition (q : V →+* W) (s : W →+* T) {X : C ⥤ ModuleCat.{u} W}
    {Y : C ⥤ ModuleCat.{u} T} (a : X ⟶ Y ⋙ ModuleCat.restrictScalars s)
    (K : InjectiveResolution X) (H : InjectiveResolution Y) :
    (res q).obj (largeSections K) ⟶ (res (s.comp q)).obj (largeSections H) :=
  (liftRestrictIso q).inv.app _ ≫
    (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.map (restrictStep q s (sectionMap s a K H)) ≫ (liftRestrictIso (s.comp q)).hom.app _

/-- The projections compose with the transitions. -/
theorem largeProjection_transition (q : V →+* W) (s : W →+* T) {X : C ⥤ ModuleCat.{u} V}
    {Y : C ⥤ ModuleCat.{u} W} {Z : C ⥤ ModuleCat.{u} T}
    (a : X ⟶ Y ⋙ ModuleCat.restrictScalars q) (b : Y ⟶ Z ⋙ ModuleCat.restrictScalars s)
    (J : InjectiveResolution X) (K : InjectiveResolution Y) (H : InjectiveResolution Z) :
    largeProjection q a J K ≫ largeTransition q s b K H =
      largeProjection (s.comp q) (a ≫ Functor.whiskerRight b (ModuleCat.restrictScalars q)) J H := by
  have h := sectionMap_comp q s a b J K H
  exact cancel_middle (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory h
    ((liftRestrictIso q).app (diagramSections K)) _

/-- Naturality of the projections in the target diagram. -/
theorem largeProjection_natural (q : V →+* W) {X : C ⥤ ModuleCat.{u} V}
    {Y Y' : C ⥤ ModuleCat.{u} W} (a : X ⟶ Y ⋙ ModuleCat.restrictScalars q) {g : Y ⟶ Y'}
    (J : InjectiveResolution X) {K : InjectiveResolution Y} {K' : InjectiveResolution Y'}
    (y : InjectiveResolution.Hom K K' g) :
    largeProjection q a J K ≫ (res q).map (largeMap y) =
      largeProjection q (a ≫ Functor.whiskerRight g (ModuleCat.restrictScalars q)) J K' := by
  exact move_target (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
    (sectionMap_post q a g J y)
    ((liftRestrictIso q).hom.naturality (Q.map ((limC).map y.hom')))

/-- Naturality of the transitions. A commutative square of diagrams gives a commutative square
of derived sections over the smallest ring `V`. -/
theorem largeTransition_natural (q : V →+* W) (s : W →+* T) {X X' : C ⥤ ModuleCat.{u} W}
    {Y Y' : C ⥤ ModuleCat.{u} T} (a : X ⟶ Y ⋙ ModuleCat.restrictScalars s)
    (a' : X' ⟶ Y' ⋙ ModuleCat.restrictScalars s) {g : X ⟶ X'} {h : Y ⟶ Y'}
    (w : a ≫ Functor.whiskerRight h (ModuleCat.restrictScalars s) = g ≫ a')
    {K : InjectiveResolution X} {K' : InjectiveResolution X'} {H : InjectiveResolution Y}
    {H' : InjectiveResolution Y'} (x : InjectiveResolution.Hom K K' g)
    (y : InjectiveResolution.Hom H H' h) :
    largeTransition q s a K H ≫ (res (s.comp q)).map (largeMap y) =
      (res q).map (largeMap x) ≫ largeTransition q s a' K' H' := by
  have e : sectionMap s a K H ≫ (res s).map (Q.map ((limC).map y.hom')) =
      Q.map ((limC).map x.hom') ≫ sectionMap s a' K' H' := by
    rw [sectionMap_post, sectionMap_pre, w]
  have r := restrictStep_comm q s _ _ _ _ e
  exact move_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory r
    ((liftRestrictIso (s.comp q)).hom.naturality (Q.map ((limC).map y.hom')))
    ((liftRestrictIso q).inv.naturality (Q.map ((limC).map x.hom')))

end Semilinear

section Milnor

variable {C : Type u} [SmallCategory C] {V : Type u} [CommRing V] (I : Ideal V)

local notation:max "red" n:arg => Ideal.Quotient.mk (I ^ (n+1))
local notation:max "stp" n:arg => Ideal.Quotient.factorPow I (Nat.le_succ (n+1))

/-- The canonical comparison of a complex of `V`-modules in the two module universes. -/
private def liftComplex (P : CochainComplex (C ⥤ ModuleCat.{u} V) ℤ) :
    Q.obj (((lim (J := C) (C := ModuleCat.{u} V) ⋙ ModuleCat.uliftFunctor.{u+1,u} V).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) ≅ (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.obj (Q.obj ((limC).obj P)) :=
  ((ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategoryFactors.app ((limC).obj P)).symm

private theorem liftComplex_natural {P P' : CochainComplex (C ⥤ ModuleCat.{u} V) ℤ} (g : P ⟶ P') :
    Q.map (((lim (J := C) (C := ModuleCat.{u} V) ⋙ ModuleCat.uliftFunctor.{u+1,u} V).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) ≫ (liftComplex P').hom =
        (liftComplex P).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.map (Q.map ((limC).map g)) :=
  (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategoryFactors.inv.naturality ((limC).map g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Let `X` be a diagram of `V`-modules with maps
to diagrams `Yₙ` of modules over `V/Iⁿ⁺¹`, such that every value of `X` is the
inverse limit of the values of `Yₙ` and all transitions are surjective. Then the derived limits
over the full index category form a Milnor triangle, with the projections and transitions
induced by the given maps of diagrams. The resolutions are arbitrary and unrelated. -/
theorem diagram_milnor {X : C ⥤ ModuleCat.{u} V} {Y : ∀ n : ℕ, C ⥤ ModuleCat.{u} (V ⧸ I ^ (n+1))}
    (a : ∀ n, X ⟶ Y n ⋙ ModuleCat.restrictScalars (red n))
    (r : ∀ n, Y (n+1) ⟶ Y n ⋙ ModuleCat.restrictScalars (stp n))
    (hr : ∀ n i (x : X.obj i), (r n).app i ((a (n+1)).app i x) = (a n).app i x)
    (onto : ∀ n i, Function.Surjective ((r n).app i))
    (separated : ∀ i (x : X.obj i), (∀ n, (a n).app i x = 0) → x = 0)
    (glue : ∀ i (y : ∀ n, (Y n).obj i), (∀ n, (r n).app i (y (n+1)) = y n) →
      ∃ x : X.obj i, ∀ n, (a n).app i x = y n)
    (K : InjectiveResolution X) (H : ∀ n, InjectiveResolution (Y n)) :
    ∃ δ, Triangle.mk (Pi.lift fun n => largeProjection (red n) (a n) K (H n))
      (milnorMap (fun n => (res (red n)).obj (largeSections (H n)))
        (fun n => largeTransition (red (n+1)) (stp n) (r n) (H (n+1)) (H n))) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u+1} V)) := by
  let := CoefficientReduction.diagram_injectives C V
  let Y' : ℕ → C ⥤ ModuleCat.{u} V := fun n => Y n ⋙ ModuleCat.restrictScalars (red n)
  let s : ∀ n, Y' (n+1) ⟶ Y' n := fun n => Functor.whiskerRight (r n) (ModuleCat.restrictScalars (red (n+1)))
  obtain ⟨w, hw⟩ := tower_shortExact (X := X) (Y := Y') s a
    (fun n => NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => hr n i x)))
    onto separated glue
  let J : ∀ n, InjectiveResolution (Y' n) := fun n => InjectiveResolution.of _
  let α : ∀ n, InjectiveResolution.Hom K (J n) (a n) := fun n =>
    ⟨InjectiveResolution.desc (a n) (J n) K,
      congr($(InjectiveResolution.desc_commutes (a n) (J n) K).f 0)⟩
  let σ : ∀ n, InjectiveResolution.Hom (J (n+1)) (J n) (s n) := fun n =>
    ⟨InjectiveResolution.desc (s n) (J n) (J (n+1)),
      congr($(InjectiveResolution.desc_commutes (s n) (J n) (J (n+1))).f 0)⟩
  have := CochainComplex.isKInjective_of_injective K.cochainComplex 0
  have (n : ℕ) := CochainComplex.isKInjective_of_injective (J n).cochainComplex 0
  have : PreservesLimitsOfSize.{0,0} (ModuleCat.uliftFunctor.{u+1,u} V) :=
    preservesLimitsOfSize_shrink.{0,u,0,u} _
  have : HasProductsOfShape ℕ (ModuleCat.{u+1} V) := ModuleCat.hasLimitsOfShape
  have := (lim (J := C) (C := ModuleCat.{u} V)).additive_of_preserves_binary_products
  let Fn : (C ⥤ ModuleCat.{u} V) ⥤ ModuleCat.{u+1} V := lim (J := C) (C := ModuleCat.{u} V) ⋙ ModuleCat.uliftFunctor.{u+1,u} V
  have : Fn.Additive := inferInstanceAs
    (lim (J := C) (C := ModuleCat.{u} V) ⋙ ModuleCat.uliftFunctor.{u+1,u} V).Additive
  have : PreservesLimitsOfShape (Discrete ℕ) Fn := comp_preservesLimitsOfShape _ _
  have hm := resolved_milnor Fn s a w hw K.ι' (fun n => (J n).ι') (fun n => (α n).hom')
    (fun n => (σ n).hom') (fun n => (α n).ι'_comp_hom') (fun n => (σ n).ι'_comp_hom')
  let e : ∀ n, Q.obj ((Fn.mapHomologicalComplex (ComplexShape.up ℤ)).obj (J n).cochainComplex) ≅
      (res (red n)).obj (largeSections (H n)) := fun n =>
    liftComplex (J n).cochainComplex ≪≫ (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.mapIso (sectionBaseIso (red n) (J n) (H n)) ≪≫
      (liftRestrictIso (red n)).app _
  refine milnor_transport _ _ _ _ (liftComplex K.cochainComplex) e (fun n => ?_) (fun n => ?_) hm
  · have h := sectionBase_natural (red n) (J n) (H n) (a n) K (α n).hom' (α n).ι'_comp_hom'
    exact leg_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
      (liftComplex K.cochainComplex) (liftComplex (J n).cochainComplex)
      (liftComplex_natural (α n).hom') (sectionBaseIso (red n) (J n) (H n)) h
      ((liftRestrictIso (red n)).app _)
  · have h := sectionBase_step (red (n+1)) (stp n) (r n) (J (n+1)) (J n) (H (n+1)) (H n) (σ n)
    exact step_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
      (liftComplex (J (n+1)).cochainComplex) (liftComplex (J n).cochainComplex)
      (liftComplex_natural (σ n).hom') (sectionBaseIso (red (n+1)) (J (n+1)) (H (n+1)))
      (sectionBaseIso (red n) (J n) (H n)) h ((liftRestrictIso (red (n+1))).app _)
      ((liftRestrictIso (red n)).app _)

end Milnor

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
