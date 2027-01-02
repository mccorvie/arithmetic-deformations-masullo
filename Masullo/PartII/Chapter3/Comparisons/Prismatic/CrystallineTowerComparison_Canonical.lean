module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Towers
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# The canonical map from an evaluated resolution

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `R` be an injective resolution of `M` in an abelian category `A`. Let `E : A ⥤ K` be an additive
functor such that `E R` still resolves `E M`. In the application `E` evaluates a sheaf on a diagram
of affine thickenings. Let `J` be an injective resolution of an object `N` of another category `H`,
let `U : H ⥤ K` be exact and preserve injectives, and let `e : E M ⟶ U N`.

Then `e` extends to a map `E R ⟶ U J`, unique up to homotopy. For functors `X`, `L`, `G` with
transformations `a : X ⟶ E ⋙ L` and `c : U ⋙ L ⟶ G` we get one map `canonicalMap` from `X R` to
`G J` in the derived category. It is computed by every extension of `e`, and it is compatible with
changes of `R` and of `J`. For towers it is compatible with passage to a level.

Scope: general homological algebra. The condition on `E R` is an explicit hypothesis here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "sg" F:arg =>
  HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation:max "tr" a:arg => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)

section Single

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* C]
  [Abelian C]

private theorem single_comp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] (M : A) :
    (sg (F ⋙ G)).inv.app M = (sg G).inv.app (F.obj M) ≫ (mc G).map ((sg F).inv.app M) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, G.map_comp, Category.assoc,
    ← G.map_comp_assoc _ (HomologicalComplex.singleObjXSelf _ _ (F.obj M)).hom, Iso.inv_hom_id,
    G.map_id, Category.id_comp]
  rfl

private theorem invert {D : Type*} [Category* D] {x y z : D} {s : x ≅ z} {t : y ≅ z} {g : x ⟶ y}
    {g' : y ⟶ x} (h : g ≫ g' = 𝟙 _) (e : s.inv = t.inv ≫ g') : s.hom = g ≫ t.hom := by
  rw [← cancel_mono s.inv, s.hom_inv_id, e, Category.assoc, t.hom_inv_id_assoc, h]

private theorem single_comp_hom (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] (M : A) :
    (sg (F ⋙ G)).hom.app M = (mc G).map ((sg F).hom.app M) ≫ (sg G).hom.app (F.obj M) :=
  invert (s := (sg (F ⋙ G)).app M) (t := (sg G).app (F.obj M))
    (((mc G).map_comp _ _).symm.trans ((congrArg (fun t => (mc G).map t)
      ((sg F).hom_inv_id_app M)).trans ((mc G).map_id _))) (single_comp F G M)

end Single

section Canonical

variable {A K H W : Type*} [Category* A] [Abelian A] [Category* K] [Abelian K] [Category* H]
  [Abelian H] [Category* W] [Abelian W] (E : A ⥤ K) [E.Additive] (U : H ⥤ K) [U.Additive]
  {M : A} {N N' : H}

/-- The augmentation of `U J` as a map from the value of `E` on `M`. -/
@[expose] def evaluatedUnit (e : E.obj M ⟶ U.obj N) (J : InjectiveResolution N) :
    (mc E).obj ((CochainComplex.singleFunctor A 0).obj M) ⟶ (mc U).obj J.cochainComplex :=
  (sg E).hom.app M ≫ (HomologicalComplex.single K (ComplexShape.up ℤ) 0).map e ≫
    (sg U).inv.app N ≫ (mc U).map J.ι'

variable {E U} in
private theorem evaluatedUnit_target (e : E.obj M ⟶ U.obj N) (g : N ⟶ N')
    {J : InjectiveResolution N} {J' : InjectiveResolution N'} (x : InjectiveResolution.Hom J J' g) :
    evaluatedUnit E U e J ≫ (mc U).map x.hom' = evaluatedUnit E U (e ≫ U.map g) J' := by
  have h := congrArg (fun t => (mc U).map t) x.ι'_comp_hom'
  have n := (sg U).inv.naturality g
  unfold evaluatedUnit
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← (mc U).map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (h.trans ((mc U).map_comp _ _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (mc U).map J'.ι') n.symm).trans (Category.assoc _ _ _))

variable {E U}
  (R R' : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M))
  (e : E.obj M ⟶ U.obj N) (J : InjectiveResolution N) (J' : InjectiveResolution N')

/-- An extension of `e` to the two resolutions, up to homotopy. -/
@[expose] def Extends (y : (mc E).obj R.cocomplex ⟶ (mc U).obj J.cochainComplex) : Prop :=
  Nonempty (Homotopy ((mc E).map R.ι ≫ y) (evaluatedUnit E U e J))

section Extension

variable [U.PreservesInjectiveObjects]

variable (U) in
private theorem image_kInjective : CochainComplex.IsKInjective ((mc U).obj J.cochainComplex) := by
  have (q : ℤ) : Injective (((mc U).obj J.cochainComplex).X q) :=
    U.injective_obj (J.cochainComplex.X q)
  have : CochainComplex.IsStrictlyGE ((mc U).obj J.cochainComplex) 0 := inferInstance
  exact CochainComplex.isKInjective_of_injective _ 0

/-- If `E R` resolves `E M` then `e` extends to the resolutions. -/
theorem extends_exists (hR : QuasiIso ((mc E).map R.ι)) : ∃ y, Extends R e J y :=
  have := image_kInjective U J
  (CochainComplex.IsKInjective.exists_factorization_of_quasiIso ((mc E).map R.ι)
    (evaluatedUnit E U e J)).1

variable {R e J} in
/-- Two extensions are homotopic. -/
theorem extends_unique (hR : QuasiIso ((mc E).map R.ι))
    {y y' : (mc E).obj R.cocomplex ⟶ (mc U).obj J.cochainComplex} (h : Extends R e J y)
    (h' : Extends R e J y') : Nonempty (Homotopy y y') :=
  have := image_kInjective U J
  CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso ((mc E).map R.ι)
    (h.some.trans h'.some.symm)

end Extension

variable [HasDerivedCategory W] {X L' : A ⥤ W} {L : K ⥤ W} {G : H ⥤ W} [X.Additive] [L.Additive]
  [G.Additive] (a : X ⟶ E ⋙ L) (c : U ⋙ L ⟶ G)

/-- The strict map of complexes given by an extension `y` of `e`. -/
@[expose] def strictMap (y : (mc E).obj R.cocomplex ⟶ (mc U).obj J.cochainComplex) :
    (mc X).obj R.cocomplex ⟶ (mc G).obj J.cochainComplex :=
  (tr a).app R.cocomplex ≫ (mc L).map y ≫ (tr c).app J.cochainComplex

variable [U.PreservesInjectiveObjects]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map in the derived category from `X R`
to `G J`, given by the evaluated resolution `E R` and the map `e` of objects. -/
@[expose] def canonicalMap (hR : QuasiIso ((mc E).map R.ι)) :
    Q.obj ((mc X).obj R.cocomplex) ⟶ resolved G J :=
  Q.map (strictMap R J a c (extends_exists R e J hR).choose)

/-- Every extension of `e` computes the canonical map. -/
theorem canonicalMap_eq (hR : QuasiIso ((mc E).map R.ι))
    (y : (mc E).obj R.cocomplex ⟶ (mc U).obj J.cochainComplex) (h : Extends R e J y) :
    canonicalMap R e J a c hR = Q.map (strictMap R J a c y) := by
  obtain ⟨t⟩ := extends_unique hR (extends_exists R e J hR).choose_spec h
  exact Q_map_eq_of_homotopy _ (((L.mapHomotopy t).compRight _).compLeft _)

/-- The canonical map is compatible with a change of the resolution `R`. -/
theorem canonicalMap_source (hR : QuasiIso ((mc E).map R.ι)) (hR' : QuasiIso ((mc E).map R'.ι))
    (x : R.cocomplex ⟶ R'.cocomplex) (hx : Nonempty (Homotopy (R.ι ≫ x) R'.ι)) :
    Q.map ((mc X).map x) ≫ canonicalMap R' e J a c hR' = canonicalMap R e J a c hR := by
  obtain ⟨y, ⟨hy⟩⟩ := extends_exists R' e J hR'
  have h : Extends R e J ((mc E).map x ≫ y) :=
    ⟨(Homotopy.ofEq ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ y) ((mc E).map_comp _ _).symm))).trans
        (((E.mapHomotopy hx.some).compRight y).trans hy)⟩
  rw [canonicalMap_eq R' e J a c hR' y ⟨hy⟩, canonicalMap_eq R e J a c hR _ h]
  refine (Q.map_comp _ _).symm.trans (congrArg (fun t => Q.map t) ?_)
  have n := (tr a).naturality x
  unfold strictMap
  rw [(mc L).map_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans (Category.assoc _ _ _))

/-- The canonical map is compatible with maps `g : N ⟶ N'` and with a change of the
resolution `J`. -/
theorem canonicalMap_target (g : N ⟶ N') (hR : QuasiIso ((mc E).map R.ι)) :
    canonicalMap R e J a c hR ≫ resolvedMap G g J J' =
      canonicalMap R (e ≫ U.map g) J' a c hR := by
  obtain ⟨y, ⟨hy⟩⟩ := extends_exists R e J hR
  let x := extension g J J'
  have h : Extends R (e ≫ U.map g) J' (y ≫ (mc U).map x.hom') :=
    ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((hy.compRight _).trans
      (Homotopy.ofEq (evaluatedUnit_target e g x)))⟩
  rw [canonicalMap_eq R e J a c hR y ⟨hy⟩, canonicalMap_eq R _ J' a c hR _ h]
  refine (Q.map_comp _ _).symm.trans (congrArg (fun t => Q.map t) ?_)
  have n := (tr c).naturality x.hom'
  unfold strictMap
  rw [(mc L).map_comp, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) n.symm)

end Canonical

section Levels

variable {I : Type*} [Category* I] {A K H W : Type*} [Category* A] [Abelian A] [Category* K]
  [Abelian K] [Category* H] [Abelian H] [Category* W] [Abelian W] [HasDerivedCategory W]
  [HasDerivedCategory (I ⥤ W)] {E : A ⥤ I ⥤ K} [E.Additive] {U : H ⥤ K} [U.Additive]
  [U.PreservesInjectiveObjects] [∀ i : I, ((evaluation I H).obj i).PreservesInjectiveObjects]

local notation:max "lw" F:arg => Functor.obj (Functor.whiskeringRight I _ _) F
local notation:max "ev" i:arg => Functor.obj (evaluation I _) i

variable {M : A} {N : I ⥤ H}

private theorem paste_unit {D : Type*} [Category* D] {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ : D}
    {l : x₀ ⟶ x₄} {a : x₀ ⟶ x₁} {m : x₁ ⟶ x₂} {b : x₂ ⟶ x₃} {m' : x₃ ⟶ x₄} {k : x₄ ⟶ x₅}
    {s : x₀ ⟶ y₁} {t : x₁ ⟶ y₁} {n : y₁ ⟶ y₂} {t' : x₂ ⟶ y₂} {r : y₂ ⟶ x₂} {v : y₂ ⟶ y₃}
    {w : y₃ ⟶ x₃} {z : y₃ ⟶ x₅} (h : l = a ≫ m ≫ b ≫ m') (h₁ : s = a ≫ t)
    (h₂ : m ≫ t' = t ≫ n) (h₃ : t' ≫ r = 𝟙 _) (h₄ : r ≫ b = v ≫ w) (h₅ : z = w ≫ m' ≫ k) :
    l ≫ k = s ≫ n ≫ v ≫ z := by
  subst h h₁ h₅
  have e : b = t' ≫ v ≫ w := by rw [← h₄, reassoc_of% h₃]
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% h₂]

omit [U.PreservesInjectiveObjects] in
private theorem evaluatedUnit_level (e : E.obj M ⟶ ((Functor.whiskeringRight I H K).obj U).obj N)
    (J : InjectiveResolution N) (i : I) :
    (mc (ev i)).map (evaluatedUnit E (lw U) e J) ≫ (mc U).map (imageComplexIso (ev i) J).hom =
      evaluatedUnit (E ⋙ ev i) U (N := N.obj i) (e.app i) (levelResolution i J) := by
  have h₁ : (sg (E ⋙ ev i)).hom.app M = (mc (ev i)).map ((sg E).hom.app M) ≫
      (sg (ev i : (I ⥤ K) ⥤ K)).hom.app (E.obj M) := single_comp_hom E (ev i) M
  have h₂ : (sg (ev i : (I ⥤ K) ⥤ K)).inv.app ((lw U).obj N) ≫
      (mc (ev i)).map ((sg (lw U)).inv.app N) = (sg U).inv.app (N.obj i) ≫
        (mc U).map ((sg (ev i : (I ⥤ H) ⥤ H)).inv.app N) :=
    (single_comp (lw U) (ev i) N).symm.trans (single_comp (ev i) U N)
  have h₃ := (sg (ev i : (I ⥤ K) ⥤ K)).hom.naturality e
  have h₅ := (congrArg (fun t => (mc U).map t) (imageResolution_augmentation (ev i) J)).trans
    (((mc U).map_comp _ _).trans (congrArg (_ ≫ ·) ((mc U).map_comp _ _)))
  have h₆ := ((mc (ev i)).map_comp ((sg E).hom.app M) _).trans (congrArg (_ ≫ ·)
    (((mc (ev i)).map_comp ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map e) _).trans
      (congrArg (_ ≫ ·) ((mc (ev i)).map_comp ((sg (lw U)).inv.app N) ((mc (lw U)).map J.ι')))))
  exact paste_unit h₆ h₁ h₃ (Iso.hom_inv_id_app _ _) h₂ h₅

/-- If the evaluated resolution is a resolution of towers, then its levels are resolutions. -/
theorem level_quasiIso (R : CochainComplex.InjectiveResolution
    ((CochainComplex.singleFunctor A 0).obj M)) (hR : QuasiIso ((mc E).map R.ι)) (i : I) :
    QuasiIso ((mc (E ⋙ (evaluation I K).obj i)).map R.ι) :=
  inferInstanceAs (QuasiIso ((mc ((evaluation I K).obj i)).map ((mc E).map R.ι)))

private theorem paste_strict {D : Type*} [Category* D] {x₀ x₁ x₂ x₃ x₄ x₅ : D} {a : x₀ ⟶ x₁}
    {y : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {k : x₃ ⟶ x₄} {k' : x₂ ⟶ x₅} {c' : x₅ ⟶ x₄} {y' : x₁ ⟶ x₅}
    {s : x₀ ⟶ x₃} (h : s = a ≫ y ≫ c) (n : k' ≫ c' = c ≫ k) (h' : y' = y ≫ k') :
    s ≫ k = a ≫ y' ≫ c' := by
  subst h h'
  simp only [Category.assoc, n]

private theorem paste_target {D : Type*} [Category* D] {x₀ x₁ x₂ x₃ x₄ x₅ : D} {f : x₀ ⟶ x₁}
    {q : x₁ ⟶ x₂} {k : x₂ ⟶ x₃} {t : x₃ ⟶ x₄} {q' : x₀ ⟶ x₅} {s : x₅ ⟶ x₂} {m : x₅ ⟶ x₃}
    {z : x₅ ⟶ x₄} (n : f ≫ q = q' ≫ s) (h : s ≫ k = m) (h' : m ≫ t = z) :
    f ≫ q ≫ k ≫ t = q' ≫ z := by
  subst h h'
  rw [reassoc_of% n, Category.assoc]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `i` of the canonical map of towers is the
canonical map of the level `i`. The resolution `K'` of the level is arbitrary. -/
theorem canonicalMap_level [((Functor.whiskeringRight I H K).obj U).PreservesInjectiveObjects]
    {X : A ⥤ I ⥤ W} [X.Additive] {L : K ⥤ W} [L.Additive] {G : H ⥤ W} [G.Additive]
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj M))
    (e : E.obj M ⟶ ((Functor.whiskeringRight I H K).obj U).obj N) (J : InjectiveResolution N)
    (a : X ⟶ E ⋙ (Functor.whiskeringRight I K W).obj L) (c : U ⋙ L ⟶ G)
    (hR : QuasiIso ((mc E).map R.ι)) (i : I) (K' : InjectiveResolution (N.obj i)) :
    ((underlying I W).map (canonicalMap (L := (Functor.whiskeringRight I K W).obj L)
        (G := (Functor.whiskeringRight I H W).obj G) R e J a
        ((Functor.whiskeringRight I H W).map c) hR)).app i ≫ (towerValueLevelIso G i J K').hom =
      ((evaluation I W).obj i).mapDerivedCategoryFactors.hom.app ((mc X).obj R.cocomplex) ≫
        canonicalMap (X := X ⋙ (evaluation I W).obj i) (E := E ⋙ (evaluation I K).obj i) (L := L)
          (U := U) (N := N.obj i) R (e.app i) K' (Functor.whiskerRight a ((evaluation I W).obj i)) c
          (level_quasiIso R hR i) := by
  obtain ⟨y, ⟨hy⟩⟩ := extends_exists R e J hR
  let y' : (mc (E ⋙ (evaluation I K).obj i)).obj R.cocomplex ⟶
      (mc U).obj (levelResolution i J).cochainComplex :=
    (mc ((evaluation I K).obj i)).map y ≫
      (mc U).map (imageComplexIso ((evaluation I H).obj i) J).hom
  have h : Extends (E := E ⋙ (evaluation I K).obj i) (U := U) (N := N.obj i) R (e.app i)
      (levelResolution i J) y' := ⟨(Homotopy.ofEq ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((mc ((evaluation I K).obj i)).map_comp _ _).symm))).trans
        (((((evaluation I K).obj i).mapHomotopy hy).compRight _).trans
          (Homotopy.ofEq (evaluatedUnit_level e J i)))⟩
  have h₁ := canonicalMap_target (X := X ⋙ (evaluation I W).obj i)
    (E := E ⋙ (evaluation I K).obj i) (L := L) (U := U) (N := N.obj i) R (e.app i)
    (levelResolution i J) K'
    (Functor.whiskerRight a ((evaluation I W).obj i)) c (𝟙 _) (level_quasiIso R hR i)
  have h₂ : e.app i ≫ U.map (𝟙 (N.obj i)) = e.app i :=
    (congrArg (_ ≫ ·) (U.map_id _)).trans (Category.comp_id _)
  have h₃ := h₁.trans (congrArg (fun t => canonicalMap (X := X ⋙ (evaluation I W).obj i)
    (E := E ⋙ (evaluation I K).obj i) (L := L) (U := U) (N := N.obj i) R t K'
    (Functor.whiskerRight a ((evaluation I W).obj i)) c (level_quasiIso R hR i)) h₂)
  have h₄ := canonicalMap_eq (X := X ⋙ (evaluation I W).obj i)
    (E := E ⋙ (evaluation I K).obj i) (L := L) (U := U) (N := N.obj i) R (e.app i)
    (levelResolution i J)
    (Functor.whiskerRight a ((evaluation I W).obj i)) c (level_quasiIso R hR i) y' h
  have h₅ : (mc ((evaluation I W).obj i)).map (strictMap
        (U := (Functor.whiskeringRight I H K).obj U)
        (L := (Functor.whiskeringRight I K W).obj L)
        (G := (Functor.whiskeringRight I H W).obj G) R J a
        ((Functor.whiskeringRight I H W).map c) y)
        ≫ (mc G).map (imageComplexIso ((evaluation I H).obj i) J).hom =
      strictMap (X := X ⋙ (evaluation I W).obj i) (E := E ⋙ (evaluation I K).obj i) (L := L)
        (U := U) (N := N.obj i) R (levelResolution i J)
        (Functor.whiskerRight a ((evaluation I W).obj i)) c y' :=
    paste_strict (((mc ((evaluation I W).obj i)).map_comp _ _).trans (congrArg (_ ≫ ·)
      ((mc ((evaluation I W).obj i)).map_comp _ _)))
      ((tr c).naturality (imageComplexIso ((evaluation I H).obj i) J).hom) ((mc L).map_comp _ _)
  rw [canonicalMap_eq (L := (Functor.whiskeringRight I K W).obj L)
    (G := (Functor.whiskeringRight I H W).obj G) R e J a _ hR y ⟨hy⟩]
  exact paste_target (((evaluation I W).obj i).mapDerivedCategoryFactors.hom.naturality _)
    ((Q.map_comp _ _).symm.trans ((congrArg (fun t => Q.map t) h₅).trans h₄.symm)) h₃

end Levels

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
