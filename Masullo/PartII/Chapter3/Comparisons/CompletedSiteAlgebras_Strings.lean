module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Fibre
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Fubini
import StacksFrontier.Homology.DerivedComplete.CechReflection
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Category.ULift

/-!
# The closed fibre of a map of string cochains

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). A map of diagrams of regular modules on
`C × Δ` that induces a quasi-isomorphism modulo `(b, p)` in the simplex direction over every
object of `C` induces an isomorphism on the derived fibre of the cochains on strings.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Pretriangulated
open PrimewiseComparisonUncompleted CompletedSupplements TauCeti DerivedComplete
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u v

section Transfer
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] (F : C ⥤ E)
  [F.Additive]

private def altMap (X : CosimplicialObject C) :
    (alternatingCofaceMapComplex E).obj (X ⋙ F) ≅
      (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex C).obj X) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro n _ rfl
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change F.map ((AlternatingCofaceMapComplex.obj X).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj (X ⋙ F)).d n (n+1)
    simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
      AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

/-- An additive functor commutes with alternating cochains, on quasi-isomorphisms. -/
theorem alternating_map_iff {X Y : CosimplicialObject C} (g : X ⟶ Y) :
    QuasiIso ((alternatingCofaceMapComplex E).map (Functor.whiskerRight g F)) ↔
      QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map ((alternatingCofaceMapComplex C).map g)) := by
  refine quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (altMap F X) (altMap F Y) ?_)
  ext n : 1
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Transfer

section Raise
variable (A : Type u) [CommRing A]

private def lift : ModuleCat.{u+1} A ≌ ModuleCat.{u+1} (ULift.{u+1} A) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv

private theorem lift_additive : (lift A).functor.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} A ≃+* A).toRingHom).Additive

private theorem lower_additive : (lift A).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} A ≃+* A).symm.toRingHom).Additive

variable (C : Type (u+1)) [Category.{u} C]

private def Raised : Type (u+1) := ULiftHom.{u+1} C

private instance raisedCategory : SmallCategory (Raised C) :=
  inferInstanceAs (SmallCategory (ULiftHom.{u+1} C))

private def down : Raised C ⥤ C := ULiftHom.down.{u, u+1, u+1}

private def up : C ⥤ Raised C := ULiftHom.up.{u, u+1, u+1}

end Raise

section Closed
variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C] (b p : A)

local notation "L" => C × SimplexCategory
local notation "Φ" => Functor.prod (down C) (𝟭 SimplexCategory)
local notation "Ψ" => Functor.prod (up C) (𝟭 SimplexCategory)

private def vertex (G : L ⥤ ModuleCat.{u+1} A) (a : SimplexCategory) (s : Fin (a.len+1) ⥤ L) :
    (chartStrings G).obj a ⟶ G.obj (s.obj (Fin.last a.len)) :=
  ModuleCat.ofHom (LinearMap.proj
    (φ := fun s : Fin (a.len+1) ⥤ L => G.obj (s.obj (Fin.last a.len))) s)

private theorem vertex_fibre (G : L ⥤ ModuleCat.{u+1} A) (a : SimplexCategory)
    (x : (chartStrings G).obj a) (s : Fin (a.len+1) ⥤ L) :
    ((fibre b p).map (vertex G a s)).hom (toFibre b p _ x) = toFibre b p _ (x s) :=
  toFibre_natural b p (vertex G a s) x

/-- The ordinary fibre of the strings, compared with the strings of the fibres. -/
private def swap (G : L ⥤ ModuleCat.{u+1} A) :
    chartStrings G ⋙ fibre b p ⟶
      Roos.cosimp (J := Raised C × SimplexCategory) (B := ULift.{u+1} A)
        (Φ ⋙ G ⋙ fibre b p ⋙ (lift A).functor) ⋙ (lift A).inverse where
  app a := ModuleCat.ofHom (Y := (Roos.cosimp (Φ ⋙ G ⋙ fibre b p ⋙ (lift A).functor) ⋙
      (lift A).inverse).obj a)
    { toFun := fun x σ => ((fibre b p).map (vertex G a (σ ⋙ Φ))).hom x
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  naturality i j θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
    obtain ⟨x, rfl⟩ := toFibre_surjective b p _ x
    let τ := σ ⋙ Φ
    let g := G.map (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last i.len)))))
    have h₁ : ((fibre b p).map (vertex G j τ)).hom
        (((fibre b p).map ((chartStrings G).map θ)).hom (toFibre b p _ x)) =
        toFibre b p _ (g.hom (x (θ.toOrderHom.toFunctor ⋙ τ))) :=
      (congrArg ((fibre b p).map (vertex G j τ)).hom
        (toFibre_natural b p ((chartStrings G).map θ) x)).trans (vertex_fibre b p G j _ τ)
    have h₂ : ((fibre b p).map g).hom (((fibre b p).map
        (vertex G i (θ.toOrderHom.toFunctor ⋙ τ))).hom (toFibre b p _ x)) =
        toFibre b p _ (g.hom (x (θ.toOrderHom.toFunctor ⋙ τ))) :=
      (congrArg ((fibre b p).map g).hom (vertex_fibre b p G i x _)).trans
        (toFibre_natural b p g _)
    exact h₁.trans h₂.symm

private theorem swap_isIso (G : L ⥤ ModuleCat.{u+1} A) (a : SimplexCategory) :
    IsIso ((swap b p G).app a) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let I := Fin (a.len+1) ⥤ L
  let M (s : I) := G.obj (s.obj (Fin.last a.len))
  have h (x : ∀ s : I, M s) (s : I) :
      ((swap b p G).app a).hom (toFibre b p (ModuleCat.of A (∀ s, M s)) x) (s ⋙ Ψ) =
        toFibre b p (M s) (x s) :=
    vertex_fibre b p G a x s
  constructor
  · apply (injective_iff_map_eq_zero ((swap b p G).app a).hom).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := toFibre_surjective b p _ x
    have hs (s : I) : ∃ y z : M s, x s = p • y + b • z :=
      (toFibre_zero b p (M s) _).mp ((h x s).symm.trans (congrFun hx (s ⋙ Ψ)))
    choose y z hyz using hs
    exact (toFibre_zero b p (ModuleCat.of A (∀ s, M s)) x).mpr ⟨y, z, funext hyz⟩
  · intro y
    choose x hx using fun s : I => toFibre_surjective b p (M s) (y (s ⋙ Ψ))
    exact ⟨toFibre b p (ModuleCat.of A (∀ s, M s)) x, funext fun σ =>
      (vertex_fibre b p G a x (σ ⋙ Φ)).trans (hx (σ ⋙ Φ))⟩

private theorem strings_fibre {G D : L ⥤ ModuleCat.{u+1} A} (t : G ⟶ D)
    (h : ∀ c, QuasiIso ((alternatingCofaceMapComplex _).map
      ((Functor.curry.map (Functor.whiskerRight t (fibre b p))).app c))) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (stringMap t) (fibre b p))) := by
  have := lift_additive A
  have := lower_additive A
  let t' : Φ ⋙ G ⋙ fibre b p ⋙ (lift A).functor ⟶ Φ ⋙ D ⋙ fibre b p ⋙ (lift A).functor :=
    Functor.whiskerLeft Φ (Functor.whiskerRight (Functor.whiskerRight t (fibre b p))
      (lift A).functor)
  have h₁ : QuasiIso (Roos.complexFunctor.map t') := by
    refine FibreEval.quasiIso_product t' fun c => ?_
    have h' := h ((down C).obj c)
    exact (alternating_map_iff (lift A).functor _).mpr (quasiIso_map_of_preservesHomology
      ((alternatingCofaceMapComplex _).map ((Functor.curry.map
        (Functor.whiskerRight t (fibre b p))).app ((down C).obj c))) (lift A).functor)
  have h₂ : QuasiIso ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (Roos.cosimpFunctor.map t') (lift A).inverse)) :=
    (alternating_map_iff (lift A).inverse _).mpr
      (quasiIso_map_of_preservesHomology (Roos.complexFunctor.map t') (lift A).inverse)
  have hi (Z : L ⥤ ModuleCat.{u+1} A) : IsIso (swap b p Z) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (swap_isIso b p Z)
  have hG := hi G
  have hD := hi D
  have hs : Functor.whiskerRight (stringMap t) (fibre b p) ≫ swap b p D =
      swap b p G ≫ Functor.whiskerRight (Roos.cosimpFunctor.map t') (lift A).inverse := by
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => ?_))
    obtain ⟨x, rfl⟩ := toFibre_surjective b p _ x
    let s := σ ⋙ Φ
    let g := t.app (s.obj (Fin.last a.len))
    have h₁ : ((fibre b p).map (vertex D a s)).hom
        (((fibre b p).map ((stringMap t).app a)).hom (toFibre b p _ x)) =
        toFibre b p _ (g.hom (x s)) :=
      (congrArg ((fibre b p).map (vertex D a s)).hom
        (toFibre_natural b p ((stringMap t).app a) x)).trans (vertex_fibre b p D a _ s)
    have h₂ : ((fibre b p).map g).hom (((fibre b p).map (vertex G a s)).hom (toFibre b p _ x)) =
        toFibre b p _ (g.hom (x s)) :=
      (congrArg ((fibre b p).map g).hom (vertex_fibre b p G a x s)).trans
        (toFibre_natural b p g _)
    exact h₁.trans h₂.symm
  let T := alternatingCofaceMapComplex (ModuleCat.{u+1} A)
  have h₃ : T.map (Functor.whiskerRight (stringMap t) (fibre b p)) ≫ T.map (swap b p D) =
      T.map (swap b p G) ≫
        T.map (Functor.whiskerRight (Roos.cosimpFunctor.map t') (lift A).inverse) :=
    (T.map_comp _ _).symm.trans ((congrArg T.map hs).trans (T.map_comp _ _))
  have h₄ : QuasiIso (T.map (Functor.whiskerRight (stringMap t) (fibre b p)) ≫
      T.map (swap b p D)) := by
    rw [h₃]
    exact (quasiIso_iff_comp_left (T.map (swap b p G)) _).mpr h₂
  exact quasiIso_of_comp_right _ (T.map (swap b p D))

variable {b p}

private theorem prod_regular {I : Type (u+1)} {X : I → ModuleCat.{u+1} A}
    (h : ∀ i, JointRegular b p (X i)) : JointRegular b p (ModuleCat.of A (∀ i, X i)) := by
  constructor
  · refine or_iff_not_imp_left.mpr fun hb x y he => funext fun i =>
      ((h i).first.resolve_left hb) ?_
    exact congrFun he i
  · intro y z he
    choose w hw using fun i => (h i).second (y i) (z i) (congrFun he i)
    exact ⟨w, funext hw⟩

/-- Regularity passes along an isomorphism. -/
theorem jointRegular_of_iso {X Y : ModuleCat.{v} A} (e : X ≅ Y) (h : JointRegular b p Y) :
    JointRegular b p X := by
  refine ⟨h.first.imp_right ((e.toLinearEquiv.isSMulRegular_congr b).mpr), ?_⟩
  intro x y he
  obtain ⟨w, hw⟩ := h.second (e.hom x) (e.hom y) (by rw [← map_smul, he, map_smul])
  exact ⟨e.inv w, by simpa [map_smul] using congrArg e.inv hw⟩

private theorem extend_regular {X : CochainComplex (ModuleCat.{u+1} A) ℕ}
    (h : ∀ n, JointRegular b p (X.X n)) (j : ℤ) :
    JointRegular b p ((X.extend ComplexShape.embeddingUpNat).X j) := by
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact jointRegular_of_iso (X.extendXIso _ hn) (h n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
    exact ⟨Or.inr fun _ _ _ => Subsingleton.elim .., fun _ _ _ => ⟨0, Subsingleton.elim ..⟩⟩

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). Quasi-isomorphisms modulo the pair
in the simplex direction, over every object of the first factor, give an isomorphism on the
derived fibre of string cochains. -/
theorem stringMap_closed {G D : L ⥤ ModuleCat.{u+1} A} (t : G ⟶ D)
    (hG : ∀ i, JointRegular b p (G.obj i)) (hD : ∀ i, JointRegular b p (D.obj i))
    (h : ∀ c, QuasiIso ((alternatingCofaceMapComplex _).map
      ((Functor.curry.map (Functor.whiskerRight t (fibre b p))).app c))) :
    ClosedFibreIso b p ((stringTotal A).map (stringMap t)) := by
  have := fibre_additive.{u,u+1} b p
  refine closed_of_fibre (extendMap ((alternatingCofaceMapComplex _).map (stringMap t))
    ComplexShape.embeddingUpNat) (extend_regular fun n => ?_) (extend_regular fun n => ?_) ?_
  · exact prod_regular (X := fun s : Fin (n+1) ⥤ L => G.obj (s.obj (Fin.last n))) fun s => hG _
  · exact prod_regular (X := fun s : Fin (n+1) ⥤ L => D.obj (s.obj (Fin.last n))) fun s => hD _
  · exact (quasiIso_mapHomologicalComplex_map_extendMap_iff (fibre b p)
      ComplexShape.embeddingUpNat _).mpr
        ((alternating_map_iff (fibre b p) _).mp (strings_fibre b p t h))

end Closed

section Orthogonal
variable {A : Type u} [CommRing A] {X Y Z : DerivedCategory (ModuleCat.{u+1} A)} {b p : A}

/-- An isomorphism on the derived fibre is a bijection on maps into complete objects. -/
theorem closed_bijective {s : X ⟶ Y} (hs : ClosedFibreIso b p s)
    (E : DerivedCategory (ModuleCat.{u+1} A)) (hb : IsDerivedCompleteAt E b)
    (hp : IsDerivedCompleteAt E p) : Function.Bijective fun q : Y ⟶ E => s ≫ q := by
  obtain ⟨W, v, w, ht, W', g, d, ht', hi⟩ := hs
  have h : IsLeftOrthogonalShifts E W := by
    apply isLeftOrthogonalShifts_of_distTriang hb ht'
    obtain ⟨W'', v', w', ht''⟩ := distinguished_cocone_triangle (p • 𝟙 W')
    have hz : IsZero W'' := (Triangle.isZero₃_iff_isIso₁ _ ht'').mpr hi
    exact isLeftOrthogonalShifts_of_distTriang hp ht'' fun k q =>
      ((shiftFunctor _ k).map_isZero hz).eq_of_src _ _
  refine ⟨fun q q' e => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ ht (q - q') (by
      show s ≫ (q - q') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr e)
    have h2 : r = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u+1} A)) ℤ).hom.app W)]
      exact (h 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ r)).trans comp_zero.symm
    rw [hr, h2]
    exact comp_zero
  · obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ ht) q (h (-1) _)
    exact ⟨r, hr.symm⟩

/-- A map of complete objects is an isomorphism if it is one between two maps which are
isomorphisms on the derived fibre. -/
theorem isIso_of_closed {u₁ : X ⟶ Y} {u₂ : X ⟶ Z} (h₁ : ClosedFibreIso b p u₁)
    (h₂ : ClosedFibreIso b p u₂) (m : Y ⟶ Z) (hm : u₁ ≫ m = u₂)
    (hY : IsDerivedCompleteAt Y b ∧ IsDerivedCompleteAt Y p)
    (hZ : IsDerivedCompleteAt Z b ∧ IsDerivedCompleteAt Z p) : IsIso m := by
  obtain ⟨n, hn⟩ := (closed_bijective h₂ Y hY.1 hY.2).surjective u₁
  refine ⟨n, (closed_bijective h₁ Y hY.1 hY.2).injective ?_,
    (closed_bijective h₂ Z hZ.1 hZ.2).injective ?_⟩
  · rw [← Category.assoc, hm, Category.comp_id]
    exact hn
  · rw [← Category.assoc, Category.comp_id]
    exact (congrArg (· ≫ m) hn).trans hm

end Orthogonal

end Masullo.ADIV.CompletedSiteAlgebras
