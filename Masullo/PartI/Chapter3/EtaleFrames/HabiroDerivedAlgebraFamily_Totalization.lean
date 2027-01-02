module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Limits
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Diagrams
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization

/-!
# Totalizations of families of cosimplicial commutative algebras

Paper: Complete I.1.6.4.3, p. 46. Let `F` send the objects of a category `S` to cosimplicial
commutative `R`-algebras, and all morphisms of `S` to maps of cosimplicial algebras. No flatness is
assumed. If at each object the diagram of underlying complexes has a limit, the cosimplicial limits
in the quasicategory of commutative algebras assemble to a functor on `S`.

* `NormalizationCone`: normalized cochains as the limit of one cosimplicial algebra, on complexes.
* `NormalizationFamily`: the same statement with naturality in a parameter category.
* `TotalFamily`: a coherent limit of algebras with parameters; `exists_totalFamily` constructs one from
  limits at each object.
* `TotalFamily.comparison`: with naturality, the underlying functor to the derived category is the
  functor of normalized cochains.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraTotalization

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit DiscreteResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard uliftCategory

section ParameterCones

variable {S J D : Type 1} [Category.{0} S] [Category.{0} J] [Category.{0} D] {X Y : SSet.{1}}
  {G : S ⥤ J ⥤ D} {p : nerve D ⟶ X}

/-- The cone point of a cone of families, as a functor on the parameters. -/
@[expose] def apexFunctor (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X) : nerve S ⟶ X :=
  ihomObj₀Equiv _ _ (apex c)

theorem apexFunctor_symm (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X) :
    (ihomObj₀Equiv _ _).symm (apexFunctor c) = apex c := Equiv.symm_apply_apply _ _

theorem apexFunctor_map (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X) (f : X ⟶ Y) :
    apexFunctor (c ≫ (ihom (nerve S)).map f) = apexFunctor c ≫ f := by
  rw [apexFunctor, apex_comp, ihomObj₀Equiv_ihom_map_app, apexFunctor]

theorem apexFunctor_app (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X) (s : S) :
    apex (c ≫ evalAt (nerveEquiv.symm s) X) = (apexFunctor c).app (.op ⦋0⦌) (nerveEquiv.symm s) := by
  rw [apex_comp, ← apexFunctor_symm]
  exact evalAt_app_ihomObj₀Equiv_symm _ _

/-- The leg of a cone of families at an object of the indexing category. -/
def legMap (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X) (hc : join.inr _ _ ≫ c = families G p)
    (j : J) : Edge ((ihomObj₀Equiv _ _).symm (apexFunctor c))
      ((ihomObj₀Equiv _ _).symm (nerveMap (G.flip.obj j) ≫ p)) :=
  (legOver c hc (nerveEquiv.symm j)).ofEq (apexFunctor_symm c).symm (families_vertex G p j)

theorem legMap_edge (c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X)
    (hc : join.inr _ _ ≫ c = families G p) (j : J) :
    (legMap c hc j).edge = (leg c (nerveEquiv.symm j)).edge :=
  legOver_edge c hc _

theorem over_map {c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X}
    (hc : join.inr _ _ ≫ c = families G p) (f : X ⟶ Y) :
    join.inr _ _ ≫ c ≫ (ihom (nerve S)).map f = families G (p ≫ f) := by
  rw [← Category.assoc, hc, families_comp]

theorem over_at {c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X}
    (hc : join.inr _ _ ≫ c = families G p) (s : S) :
    join.inr _ _ ≫ c ≫ evalAt (nerveEquiv.symm s) X = nerveMap (G.obj s) ≫ p := by
  rw [← Category.assoc, hc, families_at]

theorem isLimitCone_map [Quasicategory Y] {c : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X}
    {f : X ⟶ Y} (h : ∀ s, IsLimitCone ((c ≫ evalAt (nerveEquiv.symm s) X) ≫ f)) :
    IsLimitCone (c ≫ (ihom (nerve S)).map f) := by
  refine isLimitCone_of_evalAt fun s ↦ ?_
  have e : (c ≫ (ihom (nerve S)).map f) ≫ evalAt (nerveEquiv.symm s) Y =
      (c ≫ evalAt (nerveEquiv.symm s) X) ≫ f :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (evalAt_natural _ f)).trans
      (Category.assoc _ _ _).symm)
  rw [e]
  exact h s

/-- Two limit cones over the same family of diagrams have equivalent cone points, compatibly with
every leg. -/
theorem exists_apexFunctor_equivalence [Quasicategory X]
    {c c' : join Δ[0] (nerve J) ⟶ (ihom (nerve S)).obj X} (hc : join.inr _ _ ≫ c = families G p)
    (hc' : join.inr _ _ ≫ c' = families G p) (h : IsLimitCone c) (h' : IsLimitCone c') :
    ∃ E : Edge ((ihomObj₀Equiv _ _).symm (apexFunctor c)) ((ihomObj₀Equiv _ _).symm (apexFunctor c')),
      E.IsEquivalence ∧ ∀ j, Nonempty (E.CompStruct (legMap c' hc' j) (legMap c hc j)) := by
  obtain ⟨E, hE, hj⟩ := exists_apex_comparison hc hc' h'
  refine ⟨E.ofEq (apexFunctor_symm c).symm (apexFunctor_symm c').symm,
    (Edge.isEquivalence_ofEq_iff _ _).2 (hE h), fun j ↦ ?_⟩
  obtain ⟨t⟩ := hj (nerveEquiv.symm j)
  exact ⟨Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁⟩

end ParameterCones

variable (R : CommRingCat.{0}) {S S' : Type 1} [Category.{0} S] [Category.{0} S']
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)

/-- The homotopy category of underlying objects, read in the ordinary derived category. -/
@[expose] def oneToDerived : (One).HomotopyCategory ⥤ DerivedCategory (ModuleCat.{0} R) :=
  (singletonEquivalence R (TotalLoc.endpoint R).2).functor

/-- The object of the ordinary derived category underlying a coherent commutative algebra. -/
@[expose] def algebraToDerived :
    (TotalLoc.derivedAlgebras R).obj.HomotopyCategory ⥤ DerivedCategory (ModuleCat.{0} R) :=
  forgetDerived R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

instance algebraToDerived_reflectsIsomorphisms : (algebraToDerived R).ReflectsIsomorphisms :=
  inferInstanceAs (forgetDerived R (TotalLoc.endpoint R).1
    (TotalLoc.endpoint R).2).ReflectsIsomorphisms

/-- Ordinary commutative algebras, sent to the object underlying the coherent algebra. -/
@[expose] def discreteUnderlying : nerve (CommAlgCat.{0} R) ⟶ One :=
  toCAlg R ≫ TotalLoc.underlying R

variable {R}

/-- Paper: Complete I.1.6.4.3, p. 46. Normalized cochains as the limit of the levels of one
cosimplicial commutative algebra `A`. This is a statement about complexes: a coherent cone over the
levels of `A` which is a limit cone, with cone point equivalent to the normalized cochains. -/
structure NormalizationCone (A : SimplexCategory ⥤ CommAlgCat.{0} R) where
  cone : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ One
  over : join.inr _ _ ≫ cone = nerveMap (deltaIndex ⋙ A) ≫ discreteUnderlying R
  isLimit : IsLimitCone cone
  point : Edge (apex cone) ((toSingleton R).app (.op ⦋0⦌) (nerveEquiv.symm ((totalization R).obj A)))
  point_equiv : point.IsEquivalence

/-- The levels of a family of cosimplicial algebras. -/
@[expose] def levels (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) : S ⥤ ULift.{1} SimplexCategory ⥤ CommAlgCat.{0} R :=
  F ⋙ (Functor.whiskeringLeft _ _ _).obj deltaIndex

/-- Paper: Complete I.1.6.4.3, p. 46. Normalized cochains as the limit of the levels, naturally in
all morphisms of the parameter category `S`. The cone is a limit cone at every object. -/
structure NormalizationFamily (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) where
  cone : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (ihom (nerve S)).obj One
  over : join.inr _ _ ≫ cone = families (levels F) (discreteUnderlying R)
  isLimit : ∀ s, IsLimitCone (cone ≫ evalAt (nerveEquiv.symm s) One)
  point : Edge ((ihomObj₀Equiv _ _).symm (apexFunctor cone))
    ((ihomObj₀Equiv _ _).symm (nerveMap (F ⋙ totalization R) ≫ toSingleton R))
  point_equiv : point.IsEquivalence

/-- Paper: Complete I.1.6.4.3, p. 46. A coherent limit, in the quasicategory of commutative algebras,
of the levels of a family of cosimplicial algebras. It is a limit of functors on `S`, a limit at every
object, and a limit on underlying objects. -/
structure TotalFamily (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) where
  cone : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (ihom (nerve S)).obj (TotalLoc.derivedAlgebras R).obj
  over : join.inr _ _ ≫ cone = families (levels F) (toCAlg R)
  isLimit : IsLimitCone cone
  isLimit_at : ∀ s, IsLimitCone (cone ≫ evalAt (nerveEquiv.symm s) _)
  underlying_at : ∀ s, IsLimitCone ((cone ≫ evalAt (nerveEquiv.symm s) _) ≫ TotalLoc.underlying R)

variable {F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R}

private theorem limitCone_underlying {K : SSet.{1}} {q : K ⟶ (TotalLoc.derivedAlgebras R).obj}
    {c : join Δ[0] K ⟶ (TotalLoc.derivedAlgebras R).obj} (hc : join.inr _ _ ≫ c = q)
    (h : IsLimitCone c) {e : join Δ[0] K ⟶ One} (he : join.inr _ _ ≫ e = q ≫ TotalLoc.underlying R)
    (hl : IsLimitCone e) : IsLimitCone (c ≫ TotalLoc.underlying R) := by
  obtain ⟨v, hv, -⟩ := (isLimitCone_iff_exists he).1 hl
  obtain ⟨d, hd, hd'⟩ := (isLimitCone_iff_exists hc).1 h
  have hu := (isLimitCone_objEquiv _).2 ((TotalLoc.isLimit_iff_underlying _ hv d).1 hd)
  refine (congrArg IsLimitCone ?_).mp hu
  rw [slice.objEquiv_map_app_coe, hd', join.map_id, Category.id_comp]

private theorem quasi_algebras : Quasicategory (TotalLoc.derivedAlgebras R).obj :=
  (TotalLoc.derivedAlgebras R).property

/-- Paper: Complete I.1.6.4.3, p. 46. **Limits at each object assemble to a functor.** If at every
object of `S` the diagram of underlying objects has a limit, then the cosimplicial limits of
commutative algebras exist as one functor on `S`. No compatibility between the given limits is
assumed, and no algebra is assumed flat. -/
theorem exists_totalFamily_of_limits (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)
    (h : ∀ s, ∃ e : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ One,
      join.inr _ _ ≫ e = nerveMap (deltaIndex ⋙ F.obj s) ≫ discreteUnderlying R ∧ IsLimitCone e) :
    Nonempty (TotalFamily F) := by
  have := quasi_algebras (R := R)
  have key (s : S) : ∃ d : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras R).obj,
      join.inr _ _ ≫ d = families (levels F) (toCAlg R) ≫ evalAt (nerveEquiv.symm s) _ ∧
        IsLimitCone d := by
    obtain ⟨e, he, hl⟩ := h s
    have he' : join.inr _ _ ≫ e =
        (nerveMap (deltaIndex ⋙ F.obj s) ≫ toCAlg R) ≫ TotalLoc.underlying R :=
      he.trans (Category.assoc _ _ _).symm
    obtain ⟨v, hv, hv'⟩ := (isLimitCone_iff_exists he').1 hl
    obtain ⟨d, hd, -⟩ := TotalLoc.exists_isLimit_of_underlying _ hv
    exact ⟨(slice.objEquiv d).val, (slice.objEquiv d).property.trans
      (families_at (levels F) (toCAlg R) s).symm, (isLimitCone_objEquiv d).2 hd⟩
  obtain ⟨c, hc, hl, hs⟩ := exists_isLimitCone_of_evalAt _ key
  refine ⟨⟨c, hc, hl, hs, fun s ↦ ?_⟩⟩
  obtain ⟨e, he, hl⟩ := h s
  exact limitCone_underlying (over_at hc s) (hs s) (he.trans (Category.assoc _ _ _).symm) hl

/-- Paper: Complete I.1.6.4.3, p. 46. Normalized cochains at each object of `S` are enough for the
functor of algebra limits to exist. -/
theorem exists_totalFamily (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)
    (h : ∀ s, Nonempty (NormalizationCone (F.obj s))) : Nonempty (TotalFamily F) :=
  exists_totalFamily_of_limits F fun s ↦ (h s).elim fun N ↦ ⟨N.cone, N.over, N.isLimit⟩

namespace NormalizationFamily

variable (N : NormalizationFamily F)

/-- Evaluate at an object of the parameter category. -/
def pointwise (s : S) : NormalizationCone (F.obj s) where
  cone := N.cone ≫ evalAt (nerveEquiv.symm s) One
  over := over_at N.over s
  isLimit := N.isLimit s
  point := (component N.point (nerveEquiv.symm s)).ofEq (apexFunctor_app N.cone s).symm
    (congrArg ((toSingleton R).app (.op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm _ s))
  point_equiv := (Edge.isEquivalence_ofEq_iff _ _).2 (component_isEquivalence _ N.point_equiv _)

/-- Restrict the parameters along a functor. In particular the family with all cosimplicial
commutative algebras as parameters gives every other family. -/
def restrict (H : S' ⥤ S) : NormalizationFamily (H ⋙ F) where
  cone := N.cone ≫ (MonoidalClosed.pre (nerveMap H)).app One
  over := by
    rw [← Category.assoc, N.over, families_pre]
    rfl
  isLimit s := by
    have e : (N.cone ≫ (MonoidalClosed.pre (nerveMap H)).app One) ≫ evalAt (nerveEquiv.symm s) One =
        N.cone ≫ evalAt (nerveEquiv.symm (H.obj s)) One :=
      (Category.assoc _ _ _).trans (congrArg (N.cone ≫ ·) ((pre_eval (nerveMap H) _).trans
        (congrArg (fun x : (nerve S) _⦋0⦌ ↦ evalAt x One) (nerveMap_app_nerveEquiv_symm H s))))
    rw [e]
    exact N.isLimit _
  point := (N.point.map ((MonoidalClosed.pre (nerveMap H)).app One)).ofEq
    ((congrArg _ (apexFunctor_symm N.cone)).trans
      ((apex_comp _ _).symm.trans (apexFunctor_symm _).symm)) (pre_app_app_ihomObj₀Equiv_symm _ _)
  point_equiv := (Edge.isEquivalence_ofEq_iff _ _).2 (N.point_equiv.map _)

/-- The cone point is the functor of normalized cochains in the derived category. -/
def pointIso : diagram (apexFunctor N.cone) ⋙ oneToDerived R ≅
    (F ⋙ totalization R) ⋙ DerivedCategory.Q :=
  have := isIso_diagramMap N.point N.point_equiv
  Functor.isoWhiskerRight (asIso (diagramMap N.point) ≪≫ eqToIso (diagram_pre _ _)) _ ≪≫
    Functor.isoWhiskerLeft (F ⋙ totalization R) (singletonIso R (TotalLoc.endpoint R).2)

end NormalizationFamily

/-- The level `n` of a family of cosimplicial algebras, as a functor of algebras. -/
@[expose] def level (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) (n : SimplexCategory) :
    S ⥤ CommAlgCat.{0} R := F ⋙ (evaluation _ _).obj n

/-- The coherent algebra at level `n` has the module of `n`-cochains as its underlying object. -/
def levelIso (F : S ⥤ SimplexCategory ⥤ CommAlgCat.{0} R) (n : SimplexCategory) :
    diagram (nerveMap (level F n) ≫ toCAlg R) ⋙ algebraToDerived R ≅
      (level F n ⋙ DiscreteResolution.underlying R ⋙ degreeZero R) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (eqToIso (diagram_pre _ _)) _ ≪≫
    Functor.isoWhiskerLeft (level F n) (toCAlgUnderlying R)

/-- Projection of the normalized cochains to the level `n`, read off from the limit cone. -/
def NormalizationFamily.projection (N : NormalizationFamily F) (n : SimplexCategory) :
    (F ⋙ totalization R) ⋙ DerivedCategory.Q ⟶
      (level F n ⋙ DiscreteResolution.underlying R ⋙ degreeZero R) ⋙ DerivedCategory.Q :=
  N.pointIso.inv ≫ Functor.whiskerRight (diagramMap (legMap N.cone N.over ⟨n⟩) ≫
    (postIso (nerveMap (level F n) ≫ toCAlg R) (TotalLoc.underlying R)).hom) (oneToDerived R) ≫
      (levelIso F n).hom

private theorem cancel_middle {C : Type*} [Category* C] {a b c d e : C} (i : a ⟶ b) (u : b ≅ c)
    (w : b ⟶ d) (l : d ⟶ e) (w' : a ⟶ d) (h : i ≫ w = w') :
    (i ≫ u.hom) ≫ u.inv ≫ w ≫ l = w' ≫ l := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]

namespace TotalFamily

variable (T : TotalFamily F)

/-- Paper: Complete I.1.6.4.3, p. 46. The functor of cosimplicial limits, on the nerve of `S`, with
values in the quasicategory of commutative algebras. -/
@[expose] def functor : nerve S ⟶ (TotalLoc.derivedAlgebras R).obj := apexFunctor T.cone

/-- Projection of the limit algebra to the algebra of the level `n`. -/
def leg (n : SimplexCategory) : Edge ((ihomObj₀Equiv _ _).symm T.functor)
    ((ihomObj₀Equiv _ _).symm (nerveMap (level F n) ≫ toCAlg R)) :=
  legMap T.cone T.over ⟨n⟩

/-- The same projection in the ordinary derived category. -/
def projection (n : SimplexCategory) : diagram T.functor ⋙ algebraToDerived R ⟶
    (level F n ⋙ DiscreteResolution.underlying R ⋙ degreeZero R) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (diagramMap (T.leg n)) _ ≫ (levelIso F n).hom

/-- Any two such limits agree, compatibly with the projections to all levels. -/
theorem exists_equivalence (T' : TotalFamily F) :
    ∃ E : Edge ((ihomObj₀Equiv _ _).symm T.functor) ((ihomObj₀Equiv _ _).symm T'.functor),
      E.IsEquivalence ∧ ∀ n, Nonempty (E.CompStruct (T'.leg n) (T.leg n)) := by
  have := quasi_algebras (R := R)
  obtain ⟨E, hE, h⟩ := exists_apexFunctor_equivalence T.over T'.over T.isLimit T'.isLimit
  exact ⟨E, hE, fun n ↦ h ⟨n⟩⟩

/-- Restrict the parameters of a coherent limit along a functor. -/
def restrict (H : S' ⥤ S) : TotalFamily (H ⋙ F) := by
  have := quasi_algebras (R := R)
  have e (s : S') : (T.cone ≫ (MonoidalClosed.pre (nerveMap H)).app _) ≫
      evalAt (nerveEquiv.symm s) (TotalLoc.derivedAlgebras R).obj =
        T.cone ≫ evalAt (nerveEquiv.symm (H.obj s)) _ :=
    (Category.assoc _ _ _).trans (congrArg (T.cone ≫ ·) ((pre_eval (nerveMap H) _).trans
      (congrArg (fun x : (nerve S) _⦋0⦌ ↦ evalAt x _) (nerveMap_app_nerveEquiv_symm H s))))
  exact {
    cone := T.cone ≫ (MonoidalClosed.pre (nerveMap H)).app _
    over := by
      rw [← Category.assoc, T.over, families_pre]
      rfl
    isLimit := isLimitCone_of_evalAt fun s ↦ by
      rw [e]
      exact T.isLimit_at _
    isLimit_at := fun s ↦ by
      rw [e]
      exact T.isLimit_at _
    underlying_at := fun s ↦ by
      rw [e]
      exact T.underlying_at _ }

/-- Restriction of the parameters restricts the functor of limits. -/
theorem restrict_functor (H : S' ⥤ S) : (T.restrict H).functor = nerveMap H ≫ T.functor := by
  refine (Equiv.eq_symm_apply _).1 ((apex_comp T.cone _).trans ?_)
  exact (congrArg _ (apexFunctor_symm T.cone).symm).trans (pre_app_app_ihomObj₀Equiv_symm _ _)

/-- The cone of underlying objects of a coherent limit of algebras. -/
theorem isLimitCone_underlying :
    IsLimitCone (T.cone ≫ (ihom (nerve S)).map (TotalLoc.underlying R)) :=
  isLimitCone_map T.underlying_at

/-- Paper: Complete I.1.6.4.3, p. 46. **The underlying complexes are the normalized cochains.** The
object of the derived category underlying the limit of the algebras of all levels is the complex of
normalized cochains, naturally in all morphisms of `S`, and this is compatible with the projection
to every level. -/
theorem exists_comparison (N : NormalizationFamily F) :
    ∃ i : diagram T.functor ⋙ algebraToDerived R ≅ (F ⋙ totalization R) ⋙ DerivedCategory.Q,
      ∀ n, i.hom ≫ N.projection n = T.projection n := by
  have hT : join.inr _ _ ≫ T.cone ≫ (ihom (nerve S)).map (TotalLoc.underlying R) =
      families (levels F) (discreteUnderlying R) := over_map T.over _
  obtain ⟨E, hE, h⟩ := exists_apexFunctor_equivalence hT N.over T.isLimitCone_underlying
    (isLimitCone_of_evalAt N.isLimit)
  have hE' := isIso_diagramMap E hE
  have hf := apexFunctor_map T.cone (TotalLoc.underlying R)
  let i₀ : diagram T.functor ⋙ mapHomotopyCategory (TotalLoc.underlying R) ≅
      diagram (apexFunctor N.cone) :=
    (postIso _ _).symm ≪≫ eqToIso (congrArg diagram hf.symm) ≪≫ asIso (diagramMap E)
  have hi (n : SimplexCategory) : i₀.hom ≫ diagramMap (legMap N.cone N.over ⟨n⟩) ≫
      (postIso (nerveMap (level F n) ≫ toCAlg R) (TotalLoc.underlying R)).hom =
        Functor.whiskerRight (diagramMap (T.leg n)) _ := by
    obtain ⟨t⟩ := h ⟨n⟩
    refine diagramMap_triangle (TotalLoc.underlying R) hf (T.leg n) ?_ t
    exact (legMap_edge _ _ _).trans ((leg_comp _ _ _).trans
      (congrArg (((ihom (nerve S)).map (TotalLoc.underlying R)).app (.op ⦋1⦌))
        (legMap_edge T.cone T.over ⟨n⟩).symm))
  exact ⟨Functor.isoWhiskerRight i₀ (oneToDerived R) ≪≫ N.pointIso, fun n ↦
    cancel_middle _ N.pointIso _ _ _ ((Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg (fun k ↦ Functor.whiskerRight k (oneToDerived R)) (hi n)))⟩

/-- The natural isomorphism of `exists_comparison`. -/
def comparison (N : NormalizationFamily F) :
    diagram T.functor ⋙ algebraToDerived R ≅ (F ⋙ totalization R) ⋙ DerivedCategory.Q :=
  (T.exists_comparison N).choose

theorem comparison_projection (N : NormalizationFamily F) (n : SimplexCategory) :
    (T.comparison N).hom ≫ N.projection n = T.projection n :=
  (T.exists_comparison N).choose_spec n

/-- Paper: Complete I.1.6.4.3, p. 46. A morphism of `S` is sent to an equivalence of coherent
algebras exactly when it induces a quasi-isomorphism of normalized cochains. -/
theorem equivalence_iff (N : NormalizationFamily F) {s t : S} (f : s ⟶ t) :
    ((nerve.edgeMk f).map T.functor).IsEquivalence ↔
      QuasiIso ((totalization R).map (F.map f)) := by
  have := quasi_algebras (R := R)
  obtain ⟨i, -⟩ := T.exists_comparison N
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h : IsIso ((algebraToDerived R).map ((diagram T.functor).map f)) ↔
      QuasiIso ((totalization R).map (F.map f)) :=
    (NatIso.isIso_map_iff i f).trans (DerivedCategory.isIso_Q_map_iff_quasiIso _ _)
  have hd : IsIso ((algebraToDerived R).map ((diagram T.functor).map f)) ↔
      IsIso ((diagram T.functor).map f) :=
    isIso_iff_of_reflects_iso _ (algebraToDerived R)
  exact hd.symm.trans h

/-- Paper: Complete I.1.6.4.3, p. 46. At one object, normalized cochains at this object alone
identify the underlying complex. -/
theorem nonempty_iso (s : S) (N : NormalizationCone (F.obj s)) :
    Nonempty ((diagram T.functor ⋙ algebraToDerived R).obj s ≅
      DerivedCategory.Q.obj ((totalization R).obj (F.obj s))) := by
  have hT : join.inr _ _ ≫ (T.cone ≫ evalAt (nerveEquiv.symm s) _) ≫ TotalLoc.underlying R =
      nerveMap (deltaIndex ⋙ F.obj s) ≫ discreteUnderlying R := by
    rw [← Category.assoc, over_at T.over s]
    rfl
  obtain ⟨E, hE, -⟩ := exists_apex_comparison hT N.over N.isLimit
  have h₁ := (hE (T.underlying_at s)).isIso_homotopyCategoryHomMk
  have h₂ := N.point_equiv.isIso_homotopyCategoryHomMk
  have e : (diagram T.functor ⋙ mapHomotopyCategory (TotalLoc.underlying R)).obj s =
      HomotopyCategory.mk (apex ((T.cone ≫ evalAt (nerveEquiv.symm s) _) ≫
        TotalLoc.underlying R)) := by
    rw [apex_comp, apexFunctor_app]
    rfl
  exact ⟨(oneToDerived R).mapIso (eqToIso e ≪≫ asIso (homMk E) ≪≫ asIso (homMk N.point)) ≪≫
    (singletonIso R (TotalLoc.endpoint R).2).app _⟩

end TotalFamily

end Masullo.Complete.EInfinity.AlgebraTotalization
