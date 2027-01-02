module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Etale
public import Masullo.PartII.Chapter2.Globalisation.Restriction
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Normalized cochains of a left Kan extension

Paper: Complete Equation (II.2.3.1.1), p. 164. Let `F` be a diagram of cosimplicial modules on the
presentations `(U, V)`, let `M` be a presheaf of cosimplicial modules on the affine étale site, and
let `t` be a map from `F` to the restriction of `M`. The normalized cochains of `t` extend along the
unit of the left Kan extension to a map of complexes of presheaves `kanMap t`. It is an isomorphism
as soon as, for each `U`, every element of `M(U)` comes from a presentation of `U` and an element of
`F` that vanishes in `M(U)` vanishes on a larger presentation. Only finitely many codegeneracies
occur in a given degree, so the normalized submodules satisfy the same two conditions.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2

universe u

section Maps
variable {A : Type u} [CommRing A] {D : Type*} [Category* D]
  {F F' F'' : D ⥤ CosimplicialObject (ModuleCat.{u} A)}

/-- The normalized map on elements. -/
theorem normalizedMap_val (t : F ⟶ F') (n : ℕ) (c : D) (x : ((normalizedCochains F).X n).obj c) :
    ((((normalizedMap t).f n).app c).hom x).val = ((t.app c).app (.mk n)).hom x.val := by rfl

/-- Normalized cochains are functorial in the diagram. -/
theorem normalizedMap_comp (s : F ⟶ F') (t : F' ⟶ F'') :
    normalizedMap (s ≫ t) = normalizedMap s ≫ normalizedMap t :=
  HomologicalComplex.hom_ext _ _ fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem normalizedMap_id : normalizedMap (𝟙 F) = 𝟙 (normalizedCochains F) :=
  HomologicalComplex.hom_ext _ _ fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Maps

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "π" => Chart.toAffineEtale f
local notation "Adj" => Functor.lanAdjunction (Chart.toAffineEtale f) (ModuleCat A)
local notation "Lan" => (Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat A) ⥤ _)

variable {F : Masullo.PartII.Chapter2.Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {M : X.AffineEtaleᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} A)}
  (t : F ⟶ Chart.toAffineEtale f ⋙ M)

/-- The left Kan extension of the normalized cochains of a diagram on the presentations, in
nonnegative degrees. Its extension by zero is `affineComplexOf`. -/
@[expose] def kanCochains (F : Masullo.PartII.Chapter2.Chart f ⥤
    CosimplicialObject (ModuleCat.{u} A)) : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) ℕ :=
  ((Lan).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains F)

/-- The normalized cochains of `t`, in one degree, with values in the restriction of the normalized
cochains of `M`. -/
@[expose] def normalizedUnit (n : ℕ) :
    (normalizedCochains F).X n ⟶ π ⋙ (normalizedCochains M).X n := (normalizedMap t).f n

theorem normalizedUnit_d (n m : ℕ) : normalizedUnit t n ≫
      Functor.whiskerLeft π ((normalizedCochains M).d n m) =
    (normalizedCochains F).d n m ≫ normalizedUnit t m := by
  by_cases h : n + 1 = m
  · subst h
    have e := (normalizedMap t).comm n (n + 1)
    refine Eq.trans (congrArg (normalizedUnit t n ≫ ·) ?_) e
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    exact (normalizedCochains_d M (op c.U) n x).trans
      (normalizedCochains_d (π ⋙ M) c n x).symm
  · rw [(normalizedCochains M).shape _ _ h, (normalizedCochains F).shape _ _ h, zero_comp]
    exact comp_zero

/-- The map of complexes of presheaves from the left Kan extension of the normalized cochains of
`F` to the normalized cochains of `M`: in each degree the only map whose restriction along the unit
of the Kan extension is the normalized map of `t`. -/
@[expose] def kanMap : kanCochains F ⟶ normalizedCochains M where
  f n := ((Adj).homEquiv _ _).symm (normalizedUnit t n)
  comm' n m _ := by
    refine ((Adj).homEquiv _ _).injective ?_
    refine ((Adj).homEquiv_naturality_right _ _).trans ?_
    refine Eq.trans ?_ ((Adj).homEquiv_naturality_left _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact normalizedUnit_d t n m

/-- The Kan extension map restricts along the unit to the normalized map of `t`. -/
theorem kanMap_unit (n : ℕ) :
    (Adj).unit.app ((normalizedCochains F).X n) ≫ Functor.whiskerLeft π ((kanMap t).f n) =
      normalizedUnit t n :=
  ((Adj).homEquiv_unit _ _ _).symm.trans (((Adj).homEquiv _ _).apply_symm_apply _)

/-- The Kan extension map is determined by its restriction along the unit. -/
theorem kanMap_unique (g : kanCochains F ⟶ normalizedCochains M)
    (h : ∀ n, (Adj).unit.app ((normalizedCochains F).X n) ≫ Functor.whiskerLeft π (g.f n) =
      normalizedUnit t n) : g = kanMap t := by
  refine HomologicalComplex.hom_ext _ _ fun n => ((Adj).homEquiv _ _).injective ?_
  exact (((Adj).homEquiv_unit _ _ _).trans (h n)).trans
    (((Adj).homEquiv _ _).apply_symm_apply _).symm

/-- On elements coming from a presentation `(U, V)` the Kan extension map is `t`. -/
theorem kanMap_apply (n : ℕ) (c : ℭ) (x : ((normalizedCochains F).X n).obj c) :
    ((((kanMap t).f n).app (op c.U)).hom
      ((((Adj).unit.app ((normalizedCochains F).X n)).app c).hom x)).val =
      ((t.app c).app (.mk n)).hom x.val :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (kanMap_unit t n) c) x)

/-- The two conditions on a map `t` from `F` to the restriction of `M` which say that `M(U)` is the
filtered colimit of `F` over the generating sets of `U`. -/
structure FilteredUnit : Prop where
  /-- Every element of `M(U)` comes from a presentation containing a given one. -/
  lift : ∀ (U : X.AffineEtale) (a : SimplexCategory) (V : GeneratingSet f U)
    (z : (M.obj (op U)).obj a), ∃ (V' : GeneratingSet f U) (_ : V ⟶ V')
      (y : (F.obj ((GeneratingSet.toChart U).obj V')).obj a),
      ((t.app ((GeneratingSet.toChart U).obj V')).app a).hom y = z
  /-- An element which vanishes in `M(U)` vanishes on a larger presentation. -/
  zero : ∀ (U : X.AffineEtale) (a : SimplexCategory) (V : GeneratingSet f U)
    (y : (F.obj ((GeneratingSet.toChart U).obj V)).obj a),
      ((t.app ((GeneratingSet.toChart U).obj V)).app a).hom y = 0 →
      ∃ (V' : GeneratingSet f U) (g : V ⟶ V'),
        ((F.map ((GeneratingSet.toChart U).map g)).app a).hom y = 0

variable {t}

section Filtered
variable (U : X.AffineEtale)

local notation "J" => GeneratingSet.toChart (f := f) U

private theorem enlarge_comp {V V' V'' : GeneratingSet f U} (g : V ⟶ V') (h : V' ⟶ V'')
    (a : SimplexCategory) (y : (F.obj ((J).obj V)).obj a) :
    ((F.map ((J).map (g ≫ h))).app a).hom y =
      ((F.map ((J).map h)).app a).hom (((F.map ((J).map g)).app a).hom y) := by
  rw [Functor.map_comp, Functor.map_comp]
  rfl

private theorem enlarge_unit (t : F ⟶ Chart.toAffineEtale f ⋙ M) {V V' : GeneratingSet f U}
    (g : V ⟶ V') (a : SimplexCategory) (y : (F.obj ((J).obj V)).obj a) :
    ((t.app ((J).obj V')).app a).hom (((F.map ((J).map g)).app a).hom y) =
      ((t.app ((J).obj V)).app a).hom y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality ((J).map g)) a) y
  refine h.trans ?_
  have e : (M.map ((π).map ((J).map g))).app a = 𝟙 _ :=
    congrArg (NatTrans.app · a) (M.map_id (op U))
  exact ConcreteCategory.congr_hom e _

/-- Finitely many elements in various degrees which vanish in `M(U)` vanish on one larger
presentation. -/
private theorem finite_zero (ht : FilteredUnit t) {ι : Type} (s : Finset ι)
    {a : SimplexCategory} (b : ι → SimplexCategory) (θ : ∀ i, a ⟶ b i) (V : GeneratingSet f U)
    (y : (F.obj ((J).obj V)).obj a)
    (hy : ∀ i, ((M.obj (op U)).map (θ i)).hom (((t.app ((J).obj V)).app a).hom y) = 0) :
    ∃ (V' : GeneratingSet f U) (g : V ⟶ V'), ∀ i ∈ s,
      ((F.obj ((J).obj V')).map (θ i)).hom (((F.map ((J).map g)).app a).hom y) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨V, 𝟙 V, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨V₁, g, h₁⟩ := ih
    have hz : ((t.app ((J).obj V₁)).app (b i)).hom
        (((F.obj ((J).obj V₁)).map (θ i)).hom (((F.map ((J).map g)).app a).hom y)) = 0 := by
      refine (ConcreteCategory.congr_hom ((t.app ((J).obj V₁)).naturality (θ i)) _).trans ?_
      exact (congrArg ((M.obj (op U)).map (θ i)).hom (enlarge_unit U t g a y)).trans (hy i)
    obtain ⟨V₂, h, h₂⟩ := ht.zero U (b i) V₁ _ hz
    have hn (j : ι) : ((F.obj ((J).obj V₂)).map (θ j)).hom
        (((F.map ((J).map (g ≫ h))).app a).hom y) = ((F.map ((J).map h)).app (b j)).hom
          (((F.obj ((J).obj V₁)).map (θ j)).hom (((F.map ((J).map g)).app a).hom y)) := by
      rw [enlarge_comp]
      exact (ConcreteCategory.congr_hom ((F.map ((J).map h)).naturality (θ j)) _).symm
    refine ⟨V₂, g ≫ h, fun j hj => (hn j).trans ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h₂
    · rw [h₁ j hj, map_zero]

/-- Every normalized cochain of `M(U)` comes from a normalized cochain on a presentation. -/
private theorem normalized_lift (ht : FilteredUnit t) (n : ℕ) (V : GeneratingSet f U)
    (z : ((normalizedCochains M).X n).obj (op U)) :
    ∃ (V' : GeneratingSet f U) (y : ((normalizedCochains F).X n).obj ((J).obj V')),
      ((t.app ((J).obj V')).app (.mk n)).hom y.val = z.val := by
  obtain ⟨V₁, -, y, hy⟩ := ht.lift U (.mk n) V z.val
  cases n with
  | zero => exact ⟨V₁, ⟨y, Submodule.mem_top⟩, hy⟩
  | succ n =>
    have hz := (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ (M.obj (op U)) n
      z.val).mp z.property
    obtain ⟨V₂, g, h⟩ := finite_zero U ht Finset.univ (fun _ : Fin (n + 1) => .mk n)
      (fun i => SimplexCategory.σ i) V₁ y (fun i => by rw [hy]; exact hz i)
    refine ⟨V₂, ⟨((F.map ((J).map g)).app (.mk (n + 1))).hom y, ?_⟩,
      (enlarge_unit U t g _ y).trans hy⟩
    exact (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ _ n _).mpr
      fun i => h i (Finset.mem_univ i)

private theorem kan_bijective [Smooth f] (ht : FilteredUnit t) (n : ℕ) :
    Function.Bijective (((kanMap t).f n).app (op U)).hom := by
  have := generatingSet_isFiltered (f := f) U
  obtain ⟨V₀⟩ : Nonempty (GeneratingSet f U) := IsFiltered.nonempty
  obtain ⟨hc⟩ := generatingSetCocone_isColimit F n U
  have hs := Types.jointly_surjective _ (isColimitOfPreserves (forget (ModuleCat.{u} A)) hc)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨V, y, rfl⟩ := hs x
    let y : ((normalizedCochains F).X n).obj ((J).obj V) := y
    have h₀ : ((t.app ((J).obj V)).app (.mk n)).hom y.val = 0 :=
      (kanMap_apply t n ((J).obj V) y).symm.trans (congrArg Subtype.val hx)
    obtain ⟨V', g, hz⟩ := ht.zero U _ V y.val h₀
    have hy : (((normalizedCochains F).X n).map ((J).map g)).hom y = 0 := Subtype.ext hz
    have hw := ConcreteCategory.congr_hom ((generatingSetCocone F n U).w g) y
    exact hw.symm.trans ((congrArg ((generatingSetCocone F n U).ι.app V').hom hy).trans
      (map_zero _))
  · intro z
    obtain ⟨V, y, hy⟩ := normalized_lift U ht n V₀ z
    exact ⟨_, Subtype.ext ((kanMap_apply t n ((J).obj V) y).trans hy)⟩

end Filtered

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. Normalized cochains commute with the filtered
colimits over the generating sets: the Kan extension map is an isomorphism of complexes of
presheaves. -/
theorem kanMap_isIso [Smooth f] (ht : FilteredUnit t) : IsIso (kanMap t) := by
  have (n : ℕ) : IsIso ((kanMap t).f n) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun U =>
      (ConcreteCategory.isIso_iff_bijective _).mpr (kan_bijective U.unop ht n)
  exact HomologicalComplex.Hom.isIso_of_components _

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
