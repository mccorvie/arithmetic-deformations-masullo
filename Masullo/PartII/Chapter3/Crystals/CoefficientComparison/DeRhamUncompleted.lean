module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparisonUncompleted
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.Connection

import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Imports
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! # De Rham comparison with completed coefficients

Complete II.3.4.1.4, p. 184, `2:cor:crystal-coeff`. The coefficient limit is taken
on the factorial site. On the special fibre we use the affine basis of the small
étale site, including its non-open étale maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.UncompletedCoefficientComparison

open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.PartII.Chapter2 CompletionBridge
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "A₀" => A ⧸ G.I
local notation "Site" => EtaleChart f N k
local notation "Crystals" => ObjectProperty.FullSubcategory (IsCompletedCrystal f N k)
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "EtSite" => Scheme.AffineEtale.topology X

section Coefficients

local notation "Levels" => (ℕ+ᵒᵈ)ᵒᵖ
local notation "J" => EtaleChart.topology f N k

/-- The action of the original ring on the coefficient system. The positive
power index here is written as the opposite of the reduction order. -/
@[expose] def coefficientAction : Foundations.ChartSite.ScalarAction A
    (siteQuotients f N k ⋙ forget₂ CommRingCat RingCat) where
  hom i := crystalCoefficientScalars f N k (op (i.unop.1, OrderDual.ofDual i.unop.2.unop))
  map {i j} g := by
    apply RingHom.ext
    intro a
    exact congrArg (Ideal.Quotient.mk _)
      (RingHom.congr_fun ((EtaleChart.scalarAction f N k).map g.unop.1.op) a)

/-- The underlying presheaves of A-modules, including the transition maps in m. -/
@[expose] def finiteCoefficientPresheaves :
    Crystals × Levelsᵒᵖ ⥤ Siteᵒᵖ ⥤ ModuleCat.{u} A :=
  Functor.uncurry.obj ((IsCompletedCrystal f N k).ι ⋙
    (coefficientAction f N k).presheaf ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (CategoryTheory.Prod.swap Levelsᵒᵖ Siteᵒᵖ ⋙ (prodOpEquiv Site Levels).inverse) ⋙ Functor.curry)

/-- At each positive power the module presheaf is a sheaf by the crystal hypothesis. -/
theorem finiteCoefficient_isSheaf (p : Crystals × Levelsᵒᵖ) :
    Presheaf.IsSheaf J ((finiteCoefficientPresheaves f N k).obj p) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
    (p.1.property.2 (OrderDual.ofDual p.2.unop.unop))

/-- Paper: Complete Definition II.3.4.1.1, p. 182. The sheaf ℱ is the inverse
limit of the ℱₘ on the factorial site, retaining the original A-action. -/
@[expose] def completedCoefficientSheaf : Crystals ⥤ Sheaf J (ModuleCat.{u} A) :=
  Functor.curry.obj (ObjectProperty.lift (Presheaf.IsSheaf J)
    (finiteCoefficientPresheaves f N k) (finiteCoefficient_isSheaf f N k)) ⋙ lim

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Derived sections of the
completed coefficient sheaf followed by derived extension of scalars to A₀. -/
@[expose] def reducedCrystalSections : Crystals ⥤ DerivedCategory (ModuleCat.{u} A₀) :=
  completedCoefficientSheaf f N k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
    derivedGlobalSections A J ⋙ reduceToBase G.I

end Coefficients

section Differential

open KaehlerDifferential
open Crystalline (leftWedge)
open exteriorPower (ιMulti)
open Stacks.DeRham.DifferentialDescent (sourceDeRham)

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  {M V P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup P]

-- Scalars in the spanning set of forms may be absorbed in the coefficient.
private theorem dru346_tensor_ext {ι : Type u} (s : ι → V)
    (hs : Submodule.span R (Set.range s) = ⊤)
    (g h : M ⊗[R] V →+ P)
    (he : ∀ x i, g (x ⊗ₜ[R] s i) = h (x ⊗ₜ[R] s i)) : g = h := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m v =>
    have hv : v ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction generalizing m with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact he m i
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul a v _ hv => rw [← TensorProduct.smul_tmul, hv]

private theorem dru346_d_closed (j : ℕ) (t : Fin j → R) :
    deRhamDifferential (A := S) j (ιMulti R j (fun i => D S R (t i))) = 0 := by
  have h := deRhamDifferential_smul_ιMulti_D (A := S) (B := R) j (Fin.cons 1 t)
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul] at h
  rw [h]
  exact (ιMulti R (j+1)).map_coord_zero (i := 0) (by
    rw [Fin.cons_zero, Derivation.map_one_eq_zero])

private theorem dru346_on_forms (c : TauCeti.ModuleConnection (D S R) M) (j : ℕ)
    (d : M ⊗[R] (⋀[R]^j Ω[R⁄S]) →+ M ⊗[R] (⋀[R]^(j+1) Ω[R⁄S]))
    (hd : ∀ t : Fin j → R, ∃ w : M ⊗[R] Ω[R⁄S] →+ M ⊗[R] (⋀[R]^(j+1) Ω[R⁄S]),
      (∀ v b, w (v ⊗ₜ[R] D S R b) =
        v ⊗ₜ[R] ιMulti R (j+1) (fun i => D S R ((Fin.cons b t : Fin (j+1) → R) i))) ∧
      ∀ v, d (v ⊗ₜ[R] ιMulti R j (fun i => D S R (t i))) = w (c v))
    (v : M) (ω : ⋀[R]^j Ω[R⁄S]) :
    d (v ⊗ₜ[R] ω) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip ω) (c v) +
        v ⊗ₜ[R] deRhamDifferential (A := S) j ω := by
  let δ := Crystalline.connectionFormAddMap (LinearMap.id (R := R) (M := Ω[R⁄S]))
    (sourceDeRham S R).d Function.surjective_id (sourceDeRham S R).gen
    (M := M) ⟨c.toAddMonoidHom, c.leibniz⟩ j
  have hδ (m : M) (x : ⋀[R]^j Ω[R⁄S]) : δ (m ⊗ₜ[R] x) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip x) (c m) +
        m ⊗ₜ[R] deRhamDifferential (A := S) j x := by rfl
  suffices d = δ by rw [this, hδ]
  apply dru346_tensor_ext _ (Crystalline.span_range_ιMulti_eq_top (D S R)
    (span_range_derivation S R) j)
  intro m t
  obtain ⟨w, hw, h⟩ := hd t
  rw [h, hδ, dru346_d_closed, TensorProduct.tmul_zero, add_zero]
  let a := ιMulti R j (fun i => D S R (t i))
  suffices w = (TensorProduct.map (LinearMap.id (M := M))
      ((leftWedge j).flip a)).toAddMonoidHom by exact DFunLike.congr_fun this _
  apply dru346_tensor_ext _ (span_range_derivation S R)
  intro x b
  rw [hw, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
  congr 2
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On every affine étale object,
the rule on exact monomials gives the printed formula for arbitrary forms,
with the one-form of the connection on the left. -/
theorem etaleDR_differential {E : EtaleMIC f} (T : EtaleDR f E)
    (U : X.AffineEtale) (j : ℕ) :
    letI := (chartScalars f U).toAlgebra
    ∀ (v : fiber E.M U) (ω : ⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]),
    T.s U (j+1) ((T.K.d j (j+1)).hom.app (op U)
      ((T.s U j).symm (v ⊗ₜ[U.left.unop] ω))) =
      TensorProduct.map LinearMap.id ((leftWedge j).flip ω) (E.D U v) +
        v ⊗ₜ[U.left.unop] deRhamDifferential (A := A₀) j ω := by
  let := (chartScalars f U).toAlgebra
  let d := (T.s U (j+1)).toAddMonoidHom.comp
    (((T.K.d j (j+1)).hom.app (op U)).hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom)
  apply dru346_on_forms (E.D U) j d
  intro t
  obtain ⟨w, hw, h⟩ := T.differential U j t
  exact ⟨(T.s U (j+1)).toAddMonoidHom.comp w, hw, fun m => congrArg (T.s U (j+1)) (h m)⟩

end Differential

section Realization

variable [Smooth f]

local notation "Zar" => zariskiToEtale X

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Étale realization of the special
fibre bundles. On affine opens the identifications respect restriction, take
each coefficient map to the original sheaf map, and intertwine the connections
under the change of differentials sending each d t to d t. On the whole
étale basis the modules are cartesian and all coefficient maps horizontal. -/
structure EtaleRealization where
  obj (M : Bundles) : EtaleMIC f
  map {M L : Bundles} (b : M ⟶ L) : (obj M).M ⟶ (obj L).M
  map_id (M : Bundles) : map (𝟙 M) = 𝟙 (obj M).M
  map_comp {M L P : Bundles} (b : M ⟶ L) (a : L ⟶ P) : map (b ≫ a) = map b ≫ map a
  horizontal {M L : Bundles} (b : M ⟶ L) (U : X.AffineEtale) :
    letI := (chartScalars f U).toAlgebra
    ((obj M).D U).IsHorizontal ((obj L).D U) ((map b).app (op U)).hom
  sections (M : Bundles) (U : X.AffineZariskiSite) :
    M.sheaf.val.obj (op U.toOpens) ≃+ fiber (obj M).M ((Zar).obj U)
  scalar (M : Bundles) (U : X.AffineZariskiSite) (a : Γ(X, U.toOpens))
      (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M U (a • v) = (show ((Zar).obj U).left.unop from a) • sections M U v
  restrict (M : Bundles) {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M V (M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      (obj M).M.map ((Zar).map g).op (sections M U v)
  naturality {M L : Bundles} (b : M ⟶ L) (U : X.AffineZariskiSite)
      (v : M.sheaf.val.obj (op U.toOpens)) :
    sections L U (b.val.app U.toOpens v) = (map b).app (op ((Zar).obj U)) (sections M U v)
  connection (M : Bundles) (c : GlobalCris.Chart (uncompletedSituation f)) :
    let U : X.AffineZariskiSite := c.U
    let W := (Zar).obj U
    letI := (chartScalars f W).toAlgebra
    ∃ e : c.sections M.sheaf ⊗[c.base.R] KaehlerDifferential c.A c.base.R ≃+
        fiber (obj M).M W ⊗[W.left.unop] KaehlerDifferential A₀ W.left.unop,
      (∀ v t, e (v ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t) =
        sections M U v ⊗ₜ[W.left.unop] KaehlerDifferential.D A₀ W.left.unop t) ∧
      ∀ v, e (M.conn.nabla c v) = (obj M).D W (sections M U v)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Pullback to étale charts
extends the module with connection and its horizontal morphisms. -/
theorem etaleRealization_nonempty : Nonempty (EtaleRealization f N) := by
  obtain ⟨R⟩ := Realization.etaleObjects_nonempty f N
  let m {M L : Bundles} (b : M ⟶ L) := (R.lift b).choose
  have hm {M L : Bundles} (b : M ⟶ L) := (R.lift b).choose_spec.1
  refine ⟨{ obj := R.obj, map := m, map_id := ?_, map_comp := ?_,
            horizontal := fun b => R.horizontal b (m b) (hm b),
            sections := R.sections, scalar := R.scalar,
            restrict := R.restrict, naturality := hm, connection := R.connection }⟩
  · intro M
    exact ((R.lift (𝟙 M)).choose_spec.2 _ (fun _ _ => rfl)).symm
  · intro M L P b a
    symm
    apply (R.lift (b ≫ a)).choose_spec.2
    intro U v
    exact (hm a U (b.val.app U.toOpens v)).trans
      (congrArg ((m a).app (op ((Zar).obj U))) (hm b U v))

end Realization

section EtaleForms

open KaehlerDifferential
open exteriorPower (ιMulti)
open scoped MonoidalCategory
open Stacks.DeRham.DifferentialDescent (sourceDeRham)

local notation "O" => affineEtaleRings X

-- Pull back ordinary relative forms before tensoring with the coefficient.
private def dru353_forms (U : X.AffineEtale) (j : ℕ) : ModuleCat.{u} U.left.unop :=
  letI := (chartScalars f U).toAlgebra
  ModuleCat.of U.left.unop (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀])

private def dru353_pull {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ) :
    dru353_forms f U j ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (dru353_forms f V j) :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  letI := g.left.unop.hom.toAlgebra
  letI : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  let l := mapExteriorPower A₀ U.left.unop V.left.unop j
  ConcreteCategory.ofHom (C := ModuleCat.{u} U.left.unop) (X := dru353_forms f U j)
    (Y := (ModuleCat.restrictScalars g.left.unop.hom).obj (dru353_forms f V j))
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun a x =>
        (l.map_smul a x).trans (algebraMap_smul V.left.unop a (l x)).symm }

private def dru353_exact (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop) :
    dru353_forms f U j :=
  letI := (chartScalars f U).toAlgebra
  ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))

private theorem dru353_pull_exact {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (t : Fin j → U.left.unop) :
    dru353_pull f g j (dru353_exact f U t) =
      dru353_exact f V (fun i => g.left.unop (t i)) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let := g.left.unop.hom.toAlgebra
  have : IsScalarTower A₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  exact (mapExteriorPower_ιMulti A₀ U.left.unop V.left.unop j
    (fun i => D A₀ U.left.unop (t i))).trans
    (congrArg (ιMulti V.left.unop j) (funext fun i => map_D A₀ A₀ U.left.unop V.left.unop (t i)))

private theorem dru353_forms_ext (U : X.AffineEtale) (j : ℕ)
    {P : ModuleCat.{u} U.left.unop} (a b : dru353_forms f U j ⟶ P)
    (h : ∀ t : Fin j → U.left.unop, a (dru353_exact f U t) = b (dru353_exact f U t)) :
    a = b := by
  let := (chartScalars f U).toAlgebra
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (Crystalline.span_range_ιMulti_eq_top (D A₀ U.left.unop)
    (span_range_derivation _ _) j) (by rintro _ ⟨t, rfl⟩; exact h t)

private def dru353_omega (j : ℕ) : PresheafOfModulesOfCommRing.{u} O :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => dru353_forms f U.unop j)
    (fun g => dru353_pull f g.unop j)
    (fun U => dru353_forms_ext f U.unop j _ _ (fun t => dru353_pull_exact f (𝟙 U.unop) j t))
    (fun {U _ _} g h => dru353_forms_ext f U.unop j _ _ (fun t =>
      (dru353_pull_exact f (h.unop ≫ g.unop) j t).trans
        ((congrArg (dru353_pull f h.unop j) (dru353_pull_exact f g.unop j t)).trans
          (dru353_pull_exact f h.unop j _)).symm))

private theorem dru353_cart [Smooth f] (j : ℕ) : FiniteCartesian (O) (dru353_omega f j) := by
  refine ⟨fun U => ?_, fun {U V} g => ?_⟩
  · let := (chartScalars f U.unop).toAlgebra
    have : Algebra.Smooth A₀ U.unop.left.unop := etaleAlgebra_smooth f U.unop
    have : Module.Projective U.unop.left.unop Ω[U.unop.left.unop⁄A₀] :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    exact ⟨inferInstanceAs (Module.Finite U.unop.left.unop
      (⋀[U.unop.left.unop]^j Ω[U.unop.left.unop⁄A₀])), inferInstanceAs
      (Module.Projective U.unop.left.unop (⋀[U.unop.left.unop]^j Ω[U.unop.left.unop⁄A₀]))⟩
  · let := (chartScalars f U.unop).toAlgebra
    let := (chartScalars f V.unop).toAlgebra
    let := g.unop.left.unop.hom.toAlgebra
    have : IsScalarTower A₀ U.unop.left.unop V.unop.left.unop :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (RingHom.congr_fun (chartScalars_comp f g.unop) a).symm
    have h : Etale ((Scheme.AffineEtale.Spec X).map g.unop).left := inferInstance
    have he : g.unop.left.unop.hom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.unop.left.unop)).mp h
    have := he.toAlgebra
    have hb := DeRhamBaseChange.isBaseChange_exteriorPower
      (isBaseChange_of_formallyEtale A₀ U.unop.left.unop V.unop.left.unop) _
      (mapExteriorPower_ιMulti A₀ U.unop.left.unop V.unop.left.unop j)
    let e : (ModuleCat.extendScalars ((O).map g).hom).obj ((dru353_omega f j).obj U) ≅
        (dru353_omega f j).obj V := hb.equiv.toModuleIso
    have eq : chartPullback (O) (dru353_omega f j) g = e.hom := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      have hx := chartPullback_one_tmul (O) (dru353_omega f j) g x
      rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
      exact hx.trans ((hb.equiv_tmul 1 x).trans (one_smul _ _)).symm
    rw [eq]
    infer_instance

variable (E : EtaleMIC f)

private def dru353_row [Smooth f] (j : ℕ) : Sheaf EtSite (ModuleCat.{u} A₀) := by
  let M : PresheafOfModulesOfCommRing.{u} O := E.M ⊗ dru353_omega f j
  have hc : FiniteCartesian (O) M := finiteCartesian_tensor _ E.cart (dru353_cart f j)
  let φ : Foundations.ChartSite.ScalarAction A₀ ((O) ⋙ forget₂ _ RingCat) :=
    { hom := fun U => chartScalars f U.unop
      map := fun g => chartScalars_comp f g.unop }
  refine ⟨φ.presheaf.obj M, Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{u} A₀) AddCommGrpCat.{u}) ?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun _ S hS => projective_sheafFor M hc S (affineEtaleRings_isSheaf X S hS)

variable [Smooth f]

private def dru353_monomial (U : X.AffineEtale) {j : ℕ} (v : fiber E.M U)
    (t : Fin j → U.left.unop) : (dru353_row f E j).obj.obj (op U) :=
  monoForm f E U v t

private theorem dru353_res {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (v : fiber E.M U) (t : Fin j → U.left.unop) :
    (dru353_row f E j).obj.map g.op (dru353_monomial f E U v t) =
      dru353_monomial f E V (E.M.map g.op v) (fun i => g.left.unop (t i)) := by
  let := (chartScalars f V).toAlgebra
  exact congrArg (fun ω : dru353_forms f V j =>
    (show fiber E.M V from E.M.map g.op v) ⊗ₜ[V.left.unop]
      (show ⋀[V.left.unop]^j Ω[V.left.unop⁄A₀] from ω)) (dru353_pull_exact f g j t)

private def dru353_d (U : X.AffineEtale) (j : ℕ) :
    (dru353_row f E j).obj.obj (op U) ⟶ (dru353_row f E (j+1)).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  ConcreteCategory.ofHom (C := ModuleCat.{u} A₀) (X := (dru353_row f E j).obj.obj (op U))
    (Y := (dru353_row f E (j+1)).obj.obj (op U))
    (Crystalline.connectionFormLinearMap
      (LinearMap.id (R := U.left.unop) (M := Ω[U.left.unop⁄A₀])) (sourceDeRham A₀ U.left.unop).d
      Function.surjective_id (sourceDeRham A₀ U.left.unop).gen (M := fiber E.M U)
      ⟨(E.D U).toAddMonoidHom, (E.D U).leibniz⟩ j)

private def dru353_w (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    fiber E.M U ⊗[U.left.unop] Ω[U.left.unop⁄A₀] →+
      (dru353_row f E (j+1)).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  (TensorProduct.map (LinearMap.id (M := fiber E.M U))
    ((Crystalline.leftWedge j).flip (ιMulti U.left.unop j
      (fun i => D A₀ U.left.unop (t i))))).toAddMonoidHom

private theorem dru353_w_apply (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop)
    (v : fiber E.M U) (b : U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    dru353_w f E U t (v ⊗ₜ[U.left.unop] D A₀ U.left.unop b) =
      dru353_monomial f E U v (Fin.cons b t) := by
  let := (chartScalars f U).toAlgebra
  have he : (Crystalline.leftWedge j).flip
      (ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))) (D A₀ U.left.unop b) =
      ιMulti U.left.unop (j+1) (fun i => D A₀ U.left.unop ((Fin.cons b t : Fin (j+1) → _) i)) := by
    rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
    apply congrArg
    funext i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  exact congrArg (fun a => v ⊗ₜ[U.left.unop] a) he

private theorem dru353_d_apply (U : X.AffineEtale) {j : ℕ} (t : Fin j → U.left.unop)
    (v : fiber E.M U) :
    dru353_d f E U j (dru353_monomial f E U v t) = dru353_w f E U t (E.D U v) := by
  let := (chartScalars f U).toAlgebra
  let ω := ιMulti U.left.unop j (fun i => D A₀ U.left.unop (t i))
  let a := TensorProduct.map LinearMap.id ((Crystalline.leftWedge j).flip ω) (E.D U v)
  have e : a + v ⊗ₜ[U.left.unop] deRhamDifferential (A := A₀) j ω = a := by
    rw [dru346_d_closed, TensorProduct.tmul_zero, add_zero]
  exact e

private theorem dru353_ext (U : X.AffineEtale) (j : ℕ) {P : ModuleCat.{u} A₀}
    (a b : (dru353_row f E j).obj.obj (op U) ⟶ P)
    (h : ∀ (v : fiber E.M U) (t : Fin j → U.left.unop),
      a (dru353_monomial f E U v t) = b (dru353_monomial f E U v t)) : a = b := by
  let := (chartScalars f U).toAlgebra
  have e := dru346_tensor_ext (M := fiber E.M U) _ (Crystalline.span_range_ιMulti_eq_top
    (D A₀ U.left.unop) (span_range_derivation _ _) j)
    a.hom.toAddMonoidHom b.hom.toAddMonoidHom h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun e v

private theorem dru353_comm {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ) :
    (dru353_row f E j).obj.map g.op ≫ dru353_d f E V j =
      dru353_d f E U j ≫ (dru353_row f E (j+1)).obj.map g.op := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  apply dru353_ext f E U j
  intro v t
  obtain ⟨e, he, hn⟩ := E.natural g
  let t' : Fin j → V.left.unop := fun i => g.left.unop (t i)
  let r := ((dru353_row f E (j+1)).obj.map g.op).hom.toAddMonoidHom
  have h : (dru353_w f E V t').comp e = r.comp (dru353_w f E U t) := by
    apply dru346_tensor_ext _ (span_range_derivation A₀ U.left.unop)
    intro m b
    let y : fiber E.M V := E.M.map g.op m
    have ht : (Fin.cons (g.left.unop b) t' : Fin (j+1) → V.left.unop) =
        fun i => g.left.unop ((Fin.cons b t : Fin (j+1) → U.left.unop) i) := by
      funext i
      cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, t']
    refine (congrArg (dru353_w f E V t') (he m b)).trans ?_
    refine (dru353_w_apply f E V t' y (g.left.unop b)).trans ?_
    refine (congrArg (dru353_monomial f E V (j := j+1) y) ht).trans ?_
    refine (dru353_res f E g (j+1) m (Fin.cons b t)).symm.trans ?_
    exact congrArg r (dru353_w_apply f E U t m b).symm
  refine (congrArg (dru353_d f E V j) (dru353_res f E g j v t)).trans ?_
  refine (dru353_d_apply f E V t' (E.M.map g.op v)).trans ?_
  refine (congrArg (dru353_w f E V t') (hn v).symm).trans ?_
  refine (DFunLike.congr_fun h (E.D U v)).trans ?_
  exact congrArg r (dru353_d_apply f E U t v).symm

private def dru353_diff (j : ℕ) : dru353_row f E j ⟶ dru353_row f E (j+1) :=
  ObjectProperty.homMk
    { app := fun U => dru353_d f E U.unop j
      naturality := fun _ _ g => dru353_comm f E g.unop j }

-- Pair off the two possible orders of differentiation, including in characteristic two.
private theorem dru353_cancel {M : Type*} [AddCommGroup M] {d : ℕ}
    (a : Fin d → Fin d → M) (hdiag : ∀ i, a i i = 0) (hsym : ∀ i j, a i j + a j i = 0) :
    ∑ i : Fin d, ∑ j : Fin d, a i j = 0 := by
  induction d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hsplit : ∀ i : Fin n, ∑ j : Fin (n + 1), a i.succ j =
        a i.succ 0 + ∑ j : Fin n, a i.succ j.succ := fun i ↦ Fin.sum_univ_succ _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, hdiag 0, zero_add]
    have hrest : ∑ i : Fin n, ∑ j : Fin n, a i.succ j.succ = 0 :=
      ih (fun i j ↦ a i.succ j.succ) (fun i ↦ hdiag i.succ) (fun i j ↦ hsym i.succ j.succ)
    rw [hrest, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hsym 0 i.succ

private theorem dru353_pair (U : X.AffineEtale) (j : ℕ) (v : fiber E.M U)
    (t : Fin j → U.left.unop) (a b : U.left.unop) :
    let p := fun x y : U.left.unop => dru353_monomial f E U v (j := j+2) (Fin.cons x (Fin.cons y t))
    p a a = 0 ∧ p a b + p b a = 0 := by
  let := (chartScalars f U).toAlgebra
  let z (x y : U.left.unop) : Fin (j+2) → Ω[U.left.unop⁄A₀] :=
    fun i => D A₀ U.left.unop ((Fin.cons x (Fin.cons y t) : Fin (j+2) → U.left.unop) i)
  let m := ιMulti U.left.unop (j+2) (M := Ω[U.left.unop⁄A₀])
  have h0 : m (z a a) = 0 := m.map_eq_zero_of_eq _ (i := 0) (j := 1) (by
    simp only [z, Fin.cons_zero, Fin.cons_one]) Fin.zero_ne_one
  have hs : z a b = (z b a) ∘ Equiv.swap (0 : Fin (j+2)) 1 := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Equiv.swap_apply_left, z, Fin.cons_zero, Fin.cons_one]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.succ_zero_eq_one, Function.comp_apply, Equiv.swap_apply_right,
          z, Fin.cons_zero, Fin.cons_one]
      | succ i =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (Fin.succ_succ_ne_one _)]
        simp only [z, Fin.cons_succ]
  have h1 : m (z a b) + m (z b a) = 0 := by
    rw [hs, m.map_swap _ (Fin.zero_ne_one : (0 : Fin (j+2)) ≠ 1), neg_add_cancel]
  exact ⟨(congrArg (fun ω => v ⊗ₜ[U.left.unop] ω) h0).trans (TensorProduct.tmul_zero _ _),
    (TensorProduct.tmul_add _ _ _).symm.trans
      ((congrArg (fun ω => v ⊗ₜ[U.left.unop] ω) h1).trans (TensorProduct.tmul_zero _ _))⟩

private theorem dru353_square_frame (U : X.AffineEtale) (j : ℕ)
    (d : ℕ) (u : Fin d → U.left.unop)
    (hu : letI := (chartScalars f U).toAlgebra
          letI := (MvPolynomial.aeval (R := A₀) u).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A₀) U.left.unop) :
    dru353_d f E U j ≫ dru353_d f E U (j+1) = 0 := by
  let := (chartScalars f U).toAlgebra
  obtain ⟨θ, hθ, hc, -⟩ := E.flatPD U d u hu
  apply dru353_ext f E U j
  intro v t
  have hd {k : ℕ} (w : fiber E.M U) (r : Fin k → U.left.unop) :
      dru353_d f E U k (dru353_monomial f E U w r) =
        ∑ i, dru353_monomial f E U (θ i w) (j := k+1) (Fin.cons (u i) r) := by
    rw [dru353_d_apply, hθ w, map_sum]
    exact Finset.sum_congr rfl fun i _ => dru353_w_apply f E U r _ _
  let y (i : Fin d) := dru353_monomial f E U (θ i v) (j := j+1) (Fin.cons (u i) t)
  refine (congrArg (dru353_d f E U (j+1)) (hd v t)).trans
    ((map_sum (dru353_d f E U (j+1)).hom y Finset.univ).trans ?_)
  refine (Finset.sum_congr rfl (fun i _ => hd (θ i v) (k := j+1) (Fin.cons (u i) t))).trans ?_
  refine dru353_cancel (fun i l => dru353_monomial f E U (θ l (θ i v))
    (j := j+2) (Fin.cons (u l) (Fin.cons (u i) t))) (fun i =>
      (dru353_pair f E U j _ t (u i) (u i)).1) ?_
  intro i l
  rw [hc i l v]
  exact (dru353_pair f E U j _ t (u l) (u i)).2

-- Standard smooth principal opens suffice to test the vanishing of a sheaf map.
private theorem dru353_local {P Q : Sheaf EtSite (ModuleCat.{u} A₀)} (q : P ⟶ Q)
    (h : ∀ U : X.AffineEtale, (chartScalars f U).IsStandardSmooth → q.hom.app (op U) = 0) :
    q = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  let W := U.unop
  let S : Sieve W :=
    { arrows := fun V g => q.hom.app (op W) ≫ Q.obj.map g.op = 0
      downward_closed := by
        intro V T g hg i
        rw [op_comp, Q.obj.map_comp, ← Category.assoc, hg, zero_comp] }
  have hs : S ∈ Scheme.AffineEtale.topology X W := by
    apply (EtaleChart.mem_affineEtale_topology W S).mpr
    intro x
    let := (chartScalars f W).toAlgebra
    have : Algebra.Smooth A₀ W.left.unop := etaleAlgebra_smooth f W
    obtain ⟨s, hspan, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A₀ W.left.unop
    obtain ⟨r, hr, hx⟩ : ∃ r ∈ s, r ∉ x.asIdeal := by
      by_contra! hn
      exact x.isPrime.ne_top (top_unique (hspan.ge.trans (Ideal.span_le.mpr hn)))
    let p := CommRingCat.ofHom (algebraMap W.left.unop (Localization.Away r))
    have : Etale W.hom := W.prop
    let V := Scheme.AffineEtale.mk (Spec.map p ≫ W.hom)
    let i : V ⟶ W := MorphismProperty.CostructuredArrow.homMk p.op trivial rfl
    have he : (chartScalars f V).IsStandardSmooth := by
      rw [← chartScalars_comp f i]
      exact RingHom.isStandardSmooth_algebraMap.mpr (hstd r hr)
    refine ⟨V, i, (q.hom.naturality i.op).symm.trans ?_,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hx⟩
    rw [h V he, comp_zero]
  refine Q.property.hom_ext ⟨S, hs⟩ (q.hom.app (op W)) 0 ?_
  rintro ⟨V, i, hi⟩
  exact Eq.trans hi zero_comp.symm

private theorem dru353_square (j : ℕ) : dru353_diff f E j ≫ dru353_diff f E (j+1) = 0 := by
  apply dru353_local f
  intro U hu
  let := (chartScalars f U).toAlgebra
  obtain ⟨d, φ, hφ, he⟩ := hu.exists_etale_mvPolynomial
  let t : Fin d → U.left.unop := fun i => φ (MvPolynomial.X i)
  have e : (MvPolynomial.aeval (R := A₀) t).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (MvPolynomial.aeval_C (R := A₀) t a).trans (RingHom.congr_fun hφ a).symm
    · intro i
      exact MvPolynomial.aeval_X (R := A₀) t i
  apply dru353_square_frame f E U j d t
  have ht : (MvPolynomial.aeval (R := A₀) t).toRingHom.Etale := e.symm ▸ he
  exact ht.toAlgebra

end EtaleForms

section
-- Keep the concrete rows available for the acyclicity calculation below.
private def concreteDR [Smooth f] (E : EtaleMIC f) : EtaleDR f E := by
  let K := CochainComplex.of (dru353_row f E) (dru353_diff f E) (dru353_square f E)
  refine { K := K, s := fun U j => AddEquiv.refl ((dru353_row f E j).obj.obj (op U)),
            scalar := fun _ _ _ _ => rfl, res := fun g j v t => dru353_res f E g j v t,
            differential := ?_ }
  intro U j t
  let := (chartScalars f U).toAlgebra
  refine ⟨dru353_w f E U t, dru353_w_apply f E U t, fun v => ?_⟩
  have h : K.d j (j+1) = dru353_diff f E j := CochainComplex.of_d _ _ _
  exact (congrArg (fun a : dru353_row f E j ⟶ dru353_row f E (j+1) =>
    a.hom.app (op U) (monoForm f E U v t)) h).trans (dru353_d_apply f E U t v)

end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Existence of the complex of
étale sheaves with the prescribed sections, restrictions and differential. -/
theorem etaleDR_nonempty [Smooth f] (E : EtaleMIC f) : Nonempty (EtaleDR f E) := by
  exact ⟨concreteDR f E⟩

section Maps

variable {f} {E E' : EtaleMIC f} (T : EtaleDR f E) (T' : EtaleDR f E') (b : E.M ⟶ E'.M)

-- Equality on étale sections is detected by the monomials v ⊗ dt₁ ∧ ⋯ ∧ dtⱼ.
private theorem dru346_ext (U : X.AffineEtale) (j : ℕ) {P : ModuleCat.{u} A₀}
    (g h : (T.K.X j).obj.obj (op U) ⟶ P)
    (he : ∀ (v : fiber E.M U) (t : Fin j → U.left.unop),
      g ((T.s U j).symm (monoForm f E U v t)) = h ((T.s U j).symm (monoForm f E U v t))) :
    g = h := by
  let := (chartScalars f U).toAlgebra
  have eq := dru346_tensor_ext _ (Crystalline.span_range_ιMulti_eq_top
    (KaehlerDifferential.D A₀ U.left.unop) (KaehlerDifferential.span_range_derivation _ _) j)
    (g.hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom)
    (h.hom.toAddMonoidHom.comp (T.s U j).symm.toAddMonoidHom) he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (T.s U j).symm.surjective x
  exact DFunLike.congr_fun eq y

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Extension of a coefficient
map by the identity on the exterior power, in étale sections. -/
@[expose] def formMapApp (U : X.AffineEtale) (j : ℕ) :
    (T.K.X j).obj.obj (op U) ⟶ (T'.K.X j).obj.obj (op U) :=
  letI := (chartScalars f U).toAlgebra
  let φ : fiber E.M U →ₗ[U.left.unop] fiber E'.M U := (b.app (op U)).hom
  let l := φ.rTensor (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀])
  ModuleCat.ofHom
    { toFun := fun x => (T'.s U j).symm (l (T.s U j x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun a x => by
        apply (T'.s U j).injective
        rw [RingHom.id_apply, T'.scalar, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          T.scalar, map_smul] }

/-- In tensor coordinates the map is the given coefficient map tensored with the identity. -/
theorem formMapApp_sections (U : X.AffineEtale) (j : ℕ) :
    letI := (chartScalars f U).toAlgebra
    ∀ x, T'.s U j (formMapApp T T' b U j x) =
      (show fiber E.M U →ₗ[U.left.unop] fiber E'.M U from (b.app (op U)).hom).rTensor
        (⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]) (T.s U j x) :=
  fun _ => AddEquiv.apply_symm_apply _ _

private theorem dru346_mono (U : X.AffineEtale) (j : ℕ) (v : fiber E.M U)
    (t : Fin j → U.left.unop) :
    formMapApp T T' b U j ((T.s U j).symm (monoForm f E U v t)) =
      (T'.s U j).symm (monoForm f E' U (b.app (op U) v) t) := by
  apply (T'.s U j).injective
  rw [formMapApp_sections, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

private theorem dru346_res {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ)
    (v : fiber E.M U) (t : Fin j → U.left.unop) :
    (T.K.X j).obj.map g.op ((T.s U j).symm (monoForm f E U v t)) =
      (T.s V j).symm (monoForm f E V (E.M.map g.op v) (fun i => g.left.unop (t i))) :=
  (T.s V j).eq_symm_apply.mpr (T.res g j v t)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The induced map of sheaves
in degree j respects every restriction in the affine étale basis. -/
@[expose] def formMap (j : ℕ) : T.K.X j ⟶ T'.K.X j :=
  ObjectProperty.homMk
    { app := fun U => formMapApp T T' b U.unop j
      naturality := by
        intro U V g
        apply dru346_ext T U.unop j
        intro v t
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
        erw [dru346_res T g.unop j v t, dru346_mono, dru346_mono, dru346_res T' g.unop]
        exact congrArg (fun z => (T'.s V.unop j).symm (monoForm f E' V.unop z
          (fun i => g.unop.left.unop (t i)))) (PresheafOfModules.naturality_apply b g v) }

/-- The coefficient identity acts as the identity in every degree. -/
theorem formMap_id (j : ℕ) : formMap T T (𝟙 E.M) j = 𝟙 (T.K.X j) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply dru346_ext T U.unop j
  intro v t
  change formMapApp T T (𝟙 E.M) U.unop j _ = _
  rw [dru346_mono]
  rfl

/-- Composition on forms holds even when the middle complex is represented
by a separately chosen étale model. -/
theorem formMap_comp {E'' : EtaleMIC f} (T'' : EtaleDR f E'') (a : E'.M ⟶ E''.M) (j : ℕ) :
    formMap T T' b j ≫ formMap T' T'' a j = formMap T T'' (b ≫ a) j := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply dru346_ext T U.unop j
  intro v t
  change formMapApp T' T'' a U.unop j (formMapApp T T' b U.unop j _) =
    formMapApp T T'' (b ≫ a) U.unop j _
  rw [dru346_mono]
  erw [dru346_mono T' T'' a U.unop j (b.app (op U.unop) v) t]
  rw [dru346_mono]
  rfl

private theorem dru346_comm (U : X.AffineEtale) (j : ℕ)
    (hb : letI := (chartScalars f U).toAlgebra
          (E.D U).IsHorizontal (E'.D U) (b.app (op U)).hom) :
    formMapApp T T' b U j ≫ (T'.K.d j (j+1)).hom.app (op U) =
      (T.K.d j (j+1)).hom.app (op U) ≫ formMapApp T T' b U (j+1) := by
  let := (chartScalars f U).toAlgebra
  apply dru346_ext T U j
  intro v t
  apply (T'.s U (j+1)).injective
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, dru346_mono, formMapApp_sections]
  let ω := exteriorPower.ιMulti U.left.unop j (fun i => KaehlerDifferential.D A₀ U.left.unop (t i))
  let l : fiber E.M U →ₗ[U.left.unop] fiber E'.M U := (b.app (op U)).hom
  have h : E'.D U (l v) = l.rTensor _ (E.D U v) :=
    (TauCeti.ModuleConnection.isHorizontal_iff _ _ _).mp hb v
  erw [etaleDR_differential f T' U j (l v) ω, etaleDR_differential f T U j v ω, h]
  rw [map_add, LinearMap.rTensor_tmul, LinearMap.map_rTensor, LinearMap.rTensor_map,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. A horizontal map tensored
with the identity on forms is a chain map of étale sheaves. -/
@[expose] def etaleDRMap (hb : ∀ U : X.AffineEtale,
    letI := (chartScalars f U).toAlgebra
    (E.D U).IsHorizontal (E'.D U) (b.app (op U)).hom) : T.K ⟶ T'.K where
  f := formMap T T' b
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact dru346_comm T T' b U.unop i (hb U.unop)

/-- Changing the model of the complex of a fixed étale connection.
Both directions act by the identity in the given tensor coordinates. -/
@[expose] def etaleDRIso (S : EtaleDR f E) : T.K ≅ S.K where
  hom := etaleDRMap T S (𝟙 E.M) (fun U =>
    let := (chartScalars f U).toAlgebra
    (E.D U).isHorizontal_id)
  inv := etaleDRMap S T (𝟙 E.M) (fun U =>
    let := (chartScalars f U).toAlgebra
    (E.D U).isHorizontal_id)
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap T S (𝟙 E.M) j ≫ formMap S T (𝟙 E.M) j = 𝟙 _
    rw [formMap_comp, Category.id_comp, formMap_id]
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap S T (𝟙 E.M) j ≫ formMap T S (𝟙 E.M) j = 𝟙 _
    rw [formMap_comp, Category.id_comp, formMap_id]

end Maps

section Functor

variable [Smooth f]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For any étale realization
and any models of the resulting complexes, horizontal maps induce a functor
on the special fibre bundles. -/
@[expose] def twistedDeRhamFunctor (R : EtaleRealization f N)
    (T : ∀ M, EtaleDR f (R.obj M)) :
    Bundles ⥤ CochainComplex (Sheaf EtSite (ModuleCat.{u} A₀)) ℕ where
  obj M := (T M).K
  map {M L} b := etaleDRMap (T M) (T L) (R.map b) (R.horizontal b)
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap (T M) (T M) (R.map (𝟙 M)) j = 𝟙 _
    rw [R.map_id, formMap_id]
  map_comp {M L P} b a := by
    apply HomologicalComplex.hom_ext
    intro j
    change formMap (T M) (T P) (R.map (b ≫ a)) j =
      formMap (T M) (T L) (R.map b) j ≫ formMap (T L) (T P) (R.map a) j
    rw [R.map_comp, formMap_comp]

/-- The identification of models respects all horizontal maps, so choices
of the complexes for the individual bundles give naturally isomorphic functors. -/
@[expose] def twistedDeRhamFunctorIso (R : EtaleRealization f N)
    (T S : ∀ M, EtaleDR f (R.obj M)) :
    twistedDeRhamFunctor f N R T ≅ twistedDeRhamFunctor f N R S :=
  NatIso.ofComponents (fun M => etaleDRIso (T M) (S M)) (by
    intro M L b
    apply HomologicalComplex.hom_ext
    intro j
    change formMap (T M) (T L) (R.map b) j ≫ formMap (T L) (S L) (𝟙 _) j =
      formMap (T M) (S M) (𝟙 _) j ≫ formMap (S M) (S L) (R.map b) j
    rw [formMap_comp, formMap_comp, Category.comp_id, Category.id_comp])

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The chosen étale realization
of the bundle with connection obtained by reduction at the first power of I. -/
@[expose] def reducedEtaleMIC (hc : G.IsICrystalline) (F : Crystals) : EtaleMIC f :=
  (etaleRealization_nonempty f N).some.obj ((specialFibre f N k hc).obj F)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The functor sending ℱ to the
twisted de Rham complex of its reduction on the small étale site of X. -/
@[expose] def crystalDeRham (hc : G.IsICrystalline) :
    Crystals ⥤ CochainComplex (Sheaf EtSite (ModuleCat.{u} A₀)) ℕ :=
  specialFibre f N k hc ⋙ twistedDeRhamFunctor f N (etaleRealization_nonempty f N).some
    (fun _ => (etaleDR_nonempty f _).some)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On every étale section
the map of complexes sends v ⊗ ω to the image of v tensored with ω. -/
theorem crystalDeRham_map (hc : G.IsICrystalline) {F F' : Crystals} (b : F ⟶ F')
    (U : X.AffineEtale) (j : ℕ) :
    let E := reducedEtaleMIC f N k hc F
    let E' := reducedEtaleMIC f N k hc F'
    let T := (etaleDR_nonempty f E).some
    let T' := (etaleDR_nonempty f E').some
    let a : E.M ⟶ E'.M := (etaleRealization_nonempty f N).some.map ((specialFibre f N k hc).map b)
    letI := (chartScalars f U).toAlgebra
    ∀ (v : fiber E.M U) (ω : ⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]),
      T'.s U j ((((crystalDeRham f N k hc).map b).f j).hom.app (op U)
        ((T.s U j).symm (v ⊗ₜ[U.left.unop] ω))) =
        (show fiber E'.M U from a.app (op U) v) ⊗ₜ[U.left.unop] ω := by
  intro E E' T T' a
  let := (chartScalars f U).toAlgebra
  intro v ω
  change T'.s U j (formMapApp T T' a U j ((T.s U j).symm (v ⊗ₜ[U.left.unop] ω))) = _
  rw [formMapApp_sections, AddEquiv.apply_symm_apply]
  rfl

/-- Hypercohomology of nonnegative complexes on the small étale site. -/
@[expose] def etaleHypercohomology (B : Type u) [CommRing B] (Y : Scheme.{u}) :
    CochainComplex (Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} B)) ℕ ⥤
      DerivedCategory (ModuleCat.{u} B) :=
  (CochainComplex.plus (Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} B))).lift
    (ComplexShape.embeddingUpNat.extendFunctor _)
    (fun K => ⟨0, (inferInstance :
      CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩) ⋙
    DerivedCategory.Plus.Q ⋙ derivedGlobalSections B (Scheme.AffineEtale.topology Y) ⋙
    DerivedCategory.Plus.ι

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Hypercohomology of the
complex of étale sheaves, in D(A₀). -/
@[expose] def crystalEtaleSections (hc : G.IsICrystalline) :
    Crystals ⥤ DerivedCategory (ModuleCat.{u} A₀) :=
  crystalDeRham f N k hc ⋙ etaleHypercohomology A₀ X

/-- The functor computes the existing étale hypercohomology on each crystal. -/
theorem crystalEtaleSections_obj (hc : G.IsICrystalline) (F : Crystals) :
    (crystalEtaleSections f N k hc).obj F =
      etaleDRSections f (etaleDR_nonempty f (reducedEtaleMIC f N k hc F)).some := by rfl

section Comparison
attribute [local instance] ChartComparison.smallPairs
attribute [local instance] Descent.additive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  CategoryTheory.IsGrothendieckAbelian.hasExt

open scoped MonoidalCategory

private theorem row_acyclic (E : EtaleMIC f) (T : EtaleDR f E) (n : ℕ) :
    (Descent.sections f).rightAcyclic (T.K.X n) := by
  let P := affineEtaleRings X
  let M : PresheafOfModulesOfCommRing.{u} P := E.M ⊗ dru353_omega f n
  have hc : FiniteCartesian P M := finiteCartesian_tensor _ E.cart (dru353_cart f n)
  let φ : Foundations.ChartSite.ScalarAction A₀ (P ⋙ forget₂ _ RingCat) :=
    { hom := fun U => chartScalars f U.unop
      map := fun g => chartScalars_comp f g.unop }
  have h : (Descent.sections f).rightAcyclic (dru353_row f E n) :=
    Descent.cartesian f M hc φ (dru353_row f E n) (Iso.refl _)
  exact (Descent.sections f).rightAcyclic.prop_of_iso
    ((HomologicalComplex.eval _ _ n).mapIso (etaleDRIso (concreteDR f E) T)) h

private def forms (hc : G.IsICrystalline) :
    EtaleStratified N f ⥤ CochainComplex (Sheaf EtSite (ModuleCat.{u} A₀)) ℕ :=
  taylorEvaluation f N hc ⋙ twistedDeRhamFunctor f N (etaleRealization_nonempty f N).some
    (fun _ => (etaleDR_nonempty f _).some)

section Closed
open First.Specialization
open scoped Simplicial
variable (hc : G.IsICrystalline) (R : EtaleRealization f N)
local notation "D₀" => adicCharts (completedCrystalSpace N f) (completedCrystalSpace_isICrystalline N f hc)
local notation "H₀" => uncompletedTaylorModel N f hc (D₀)
local notation "B₀" T:arg => CategoryTheory.Functor.obj (taylorEvaluation f N hc) T
local notation "E₀" T:arg => EtaleRealization.obj R (B₀ T)
local notation "oc" => openChart f N
local notation "Ch" => First.Specialization.chart f
local notation "valAt" T:arg U:arg s:arg x:arg =>
  EtaleRealization.sections R (B₀ T) U (First.Specialization.sections f N (D₀) (H₀) T (oc U s) x)

private theorem compatibleOpen (T : EtaleStratified N f) :
    ∃ Q : OnOpens f N T (E₀ T), ∀ U s (x : First.terms f N T (Ch U s)),
      evaluate f N T (Ch U s) (Q.e U s) x = valAt T U s x :=
  opens f N (D₀) (H₀) T (E := E₀ T)
    ⟨R.sections (B₀ T),R.scalar (B₀ T),R.restrict (B₀ T)⟩

private theorem horizontalOpen (T : EtaleStratified N f)
    (Q : OnOpens f N T (E₀ T))
    (he : ∀ U s (x : First.terms f N T (Ch U s)),
      evaluate f N T (Ch U s) (Q.e U s) x = valAt T U s x) : Horizontal Q := by
  intro U s C
  let := (chartScalars f C.U).toAlgebra
  intro a x
  obtain ⟨e,ht,hd⟩ := R.connection (B₀ T) (whole f U)
  let y := First.Specialization.sections f N (D₀) (H₀) T (oc U s) x
  refine (congrArg ((E₀ T).D C.U) (he U s x)).trans ((hd y).symm.trans ?_)
  refine (congrArg e (change_formula f N (D₀) (H₀) T U s
    (formula f N (D₀) (H₀) T _) x)).trans
    ((map_sum e _ _).trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact (ht _ _).trans (congrArg (fun z : fiber (E₀ T).M C.U =>
    z ⊗ₜ[C.U.left.unop] KaehlerDifferential.D A₀ C.U.left.unop i.val)
      (he U s (First.connection f N T C i x)).symm)

private theorem closedComparison (T : EtaleStratified N f) :
    ∃ L : Comparison f N T (E₀ T),
      (∀ U s (x : First.terms f N T (Ch U s)),
        evaluate f N T (Ch U s) (L.e _) x = valAt T U s x) ∧
      ∀ C, ∃ q : First.Fibre f N T C (E₀ T), q.r = evaluate f N T C (L.e C) := by
  obtain ⟨Q,hQ⟩ := compatibleOpen f N hc R T
  obtain ⟨L,hL⟩ := glue f N T (E₀ T) Q
  exact ⟨L,fun U s x => (hL U s x).trans (hQ U s x),
    fibre L Q hL (horizontalOpen f N hc R T Q hQ)⟩

private theorem naturalOpen {T T' : EtaleStratified N f} (b : T ⟶ T') (U s)
    (x : First.terms f N T (Ch U s)) :
    valAt T' U s (((Adic.pdDiagram f N).map b).app (Ch U s,⦋0⦌) x) =
      (R.map ((taylorEvaluation f N hc).map b)).app (op (Ch U s).U) (valAt T U s x) :=
  (congrArg (R.sections (B₀ T') U) (sections_hom f N (D₀) (H₀) T b (oc U s) x)).trans
    (R.naturality ((taylorEvaluation f N hc).map b) U _)

end Closed

/-- Paper: Complete Theorem II.3.4.1.3, pp. 182–183. Identify the order-one
quotient with the sections of the Taylor bundle on affine étale charts.
The induced connection is obtained by differentiating the pullback to
the first vertex with the second vertex held fixed. The identification
must commute with both chart changes and morphisms of stratifications. -/
private theorem closedFibre (hc : G.IsICrystalline) (R : EtaleRealization f N) :
    ∃ Q : ∀ (T : EtaleStratified N f) (C : Chart f),
      First.Fibre f N T C (R.obj ((taylorEvaluation f N hc).obj T)),
      (∀ T, First.Fibre.Compatible (Q T)) ∧
      ∀ {T T' : EtaleStratified N f} (b : T ⟶ T') (C : Chart f) (x : First.terms f N T C),
        (Q T' C).r (((Adic.pdDiagram f N).map b).app (C,SimplexCategory.mk 0) x) =
          (R.map ((taylorEvaluation f N hc).map b)).app (op C.U) ((Q T C).r x) := by
  choose L hL hq using fun T => closedComparison f N hc R T
  choose Q hQ using hq
  refine ⟨Q,?_,?_⟩
  · intro T C Y g x
    exact (DFunLike.congr_fun (hQ T Y) _).trans (((L T).compat g x).trans
      (congrArg ((R.obj ((taylorEvaluation f N hc).obj T)).M.map g.base.op) (DFunLike.congr_fun (hQ T C) x).symm))
  · intro T T' b C x
    let m := R.map ((taylorEvaluation f N hc).map b)
    refine (DFunLike.congr_fun (hQ T' C) _).trans (Eq.trans ?_
      (congrArg (m.app (op C.U)) (DFunLike.congr_fun (hQ T C) x).symm))
    apply First.Specialization.natural (L T) (L T') b m _ C x
    intro U s z
    exact (hL T' U s _).trans ((naturalOpen f N hc R b U s z).trans
      (congrArg (m.app (op (First.Specialization.chart f U s).U)) (hL T U s z).symm))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Affine PD Poincaré
lemma with coefficients, reduced to the kernel on one smooth presentation.
A closed form vanishing after base change to the order-one quotient is
the differential of a form vanishing on that quotient. In degree zero
the complex shape forces the incoming differential to be zero. -/
private theorem affineKernel (T : EtaleStratified N f) (C : Chart f)
    (p : ℕ) (x : (((First.source f N).obj T).X p).obj C)
    (hx : First.projection f N T C p x = 0)
    (hd : ((((First.source f N).obj T).d p (p+1)).app C) x = 0) :
    ∃ y, First.projection f N T C (p-1) y = 0 ∧
      ((((First.source f N).obj T).d (p-1) p).app C) y = x := by
  exact First.exact_kernel f N T C p x hx hd

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Specialization on affine
étale presentations in simplex degree zero. The source is the Koszul complex
on the completed PD envelope of the polynomial presentation, with connection
read off from the two faces of the stratification. Evaluation on the closed
fibre, sending the differential of a variable to that of its image,
gives a quasi-isomorphism to the twisted forms, natural in the coefficients. -/
private theorem specialize (hc : G.IsICrystalline) :
    ∃ a : ((First.differential f N).extend.forms 0).asFunctor ⟶
      forms f N hc ⋙ (Descent.sections f).mapHomologicalComplex (.up ℕ),
      ∀ T, QuasiIso (a.app T) := by
  let R := (etaleRealization_nonempty f N).some
  let S := fun T => (etaleDR_nonempty f (R.obj ((taylorEvaluation f N hc).obj T))).some
  obtain ⟨Q,hQ,hn⟩ := closedFibre f N hc R
  refine ⟨{ app := fun T => First.Fibre.glue (S T) (Q T) (hQ T)
            naturality := ?_ }, ?_⟩
  · intro T T' b
    let m := R.map ((taylorEvaluation f N hc).map b)
    exact First.Fibre.natural (S T) (Q T) (hQ T) (S T') (Q T') (hQ T') b m
      ((forms f N hc).map b) (dru346_mono (S T) (S T') m) (hn b)
  · intro T
    exact First.Fibre.quasi (S T) (Q T) (hQ T) (fun C =>
      (Q T C).quasi_of_kernel (S T) (affineKernel f N T C))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Compare the ordinary
alternating Čech–Alexander complex of the PD stratification with the
complex of sections of its Taylor connection, as diagrams of A₀-modules on
affine étale presentations, naturally in the stratification. -/
private theorem taylorOnCharts (hc : G.IsICrystalline) :
    Nonempty (Adic.pdDiagram f N ⋙ Descent.alexander f ⋙ Extension.localize _ ≅
      forms f N hc ⋙ (Descent.sections f).mapHomologicalComplex (.up ℕ) ⋙
        Extension.localize _) := by
  obtain ⟨e⟩ := First.presentation f N
  obtain ⟨a,ha⟩ := specialize f N hc
  exact ⟨e ≪≫ First.invert a ha⟩

private theorem derivedTaylor (hc : G.IsICrystalline) :
    Nonempty (Adic.pdDiagram f N ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ Descent.simplex f ≅
      forms f N hc ⋙ Extension.localize _ ⋙ Descent.derivedSections f) := by
  obtain ⟨a⟩ := Descent.simplexModel f
  obtain ⟨b⟩ := taylorOnCharts f N hc
  obtain ⟨c⟩ := Descent.sectionModel f (forms f N hc) (fun S n =>
    row_acyclic f _ (etaleDR_nonempty f ((etaleRealization_nonempty f N).some.obj
      ((taylorEvaluation f N hc).obj S))).some n)
  exact ⟨Functor.isoWhiskerLeft (Adic.pdDiagram f N) a ≪≫ b ≪≫ c.symm⟩

/-- Pass from the comparison over presentations to global cohomology. -/
private theorem taylorSections (hc : G.IsICrystalline) :
    Nonempty (Adic.pdSections f N ≅ taylorEvaluation f N hc ⋙
      twistedDeRhamFunctor f N (etaleRealization_nonempty f N).some
        (fun _ => (etaleDR_nonempty f _).some) ⋙ etaleHypercohomology A₀ X) := by
  obtain ⟨e⟩ := derivedTaylor f N hc
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft
    (Adic.pdDiagram f N ⋙ DerivedCategory.Plus.singleFunctor _ 0)
    (Descent.simplexLimit f)) DerivedCategory.Plus.ι ≪≫
    Functor.isoWhiskerRight e (derivedLimit A₀ (Chart f) ⋙ DerivedCategory.Plus.ι) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (forms f N hc ⋙ Extension.localize _)
      (Descent.etaleLimit f).symm) DerivedCategory.Plus.ι⟩

end Comparison

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Clause c2 of (II.3.4.1.3).
There is a single family of equivalences between derived reduction of
factorial-site sections and étale hypercohomology. Every crystal morphism
acts on the right through its horizontal special fibre tensored with forms. -/
theorem coefficient_deRham_natural (hc : G.IsICrystalline) :
    ∃ e : ∀ F : Crystals, (reducedCrystalSections f N k).obj F ≅
        (crystalEtaleSections f N k hc).obj F,
      ∀ {F F' : Crystals} (b : F ⟶ F'),
        (reducedCrystalSections f N k).map b ≫ (e F').hom =
          (e F).hom ≫ (crystalEtaleSections f N k hc).map b := by
  obtain ⟨e⟩ := Adic.reduceStratification f N k hc
  obtain ⟨p⟩ := taylorSections f N hc
  let t : reducedCrystalSections f N k ≅ crystalEtaleSections f N k hc :=
    ChartComparison.stratificationSections f N k hc (finiteCoefficient_isSheaf f N k) ≪≫
      Functor.isoWhiskerLeft (crystalStratification f N k hc)
        (e ≪≫ Functor.isoWhiskerLeft (firstStratification f N k hc) p)
  exact ⟨fun F => t.app F, fun {_ _} b => t.hom.naturality b⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Bundle the natural family
of (II.3.4.1.3) as an isomorphism of functors into D(A₀). -/
@[expose] def coefficientDeRhamComparison (hc : G.IsICrystalline) :
    reducedCrystalSections f N k ≅ crystalEtaleSections f N k hc :=
  NatIso.ofComponents (coefficient_deRham_natural f N k hc).choose
    (coefficient_deRham_natural f N k hc).choose_spec

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The comparison map for
a specified model T, using the identity on coefficient-valued forms to
change from the model used to define the functor. -/
@[expose] def coefficientDeRhamAt (hc : G.IsICrystalline) (F : Crystals)
    (T : EtaleDR f (reducedEtaleMIC f N k hc F)) :
    (reducedCrystalSections f N k).obj F ⟶ etaleDRSections f T :=
  (coefficientDeRhamComparison f N k hc).hom.app F ≫
    (etaleHypercohomology A₀ X).map (etaleDRIso (etaleDR_nonempty f _).some T).hom

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The naturality square of
clause c2 also commutes for independently specified models at the source
and target. The right arrow is induced by the horizontal reduction of b. -/
theorem coefficientDeRhamAt_naturality (hc : G.IsICrystalline) {F F' : Crystals} (b : F ⟶ F')
    (T : EtaleDR f (reducedEtaleMIC f N k hc F))
    (T' : EtaleDR f (reducedEtaleMIC f N k hc F')) :
    let R := (etaleRealization_nonempty f N).some
    let a := (specialFibre f N k hc).map b
    (reducedCrystalSections f N k).map b ≫ coefficientDeRhamAt f N k hc F' T' =
      coefficientDeRhamAt f N k hc F T ≫
        (etaleHypercohomology A₀ X).map (etaleDRMap T T' (R.map a) (R.horizontal a)) := by
  intro R a
  let S := (etaleDR_nonempty f (reducedEtaleMIC f N k hc F)).some
  let S' := (etaleDR_nonempty f (reducedEtaleMIC f N k hc F')).some
  let m := etaleDRMap T T' (R.map a) (R.horizontal a)
  let i : (crystalDeRham f N k hc).obj F ⟶ T.K := (etaleDRIso S T).hom
  let i' : (crystalDeRham f N k hc).obj F' ⟶ T'.K := (etaleDRIso S' T').hom
  have h : (crystalDeRham f N k hc).map b ≫ i' = i ≫ m := by
    apply HomologicalComplex.hom_ext
    intro j
    let l : (reducedEtaleMIC f N k hc F).M ⟶ (reducedEtaleMIC f N k hc F').M := R.map a
    change formMap S S' l j ≫ formMap S' T' (𝟙 _) j =
      formMap S T (𝟙 _) j ≫ formMap T T' l j
    rw [formMap_comp, formMap_comp, Category.comp_id, Category.id_comp]
  let H := etaleHypercohomology A₀ X
  let e := (coefficientDeRhamComparison f N k hc).hom
  let u : (crystalEtaleSections f N k hc).obj F ⟶ H.obj T.K := H.map i
  let u' : (crystalEtaleSections f N k hc).obj F' ⟶ H.obj T'.K := H.map i'
  have sq : (crystalEtaleSections f N k hc).map b ≫ u' = u ≫ H.map m :=
    (H.map_comp ((crystalDeRham f N k hc).map b) i').symm.trans
      ((congrArg H.map h).trans (H.map_comp i m))
  change (reducedCrystalSections f N k).map b ≫ e.app F' ≫ u' =
    (e.app F ≫ u) ≫ H.map m
  rw [← Category.assoc, e.naturality, Category.assoc, Category.assoc, sq]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Clause c1 of (II.3.4.1.3).
For each completed-coefficient crystal the comparison to étale hypercohomology
is an isomorphism for every model of the complex. The differential sends
v ⊗ ω to ∇(v) ∧ ω + v ⊗ dω in all degrees on every affine étale object. -/
theorem coefficient_deRham (hc : G.IsICrystalline) (F : Crystals) :
    let E := reducedEtaleMIC f N k hc F
    Nonempty (EtaleDR f E) ∧ ∀ T : EtaleDR f E,
    IsIso (coefficientDeRhamAt f N k hc F T) ∧ ∀ (U : X.AffineEtale) (j : ℕ),
      letI := (chartScalars f U).toAlgebra
      ∀ (v : fiber E.M U) (ω : ⋀[U.left.unop]^j Ω[U.left.unop⁄A₀]),
        T.s U (j+1) ((T.K.d j (j+1)).hom.app (op U)
          ((T.s U j).symm (v ⊗ₜ[U.left.unop] ω))) =
          TensorProduct.map LinearMap.id ((Crystalline.leftWedge j).flip ω) (E.D U v) +
            v ⊗ₜ[U.left.unop] KaehlerDifferential.deRhamDifferential (A := A₀) j ω := by
  let E := reducedEtaleMIC f N k hc F
  refine ⟨etaleDR_nonempty f E, fun T => ?_⟩
  let e := (etaleHypercohomology A₀ X).mapIso (etaleDRIso (etaleDR_nonempty f E).some T)
  exact ⟨((coefficientDeRhamComparison f N k hc).app F ≪≫ e).isIso_hom,
    etaleDR_differential f T⟩

end Functor

section Witness

open KaehlerDifferential exteriorPower
variable [Smooth f]

private theorem dru346_transfer {M L : Bundles} (i : L ≅ M)
    (c : GlobalCris.Chart (uncompletedSituation f)) (v : c.sections M.sheaf)
    (hv : M.conn.nabla c v ≠ 0) :
    ∃ w : c.sections L.sheaf, L.conn.nabla c w ≠ 0 := by
  let w : c.sections L.sheaf := i.inv.val.val.app (op c.U.1) v
  let l : c.sections L.sheaf ⟶ c.sections M.sheaf := i.hom.val.val.app (op c.U.1)
  have hw : l w = v :=
    congrArg (fun g : M ⟶ M => g.val.val.app (op c.U.1) v) i.inv_hom_id
  refine ⟨w, fun h => hv ?_⟩
  have he := i.hom.property c w
  change l.hom.rTensor _ (L.conn.nabla c w) = M.conn.nabla c (l w) at he
  rw [h, map_zero, hw] at he
  exact he.symm

private theorem dru346_nonzero (R : EtaleRealization f N) (M : Bundles)
    (c : GlobalCris.Chart (uncompletedSituation f)) (v : c.sections M.sheaf)
    (hv : M.conn.nabla c v ≠ 0) :
    ∃ (U : X.AffineEtale) (w : fiber (R.obj M).M U), (R.obj M).D U w ≠ 0 := by
  obtain ⟨e, _, he⟩ := R.connection M c
  refine ⟨(zariskiToEtale X).obj c.U, R.sections M c.U v, fun h => hv (e.injective ?_)⟩
  rw [map_zero]
  exact (he v).trans h

-- In degree zero, projection from the first exterior power recovers ∇.
private theorem dru346_detect {E : EtaleMIC f} (T : EtaleDR f E)
    (U : X.AffineEtale) (v : fiber E.M U) (hv : E.D U v ≠ 0) :
    ∃ x : (T.K.X 0).obj.obj (op U), (T.K.d 0 1).hom.app (op U) x ≠ 0 := by
  let := (chartScalars f U).toAlgebra
  let ω := ιMulti U.left.unop 0 (fun i => D A₀ U.left.unop (Fin.elim0 i))
  have hw : (Crystalline.leftWedge 0).flip ω =
      (oneEquiv U.left.unop Ω[U.left.unop⁄A₀]).symm.toLinearMap := by
    refine LinearMap.ext fun η => (oneEquiv U.left.unop Ω[U.left.unop⁄A₀]).injective ?_
    rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti, oneEquiv_ιMulti,
      Fin.cons_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  refine ⟨(T.s U 0).symm (v ⊗ₜ[U.left.unop] ω), fun h => hv ?_⟩
  have hd := etaleDR_differential f T U 0 v ω
  have hω : deRhamDifferential (A := A₀) 0 ω = 0 := dru346_d_closed _ _
  rw [h, map_zero, hω, TensorProduct.tmul_zero, add_zero, hw] at hd
  let e := TensorProduct.congr (LinearEquiv.refl U.left.unop (fiber E.M U))
    (oneEquiv U.left.unop Ω[U.left.unop⁄A₀]).symm
  exact e.injective (hd.symm.trans (map_zero e).symm)

/-- Joint witness on the affine line over ℤ. For the unit crystal over
the uncompleted cyclotomic prism, the degree-zero differential of the
functor is nonzero on an étale section for either choice of Adams algebra. -/
theorem crystalDeRham_cyclotomic_witness :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      G.I = Ideal.span {Polynomial.X - 1} ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (hc : G.IsICrystalline)
          (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
        let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
          Spec.map e.toCommRingCatIso.hom
        ∃ hg : Smooth g,
          letI := hg
          ∀ choice : AllOrders.Choice,
            let F := PresheafOfModules.unit (siteQuotients g N choice ⋙ forget₂ _ RingCat)
            ∃ hF : IsCompletedCrystal g N choice F,
              let K := (crystalDeRham g N choice hc).obj ⟨F, hF⟩
              ∃ (U : (Spec (CommRingCat.of (Polynomial ℤ))).AffineEtale)
                (x : (K.X 0).obj.obj (op U)), (K.d 0 1).hom.app (op U) x ≠ 0 := by
  obtain ⟨G, hI, hi, N, hc, e, hg, M, ⟨c, v, hv⟩, h⟩ := cyclotomic_unit_lift_witness
  refine ⟨G, hI, hi, N, hc, e, hg, fun choice => ?_⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
    Spec.map e.toCommRingCatIso.hom
  let _ : Smooth g := hg
  obtain ⟨hF, ⟨i⟩, _⟩ := h choice
  obtain ⟨w, hw⟩ := dru346_transfer g N i c v hv
  obtain ⟨U, z, hz⟩ := dru346_nonzero g N (etaleRealization_nonempty g N).some _ c w hw
  exact ⟨hF, U, dru346_detect g (etaleDR_nonempty g _).some U z hz⟩

end Witness

end Masullo.ADIV.UncompletedCoefficientComparison
