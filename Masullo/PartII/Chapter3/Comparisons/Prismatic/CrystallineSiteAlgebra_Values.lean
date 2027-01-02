module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineConeIdentification
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Structure

/-!
# The affine evaluation cone

Paper: Complete II.3.8.2.1, pp. 208–209. Restrict the small crystalline
structure sheaf to the affine Čech–Alexander diagrams. Keep the precision
variable in the same diagram so that all the maps are sheaf restrictions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening CrystallineTower.Marked
open CrystallineTower.Coherent CrystallineTower.Finite
attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard

universe u

section

private theorem algebra_ext {D : Type u} [CommRing D] {X Y : CommAlgCat.{u} D} {a b : X ⟶ Y}
    (h : ∀ x, a.hom x = b.hom x) : a = b :=
  CommAlgCat.hom_ext (AlgHom.ext h)

end

/-- Forgetting the products in a diagram of structure algebras. -/
@[expose] def moduleDiagram (I : Type u) [SmallCategory I] (R : Type u) [CommRing R] :
    (I ⥤ CommAlgCat.{u} R) ⥤ I ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringRight I _ _).obj
    (forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙ forget₂ _ (ModuleCat.{u} R))

section Lifting

variable {R I : Type u} [CommRing R] [SmallCategory I] (D : I ⥤ CommAlgCat.{u} R)
  (Y : ℕᵒᵖ ⥤ I ⥤ CommAlgCat.{u} R)
  (q : ∀ n i, D.obj i ⟶ (Y.obj n).obj i)
variable (v : (Functor.const ℕᵒᵖ).obj ((moduleDiagram I R).obj D) ⟶ Y ⋙ moduleDiagram I R)

/-- Lift a compatible family of module maps to a cone of algebras
by giving the algebra homomorphisms at each object. -/
@[expose] def liftCone (h : ∀ n i (x : D.obj i), (q n i).hom x = ((v.app n).app i).hom x) : Cone Y where
  pt := D
  π :=
    { app := fun n =>
        { app := q n
          naturality := by
            intro i j t
            apply algebra_ext
            intro x
            exact (h n j ((D.map t).hom x)).trans
              ((ConcreteCategory.congr_hom ((v.app n).naturality t) x).trans
                (congrArg ((Y.obj n).map t).hom (h n i x).symm)) }
      naturality := by
        intro m n t
        refine NatTrans.ext (funext fun i => algebra_ext fun x => ?_)
        exact (h n i x).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality t) i) x).trans
            (congrArg ((Y.map t).app i).hom (h m i x).symm)) }

theorem liftCone_modules (h : ∀ n i (x : D.obj i), (q n i).hom x = ((v.app n).app i).hom x) :
    ((moduleDiagram I R).mapCone (liftCone D Y q v h)).π = v :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (h n i))))

end Lifting

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "PD" => completedPDAlgebras p N f
local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. Structure sheaf values on the
thickenings indexed by precision, chart and simplex. -/
@[expose] def values : ℕᵒᵖ ⥤ Index ⥤ CommAlgCat.{u} S :=
  @onFamily S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _ (family p N f)

local notation "V" => values p N f

/-- Each row is the structure sheaf of the actual finite crystalline site
evaluated on its affine thickenings, including all simplex and chart maps. -/
@[expose] def finiteValues (n : ℕ) :=
  @onFamilyFinite S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _ (family p N f) n
    (finiteThickenings p N f n) (finiteThickeningsIso p N f n)

local notation "F" => family p N f

local notation "W" => moduleDiagram Index S

/-- The affine section identifications of all the finite values as modules. -/
@[expose] def valueModules : T ≅ V ⋙ W :=
  functionTowerIso p N f ≪≫ @diagramModules S _ p (crystallineBaseAlgebra p N) γ _ special
    (Index) _ (thickenings p N f)

section

/-- Bundle a ring map commuting with the specified scalar maps. -/
@[expose] def algebraMapOfRing {R : Type u} [CommRing R] {X Y : CommAlgCat.{u} R}
    (q : X →+* Y) (h : ∀ s, q (algebraMap R X s) = algebraMap R Y s) : X ⟶ Y :=
  CommAlgCat.ofHom (X := X) (Y := Y) { q with commutes' := h }

end

/-- Affine coordinates on the actual sections of the structure sheaf. -/
@[expose] def coordinates (n : ℕᵒᵖ) (i : Index) :
    finitePDQuotient p N (n.unop+1) (ordinaryPDAlgebra i.1 i.2.len) ≃+* ((V).obj n).obj i :=
  @affineCoordinates S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _ (F) n i

theorem coordinates_base (n : ℕᵒᵖ) (i : Index) (s : S) :
    coordinates p N f n i (baseMap p N i.1 i.2.len n.unop s) =
      algebraMap S (((V).obj n).obj i) s := by
  exact @affineCoordinates_base S _ p (crystallineBaseAlgebra p N) γ _ special (Index) _ (F) n i s

/-- Paper: Complete II.3.8.2.1, p. 208. Evaluate a completed PD function
on the affine crystalline thickening by reduction and the affine global
sections isomorphism. -/
@[expose] def evaluate (n : ℕᵒᵖ) (i : Index) :
    (PD).obj i ⟶ ((V).obj n).obj i :=
  let e := coordinates p N f n i
  let q := projectPD p N i.1 i.2.len (n.unop+1)
  algebraMapOfRing (X := (PD).obj i) (Y := ((V).obj n).obj i) (e.toRingHom.comp q)
    (fun s => (congrArg e (projectPD_scalar p N i.1 i.2.len (n.unop+1) s)).trans
      (coordinates_base p N f n i s))

/-- Evaluation is onto at each positive precision. -/
theorem evaluate_surjective (n : ℕᵒᵖ) (i : Index) :
    Function.Surjective (evaluate p N f n i).hom := by
  exact (coordinates p N f n i).surjective.comp
    (projectPD_surjective p N i.1 i.2.len (n.unop+1))

/-- Forgetting evaluation gives the reduction used in the canonical
completion cone followed by the affine identification of functions. -/
theorem evaluate_apply (n : ℕᵒᵖ) (i : Index) (x : (PD).obj i) :
    (evaluate p N f n i).hom x =
      ((valueModules p N f).hom.app n).app i (((pdCone p N f).app n).app i x) := by
  let := crystallineBaseAlgebra p N
  let z := projectPD p N i.1 i.2.len (n.unop+1) x
  refine ((functionTowerIso_apply p N f n i z).trans ?_).symm
  exact congrArg ((family p N f).moduleIso.hom.app (n, i)) (levelTowerIso_apply p N f n i z)

local notation "ev" => pdCone p N f ≫ Iso.hom (valueModules p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. A cone of commutative algebras over
the full precision diagram of crystalline structure sheaf values. -/
@[expose] def evaluationCone : Cone (V) :=
  liftCone (PD) (V) (evaluate p N f) (ev) (evaluate_apply p N f)

/-- Evaluation in every chart and simplicial degree. -/
@[expose] def evaluateRow (n : ℕᵒᵖ) : PD ⟶ (V).obj n := (evaluationCone p N f).π.app n

/-- The compatibility is an equality of cones on all the precision maps. -/
theorem evaluationCone_modules :
    ((W).mapCone (evaluationCone p N f)).π =
      pdCone p N f ≫ (valueModules p N f).hom :=
  liftCone_modules (PD) (V) (evaluate p N f) (ev) (evaluate_apply p N f)

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
