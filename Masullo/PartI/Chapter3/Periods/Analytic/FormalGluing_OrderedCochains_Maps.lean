module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Scalars

/-!
# Cochain maps on the proper atlas

Paper: Complete I.3.5.3.2–3, pp. 103–104. Use the affine model levels on the
algebraic side and the chosen fibre products of analytic opens on the other.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport ProperPunctured ProperPuncturedModel ProperAnalytic
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open ShiftedResolution
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic complexProducts
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] AffineCris.cochainSigns
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ch" => CochainComplex Ab ℕ
local notation "P(" J ")" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "q" => p.val
local notation "c" => cyclo d
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "G" => specFunctions Y
local notation "T" => AnalyticEtale.topology Y
local notation "BaseV" => AnalyticEtale.base (locallyNoetherian D)
local notation "U" => modelCover g d M.smooth M.W
local notation "R" => chartRings U ⋙ ProperPuncturedModel.punctured q
local notation "H(" x ")" => M.W.affine_meet (M.labels x)
local notation "A(" x ")" => integralRing g M.smooth H(x)
local notation "j(" x ")" => IsAffineOpen.fromSpec H(x)
local notation "V(" x ")" => ProperAnalytic.obj (locallyNoetherian D) (M.chart H(x))
local notation "L(" x ")" => fibreTest c A(x)
local notation "I(" x ")" => CommRingCat.of (Test.R L(x))
local notation "O(" x ")" => (fun t : Over BaseV => t.left) (@overlap _ _ M.limits BaseV M.cover _ x)

local notation "Deck(" s ")" => ModelCover.genericCover (model d g s)
local instance atlasGeometry (s : Smooth g) : Geometry Deck(s) :=
  cycloGeometry c Deck(s)

/-- The structure map to the ground field is transported by the proper realization. -/
theorem atlasCocontinuous (s : Smooth g) :
    (specFunctions (SchemeCover.space Deck(s))).IsCocontinuous
      (AnalyticEtale.topology (SchemeCover.space Deck(s))) Scheme.etaleTopology :=
  specFunctions_cocontinuous c (locallyNoetherian Deck(s))
    ((realization (model d g s)).inv ≫ AOmega.Specialization.rigidBase _)

attribute [local instance] atlasCocontinuous Atlas.chart_open

local notation "proj(" num "," x ")" => CategoryTheory.Functor.map (ProperPuncturedModel.punctured q)
  (tupleProjection g d M.smooth M.W (n := num) x)

variable (k : ℕ) (J : InjectiveResolution
  (analyticConstant (SchemeCover.space (ModelCover.genericCover (model d g (Atlas.smooth M)))) (p.val ^ k)))
local notation "m" => p.val ^ k
local notation "S" => ProperPunctured.sections m
local notation "α" => padicAugmentation d g U k
local notation "E" => Atlas.cover M
local notation "Source" => (chartRings U ⋙ LiftConstants.completion q) ⋙ away q ⋙ etale m
local notation "Nerve" => @diagram _ _ M.limits BaseV E _ _ complexProducts P(J)
local notation "π(" n "," x ")" => @component _ _ M.limits BaseV E _ _ complexProducts P(J) n x
local notation "leg(" x ")" => (fun t : Over BaseV => t.hom) (@overlap _ _ M.limits BaseV E _ x)

/-- The analytic coaugmentation for the shift of the common resolution. -/
@[expose] def analyticAugmentation :
    (Functor.const SimplexCategory).obj ((P(J)).obj (op BaseV)) ⟶ Nerve :=
  @ProperAnalytic.augmentation _ _ M.limits BaseV E _ _ complexProducts P(J)

/-- The global map starts at the specified p-adic fibre. -/
@[expose] def globalMap : (S).obj (op (padicFiber p g)) ⟶ (P(J)).obj (op BaseV) :=
  (S).map (fibreIso d g).hom.op ≫ gluedMap D («m» := m) J

section Maps
variable (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι)

/-- The map from the spectrum of the punctured completion of one intersection. -/
@[expose] def tupleMap :
    (S).obj (op (Spec (tupleRing M n x))) ⟶ (P(J)).obj (op O(x)) :=
  localMap («Y» := Y) («m» := m) J O(x) (tuplePoint M n x)

/-- The same comparison expressed on the bounded chart itself. -/
@[expose] def chartMap :
    (S).obj (op (Spec I(x))) ⟶ (P(J)).obj (op V(x)) :=
  localMap («Y» := Y) («m» := m) J V(x) (chartPoint M n x)

/-- Restrict the simplex to the ordered tuple. -/
@[expose] def project : (Source).obj n ⟶ (S).obj (op (Spec (tupleRing M n x))) :=
  (S).map (Spec.map (projectRing M n x)).op

/-- The projected chain map from the entire punctured level. -/
@[expose] def vertical : (Source).obj n ⟶ (P(J)).obj (op O(x)) :=
  localMap («Y» := Y) («m» := m) J O(x) (levelPoint M n x)

theorem vertical_eq :
    vertical M k J n x = project M k n x ≫ tupleMap M k J n x :=
  (localMap_restrict J (Spec.map (projectRing M n x)) (tuplePoint M n x)).symm

theorem tupleMap_chart :
    tupleMap M k J n x = (S).map (Spec.map (coordinates M n x).hom).op ≫
      chartMap M k J n x ≫ (P(J)).map (M.orderedIso x).hom.op := by
  rw [chartMap, localMap_map, localMap_restrict, tupleMap, tuplePoint, Category.assoc]

local notation "pt" => sp (fibrePoint c A(x))
local notation "j₀" => genericChart g d (A := A(x)) j(x)

theorem projected_augmentation :
    (α).app n ≫ project M k n x ≫ (S).map (Spec.map (coordinates M n x).hom).op =
      (S).map (fibreIso d g).hom.op ≫ (S).map (pt ≫ j₀).op := by
  have h := restrict_leg q m (chartAug U (structureMap d g)) (genericSquare d g)
    (tupleProjection g d M.smooth M.W (n := n) x) (pt ≫ j₀)
    ((chart_over d g (A := A(x)) j(x)).trans (congrArg (_ ≫ ·)
      (tupleProjection_over g d M.smooth M.W (n := n) x).symm))
  have e : project M k n x ≫ (S).map (Spec.map (coordinates M n x).hom).op =
      (etale m).map proj(n,x) :=
    ((etale m).map_comp (projectRing M n x) (coordinates M n x).hom).symm.trans
      ((etale m).congr_map (projectRing_coordinates M n x))
  rw [e]
  exact (Category.assoc _ _ _).trans (congrArg ((S).map (fibreIso d g).hom.op ≫ ·) h)

/-- The projected square on the completed open, before transport to the
chosen analytic product. -/
theorem completed_square (r : V(x) ⟶ BaseV) :
    gluedMap D («m» := m) J ≫ (P(J)).map r.op = (S).map (pt ≫ j₀).op ≫ chartMap M k J n x := by
  rw [gluedMap_restrict, chartMap, localMap_restrict, localMap]
  apply congrArg (compareAt J V(x))
  refine NatTrans.ext (funext fun F => ?_)
  have e := @GluedAgreement.unitComparison_completed _ _ g _ _ d A(x) j(x) M.smooth _
    (IsAffineOpen.isOpenImmersion_fromSpec H(x)) F.obj
  refine e.trans ?_
  let f := chartPoint M n x
  let u := (toSheafify T ((G).op ⋙ F.obj)).app (op V(x))
  exact (F.obj.map_comp_assoc (j₀).op (f ≫ pt).op u).symm.trans
      (congrArg (fun l => F.obj.map l.op ≫ u) (Category.assoc f pt j₀))

theorem vertical_augmentation :
    (α).app n ≫ vertical M k J n x = globalMap M k J ≫ (P(J)).map (leg(x)).op := by
  let r := (AnalyticEtale.baseIsTerminal (locallyNoetherian D)).from V(x)
  have he : (M.orderedIso x).hom ≫ r = leg(x) :=
    (AnalyticEtale.baseIsTerminal (locallyNoetherian D)).hom_ext _ _
  rw [vertical_eq, tupleMap_chart, ← Category.assoc (project M k n x), ← Category.assoc,
    projected_augmentation, Category.assoc, ← Category.assoc ((S).map (pt ≫ j₀).op),
    ← completed_square M k J n x r, Category.assoc, ← Functor.map_comp, ← op_comp,
    he, globalMap, Category.assoc]

end Maps

/-- Simultaneous naturality for all cofaces and codegeneracies. -/
theorem vertical_natural (h : Compatible M) {l n : SimplexCategory} (a : l ⟶ n)
    (x : Fin (n.len+1) → M.W.ι) :
    (Source).map a ≫ vertical M k J n x =
      vertical M k J l (x ∘ a.toOrderHom) ≫ (P(J)).map (M.completed.arrow a x).op := by
  exact (localMap_restrict J (Spec.map ((R).map a)) (levelPoint M n x)).trans
    ((congrArg (localMap J O(x)) (levelPoint_natural M h a x)).trans
      (localMap_map J (M.completed.arrow a x) (levelPoint M l (x ∘ a.toOrderHom))).symm)

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
