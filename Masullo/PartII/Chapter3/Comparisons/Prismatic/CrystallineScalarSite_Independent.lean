module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarSite

/-!
# A common tensor presentation for all choices of marked envelopes

Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
Naturality of the cochain tensor over regular diagrams and of the
integral comparison implies independence of the choice of markings.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.PartII.Chapter2
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineTower.CechClosureAbelian
open MarkedDescent MarkedDescent.StringMaps CanonicalComparison
attribute [local instance] HasDerivedCategory.standard smoothJoint instCocontinuous_of_bs_3_12
attribute [local instance] crystallineBaseFactPrime

open Masullo.ADIV.SmallModel Masullo.ADIV.Interpolation.HodgeTateSpectral
open Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open scoped Simplicial
attribute [local instance] uliftCategory

open AlgebraScalar CrystallineSiteAlgebra
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  (k : AllOrders.Choice)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "IB" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "S" => B ⧸ IB
local notation "π" => crystallineProjection p (JointCompletion.normalization J)
local notation "F" => algebraToDerived (CommRingCat.of B) ⋙ raise B
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "f̂" => JointCompletion.structureMap J f
local notation "cmp" => toDelta (crystallineBP p (JointCompletion.normalization J))
  (MarkedFamily.twistedTarget f̂ p (JointCompletion.normalization J))

local notation "q" => Ideal.Quotient.mk (IB)
local notation "ex" => extend (q)
local notation "V" => (U) ⋙ raise S
local notation "X₀" => KpDerivedAlgebra f N k p J
local notation "X₁" => NatTrans.app (ex) (Opposite.op ⦋0⦌) (X₀)

section

private theorem integral_square {D : Type*} [Category* D] {A B₁ C X Y Z T : D}
    (i : A ⟶ B₁) (j : B₁ ⟶ C)
    {s : C ⟶ X} {t : C ⟶ Y} {u : X ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ T} {w : Z ⟶ T}
    (h : s ≫ u = t) (e : u ≫ b = a ≫ w) :
    (i ≫ j ≫ s ≫ a) ≫ w = i ≫ j ≫ t ≫ b := by
  rw [Category.assoc, Category.assoc, Category.assoc, ← e, ← Category.assoc s, h]

private theorem factor_eq {C D : Type*} [Category* C] [Category* D] {T W : C ⥤ D}
    (a : T ⟶ W) {P Q R : C} (i : P ≅ Q) (j : P ≅ R) (m : Q ⟶ R)
    (h : Epi (a.app P)) (w : T.map i.hom ≫ T.map m = T.map j.hom) :
    W.map i.hom ≫ W.map m = W.map j.hom := by
  apply h.left_cancellation
  rw [← Category.assoc, ← a.naturality, Category.assoc, ← a.naturality, ← Category.assoc,
    w, a.naturality]

private theorem change_iso {C D : Type*} [Category* C] [Category* D] {T W : C ⥤ D}
    (a : T ⟶ W) {P Q R : C} (i : P ≅ Q) (j : P ≅ R) (m : Q ⟶ R)
    (h : Epi (a.app P)) (w : T.map i.hom ≫ T.map m = T.map j.hom)
    (e : T.obj Q ≅ W.obj Q) (b : T.obj R ≅ W.obj R)
    (z : T.map m ≫ b.hom = e.hom ≫ W.map m) :
    W.mapIso i ≪≫ e.symm ≪≫ (T.mapIso i).symm =
      W.mapIso j ≪≫ b.symm ≪≫ (T.mapIso j).symm := by
  have h₁ : W.map m ≫ b.inv = e.inv ≫ T.map m := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← z, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have h₂ : T.map m ≫ T.map j.inv = T.map i.inv := by
    apply (cancel_epi (T.mapIso i).hom).mp
    change T.map i.hom ≫ _ = T.map i.hom ≫ _
    rw [← Category.assoc, w, ← T.map_comp, ← T.map_comp, Iso.hom_inv_id, Iso.hom_inv_id]
  apply Iso.ext
  change W.map i.hom ≫ e.inv ≫ T.map i.inv = W.map j.hom ≫ b.inv ≫ T.map j.inv
  rw [← factor_eq a i j m h w, Category.assoc, ← Category.assoc (W.map m), h₁,
    Category.assoc, h₂]

private theorem change_iso_tail {C D : Type*} [Category* C] [Category* D] {T W : C ⥤ D}
    (a : T ⟶ W) {P Q R : C} (i : P ≅ Q) (j : P ≅ R) (m : Q ⟶ R)
    (h : Epi (a.app P)) (w : T.map i.hom ≫ T.map m = T.map j.hom)
    (e : T.obj Q ≅ W.obj Q) (b : T.obj R ≅ W.obj R)
    (z : T.map m ≫ b.hom = e.hom ≫ W.map m)
    {D₀ : D} (u : T.obj P ≅ D₀) :
    W.mapIso i ≪≫ e.symm ≪≫ (T.mapIso i).symm ≪≫ u =
      W.mapIso j ≪≫ b.symm ≪≫ (T.mapIso j).symm ≪≫ u := by
  have v := congrArg (· ≪≫ u) (change_iso a i j m h w e b z)
  simp only [Iso.trans_assoc] at v
  exact v

end

section Markings

variable {f N p J} (M P : MarkedFamily p J.normalization (J.structureMap f))

/-- The integral model comparison followed by change of marking induces
the same map on complexes as using the second marking directly. -/
theorem integral_change :
    (F).map (integralComparison k M).hom ≫ underlyingMap (M.change P) =
      (F).map (integralComparison k P).hom := by
  have w : (sourceRowChange M P).hom ≫ (integralRow P).hom =
      (integralRow M).hom ≫ underlyingMap (M.change P) :=
    integralRow_natural (M.change P)
  rw [integralComparison_underlying, integralComparison_underlying]
  exact integral_square _ _ (markedSourceComparison_change M P) w

local notation "reg" => regular (IB) (DiagonalChart f̂ × SimplexCategory)
local notation "arr" => beforeStrings (IB) (DiagonalChart f̂ × SimplexCategory) ⋙
  diagram (TotalFamily.functor (totalAlgebras B))

private def regularAt (M : MarkedFamily p J.normalization (J.structureMap f)) :
    ObjectProperty.FullSubcategory (reg) :=
  ⟨M.algebras, marked_kernel M⟩

private def regularArrow : regularAt M ⟶ regularAt P :=
  ObjectProperty.homMk (M.change P)

private theorem tensor_change :
    ((F) ⋙ (ext π)).map (integralComparison k M).hom ≫
        ((F) ⋙ (ext π)).map ((arr).map (regularArrow M P)) =
      ((F) ⋙ (ext π)).map (integralComparison k P).hom := by
  exact ((ext π).map_comp _ _).symm.trans (congrArg (ext π).map (integral_change k M P))

/-- A single tensor presentation serves all systems of marked Adams diagonals. -/
theorem source_independent :
    source k M = source k P := by
  have h : IsIso ((tensor (q)).app (.mk (X₀))) := tensor_kp_isIso f N p J k
  exact change_iso_tail (tensor (q)) (integralComparison k M) (integralComparison k P)
    ((arr).map (regularArrow M P)) (inferInstanceAs (Epi ((tensor (q)).app (.mk (X₀)))))
    (tensor_change k M P) (cochainTensor M) (cochainTensor P)
    ((presentation (IB) _).hom.naturality (regularArrow M P))
    ((ext π).mapIso (κ))

end Markings

local notation "src" => Functor.obj (ext π) (KpB f N k p J)
local notation "dst" => Functor.obj (V) (HomotopyCategory.mk (X₁))

/-- The tensor point sends the scalar unit to the ordinary quotient on
each marked cochain diagram. This condition uses only the integral
presentation, the scalar extension functor and the quotient of strings. -/
@[expose] def PresentsUnit (u : (src) ⟶ (dst)) : Prop :=
  ∀ M : MarkedFamily p J.normalization f̂,
    (extAdj π).homEquiv _ _ (u ≫ (V).map (toMarked k M).hom) =
      (κ).inv ≫ (F).map (integralComparison k M).hom ≫ algebraProjection IB M.algebras

section
variable {f N p J k}

private theorem unit_ext {u v : (src) ⟶ (dst)}
    (hu : PresentsUnit f N p J k u) (hv : PresentsUnit f N p J k v) : u = v := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  apply (cancel_mono ((V).map (toMarked k M).hom)).mp
  exact ((extAdj π).homEquiv _ _).injective ((hu M).trans (hv M).symm)

theorem source_presents (M : MarkedFamily p J.normalization f̂) :
    PresentsUnit f N p J k (source k M).inv := by
  intro P
  rw [source_independent k M P]
  exact toMarked_adjoint k P

end

/-- The comparison of underlying modules is determined before constructing
either crystalline arrow. It is unique even among maps that have not
been assumed to be invertible. -/
theorem tensor_point_existsUnique : ∃! u : (src) ⟶ (dst), PresentsUnit f N p J k u := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  exact ⟨(source k M).inv, source_presents M, fun _ h => unit_ext h (source_presents M)⟩

/-- The marking-independent comparison characterized by the cochain unit
on every quotient. -/
@[expose] def normalizedPoint : (src) ≅ (dst) :=
  let u := (tensor_point_existsUnique f N p J k).exists.choose
  have h : PresentsUnit f N p J k u := (tensor_point_existsUnique f N p J k).exists.choose_spec
  have hu : IsIso u := by
    obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
    rw [unit_ext h (source_presents M)]
    exact ⟨(source k M).hom, (source k M).inv_hom_id, (source k M).hom_inv_id⟩
  @asIso _ _ _ _ u hu

/-- The underlying point takes the adjunction unit to the given
ordinary projection on every integral presentation. -/
theorem normalizedPoint_unit :
    PresentsUnit f N p J k (normalizedPoint f N p J k).hom :=
  (tensor_point_existsUnique f N p J k).exists.choose_spec

section
variable {f N p J}

theorem normalizedPoint_at (M : MarkedFamily p J.normalization f̂) :
    (normalizedPoint f N p J k).hom = (source k M).inv :=
  unit_ext (normalizedPoint_unit f N p J k) (source_presents M)

end

section
variable {f N p J}

private theorem cancel_integral {C : Type*} [Category* C] {W X Y Z V₁ V₂ : C}
    (i : W ≅ X) (j : X ⟶ Y) (g : W ⟶ V₁) (v : Y ⟶ Z)
    (l : Z ⟶ V₁) (r : V₁ ⟶ V₂) (w : g = i.hom ≫ j ≫ v ≫ l) :
    i.inv ≫ g ≫ r = j ≫ v ≫ l ≫ r := by
  rw [w, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc]

/-- After cancellation of the integral presentation the unit is the
Adams comparison followed by evaluation and the quotient on cochains. -/
theorem normalizedPoint_adjoint (M : MarkedFamily p J.normalization f̂) :
    (extAdj π).homEquiv _ _
      ((normalizedPoint f N p J k).hom ≫ (V).map (toMarked k M).hom) =
        (adamsAlphaB f N k p J).inv ≫ (markedSourceComparison M).hom ≫
          (integralRow M).hom ≫ algebraProjection IB M.algebras := by
  exact ((normalizedPoint_unit f N p J k) M).trans
    (cancel_integral (κ) _ _ _ _ _ (integralComparison_underlying k M))

end

end Masullo.ADIV.PrimeComparison.CrystallineExtended
