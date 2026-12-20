module

public import Masullo.PartII.Chapter2.UncompletedCrystals.LevelRings
public import Masullo.PartII.Chapter3.Crystals.EtaleTaylorBridge
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
public import Mathlib.CategoryTheory.Functor.Currying
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter3.Crystals.EtaleTaylorEssSurj
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Tower
import Mathlib.CategoryTheory.Functor.OfSequence
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Projective
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! Complete, Corollary II.3.4.2.1, p. 184 (2:cor:crystal-lift). -/

public section

noncomputable section

namespace Masullo.ADIV.UncompletedCoefficientComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2
open AdicComparison CompletionBridge

universe u

section Quotients

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The extension of a power of the base ideal to an A-algebra. -/
@[expose] def coefficientIdeal (B : CommAlgCat.{u} A) (m : ℕ+ᵒᵈ) : Ideal B :=
  (I ^ (OrderDual.ofDual m).val).map (algebraMap A B)

theorem coefficientIdeal_le_comap {B C : CommAlgCat.{u} A} (b : B ⟶ C)
    {m n : ℕ+ᵒᵈ} (g : m ⟶ n) : coefficientIdeal I B m ≤ (coefficientIdeal I C n).comap b.hom := by
  unfold coefficientIdeal
  apply Ideal.map_le_iff_le_comap.mp
  change Ideal.map b.hom.toRingHom (Ideal.map _ _) ≤ _
  rw [Ideal.map_map]
  change Ideal.map (b.hom.toRingHom.comp (algebraMap A B)) _ ≤ _
  have h : b.hom.toRingHom.comp (algebraMap A B) = algebraMap A C :=
    RingHom.ext b.hom.commutes
  rw [h]
  exact Ideal.map_mono (Ideal.pow_le_pow_right (leOfHom g))

/-- Quotient by the extended power of the base ideal, with the induced maps
for algebra maps and for decreases of the coefficient precision. -/
@[expose] def coefficientQuotient : CommAlgCat.{u} A × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj B := CommAlgCat.of A (B.1 ⧸ coefficientIdeal I B.1 B.2)
  map g := CommAlgCat.ofHom (Ideal.quotientMapₐ _ g.1.hom (coefficientIdeal_le_comap I g.1 g.2))
  map_id _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext A (AlgHom.ext fun _ => rfl))
  map_comp _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext A (AlgHom.ext fun _ => rfl))

end Quotients

section Effectivity
open ChartDescent ModuleCat AdicComparison.Tower
attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

-- Adapt the vertical lifting argument of EtaleTaylorBridge to the tower
-- at each coefficient power. The maps on generators give precisely the
-- compatibility required by AdicComparison.Lift.
private theorem ccu342_effective {D : ℕᵒᵖ ⥤ CommRingCat.{u}} (c : Cone D) (hc : IsLimit c)
    (hn : ∀ k : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ k)).op).hom ∧
      RingHom.ker (D.map (homOfLE (Nat.le_succ k)).op).hom ≤ nilradical (D.obj (op (k+1)))) :
    let S := fun k : ℕ => D.obj (op k)
    let q := fun k : ℕ => (show c.pt →+* S k from (c.π.app (op k)).hom)
    let s := fun k : ℕ => (D.map (homOfLE (Nat.le_succ k)).op).hom
    ∀ (M : ∀ k, ModuleCat.{u} (S k)) (t : ∀ k, M (k+1) ⟶ (restrictScalars (s k)).obj (M k)),
      (∀ k, Module.Finite (S k) (M k) ∧ Module.Projective (S k) (M k)) →
      (∀ k, IsIso (((extendRestrictScalarsAdj (s k)).homEquiv _ _).symm (t k))) →
      Nonempty (AdicComparison.Lift (A := c.pt) (B := S) q M (fun k => t k)) := by
  intro S q s M t hf ht
  let N (k : ℕ) : ModuleCat.{u} c.pt := (restrictScalars (q k)).obj (M k)
  let r (k : ℕ) : N (k+1) ⟶ N k :=
    ModuleCat.ofHom (X := N (k+1)) (Y := N k)
      { toFun := t k
        map_add' := map_add (t k).hom
        map_smul' z x := by
          show t k (q (k+1) z • x) = q k z • t k x
          exact ((t k).hom.map_smul (q (k+1) z) (show M (k+1) from x)).trans
            (congrArg (fun a : S k => a • t k x)
              (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ k)).op) z)) }
  let K := Functor.ofOpSequence (X := N) r
  let act (k : ℕ) : Module (S k) (K.obj (op k)) := (M k).isModule
  have scalar (k : ℕ) :
      letI := act k
      letI := (q k).toAlgebra
      IsScalarTower c.pt (S k) (K.obj (op k)) := by
    let _ := act k
    let _ := (q k).toAlgebra
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have step (k : ℕ) (x : K.obj (op (k+1))) :
      t k x = K.map (homOfLE (Nat.le_succ k)).op x := by
    rw [show K.map (homOfLE (Nat.le_succ k)).op = r k from
      Functor.ofOpSequence_map_homOfLE_succ (X := N) r k]
    rfl
  have flat (k : ℕ) : Module.Finite (S k) (M k) ∧ Module.Flat (S k) (M k) :=
    let _ := (hf k).2
    ⟨(hf k).1, Module.Flat.of_projective⟩
  obtain ⟨hfin, hproj, hlim⟩ :=
    finiteProjective_limit_of_finiteFlat_of_isBaseChange D c hc K act scalar t step hn
      (hf 0) flat (fun k => DiagonalChart.scalar_extension_tmul (s k) (t k) (ht k))
  choose e he using hlim
  let a (k : ℕ) : (extendScalars (q k)).obj (limit K) ≅ M k := (e k).toModuleIso
  have ha (k : ℕ) (x : (limit K : ModuleCat.{u} c.pt)) :
      (a k).hom (gen (q k) x) = limit.π K (op k) x :=
    (he k (1 : S k) x).trans (one_smul (S k) (show M k from limit.π K (op k) x))
  refine ⟨⟨limit K, ⟨hfin, hproj⟩, a, fun k x => ?_⟩⟩
  exact (congrArg (t k) (ha (k+1) x)).trans ((step k _).trans
    ((DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (limit.w K (homOfLE (Nat.le_succ k)).op)) x).trans (ha k x).symm))

variable {C : Type*} [Category* C]
  {R : Cᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {W : (C × ℕᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
  (p : (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op ⋙ R ⟶ W)

local notation "Proj" => π (R := R) (W := W) p
local notation "Base" i:arg => R.obj (op (op i))
local notation "Lvl" i:arg k:arg => W.obj (idx i k)

private theorem ccu342_tower
    (lim : ∀ i, ScalarLimit (A := Base i) (B := fun k => Lvl i k) (Proj i))
    (hnil : ∀ i k, RingHom.ker (W.map (vert i k)).hom ≤ nilradical (Lvl i (k+1))) :
    (changeSystem (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op p).IsEquivalence := by
  apply Tower.effective p lim
  intro F i
  let v {m n : ℕ} (h : n ≤ m) : idx i m ⟶ idx i n :=
    (show (i, OrderDual.toDual m) ⟶ (i, OrderDual.toDual n)
      from (𝟙 i, homOfLE h)).op.op
  let D : ℕᵒᵖ ⥤ CommRingCat.{u} :=
    { obj := fun n => Lvl i n.unop
      map := fun f => W.map (v (leOfHom f.unop))
      map_id := fun _ => W.map_id _
      map_comp := fun f g => by
        rw [← W.map_comp]
        apply congrArg W.map
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _) }
  have comm {n m : ℕ} (h : n ≤ m) (x : Base i) :
      W.map (v h) (Proj i m x) = Proj i n x :=
    (ConcreteCategory.congr_hom (p.naturality (v h)).symm x).trans
      (congrArg (Proj i n) (ConcreteCategory.congr_hom (R.map_id _) x))
  let c : Cone D := ⟨Base i, fun n => p.app (idx i n.unop), fun _ _ f =>
    (Category.id_comp _).trans (CommRingCat.hom_ext (RingHom.ext (comm (leOfHom f.unop))).symm)⟩
  have hc : Nonempty (IsLimit c) := by
    refine Nonempty.map (fun t => isLimitOfReflects (forget CommRingCat) (c := c) t) ?_
    apply (Types.isLimit_iff _).mpr
    intro s hs
    choose z hz using fun k => (lim i).onto k (s (op k))
    obtain ⟨x,hx,hu⟩ := (lim i).glue z (fun k => (comm (Nat.le_succ k) _).symm.trans
      ((congrArg (W.map (vert i k)) (hz (k+1))).trans
        ((hs (homOfLE (Nat.le_succ k)).op).trans (hz k).symm)))
    exact ⟨x, fun n => (hx n.unop).trans (hz _), fun y hy =>
      hu y (fun k => (hy (op k)).trans (hz k).symm)⟩
  have hs (k : ℕ) : Function.Surjective (W.map (vert i k)).hom := by
    intro y
    obtain ⟨x,rfl⟩ := (lim i).onto k y
    exact ⟨_, comm (Nat.le_succ k) x⟩
  exact ccu342_effective c hc.some (fun k => ⟨hs k, hnil i k⟩)
    (fun k => F.obj.obj (idx i k)) (fun k => F.obj.map (vert i k))
    (fun k => F.property.1 (idx i k)) (fun k => by
      have h := F.property.2 (vert i k)
      rw [chartPullback_eq] at h
      exact h)

end Effectivity

section

-- Transport compatible residues across the fixed-power comparison, keeping
-- track of the projections used by changeSystem.
private theorem ccu342_scalar {B : Type u} [CommRing B] (S : Masullo.System B)
    {E : CommRingCat.{u}} {W : ℕ → CommRingCat.{u}} (p : ∀ n, E →+* W n)
    (e : E ≃+* S.limit) (q : ∀ n, B →+* W n)
    (hs : ∀ n, Function.Surjective (q n)) (hk : ∀ n, S.level n = RingHom.ker (q n))
    (he : ∀ n y x, p n y = q n x → (e y).val n = Ideal.Quotient.mk _ x) :
    ScalarLimit (A := E) (B := W) p := by
  let a (n : ℕ) : (B ⧸ S.level n) ≃+* W n :=
    (Ideal.quotEquivOfEq (hk n)).trans (RingHom.quotientKerEquivOfSurjective (hs n))
  have h (n : ℕ) (y : E) : a n ((e y).val n) = p n y := by
    obtain ⟨x,hx⟩ := hs n (p n y)
    rw [he n y x hx.symm]
    exact hx
  have eq (n : ℕ) (x y : E) : p n x = p n y ↔ (e x).val n = (e y).val n := by
    rw [← h, ← h, (a n).injective.eq_iff]
  constructor
  · intro n y
    obtain ⟨z,rfl⟩ := (a n).surjective y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,hx⟩ := e.surjective (S.of b)
    exact ⟨x, (h n x).symm.trans (congrArg (fun t : S.limit => a n (t.val n)) hx)⟩
  intro z hz
  let y := fun n => (e (z n)).val n
  have hy : y ∈ S.limit := TauCeti.mem_ringTowerLimit.mpr fun n =>
    (S.compat (e (z (n+1))) (Nat.le_succ n)).trans ((eq n _ _).mp (hz n))
  obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
  have proj (n : ℕ) : (e x).val n = y n := by
    have hval := congrArg (fun t : S.limit => t.val n) hx
    exact hval
  refine ⟨x, fun n => (eq n _ _).mpr (proj n), ?_⟩
  intro w hw
  apply e.injective
  rw [hx]
  exact Subtype.ext (funext fun n => (eq n _ _).mp (hw n))

end

section SiteModel

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable (choice : AllOrders.Choice)

local notation "Prec" => ℕ+ᵒᵈ
local notation "Diagonals" => Chart f × SimplexCategory
local notation "Pfac" => EtaleChart f N choice
local notation "Underlying" => forget₂ (CommAlgCat A) CommRingCat
local notation "Cart(" R ")" => ObjectProperty.FullSubcategory (FiniteCartesian R)

/-- The coordinate algebra of an affine étale object, with scalars from A. -/
@[expose] def siteAlgebra (W : Pfacᵒᵖ) : CommAlgCat.{u} A :=
  letI := (EtaleChart.scalars N choice W.unop).toAlgebra
  CommAlgCat.of A W.unop.W.left.unop

/-- The rings of affine étale objects with their structure homomorphisms from A. -/
@[expose] def siteAlgebras : Pfacᵒᵖ ⥤ CommAlgCat.{u} A where
  obj := siteAlgebra f N choice
  map {V W} g :=
    letI := (EtaleChart.scalars N choice V.unop).toAlgebra
    letI := (EtaleChart.scalars N choice W.unop).toAlgebra
    CommAlgCat.ofHom (X := V.unop.W.left.unop) (Y := W.unop.W.left.unop)
      { g.unop.pullback.hom with
        commutes' := RingHom.congr_fun (EtaleChart.scalars_comp g.unop) }
  map_id _ := ConcreteCategory.ext rfl
  map_comp _ _ := ConcreteCategory.ext rfl

/-- The values of the coefficient quotients on the affine étale basis of the site.
The product index records both restrictions on the site and reductions of the power of I. -/
@[expose] def siteQuotients : (Pfac × Precᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  (prodOpEquiv Pfac (Precᵒᵖ)).functor ⋙
    (siteAlgebras f N choice).prod (opOpEquivalence Prec).functor ⋙ coefficientQuotient G.I ⋙ Underlying

/-- Paper: Complete Definition II.3.4.1.1, p. 182. A finite locally free
crystal with completed coefficients is a finite cartesian system on the quotient
rings whose restriction to the original étale topology at each power is a sheaf. -/
@[expose] def IsCompletedCrystal : ObjectProperty
    (PresheafOfModulesOfCommRing.{u} (siteQuotients f N choice)) :=
  fun F => FiniteCartesian (siteQuotients f N choice) F ∧ ∀ m : ℕ+,
    Presheaf.IsSheaf (EtaleChart.topology f N choice)
      ((PresheafOfModules.pushforward₀OfCommRingCat
        ((𝟭 Pfac).prod' ((Functor.const Pfac).obj (op (OrderDual.toDual m)))) (siteQuotients f N choice)).obj F).presheaf

/-- The double diagram of rings B^{m,r}_{U,V,a} of (II.3.3.2.3). -/
@[expose] def finiteAlgebras : (Index f × Prec) ⥤ CommAlgCat.{u} A :=
  (levelFunctor f N choice).prod (𝟭 Prec) ⋙ coefficientQuotient G.I

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The chart algebra E in each degree
is the inverse limit of the finite algebras over both the factorial order and the
coefficient precision. -/
@[expose] def completedAlgebras : Diagonals ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj ((CategoryTheory.prod.associativity Diagonals Prec Prec).inverse ⋙
    finiteAlgebras f N choice) ⋙ lim

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The coefficient tower on the
completed diagonal algebras, with every chart map and every cosimplicial map. -/
@[expose] def completedQuotients : (Diagonals × Prec)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  (opOpEquivalence _).functor ⋙ (completedAlgebras f N choice).prod (𝟭 Prec) ⋙
    coefficientQuotient G.I ⋙ Underlying

local notation "Grid" => Index f × Prec
local notation "Tower" => Diagonals × Prec

/-- The finite coefficient rings in the variance used for module presheaves. -/
@[expose] def finiteRings : Gridᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  (opOpEquivalence Grid).functor ⋙ finiteAlgebras f N choice ⋙ Underlying

/-- The whole chart, retaining the coefficient precision. -/
@[expose] def wholeWithPrecision : Gridᵒᵖ ⥤ Pfac × Precᵒᵖ :=
  (prodOpEquiv (Index f) Prec).functor ⋙ (wholeDiagram f N choice).prod (𝟭 _)

/-- The algebra of the whole chart is the chart algebra. The maps from the
chart algebras here are induced by the structure morphisms of the whole charts. -/
theorem wholeRingComparison_exists :
    ∃ e : (wholeWithPrecision f N choice).op ⋙ siteQuotients f N choice ≅
        finiteRings f N choice,
      ∀ (i : Gridᵒᵖᵒᵖ) (x : (levelFunctor f N choice).obj i.unop.unop.1),
        e.inv.app i (Ideal.Quotient.mk
          (coefficientIdeal G.I ((levelFunctor f N choice).obj i.unop.unop.1) i.unop.unop.2) x) =
        Ideal.Quotient.mk (coefficientIdeal G.I (siteAlgebra f N choice
          (op ((wholeDiagram f N choice).obj (op i.unop.unop.1)))) i.unop.unop.2) x := by
  let B (i : Gridᵒᵖᵒᵖ) := (levelFunctor f N choice).obj i.unop.unop.1
  let W (i : Gridᵒᵖᵒᵖ) := op ((wholeDiagram f N choice).obj (op i.unop.unop.1))
  let P (i : Gridᵒᵖᵒᵖ) := coefficientIdeal G.I (B i) i.unop.unop.2
  let Q (i : Gridᵒᵖᵒᵖ) : Ideal (B i) :=
    coefficientIdeal G.I (siteAlgebra f N choice (W i)) i.unop.unop.2
  have eqIdeal (i : Gridᵒᵖᵒᵖ) : Q i = P i := by
    change Ideal.map ((Spec.preimage (𝟙 (Spec (CommRingCat.of (B i))))).hom.comp
      (algebraMap A (B i))) _ = _
    rw [Spec.preimage_id, CommRingCat.hom_id, RingHom.id_comp]
    rfl
  let component (i : Gridᵒᵖᵒᵖ) :
      ((wholeWithPrecision f N choice).op ⋙ siteQuotients f N choice).obj i ≅
        (finiteRings f N choice).obj i :=
    (Ideal.quotEquivOfEq (R := B i) (eqIdeal i)).toCommRingCatIso
  refine ⟨NatIso.ofComponents component (fun {i j} g => ?_), ?_⟩
  · apply CommRingCat.hom_ext
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Q i) x
    rfl
  · intro i x
    rfl

/-- Evaluate the completed-coefficient crystal on each whole chart at each
coefficient precision. -/
@[expose] def evaluateCrystal :
    (IsCompletedCrystal f N choice).FullSubcategory ⥤ Cart(finiteRings f N choice) :=
  ObjectProperty.ιOfLE (fun _ h => h.1) ⋙ changeSystem (wholeWithPrecision f N choice).op
    (wholeRingComparison_exists f N choice).choose.hom

/-- Reindex a double chart level by its chart, simplex, and coefficient power. -/
@[expose] def forgetFactorialOrder : Grid ⥤ Tower :=
  ((CategoryTheory.Prod.fst Diagonals Prec).prod (𝟭 Prec))

/-- Projection of E to B^{m,r}, with m and r independent. -/
@[expose] def completedProjection (i : Grid) :
    (completedAlgebras f N choice).obj i.1.1 ⟶ (finiteAlgebras f N choice).obj i :=
  limit.π ((Functor.curry.obj ((CategoryTheory.prod.associativity Diagonals Prec Prec).inverse ⋙
    finiteAlgebras f N choice)).obj i.1.1) (i.1.2, i.2)

theorem completedProjection_kills (i : Grid) :
    coefficientIdeal G.I ((completedAlgebras f N choice).obj i.1.1) i.2 ≤
      RingHom.ker (completedProjection f N choice i).hom := by
  let B := (levelFunctor f N choice).obj i.1
  let J := coefficientIdeal G.I B i.2
  let q := Ideal.Quotient.mk J
  let g := (completedProjection f N choice i).hom
  have h : g.toRingHom.comp (algebraMap A ((completedAlgebras f N choice).obj i.1.1)) =
      q.comp (algebraMap A B) := RingHom.ext g.commutes
  change Ideal.map (algebraMap A ((completedAlgebras f N choice).obj i.1.1))
    (G.I ^ (OrderDual.ofDual i.2).val) ≤ RingHom.ker g.toRingHom
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, h]
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap A B) ha)

/-- The completed chart quotient maps to the finite factorial level at the
same coefficient power. -/
@[expose] def quotientProjection (i : Grid) :
    (completedQuotients f N choice).obj (op (op (i.1.1, i.2))) ⟶
      (finiteRings f N choice).obj (op (op i)) :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (completedProjection f N choice i).hom.toRingHom
    (fun _ hx => completedProjection_kills f N choice i hx))

private theorem sw330_06_completedProjection_naturality {i j : Grid} (g : i ⟶ j) :
    (completedAlgebras f N choice).map g.1.1 ≫ completedProjection f N choice j =
      completedProjection f N choice i ≫ (finiteAlgebras f N choice).map g := by
  let D := Functor.curry.obj ((CategoryTheory.prod.associativity Diagonals Prec Prec).inverse ⋙
    finiteAlgebras f N choice)
  let p : (i.1.2, i.2) ⟶ (j.1.2, j.2) := (g.1.2, g.2)
  change limMap (D.map g.1.1) ≫ limit.π _ (j.1.2, j.2) = limit.π _ (i.1.2, i.2) ≫ _
  rw [limMap_π, ← limit.w (D.obj i.1.1) p, Category.assoc]
  let mid : Grid := ((i.1.1, j.1.2), j.2)
  let p₁ : i ⟶ mid := ((𝟙 _, g.1.2), g.2)
  let p₂ : mid ⟶ j := ((g.1.1, 𝟙 _), 𝟙 _)
  let R := finiteAlgebras f N choice
  change limit.π (D.obj i.1.1) (i.1.2, i.2) ≫ R.map p₁ ≫ R.map p₂ =
    limit.π (D.obj i.1.1) (i.1.2, i.2) ≫ R.map g
  have hg : p₁ ≫ p₂ = g :=
    Prod.ext (Prod.ext (Category.id_comp _) (Category.comp_id _)) (Category.comp_id _)
  exact congrArg (fun t : R.obj i ⟶ R.obj j => limit.π (D.obj i.1.1) (i.1.2, i.2) ≫ t)
    ((R.map_comp p₁ p₂).symm.trans (congrArg (fun t : i ⟶ j => R.map t) hg))

theorem quotientProjection_naturality {i j : Gridᵒᵖᵒᵖ} (g : i ⟶ j) :
    ((forgetFactorialOrder f).op.op ⋙ completedQuotients f N choice).map g ≫
      quotientProjection f N choice j.unop.unop =
    quotientProjection f N choice i.unop.unop ≫ (finiteRings f N choice).map g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := coefficientIdeal G.I ((completedAlgebras f N choice).obj i.unop.unop.1.1) i.unop.unop.2) x
  exact ConcreteCategory.congr_hom
    (sw330_06_completedProjection_naturality f N choice g.unop.unop) y

/-- The finite factorial projections commute with every map of the three
indices and every coefficient reduction. -/
@[expose] def quotientProjections :
    (forgetFactorialOrder f).op.op ⋙ completedQuotients f N choice ⟶ finiteRings f N choice :=
  ⟨fun i => quotientProjection f N choice i.unop.unop,
    fun {_ _} g => quotientProjection_naturality f N choice g⟩

/-- Extend scalars from the completed chart quotients to the finite factorial levels. -/
@[expose] def truncateStratification :
    Cart(completedQuotients f N choice) ⥤ Cart(finiteRings f N choice) :=
  changeSystem (forgetFactorialOrder f).op.op (quotientProjections f N choice)

section SpecialFibre

/-- The same polynomial presentation as in the construction of the chart
rings, now packaged for the reduction map to the ordinary PD envelope. -/
@[expose] def chartPresentation [Smooth f] (i : Diagonals) :
    letI := (chartScalars f i.1.U).toAlgebra
    AllOrders.Presentation G i.1.U.left.unop (i.1.Variables i.2.len) :=
  letI := (chartScalars f i.1.U).toAlgebra
  { finite := inferInstanceAs (Finite (Fin (i.2.len + 1) × i.1.V))
    gen := fun v => v.2.val
    adjoin := by
      rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
      intro x
      obtain ⟨p, hp⟩ := i.1.generates x
      refine ⟨MvPolynomial.rename (fun v : i.1.V => ((0, v) : i.1.Variables i.2.len)) p, ?_⟩
      exact (MvPolynomial.eval₂Hom_rename (chartScalars f i.1.U)
        (fun v : i.1.V => ((0, v) : i.1.Variables i.2.len)) (fun v => v.2.val) p).trans hp
    smooth := by
      have : Etale i.1.U.hom := i.1.U.prop
      have h : Smooth (Spec.map (CommRingCat.ofHom (chartScalars f i.1.U))) := by
        rw [chartScalars_map]
        infer_instance
      exact RingHom.Smooth.toAlgebra ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h) }

/-- The reduction of Adams fractions for the actual chart, with the
values on polynomials and kernel prescribed by the reduction interface. -/
@[expose] def chartReduction [Smooth f] (i : Diagonals) :
    letI := (chartScalars f i.1.U).toAlgebra
    (chartPresentation f i).Reduction N choice :=
  letI := (chartScalars f i.1.U).toAlgebra
  (AllOrders.exists_reduction_proved (chartPresentation f i) N choice).some

/-- Insertion of the first coefficient precision, with all chart and simplex arrows. -/
@[expose] def atFirst : Diagonals ⥤ Tower :=
  (𝟭 Diagonals).prod' ((Functor.const Diagonals).obj (OrderDual.toDual (1 : ℕ+)))

section
variable {B : Type u} [CommRing B] [Algebra A B]
local notation "d(" n ")" => OrderDual.toDual (n : ℕ)

-- Compare a limiting cone with compatible residues by the first isomorphism
-- theorem at each stage. Record the effect on every representative.
private theorem ccu338_limit (T : Masullo.System B)
    (D : ℕᵒᵈ ⥤ CommAlgCat.{u} A) (c : Cone D) (hc : IsLimit c)
    (q : ∀ n : ℕ, B →ₐ[A] D.obj d(n))
    (hs : ∀ n, Function.Surjective (q n))
    (hk : ∀ n, T.level n = RingHom.ker (q n))
    (hw : ∀ {n m : ℕ} (g : d(n) ⟶ d(m)) (x : B), D.map g (q n x) = q m x) :
    letI := FactorialLimit.limitAlgebra T A
    ∃ e : c.pt ≃ₐ[A] T.limit, ∀ (n : ℕ) (y : c.pt) (x : B),
      c.π.app d(n) y = q n x → (e y).val n = Ideal.Quotient.mk _ x := by
  let := FactorialLimit.limitAlgebra T A
  let a (n : ℕ) : (B ⧸ T.level n) ≃ₐ[A] D.obj d(n) :=
    (Ideal.quotientEquivAlgOfEq A (hk n)).trans (Ideal.quotientKerAlgEquivOfSurjective (hs n))
  have w {n m : ℕ} (g : d(n) ⟶ d(m)) (z : B ⧸ T.level n) :
      D.map g (a n z) = a m (Ideal.Quotient.factor (T.anti (leOfHom g)) z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hw g x
  let p (n : ℕ) := (a n).symm.toAlgHom.comp (c.π.app d(n)).hom
  have hp (n : ℕ) (x : c.pt) : a n (p n x) = c.π.app d(n) x := (a n).apply_symm_apply _
  let r : c.pt →ₐ[A] T.limit := {
    toFun := fun x => ⟨fun n => p n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
      apply (a n).injective
      let g : d(n+1) ⟶ d(n) := homOfLE (Nat.le_succ n)
      exact (w g _).symm.trans ((congrArg (D.map g) (hp _ x)).trans
        ((ConcreteCategory.congr_hom (c.w g) x).trans (hp _ x).symm))⟩
    map_zero' := Subtype.ext (funext fun n => map_zero (p n))
    map_one' := Subtype.ext (funext fun n => map_one (p n))
    map_add' := fun x y => Subtype.ext (funext fun n => map_add (p n) x y)
    map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (p n) x y)
    commutes' := fun z => Subtype.ext (funext fun n => (p n).commutes z) }
  let l (n : ℕ) : T.limit →ₐ[A] D.obj d(n) :=
    (a n).toAlgHom.comp { (Pi.evalRingHom _ n).comp T.limit.subtype with commutes' := fun _ => rfl }
  let s : Cone D := {
    pt := CommAlgCat.of A T.limit
    π := { app := fun n => CommAlgCat.ofHom (l (OrderDual.ofDual n))
           naturality := fun {i j} g => by
             apply CommAlgCat.hom_ext
             apply AlgHom.ext
             intro x
             exact ((w g (x.val _)).trans (congrArg (a _) (T.compat x (leOfHom g)))).symm } }
  have hl (n : ℕ) (x : T.limit) : p n (hc.lift s x) = x.val n :=
    (a n).injective ((hp n _).trans (ConcreteCategory.congr_hom (hc.fac s d(n)) x))
  have hi : CommAlgCat.ofHom r ≫ hc.lift s = 𝟙 c.pt := by
    apply hc.hom_ext
    intro n
    rw [Category.assoc, hc.fac]
    exact CommAlgCat.hom_ext (AlgHom.ext (hp (OrderDual.ofDual n)))
  refine ⟨AlgEquiv.ofBijective r ⟨Function.LeftInverse.injective
    (g := fun x => hc.lift s x) (fun x => ConcreteCategory.congr_hom hi x),
    fun x => ⟨hc.lift s x, Subtype.ext (funext fun n => hl n x)⟩⟩, ?_⟩
  intro n y x h
  exact (a n).injective ((hp n y).trans h)

end

section
variable {B : Type u} [CommRing B] [Algebra A B]

private theorem ccu338_pairKer (J : Ideal B) (I : Ideal A) :
    J ⊔ I.map (algebraMap A B) =
      RingHom.ker ((Ideal.Quotient.mkₐ A (I.map (algebraMap A (B ⧸ J)))).comp
        (Ideal.Quotient.mkₐ A J)) := by
  let q := Ideal.Quotient.mk J
  have h : algebraMap A (B ⧸ J) = q.comp (algebraMap A B) := by rfl
  change _ = RingHom.ker ((Ideal.Quotient.mk _).comp q)
  rw [← RingHom.comap_ker, Ideal.mk_ker, h, ← Ideal.map_map,
    Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
  rw [Ideal.mk_ker, sup_comm]

-- For fixed k, take the cofinal path (n+1,k+n) through the two precisions.
private def ccu338_diag (T : Masullo.System B) (I : Ideal A) (k : ℕ+) : Masullo.System B where
  level n := T.level n ⊔ (I ^ (k.val + n)).map (algebraMap A B)
  anti := fun _ _ h => sup_le_sup (T.anti h)
    (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left h _)))

-- A colon estimate for T survives the addition of the coefficient powers.
-- Subtract the I^(k+n) part before dividing by the generator of I^k.
private theorem ccu338_diagHyp (T : Masullo.System B) (I : Ideal A) (k : ℕ+)
    (h : FactorialLimit.ReductionHypotheses T (I ^ k.val)) :
    FactorialLimit.ReductionHypotheses (ccu338_diag T I k) (I ^ k.val) := by
  rcases h with h | ⟨x,hx,hI,hc⟩
  · exact Or.inl h
  refine Or.inr ⟨x,hx,hI,fun n => ?_⟩
  obtain ⟨m,hm,hdiv⟩ := hc n
  refine ⟨k.val + m, by omega, fun y hy => ?_⟩
  obtain ⟨z,hz,t,ht,he⟩ := Submodule.mem_sup.mp hy
  have ht' : t ∈ Ideal.span {algebraMap A B x} *
      (I ^ (k.val + n)).map (algebraMap A B) := by
    have H : t ∈ (I ^ (k.val + (k.val + n))).map (algebraMap A B) :=
      Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_left (Nat.add_le_add_left hm _) _)) ht
    rwa [pow_add I k.val, hI, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at H
  obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht'
  apply Submodule.mem_sup.mpr
  refine ⟨y - v, hdiv _ ?_, v, hv, sub_add_cancel _ _⟩
  rw [mul_sub, ← he, add_sub_cancel_right]
  exact T.anti (by omega : m ≤ k.val + m) hz

private theorem ccu338_reduce (T : Masullo.System B) (I : Ideal A) (k : ℕ+)
    (h : FactorialLimit.ReductionHypotheses T (I ^ k.val))
    {E : Type u} [CommRing E] [Algebra A E]
    (e : letI := FactorialLimit.limitAlgebra (ccu338_diag T I k) A
         E ≃ₐ[A] (ccu338_diag T I k).limit) :
    ∃ a : (E ⧸ (I ^ k.val).map (algebraMap A E)) ≃+*
        (T.addIdeal ((I ^ k.val).map (algebraMap A B))).limit,
      ∀ (n : ℕ) (y : E) (x : B), (e y).val n = Ideal.Quotient.mk _ x →
        (a (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
  let S := ccu338_diag T I k
  let L := (I ^ k.val).map (algebraMap A B)
  let := FactorialLimit.limitAlgebra S A
  let := FactorialLimit.reducedAlgebra S (I ^ k.val)
  have he : (I ^ k.val).map (algebraMap A S.limit) =
      ((I ^ k.val).map (algebraMap A E)).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, RingHom.ext (f := e.toRingEquiv.toRingHom.comp (algebraMap A E))
      (g := algebraMap A S.limit) e.commutes]
  let b := (Ideal.quotientEquiv _ _ e.toRingEquiv he).trans
    (FactorialLimit.quotientEquiv S (I ^ k.val) (ccu338_diagHyp T I k h)).toRingEquiv
  have eq (n : ℕ) : (S.addIdeal L).level n = (T.addIdeal L).level n := by
    change T.level n ⊔ (I ^ (k.val + n)).map (algebraMap A B) ⊔ L = T.level n ⊔ L
    have hl : (I ^ (k.val + n)).map (algebraMap A B) ≤ L :=
      Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_right k.val n))
    rw [sup_assoc, sup_eq_right.mpr hl]
  let d := (S.addIdeal L).cofinal (T.addIdeal L) id id monotone_id monotone_id
    (fun n => (eq n).le) (fun n => (eq n).ge) (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨b.trans d, fun n y x hx => ?_⟩
  have hb : (b (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
    exact (FactorialLimit.quotientEquiv_apply S (I ^ k.val) (ccu338_diagHyp T I k h) (e y) n).trans
      ((congrArg (Ideal.Quotient.factor (show S.level n ≤ S.level n ⊔ L from le_sup_left)) hx).trans
        (Ideal.Quotient.factor_mk _ _))
  exact congrArg (Ideal.quotientMap _ (RingHom.id B) (show (S.addIdeal L).level n ≤
    ((T.addIdeal L).level n).comap (RingHom.id B) from (eq n).le)) hb

end

section
local notation "r(" n ")" => OrderDual.toDual (Nat.succPNat n)
private def ccu338_m (k : ℕ+) (n : ℕ) : ℕ+ := ⟨k.val + n, Nat.add_pos_left k.pos n⟩
local notation "m(" k "," n ")" => OrderDual.toDual (ccu338_m k n)

private def ccu338_path (k : ℕ+) : ℕᵒᵈ ⥤ Prec × Prec where
  obj n := (r(OrderDual.ofDual n), m(k,OrderDual.ofDual n))
  map g := (homOfLE (Nat.succ_le_succ (leOfHom g)), homOfLE (Nat.add_le_add_left (leOfHom g) k.val))

private theorem ccu338_initial (k : ℕ+) : (ccu338_path k).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · rintro ⟨a,b⟩
    let x := (OrderDual.ofDual a).val
    let y := (OrderDual.ofDual b).val
    exact ⟨OrderDual.toDual (x+y), ⟨(homOfLE (show x ≤ x+y+1 by omega),
      homOfLE (show y ≤ k.val + (x+y) by omega))⟩⟩
  · exact fun {_ c} _ _ => ⟨c, 𝟙 _, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

variable [Smooth f] (i : Chart f × SimplexCategory)

local notation "B" => AllOrders.adams N
  (Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) choice
  (Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i)))
local notation "J(" n ")" => AllOrders.Normalized.factorialLevel N choice
  (Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) (Nat.succPNat n)
local notation "K(" n "," k ")" => coefficientIdeal (AllOrders.Prism.I G)
  (Functor.obj (levelFunctor f N choice) (i,r(n))) (OrderDual.toDual k)

private def ccu338_q (n : ℕ) (k : ℕ+) :
    B →ₐ[A] (finiteAlgebras f N choice).obj ((i,r(n)),OrderDual.toDual k) :=
  (Ideal.Quotient.mkₐ A ((G.I ^ k.val).map (algebraMap A (B ⧸ J(n))))).comp
    (Ideal.Quotient.mkₐ A J(n))

private theorem ccu338_ker (n : ℕ) (k : ℕ+) :
    letI := (chartScalars f i.1.U).toAlgebra
    ((chartPresentation f i).system N choice).level n ⊔
      (G.I ^ k.val).map (algebraMap A B) = RingHom.ker (ccu338_q f N choice i n k) := by
  let := (chartScalars f i.1.U).toAlgebra
  exact (congrArg (fun L : Ideal B => L ⊔ (G.I ^ k.val).map (algebraMap A B))
    ((chartPresentation f i).weighted_eq_factorialLevel N choice n.succPNat)).trans
    (ccu338_pairKer J(n) (G.I ^ k.val))

-- Reduction along the cofinal path yields the actual projection to each
-- (n+1,k), by compatibility with the coefficient transition.
private theorem ccu338_comparison (k : ℕ+) :
    letI := (chartScalars f i.1.U).toAlgebra
    let S : Masullo.System B := ((chartPresentation f i).system N choice).addIdeal
      ((G.I ^ k.val).map (algebraMap A B))
    ∃ a : ((completedAlgebras f N choice).obj i ⧸
        coefficientIdeal G.I ((completedAlgebras f N choice).obj i) (OrderDual.toDual k)) ≃+* S.limit,
      ∀ (n : ℕ) (y : (completedAlgebras f N choice).obj i) (x : B),
        completedProjection f N choice ((i,r(n)),OrderDual.toDual k) y = ccu338_q f N choice i n k x →
        (a (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
  let := (chartScalars f i.1.U).toAlgebra
  let T := (chartPresentation f i).system N choice
  let D := (Functor.curry.obj ((CategoryTheory.prod.associativity Diagonals Prec Prec).inverse ⋙
    finiteAlgebras f N choice)).obj i
  have : (ccu338_path k).Initial := ccu338_initial k
  let hc := (Functor.Initial.isLimitWhiskerEquiv (ccu338_path k) (limit.cone D)).symm (limit.isLimit D)
  let q := fun n : ℕ => ccu338_q f N choice i n (OrderDual.ofDual m(k,n))
  have hs (n) : Function.Surjective (q n) := by
    intro v
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (I := K(n,ccu338_m k n)) v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := J(n)) t
    exact ⟨x,ht⟩
  have hw {n l : ℕ} (g : OrderDual.toDual n ⟶ OrderDual.toDual l) (x : B) :
      (ccu338_path k ⋙ D).map g (q n x) = q l x := by
    exact congrArg (q l) (Subtype.ext
      (RingHom.congr_fun (N.renameLocalization_id (σ := i.1.Variables i.2.len)) x.val))
  obtain ⟨e,he⟩ := ccu338_limit (ccu338_diag T G.I k) (ccu338_path k ⋙ D) _ hc q hs
    (fun n => ccu338_ker f N choice i n (ccu338_m k n)) hw
  obtain ⟨a,ha⟩ := ccu338_reduce T G.I k
    ((chartPresentation f i).fac_reduction_hypotheses N choice k) e
  refine ⟨a, fun n y x hx => ?_⟩
  obtain ⟨z,hz⟩ := hs n (completedProjection f N choice ((i,r(n)),m(k,n)) y)
  refine (ha n y z (he n y z hz.symm)).trans (Ideal.Quotient.eq.mpr ?_)
  apply (ccu338_ker f N choice i n k).ge
  refine (map_sub (ccu338_q f N choice i n k) z x).trans (sub_eq_zero.mpr ?_)
  let g : (r(n),m(k,n)) ⟶ (r(n),OrderDual.toDual k) :=
    (𝟙 _, homOfLE (Nat.le_add_right k.val n))
  have w : D.map g (q n z) = ccu338_q f N choice i n k z :=
    congrArg (ccu338_q f N choice i n k) (Subtype.ext
      (RingHom.congr_fun (N.renameLocalization_id (σ := i.1.Variables i.2.len)) z.val))
  exact w.symm.trans ((congrArg (D.map g) hz).trans
    ((ConcreteCategory.congr_hom (limit.w D g) y).trans hx))

private theorem ccu338_first :
    letI := (chartScalars f i.1.U).toAlgebra
    let S : Masullo.System B := ((chartPresentation f i).system N choice).addIdeal
      (G.I.map (algebraMap A B))
    ∃ a : ((completedAlgebras f N choice).obj i ⧸
        coefficientIdeal G.I ((completedAlgebras f N choice).obj i) (OrderDual.toDual (1 : ℕ+))) ≃+*
        S.limit,
      ∀ (n : ℕ) (y : (completedAlgebras f N choice).obj i) (x : B),
        completedProjection f N choice ((i,r(n)),OrderDual.toDual (1 : ℕ+)) y =
          ccu338_q f N choice i n 1 x →
        (a (Ideal.Quotient.mk _ y)).val n = Ideal.Quotient.mk _ x := by
  let := (chartScalars f i.1.U).toAlgebra
  have h := ccu338_comparison f N choice i 1
  have he : G.I ^ (1 : ℕ+).val = G.I := pow_one _
  rw [he] at h
  exact h

private theorem ccu338_component (hc : G.IsICrystalline) :
    letI := (chartScalars f i.1.U).toAlgebra
    ∃ a : ((atFirst f).op.op ⋙ completedQuotients f N choice).obj (op (op i)) ≅ etalePDRing f i,
      ∀ (n : ℕ) (y : (completedAlgebras f N choice).obj i) (x : B),
        completedProjection f N choice ((i,r(n)),OrderDual.toDual (1 : ℕ+)) y =
          ccu338_q f N choice i n 1 x →
        (a.hom (Ideal.Quotient.mk (coefficientIdeal G.I ((completedAlgebras f N choice).obj i)
          (OrderDual.toDual (1 : ℕ+))) y)).val n =
          Ideal.Quotient.mk ((chartPresentation f i).pdLevels.level n)
            ((chartReduction f N choice i).hom x) := by
  let := (chartScalars f i.1.U).toAlgebra
  obtain ⟨a,ha⟩ := ccu338_first f N choice i
  let ρ := chartReduction f N choice i
  let := FactorialLimit.reducedAlgebra ((chartPresentation f i).system N choice) G.I
  let := (chartPresentation f i).pdLimitAlgebra
  refine ⟨(a.trans (ρ.reducedEquiv hc).toRingEquiv).toCommRingCatIso, fun n y x h => ?_⟩
  exact (ρ.reducedEquiv_val hc (a (Ideal.Quotient.mk _ y)) n).trans
    (congrArg (Ideal.quotientMap _ ρ.hom (ρ.reduced_le_pd n)) (ha n y x h))

end

section
variable [Smooth f] {i j : Chart f × SimplexCategory}
open MvPolynomial in
private theorem ccu338_natural (g : i ⟶ j)
    (n : ℕ) (x : AllOrders.adams N (i.1.Variables i.2.len) choice (i.1.kernel i.2.len))
    (y : etalePDRing f i) :
    letI := (chartScalars f i.1.U).toAlgebra
    letI := (chartScalars f j.1.U).toAlgebra
    y.val n = Ideal.Quotient.mk ((chartPresentation f i).pdLevels.level n)
        ((chartReduction f N choice i).hom x) →
    ((etalePDMap_exists f g).choose y).val n =
      Ideal.Quotient.mk ((chartPresentation f j).pdLevels.level n)
        ((chartReduction f N choice j).hom (N.adamsMap choice (Chart.substitute g.1 g.2)
          (Chart.kernel_substitute g.1 g.2) x)) := by
  let := (chartScalars f i.1.U).toAlgebra
  let := (chartScalars f j.1.U).toAlgebra
  intro h
  let b : i.1.U.left.unop →ₐ[A ⧸ G.I] j.1.U.left.unop :=
    { g.1.base.left.unop.hom with commutes' := RingHom.congr_fun (chartScalars_comp f g.1.base) }
  let s : AllOrders.Substitution (chartPresentation f i) (chartPresentation f j) :=
    AllOrders.Substitution.rename b (Chart.substitute g.1 g.2) (fun _ => rfl)
  have hm : (etalePDMap_exists f g).choose = pdMap s.pdMap_isDPMorphism := by
    apply (etalePDMap_exists f g).choose_spec.unique
    refine ⟨s.pdMap,s.pdMap_isDPMorphism,fun a => ?_, fun v => ?_,rfl⟩
    · exact (RingHom.congr_fun s.pdMap_comp_algebraMap (C a)).trans
        (congrArg (chartPresentation f j).pdEnvelope.algebraMap.toRingHom (s.reducedHom_C a))
    · have hx : s.reducedHom (MvPolynomial.X v) = MvPolynomial.X (Chart.substitute g.1 g.2 v) := by
        simp only [AllOrders.Substitution.reducedHom, eval₂Hom_X', s,
          AllOrders.Substitution.rename, rename_X, map_X]
      exact (RingHom.congr_fun s.pdMap_comp_algebraMap (MvPolynomial.X v)).trans
        (congrArg (chartPresentation f j).pdEnvelope.algebraMap.toRingHom hx)
  rw [hm]
  exact (congrArg (Ideal.quotientMap _ s.pdMap (pd_le s.pdMap_isDPMorphism n)) h).trans
    (congrArg (Ideal.Quotient.mk _) (s.pdMap_comp_reduction N choice
      (chartReduction f N choice i) (chartReduction f N choice j) x).symm)

end

/-- Paper: Complete Theorem II.3.4.1.3, pp. 182–183. The first coefficient
quotient identifies with the completed ordinary PD diagram. At each factorial
order the comparison is induced by the reduction of the Adams fractions. -/
theorem firstPDComparison_exists [Smooth f] (hc : G.IsICrystalline) :
    ∃ e : (atFirst f).op.op ⋙ completedQuotients f N choice ≅ etaleCompletedPD f,
      ∀ (i : Diagonals) (n : ℕ) (y : (completedAlgebras f N choice).obj i),
        let j : Grid := ((i, OrderDual.toDual (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)),
          OrderDual.toDual (1 : ℕ+))
        letI := (chartScalars f i.1.U).toAlgebra
        ∀ (x : AllOrders.adams N (i.1.Variables i.2.len) choice (i.1.kernel i.2.len)),
          completedProjection f N choice j y = Ideal.Quotient.mk
            (coefficientIdeal G.I ((levelFunctor f N choice).obj j.1) j.2)
            (Ideal.Quotient.mk (N.factorialLevel choice (i.1.ideal_le_kernel i.2.len)
              (OrderDual.ofDual j.1.2)) x) →
          (e.hom.app (op (op i)) (Ideal.Quotient.mk
              (coefficientIdeal G.I ((completedAlgebras f N choice).obj i) j.2) y)).val n =
            Ideal.Quotient.mk ((chartPresentation f i).pdLevels.level n) ((chartReduction f N choice i).hom x) := by
  let e := fun i => (ccu338_component f N choice i hc).choose
  have he := fun i => (ccu338_component f N choice i hc).choose_spec
  refine ⟨NatIso.ofComponents (fun i => e i.unop.unop) ?_, fun i => he i⟩
  intro i j g
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  let a := i.unop.unop
  let b := j.unop.unop
  let m := OrderDual.toDual (1 : ℕ+)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective
    (I := coefficientIdeal G.I ((completedAlgebras f N choice).obj a) m) z
  apply Subtype.ext
  funext n
  let r := OrderDual.toDual n.succPNat
  let p : ((a,r),m) ⟶ ((b,r),m) := ((g.unop.unop,𝟙 r),𝟙 m)
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective
    (I := coefficientIdeal G.I ((levelFunctor f N choice).obj (a,r)) m)
    (completedProjection f N choice ((a,r),m) y)
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective
    (I := N.factorialLevel choice (a.1.ideal_le_kernel a.2.len) n.succPNat) t
  let l := g.unop.unop
  let x' := N.adamsMap choice (Chart.substitute l.1 l.2) (Chart.kernel_substitute l.1 l.2) x
  have h' : completedProjection f N choice ((b,r),m) ((completedAlgebras f N choice).map l y) =
      ccu338_q f N choice b n 1 x' :=
    (ConcreteCategory.congr_hom (sw330_06_completedProjection_naturality f N choice p) y).trans
      (congrArg ((finiteAlgebras f N choice).map p) ht.symm)
  exact (he b n _ x' h').trans (ccu338_natural f N choice l n x _ (he a n y x ht.symm)).symm

section

open Masullo.PartII.Chapter3.EffectivityUncompleted
local notation "r(" n ")" => OrderDual.toDual (Nat.succPNat n)

-- Fix the coefficient power and put the factorial order last, starting at one.
private def ccu342_reindex : (Tower × ℕᵒᵈ) ≌ Grid :=
  let swap := (CategoryTheory.Prod.braiding Prec ℕᵒᵈ).trans
    (OrderIso.pnatIsoNat.symm.dual.equivalence.prod (CategoryTheory.Equivalence.refl : Prec ≌ Prec))
  ((CategoryTheory.prod.associativity Diagonals Prec ℕᵒᵈ).trans
    ((CategoryTheory.Equivalence.refl : Diagonals ≌ Diagonals).prod swap)).trans
      (CategoryTheory.prod.associativity Diagonals Prec Prec).symm

variable [Smooth f] (i : Chart f × SimplexCategory) (k : ℕ+)
local notation "Adams" => AllOrders.adams N
  (Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) choice
  (Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i)))
local notation "level(" n ")" => ((i,r(n)),OrderDual.toDual k)

private theorem ccu342_limit :
    ScalarLimit
      (A := (completedQuotients f N choice).obj (op (op (i,OrderDual.toDual k))))
      (B := fun n => (finiteRings f N choice).obj (op (op level(n))))
      (fun n => (quotientProjection f N choice level(n)).hom) := by
  let := (chartScalars f i.1.U).toAlgebra
  let S : Masullo.System Adams := ((chartPresentation f i).system N choice).addIdeal
    ((G.I ^ k.val).map (algebraMap A Adams))
  obtain ⟨e,he⟩ := ccu338_comparison f N choice i k
  refine ccu342_scalar S (E := (completedQuotients f N choice).obj (op (op (i,OrderDual.toDual k))))
    (W := fun n => (finiteRings f N choice).obj (op (op level(n))))
    (fun n => (quotientProjection f N choice level(n)).hom) e
    (fun n => (ccu338_q f N choice i n k).toRingHom)
    (fun n => truncationMk_surjective N choice i.1 i.2.len k n.succPNat)
    (fun n => ccu338_ker f N choice i n k) ?_
  intro n z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective
    (I := coefficientIdeal G.I ((completedAlgebras f N choice).obj i) (OrderDual.toDual k)) z
  exact he n y

-- The transition kernel lies in the augmentation kernel of the higher level.
private theorem ccu342_nil (hc : G.IsICrystalline) (n : ℕ) :
    RingHom.ker (truncationMap N choice i.1 i.2.len (le_refl k)
      (show n.succPNat ≤ (n+1).succPNat from Nat.le_succ _)).hom.toRingHom ≤
        nilradical (truncation N choice i.1 i.2.len k (n+1).succPNat) := by
  intro x hx
  apply mem_nilradical.mpr
  apply augmentation_ker_nil N choice hc i.1 i.2.len k (n+1).succPNat x
  exact RingHom.mem_ker.mpr ((augmentation_truncationMap N choice i.1 i.2.len
    (le_refl k) (show n.succPNat ≤ (n+1).succPNat from Nat.le_succ _) x).symm.trans
      ((congrArg (augmentation N choice i.1 i.2.len k n.succPNat) (RingHom.mem_ker.mp hx)).trans
        (map_zero _)))

end

/-- Effectivity of finite projectives along the factorial tower at every
coefficient power, simultaneously with the chart maps. -/
theorem truncateStratification_isEquivalence [Smooth f] (hc : G.IsICrystalline) :
    (truncateStratification f N choice).IsEquivalence := by
  let V := (ccu342_reindex f).functor
  let W := finiteRings f N choice
  let R := completedQuotients f N choice
  let p : (CategoryTheory.Prod.fst Tower ℕᵒᵈ).op.op ⋙ R ⟶ V.op.op ⋙ W :=
    Functor.whiskerLeft V.op.op (quotientProjections f N choice)
  apply (change_equiv_iff V.op W _ (quotientProjections f N choice)
    (res_of_equivalence V.op W)).mpr
  exact ccu342_tower (R := R) (W := V.op.op ⋙ W) p
    (fun i => ccu342_limit f N choice i.1 (OrderDual.ofDual i.2))
    (fun i n => ccu342_nil f N choice i.1 (OrderDual.ofDual i.2) hc n)

/-- Restriction of the completed-coefficient crystal to the stratifying
diagram, obtained by taking the factorial inverse limits of its chart values. -/
@[expose] def crystalStratification [Smooth f] (hc : G.IsICrystalline) :
    (IsCompletedCrystal f N choice).FullSubcategory ⥤ Cart(completedQuotients f N choice) :=
  letI := truncateStratification_isEquivalence f N choice hc
  evaluateCrystal f N choice ⋙ (truncateStratification f N choice).asEquivalence.inverse

/-- The first coefficient reduction of an adic stratification, transported
along the comparison induced by reduction of fractions. -/
@[expose] def firstStratification [Smooth f] (hc : G.IsICrystalline) :
    Cart(completedQuotients f N choice) ⥤ EtaleStratified N f :=
  changeSystem (atFirst f).op.op (firstPDComparison_exists f N choice hc).choose.hom

/-- Read the connection from the Taylor stratification on the complete PD
diagonals of the original affine étale charts. -/
@[expose] def taylorEvaluation [Smooth f] (hc : G.IsICrystalline) :
    EtaleStratified N f ⥤ UncompletedTaylorBundle N f :=
  etaleEvaluation f N (adicCharts (completedCrystalSpace N f)
    (completedCrystalSpace_isICrystalline N f hc)) hc

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Taylor expansion and evaluation
give inverse functors for all affine étale presentations. -/
theorem taylorEvaluation_isEquivalence [Smooth f] (hc : G.IsICrystalline) :
    (taylorEvaluation f N hc).IsEquivalence := by
  exact etaleEvaluation_isEquivalence f N
    (adicCharts (completedCrystalSpace N f) (completedCrystalSpace_isICrystalline N f hc)) hc

/-- The étale Taylor stratification of the specified bundle with connection. -/
@[expose] def taylorStratification [Smooth f] (hc : G.IsICrystalline) (M : UncompletedTaylorBundle N f) :
    EtaleStratified N f :=
  letI := taylorEvaluation_isEquivalence f N hc
  (taylorEvaluation f N hc).asEquivalence.inverse.obj M

/-- Reduce a completed-coefficient crystal at the first power and take its
horizontal special fibre over the original residue ring. -/
@[expose] def specialFibre [Smooth f] (hc : G.IsICrystalline) :
    (IsCompletedCrystal f N choice).FullSubcategory ⥤ UncompletedTaylorBundle N f :=
  crystalStratification f N choice hc ⋙ firstStratification f N choice hc ⋙ taylorEvaluation f N hc

section

private theorem ccu338_pushout {R S T : CommRingCat.{u}} (f : R ⟶ S) (I : Ideal R)
    (q : S ⟶ T) (hs : Function.Surjective q.hom) (hk : RingHom.ker q.hom = I.map f.hom) :
    ∃ p : CommRingCat.of (R ⧸ I) ⟶ T, IsPushout f (CommRingCat.ofHom (Ideal.Quotient.mk I)) q p := by
  let a := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have h : I ≤ RingHom.ker (q.hom.comp f.hom) := by
    rw [← RingHom.comap_ker, hk]
    exact Ideal.le_comap_map
  let p := CommRingCat.ofHom (Ideal.Quotient.lift I (q.hom.comp f.hom) (fun _ hx => h hx))
  have hw : f ≫ q = a ≫ p := rfl
  refine ⟨p, IsPushout.mk' hw (fun _ _ _ e _ => CommRingCat.hom_ext (RingHom.ext fun x => ?_)) ?_⟩
  · obtain ⟨y,rfl⟩ := hs x
    exact ConcreteCategory.congr_hom e y
  intro E b c w
  have hl : RingHom.ker q.hom ≤ RingHom.ker b.hom := by
    rw [hk, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (ConcreteCategory.congr_hom w x).trans
      ((congrArg c.hom (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero c.hom))
  obtain ⟨s,hs'⟩ := hs.hasRightInverse
  let d := CommRingCat.ofHom (q.hom.liftOfRightInverse s hs' ⟨b.hom,hl⟩)
  have hd : q ≫ d = b := CommRingCat.hom_ext (RingHom.liftOfRightInverse_comp _ _ _ _)
  refine ⟨d, hd, CommRingCat.hom_ext (RingHom.ext fun x => ?_)⟩
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  have he : a ≫ p ≫ d = a ≫ c := by rw [← Category.assoc, ← hw, Category.assoc, hd, w]
  exact ConcreteCategory.congr_hom he y

private theorem ccu338_smallEtale_forget_continuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  let : Category.{u} (MorphismProperty.Over @Etale ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{u}) @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale) S le_rfl
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Full :=
    inferInstanceAs (Scheme.Etale.forget S).Full
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Faithful :=
    inferInstanceAs (Scheme.Etale.forget S).Faithful
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget @Etale ⊤ S) (S.overGrothendieckTopology @Etale)

private theorem ccu338_ulift_int_ringHom_ext {B : Type u} [CommRing B] (φ ψ : ULift.{u} ℤ →+* B) :
    φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := ULift.ringEquiv.symm.surjective x
  exact RingHom.congr_fun (Subsingleton.elim (φ.comp ULift.ringEquiv.symm.toRingHom)
    (ψ.comp ULift.ringEquiv.symm.toRingHom)) x

private def ccu338_affineLinePoints (B : CommRingCat.{u}) :
    (Spec B ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) ≃ B :=
  Spec.homEquiv.trans
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun a => CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) a)
      left_inv := fun _ => CommRingCat.hom_ext
        (Polynomial.ringHom_ext' (ccu338_ulift_int_ringHom_ext _ _) (Polynomial.eval₂_X _ _))
      right_inv := fun _ => Polynomial.eval₂_X _ _ }

private theorem ccu338_affineLinePoints_natural {B C : CommRingCat.{u}} (f : B ⟶ C)
    (g : Spec B ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) :
    ccu338_affineLinePoints C (Spec.map f ≫ g) = f (ccu338_affineLinePoints B g) := by
  change (Spec.preimage (Spec.map f ≫ g)).hom Polynomial.X =
    f.hom ((Spec.preimage g).hom Polynomial.X)
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

variable {R : CommRingCat.{u}} (I : Ideal R)
  (Q : (Spec R).AffineEtaleᵒᵖ ⥤ CommRingCat.{u}) (q : affineEtaleRings (Spec R) ⟶ Q)

-- Spec of a quotient on the affine étale site is a base change of
-- the closed immersion on the whole chart.
private theorem ccu338_square (W : (Spec R).AffineEtaleᵒᵖ)
    (hs : Function.Surjective (q.app W).hom)
    (hk : RingHom.ker (q.app W).hom = I.map (Spec.preimage W.unop.hom).hom) :
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∃ e : Spec (Q.obj W) ≅ pullback W.unop.hom j,
      e.hom ≫ pullback.fst _ _ = Spec.map (q.app W) := by
  obtain ⟨p,hp⟩ := ccu338_pushout (Spec.preimage W.unop.hom) I (q.app W) hs hk
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ hp
  rw [Spec.map_preimage] at h
  exact ⟨h.isoPullback, h.isoPullback_hom_fst⟩

-- Pull back the representable sheaf of affine-line points along the
-- closed immersion, then restrict it to the affine étale basis.
private theorem ccu338_affineSheaf (hs : ∀ W, Function.Surjective (q.app W).hom)
    (hk : ∀ W, RingHom.ker (q.app W).hom = I.map (Spec.preimage W.unop.hom).hom) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology (Spec R)) (Q ⋙ forget CommRingCat) := by
  have h : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    exact Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{u}.Subcanonical := .of_le h
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := ccu338_smallEtale_forget_continuous (Spec R)
  let L := Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))
  have hL : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj L) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h₁ := (Over.forget (Spec (CommRingCat.of (R ⧸ I)))).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over _) hL
  have h₂ := (Over.pullback j).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over (Spec R)) h₁
  have h₃ := (Scheme.Etale.forget (Spec R)).op_comp_isSheaf_of_isSheaf_type
    (Spec R).smallEtaleTopology h₂
  have h₄ := (Scheme.AffineEtale.Spec (Spec R)).op_comp_isSheaf_of_isSheaf_type
    (Scheme.AffineEtale.topology (Spec R)) h₃
  choose e he using fun W => ccu338_square I Q q W (hs W) (hk W)
  refine Presieve.isSheaf_iso _ (NatIso.ofComponents (fun W =>
    ((Iso.homCongr (e W).symm (Iso.refl L)).trans (ccu338_affineLinePoints (Q.obj W))).toIso) ?_) h₄
  intro U V g
  let t : pullback V.unop.hom j ⟶ pullback U.unop.hom j :=
    ((Over.pullback j).map ((Scheme.Etale.forget _).map
      ((Scheme.AffineEtale.Spec _).map g.unop))).left
  have ht : t ≫ pullback.fst U.unop.hom j =
      pullback.fst V.unop.hom j ≫ Spec.map g.unop.left.unop := pullback.lift_fst _ _ _
  have hn : (e V).hom ≫ t = Spec.map (Q.map g) ≫ (e U).hom := by
    apply (cancel_mono (pullback.fst U.unop.hom j)).mp
    have hn' := (Spec.map_comp ((affineEtaleRings (Spec R)).map g) (q.app V)).symm.trans
      ((congrArg Spec.map (q.naturality g)).trans (Spec.map_comp (q.app U) (Q.map g)))
    refine (Category.assoc (e V).hom t (pullback.fst U.unop.hom j)).trans ?_
    refine (congrArg ((e V).hom ≫ ·) ht).trans ?_
    refine (Category.assoc (e V).hom (pullback.fst V.unop.hom j)
      (Spec.map g.unop.left.unop)).symm.trans ?_
    refine (congrArg (· ≫ Spec.map g.unop.left.unop) (he V)).trans ?_
    exact hn'.trans ((congrArg (Spec.map (Q.map g) ≫ ·) (he U).symm).trans
      (Category.assoc _ _ _).symm)
  ext (x : pullback U.unop.hom j ⟶ L)
  change ccu338_affineLinePoints _ ((e V).hom ≫ (t ≫ x) ≫ 𝟙 L) =
    Q.map g (ccu338_affineLinePoints _ ((e U).hom ≫ x ≫ 𝟙 L))
  rw [Category.comp_id, Category.comp_id]
  exact (congrArg (ccu338_affineLinePoints (Q.obj V))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) hn).trans (Category.assoc _ _ _)))).trans
      (ccu338_affineLinePoints_natural _ _)

end

section

private def ccu338_slice (m : ℕ+) : Pfac ⥤ Pfac × Precᵒᵖ :=
  (𝟭 Pfac).prod' ((Functor.const Pfac).obj (op (OrderDual.toDual m)))

private theorem ccu338_ringSheaf (m : ℕ+) :
    Presieve.IsSheaf (EtaleChart.topology f N choice)
      (((ccu338_slice f N choice m).op ⋙ siteQuotients f N choice) ⋙ forget CommRingCat) := by
  apply EtaleChart.isSheaf_of_atIndex
  intro i
  let V := EtaleChart.atIndex N choice i
  let S := (levelFunctor f N choice).obj i
  let R := CommRingCat.of S
  let Q := V.op ⋙ (ccu338_slice f N choice m).op ⋙ siteQuotients f N choice
  let J := (G.I ^ m.val).map (algebraMap A S)
  let K (W : (Spec R).AffineEtaleᵒᵖ) :=
    coefficientIdeal G.I (siteAlgebra f N choice (V.op.obj W)) (OrderDual.toDual m)
  let q : affineEtaleRings (Spec R) ⟶ Q :=
    { app := fun W => CommRingCat.ofHom (Ideal.Quotient.mk (K W))
      naturality := fun _ _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl) }
  refine ccu338_affineSheaf (R := R) J Q q (fun W => Ideal.Quotient.mk_surjective (I := K W)) ?_
  intro W
  have h : RingHom.ker (Ideal.Quotient.mk (K W)) = K W := Ideal.mk_ker
  exact h.trans (Ideal.map_map _ _).symm

private theorem ccu338_completed {F : PresheafOfModulesOfCommRing.{u} (siteQuotients f N choice)}
    (h : FiniteCartesian (siteQuotients f N choice) F) : IsCompletedCrystal f N choice F := by
  refine ⟨h,fun m => ?_⟩
  let V := ccu338_slice f N choice m
  let R := siteQuotients f N choice
  let M := (res V R).obj ⟨F,h⟩
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun X S hS => projective_sheafFor (R := V.op ⋙ R) M.obj M.property S
    (ccu338_ringSheaf f N choice m S hS)

-- At fixed precision the map to the whole chart is a terminal factorization.
private theorem ccu338_res :
    (res (wholeWithPrecision f N choice) (siteQuotients f N choice)).IsEquivalence := by
  apply res_factor
  intro Y
  let i : Gridᵒᵖᵒᵖ := op (op (Y.unop.1.index, Y.unop.2.unop))
  refine ⟨i, (show Y.unop ⟶ (wholeWithPrecision f N choice).obj i.unop from
    (EtaleChart.toWhole Y.unop.1, 𝟙 _)).op, fun j g => ?_⟩
  let t : j.unop.unop ⟶ i.unop.unop := (g.unop.1.indices, g.unop.2.unop)
  refine ⟨t.op.op, ?_, fun u hu => ?_⟩
  · apply Quiver.Hom.unop_inj
    exact Prod.ext (EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _))))
      (Category.comp_id g.unop.1.indices)) (Category.id_comp g.unop.2)
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    apply Prod.ext
    · exact (Category.comp_id u.unop.unop.1).symm.trans
        (congrArg (fun a => a.unop.1.indices) hu)
    · exact Subsingleton.elim _ _

private theorem ccu338_change {C K : Type*} [Category* C] [Category* K]
    (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u}) {S : Kᵒᵖ ⥤ CommRingCat.{u}}
    (e : V.op ⋙ R ≅ S) (h : (res V R).IsEquivalence) :
    (changeSystem V.op e.hom).IsEquivalence := by
  let H := changeSystem (𝟭 _) (R := V.op ⋙ R) (W := S) e.hom
  have : H.IsEquivalence := change_iso e
  obtain ⟨a⟩ := change_comp V.op (R := R) (W := V.op ⋙ R)
    (𝟙 (V.op ⋙ R)) (𝟭 _) (T := S) e.hom e.hom (fun _ => rfl)
  obtain ⟨b⟩ := change_res V R (𝟭 _) (S := R) (𝟙 _)
  let c := Functor.isoWhiskerRight (change_id R).some (res V R)
  let d : changeSystem V.op e.hom ≅ res V R ⋙ H :=
    a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  exact Functor.isEquivalence_of_iso d.symm

private theorem ccu338_evaluate : (evaluateCrystal f N choice).IsEquivalence := by
  let h : IsCompletedCrystal f N choice ≤ FiniteCartesian (siteQuotients f N choice) :=
    fun _ h => h.1
  have : (ObjectProperty.ιOfLE h).IsEquivalence :=
    (ObjectProperty.isEquivalence_ιOfLE_iff h).mpr
      (fun _ hF => (IsCompletedCrystal f N choice).le_isoClosure _ (ccu338_completed f N choice hF))
  have := ccu338_change (wholeWithPrecision f N choice) (siteQuotients f N choice)
    (wholeRingComparison_exists f N choice).choose (ccu338_res f N choice)
  exact inferInstanceAs (ObjectProperty.ιOfLE h ⋙ changeSystem (wholeWithPrecision f N choice).op
    (wholeRingComparison_exists f N choice).choose.hom).IsEquivalence

private theorem ccu338_crystals [Smooth f] (hc : G.IsICrystalline) :
    (crystalStratification f N choice hc).IsEquivalence := by
  have := ccu338_evaluate f N choice
  have := truncateStratification_isEquivalence f N choice hc
  exact inferInstanceAs (evaluateCrystal f N choice ⋙
    (truncateStratification f N choice).asEquivalence.inverse).IsEquivalence

end

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Clause c1. A completed-coefficient
lift exists exactly when the Taylor stratification extends to the compatible
finite projective systems on the completed quotient diagrams. -/
theorem lift_criterion [Smooth f] (hc : G.IsICrystalline) (M : UncompletedTaylorBundle N f) :
    (∃ F, Nonempty ((specialFibre f N choice hc).obj F ≅ M)) ↔
      ∃ S, Nonempty ((firstStratification f N choice hc).obj S ≅ taylorStratification f N hc M) := by
  have := ccu338_crystals f N choice hc
  have := taylorEvaluation_isEquivalence f N hc
  let C := crystalStratification f N choice hc
  let r := firstStratification f N choice hc
  let V := taylorEvaluation f N hc
  constructor
  · rintro ⟨F,⟨e⟩⟩
    exact ⟨C.obj F, ⟨V.asEquivalence.unitIso.app (r.obj (C.obj F)) ≪≫
      V.asEquivalence.inverse.mapIso e⟩⟩
  · rintro ⟨S,⟨e⟩⟩
    exact ⟨C.objPreimage S, ⟨V.mapIso (r.mapIso (C.objObjPreimageIso S) ≪≫ e) ≪≫
      V.asEquivalence.counitIso.app M⟩⟩

section

private theorem ccu338_closed {C D : Type*} [Category* C] [Category* D]
    (r : C ⥤ D) (T : D) : (Identified r T).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := by
    have : IsIso i.hom.left := (CostructuredArrow.proj r T).map_isIso i.hom
    rw [identified_iff_isIso, ← isIso_comp_left_iff (r.map i.hom.left), CostructuredArrow.w]
    exact identified_iff_isIso.mp hX

-- Pass to the inverse Taylor equivalence on arrows, then use its unit
-- to recover a map out of the given first-level stratification.
private theorem ccu338_identified {B C D E : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E]
    (L : B ⥤ C) [L.IsEquivalence] (r : C ⥤ D) (V : D ≌ E) (M : E) :
    let h := L ⋙ r ⋙ V.functor
    let T := V.inverse.obj M
    ∃ e : (Identified h M).FullSubcategory ≌ (Identified r T).FullSubcategory,
      ∃ a : e.functor ⋙ (Identified r T).ι ⋙ CostructuredArrow.proj r T ≅
          (Identified h M).ι ⋙ CostructuredArrow.proj h M ⋙ L,
        ∀ F, F.obj.hom =
          V.functor.map (r.map (a.inv.app F) ≫ (e.functor.obj F).obj.hom) ≫
            V.counitIso.hom.app M := by
  intro h T
  let u : r ≅ (r ⋙ V.functor) ⋙ V.inverse :=
    r.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft r V.unitIso ≪≫
      (Functor.associator r V.functor V.inverse).symm
  let e : CostructuredArrow h M ≌ CostructuredArrow r T :=
    (CostructuredArrow.pre L (r ⋙ V.functor) M).asEquivalence.trans
      ((CostructuredArrow.post (r ⋙ V.functor) V.inverse M).asEquivalence.trans
        (CostructuredArrow.mapNatIso u.symm))
  have he : (Identified r T).inverseImage e.functor = Identified h M := by
    funext X
    apply propext
    rw [ObjectProperty.prop_inverseImage_iff, identified_iff_isIso, identified_iff_isIso]
    exact (isIso_comp_left_iff (u.hom.app (L.obj X.left)) (V.inverse.map X.hom)).trans
      (isIso_iff_of_reflects_iso _ V.inverse)
  have := ccu338_closed r T
  refine ⟨e.congrFullSubcategory he, Iso.refl _, fun F => ?_⟩
  let X := L.obj F.obj.left
  have hu : u.hom.app X = V.unit.app (r.obj X) := by
    exact (Category.id_comp _).trans (Category.comp_id _)
  change F.obj.hom = V.functor.map (r.map (𝟙 X) ≫
    u.hom.app X ≫ V.inverse.map F.obj.hom) ≫ V.counit.app M
  rw [r.map_id, Category.id_comp, hu, Functor.map_comp, Category.assoc]
  symm
  refine (congrArg (V.functor.map (V.unit.app (r.obj X)) ≫ ·)
    (V.counit_naturality F.obj.hom)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ F.obj.hom) (V.functor_unit_comp (r.obj X))).trans (Category.id_comp _))

end

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Clause c2. The categories of
identified lifts and identified extensions are equivalent over chart evaluation.
The identification at the first level induces the horizontal identification
by evaluation of the Taylor stratification. -/
theorem lift_criterion_identified [Smooth f] (hc : G.IsICrystalline) (M : UncompletedTaylorBundle N f) :
    let r := firstStratification f N choice hc
    let T := taylorStratification f N hc M
    let h := specialFibre f N choice hc
    letI := taylorEvaluation_isEquivalence f N hc
    ∃ e : (Identified h M).FullSubcategory ≌ (Identified r T).FullSubcategory,
      ∃ a : e.functor ⋙ (Identified r T).ι ⋙ CostructuredArrow.proj r T ≅
          (Identified h M).ι ⋙ CostructuredArrow.proj h M ⋙ crystalStratification f N choice hc,
        ∀ F, F.obj.hom =
          (taylorEvaluation f N hc).map (r.map (a.inv.app F) ≫ (e.functor.obj F).obj.hom) ≫
            (taylorEvaluation f N hc).asEquivalence.counitIso.hom.app M := by
  have := ccu338_crystals f N choice hc
  have := taylorEvaluation_isEquivalence f N hc
  exact ccu338_identified (crystalStratification f N choice hc)
    (firstStratification f N choice hc) (taylorEvaluation f N hc).asEquivalence M

end SpecialFibre

section
attribute [local instance] finiteCartesian_isMonoidal
variable [Smooth f]

private def ccu338_unit {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) : Cart(R) :=
  ⟨PresheafOfModules.unit _, finiteCartesian_unit _⟩

private theorem ccu338_unitEvaluation (D : AdicCharts (completedCrystalSpace N f))
    (hc : G.IsICrystalline) :
    Nonempty ((etaleEvaluation f N D hc).obj (ccu338_unit (etaleCompletedPD f)) ≅
      (fromCompleted N f).obj (TaylorModel.unit D)) := by
  let F := uncompletedTaylorModel N f hc D
  let R := (adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings
  let e : ccu338_unit R ≅ (etaleToOpen N f D).obj (ccu338_unit (etaleCompletedPD f)) :=
    changeSystemUnit (openSimplex f N).op.op (R := etaleCompletedPD f) (W := R)
      (openPDComparison f N D).inv
  let b : ccu338_unit R ≅ F.equivalence.functor.obj (TaylorModel.unit D) :=
    ObjectProperty.isoMk _ F.unitIso
  exact ⟨(fromCompleted N f).mapIso (F.equivalence.inverse.mapIso (e.symm ≪≫ b) ≪≫
    (F.equivalence.unitIso.app (TaylorModel.unit D)).symm)⟩

private theorem ccu338_unitLift (hc : G.IsICrystalline) :
    let D := adicCharts (completedCrystalSpace N f) (completedCrystalSpace_isICrystalline N f hc)
    let M := (fromCompleted N f).obj (TaylorModel.unit D)
    let F := PresheafOfModules.unit (siteQuotients f N choice ⋙ forget₂ _ RingCat)
    ∃ hF : IsCompletedCrystal f N choice F,
      Nonempty ((specialFibre f N choice hc).obj ⟨F, hF⟩ ≅ M) ∧
      Nonempty ((firstStratification f N choice hc).obj (ccu338_unit (completedQuotients f N choice)) ≅
        taylorStratification f N hc M) := by
  intro D M F
  have hF : IsCompletedCrystal f N choice F :=
    ccu338_completed f N choice (finiteCartesian_unit _)
  let U := ccu338_unit (completedQuotients f N choice)
  let W := ccu338_unit (finiteRings f N choice)
  let T := truncateStratification f N choice
  have : T.IsEquivalence := truncateStratification_isEquivalence f N choice hc
  let b : W ≅ (evaluateCrystal f N choice).obj ⟨F,hF⟩ :=
    changeSystemUnit (wholeWithPrecision f N choice).op (wholeRingComparison_exists f N choice).choose.hom
  let c : W ≅ T.obj U :=
    changeSystemUnit (forgetFactorialOrder f).op.op (quotientProjections f N choice)
  let d : (crystalStratification f N choice hc).obj ⟨F,hF⟩ ≅ U :=
    T.asEquivalence.inverse.mapIso (b.symm ≪≫ c) ≪≫ (T.asEquivalence.unitIso.app U).symm
  let r := firstStratification f N choice hc
  let V := taylorEvaluation f N hc
  have : V.IsEquivalence := taylorEvaluation_isEquivalence f N hc
  let a : (ccu338_unit (etaleCompletedPD f) : EtaleStratified N f) ≅ r.obj U :=
    changeSystemUnit (atFirst f).op.op (firstPDComparison_exists f N choice hc).choose.hom
  let e : V.obj (r.obj U) ≅ M :=
    V.mapIso a.symm ≪≫ (ccu338_unitEvaluation f N D hc).some
  exact ⟨hF, ⟨V.mapIso (r.mapIso d) ≪≫ e⟩,
    ⟨V.asEquivalence.unitIso.app (r.obj U) ≪≫ V.asEquivalence.inverse.mapIso e⟩⟩

private theorem ccu338_nonzero (D D' : AdicCharts (completedCrystalSpace N f))
    (a : GlobalCris.Chart (uncompletedSituation f)) (r : a.base.R)
    (h : ((fromCompleted N f).obj (TaylorModel.unit D)).conn.nabla a r ≠ 0) :
    ((fromCompleted N f).obj (TaylorModel.unit D')).conn.nabla a r ≠ 0 := by
  rw [uncompletedUnit_nabla] at h ⊢
  exact h

end

/-- The unit lift on the affine line over the uncompleted cyclotomic prism.
The witness has a nonzero connection operator on a section and admits both
Adams algebras. -/
theorem cyclotomic_unit_lift_witness :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      G.I = Ideal.span {Polynomial.X - 1} ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (hc : G.IsICrystalline)
          (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
        let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
          Spec.map e.toCommRingCatIso.hom
        ∃ hg : Smooth g,
          letI := hg
          ∃ M : UncompletedTaylorBundle N g,
            (∃ (a : GlobalCris.Chart (uncompletedSituation g)) (x : a.sections M.sheaf),
              M.conn.nabla a x ≠ 0) ∧
            ∀ choice : AllOrders.Choice,
              let F := PresheafOfModules.unit (siteQuotients g N choice ⋙ forget₂ _ RingCat)
              ∃ hF : IsCompletedCrystal g N choice F,
                Nonempty ((specialFibre g N choice hc).obj ⟨F, hF⟩ ≅ M) ∧
                Nonempty ((firstStratification g N choice hc).obj
                  ⟨PresheafOfModules.unit _, finiteCartesian_unit _⟩ ≅
                    taylorStratification g N hc M) := by
  obtain ⟨G,_,_,hI,hi,N,hc,e,_,hg,_,D,_,_,_,a,_,_,r,hr⟩ := uncompleted_taylorBridge_witness
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
    Spec.map e.toCommRingCatIso.hom
  let D' := adicCharts (completedCrystalSpace N g) (completedCrystalSpace_isICrystalline N g hc)
  exact ⟨G,hI,hi,N,hc,e,hg,(fromCompleted N g).obj (TaylorModel.unit D'),
    ⟨a,r,ccu338_nonzero g N D D' a r hr⟩, fun k => ccu338_unitLift g N k hc⟩

end SiteModel

end Masullo.ADIV.UncompletedCoefficientComparison
