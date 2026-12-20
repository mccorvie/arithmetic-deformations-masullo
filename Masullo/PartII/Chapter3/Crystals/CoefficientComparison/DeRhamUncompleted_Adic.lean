module
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparisonUncompleted
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter3.Crystals.EtaleTaylorEssSurj
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Tower
import Mathlib.CategoryTheory.Functor.OfSequence
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Projective
 /-!
# Effective adic stratifications on the completed chart rings

The base ideal may be zero. A generator acts nilpotently at every finite precision,
so the equations for a convergent series can be solved uniquely on each stage.
This gives the scalar completeness needed for descent of finite projectives.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Adic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 AdicComparison CompletionBridge
universe u

section Effectivity
open ChartDescent ModuleCat AdicComparison.Tower
attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

-- The vertical lifting argument from CoefficientComparisonUncompleted applies to the tower
-- of coefficient quotients. The maps on generators give precisely the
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

section Series
variable {A : Type u} [CommRing A] {J : Type} [Category J] (D : J ⥤ CommAlgCat.{u} A)
local notation "B" => (limit D : CommAlgCat A)

private theorem nil_bijective {S : Type u} [CommRing S] (d : S) (hd : IsNilpotent d) :
    Function.Bijective (fun t : ℕ → S => fun k => t k - d * t (k+1)) := by
  obtain ⟨n,hn⟩ := hd
  have ht : TauCeti.IsDerivedComplete (Ideal.span {d}) S := by
    apply TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n)
    rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero, Submodule.bot_smul]
  rw [← show ⇑(TauCeti.telescope S d) = (fun t : ℕ → S => fun n => t n - d * t (n+1)) from
    funext fun t => funext fun n => TauCeti.telescope_apply d t n]
  exact ht.bijective (Ideal.mem_span_singleton_self _)

private theorem preserve : PreservesLimitsOfShape J (forget (CommAlgCat.{u} A)) :=
  inferInstanceAs (PreservesLimitsOfShape J
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))

attribute [local instance] preserve

private theorem series (d : B) (h : ∀ i, IsNilpotent (limit.π D i d)) (a : ℕ → B) :
    ∃ y : ℕ → B, ∀ k, y k - d * y (k+1) = a k := by
  let p := fun i => (limit.π D i).hom
  have hd i := nil_bijective (p i d) (h i)
  choose z hz using fun i => (hd i).surjective (fun k => p i (a k))
  have eq {i j : J} (g : i ⟶ j) (b : B) : (D.map g).hom (p i b) = p j b :=
    ConcreteCategory.congr_hom (limit.w D g) b
  have compat {i j : J} (g : i ⟶ j) : (fun k => (D.map g).hom (z i k)) = z j := by
    apply (hd j).injective
    funext k
    change (D.map g).hom (z i k) - p j d * (D.map g).hom (z i (k+1)) = _
    conv => lhs; rw [← eq g d, ← map_mul, ← map_sub]
    exact (congrArg (D.map g).hom (congrFun (hz i) k)).trans
      ((eq g _).trans (congrFun (hz j) k).symm)
  have hl (k : ℕ) : ∃ y : B, ∀ i, p i y = z i k := by
    obtain ⟨y,hy,_⟩ := (Types.isLimit_iff _).mp
      ⟨isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit D)⟩
      (fun i => z i k) (fun {_ _} g => congrFun (compat g) k)
    exact ⟨y,hy⟩
  choose y hy using hl
  refine ⟨y, fun k => Concrete.limit_ext D _ _ fun i => ?_⟩
  change p i (y k - d * y (k+1)) = p i (a k)
  rw [map_sub, map_mul, hy, hy]
  exact congrFun (hz i) k

private theorem series_limit (d : B) (h : ∀ i, IsNilpotent (limit.π D i d)) (z : ℕ → B)
    (hz : ∀ n, d^(n+1) ∣ z (n+1) - z n) :
    ∃! x : B, ∀ n, d^(n+1) ∣ x - z n := by
  choose a ha using hz
  obtain ⟨y,hy⟩ := series D d h a
  let x := z 0 + d * y 0
  have he (k : ℕ) : x - z k = d^(k+1) * y k := by
    induction k with
    | zero => rw [pow_one, add_sub_cancel_left]
    | succ k ih =>
      rw [← sub_sub_sub_cancel_right x (z (k+1)) (z k), ih, ha, ← mul_sub, ← hy k,
        sub_sub_cancel, pow_succ d (k+1), mul_assoc]
  refine ⟨x, fun n => ⟨_,he n⟩, fun w hw => Concrete.limit_ext D w x fun i => ?_⟩
  obtain ⟨k,hk⟩ := h i
  obtain ⟨b,hb⟩ := hw k
  have e (v : B) (hv : d^(k+1) ∣ v - z k) : limit.π D i v = limit.π D i (z k) := by
    obtain ⟨c,hc⟩ := hv
    apply sub_eq_zero.mp
    rw [← map_sub, hc, map_mul, map_pow, pow_succ, hk, zero_mul, zero_mul]
  exact (e w ⟨b,hb⟩).trans (e x ⟨_,he k⟩).symm

end Series

local notation "P" => ℕ+ᵒᵈ
local notation "s(" n ")" => OrderDual.toDual (Nat.succPNat n)
section Tower
variable {A : Type u} [CommRing A] (I : Ideal A) (S : CommAlgCat.{u} A)
local notation "Q(" n ")" => coefficientIdeal I S s(n)

private theorem powers (d : A) (h : I = Ideal.span {d}) (n : ℕ) :
    Q(n) = Ideal.span {(algebraMap A S d)^(n+1)} := by
  change (I ^ (n+1)).map (algebraMap A S) = _
  rw [h, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]

private theorem nil_kernel (n : ℕ) (g : (S ⧸ Q(n+1)) →+* (S ⧸ Q(n)))
    (hg : ∀ x : S, g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x) :
    RingHom.ker g ≤ nilradical (S ⧸ Q(n+1)) := by
  intro x hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ht := Ideal.Quotient.eq_zero_iff_mem.mp ((hg x).symm.trans (RingHom.mem_ker.mp hx))
  apply mem_nilradical.mpr
  refine ⟨2, ?_⟩
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h := Ideal.pow_mem_pow ht 2
  change x^2 ∈ ((I ^ (n+1)).map (algebraMap A S))^2 at h
  change x^2 ∈ (I ^ (n+1+1)).map (algebraMap A S)
  rw [← Ideal.map_pow, ← pow_mul] at h
  exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega)) h

end Tower

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "Pairs" => Chart f × SimplexCategory
local notation "T" => Pairs × P
local notation "E" => completedAlgebras f N k
local notation "R" => completedQuotients f N k

/-- Rings on the completed diagonals before reduction by powers of the base ideal. -/
@[expose] public def rings : (Pairs)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  (opOpEquivalence _).functor ⋙ (E) ⋙ forget₂ (CommAlgCat A) CommRingCat

/-- Reduction of the completed diagonal rings to all positive powers of the base ideal. -/
@[expose] public def reductions :
    (CategoryTheory.Prod.fst (Pairs) P).op.op ⋙ rings f N k ⟶ R where
  app i := CommRingCat.ofHom (Ideal.Quotient.mk
    (coefficientIdeal G.I ((E).obj i.unop.unop.1) i.unop.unop.2))
  naturality _ _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

/-- Scalar extension to the system of coefficient quotients. -/
@[expose] public def reduce :
    ObjectProperty.FullSubcategory (FiniteCartesian (rings f N k)) ⥤
      ObjectProperty.FullSubcategory (FiniteCartesian (R)) :=
  changeSystem _ (reductions f N k)

private theorem scalar (i : Pairs) :
    ScalarLimit (A := (rings f N k).obj (op (op i))) (B := fun n => (R).obj (op (op (i,s(n)))))
      (fun n => ((reductions f N k).app (op (op (i,s(n))))).hom) := by
  obtain ⟨d,hd⟩ : ∃ d, G.I = Ideal.span {d} := by
    rcases N.principal with h | ⟨d,_,h⟩
    · exact ⟨0,h.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨d,h⟩
  let D := (Functor.curry.obj ((CategoryTheory.prod.associativity (Pairs) P P).inverse ⋙
    finiteAlgebras f N k)).obj i
  let S := (E).obj i
  let b := algebraMap A S d
  have hn (j : P × P) : IsNilpotent (limit.π D j b) := by
    refine ⟨(OrderDual.ofDual j.2).val, ?_⟩
    refine (map_pow (limit.π D j).hom b (OrderDual.ofDual j.2).val).symm.trans ?_
    apply RingHom.mem_ker.mp (completedProjection_kills f N k ((i,j.1),j.2) ?_)
    change (algebraMap A S d)^_ ∈ _
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow (hd.symm ▸ Ideal.mem_span_singleton_self d) _)
  refine ⟨fun n => Ideal.Quotient.mk_surjective (I := coefficientIdeal G.I S s(n)), ?_⟩
  intro z hz
  have eq (n : ℕ) (x y : S) :
      ((reductions f N k).app (op (op (i,s(n))))).hom x =
        ((reductions f N k).app (op (op (i,s(n))))).hom y ↔ b^(n+1) ∣ x - y := by
    change Ideal.Quotient.mk (coefficientIdeal G.I S s(n)) x = Ideal.Quotient.mk _ y ↔ _
    rw [Ideal.Quotient.eq, powers G.I S d hd, Ideal.mem_span_singleton]
  obtain ⟨w,hw,hu⟩ := series_limit D b hn z (fun n => (eq n _ _).mp (hz n))
  exact ⟨w, fun n => (eq n _ _).mpr (hw n), fun v hv => hu v fun n => (eq n _ _).mp (hv n)⟩

/-- The completed chart modules are equivalent to cartesian systems on the
tower of coefficient quotients. -/
public theorem reduce_isEquivalence : (reduce f N k).IsEquivalence := by
  let V : (Pairs × ℕᵒᵈ) ≌ T :=
    (CategoryTheory.Equivalence.refl : Pairs ≌ Pairs).prod OrderIso.pnatIsoNat.symm.dual.equivalence
  let W := V.functor.op.op ⋙ (R)
  let p : (CategoryTheory.Prod.fst (Pairs) ℕᵒᵈ).op.op ⋙ rings f N k ⟶ W :=
    Functor.whiskerLeft V.functor.op.op (reductions f N k)
  apply (change_equiv_iff V.functor.op (R) _ (reductions f N k)
    (res_of_equivalence V.functor.op (R))).mpr
  refine ccu342_tower («R» := rings f N k) (W := W) p (scalar f N k) ?_
  intro i n
  apply nil_kernel G.I ((E).obj i) n
  intro x
  change Ideal.Quotient.mk (coefficientIdeal G.I ((E).obj i) s(n)) ((E).map (𝟙 i) x) = _
  exact congrArg (Ideal.Quotient.mk (coefficientIdeal G.I ((E).obj i) s(n)))
    (ConcreteCategory.congr_hom ((E).map_id i) x)

end Masullo.ADIV.UncompletedCoefficientComparison.Adic
