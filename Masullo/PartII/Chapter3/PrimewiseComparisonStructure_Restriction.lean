module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction_Imports

/-!
# Restriction of the marked diagram and finite reductions

Complete, Theorem II.3.7.1.2, p. 202. An étale restriction changes only
the structure morphism of each presentation. Equality on polynomials
therefore identifies the completed rings and their substitutions. The
residue maps and the Frobenius lift determine the point and δ-map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v
section Marked

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "Δ" => SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

local notation "Â" => AdicCompletion G.I A

/-- Evaluation on a single vertex already surjects onto the chart ring. -/
theorem chart_evaluation_surjective (i : ℭ × Δ) : Function.Surjective (i.1.evaluation i.2.len) := by
  intro y
  obtain ⟨w, rfl⟩ := i.1.generates y
  obtain ⟨z, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective w
  let d : i.1.V → vars(i) := fun v => (0, v)
  exact ⟨MvPolynomial.rename d z, (MvPolynomial.eval₂Hom_rename
    ((chartScalars f i.1.U).comp (Ideal.Quotient.mk G.I)) d (fun v => v.2.val) z).trans
      (MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm⟩

private def pcs_red (M : MarkedCharts f N k p J) (i : ℭ × Δ) (n : ℕ) :
    i.1.U.left.unop →+* (M.test.obj i).ring ⧸ residueIdeal p (M.test.obj i).ring n :=
  (Ideal.Quotient.factor (show cartierIdeal J.prism p (M.test.obj i).ring ≤
    residueIdeal p (M.test.obj i).ring n from le_sup_left)).comp (M.mark i)

private theorem pcs_red_poly (M : MarkedCharts f N k p J) (i : ℭ × Δ) (n : ℕ) (x : P(i)) :
    pcs_red f N k p J M i n (i.1.evaluation i.2.len x) =
      Ideal.Quotient.mk _ (M.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x)) := by
  simp only [pcs_red, RingHom.comp_apply, M.residue, Ideal.Quotient.factor_mk]

/-- A uniform factorial order for joint precision m in every simplex. -/
@[expose] def chartOrder (p : Nat.Primes) (m : ℕ) : ℕ+ :=
  ⟨(m+1)*p.val, Nat.mul_pos (Nat.succ_pos _) p.property.pos⟩

private theorem pcs_bound {σ : Type u} {K : Ideal (MvPolynomial σ A)}
    (hK : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K) (m : ℕ) :
    N.factorialLevel k hK (chartOrder p m) ≤
      (Ideal.map (algebraMap A (AllOrders.adams N σ k K)) (Ideal.span {(p.val : A)} ⊔ G.I)) ^ m := by
  let r : ℕ+ := ⟨(m+1)*p.val, Nat.mul_pos (Nat.succ_pos _) p.property.pos⟩
  have hp : p.val ∈ Finset.Icc 2 r.val :=
    Finset.mem_Icc.mpr ⟨p.property.two_le, Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  have hd : m ≤ r.val / p.val := (Nat.le_div_iff_mul_le p.property.pos).mpr
    (Nat.mul_le_mul_right p.val (Nat.le_succ m))
  have he : Ideal.Quotient.mk G.I (N.d p.val) = Ideal.Quotient.mk G.I (p.val : A) := by
    simpa only [pow_one, zero_add, map_natCast] using N.residue_primePow p 0
  have hj : G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I := by
    rw [← N.generates p.val p.property.one_lt, Ideal.span_singleton_le_iff_mem]
    exact sub_add_cancel (N.d p.val) (p.val : A) ▸
      (Ideal.add_mem (Ideal.span {(p.val : A)} ⊔ G.I)
        (Ideal.mem_sup_right (Ideal.Quotient.eq.mp he))
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  rw [N.factorialLevel_def, ← Ideal.map_pow]
  refine Ideal.mul_le_left.trans (Ideal.map_mono ?_)
  exact Ideal.prod_le_inf.trans ((Finset.inf_le (f := fun n => G.J n ^ (r.val / n)) hp).trans
    ((Ideal.pow_le_pow_right hd).trans (pow_le_pow_left' hj m)))

/-- The two canonical reductions to a finite precision of the joint
completion. The factorial order is independent of the chart. -/
structure ChartReduction (M : MarkedCharts f N k p J) (i : ℭ × SimplexCategory) (m : ℕ) where
  bound : N.factorialLevel k (i.1.ideal_le_kernel i.2.len) (chartOrder p m) ≤ H(i) ^ m
  d : (ModuleCat.restrictScalars.{u+1} (algebraMap A Â)).obj
      ((ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)).obj
        ((structureModules (J.structureMap f) J.normalization p).obj (M.test.obj i))) ⟶
    (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))
  q : (ModuleCat.uliftFunctor.{u+1,u} A).obj
      ((levelModules f N k).obj (i, OrderDual.toDual (chartOrder p m))) ⟶
    (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))
  hd (x : (M.test.obj i).ring) :
    d.hom (ULift.up x) = ULift.up (AdicCompletion.evalₐ H(i) m ((M.ring i).symm x))
  hq (x : i.1.Level N k i.2.len (chartOrder p m)) :
    q.hom (ULift.up x) = ULift.up (Ideal.Quotient.factor bound x)

/-- The completion and the chosen factorial level both map to the same
quotient by the indicated power of the joint ideal. -/
def chartReduction (M : MarkedCharts f N k p J) (i : ℭ × SimplexCategory) (m : ℕ) :
    ChartReduction f N k p J M i m := by
  let R := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
  let V := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
  let W := ModuleCat.uliftFunctor.{u+1,u} A
  let Z := (structureModules (J.structureMap f) J.normalization p).obj (M.test.obj i)
  let Q := W.obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))
  let r := chartOrder p m
  have h := pcs_bound N k p (i.1.ideal_le_kernel i.2.len) m
  let S := (M.test.obj i).ring
  let t := (AdicCompletion.evalₐ H(i) m).toRingHom.comp (M.ring i).symm.toRingHom
  have ht (a : A) : t (algebraMap B S
      (toCompletedBase J.prism p (algebraMap A Â a))) = algebraMap A (F(i) ⧸ H(i)^m) a := by
    rw [← M.base i a, M.poly_eq]
    exact (congrArg (AdicCompletion.evalₐ H(i) m)
      ((M.ring i).symm_apply_apply _)).trans (AdicCompletion.evalₐ_of H(i) m _)
  have hs (a : A) (x : S) : t (toCompletedBase J.prism p (algebraMap A Â a) • x) =
      a • t x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ht]
  let d : V.obj (R.obj Z) ⟶ Q := ModuleCat.ofHom
    (X := V.obj (R.obj Z)) (Y := Q)
    { toFun := fun x => ULift.up (t x.down)
      map_add' := fun x y => congrArg ULift.up (map_add t x.down y.down)
      map_smul' := fun a x => congrArg ULift.up (hs a x.down) }
  let q : W.obj ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶ Q :=
    W.map (ModuleCat.ofHom (X := (levelModules f N k).obj (i, OrderDual.toDual r))
      (Y := ModuleCat.of A (F(i) ⧸ H(i)^m)) (Ideal.Quotient.factorₐ A h).toLinearMap)
  exact ⟨h, d, q, fun _ => rfl, fun _ => rfl⟩

open AllOrders in
private theorem pcs_comp_congr {σ : Type u} {K K' : Ideal (MvPolynomial σ A)} (h : K = K') :
    let R := adams N σ k K
    let S := adams N σ k K'
    let I := Ideal.map (algebraMap A R) (Ideal.span {(p.val : A)} ⊔ G.I)
    let I' := Ideal.map (algebraMap A S) (Ideal.span {(p.val : A)} ⊔ G.I)
    ∃ e : AdicCompletion I R ≃+* AdicCompletion I' S, ∀ x : MvPolynomial σ A,
      e (algebraMap R (AdicCompletion I R) (algebraMap _ R x)) =
        algebraMap S (AdicCompletion I' S) (algebraMap _ S x) := by
  subst K'
  exact ⟨RingEquiv.refl _, fun _ => rfl⟩

private theorem pcs_ring {Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
    (M : MarkedCharts f N k p J) (M' : MarkedCharts (π ≫ f) N k p J)
    (i : Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory) :
    let v := (restrictChart π f).prod (𝟭 SimplexCategory)
    ∃ e : (M.test.obj (v.obj i)).ring ≃+* (M'.test.obj i).ring,
      ∀ x, e (M.poly (v.obj i) x) = M'.poly i x := by
  intro v
  obtain ⟨e, he⟩ := pcs_comp_congr N k p (σ := i.1.Variables i.2.len)
    (restrictChart_kernel π f i.1 i.2.len)
  refine ⟨((M.ring (v.obj i)).symm.trans e).trans (M'.ring i), fun x => ?_⟩
  exact (congrArg (((M.ring (v.obj i)).symm.trans e).trans (M'.ring i))
    (M.poly_eq (v.obj i) x)).trans ((congrArg (M'.ring i)
      ((congrArg e ((M.ring (v.obj i)).symm_apply_apply _)).trans (he x))).trans
        (M'.poly_eq i x).symm)

variable {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (M : MarkedCharts f N k p J) (M' : MarkedCharts g N k p J)
local notation "ℭ'" => Masullo.PartII.Chapter2.Chart g
local notation "S(" i ")" => PrismTest.ring (Functor.obj (MarkedCharts.test M) i)
local notation "T(" i ")" => PrismTest.ring (Functor.obj (MarkedCharts.test M') i)
local notation "a(" x ")" => toCompletedBase J.prism p (algebraMap A Â x)

private theorem pcs_inverse_base (i : ℭ' × Δ) (x : A) :
    (M'.ring i).symm (algebraMap B T(i) a(x)) =
      algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap A F(i) x) := by
  rw [← M'.base, M'.poly_eq, RingEquiv.symm_apply_apply]
  rfl

private theorem pcs_marked_ext [Smooth g] (i : ℭ × Δ) (j : ℭ' × Δ)
    (τ : A →+* A) (hτ : G.I.map τ ≤ G.I)
    (r s : S(i) →+* T(j))
    (hs : ∀ x : A, s (M.poly i (algebraMap A P(i) x)) = algebraMap B T(j) a(τ x))
    (he : ∀ x : P(i), r (M.poly i x) = s (M.poly i x)) : r = s := by
  let t (u : S(i) →+* T(j)) :=
    (M'.ring j).symm.toRingHom.comp (u.comp (M.ring i).toRingHom)
  have ht (u : S(i) →+* T(j)) (x : P(i)) :
      t u (algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap P(i) F(i) x)) =
        (M'.ring j).symm (u (M.poly i x)) := by rw [M.poly_eq]; rfl
  have eq : t r = t s := by
    apply jointAdams_hom_ext g N k p J (i.1.kernel i.2.len) j τ hτ
    · intro x
      exact (ht s _).trans ((congrArg (M'.ring j).symm (hs x)).trans
        (pcs_inverse_base N k p J g M' j (τ x)))
    · exact fun x => (ht r x).trans ((congrArg (M'.ring j).symm (he x)).trans (ht s x).symm)
  refine RingHom.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (M.ring i).surjective x
  exact (M'.ring j).symm.injective (RingHom.congr_fun eq y)

private theorem pcs_alg_ext [Smooth g] (i : ℭ × Δ) (j : ℭ' × Δ) {r s : S(i) ⟶ T(j)}
    (he : ∀ x : P(i), r.hom (M.poly i x) = s.hom (M.poly i x)) : r = s := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact RingHom.congr_fun (pcs_marked_ext f N k p J g M M' i j (RingHom.id _)
    (by rw [Ideal.map_id]) r.hom.toRingHom s.hom.toRingHom
    (fun x => (congrArg s.hom (M.base i x)).trans (s.hom.commutes _)) he)

private theorem pcs_alg_map (i : ℭ × Δ) (j : ℭ' × Δ) (e : S(i) ≃+* T(j))
    (h : ∀ x : A, e (M.poly i (algebraMap A P(i) x)) = algebraMap B T(j) a(x)) :
    ∃ u : S(i) ≅ T(j), ∀ x, u.hom.hom x = e x := by
  let s := (M'.ring j).symm.toRingHom.comp (algebraMap B T(j))
  let r := (M'.ring j).symm.toRingHom.comp (e.toRingHom.comp (algebraMap B S(i)))
  have he : r = s := by
    apply jointAdams_base_ext g N k p J j
    · intro x
      exact (congrArg (M'.ring j).symm ((congrArg e (M.base i x).symm).trans (h x))).trans
        (pcs_inverse_base N k p J g M' j x)
    · exact pcs_inverse_base N k p J g M' j
  let u : S(i) ≃ₐ[B] T(j) := AlgEquiv.ofCommutes e fun b =>
    (M'.ring j).symm.injective (RingHom.congr_fun he b)
  exact ⟨CommAlgCat.isoMk u, fun _ => rfl⟩

private theorem pcs_reg [Smooth g] (i : ℭ' × Δ) : IsRegular (p.val : T(i)) := by
  refine isLeftRegular_iff_isRegular.mp fun x y h => (M'.ring i).symm.injective ?_
  have he := congrArg (M'.ring i).symm h
  simp only [map_mul, map_natCast] at he
  exact (jointAdams_regular g N k p J i).left he


end Marked

section
private def pcs_pullback {R : Type u} [CommRing R]
    {L L' : Type (u+1)} [Category.{u} L] [Category.{u} L']
    {E : L ⥤ CommAlgCat.{u} R} {F : L' ⥤ CommAlgCat.{u} R}
    (v : L' ⥤ L) (ρ : v ⋙ E ⟶ F) : replacement E ⟶ replacement F where
  app a := CommAlgCat.ofHom
    { toFun := fun x s => (ρ.app (s.obj (Fin.last a.len))).hom (x (s ⋙ v))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    let i := θ.toOrderHom (Fin.last a.len)
    let j := Fin.last b.len
    exact congrArg (fun h : (v ⋙ E).obj (s.obj i) ⟶ F.obj (s.obj j) =>
      h.hom (x ((θ.toOrderHom.toFunctor ⋙ s) ⋙ v)))
        (ρ.naturality (s.map (homOfLE (Fin.le_last i))))

end
section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

/-- The induced cochain map evaluates on the restricted string and
transports the coefficient at its last vertex. -/
theorem marked_pullback (M : MarkedCharts f N k p J)
    (M' : MarkedCharts (π ≫ f) N k p J) :
    let v := (restrictChart π f).prod (𝟭 SimplexCategory)
    ∀ ρ : v ⋙ M.test ≅ M'.test ⋙ includeTests π f N p J,
    ∃ r : replacement (M.test ⋙ PrismTest.rings (J.structureMap f) J.normalization p) ⟶
        replacement (M'.test ⋙ PrismTest.rings (J.structureMap (π ≫ f)) J.normalization p),
      ∀ (a : SimplexCategory) x (s : Fin (a.len+1) ⥤ Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory),
        (r.app a).hom x s =
          (PrismTest.Hom.ring (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v)) := by
  intro v ρ
  exact ⟨pcs_pullback (E := M.test ⋙ PrismTest.rings (J.structureMap f) J.normalization p)
    (F := M'.test ⋙ PrismTest.rings (J.structureMap (π ≫ f)) J.normalization p)
    v (Functor.whiskerRight ρ.hom (PrismTest.rings (J.structureMap f) J.normalization p)),
    fun _ _ _ => rfl⟩

end
section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

private theorem pcs_triangle {C : Type*} [Category* C] {a b c : C} (e : b ≅ c) (f : a ⟶ c) :
    (f ≫ e.inv) ≫ e.hom = f := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem pcs_over_natural {C L : Type*} [Category* C] [Category* L] (F : L ⥤ C)
    {a b : C} {a' b' u v : L}
    (e : a ≅ F.obj u) (d : b ≅ F.obj v) (e' : a' ≅ u) (d' : b' ≅ v)
    (x : b ⟶ a) (y : b' ⟶ a') (g : v ⟶ u) (hx : x ≫ e.hom = d.hom ≫ F.map g)
    (hy : y ≫ e'.hom = d'.hom ≫ g) :
    (F.map d'.hom ≫ d.inv) ≫ x = F.map y ≫ (F.map e'.hom ≫ e.inv) := by
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, hx, ← Category.assoc, pcs_triangle, Category.assoc,
    pcs_triangle, ← F.map_comp, ← F.map_comp, hy]

private theorem pcs_invpoint {S T : PrismTest f N p} (e : T.space ≅ S.space) (r : S.ring ≅ T.ring)
    (n : ℕ) (h : T.point n ≫ e.hom.left = Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap _ r.hom.hom.toRingHom (residueIdeal_le_comap p r.hom n))) ≫ S.point n) :
    S.point n ≫ e.inv.left = Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap _ r.inv.hom.toRingHom (residueIdeal_le_comap p r.inv n))) ≫ T.point n := by
  let E := Scheme.Etale.forget X ⋙ Over.forget X
  apply (cancel_mono (E.map e.hom)).mp
  have he : e.inv.left ≫ E.map e.hom = 𝟙 _ :=
    (E.map_comp e.inv e.hom).symm.trans ((congrArg E.map e.inv_hom_id).trans (E.map_id _))
  have ht : T.point n ≫ E.map e.hom = _ := h
  erw [Category.assoc, he, Category.comp_id, Category.assoc, ht, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← PrismTest.quotientMap_comp, r.hom_inv_id,
    PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

private def pcs_testIso {S T : PrismTest f N p} (e : T.space ≅ S.space) (r : S.ring ≅ T.ring)
    (hd : ∀ x, r.hom.hom (S.delta.delta x) = T.delta.delta (r.hom.hom x))
    (hp : ∀ n, T.point n ≫ e.hom.left = Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap _ r.hom.hom.toRingHom (residueIdeal_le_comap p r.hom n))) ≫ S.point n) :
    S ≅ T where
  hom := ⟨e.hom, r.hom, hd, hp⟩
  inv := ⟨e.inv, r.inv, fun y => by
    have h1 (x : S.ring) : r.inv.hom (r.hom.hom x) = x :=
      congrArg (fun g : S.ring ⟶ S.ring => g.hom x) r.hom_inv_id
    have h2 : r.hom.hom (r.inv.hom y) = y :=
      congrArg (fun g : T.ring ⟶ T.ring => g.hom y) r.inv_hom_id
    exact (congrArg r.inv.hom ((congrArg T.delta.delta h2.symm).trans (hd _).symm)).trans (h1 _),
    fun n => pcs_invpoint (S := S) (T := T) e r n (hp n)⟩
  hom_inv_id := PrismTest.Hom.ext e.inv_hom_id r.hom_inv_id
  inv_hom_id := PrismTest.Hom.ext e.hom_inv_id r.inv_hom_id
end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J) (M' : MarkedCharts (π ≫ f) N k p J)
local notation "D" => Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory
local notation "v₀" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "S(" i ")" => M.test.obj (Functor.obj v₀ i)
local notation "T(" i ")" => M'.test.obj i
local notation "W(" i ")" => Functor.obj (includeTests π f N p J) (M'.test.obj i)
local notation "vp(" i ")" => M.poly (Functor.obj v₀ i)
local notation "vs(" i ")" => M.space (Functor.obj v₀ i)

private def pcs_post : Y.Etale ⥤ X.Etale where
  obj W := MorphismProperty.Over.mk ⊤ (W.hom ≫ π)
    (by have : Etale W.hom := W.prop
        infer_instance)
  map g := MorphismProperty.Over.homMk g.left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) g.w))
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

private def pcs_space (i : D) : (W(i)).space ≅ (S(i)).space :=
  ((pcs_post π).mapIso (M'.space i)).trans (vs(i)).symm

private theorem pcs_eval (i : D) (x : MvPolynomial (i.1.Variables i.2.len) A) :
    (Functor.obj v₀ i).1.evaluation i.2.len x = i.1.evaluation i.2.len x :=
  congrArg (fun b => MvPolynomial.eval₂Hom (σ := i.1.Variables i.2.len)
    (RingHom.comp b (Ideal.Quotient.mk G.I)) (fun v => v.2.val) x)
    (chartScalars_etaleComp π f i.1.U)

private theorem pcs_point (i : D) (u : (S(i)).ring ⟶ (T(i)).ring)
    (h : ∀ x, u.hom (vp(i) x) = M'.poly i x) (n : ℕ) :
    (W(i)).point n ≫ (pcs_space π f N k p J M M' i).hom.left =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ u.hom.toRingHom
        (residueIdeal_le_comap p u n))) ≫ (S(i)).point n := by
  let E := Scheme.Etale.forget X ⋙ Over.forget X
  apply (cancel_mono (E.map (vs(i)).hom)).mp
  have he : (pcs_space π f N k p J M M' i).hom.left ≫ E.map (vs(i)).hom =
      (M'.space i).hom.left :=
    (E.map_comp (pcs_space π f N k p J M M' i).hom (vs(i)).hom).symm.trans
      (congrArg E.map (pcs_triangle (vs(i)) ((pcs_post π).map (M'.space i).hom)))
  have ht : (S(i)).point n ≫ E.map (vs(i)).hom = _ := M.point _ n
  erw [Category.assoc, he, Category.assoc, ht]
  refine (M'.point i n).trans ?_
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y => ?_))
  obtain ⟨x, rfl⟩ := chart_evaluation_surjective (π ≫ f) i y
  let q := Ideal.quotientMap _ u.hom.toRingHom (residueIdeal_le_comap p u n)
  have hx : (Functor.obj v₀ i).1.evaluation (Functor.obj v₀ i).2.len x =
      i.1.evaluation i.2.len x := pcs_eval π f i x
  have hh : pcs_red (π ≫ f) N k p J M' i n (i.1.evaluation i.2.len x) =
      q (pcs_red f N k p J M (Functor.obj v₀ i) n (i.1.evaluation i.2.len x)) := by
    have hp := pcs_red_poly f N k p J M (Functor.obj v₀ i) n x
    rw [hx] at hp
    refine (pcs_red_poly (π ≫ f) N k p J M' i n x).trans (Eq.trans ?_ (congrArg q hp.symm))
    exact congrArg (Ideal.Quotient.mk (residueIdeal p (T(i)).ring n))
      (h (AllOrders.polyPsi G _ p.val p.property.ne_zero x)).symm
  exact hh

private theorem pcs_space_natural {i j : D} (g : i ⟶ j) :
    (pcs_space π f N k p J M M' j).hom ≫
      (PrismTest.Hom.space (M.test.map ((v₀).map g))) =
    (pcs_post π).map (PrismTest.Hom.space (M'.test.map g)) ≫
      (pcs_space π f N k p J M M' i).hom := by
  let t := (Scheme.AffineEtale.Spec Y).map g.1.base
  let e (i : D) : (S(i)).space ≅ (pcs_post π).obj ((Scheme.AffineEtale.Spec Y).obj i.1.U) :=
    vs(i)
  let x := PrismTest.Hom.space (M.test.map ((v₀).map g))
  have hx : x ≫ (e i).hom = (e j).hom ≫ (pcs_post π).map t := M.space_map ((v₀).map g)
  exact pcs_over_natural (pcs_post π) (e i) (e j) (M'.space i) (M'.space j) x
    (PrismTest.Hom.space (M'.test.map g)) t hx (M'.space_map g)

private theorem pcs_rho (u : ∀ i : D, (S(i)).ring ≅ (T(i)).ring)
    (h : ∀ (i : D) x, (u i).hom.hom (vp(i) x) = M'.poly i x)
    (hd : ∀ (i : D) x, (u i).hom.hom ((S(i)).delta.delta x) =
      (T(i)).delta.delta ((u i).hom.hom x))
    (hn : ∀ {i j : D} (g : i ⟶ j), (PrismTest.Hom.ring (M.test.map ((v₀).map g))) ≫
      (u j).hom = (u i).hom ≫ PrismTest.Hom.ring (M'.test.map g)) :
    ∃ ρ : v₀ ⋙ M.test ≅ M'.test ⋙ includeTests π f N p J,
      ∀ i x, (PrismTest.Hom.ring (ρ.hom.app i)).hom (vp(i) x) = M'.poly i x := by
  let e (i : D) : S(i) ≅ W(i) := pcs_testIso (S := S(i)) (T := W(i))
    (pcs_space π f N k p J M M' i) (u i) (hd i) (pcs_point π f N k p J M M' i (u i).hom (h i))
  exact ⟨NatIso.ofComponents e fun g => PrismTest.Hom.ext
    (pcs_space_natural π f N k p J M M' g) (hn g), h⟩
local notation "B" => CompletedBase J.prism p
local notation "R(" i ")" => MvPolynomial (Masullo.PartII.Chapter2.Chart.Variables
  (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A

private theorem pcs_ring_iso (i : D) :
    ∃ u : (S(i)).ring ≅ (T(i)).ring, ∀ x, u.hom.hom (vp(i) x) = M'.poly i x := by
  obtain ⟨e, he⟩ := pcs_ring f N k p J π M M' i
  obtain ⟨u, hu⟩ := pcs_alg_map f N k p J (π ≫ f) M M' ((v₀).obj i) i e
    (fun x => (he (algebraMap A R(i) x)).trans (M'.base i x))
  exact ⟨u, fun x => (hu _).trans (he x)⟩

local instance pcs_restrict_prime : Fact p.val.Prime := ⟨p.property⟩

private theorem pcs_frob_poly {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (C : MarkedCharts g N k p J) (i : Masullo.PartII.Chapter2.Chart g × SimplexCategory)
    (x : R(i)) :
    let := (C.test.obj i).delta
    DeltaRing.frobenius p.val (C.test.obj i).ring (C.poly i x) =
      C.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x) := by
  let := (C.test.obj i).delta
  exact (DeltaRing.frobenius_apply _).trans (C.frobenius i x).symm

private theorem pcs_comm_delta [Smooth f] (i : D) (u : (S(i)).ring ⟶ (T(i)).ring)
    (h : ∀ x, u.hom (vp(i) x) = M'.poly i x) (x : (S(i)).ring) :
    u.hom ((S(i)).delta.delta x) = (T(i)).delta.delta (u.hom x) := by
  let := (S(i)).delta
  let := (T(i)).delta
  let φ := DeltaRing.frobenius p.val (S(i)).ring
  let φ' := DeltaRing.frobenius p.val (T(i)).ring
  let r := u.hom.toRingHom
  refine DeltaRing.IsDeltaMap.map_delta (f := r)
    ((DeltaRing.isDeltaMap_iff_comp_frobenius (pcs_reg N k p J (π ≫ f) M' i) r).mpr ?_) x
  apply pcs_marked_ext f N k p J (π ≫ f) M M' ((v₀).obj i) i (G.psi p.val p.property.ne_zero)
    (N.psi_I _ _) (r.comp φ) (φ'.comp r)
  · intro a
    exact (congrArg φ' (h _)).trans ((pcs_frob_poly N k p J (π ≫ f) M' i _).trans
      ((congrArg (M'.poly i) (AllOrders.polyPsi_C _ _ _ _ a)).trans (M'.base i _)))
  · intro y
    exact (congrArg r (pcs_frob_poly N k p J f M ((v₀).obj i) y)).trans ((h _).trans
      ((pcs_frob_poly N k p J (π ≫ f) M' i y).symm.trans (congrArg φ' (h y).symm)))

private theorem pcs_ring_natural [Smooth f] {i j : D} (g : i ⟶ j)
    (u : (S(i)).ring ⟶ (T(i)).ring) (w : (S(j)).ring ⟶ (T(j)).ring)
    (hu : ∀ x, u.hom (vp(i) x) = M'.poly i x) (hw : ∀ x, w.hom (vp(j) x) = M'.poly j x) :
    (PrismTest.Hom.ring (M.test.map ((v₀).map g))) ≫ w =
      u ≫ PrismTest.Hom.ring (M'.test.map g) := by
  apply pcs_alg_ext f N k p J (π ≫ f) M M' ((v₀).obj i) j
  intro x
  exact (congrArg w.hom (M.substitution ((v₀).map g) x)).trans ((hw _).trans
    ((M'.substitution g x).symm.trans
      (congrArg (PrismTest.Hom.ring (M'.test.map g)).hom (hu x).symm)))

/-- Étale restriction identifies the test diagrams over the original
scheme, fixing the polynomial marks. -/
theorem marked_restriction_iso [Smooth f] :
    ∃ ρ : v₀ ⋙ M.test ≅ M'.test ⋙ includeTests π f N p J,
      ∀ i x, (PrismTest.Hom.ring (ρ.hom.app i)).hom (vp(i) x) = M'.poly i x := by
  choose u h using pcs_ring_iso π f N k p J M M'
  exact pcs_rho π f N k p J M M' u h
    (fun i => pcs_comm_delta π f N k p J M M' i (u i).hom (h i))
    (fun g => pcs_ring_natural π f N k p J M M' g _ _ (h _) (h _))

end


section Choices

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M M' : MarkedCharts f N k p J)

local notation "D" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "S(" i ")" => M.test.obj i
local notation "T(" i ")" => M'.test.obj i
local notation "P(" i ")" => MvPolynomial (Masullo.PartII.Chapter2.Chart.Variables
  (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A

private theorem pcs_reindex (k' : AllOrders.Choice) (L : MarkedCharts f N k' p J) :
    ∃ C : MarkedCharts f N k p J, C.test = L.test := by
  choose e he using fun i : D =>
    AllOrders.jointAdams_choices N (i.1.Variables i.2.len) (i.1.kernel i.2.len) p k k'
  refine ⟨⟨L.test, L.space, L.space_map, fun i => (e i).trans (L.ring i), L.poly, ?_,
    L.base, L.substitution, L.mark, L.point, L.residue, L.frobenius⟩, rfl⟩
  exact fun i x => (L.poly_eq i x).trans (congrArg (L.ring i) (he i x).symm)

private theorem pcs_same_ring (i : D) :
    ∃ r : (S(i)).ring ≅ (T(i)).ring, ∀ x, r.hom.hom (M.poly i x) = M'.poly i x := by
  let e := (M.ring i).symm.trans (M'.ring i)
  have he (x : P(i)) : e (M.poly i x) = M'.poly i x := by
    rw [M.poly_eq, M'.poly_eq, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  obtain ⟨r, hr⟩ := pcs_alg_map f N k p J f M M' i i e
    (fun x => (he (algebraMap A P(i) x)).trans (M'.base i x))
  exact ⟨r, fun x => (hr _).trans (he x)⟩

private def pcs_same_space (i : D) : (T(i)).space ≅ (S(i)).space :=
  (M'.space i).trans (M.space i).symm

private theorem pcs_same_point (i : D) (u : (S(i)).ring ⟶ (T(i)).ring)
    (h : ∀ x, u.hom (M.poly i x) = M'.poly i x) (n : ℕ) :
    (T(i)).point n ≫ (pcs_same_space f N k p J M M' i).hom.left =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ u.hom.toRingHom
        (residueIdeal_le_comap p u n))) ≫ (S(i)).point n := by
  let E := Scheme.Etale.forget X ⋙ Over.forget X
  apply (cancel_mono (E.map (M.space i).hom)).mp
  have he : (pcs_same_space f N k p J M M' i).hom.left ≫ E.map (M.space i).hom =
      (M'.space i).hom.left :=
    (E.map_comp (pcs_same_space f N k p J M M' i).hom (M.space i).hom).symm.trans
      (congrArg E.map (pcs_triangle (M.space i) (M'.space i).hom))
  have ht : (S(i)).point n ≫ E.map (M.space i).hom = _ := M.point _ n
  erw [Category.assoc, he, Category.assoc, ht]
  refine (M'.point i n).trans ?_
  erw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y => ?_))
  obtain ⟨x, rfl⟩ := chart_evaluation_surjective f i y
  let q := Ideal.quotientMap _ u.hom.toRingHom (residueIdeal_le_comap p u n)
  refine (pcs_red_poly f N k p J M' i n x).trans (Eq.trans ?_
    (congrArg q (pcs_red_poly f N k p J M i n x).symm))
  exact congrArg (Ideal.Quotient.mk (residueIdeal p (T(i)).ring n))
    (h (AllOrders.polyPsi G _ p.val p.property.ne_zero x)).symm

local instance pcs_same_prime : Fact p.val.Prime := ⟨p.property⟩
private theorem pcs_same_delta [Smooth f] (i : D) (u : (S(i)).ring ⟶ (T(i)).ring)
    (h : ∀ x, u.hom (M.poly i x) = M'.poly i x) (x : (S(i)).ring) :
    u.hom ((S(i)).delta.delta x) = (T(i)).delta.delta (u.hom x) := by
  let := (S(i)).delta
  let := (T(i)).delta
  let φ := DeltaRing.frobenius p.val (S(i)).ring
  let φ' := DeltaRing.frobenius p.val (T(i)).ring
  let r := u.hom.toRingHom
  refine DeltaRing.IsDeltaMap.map_delta (f := r)
    ((DeltaRing.isDeltaMap_iff_comp_frobenius (pcs_reg N k p J f M' i) r).mpr ?_) x
  apply pcs_marked_ext f N k p J f M M' i i (G.psi p.val p.property.ne_zero)
    (N.psi_I _ _) (r.comp φ) (φ'.comp r)
  · intro a
    exact (congrArg φ' (h _)).trans ((pcs_frob_poly N k p J f M' i _).trans
      ((congrArg (M'.poly i) (AllOrders.polyPsi_C _ _ _ _ a)).trans (M'.base i _)))
  · intro y
    exact (congrArg r (pcs_frob_poly N k p J f M i y)).trans ((h _).trans
      ((pcs_frob_poly N k p J f M' i y).symm.trans (congrArg φ' (h y).symm)))


private theorem pcs_comparison [Smooth f] : Nonempty (M.test ≅ M'.test) := by
  choose u hu using pcs_same_ring f N k p J M M'
  let e (i : D) : S(i) ≅ T(i) := pcs_testIso (S := S(i)) (T := T(i))
    (pcs_same_space f N k p J M M' i) (u i) (pcs_same_delta f N k p J M M' i _ (hu i))
    (pcs_same_point f N k p J M M' i _ (hu i))
  refine ⟨NatIso.ofComponents e ?_⟩
  intro i j g
  apply PrismTest.Hom.ext
  · exact pcs_over_natural (𝟭 X.Etale) (M.space i) (M.space j) (M'.space i) (M'.space j)
      (PrismTest.Hom.space (M.test.map g)) (PrismTest.Hom.space (M'.test.map g))
      ((Scheme.AffineEtale.Spec X).map g.1.base) (M.space_map g) (M'.space_map g)
  · apply pcs_alg_ext f N k p J f M M' i j
    intro x
    exact (congrArg (u j).hom.hom (M.substitution g x)).trans ((hu j _).trans
      ((M'.substitution g x).symm.trans
        (congrArg (PrismTest.Hom.ring (M'.test.map g)).hom (hu i x).symm)))

/-- Changing the allowed orders does not change the marked test functor
up to isomorphism. Both completions have the prescribed polynomial map. -/
theorem marked_choices_iso [Smooth f] (k' : AllOrders.Choice) (L : MarkedCharts f N k' p J) :
    Nonempty (M.test ≅ L.test) := by
  obtain ⟨C, hc⟩ := pcs_reindex f N k p J k' L
  rw [← hc]
  exact pcs_comparison f N k p J M C

end Choices

section
variable {R : Type u} [CommRing R] {L : Type (u+1)} [Category.{u} L]
  {E F : L ⥤ CommAlgCat.{u} R}

private def pcs_change (ρ : E ⟶ F) : replacement E ⟶ replacement F :=
  pcs_pullback (E := E) (F := F) (𝟭 L) ρ

private theorem pcs_change_inv (ρ : E ≅ F) :
    pcs_change ρ.hom ≫ pcs_change ρ.inv = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
  let i := s.obj (Fin.last a.len)
  exact congrArg (fun q : E.obj i ⟶ E.obj i => q.hom (x s)) (ρ.hom_inv_id_app i)

/-- An isomorphism on the coefficients induces an isomorphism of
replacements, acting on the coefficient at the last vertex. -/
theorem replacement_change (ρ : E ≅ F) :
    ∃ e : replacement E ≅ replacement F, ∀ a x (s : Fin (a.len+1) ⥤ L),
      (e.hom.app a).hom x s = (ρ.hom.app (s.obj (Fin.last a.len))).hom (x s) :=
  ⟨⟨pcs_change ρ.hom, pcs_change ρ.inv, pcs_change_inv ρ, pcs_change_inv ρ.symm⟩, fun _ _ _ => rfl⟩

end

end Masullo.ADIV.PrimewiseComparisonUncompleted
