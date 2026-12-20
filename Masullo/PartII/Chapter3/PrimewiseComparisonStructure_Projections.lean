module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Projections_Imports

/-!
# Compatibility of derived chart projections with simplex operators

Complete, Theorem II.3.7.1.2, p. 202. In a replacement the edge is a
homotopy between the two evaluations. In the factorial model the same
identity is a consequence of naturality of the cone on the resolution.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted
open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.PartII.Chapter2 CompletedSupplements
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u v
section
variable {R : Type u} [CommRing R]
local notation "emb" => ComplexShape.embeddingUpNat

private theorem pcs_sn {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    extendMap ((single _ (.up ℕ) 0).map f) emb ≫ (extendSingleIso emb Y 0 0 rfl).hom =
      (extendSingleIso emb X 0 0 rfl).hom ≫ (single _ (.up ℤ) 0).map f := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, extendMap_f _ emb (i := 0) (i' := 0) rfl]
  simp only [extendSingleIso_hom_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

private theorem pcs_post {K : CochainComplex (ModuleCat.{v} R) ℕ} {M N : ModuleCat.{v} R}
    (x : K.X 0 ⟶ M) (g : M ⟶ N) :
    degreeZeroProjection (K := K) x ≫ (DerivedCategory.singleFunctor _ 0).map g =
      degreeZeroProjection (K := K) (x ≫ g) := by
  unfold degreeZeroProjection
  rw [← DerivedCategory.Q_map_single_map, ← Functor.map_comp, Category.assoc, ← pcs_sn,
    ← Category.assoc, ← extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

private theorem pcs_edge {K : CochainComplex (ModuleCat.{v} R) ℕ} {M : ModuleCat.{v} R}
    (x y : K.X 0 ⟶ M) (z : K.X 1 ⟶ M) (h : x - y = K.d 0 1 ≫ z) :
    degreeZeroProjection (K := K) x = degreeZeroProjection (K := K) y := by
  let f := (CochainComplex.toSingle₀Equiv K M).symm x
  let g := (CochainComplex.toSingle₀Equiv K M).symm y
  have h0 : Homotopy (f - g) 0 := by
    refine Homotopy.mkCoinductive _ z ?_ 0 ?_ (fun n _ => ⟨0, ?_⟩)
    · exact h
    · simp only [f, g, sub_f_apply, CochainComplex.toSingle₀Equiv_symm_apply_f_succ,
        CochainComplex.single₀, single_obj_d, sub_zero, comp_zero, add_zero]
    · simp only [f, g, sub_f_apply, CochainComplex.toSingle₀Equiv_symm_apply_f_succ,
        CochainComplex.single₀, single_obj_d, sub_zero, comp_zero, add_zero]
  have hh := h0.add (Homotopy.refl g)
  rw [sub_add_cancel, zero_add] at hh
  exact DerivedCategory.Q_map_eq_of_homotopy _ ((hh.extend emb).compRight
    (extendSingleIso emb M 0 0 rfl).hom)

variable {L : Type (u+1)} [Category.{u} L] (D : L ⥤ CommAlgCat.{u} R)
@[expose] def projectionLift (R : Type u) [CommRing R] : ModuleCat.{u} R ⥤ ModuleCat.{u+1} R :=
  ModuleCat.uliftFunctor.{u+1,u} R
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))
local notation "M(" i ")" => Functor.obj (D ⋙ modules R ⋙ projectionLift R) i
local notation "C" => replacement D ⋙ U
local notation "K₁" => AlternatingCofaceMapComplex.obj C

@[expose] def vertexValue (a : SimplexCategory) (s : Fin (a.len+1) ⥤ L) :
    (C).obj a ⟶ M(s.obj (Fin.last a.len)) :=
  ModuleCat.ofHom (X := (C).obj a) (Y := ((D ⋙ modules R ⋙ projectionLift R).obj (s.obj (Fin.last a.len))))
    { toFun := fun x => ULift.up (x s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[expose] def vertexProjection (i : L) : (C).obj ⦋0⦌ ⟶ M(i) :=
  vertexValue D ⦋0⦌ ((Functor.const (Fin 1)).obj i)
local notation "π(" i ")" => vertexProjection D i
local notation "r(" g ")" => CategoryTheory.Functor.map (D ⋙ modules R ⋙ projectionLift R) g

private theorem pcs_heq {s t : Fin 1 ⥤ L} (h : s = t) (x : (C).obj ⦋0⦌) :
    HEq (x s) (x t) := by subst t; rfl

private theorem pcs_delta {i j : L} (g : i ⟶ j) :
    π(j) - π(i) ≫ r(g) =
      (K₁).d 0 1 ≫ vertexValue D ⦋1⦌ (ComposableArrows.mk₁ g) := by
  let s : Fin 2 ⥤ L := ComposableArrows.mk₁ g
  have h0 : CosimplicialObject.δ C (0 : Fin 2) ≫ vertexValue D ⦋1⦌ s = π(j) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have e : (SimplexCategory.δ (0 : Fin 2)).toOrderHom.toFunctor ⋙ s =
        (Functor.const (Fin 1)).obj j := by
      refine CategoryTheory.Functor.ext (fun a => by fin_cases a; rfl) ?_
      · intro a b f
        fin_cases a; fin_cases b
        rw [Subsingleton.elim f (𝟙 _)]
        simp
    change ULift.up ((D.map (𝟙 j)).hom (x ((SimplexCategory.δ (0 : Fin 2)).toOrderHom.toFunctor ⋙ s))) =
      ULift.up (x ((Functor.const (Fin 1)).obj j))
    rw [D.map_id]
    exact congrArg ULift.up (eq_of_heq (pcs_heq D e x))
  have h1 : CosimplicialObject.δ C (1 : Fin 2) ≫ vertexValue D ⦋1⦌ s = π(i) ≫ r(g) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have e : (SimplexCategory.δ (1 : Fin 2)).toOrderHom.toFunctor ⋙ s =
        (Functor.const (Fin 1)).obj i := by
      refine CategoryTheory.Functor.ext (fun a => by fin_cases a; rfl) ?_
      · intro a b f
        fin_cases a; fin_cases b
        rw [Subsingleton.elim f (𝟙 _)]
        simp
    change ULift.up ((D.map g).hom (x ((SimplexCategory.δ (1 : Fin 2)).toOrderHom.toFunctor ⋙ s))) =
      ULift.up ((D.map g).hom (x (Functor.obj (Functor.const (Fin 1)) i)))
    exact congrArg ULift.up (congrArg (D.map g).hom (eq_of_heq (pcs_heq D e x)))
  have hd : (K₁).d 0 1 = AlternatingCofaceMapComplex.objD C 0 := by
    exact CochainComplex.of_d (fun n => (C).obj ⦋n⦌) (AlternatingCofaceMapComplex.objD C) 0
  rw [hd, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_smul, sub_eq_add_neg]
  erw [Preadditive.add_comp, Preadditive.neg_comp, h0, h1]
  rfl

/-- Transport of the projection on a vertex of the replacement. -/
theorem replacement_vertex {i j : L} (g : i ⟶ j) :
    degreeZeroProjection (K := K₁) π(i) ≫ (DerivedCategory.singleFunctor _ 0).map r(g) =
      degreeZeroProjection (K := K₁) π(j) :=
  (pcs_post (K := K₁) _ _).trans (pcs_edge (K := K₁) _ _ _ (pcs_delta D g)).symm

end

section
variable {A : Type u} [CommRing A] {I : Type (u+1)} [Category.{u} I]
  [HasLimitsOfShape I (ModuleCat.{u} A)] (D : I ⥤ ModuleCat.{u} A)
  {K : CochainComplex (I ⥤ ModuleCat.{u} A) ℤ}
  (a : (single _ (.up ℤ) 0).obj D ⟶ K) (ha : QuasiIso a)
local notation "E(" i ")" => Functor.obj (evaluation I (ModuleCat A)) i
local notation "L" => (lim : (I ⥤ ModuleCat A) ⥤ ModuleCat A)
local notation "t(" i ")" => CategoryTheory.Functor.map
  (CategoryTheory.Functor.mapHomologicalComplex E(i) (ComplexShape.up ℤ)) a

/-- The derived projection of a resolved diagram onto a single term. -/
@[expose] def modelVertex (i : I) :
    DerivedCategory.Q.obj ((L).mapHomologicalComplex _ |>.obj K) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (D.obj i) :=
  have : QuasiIso t(i) := (quasiIso_iff_evaluation _).mp ha i
  DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (lim.π i : L ⟶ E(i))
    (ComplexShape.up ℤ)).app K) ≫ inv (DerivedCategory.Q.map t(i)) ≫
    DerivedCategory.Q.map ((singleMapHomologicalComplex E(i) (.up ℤ) 0).hom.app D) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _

private theorem pcs_move {B : Type*} [Category* B] {X Y Y' Z Z' T T' U U' : B}
    {p : X ⟶ Y} {q : X ⟶ Y'} {f : Z ⟶ Y} {g : Z' ⟶ Y'} [IsIso f] [IsIso g]
    {a : Z ⟶ T} {b : Z' ⟶ T'} {d : T ⟶ U} {e : T' ⟶ U'}
    (r : Y ⟶ Y') (s : Z ⟶ Z') (w : T ⟶ T') {v : U ⟶ U'}
    (hp : p ≫ r = q) (hf : f ≫ r = s ≫ g) (ha : a ≫ w = s ≫ b) (hd : d ≫ v = w ≫ e) :
    (p ≫ inv f ≫ a ≫ d) ≫ v = q ≫ inv g ≫ b ≫ e := by
  have h : inv f ≫ s = r ≫ inv g := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, Category.assoc, hd, ← Category.assoc a, ha,
    Category.assoc s, ← Category.assoc (inv f), h, Category.assoc, ← Category.assoc p, hp]

include ha in
/-- The projections from the same resolution commute with diagram arrows. -/
theorem modelVertex_map {i j : I} (g : i ⟶ j) :
    modelVertex D a ha i ≫ (DerivedCategory.singleFunctor _ 0).map (D.map g) =
      modelVertex D a ha j := by
  have : QuasiIso t(i) := (quasiIso_iff_evaluation _).mp ha i
  have : QuasiIso t(j) := (quasiIso_iff_evaluation _).mp ha j
  let z := (evaluation I (ModuleCat.{u} A)).map g
  let b := NatTrans.mapHomologicalComplex z (ComplexShape.up ℤ)
  unfold modelVertex
  refine pcs_move (DerivedCategory.Q.map (b.app K)) (DerivedCategory.Q.map (b.app _))
    (DerivedCategory.Q.map ((single _ (.up ℤ) 0).map (D.map g))) ?_ ?_ ?_ ?_
  · rw [← Functor.map_comp]
    congr 1
    apply HomologicalComplex.hom_ext
    intro n
    exact limit.w (K.X n) g
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg DerivedCategory.Q.map (b.naturality a)
  · rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg DerivedCategory.Q.map
    apply to_single_hom_ext
    rw [comp_f, comp_f, singleMapHomologicalComplex_hom_app_self,
      singleMapHomologicalComplex_hom_app_self]
    simp only [single_map_f_self]
    rfl
  · exact ((DerivedCategory.singleFunctorIsoCompQ _ 0).inv.naturality (D.map g)).symm

end


section
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {S : E ⥤ C} {T : F ⥤ D} {P : C ⥤ D} {Q : E ⥤ F}

/-- A projection stays natural after applying a functor and a change
of coefficients. -/
theorem transport_projection (e : S ⋙ P ⟶ Q ⋙ T) {i j : E} (g : i ⟶ j)
    {X : C} {x : X ⟶ S.obj i} {y : X ⟶ S.obj j} (h : x ≫ S.map g = y) :
    (P.map x ≫ e.app i) ≫ T.map (Q.map g) = P.map y ≫ e.app j := by
  have hh : P.map (S.map g) ≫ e.app j = e.app i ≫ T.map (Q.map g) := e.naturality g
  rw [Category.assoc, ← hh, ← Category.assoc, ← Functor.map_comp, h]

/-- Commutativity of a square of projections can be checked after
pulling the coefficient maps back along diagram arrows. -/
theorem compare_projections (e : S ⋙ P ⟶ Q ⋙ T) {i j : E} (g : i ⟶ j)
    {X : C} {Y : D} {x : X ⟶ S.obj i} {y : X ⟶ S.obj j} (h : x ≫ S.map g = y)
    {Z W : F} (u : Y ⟶ P.obj X) (d : Q.obj j ⟶ Z) (q : W ⟶ Z)
    {W' : F} (v : W' ⟶ W) {p : Y ⟶ T.obj W'} {p' : Y ⟶ T.obj W}
    (hp : p ≫ T.map v = p')
    {Z' : F} (w : Z' ⟶ Z) {d' : Q.obj i ⟶ Z'} {q' : W' ⟶ Z'}
    (hd : Q.map g ≫ d = d' ≫ w) (hq : v ≫ q = q' ≫ w)
    (h₀ : u ≫ P.map x ≫ e.app i ≫ T.map d' = p ≫ T.map q') :
    u ≫ P.map y ≫ e.app j ≫ T.map d = p' ≫ T.map q := by
  have hc : u ≫ P.map x ≫ e.app i ≫ T.map (Q.map g ≫ d) = p ≫ T.map (v ≫ q) := by
    rw [hd, hq, Functor.map_comp, Functor.map_comp, ← Category.assoc p,
      ← Category.assoc (e.app i), ← Category.assoc (P.map x), ← Category.assoc u, h₀]
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc p, hp, ← Category.assoc (e.app i),
    ← Category.assoc (P.map x), ← Category.assoc (P.map x), transport_projection e g h] at hc
  rwa [Category.assoc (P.map y)] at hc

end

section
open AdicCompletion (evalₐ evalₐ_mk evalₐ_of evalₐ_liftRingHom ext_evalₐ)
variable {A S T : Type u} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
  (I : Ideal A) (g : S →ₐ[A] T)

local notation "L" => Ideal.map (algebraMap A S) I
local notation "K" => Ideal.map (algebraMap A T) I

private theorem pcs_quotient_map :
    ∃ t : AdicCompletion L S →+* AdicCompletion K T,
      (∀ x : S, t (algebraMap S _ x) = algebraMap T _ (g x)) ∧
      ∀ m : ℕ, ∃ e : (S ⧸ L ^ m) →ₐ[A] T ⧸ K ^ m,
        (∀ x : S, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (g x)) ∧
        ∀ x, e (evalₐ L m x) = evalₐ K m (t x) := by
  have h (n : ℕ) : L ^ n ≤ Ideal.comap g (K ^ n) := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    have hg : g.toRingHom.comp (algebraMap A S) = algebraMap A T := RingHom.ext g.commutes
    change (Ideal.map g.toRingHom L) ^ n ≤ _
    rw [Ideal.map_map, hg]
  let b (n : ℕ) := Ideal.quotientMapₐ (K ^ n) g (h n)
  have hfac {m n : ℕ} (hmn : m ≤ n) (x : S ⧸ L ^ n) :
      Ideal.Quotient.factorPow K hmn (b n x) = b m (Ideal.Quotient.factorPow L hmn x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hev {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion L S) :
      Ideal.Quotient.factorPow L hmn (evalₐ L n x) = evalₐ L m x := by
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective L S x
    rw [evalₐ_mk, evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk L hmn x
  let t := AdicCompletion.liftRingHom K
      (fun n => (b n).toRingHom.comp (evalₐ L n).toRingHom)
      (fun {m n} hmn => RingHom.ext fun x =>
        (hfac hmn _).trans (congrArg (b m) (hev hmn x)))
  have ht (m x) : evalₐ K m (t x) = b m (evalₐ L m x) := evalₐ_liftRingHom _ _ _ _ _
  refine ⟨t, fun x => ext_evalₐ fun m => (ht m _).trans ?_,
    fun m => ⟨b m, fun x => rfl, fun x => (ht m x).symm⟩⟩
  exact (congrArg (b m) (evalₐ_of L m x)).trans (evalₐ_of K m (g x)).symm

end

section
open AlgebraicGeometry PrimeComparison UncompletedSiteCompletion UncompletedProper
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "L" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "W(" i ")" => AdicCompletion H(i) F(i)
local notation "K(" i ")" => Masullo.PartII.Chapter2.Chart.kernel
  (Prod.fst i) (SimplexCategory.len (Prod.snd i))

private theorem pcs_marked_quotient [Smooth f] (M : MarkedCharts f N k p J)
    {i j : L} (g : i ⟶ j) (m : ℕ) :
    let a := N.adamsMap k (Masullo.PartII.Chapter2.Chart.substitute g.1 g.2)
      (Masullo.PartII.Chapter2.Chart.kernel_substitute g.1 g.2)
    ∃ e : (F(i) ⧸ H(i) ^ m) →ₐ[A] F(j) ⧸ H(j) ^ m,
      (∀ x : F(i), e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) ∧
      ∀ x : (M.test.obj i).ring, e (AdicCompletion.evalₐ H(i) m ((M.ring i).symm x)) =
        AdicCompletion.evalₐ H(j) m ((M.ring j).symm ((PrismTest.Hom.ring (M.test.map g)).hom x)) := by
  intro a
  obtain ⟨t, ht, h⟩ := pcs_quotient_map (Ideal.span {(p.val : A)} ⊔ G.I) a
  let r := (M.ring j).symm.toRingHom.comp
    ((PrismTest.Hom.ring (M.test.map g)).hom.toRingHom.comp (M.ring i).toRingHom)
  have he : r = t := by
    apply jointAdams_hom_ext f N k p J K(i) j (RingHom.id A) (by rw [Ideal.map_id])
    · exact fun x => (ht (algebraMap A F(i) x)).trans (congrArg (algebraMap F(j) W(j)) (a.commutes x))
    intro x
    have ha : a (algebraMap P(i) F(i) x) = algebraMap P(j) F(j)
        (MvPolynomial.rename (Masullo.PartII.Chapter2.Chart.substitute g.1 g.2) x) :=
      Subtype.ext (N.renameLocalization_algebraMap _ x)
    exact (congrArg (M.ring j).symm ((congrArg (PrismTest.Hom.ring (M.test.map g)).hom
      (M.poly_eq i x).symm).trans ((M.substitution g x).trans (M.poly_eq j _)))).trans
      (((M.ring j).symm_apply_apply _).trans
        ((congrArg (algebraMap F(j) W(j)) ha.symm).trans (ht _).symm))
  obtain ⟨e, he₁, he₂⟩ := h m
  refine ⟨e, he₁, fun x => (he₂ _).trans (congrArg (AdicCompletion.evalₐ H(j) m) ?_)⟩
  exact (RingHom.congr_fun he.symm _).trans (congrArg
    (fun w => (M.ring j).symm ((PrismTest.Hom.ring (M.test.map g)).hom w))
    ((M.ring i).apply_symm_apply x))

/-- The two canonical maps to a common finite quotient commute with every
chart substitution. The left map uses evaluation on a completed ring,
and the right map uses reduction of a factorial level. -/
theorem marked_reduction_naturality [Smooth f] (M : MarkedCharts f N k p J)
    {i j : L} (g : i ⟶ j) (m : ℕ) (r : ℕ+) :
    let R := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
    let V := ModuleCat.restrictScalars.{u+1} (algebraMap A (AdicCompletion G.I A))
    let U := ModuleCat.uliftFunctor.{u+1,u} A
    let Z := M.test ⋙ structureModules (J.structureMap f) J.normalization p
    let Q := fun i : L => U.obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))
    ∀ (h : N.factorialLevel k (i.1.ideal_le_kernel i.2.len) r ≤ H(i) ^ m)
      (h' : N.factorialLevel k (j.1.ideal_le_kernel j.2.len) r ≤ H(j) ^ m)
      (d : V.obj (R.obj (Z.obj i)) ⟶ Q i) (d' : V.obj (R.obj (Z.obj j)) ⟶ Q j)
      (q : U.obj ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶ Q i)
      (q' : U.obj ((levelModules f N k).obj (j, OrderDual.toDual r)) ⟶ Q j),
      (∀ x : (M.test.obj i).ring,
        d.hom (ULift.up x) = ULift.up (AdicCompletion.evalₐ H(i) m ((M.ring i).symm x))) →
      (∀ x : (M.test.obj j).ring,
        d'.hom (ULift.up x) = ULift.up (AdicCompletion.evalₐ H(j) m ((M.ring j).symm x))) →
      (∀ x : i.1.Level N k i.2.len r, q.hom (ULift.up x) = ULift.up (Ideal.Quotient.factor h x)) →
      (∀ x : j.1.Level N k j.2.len r, q'.hom (ULift.up x) = ULift.up (Ideal.Quotient.factor h' x)) →
      ∃ v : Q i ⟶ Q j, V.map (R.map (Z.map g)) ≫ d' = d ≫ v ∧
        U.map ((levelModules f N k).map (g, 𝟙 (OrderDual.toDual r))) ≫ q' = q ≫ v := by
  intro R V U Z Q h h' d d' q q' hd hd' hq hq'
  obtain ⟨e, he, he'⟩ := pcs_marked_quotient f N k p J M g m
  let v : Q i ⟶ Q j := U.map (ModuleCat.ofHom
    (X := ModuleCat.of A (F(i) ⧸ H(i) ^ m)) (Y := ModuleCat.of A (F(j) ⧸ H(j) ^ m)) e.toLinearMap)
  refine ⟨v, ModuleCat.hom_ext (LinearMap.ext fun x => ?_),
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · exact (hd' ((PrismTest.Hom.ring (M.test.map g)).hom x.down)).trans
      ((congrArg ULift.up (he' x.down).symm).trans (congrArg v.hom (hd x.down)).symm)
  · obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hq' ((Masullo.PartII.Chapter2.Chart.levelMap N k g.1 g.2 (le_refl r)).hom
      (Ideal.Quotient.mk _ x))).trans ((congrArg ULift.up (he x).symm).trans
        (congrArg v.hom (hq (Ideal.Quotient.mk _ x))).symm)

end

end Masullo.ADIV.PrimewiseComparisonUncompleted
