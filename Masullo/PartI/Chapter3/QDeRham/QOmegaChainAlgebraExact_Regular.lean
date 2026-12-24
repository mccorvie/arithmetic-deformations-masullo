module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Regular_Imports

/-!
# A functorial regular replacement of positive ℐ-chain algebras

A term consists of a lift of an element and a lift of its differential along
the action map R ⊗[ℤ] M → M. The new differential sends (x,y) to (y,0).
The product in the second coordinate is prescribed by the Leibniz rule.
The construction works for any scalar whose multiplication on R splits
additively. For Ŝ and h the splitting drops the constant coefficient.
-/

noncomputable section
namespace Masullo.ADII.Higher.RegularReplacement
open CategoryTheory HomologicalComplex IAlgebra
open scoped TensorProduct

variable {R : CommRingCat.{0}}
local notation "Cx" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "T(" X ")" => (R ⊗[ℤ] (X))

section Tensor

variable {X Y Z : ModuleCat.{0} R}

private def liftMap (f : X ⟶ Y) : T(X) →ₗ[R] T(Y) :=
  (f.hom.restrictScalars ℤ).baseChange R

private theorem liftMap_pure (f : X ⟶ Y) (a : R) (x : X) :
    liftMap f (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] f x := rfl

private theorem liftMap_id (x : T(X)) : liftMap (𝟙 X) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [map_add, hx, hy]

private theorem liftMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : T(X)) :
    liftMap g (liftMap f x) = liftMap (f ≫ g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private def act (X : ModuleCat.{0} R) : T(X) →ₗ[R] X :=
  (LinearMap.id : X →ₗ[ℤ] X).liftBaseChange R

private theorem act_pure (a : R) (x : X) : act X (a ⊗ₜ[ℤ] x) = a • x := rfl

private theorem act_map (f : X ⟶ Y) (x : T(X)) : act Y (liftMap f x) = f (act X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rw [liftMap_pure, act_pure, act_pure, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private def liftMul (b : X →ₗ[R] Y →ₗ[R] Z) : T(X) →ₗ[R] T(Y) →ₗ[R] T(Z) :=
  (LinearMap.liftBaseChangeEquiv R)
    ((LinearMap.baseChangeHom ℤ R Y Z).comp
      (LinearMap.mk₂ ℤ (fun x y => b x y) (fun _ _ _ => by rw [map_add, LinearMap.add_apply])
        (fun _ _ _ => by rw [map_zsmul, LinearMap.smul_apply])
        (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_zsmul _ _ _)))

private theorem liftMul_pure (b : X →ₗ[R] Y →ₗ[R] Z) (a c : R) (x : X) (y : Y) :
    liftMul b (a ⊗ₜ[ℤ] x) (c ⊗ₜ[ℤ] y) = (a*c) ⊗ₜ[ℤ] (b x y) := rfl

private theorem act_mul (b : X →ₗ[R] Y →ₗ[R] Z) (x : T(X)) (y : T(Y)) :
    act Z (liftMul b x y) = b (act X x) (act Y y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul c y =>
      rw [liftMul_pure, act_pure, act_pure, act_pure, map_smul b, LinearMap.smul_apply,
        map_smul, mul_smul]

private theorem tensor_regular {s : R} (d : R →+ R) (hd : ∀ a : R, d (s * a) = a)
    (X : ModuleCat.{0} R) : IsSMulRegular T(X) s := by
  have h (x : T(X)) : d.toIntLinearMap.rTensor X (s • x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x => exact congrArg (fun u => u ⊗ₜ[ℤ] x) (hd a)
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
  exact fun x y e => (h x).symm.trans ((congrArg _ e).trans (h y))

end Tensor

section Complexes

variable {K L N : CochainComplex (ModuleCat.{0} R) ℤ}

private def pairs (K : Cx) (i : ℤ) : Submodule R (T(K.X i) × T(K.X (i+1))) where
  carrier := {p | K.d i (i+1) (act _ p.1) = act _ p.2}
  zero_mem' := by change K.d _ _ (act _ 0) = act _ 0; rw [map_zero, map_zero, map_zero]
  add_mem' := by
    intro a b ha hb
    change K.d _ _ (act _ (a.1 + b.1)) = act _ (a.2 + b.2)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  smul_mem' := by
    intro c a h
    change K.d _ _ (act _ (c • a.1)) = act _ (c • a.2)
    rw [map_smul, map_smul, map_smul]
    exact congrArg (c • ·) h

private theorem condition {i : ℤ} (x : pairs K i) :
    K.d i (i+1) (act _ x.val.1) = act _ x.val.2 := x.property

private def step (K : Cx) (i : ℤ) : ModuleCat.of R (pairs K i) ⟶ ModuleCat.of R (pairs K (i+1)) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨(x.val.2, 0), by
        change K.d _ _ (act _ x.val.2) = act _ 0
        rw [← condition x, map_zero]
        exact ConcreteCategory.congr_hom (K.d_comp_d i (i+1) (i+1+1)) _⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }

private def level (K : Cx) : Cx :=
  CochainComplex.of (fun i => ModuleCat.of R (pairs K i)) (step K)
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl))

private theorem level_d (K : Cx) (i : ℤ) : (level K).d i (i+1) = step K i :=
  CochainComplex.of_d (fun j => ModuleCat.of R (pairs K j)) (step K) i

private def project (K : Cx) : level K ⟶ K where
  f i := ModuleCat.ofHom ((act _).comp ((LinearMap.fst R _ _).comp (pairs K i).subtype))
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    rw [level_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => condition x)

private theorem project_weak (K : Cx) : QuasiIso (project K) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat R) AddCommGrpCat)).mp
  refine ⟨fun i => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  apply HomologicalComplex₂.quasiIsoAt_of_elements _ n
  · intro y hy
    change K.d (n+1) (n+1+1) y = 0 at hy
    let x : pairs K (n+1) := ⟨((1 : R) ⊗ₜ[ℤ] y, 0), by
      change K.d _ _ (act _ ((1 : R) ⊗ₜ[ℤ] (show K.X (n+1) from y))) = act _ 0
      rw [act_pure, one_smul, hy, map_zero]⟩
    refine ⟨x, ?_, 0, ?_⟩
    · change (level K).d (n+1) (n+1+1) x = 0
      rw [level_d]
      rfl
    · change y = act (K.X (n+1)) ((1 : R) ⊗ₜ[ℤ] y) + K.d _ _ 0
      rw [act_pure, one_smul, map_zero, add_zero]
  · intro x hx y hy
    change (level K).d (n+1) (n+1+1) x = 0 at hx
    rw [level_d] at hx
    let a : pairs K (n+1) := x
    have he : a.val.2 = 0 := congrArg (fun z : pairs K (n+1+1) => z.val.1) hx
    let b : pairs K n := ⟨((1 : R) ⊗ₜ[ℤ] y, a.val.1), by
      change K.d _ _ (act _ ((1 : R) ⊗ₜ[ℤ] (show K.X n from y))) = act _ a.val.1
      rw [act_pure, one_smul]
      exact Eq.symm hy⟩
    refine ⟨b, ?_⟩
    change (level K).d n (n+1) b = a
    rw [level_d]
    exact Subtype.ext (Prod.ext rfl he.symm)

private def pairMap (f : K ⟶ L) (i : ℤ) :
    (level K).X i ⟶ (level L).X i :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨(liftMap (f.f i) x.val.1, liftMap (f.f (i+1)) x.val.2), by
        change L.d i _ (act _ (liftMap _ x.val.1)) = act _ (liftMap _ x.val.2)
        rw [act_map, act_map, ← condition x]
        exact ConcreteCategory.congr_hom (f.comm i (i+1)) _⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }

private def levelMap (f : K ⟶ L) : level K ⟶ level L where
  f := pairMap f
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    rw [level_d, level_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (Prod.ext rfl (map_zero _).symm))

private theorem project_natural (f : K ⟶ L) : levelMap f ≫ project L = project K ≫ f :=
  hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => act_map (f.f i) x.val.1)

private theorem levelMap_id (K : Cx) : levelMap (𝟙 K) = 𝟙 _ :=
  hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (Prod.ext (liftMap_id x.val.1) (liftMap_id x.val.2)))

private theorem levelMap_comp (f : K ⟶ L) (g : L ⟶ N) :
    levelMap (f ≫ g) = levelMap f ≫ levelMap g :=
  hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (Prod.ext (liftMap_comp (f.f i) (g.f i) x.val.1).symm
      (liftMap_comp (f.f (i+1)) (g.f (i+1)) x.val.2).symm))

private theorem levelMap_weak (f : K ⟶ L) (hf : QuasiIso f) : QuasiIso (levelMap f) := by
  have := project_weak K
  have := project_weak L
  rw [← quasiIso_iff_comp_right _ (project L), project_natural]
  exact quasiIso_comp _ _

end Complexes

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "sg(" p ")" => (ite (Even (p)) (1 : ℤ) (-1))

private def tr (K : Cx) {p q : ℤ} (e : p = q) : T(K.X p) →ₗ[R] T(K.X q) :=
  liftMap (K.XIsoOfEq e).hom

private theorem tr_rfl {K : Cx} {p : ℤ} (x : T(K.X p)) : tr K rfl x = x :=
  liftMap_id x

private theorem tr_map {K L : Cx} {p q : ℤ} (e : p = q) (f : K ⟶ L) (x : T(K.X p)) :
    tr L e (liftMap (f.f p) x) = liftMap (f.f q) (tr K e x) := by
  subst q
  rw [tr_rfl, tr_rfl]

private theorem tr_eq (K : Cx) {p q : ℤ} (e : p = q) (x : K.X p) (y : K.X q) (h : HEq x y) :
    (K.XIsoOfEq e).hom x = y := by
  subst q
  exact eq_of_heq h

private theorem pairs_heq {K : Cx} {p q : ℤ} (e : p = q) (x : pairs K p) (y : pairs K q)
    (h₁ : tr K e x.val.1 = y.val.1) (h₂ : tr K (congrArg (· + 1) e) x.val.2 = y.val.2) :
    HEq x y := by
  subst q
  rw [tr_rfl] at h₁ h₂
  exact heq_of_eq (Subtype.ext (Prod.ext h₁ h₂))

section Graded
variable (A : ChainAlgebra R)

private def μ (I J : FintypeCat.{0}) {p q r : ℤ} (e : p + q = r) :
    T((A.level I).X p) →ₗ[R] T((A.level J).X q) →ₗ[R] T((A.level sumI(I,J)).X r) :=
  (liftMul (A.mul I J p q)).compr₂ (tr (A.level _) e)

private theorem tr_mul (I J : FintypeCat.{0}) {p q r s : ℤ} (e : p + q = r) (h : r = s)
    (x : T((A.level I).X p)) (y : T((A.level J).X q)) :
    tr _ h (μ A I J e x y) = μ A I J (e.trans h) x y := by
  subst s
  exact tr_rfl _

private theorem μ_pure (I J : FintypeCat.{0}) {p q r : ℤ} (e : p + q = r)
    (a b : R) (x : (A.level I).X p) (y : (A.level J).X q) :
    μ A I J e (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) =
      (a*b) ⊗ₜ[ℤ] ((A.level sumI(I,J)).XIsoOfEq e).hom (A.mul I J p q x y) := rfl

private theorem μ_act (I J : FintypeCat.{0}) {p q r : ℤ} (e : p + q = r)
    (x : T((A.level I).X p)) (y : T((A.level J).X q)) :
    act _ (μ A I J e x y) = ((A.level sumI(I,J)).XIsoOfEq e).hom
      (A.mul I J p q (act _ x) (act _ y)) := by
  exact (act_map _ (liftMul (A.mul I J p q) x y)).trans (congrArg _ (act_mul _ x y))

private theorem μ_map {B : ChainAlgebra R} {I J K L : FintypeCat.{0}} {p q r : ℤ} (e : p + q = r)
    (f : A.level I ⟶ B.level K) (g : A.level J ⟶ B.level L)
    (k : A.level sumI(I,J) ⟶ B.level sumI(K,L))
    (h : ∀ x y, k.f (p+q) (A.mul I J p q x y) = B.mul K L p q (f.f p x) (g.f q y))
    (x : T((A.level I).X p)) (y : T((A.level J).X q)) :
    liftMap (k.f r) (μ A I J e x y) = μ B K L e (liftMap (f.f p) x) (liftMap (g.f q) y) := by
  subst r
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b y => exact congrArg (fun z => (a*b) ⊗ₜ[ℤ] z) (h x y)

private theorem μ_assoc (I J K : FintypeCat.{0}) {p q r u v w : ℤ}
    (a : p + q = u) (b : u + r = w) (c : q + r = v) (d : p + v = w)
    (x : T((A.level I).X p)) (y : T((A.level J).X q)) (z : T((A.level K).X r)) :
    liftMap ((A.rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f w) (μ A _ _ b (μ A _ _ a x y) z) =
      μ A _ _ d x (μ A _ _ c y z) := by
  subst u v w
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul l x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul m y =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul n z =>
        have he := tr_eq _ d _ _ (A.laws.assoc I J K p q r x y z).symm
        rw [μ_pure, μ_pure, μ_pure, μ_pure, liftMap_pure, mul_assoc]
        exact congrArg (fun t => (l*(m*n)) ⊗ₜ[ℤ] t) he.symm

private theorem μ_comm (I J : FintypeCat.{0}) {p q r : ℤ} (a : p + q = r) (b : q + p = r)
    (x : T((A.level I).X p)) (y : T((A.level J).X q)) :
    liftMap ((A.rename (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).f r)
      (μ A I J a x y) = sg(p*q) • μ A J I b y x := by
  subst r
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
  | tmul l x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, smul_add, hy, hy']
    | tmul m y =>
      have he := tr_eq _ b _ _ (A.laws.comm I J p q x y).symm
      rw [map_zsmul] at he
      rw [μ_pure, μ_pure, liftMap_pure, mul_comm l m, ← TensorProduct.tmul_smul]
      exact congrArg (fun t => (m*l) ⊗ₜ[ℤ] t) he.symm

end Graded

section Algebra

variable (A : ChainAlgebra R)
local notation "P(" I "," n ")" => (pairs (A.level I) n)

private theorem μ_left (I : FintypeCat.{0}) {p r : ℤ} (e : 0 + p = r)
    (x : T((A.level I).X p)) (h : r = p) :
    tr _ h (liftMap ((A.rename (I := sumI(emptyI,I)) (J := I)
      (Equiv.emptySum (Fin 0) I).toEmbedding).f r)
      (μ A _ _ e ((1:R) ⊗ₜ[ℤ] A.unit) x)) = x := by
  subst r
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx']
  | tmul a x =>
    rw [μ_pure, liftMap_pure, one_mul]
    exact congrArg (fun t => a ⊗ₜ[ℤ] t) (tr_eq _ _ _ _ (A.laws.left_unit I p x))

private theorem μ_right (I : FintypeCat.{0}) {p r : ℤ} (e : p + 0 = r)
    (x : T((A.level I).X p)) (h : r = p) :
    tr _ h (liftMap ((A.rename (I := sumI(I,emptyI)) (J := I)
      (Equiv.sumEmpty I (Fin 0)).toEmbedding).f r)
      (μ A _ _ e x ((1:R) ⊗ₜ[ℤ] A.unit))) = x := by
  subst r
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx']
  | tmul a x =>
    rw [μ_pure, liftMap_pure, mul_one]
    exact congrArg (fun t => a ⊗ₜ[ℤ] t) (tr_eq _ _ _ _ (A.laws.right_unit I p x))

private def one : P(emptyI,0) :=
  ⟨((1 : R) ⊗ₜ[ℤ] A.unit, 0), by
    change (A.level _).d _ _ (act _ ((1:R) ⊗ₜ[ℤ] A.unit)) = act _ 0
    rw [act_pure, one_smul, map_zero]
    exact A.laws.unit_closed⟩

private def product (I J : FintypeCat.{0}) (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    P(sumI(I,J),p+q) :=
  ⟨(μ A I J rfl x.val.1 y.val.1,
    μ A I J (show p+1+q = p+q+1 by omega) x.val.2 y.val.1 +
    sg(p) • μ A I J (show p+(q+1) = p+q+1 by omega) x.val.1 y.val.2), by
    apply (show ∀ a b, (A.level sumI(I,J)).d (p+q) (p+q+1) (act _ a) = act _ b →
      (a,b) ∈ pairs (A.level sumI(I,J)) (p+q) from fun _ _ h => h)
    rw [μ_act, map_add, map_zsmul, μ_act, μ_act, ← condition x, ← condition y]
    exact A.laws.leibniz I J p q _ _⟩

private def mul (I J : FintypeCat.{0}) (p q : ℤ) : P(I,p) →ₗ[R] P(J,q) →ₗ[R] P(sumI(I,J),p+q) :=
  LinearMap.mk₂ R (product A I J p q)
    (by
      intro x y z
      apply Subtype.ext
      simp only [product, Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add,
        LinearMap.add_apply, smul_add, Prod.mk_add_mk]
      exact congrArg (Prod.mk _) (add_add_add_comm _ _ _ _))
    (by
      intro a x y
      apply Subtype.ext
      simp only [product, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, map_smul,
        LinearMap.smul_apply, smul_add, Prod.smul_mk]
      rw [smul_comm a (sg(p))])
    (by
      intro x y z
      apply Subtype.ext
      simp only [product, Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add,
        smul_add, Prod.mk_add_mk]
      exact congrArg (Prod.mk _) (add_add_add_comm _ _ _ _))
    (by
      intro a x y
      apply Subtype.ext
      simp only [product, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd,
        map_smul, smul_add, Prod.smul_mk]
      rw [smul_comm a (sg(p))])

private def external : ExternalProduct R where
  level I := level (A.level I)
  rename u := levelMap (A.rename u)
  rename_id I := by rw [A.rename_id, levelMap_id]
  rename_comp u v := by rw [A.rename_comp, levelMap_comp]
  positive u h := levelMap_weak _ (A.positive u h)
  unit := one A
  mul := mul A

private theorem fst_mul (I J : FintypeCat.{0}) (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    (mul A I J p q x y).val.1 = μ A I J rfl x.val.1 y.val.1 := rfl

private theorem snd_mul (I J : FintypeCat.{0}) (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    (mul A I J p q x y).val.2 =
      μ A I J (show p+1+q = p+q+1 by omega) x.val.2 y.val.1 +
      sg(p) • μ A I J (show p+(q+1) = p+q+1 by omega) x.val.1 y.val.2 := rfl

private theorem mul_map {B : ChainAlgebra R} {I J K L : FintypeCat.{0}}
    (f : A.level I ⟶ B.level K) (g : A.level J ⟶ B.level L)
    (k : A.level sumI(I,J) ⟶ B.level sumI(K,L))
    (h : ∀ p q x y, k.f (p+q) (A.mul I J p q x y) = B.mul K L p q (f.f p x) (g.f q y))
    (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    (levelMap k).f _ (mul A I J p q x y) =
      mul B K L p q ((levelMap f).f p x) ((levelMap g).f q y) := by
  apply Subtype.ext
  apply Prod.ext
  · exact μ_map A rfl f g k (h p q) _ _
  · change liftMap (k.f _) (mul A I J p q x y).val.2 = (mul B K L p q _ _).val.2
    rw [snd_mul, map_add, map_zsmul, μ_map A _ f g k (h _ _), μ_map A _ f g k (h _ _)]
    rfl

end Algebra

private theorem sg_add (p q : ℤ) : sg(p+q) = sg(p) * sg(q) := by
  by_cases hp : Even p <;> by_cases hq : Even q <;> simp [hp, hq, Int.even_add]

private theorem sg_succ (p : ℤ) : sg(p+1) = -sg(p) := by
  rw [sg_add]
  simp

private theorem sg_sq (p : ℤ) : sg(p) * sg(p) = 1 := by
  split <;> simp

section Laws
variable (A : ChainAlgebra R)
local notation "P(" I "," n ")" => (pairs (A.level I) n)

private theorem mul_left (I : FintypeCat.{0}) (p : ℤ) (x : P(I,p)) :
    HEq ((levelMap (A.rename (I := sumI(emptyI,I)) (J := I)
      (Equiv.emptySum (Fin 0) I).toEmbedding)).f _ (mul A _ _ 0 p (one A) x)) x := by
  apply pairs_heq (zero_add p)
  · exact μ_left A I rfl x.val.1 _
  · change tr _ _ (liftMap _ (mul A _ _ 0 p (one A) x).val.2) = _
    rw [snd_mul, show (one A).val.2 = 0 from rfl, map_zero, LinearMap.zero_apply,
      zero_add (M := T((A.level sumI(emptyI,I)).X (0+p+1))),
      show sg((0:ℤ)) = 1 by simp, one_smul]
    exact μ_left A I (r := 0+p+1) (by omega) x.val.2 (by omega)

private theorem mul_right (I : FintypeCat.{0}) (p : ℤ) (x : P(I,p)) :
    HEq ((levelMap (A.rename (I := sumI(I,emptyI)) (J := I)
      (Equiv.sumEmpty I (Fin 0)).toEmbedding)).f _ (mul A _ _ p 0 x (one A))) x := by
  apply pairs_heq (add_zero p)
  · exact μ_right A I rfl x.val.1 _
  · change tr _ _ (liftMap _ (mul A _ _ p 0 x (one A)).val.2) = _
    rw [snd_mul, show (one A).val.2 = 0 from rfl, map_zero, smul_zero,
      add_zero (M := T((A.level sumI(I,emptyI)).X (p+0+1)))]
    exact μ_right A I (r := p+0+1) (by omega) x.val.2 (by omega)

private theorem mul_assoc_pair (I J K : FintypeCat.{0}) (p q r : ℤ)
    (x : P(I,p)) (y : P(J,q)) (z : P(K,r)) :
    HEq ((levelMap (A.rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding)).f _ (mul A _ K _ r (mul A I J p q x y) z))
      (mul A I _ p _ x (mul A J K q r y z)) := by
  apply pairs_heq (add_assoc p q r)
  · change tr _ _ (liftMap _ (mul A _ K _ r (mul A I J p q x y) z).val.1) = _
    rw [tr_map, fst_mul, tr_mul, fst_mul]
    exact μ_assoc A I J K rfl (add_assoc p q r) rfl rfl _ _ _
  · change tr _ _ (liftMap _ (mul A _ K _ r (mul A I J p q x y) z).val.2) =
      (mul A I _ p _ x (mul A J K q r y z)).val.2
    rw [tr_map, snd_mul, snd_mul, snd_mul, snd_mul, fst_mul, fst_mul]
    simp only [map_add, LinearMap.add_apply, map_zsmul,
      LinearMap.smul_apply]
    have hx := μ_assoc A I J K (show p+1+q = p+q+1 by omega)
      (show p+q+1+r = p+(q+r)+1 by omega) rfl
      (show p+1+(q+r) = p+(q+r)+1 by omega) x.val.2 y.val.1 z.val.1
    have hy := μ_assoc A I J K (show p+(q+1) = p+q+1 by omega)
      (show p+q+1+r = p+(q+r)+1 by omega) (show q+1+r = q+r+1 by omega)
      (show p+(q+r+1) = p+(q+r)+1 by omega) x.val.1 y.val.2 z.val.1
    have hz := μ_assoc A I J K rfl (show p+q+(r+1) = p+(q+r)+1 by omega)
      (show q+(r+1) = q+r+1 by omega) (show p+(q+r+1) = p+(q+r)+1 by omega)
      x.val.1 y.val.1 z.val.2
    rw [tr_mul A sumI(I,J) K, tr_mul A sumI(I,J) K, tr_mul A sumI(I,J) K, hx, hy, hz,
      sg_add p q, smul_add, mul_smul]
    exact add_assoc _ _ _

private theorem sign_swap (p q : ℤ) :
    sg(p) * sg(p*(q+1)) = sg(p*q) := by
  rw [mul_add, mul_one, sg_add, mul_comm (sg(p*q)), ← mul_assoc, sg_sq, one_mul]

private theorem mul_comm_pair (I J : FintypeCat.{0}) (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    HEq ((levelMap (A.rename (I := sumI(I,J)) (J := sumI(J,I))
      (Equiv.sumComm I J).toEmbedding)).f _ (mul A I J p q x y))
      (sg(p*q) • mul A J I q p y x) := by
  apply pairs_heq (add_comm p q)
  · change tr _ _ (liftMap _ (mul A I J p q x y).val.1) = _
    rw [tr_map, fst_mul, tr_mul]
    exact μ_comm A I J (add_comm p q) rfl _ _
  · change tr _ _ (liftMap _ (mul A I J p q x y).val.2) = sg(p*q) • (mul A J I q p y x).val.2
    rw [tr_map]
    simp only [snd_mul, map_add, map_zsmul, tr_mul]
    rw [μ_comm A I J _ (by omega), μ_comm A I J _ (by omega), ← mul_smul, sign_swap,
      add_mul, one_mul, sg_add, smul_add, mul_smul]
    exact add_comm _ _

private theorem fst_cast {K : Cx} {p q : ℤ} (e : p = q) (x : pairs K p) :
    (show pairs K q from ((level K).XIsoOfEq e).hom x).val.1 = tr K e x.val.1 := by
  subst q
  exact (tr_rfl _).symm

private theorem snd_cast {K : Cx} {p q : ℤ} (e : p = q) (x : pairs K p) :
    (show pairs K q from ((level K).XIsoOfEq e).hom x).val.2 =
      tr K (congrArg (· + 1) e) x.val.2 := by
  subst q
  exact (tr_rfl _).symm

private theorem leibniz (I J : FintypeCat.{0}) (p q : ℤ) (x : P(I,p)) (y : P(J,q)) :
    (level (A.level sumI(I,J))).d (p+q) (p+q+1) (mul A I J p q x y) =
      ((level (A.level sumI(I,J))).XIsoOfEq (show p+1+q = p+q+1 by omega)).hom
        (mul A I J (p+1) q ((level (A.level I)).d p (p+1) x) y) +
      sg(p) • ((level (A.level sumI(I,J))).XIsoOfEq (show p+(q+1) = p+q+1 by omega)).hom
        (mul A I J p (q+1) x ((level (A.level J)).d q (q+1) y)) := by
  rw [level_d, level_d, level_d]
  let a : P(I,p+1) := step (A.level I) p x
  let b : P(J,q+1) := step (A.level J) q y
  let K := A.level sumI(I,J)
  let e : p+1+q = p+q+1 := by omega
  let f : p+(q+1) = p+q+1 := by omega
  let l : pairs K (p+q+1) := ((level K).XIsoOfEq e).hom (mul A I J _ _ a y)
  let r : pairs K (p+q+1) := ((level K).XIsoOfEq f).hom (mul A I J _ _ x b)
  apply Subtype.ext
  apply Prod.ext
  · change (mul A I J p q x y).val.2 = l.val.1 + sg(p) • r.val.1
    dsimp only [l, r]
    erw [fst_cast, fst_cast, snd_mul, fst_mul, fst_mul, tr_mul A I J, tr_mul A I J]
    rfl
  · change 0 = l.val.2 + sg(p) • r.val.2
    dsimp only [l, r]
    erw [snd_cast, snd_cast, snd_mul, snd_mul, show a.val.2 = 0 from rfl,
      show b.val.2 = 0 from rfl, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
    simp only [zero_add, add_zero]
    erw [map_zsmul, tr_mul A I J, tr_mul A I J, sg_succ, neg_smul]
    exact (neg_add_cancel _).symm

private theorem laws : (external A).Laws where
  unit_closed := by
    change (level (A.level emptyI)).d 0 (0+1) (one A) = 0
    rw [level_d]
    rfl
  natural u v := mul_map A (A.rename u) (A.rename v) (A.rename (u.sumMap v))
    (A.laws.natural u v)
  left_unit := mul_left A
  right_unit := mul_right A
  assoc := mul_assoc_pair A
  comm := mul_comm_pair A
  leibniz := leibniz A

end Laws

private def resolve (A : ChainAlgebra R) : ChainAlgebra R :=
  ⟨external A, laws A⟩

private def projection (A : ChainAlgebra R) : resolve A ⟶ A where
  app I := project (A.level I)
  natural _ := project_natural _
  unit := one_smul R A.unit
  mul I J _ _ _ _ := μ_act A I J rfl _ _

private def resolveMap {A B : ChainAlgebra R} (f : A ⟶ B) : resolve A ⟶ resolve B where
  app I := levelMap (f.app I)
  natural u := by
    change levelMap _ ≫ levelMap _ = levelMap _ ≫ levelMap _
    rw [← levelMap_comp, f.natural, levelMap_comp]
  unit := Subtype.ext (Prod.ext (congrArg (fun t => (1:R) ⊗ₜ[ℤ] t) f.unit)
    (map_zero (liftMap ((f.app emptyI).f (0+1)))))
  mul I J := mul_map A (f.app I) (f.app J) (f.app sumI(I,J)) (f.mul I J)

private def resolution (R : CommRingCat.{0}) : ChainAlgebra R ⥤ ChainAlgebra R where
  obj := resolve
  map := resolveMap
  map_id A := ChainAlgebra.Hom.ext (funext fun I => levelMap_id (A.level I))
  map_comp f g := ChainAlgebra.Hom.ext (funext fun I => levelMap_comp (f.app I) (g.app I))

private def resolutionMap (R : CommRingCat.{0}) : resolution R ⟶ 𝟭 _ where
  app := projection
  naturality _ _ f := ChainAlgebra.Hom.ext (funext fun I => project_natural (f.app I))

private theorem regular {s : R} (d : R →+ R) (hd : ∀ a : R, d (s * a) = a)
    (A : ChainAlgebra R) (I : FintypeCat.{0}) (n : ℤ) :
    IsSMulRegular (((resolve A).level I).X n) s := by
  intro x y he
  apply Subtype.ext
  exact Prod.ext (tensor_regular d hd ((A.level I).X n)
    (congrArg (fun z : pairs (A.level I) n => z.val.1) he))
    (tensor_regular d hd ((A.level I).X (n+1))
      (congrArg (fun z : pairs (A.level I) n => z.val.2) he))

/-- A functorial resolution on all levels, including the empty set.
The only scalar hypothesis is an additive left inverse to multiplication. -/
public theorem exists_resolution (R : CommRingCat.{0}) (s : R) (d : R →+ R)
    (hd : ∀ a : R, d (s * a) = a) :
    ∃ (F : ChainAlgebra R ⥤ ChainAlgebra R) (ε : F ⟶ 𝟭 _),
      (∀ A I, QuasiIso ((ε.app A).app I)) ∧
      ∀ A I n, IsSMulRegular (((F.obj A).level I).X n) s :=
  ⟨resolution R, resolutionMap R, fun A I => project_weak (A.level I),
    fun A I n => regular d hd A I n⟩

section Taylor

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "hs" => algebraMap S Sh h

private def dropConstant : PowerSeries ℤ →+ PowerSeries ℤ where
  toFun a := PowerSeries.mk fun n => PowerSeries.coeff (n+1) a
  map_zero' := by ext n; rw [PowerSeries.coeff_mk, map_zero, map_zero]
  map_add' a b := by ext n; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, map_add]

private theorem leftInverse :
    ∃ d : Sh →+ Sh, ∀ a : Sh, d ((hs) * a) = a := by
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  refine ⟨e.symm.toAddMonoidHom.comp (dropConstant.comp e.toAddMonoidHom), fun x => ?_⟩
  apply e.injective
  change e (e.symm (dropConstant (e ((hs) * x)))) = e x
  erw [RingEquiv.apply_symm_apply, map_mul, he]
  ext n
  change PowerSeries.coeff n (PowerSeries.mk fun i =>
    PowerSeries.coeff (i+1) (PowerSeries.X * e x)) = PowerSeries.coeff n (e x)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]

/-- Paper: Complete Theorem I.3.5.1.1, p. 98.
Replace a diagram of completed-base algebras simultaneously by algebras
having h-regular modules in every degree of every finite-set level. -/
public theorem cover {J : Type 1} [Category.{0} J] (D : J ⥤ IAlgebra) :
    ∃ (Y : J ⥤ IAlgebra) (r : Y ⟶ D), diagramEquivalences weakEquivalences _ r ∧
      ∀ X I n, IsSMulRegular (((presentation.functor.obj (Y.obj X)).level I).X n) (hs) := by
  obtain ⟨d, hd⟩ := leftInverse
  obtain ⟨F, ε, hε, hf⟩ := exists_resolution (CommRingCat.of Sh) (hs) d hd
  let B := D ⋙ presentation.functor
  let Y := (B ⋙ F) ⋙ presentation.inverse
  let u : Y ⋙ presentation.functor ⟶ B :=
    Functor.whiskerLeft (B ⋙ F) presentation.counitIso.hom ≫ Functor.whiskerLeft B ε
  let r : Y ⟶ D := (presentation.fullyFaithfulFunctor.whiskeringRight J).preimage u
  have hr : Functor.whiskerRight r presentation.functor = u :=
    (presentation.fullyFaithfulFunctor.whiskeringRight J).map_preimage _
  refine ⟨Y, r, ?_, ?_⟩
  · intro X
    let E := ChainAlgebra.evaluation (CommRingCat.of Sh)
    change QuasiIso (E.map ((Functor.whiskerRight r presentation.functor).app X))
    rw [hr, show u.app X = presentation.counitIso.hom.app _ ≫ ε.app (B.obj X) from rfl,
      E.map_comp, quasiIso_iff_comp_left]
    exact hε _ _
  · intro X I n
    let e := presentation.counitIso.app (F.obj (B.obj X))
    let g : (presentation.functor.obj (Y.obj X)).level I ≅ (F.obj (B.obj X)).level I :=
      ⟨e.hom.app I, e.inv.app I, congrArg (fun f => ChainAlgebra.Hom.app f I) e.hom_inv_id,
        congrArg (fun f => ChainAlgebra.Hom.app f I) e.inv_hom_id⟩
    exact ((HomologicalComplex.Hom.isoApp g n).toLinearEquiv.isSMulRegular_congr _).mpr (hf _ _ _)

end Taylor
end Masullo.ADII.Higher.RegularReplacement
