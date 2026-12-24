module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Taylor
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Exterior
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Differentials_Imports

/-! Complete Theorem III.4.5.2.1, pp. 346–347. A coordinate description of
completed Kähler forms when coordinates are étale on the special fibre.
The algebraic module of differentials need not be finite. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open KaehlerDifferential MvPolynomial

section Differentials

variable {V B : Type} [CommRing V] [CommRing B] [Algebra V B] {l : ℕ}

variable (t : V) (y : Fin l → B)

private theorem special_div {N : Type} [AddCommGroup N] [Module B N] [Module V N]
    [IsScalarTower V B N]
    (he : UnramifiedAt t y) (g : Ω[B⁄V] →ₗ[B] N) (hg : ∀ i, g (D V B (y i)) = 0) (a : Ω[B⁄V]) :
    ∃ b, g a = algebraMap V B t • b := by
  obtain ⟨ρ,hρ,hC,hX⟩ := he
  let I := Ideal.span {algebraMap V B t}
  let W := I • (⊤ : Submodule B N)
  let f := g.compDer (D V B)
  let d : B ⧸ I →+ N ⧸ W := QuotientAddGroup.lift I.toAddSubgroup
    (W.mkQ.toAddMonoidHom.comp f.toLinearMap.toAddMonoidHom) (by
      intro b hb
      change W.mkQ (f b) = 0
      obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp (show b ∈ I from hb)
      rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top)
  have hd (b : B) : d (Ideal.Quotient.mk I b) = W.mkQ (f b) := rfl
  have hm (a b : B ⧸ I) : d (a*b) = a • d b + b • d a := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hd, hd, hd, f.leibniz, map_add, map_smul, map_smul]
    rfl
  have hz : W.mkQ.comp g = 0 := by
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (span_range_derivation V B)]
    rintro ⟨_,b,rfl⟩
    change d (Ideal.Quotient.mk I b) = 0
    refine special_deriv_zero ρ hρ d hm ?_ ?_ _
    · intro r
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hC,hd,f.map_algebraMap,map_zero]
    intro i
    rw [hX,hd]
    change W.mkQ (g (D V B (y i))) = 0
    rw [hg,map_zero]
  have ha : g a ∈ W := (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun hz a)
  dsimp only [W, I] at ha
  rw [ Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at ha
  obtain ⟨b,_,hb⟩ := ha
  exact ⟨b,hb.symm⟩

private def proj (δ : Fin l → Derivation V B B) : Ω[B⁄V] →ₗ[B] (Fin l → B) :=
  LinearMap.pi fun i => (linearMapEquivDerivation V B).symm (δ i)

private theorem proj_D (δ : Fin l → Derivation V B B) (a : B) (i : Fin l) :
    proj δ (D V B a) i = δ i a := by
  change (linearMapEquivDerivation V B).symm (δ i) (D V B a) = _
  rw [← linearMapEquivDerivation_apply_apply, LinearEquiv.apply_symm_apply]

private def liftDy : (Fin l → B) →ₗ[B] Ω[B⁄V] :=
  (Pi.basisFun B (Fin l)).constr B fun j => D V B (y j)

private theorem liftDy_apply (i : Fin l) :
    liftDy (V := V) y (Pi.basisFun B (Fin l) i) = D V B (y i) :=
  Module.Basis.constr_basis _ _ _ _

variable (δ : Fin l → Derivation V B B)

private theorem proj_y (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (j : Fin l) :
    proj δ (D V B (y j)) = Pi.basisFun B (Fin l) j := by
  funext i
  rw [proj_D, hδ, Pi.basisFun_apply, Pi.single_apply]

private theorem proj_lift (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) :
    (proj δ).comp (liftDy y) = LinearMap.id := by
  apply (Pi.basisFun B (Fin l)).ext
  intro i
  rw [LinearMap.comp_apply,liftDy_apply,proj_y y δ hδ,LinearMap.id_apply]

private theorem error_div (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (r : ℕ) (a : Ω[B⁄V]) :
    ∃ b, a - liftDy y (proj δ a) = (algebraMap V B t)^r • b := by
  let G := LinearMap.id - (liftDy y).comp (proj δ)
  change ∃ b, G a = _
  have hG (i : Fin l) : G (D V B (y i)) = 0 := by
    simp only [G, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, proj_y y δ hδ,
      liftDy_apply, sub_self]
  have hi (a : Ω[B⁄V]) : G (G a) = G a := by
    change G a - liftDy y (proj δ (a - liftDy y (proj δ a))) = _
    rw [map_sub, ← LinearMap.comp_apply, proj_lift y δ hδ,LinearMap.id_apply,sub_self,map_zero,sub_zero]
  induction r generalizing a with
  | zero => exact ⟨_,by rw [pow_zero,one_smul]⟩
  | succ r ih =>
    obtain ⟨b,hb⟩ := special_div t y he G hG a
    obtain ⟨z,hz⟩ := ih b
    exact ⟨z,by rw [← hi a, hb, map_smul, hz, pow_succ', mul_smul]⟩

private theorem alt_sub {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    {n : ℕ} (F : MultilinearMap (RingHom.id B) (fun _ : Fin n => M) N) (a b : Fin n → M)
    (c : B) (h : ∀ i, ∃ z, a i - b i = c • z) :
    ∃ z, F a - F b = c • z := by
  have he := F.map_sub_map_piecewise a b Finset.univ
  rw [Finset.piecewise_univ] at he
  rw [he]
  let v (i j : Fin n) := if j ∈ (Finset.univ : Finset (Fin n)) → j < i then a j
    else if i = j then a j - b j else b j
  have hs (i : Fin n) : ∃ z, F (v i) = c • z := by
    obtain ⟨z,hz⟩ := h i
    have hv : v i i = c • z := by simp only [v, Finset.mem_univ, forall_const, lt_self_iff_false,
      ite_false, ite_true,hz]
    have hh := F.map_update_smul (v i) i c z
    rw [← hv, Function.update_eq_self, RingHom.id_apply] at hh
    exact ⟨F (Function.update (v i) i z),hh⟩
  choose z hz using hs
  exact ⟨∑ i, z i,by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => hz i⟩

local notation "Forms[" n "]" => (⋀[B]^n (Ω[B⁄V]))
local notation "Rows[" n "]" => ((Fin n ↪o Fin l) → B)

private theorem wedge_error (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (n r : ℕ) (a : Forms[n]) :
    ∃ z, a - exteriorPower.map n (liftDy y) (exteriorPower.map n (proj δ) a) =
      (algebraMap V B t)^r • z := by
  have ha : a ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B n (M := Ω[B⁄V]))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v,rfl⟩ := ha
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    exact alt_sub (exteriorPower.ιMulti B n).toMultilinearMap v _ _ (fun i =>
      error_div t y δ he hδ r (v i))
  | zero => exact ⟨0,by rw [map_zero,map_zero,sub_zero,smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨z+w,by rw [map_add,map_add,smul_add,← hz,← hw,add_sub_add_comm]⟩
  | smul c a _ ha =>
    obtain ⟨z,hz⟩ := ha
    exact ⟨c • z,by rw [map_smul,map_smul,← smul_sub,hz,smul_comm]⟩

private def basisRows (B : Type) [CommRing B] (l n : ℕ) :
    ↥(⋀[B]^n (Fin l → B)) ≃ₗ[B] ((Fin n ↪o Fin l) → B) :=
  ((Pi.basisFun B (Fin l)).exteriorPower n).equivFun.trans
    (LinearEquiv.funCongrLeft B B Set.powersetCard.ofFinEmbEquiv)

private def readForm (n : ℕ) : Forms[n] →ₗ[B] Rows[n] :=
  (basisRows B l n).toLinearMap.comp (exteriorPower.map n (proj δ))

private def writeForm (n : ℕ) : Rows[n] →ₗ[B] Forms[n] :=
  (exteriorPower.map n (liftDy y)).comp (basisRows B l n).symm.toLinearMap

private theorem read_write (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (n : ℕ)
    (a : Rows[n]) : readForm δ n (writeForm (V := V) y n a) = a := by
  simp only [readForm,writeForm,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← LinearMap.comp_apply (exteriorPower.map n (proj δ)) (exteriorPower.map n (liftDy y)),
    ← exteriorPower.map_comp, proj_lift y δ hδ, exteriorPower.map_id,LinearMap.id_apply,
    LinearEquiv.apply_symm_apply]

private theorem completed_inverse {M N : Type} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module V N] (f : M →ₗ[V] N) (g : N →ₗ[V] M)
    (h : ∀ (r : ℕ) a, ∃ z, a - g (f a) = t^r • z)
    (x : AdicCompletion (Ideal.span {t}) M) :
    AdicCompletion.map (Ideal.span {t}) g (AdicCompletion.map (Ideal.span {t}) f x) = x := by
  apply AdicCompletion.ext
  intro r
  rw [AdicCompletion.map_val_apply, AdicCompletion.map_val_apply]
  obtain ⟨a,hx⟩ := Submodule.Quotient.mk_surjective _ (x.val r)
  rw [← hx, LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply, eq_comm,
    Submodule.Quotient.eq, Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  obtain ⟨z,hz⟩ := h r a
  exact ⟨z,Submodule.mem_top,hz.symm⟩

private def completeRows [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (n : ℕ) :
    AdicCompletion (Ideal.span {t}) Forms[n] ≃ₗ[V] Rows[n] := by
  let I := Ideal.span {t}
  let f := (readForm δ n).restrictScalars V
  let g := (writeForm (V := V) y n).restrictScalars V
  have he₁ (r : ℕ) (a : Forms[n]) : ∃ z, a - g (f a) = t^r • z := by
    simp only [g,f, LinearMap.restrictScalars_apply,readForm,writeForm,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    obtain ⟨z,hz⟩ := wedge_error t y δ he hδ n r a
    exact ⟨z,by rw [hz, ← map_pow, IsScalarTower.algebraMap_smul]⟩
  have he₂ (r : ℕ) (a : Rows[n]) : ∃ z, a - f (g a) = t^r • z := by
    refine ⟨0,?_⟩
    change a - readForm δ n (writeForm (V := V) y n a) = _
    rw [read_write y δ hδ,sub_self,smul_zero]
  have hh : Function.Bijective ((AdicCompletion.map I f).restrictScalars V) :=
    ⟨Function.LeftInverse.injective (g := AdicCompletion.map I g) (completed_inverse t f g he₁),
      Function.RightInverse.surjective (g := AdicCompletion.map I g) (completed_inverse t g f he₂)⟩
  exact (LinearEquiv.ofBijective _ hh).trans (AdicCompletion.ofLinearEquiv I Rows[n]).symm

attribute [local instance] Classical.propDecidable

-- Determinant expansion as in the framed reduction of FormalGroupDerivative.
-- Expand along the new first row. Each minor tests whether the remaining indices equal J.
private theorem exteriorBasis_coord_insert {T : Type*} [CommRing T]
    {W : Type*} [AddCommGroup W] [Module T W] {k d : ℕ} (b : Module.Basis (Fin d) T W)
    (I : Fin (k+1) ↪o Fin d) (J : Fin k ↪o Fin d) (ω : W) :
    (b.exteriorPower (k+1)).coord (Set.powersetCard.ofFinEmbEquiv I)
        (exteriorPower.ιMulti T (k+1) (Fin.cons ω fun j ↦ b (J j))) =
      ∑ j : Fin (k+1), if J = j.succAboveOrderEmb.trans I then
        (-1 : T) ^ j.val * b.coord (I j) ω else 0 := by
  classical
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_succ_row_zero]
  simp only [Matrix.of_apply, Fin.cons_zero, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let L := j.succAboveOrderEmb.trans I
  let s := Set.powersetCard.ofFinEmbEquiv L
  let r := Set.powersetCard.ofFinEmbEquiv J
  have hm := exteriorPower.ιMultiDual_apply_ιMulti T k b s (fun i ↦ b (J i))
  simp only [s, Equiv.symm_apply_apply] at hm
  have hm' : (exteriorPower.ιMultiDual T k b s) (exteriorPower.ιMulti T k fun i ↦ b (J i)) =
      Matrix.det ((Matrix.of fun (i j : Fin (k+1)) ↦
        b.coord (I j) (Fin.cons (α := fun _ ↦ W) ω (fun i ↦ b (J i)) i)).submatrix
        Fin.succ j.succAbove) := hm
  rw [← hm']
  have hw : exteriorPower.ιMulti T k (fun i ↦ b (J i)) = exteriorPower.ιMulti_family T k b r := by
    rw [exteriorPower.ιMulti_family, show Set.powersetCard.ofFinEmbEquiv.symm r = J from
      Equiv.symm_apply_apply _ _]
    rfl
  rw [hw]
  by_cases h : J = L
  · have he : r = s := congrArg Set.powersetCard.ofFinEmbEquiv h
    rw [he, exteriorPower.ιMultiDual_apply_diag, mul_one, ite_eq_left h]
  · have he : s ≠ r := fun hr ↦ h (Set.powersetCard.ofFinEmbEquiv.injective hr.symm)
    rw [exteriorPower.ιMultiDual_apply_nondiag _ _ _ _ _ he, mul_zero, ite_eq_right h]

private def wedgeDy (n : ℕ) (J : Fin n ↪o Fin l) : Forms[n] :=
  exteriorPower.ιMulti B n fun i => D V B (y (J i))

private theorem write_expansion (n : ℕ) (a : Rows[n]) :
    writeForm (V := V) y n a = ∑ J, a J • wedgeDy (V := V) y n J := by
  let E : (Fin n ↪o Fin l) ≃ _ := Set.powersetCard.ofFinEmbEquiv
  let b := Pi.basisFun B (Fin l)
  let c := LinearEquiv.funCongrLeft B B E.symm a
  change exteriorPower.map n (liftDy y) ((b.exteriorPower n).equivFun.symm c) = _
  rw [Module.Basis.equivFun_symm_apply, map_sum, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hc : c (E J) = a J := congrArg a (E.symm_apply_apply J)
  rw [hc, map_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    show Set.powersetCard.ofFinEmbEquiv.symm (E J) = J from E.symm_apply_apply J,
    exteriorPower.map_apply_ιMulti]
  exact congrArg (a J • ·) (congrArg (exteriorPower.ιMulti B n)
    (funext fun i => liftDy_apply y (J i)))

private theorem read_d_term (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0)
    (n : ℕ) (I : Fin (n+1) ↪o Fin l) (J : Fin n ↪o Fin l) (a : B) :
    readForm δ (n+1) (deRhamDifferential (A := V) n (a • wedgeDy y n J)) I =
      ∑ j : Fin (n+1), if J = j.succAboveOrderEmb.trans I then
        (-1 : B) ^ j.val * δ (I j) a else 0 := by
  let w : Fin (n+1) → B := Fin.cons a (fun i => y (J i))
  have hw := deRhamDifferential_smul_ιMulti_D (A := V) n w
  change deRhamDifferential (A := V) n (a • wedgeDy y n J) = _ at hw
  let b := Pi.basisFun B (Fin l)
  let ω := proj δ (D V B a)
  have hv : proj δ ∘ (fun j => D V B (w j)) =
      Fin.cons (α := fun _ => Fin l → B) ω (fun j => b (J j)) := by
    funext j
    exact Fin.cases rfl (fun i => proj_y y δ hδ (J i)) j
  rw [hw]
  change (b.exteriorPower (n+1)).coord (Set.powersetCard.ofFinEmbEquiv I)
    (exteriorPower.map (n+1) (proj δ) _) = _
  rw [exteriorPower.map_apply_ιMulti,hv,exteriorBasis_coord_insert]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : b.coord (I j) ω = δ (I j) a := by
    change (Pi.basisFun B (Fin l)).repr ω (I j) = _
    rw [Pi.basisFun_repr]
    exact proj_D δ a _
  rw [h]

private theorem read_d_write (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0)
    (n : ℕ) (I : Fin (n+1) ↪o Fin l) (a : Rows[n]) :
    readForm δ (n+1) (deRhamDifferential (A := V) n (writeForm y n a)) I =
      ∑ j : Fin (n+1), (-1 : ℤ) ^ j.val • δ (I j) (a (j.succAboveOrderEmb.trans I)) := by
  rw [write_expansion,map_sum,map_sum,Finset.sum_apply]
  simp only [read_d_term y δ hδ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),← Int.cast_smul_eq_zsmul B,
    Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul]

private theorem completeRows_of [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (n : ℕ) (a : Forms[n]) :
    completeRows t y δ he hδ n (AdicCompletion.of _ _ a) = readForm δ n a :=
  AdicCompletion.ofLinearEquiv_symm_of _ _

private theorem completeRows_d [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) (n : ℕ)
    (a : AdicCompletion (Ideal.span {t}) Forms[n]) (I : Fin (n+1) ↪o Fin l) :
    completeRows t y δ he hδ (n+1)
      (AdicCompletion.map _ (deRhamDifferential (A := V) n) a) I =
      ∑ j : Fin (n+1), (-1 : ℤ) ^ j.val • δ (I j)
        (completeRows t y δ he hδ n a (j.succAboveOrderEmb.trans I)) := by
  have hs : Function.Surjective (fun b => AdicCompletion.of (Ideal.span {t}) Forms[n]
      (writeForm (V := V) y n b)) := by
    intro x
    refine ⟨completeRows t y δ he hδ n x, (completeRows t y δ he hδ n).injective ?_⟩
    rw [completeRows_of, read_write y δ hδ]
  obtain ⟨b,rfl⟩ := hs a
  rw [AdicCompletion.map_of,completeRows_of, completeRows_of,read_write y δ hδ]
  exact read_d_write y δ hδ n I b

local notation "Deg[" n "]" => {E : Finset (Fin l) // (E.card : ℤ) = n}

private def sortedSet (l n : ℕ) :
    (Fin n ↪o Fin l) ≃ {E : Finset (Fin l) // (E.card : ℤ) = n} :=
  Set.powersetCard.ofFinEmbEquiv.trans {
    toFun s := ⟨s.val,congrArg Nat.cast s.property⟩
    invFun s := ⟨s.val,Int.ofNat_inj.mp s.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

private theorem sortedSet_val (n : ℕ) (I : Fin n ↪o Fin l) :
    (sortedSet l n I).val = Finset.univ.map I.toEmbedding := rfl

private theorem sortedSet_erase (n : ℕ) (I : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) :
    (sortedSet l n (j.succAboveOrderEmb.trans I)).val =
      (sortedSet l (n+1) I).val.erase (I j) := by
  rw [sortedSet_val,sortedSet_val]
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and,Finset.mem_erase]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun h => Fin.succAbove_ne _ _ (I.injective h),j.succAbove i,rfl⟩
  rintro ⟨h,i,rfl⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun h' => h (congrArg I h'))
  exact ⟨k,rfl⟩

private theorem rank_val (n : ℕ) (I : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) :
    ((sortedSet l (n+1) I).val.filter (· < I j)).card = j.val := by
  rw [sortedSet_val, Finset.filter_map, Finset.card_map]
  have h : (fun i => I.toEmbedding i < I j) = (fun i => i.val < j.val) :=
    funext fun _ => propext I.lt_iff_lt
  simp only [Function.comp_def]
  simp only [h, Fin.card_filter_val_lt, min_eq_right j.isLt.le]

private def reindex (n : ℕ) (B : Type) [CommRing B] [Algebra V B] :
    ((Fin n ↪o Fin l) → B) ≃ₗ[V] (Deg[(n : ℤ)] → B) :=
  LinearEquiv.funCongrLeft V B (sortedSet l n).symm

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. Continuous forms in the
coordinate basis. A differential is the alternating sum of the partial
derivatives of the coefficients. -/
private theorem continuousFormRows [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0) :
    ∃ e : ∀ n : ℕ, AdicCompletion (Ideal.span {t}) Forms[n] ≃ₗ[V] (Deg[(n : ℤ)] → B),
    ∀ n (a : AdicCompletion (Ideal.span {t}) Forms[n]) (E : Deg[((n+1 : ℕ) : ℤ)]),
      e (n+1) (AdicCompletion.map _ (deRhamDifferential (A := V) n) a) E =
        ∑ i ∈ E.val, (-1 : ℤ) ^ (E.val.filter (· < i)).card • δ i
          (if h : ((E.val.erase i).card : ℤ) = n then e n a ⟨E.val.erase i,h⟩ else 0) := by
  let e n := (completeRows t y δ he hδ n).trans (reindex (V := V) (l := l) n B)
  have ha (n : ℕ) (a : AdicCompletion (Ideal.span {t}) Forms[n]) (I : Fin n ↪o Fin l) :
      e n a (sortedSet l n I) = completeRows t y δ he hδ n a I :=
    congrArg (completeRows t y δ he hδ n a) ((sortedSet l n).symm_apply_apply I)
  refine ⟨e,fun n a E => ?_⟩
  obtain ⟨I,rfl⟩ := (sortedSet l (n+1)).surjective E
  rw [ha,completeRows_d,sortedSet_val,Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sortedSet_val,show I.toEmbedding j = I j from rfl,rank_val,← sortedSet_erase,
    dite_eq_left (sortedSet l n _).property,ha]

private def applyUnits (U : Fin l → B ≃ₗ[V] B) : List (Fin l) → (B ≃ₗ[V] B)
  | [] => LinearEquiv.refl _ _
  | i :: s => (applyUnits U s).trans (U i)

private theorem applyUnits_fold (U : Fin l → B ≃ₗ[V] B) (s : List (Fin l)) (a : B) :
    applyUnits U s a = s.foldr (fun i b => U i b) a := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [applyUnits,LinearEquiv.trans_apply,ih,List.foldr_cons]

private theorem applyUnits_erase (U : Fin l → B ≃ₗ[V] B)
    (Z : Fin l → Module.End V B) (c : V)
    (hZ : ∀ i a, Z i a = c • U i (δ i a))
    (hU : ∀ i j a, U i (U j a) = U j (U i a))
    (hc : ∀ i j, i ≠ j → ∀ a, U i (Z j a) = Z j (U i a))
    (E : Finset (Fin l)) (i : Fin l) (hi : i ∈ E) (a : B) :
    applyUnits U E.toList (c • δ i a) = Z i (applyUnits U (E.erase i).toList a) := by
  let F (j : Fin l) (x : B) := U j x
  have : LeftCommutative F := ⟨hU⟩
  have hp : E.toList.Perm (i :: (E.erase i).toList) := by
    nth_rw 1 [← Finset.insert_erase hi]
    exact Finset.toList_insert (Finset.notMem_erase _ _)
  have h (s : List (Fin l)) (hs : i ∉ s) : s.foldr F (Z i a) = Z i (s.foldr F a) := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      rw [List.mem_cons,not_or] at hs
      rw [List.foldr_cons,List.foldr_cons,ih hs.2]
      exact hc _ _ (Ne.symm hs.1) _
  rw [applyUnits_fold,applyUnits_fold,hp.foldr_eq (f := F),List.foldr_cons_eq_foldr_apply,
    show F i (c • δ i a) = Z i a from (map_smul _ _ _).trans (hZ i a).symm]
  exact h _ (by rw [Finset.mem_toList];exact Finset.notMem_erase _ _)

private def basisChange (U : Fin l → B ≃ₗ[V] B) (n : ℤ) : (Deg[n] → B) ≃ₗ[V] (Deg[n] → B) where
  toFun x E := applyUnits U E.val.toList (x E)
  invFun x E := (applyUnits U E.val.toList).symm (x E)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

private theorem scaledRows [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0)
    (U : Fin l → B ≃ₗ[V] B) (Z : Fin l → Module.End V B) (c : V)
    (hZ : ∀ i a, Z i a = c • U i (δ i a))
    (hU : ∀ i j a, U i (U j a) = U j (U i a))
    (hc : ∀ i j, i ≠ j → ∀ a, U i (Z j a) = Z j (U i a)) :
    ∃ e : ∀ n : ℕ, AdicCompletion (Ideal.span {t}) Forms[n] ≃ₗ[V] (Deg[(n : ℤ)] → B),
    ∀ n (a : AdicCompletion (Ideal.span {t}) Forms[n]) (E : Deg[((n+1 : ℕ) : ℤ)]),
      e (n+1) (c • AdicCompletion.map _ (deRhamDifferential (A := V) n) a) E =
        ∑ i ∈ E.val, (-1 : ℤ) ^ (E.val.filter (· < i)).card • Z i
          (if h : ((E.val.erase i).card : ℤ) = n then e n a ⟨E.val.erase i,h⟩ else 0) := by
  obtain ⟨e,hd⟩ := continuousFormRows t y δ he hδ
  refine ⟨fun n => (e n).trans (basisChange U n), fun n a E => ?_⟩
  change applyUnits U E.val.toList (e (n+1) _ E) = _
  rw [map_smul,Pi.smul_apply,hd,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcard : ((E.val.erase i).card : ℤ) = n := by
    have := E.property
    have := Finset.card_erase_add_one hi
    omega
  rw [dite_eq_left hcard,dite_eq_left hcard,smul_comm c, map_zsmul,
    applyUnits_erase δ U Z c hZ hU hc _ _ hi]
  rfl

open CategoryTheory

local notation "LV" => (ULift V : Type 1)
local notation "LB" => (ULift B : Type 1)
local notation "CC" => CochainComplex (ModuleCat LV : Type 2) ℤ

private def liftRows {M : Type} [AddCommGroup M] [Module V M] {ι : Type}
    (e : M ≃ₗ[V] (ι → B)) : (ULift M : Type 1) ≃ₗ[LV] (ι → LB) where
  toFun a i := ULift.up (e a.down i)
  invFun f := ULift.up (e.symm fun i => (f i).down)
  left_inv _ := congrArg ULift.up (e.symm_apply_apply _)
  right_inv _ := funext fun i => congrArg ULift.up (congrFun (e.apply_symm_apply _) i)
  map_add' a b := funext fun i => congrArg ULift.up (congrFun (map_add e a.down b.down) i)
  map_smul' c a := funext fun i => congrArg ULift.up (congrFun (map_smul e c.down a.down) i)

private def allDegrees (K : CC) (hz : ∀ n : ℤ, n < 0 → Subsingleton (K.X n))
    (e : ∀ n : ℕ, K.X n ≃ₗ[LV] (Deg[(n : ℤ)] → LB)) :
    ∀ n : ℤ, K.X n ≃ₗ[LV] (Deg[n] → LB)
  | .ofNat n => e n
  | .negSucc n => by
    have : IsEmpty (Deg[Int.negSucc n]) := ⟨fun s => by have := s.property; omega⟩
    have := hz (Int.negSucc n) (by omega)
    exact LinearEquiv.ofSubsingleton _ _

/-- A complex in lifted module categories with the indicated natural-degree
terms and scaled de Rham differential acquires finite exterior coordinates
by applying the commuting Taylor units on the exterior indices. -/
theorem liftedFormRows [IsAdicComplete (Ideal.span {t}) B] (he : UnramifiedAt t y)
    (hδ : ∀ i j, δ i (y j) = if i = j then 1 else 0)
    (U : Fin l → B ≃ₗ[V] B) (Z : Fin l → Module.End V B) (c : V)
    (hZ : ∀ i a, Z i a = c • U i (δ i a))
    (hU : ∀ i j a, U i (U j a) = U j (U i a))
    (hc : ∀ i j, i ≠ j → ∀ a, U i (Z j a) = Z j (U i a))
    (K : CC) (hz : ∀ n : ℤ, n < 0 → Subsingleton (K.X n))
    (g : ∀ n : ℕ, K.X n ≃ₗ[LV] (ULift (AdicCompletion (Ideal.span {t}) Forms[n]) : Type 1))
    (hg : ∀ (n : ℕ) (x : K.X n), g (n+1) (K.d n ((n+1 : ℕ) : ℤ) x) =
      ULift.up (c • AdicCompletion.map _ (deRhamDifferential (A := V) n) (g n x).down)) :
    Nonempty (ExteriorCoordinates (fun i => endUp (Z i)) K) := by
  obtain ⟨e,hd⟩ := scaledRows t y δ he hδ U Z c hZ hU hc
  let F := allDegrees K hz (fun n => (g n).trans (liftRows (e n)))
  have hf (n : ℕ) (a : K.X n) (E : Deg[(n : ℤ)]) :
      F n a E = ULift.up (e n (g n a).down E) := rfl
  refine ⟨⟨F,fun n x E => ?_⟩⟩
  cases n with
  | negSucc n =>
    have := hz (Int.negSucc n) (by omega)
    rw [Subsingleton.elim x 0,map_zero,map_zero,Pi.zero_apply,Finset.sum_eq_zero]
    intro i _
    split_ifs <;> simp only [map_zero,Pi.zero_apply,smul_zero]
  | ofNat n =>
    change F ((n+1 : ℕ) : ℤ) (K.d n ((n+1 : ℕ) : ℤ) x) E = _
    rw [hf,hg,ULift.down_up,hd]
    let up : B →+ LB := { toFun := ULift.up, map_add' := fun _ _ => rfl, map_zero' := rfl }
    rw [show (ULift.up : B → LB) = up from rfl, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcard : ((E.val.erase i).card : ℤ) = n := by
      have h₁ : (E.val.card : ℤ) = (n : ℤ)+1 := E.property
      have h₂ := Finset.card_erase_add_one hi
      omega
    rw [map_zsmul,dite_eq_left hcard,dite_eq_left (show ((E.val.erase i).card : ℤ) = Int.ofNat n from hcard)]
    rfl

end Differentials

end Masullo.ADIII.IntegralTate
