module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Middle
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Parity

/-!
# Homogeneous spanning families and signs in chain complexes

The spanning arguments specialize the cochain calculations in
`SimplicialReplacementOperad_Generators` to the homological grading.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.ShuffleCut.ChainTensor
open CategoryTheory MonoidalCategory HomologicalComplex BarrattEccles SimplicialShuffle
open Homogeneous
open scoped TensorProduct

variable {R : Type} [CommRing R] {D E : Type} {r : ℕ}
  {W X Y Z : ChainComplex (ModuleCat.{0} R) ℕ}
local notation "Ch" => ChainComplex (ModuleCat R : Type 1) ℕ
local notation "F" => ZMod 2

@[expose] def oneH (S : Type) [CommRing S] :
    Homogeneous (𝟙_ (ChainComplex (ModuleCat S) ℕ)) := ⟨0, (1 : S)⟩

lemma map_left (x : Homogeneous X) : map (λ_ X).hom (pair (oneH R) x) = x := by
  rw [pair_eq (oneH R) x (Nat.zero_add x.deg)]
  exact congrArg (Homogeneous.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_leftUnitor_hom_f X x.deg))
      ((1 : R) ⊗ₜ[R] x.val)).trans (one_smul R x.val))

lemma map_right (x : Homogeneous X) : map (ρ_ X).hom (pair x (oneH R)) = x := by
  exact congrArg (Homogeneous.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f X x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

/-- Homogeneous generators detect equality of graded maps in all degrees. -/
@[expose] def Generates (x : D → Homogeneous (R := R) X) : Prop :=
  ∀ (M : ℕ → ModuleCat.{0} R) (f g : ∀ n, X.X n ⟶ M n),
    (∀ i, f (x i).deg (x i).val = g (x i).deg (x i).val) → ∀ n, f n = g n

theorem Generates.ext {x : D → Homogeneous (R := R) X} (h : Generates x) {f g : X ⟶ Y}
    (e : ∀ i, map f (x i) = map g (x i)) : f = g := by
  ext n : 1
  exact h Y.X f.f g.f (fun i ↦ eq_of_heq (Homogeneous.mk.inj (e i)).2) n

theorem Generates.unit (R : Type) [CommRing R] : Generates (fun _ : Unit ↦ oneH R) := by
  intro M f g h n
  by_cases hn : n = 0
  · subst n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let a : R := x
    have he : a • (oneH R).val = x := mul_one a
    change f 0 x = g 0 x
    erw [← he, map_smul, map_smul]
    exact congrArg (a • ·) (h ())
  · exact (isZero_single_obj_X (ComplexShape.down ℕ) 0 (𝟙_ (ModuleCat.{0} R)) n hn).eq_of_src _ _

theorem Generates.pair {x : D → Homogeneous (R := R) X} {y : E → Homogeneous (R := R) Y}
    (hx : Generates x) (hy : Generates y) :
    Generates (fun i : D × E ↦ (x i.1).pair (y i.2)) := by
  intro M f g h n
  let u := fun (a : Homogeneous X) (q : ℕ) ↦
    ModuleCat.ofHom (TensorProduct.mk R (X.X a.deg) (Y.X q) a.val) ≫
      ιTensorObj X Y a.deg q _ rfl
  have he (i : D) (b : Homogeneous Y) :
      f ((x i).deg + b.deg) ((x i).pair b).val =
        g ((x i).deg + b.deg) ((x i).pair b).val := by
    have hh := hy (fun q ↦ M ((x i).deg + q)) (fun q ↦ u (x i) q ≫ f _)
      (fun q ↦ u (x i) q ≫ g _) (fun j ↦ h (i,j))
    exact ConcreteCategory.congr_hom (hh b.deg) b.val
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  let v := fun (p : ℕ) ↦ ModuleCat.ofHom ((TensorProduct.mk R (X.X p) (Y.X q)).flip b) ≫
    ιTensorObj X Y p q _ rfl
  have hv := hx (fun p ↦ M (p+q)) (fun p ↦ v p ≫ f _) (fun p ↦ v p ≫ g _)
    (fun i ↦ he i ⟨q,b⟩)
  exact ConcreteCategory.congr_hom (hv p) a

theorem Generates.all (X : Ch) : Generates (X := X) id := by
  intro M f g h n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun a => h ⟨n,a⟩

variable {U V : Fin r → ChainComplex (ModuleCat.{0} R) ℕ}

theorem Generates.many {D : Fin r → Type} {x : ∀ i, D i → Homogeneous (U i)}
    (hx : ∀ i, Generates (x i)) :
    Generates (X := BarrattEccles.many U) (fun y : ∀ i, D i => pack (fun i => x i (y i))) := by
  induction r with
  | zero =>
    intro M f g h
    exact Generates.unit R M f g (fun _ => h (fun i => Fin.elim0 i))
  | succ r ih =>
    intro M f g h
    refine ((hx 0).pair (ih (U := fun i => U i.succ) (x := fun i => x i.succ)
      (fun i => hx i.succ))) M f g ?_
    rintro ⟨a,b⟩
    exact h (Fin.cons a b)

theorem pack_map (f : ∀ i, U i ⟶ V i) (x : ∀ i, Homogeneous (U i)) :
    map (manyMap f) (pack x) = pack (fun i => map (f i) (x i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change map (f 0 ⊗ₘ manyMap (fun i => f i.succ)) (pair (x 0) (pack (fun i => x i.succ))) =
      pair (map (f 0) (x 0)) (pack (fun i => map (f i.succ) (x i.succ)))
    rw [map_tensor, ih]

/-- Homological degree modulo two. -/
@[expose] def wt (x : Homogeneous X) : F := x.deg

/-- Koszul multiplication indexed by a parity class. -/
@[expose] def pm (e : F) (x : Homogeneous X) : Homogeneous X := signed e.val x

theorem pm_nat (n : ℕ) (x : Homogeneous X) : signed n x = pm n x := by
  simp only [pm, signed, ZMod.val_natCast]
  rw [neg_one_pow_eq_pow_mod_two n]

theorem pm_add (a b : F) (x : Homogeneous X) : pm a (pm b x) = pm (a+b) x := by
  change signed a.val (signed b.val x) = _
  rw [ ← signed_add, pm_nat, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem pm_zero (x : Homogeneous X) : pm 0 x = x :=
  (congrArg (fun e => signed e x) ZMod.val_zero).trans (signed_zero x)

theorem pm_map (f : X ⟶ Y) (a : F) (x : Homogeneous X) : map f (pm a x) = pm a (map f x) :=
  map_signed _ _ _

theorem pm_pair (a : F) (x : Homogeneous X) (y : Homogeneous Y) :
    pair (pm a x) y = pm a (pair x y) := pair_l _ _ _

theorem pair_pm (a : F) (x : Homogeneous X) (y : Homogeneous Y) :
    pair x (pm a y) = pm a (pair x y) := pair_r _ _ _

theorem pack_pm (a : Fin r → F) (x : ∀ i, Homogeneous (U i)) :
    pack (fun i => pm (a i) (x i)) = pm (∑ i, a i) (pack x) := by
  induction r with
  | zero => rw [Fin.sum_univ_zero, pm_zero]; rfl
  | succ r ih =>
    change pair (pm (a 0) (x 0)) (pack (fun i => pm (a i.succ) (x i.succ))) = _
    rw [ih, pm_pair, pair_pm, pm_add, Fin.sum_univ_succ]
    rfl

theorem wt_pack (x : ∀ i, Homogeneous (U i)) : wt (pack x) = ∑ i, wt (x i) := by
  induction r with
  | zero => rw [Fin.sum_univ_zero]; exact Nat.cast_zero
  | succ r ih =>
    change wt (pair (x 0) (pack (fun i => x i.succ))) = _
    rw [Fin.sum_univ_succ, ← ih (fun i => x i.succ)]
    exact Nat.cast_add _ _

theorem wt_pair (x : Homogeneous X) (y : Homogeneous Y) :
    wt (pair x y) = wt x + wt y := Nat.cast_add _ _

theorem wt_map (f : X ⟶ Y) (x : Homogeneous X) : wt (map f x) = wt x := rfl

theorem middle_pair (w : Homogeneous W) (x : Homogeneous X)
    (y : Homogeneous Y) (z : Homogeneous Z) :
    map (tensorμ W X Y Z) (pair (pair w x) (pair y z)) =
      pm (wt x * wt y) (pair (pair w y) (pair x z)) := by
  rw [interchange, pm_nat, Nat.cast_mul]
  rfl

end Masullo.Complete.EInfinity.ShuffleCut.ChainTensor
