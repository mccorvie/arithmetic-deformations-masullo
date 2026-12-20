module

public import Masullo.PartII.Chapter2.Globalisation.Restriction
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction

/-! # The reduced cosimplicial diagram on affine étale presentations

The tower indexed by positive precisions is the system of Chapter 1
shifted by one. Its isomorphism is characterized on every projection,
so it intertwines simultaneous chart substitutions and simplex maps.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ADIV ADIV.AllOrders
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : Normalized G) (k : Choice)

local notation "Pairs" => Chart f × SimplexCategory
local notation "R₀" => A ⧸ G.I

/-- The polynomial presentation with one copy of the generators per vertex. -/
@[expose] public def chartPresentation (C : Chart f) (n : ℕ) :
    ADIV.AllOrders.Presentation G (etaleAlgebra f C.U) (C.Variables n) := by
  let _ := (chartScalars f C.U).toAlgebra
  exact
    { finite := inferInstanceAs (Finite (Fin (n + 1) × C.V))
      gen := fun i => i.2.val
      adjoin := by
        refine (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I)
          (fun i : C.Variables n => (i.2.val : etaleAlgebra f C.U))).trans
            ((AlgHom.range_eq_top _).mpr ?_)
        intro y
        obtain ⟨x, hx⟩ := C.generates y
        refine ⟨MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables n)) x, ?_⟩
        exact (MvPolynomial.eval₂Hom_rename (chartScalars f C.U)
          (fun v : C.V => (0, v)) (fun i => i.2.val) x).trans hx
      smooth := etaleAlgebra_smooth f C.U }

/-- Simultaneous change of generators and vertices. -/
@[expose] public def chartSubst {C D : Chart f} {a b : SimplexCategory}
    (g : C ⟶ D) (θ : a ⟶ b) :
    Substitution (chartPresentation f C a.len) (chartPresentation f D b.len) :=
  Substitution.rename (etaleAlgebraMap f g.base).hom (Chart.substitute g θ) (fun _ => rfl)

/-- Reducing the substitution simply renames the variables. -/
public theorem chartSubst_reduced {C D : Chart f} {a b : SimplexCategory}
    (g : C ⟶ D) (θ : a ⟶ b) :
    (chartSubst f g θ).reducedHom =
      (MvPolynomial.rename (R := R₀) (Chart.substitute g θ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    exact ((chartSubst f g θ).reducedHom_C x).trans (MvPolynomial.rename_C _ x).symm
  · intro i
    let s := chartSubst f g θ
    have h := s.reducedHom_map (MvPolynomial.X i)
    rw [MvPolynomial.map_X, show s.hom (MvPolynomial.X i) =
      MvPolynomial.X (Chart.substitute g θ i) from MvPolynomial.rename_X _ _, MvPolynomial.map_X] at h
    exact h.trans (MvPolynomial.rename_X _ i).symm

/-- Factorial completion of the PD envelope over the quotient base. -/
@[expose] public def completedPD (C : Chart f) (n : ℕ) : CommAlgCat.{u} R₀ :=
  let P := chartPresentation f C n
  letI := P.pdLimitAlgebra
  CommAlgCat.of R₀ P.pdLevels.limit

/-- The base-linear map of completed envelopes induced by substitution. -/
@[expose] public def pdSubstitution {i j : Pairs} (g : i ⟶ j) :
    ModuleCat.of R₀ (completedPD f i.1 i.2.len) ⟶ ModuleCat.of R₀ (completedPD f j.1 j.2.len) :=
  letI := (chartPresentation f i.1 i.2.len).pdLimitAlgebra
  letI := (chartPresentation f j.1 j.2.len).pdLimitAlgebra
  ModuleCat.ofHom (chartSubst f g.1 g.2).pdLimitMap.toLinearMap

section
private def chartCone {B : Type u} [CommRing B] [Algebra A B]
    (S : Masullo.System B) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (B ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : B), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    Cone D := by
  let _ := FactorialLimit.limitAlgebra S A
  let M := ModuleCat.of A S.limit
  let p (n : ℕ) : M ⟶ D.obj (OrderDual.toDual n.succPNat) :=
    ModuleCat.ofHom ((e n).toLinearMap.comp
      ({ toFun := fun x : S.limit => x.val n
         map_add' := fun _ _ => rfl
         map_smul' := by
           intro a x
           rw [Algebra.smul_def, Algebra.smul_def]
           rfl } : S.limit →ₗ[A] B ⧸ S.level n))
  let π (r : ℕ+ᵒᵈ) : M ⟶ D.obj r := by
    rcases r with ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact p n
  exact ⟨M, {
    app := π
    naturality := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g <;> try exact False.elim (Nat.lt_irrefl _ (by assumption))
      erw [Category.id_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : S.limit) => ?_)
      change e n (x.val n) = D.map g (e m (x.val m))
      have h : n ≤ m := Nat.le_of_succ_le_succ (leOfHom g)
      rw [← S.compat x h]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val m)
      rw [← hy, Ideal.Quotient.factor_mk]
      exact (he m n g y).symm }⟩

private theorem chartLimit {B : Type u} [CommRing B] [Algebra A B]
    (S : Masullo.System B) (D : ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
    (e : ∀ n : ℕ, (B ⧸ S.level n) ≃ₗ[A] D.obj (OrderDual.toDual n.succPNat))
    (he : ∀ (m n : ℕ) (g : OrderDual.toDual m.succPNat ⟶ OrderDual.toDual n.succPNat)
      (x : B), D.map g (e m (Ideal.Quotient.mk _ x)) = e n (Ideal.Quotient.mk _ x)) :
    letI := FactorialLimit.limitAlgebra S A
    ∃ b : ModuleCat.of A S.limit ≅ limit D, ∀ n (x : S.limit),
      limit.π D (OrderDual.toDual n.succPNat) (b.hom x) = e n (x.val n) := by
  let _ := FactorialLimit.limitAlgebra S A
  let c := chartCone S D e he
  have hl : Nonempty (IsLimit ((forget (ModuleCat.{u} A)).mapCone c)) := by
    apply (Types.isLimit_iff _).mpr
    intro y hy
    let z (n : ℕ) := (e n).symm (y (OrderDual.toDual n.succPNat))
    have hz (n : ℕ) : e n (z n) = y (OrderDual.toDual n.succPNat) :=
      (e n).apply_symm_apply _
    have h (n : ℕ) : S.step n (z (n + 1)) = z n := by
      let g : OrderDual.toDual (n+1).succPNat ⟶ OrderDual.toDual n.succPNat :=
        homOfLE (show OrderDual.toDual (n+1).succPNat ≤ OrderDual.toDual n.succPNat from Nat.le_succ (n+1))
      apply (e n).injective
      rw [hz, ← hy g, ← hz (n+1)]
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z (n+1))
      rw [← hx]
      exact (he _ _ g x).symm
    let x : S.limit := ⟨z, TauCeti.mem_ringTowerLimit.mpr h⟩
    refine ⟨x, ?_, ?_⟩
    · rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact hz n
    · intro x' hx'
      exact Subtype.ext (funext fun n => (e n).injective
        ((hx' (OrderDual.toDual n.succPNat)).trans (hz n).symm))
  let l := isLimitOfReflects (forget (ModuleCat.{u} A)) hl.some
  exact ⟨l.conePointUniqueUpToIso (limit.isLimit D), fun n x => ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp l (limit.isLimit D) (OrderDual.toDual n.succPNat)) x⟩

private def levels := Functor.curry.obj (levelModules f N k)
local notation "P" i:arg => chartPresentation f (Prod.fst i) (SimplexCategory.len (Prod.snd i))

private def shiftQuot (i : Pairs) (n : ℕ) :=
  (Ideal.quotientEquivAlgOfEq A ((P i).weighted_eq_factorialLevel N k n.succPNat)).toLinearEquiv

private theorem chartLimit_iso (i : Pairs) :
    letI := FactorialLimit.limitAlgebra ((P i).system N k) A
    ∃ b : ModuleCat.of A ((P i).system N k).limit ≅ limit ((levels f N k).obj i),
      ∀ (n : ℕ) (x : ((P i).system N k).limit), limit.π ((levels f N k).obj i)
        (OrderDual.toDual n.succPNat) (b.hom x) =
        shiftQuot f N k i n (x.val n) := by
  apply chartLimit ((P i).system N k) ((levels f N k).obj i)
    (fun n => (Ideal.quotientEquivAlgOfEq A
      ((P i).weighted_eq_factorialLevel N k n.succPNat)).toLinearEquiv)
  intro m n g x
  have eq : N.adamsMap k (Chart.substitute (𝟙 i.1) (𝟙 i.2))
      (Chart.kernel_substitute (𝟙 i.1) (𝟙 i.2)) x = x := by
    apply Subtype.ext
    exact RingHom.congr_fun (Normalized.renameLocalization_id (N := N)
      (σ := i.1.Variables i.2.len)) x.val
  exact congrArg (Ideal.Quotient.mk _) eq

private theorem chartLimit_nat {i j : Pairs} (g : i ⟶ j) (x : ((P i).system N k).limit) :
    letI := FactorialLimit.limitAlgebra ((P i).system N k) A
    letI := FactorialLimit.limitAlgebra ((P j).system N k) A
    lim.map ((levels f N k).map g) ((chartLimit_iso f N k i).choose.hom x) =
      (chartLimit_iso f N k j).choose.hom ((chartSubst f g.1 g.2).completedMap N k x) := by
  apply Concrete.limit_ext ((levels f N k).obj j)
  rintro ⟨_ | n, hn⟩
  · exact False.elim (Nat.lt_irrefl _ hn)
  refine (ConcreteCategory.congr_hom (limMap_π ((levels f N k).map g)
    (OrderDual.toDual n.succPNat)) _).trans ?_
  erw [ModuleCat.comp_apply, (chartLimit_iso f N k i).choose_spec n,
    (chartLimit_iso f N k j).choose_spec n, Substitution.completedMap_val]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk]
  rfl

local notation "E" => ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
/-- The uncurried diagram whose currying gives `completedLevels`. -/
@[expose] public def completedDiagram : Pairs ⥤ ModuleCat.{u} A :=
  Functor.curry.obj (levelModules f N k) ⋙ lim

private def levelIso (hc : G.IsICrystalline) (i : Pairs) :
    (E).obj ((completedDiagram f N k).obj i) ≅ ModuleCat.of R₀ (completedPD f i.1 i.2.len) :=
  letI := FactorialLimit.limitAlgebra ((P i).system N k) A
  letI := (P i).pdLimitAlgebra
  (E).mapIso (chartLimit_iso f N k i).choose.symm ≪≫
    (((P i).exists_reduction N k).some.tensorComparison hc).toLinearEquiv.toModuleIso

private theorem levelIso_nat (hc : G.IsICrystalline) {i j : Pairs} (g : i ⟶ j) :
    (E).map ((completedDiagram f N k).map g) ≫ (levelIso f N k hc j).hom =
      (levelIso f N k hc i).hom ≫ pdSubstitution f g := by
  let := FactorialLimit.limitAlgebra ((P i).system N k) A
  let := FactorialLimit.limitAlgebra ((P j).system N k) A
  let := (P i).pdLimitAlgebra
  let := (P j).pdLimitAlgebra
  let b := (chartLimit_iso f N k i).choose
  let b' := (chartLimit_iso f N k j).choose
  let s := chartSubst f g.1 g.2
  let ρ := ((P i).exists_reduction N k).some
  let ρ' := ((P j).exists_reduction N k).some
  apply ModuleCat.ExtendScalars.hom_ext
  intro y
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective b.hom).mp inferInstance y
  change ρ'.tensorComparison hc (1 ⊗ₜ[A] b'.inv (lim.map ((levels f N k).map g) (b.hom x))) =
    s.pdLimitMap (ρ.tensorComparison hc (1 ⊗ₜ[A] b.inv (b.hom x)))
  rw [show lim.map ((levels f N k).map g) (b.hom x) = b'.hom (s.completedMap N k x) from
    chartLimit_nat f N k g x, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, b.hom_inv_id,
    b'.hom_inv_id]
  exact s.tensorComparison_natural N k ρ ρ' hc x

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. The completed PD diagrams,
including the arrows of the affine étale site and the simplex category. -/
@[expose] public def pdDiagram (hc : G.IsICrystalline) : Pairs ⥤ ModuleCat.{u} R₀ where
  obj i := ModuleCat.of _ (completedPD f i.1 i.2.len)
  map g := pdSubstitution f g
  map_id i := by
    apply (cancel_epi (levelIso f N k hc i).hom).mp
    rw [← levelIso_nat, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp {i j l} g h := by
    apply (cancel_epi (levelIso f N k hc i).hom).mp
    rw [← levelIso_nat, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, levelIso_nat,
      ← Category.assoc, levelIso_nat, Category.assoc]

/-- The naturality in Chapter 1 identifies the termwise reduction with the PD diagram. -/
public theorem pdDiagram_reduction (hc : G.IsICrystalline) :
    Nonempty (completedDiagram f N k ⋙ E ≅ pdDiagram f N k hc) :=
  ⟨NatIso.ofComponents (levelIso f N k hc) (fun g => levelIso_nat f N k hc g)⟩

end
end Masullo.PartII.Chapter2.Basis
