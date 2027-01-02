module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Adams
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Precision
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.QuotSMulTop

/-!
# Reduction of the completed envelopes of presentations

Paper: Complete Lemma II.3.7.1.1, pp. 201–202. For every presentation `(R, V)` of a smooth
`A₀`-algebra and every degree `a`, a factorial quotient `B^a_{V,r}` and the joint completion
`LΛ_(p,I) F^a_V` have a common quotient `F^a_V/(p, I)^m`. The two reductions are natural for all maps
of presentations. The proofs are those of the restriction, projection and factorial files of
`PrimewiseComparisonStructure`, for presentations in place of the charts of a fixed scheme.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted

universe u v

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

section Presentations

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "ℭ" => Presentation (A ⧸ G.I)
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Presentation.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "K(" i ")" => Presentation.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k K(i))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "W(" i ")" => AdicCompletion H(i) F(i)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Presentation.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "Â" => AdicCompletion G.I A
local notation "n(" m ")" => PNat.natPred (chartOrder p m)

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

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The modules over `B` underlying the completed
Adams envelopes, in the next universe. -/
@[expose] def envelopeModules (E : AdamsPresentations N k p J) : L ⥤ ModuleCat.{u + 1} B :=
  E.D ⋙ modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B

variable (E : AdamsPresentations N k p J)

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The factorial order `chartOrder p m` lies below the
`m`-th power of the joint ideal, for every presentation and every degree. -/
theorem presentation_bound (i : L) (m : ℕ) :
    N.factorialLevel k (i.1.ideal_le_kernel i.2.len) (chartOrder p m) ≤ H(i) ^ m :=
  pcs_bound N k p (i.1.ideal_le_kernel i.2.len) m

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The reduction `LΛ_(p,I) F^a_V → F^a_V/(p, I)^m` of the
completed envelope, over the original base. -/
@[expose] def envelopeReduce (E : AdamsPresentations N k p J) (i : L) (m : ℕ) :
    (ModuleCat.restrictScalars.{u+1} (algebraMap A Â)).obj
      ((ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)).obj
        ((envelopeModules N k p J E).obj i)) ⟶
      (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)) :=
  let t := (AdicCompletion.evalₐ H(i) m).toRingHom.comp (E.ring i).symm.toRingHom
  have ht (a : A) : t (algebraMap B (E.D.obj i)
      (toCompletedBase J.prism p (algebraMap A Â a))) = algebraMap A (F(i) ⧸ H(i)^m) a := by
    rw [← E.base i a, E.poly_eq]
    exact (congrArg (AdicCompletion.evalₐ H(i) m)
      ((E.ring i).symm_apply_apply _)).trans (AdicCompletion.evalₐ_of H(i) m _)
  have hs (a : A) (x : E.D.obj i) :
      t (toCompletedBase J.prism p (algebraMap A Â a) • x) = a • t x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ht]
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{u+1} (algebraMap A Â)).obj
      ((ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)).obj
        ((envelopeModules N k p J E).obj i)))
    (Y := (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)))
    { toFun := fun x => ULift.up (t x.down)
      map_add' := fun x y => congrArg ULift.up (map_add t x.down y.down)
      map_smul' := fun a x => congrArg ULift.up (hs a x.down) }

/-- Characterizing lemma for `envelopeReduce`. -/
theorem envelopeReduce_apply (E : AdamsPresentations N k p J) (i : L) (m : ℕ) (x : E.D.obj i) :
    (envelopeReduce N k p J E i m).hom (ULift.up x) =
      ULift.up (AdicCompletion.evalₐ H(i) m ((E.ring i).symm x)) := rfl

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The reduction `B^a_{V,r} → F^a_V/(p, I)^m` of the
factorial quotient of order `r = chartOrder p m`. -/
@[expose] def levelReduce (i : L) (m : ℕ) :
    (ModuleCat.uliftFunctor.{u+1,u} A).obj ((ChartSite.levelModules (Presentation.levels N k)).obj
      (i, OrderDual.toDual (chartOrder p m))) ⟶
      (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)) :=
  (ModuleCat.uliftFunctor.{u+1,u} A).map (ModuleCat.ofHom
    (X := (ChartSite.levelModules (Presentation.levels N k)).obj
      (i, OrderDual.toDual (chartOrder p m)))
    (Y := ModuleCat.of A (F(i) ⧸ H(i)^m))
    (Ideal.Quotient.factorₐ A (presentation_bound N k p i m)).toLinearMap)

/-- Characterizing lemma for `levelReduce`. -/
theorem levelReduce_apply (i : L) (m : ℕ) (x : i.1.Level N k i.2.len (chartOrder p m)) :
    (levelReduce N k p i m).hom (ULift.up x) =
      ULift.up (Ideal.Quotient.factor (presentation_bound N k p i m) x) := rfl

private theorem pcs_marked_quotient (E : AdamsPresentations N k p J)
    {i j : L} (g : i ⟶ j) (m : ℕ) :
    let a := N.adamsMap k (Presentation.substitute g.1 g.2)
      (Presentation.kernel_substitute g.1 g.2)
    ∃ e : (F(i) ⧸ H(i) ^ m) →ₐ[A] F(j) ⧸ H(j) ^ m,
      (∀ x : F(i), e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) ∧
      ∀ x : (E.D.obj i), e (AdicCompletion.evalₐ H(i) m ((E.ring i).symm x)) =
        AdicCompletion.evalₐ H(j) m ((E.ring j).symm ((E.D.map g).hom x)) := by
  intro a
  obtain ⟨t, ht, h⟩ := pcs_quotient_map (Ideal.span {(p.val : A)} ⊔ G.I) a
  let r := (E.ring j).symm.toRingHom.comp
    ((E.D.map g).hom.toRingHom.comp (E.ring i).toRingHom)
  have he : r = t := by
    apply presentationAdams_hom_ext N k p J K(i) j (RingHom.id A) (by rw [Ideal.map_id])
    · exact fun x => (ht (algebraMap A F(i) x)).trans (congrArg (algebraMap F(j) W(j)) (a.commutes x))
    intro x
    have ha : a (algebraMap P(i) F(i) x) = algebraMap P(j) F(j)
        (MvPolynomial.rename (Presentation.substitute g.1 g.2) x) :=
      Subtype.ext (N.renameLocalization_algebraMap _ x)
    exact (congrArg (E.ring j).symm ((congrArg (E.D.map g).hom
      (E.poly_eq i x).symm).trans ((E.substitution g x).trans (E.poly_eq j _)))).trans
      (((E.ring j).symm_apply_apply _).trans
        ((congrArg (algebraMap F(j) W(j)) ha.symm).trans (ht _).symm))
  obtain ⟨e, he₁, he₂⟩ := h m
  refine ⟨e, he₁, fun x => (he₂ _).trans (congrArg (AdicCompletion.evalₐ H(j) m) ?_)⟩
  exact (RingHom.congr_fun he.symm _).trans (congrArg
    (fun w => (E.ring j).symm ((E.D.map g).hom w))
    ((E.ring i).apply_symm_apply x))

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The two reductions to the common quotient
`F^a_V/(p, I)^m` are natural for every map of presentations and every simplicial operator. -/
theorem reduce_naturality (E : AdamsPresentations N k p J) {i j : L} (g : i ⟶ j) (m : ℕ) :
    ∃ v : (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)) ⟶
        (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(j) ⧸ H(j) ^ m)),
      (ModuleCat.restrictScalars.{u+1} (algebraMap A Â)).map
          ((ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)).map
            ((envelopeModules N k p J E).map g)) ≫ envelopeReduce N k p J E j m =
        envelopeReduce N k p J E i m ≫ v ∧
      (ModuleCat.uliftFunctor.{u+1,u} A).map ((ChartSite.levelModules (Presentation.levels N k)).map
          (g, 𝟙 (OrderDual.toDual (chartOrder p m)))) ≫ levelReduce N k p j m =
        levelReduce N k p i m ≫ v := by
  obtain ⟨e, he, he'⟩ := pcs_marked_quotient N k p J E g m
  refine ⟨(ModuleCat.uliftFunctor.{u+1,u} A).map (ModuleCat.ofHom
    (X := ModuleCat.of A (F(i) ⧸ H(i) ^ m)) (Y := ModuleCat.of A (F(j) ⧸ H(j) ^ m)) e.toLinearMap),
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · exact congrArg ULift.up (he' x.down).symm
  · obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg ULift.up (he x).symm

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The finite comparison of the factorial tower of a
presentation with its joint completion. -/
theorem presentationFactorial_nonempty (i : L) :
    Nonempty (FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) := by
  let U := toOrders i.1 i.2.len
  have hl (r : ℕ+) : (U.system N k).level r.natPred = G₀(i,r) := by
    rw [U.system_level, PNat.natPred_add_one]
    exact U.weighted_eq_factorialLevel N k r
  have hb (m : ℕ) : (U.system N k).level n(m) ≤ H(i) ^ m :=
    (hl (chartOrder p m)).le.trans (presentation_bound N k p i m)
  obtain ⟨t, ht, he⟩ := factorial_joint_precision U N k p hb
  exact ⟨⟨U.system N k, hl, hb, t, ht, fun m => (he m).2, fun m => (he m).1⟩⟩

/-- The comparison `T.t` sends the extended joint ideal `(p, I)` of the factorial limit into
the extended joint ideal of the joint completion. -/
theorem presentation_le_comap (i : ℭ × SimplexCategory)
    (T : FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) :
    (H(i)).map T.S.of ≤
      ((H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i)))).comap T.t := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_comap, T.of]
  exact Ideal.mem_map_of_mem _ hx

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The map from the factorial limit to the
joint `(p, I)`-completion induces a bijection modulo the extended joint ideal `(p, I)`. -/
theorem presentation_residue_bijective (i : ℭ × SimplexCategory)
    (T : FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) :
    Function.Bijective (Ideal.quotientMap (I := (H(i)).map T.S.of)
      ((H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i)))) T.t
      (presentation_le_comap N k p i T)) := by
  have := N.noetherian
  have hfg : (H(i)).FG := Ideal.FG.map (Ideal.fg_of_isNoetherianRing _) _
  refine ⟨Ideal.quotientMap_injective' ?_, fun y => ?_⟩
  · have hker : RingHom.ker (AdicCompletion.evalₐ H(i) 1).toRingHom =
        (H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i))) :=
      (AdicCompletion.ker_evalₐ_eq_map_powTC hfg 1).trans (congrArg (Ideal.map _) (pow_one H(i)))
    rw [← hker, RingHom.comap_ker, T.kernel, pow_one]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 x
    rw [pow_one] at ha
    refine ⟨Ideal.Quotient.mk _ (T.S.of a), ?_⟩
    rw [Ideal.quotientMap_mk, T.of]
    exact (Ideal.Quotient.eq.mpr ha).symm


end Presentations

end Masullo.ADIV.CompletedEtaleComparison
