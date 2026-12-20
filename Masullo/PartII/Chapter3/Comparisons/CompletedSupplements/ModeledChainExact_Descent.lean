module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Residue
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicPreservesHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-! # Detecting descent on residue cohomology

Complete II.3.7.1.4, pp. 205–206. We model the scalar tests by taking mapping cones
of multiplication by a nonzero generator of `I` if present, then by `p`.
Exchanging the directions of a double mapping cone identifies this operation on a map
with the scalar test on its cone. This lets us check descent **after** reduction.

Sheafification is exact. If the cohomology presheaves of the reduced source are
already sheaves and are acyclic for the inclusion into presheaves, the reduced
target has the same cohomology presheaves. Its terms are finite sums of the
underlying presheaves of injectives.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.EtaleRestriction.Descent

open CategoryTheory CategoryTheory.Limits CochainComplex
open CategoryTheory.Preadditive
open CochainComplex.mappingCone
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u

section
variable {C : Type*} [Category* C] [Abelian C]
variable {K L M N : CochainComplex C ℤ} (f : K ⟶ L) (g : M ⟶ N)
  (a : K ⟶ M) (b : L ⟶ N) (h : f ≫ b = a ≫ g)

local notation "hor" => mappingCone.map f g a b h
local notation "ver" => mappingCone.map a b f g (Eq.symm h)

private def l (i : ℤ) : K.X (i+1) ⟶ (mappingCone f).X i :=
  (inl f).v (i+1) i (by omega)
private def r (i : ℤ) : L.X i ⟶ (mappingCone f).X i := (inr f).f i

private theorem extCone (i : ℤ) {Z : C} {u v : (mappingCone f).X i ⟶ Z}
    (hl : l f i ≫ u = l f i ≫ v) (hr : r f i ≫ u = r f i ≫ v) : u = v :=
  ext_from f (i+1) i rfl hl hr

private def pair (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    (mappingCone f).X i ⟶ Z :=
  (fst f).val.v i (i+1) rfl ≫ u + (snd f).v i i (add_zero _) ≫ v

@[reassoc] private theorem l_pair (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    l f i ≫ pair f i u v = u := by
  simp [l, pair]

@[reassoc] private theorem r_pair (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    r f i ≫ pair f i u v = v := by
  simp [r, pair]

@[reassoc] private theorem l_diff (i : ℤ) :
    l f i ≫ (mappingCone f).d i (i+1) =
      f.f (i+1) ≫ r f (i+1) - K.d (i+1) (i+1+1) ≫ l f (i+1) :=
  inl_v_d f (i+1) i (i+1+1) (by omega) (by omega)

@[reassoc] private theorem r_diff (i : ℤ) :
    r f i ≫ (mappingCone f).d i (i+1) = L.d i (i+1) ≫ r f (i+1) := inr_f_d f _ _

@[reassoc] private theorem l_map (i : ℤ) :
    l f i ≫ (hor).f i = a.f (i+1) ≫ l g i := by
  simp [l, mappingCone.map]

@[reassoc] private theorem r_map (i : ℤ) :
    r f i ≫ (hor).f i = b.f i ≫ r g i := by
  simp [r, mappingCone.map]

/-- Exchange the two cone directions. The doubly shifted summand changes sign. -/
private def swapX (i : ℤ) : (mappingCone hor).X i ⟶ (mappingCone ver).X i :=
  pair hor i
    (pair f (i+1) (-(l a (i+1) ≫ l ver i)) (l b i ≫ r ver i))
    (pair g i (r a (i+1) ≫ l ver i) (r b i ≫ r ver i))

private theorem swap_comm (i : ℤ) :
    swapX f g a b h i ≫ (mappingCone ver).d i (i+1) =
    (mappingCone hor).d i (i+1) ≫ swapX f g a b h (i+1) := by
  apply extCone
  · apply extCone
    all_goals
      simp only [swapX, l_pair_assoc, r_pair_assoc, l_pair, r_pair,
        l_diff_assoc, r_diff_assoc, l_diff, r_diff, l_map_assoc, r_map_assoc,
        sub_comp, comp_sub, neg_comp, comp_neg, Category.assoc]
    abel
  · apply extCone
    all_goals
      simp only [swapX, l_pair_assoc, r_pair_assoc, l_pair, r_pair,
        l_diff_assoc, r_diff_assoc, l_diff, r_diff, r_map_assoc,
        sub_comp, comp_sub, Category.assoc]

private theorem swap_square (i : ℤ) :
    swapX f g a b h i ≫ swapX a b f g h.symm i = 𝟙 _ := by
  apply extCone <;> apply extCone <;>
    simp only [swapX, l_pair_assoc, r_pair_assoc, l_pair, r_pair,
      Category.comp_id, neg_comp, Category.assoc, neg_neg]

private def swap : mappingCone hor ≅ mappingCone ver where
  hom := { f := swapX f g a b h
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm f g a b h i }
  inv := { f := swapX a b f g h.symm
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm a b f g h.symm i }
  hom_inv_id := HomologicalComplex.Hom.ext (funext fun i => swap_square f g a b h i)
  inv_hom_id := HomologicalComplex.Hom.ext (funext fun i => swap_square a b f g h.symm i)

end

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {A : Type u} [CommRing A] [Linear A C]
  {K L : CochainComplex C ℤ}

private def reduceMap (s : A) (g : K ⟶ L) :
    mappingCone (s • 𝟙 K) ⟶ mappingCone (s • 𝟙 L) :=
  mappingCone.map _ _ g g (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

private def scalarSwap (s : A) (g : K ⟶ L) :
    mappingCone (reduceMap s g) ≅ mappingCone (s • 𝟙 (mappingCone g)) := by
  let w : (s • 𝟙 K) ≫ g = g ≫ (s • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  refine swap _ _ _ _ w ≪≫ eqToIso (congrArg (fun t : mappingCone g ⟶ mappingCone g => mappingCone t) ?_)
  ext i : 1
  apply extCone
  · rw [l_map]
    change (s • 𝟙 _) ≫ _ = _ ≫ (s • 𝟙 _)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  · rw [r_map]
    change (s • 𝟙 _) ≫ _ = _ ≫ (s • 𝟙 _)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem cone_test (g : K ⟶ L) :
    QuasiIso g ↔ IsZero (DerivedCategory.Q.obj (mappingCone g)) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (DerivedCategory.mappingCone_triangle_distinguished g)).symm

private theorem reduceMap_test (s : A) (g : K ⟶ L) :
    QuasiIso (reduceMap s g) ↔ QuasiIso (s • 𝟙 (mappingCone g)) := by
  rw [cone_test, cone_test]
  exact (DerivedCategory.Q.mapIso (scalarSwap s g)).isZero_iff

private theorem reduceMap_preserves (P : C ⥤ D) [P.Additive] (s : A) (g : K ⟶ L)
    (h : QuasiIso ((P.mapHomologicalComplex _).map g)) :
    QuasiIso ((P.mapHomologicalComplex _).map (reduceMap s g)) := by
  let F := P.mapHomologicalComplex (.up ℤ)
  let H := F ⋙ DerivedCategory.Q
  have hz : IsZero (H.obj (mappingCone g)) :=
    ((cone_test _).mp h).of_iso (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso g P))
  have hi : IsIso (H.map (s • 𝟙 (mappingCone g))) := hz.isIso hz _
  have hh : IsZero (H.obj (mappingCone (s • 𝟙 (mappingCone g)))) :=
    ((cone_test (F.map (s • 𝟙 (mappingCone g)))).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hi)).of_iso
        (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso _ P))
  exact (cone_test _).mpr (hh.of_iso ((DerivedCategory.Q.mapIso
    (mappingCone.mapHomologicalComplexIso (reduceMap s g) P).symm) ≪≫
      H.mapIso (scalarSwap s g)))

end

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [EnoughInjectives D] (P : C ⥤ D) (J : D ⥤ C) [J.Additive] [PreservesFiniteLimits J]
  [P.Additive] [P.PreservesHomology] (adj : P ⊣ J) [J.Full] [J.Faithful]

/-- Bounded below version of the acyclic cycles argument for a left exact functor.
Use the kernel in the preceding degree to propagate acyclicity of cycles. -/
private theorem preserves_homology (K : CochainComplex D ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hX : ∀ n, J.rightAcyclic (K.X n)) (hH : ∀ n, J.rightAcyclic (K.homology n)) (n : ℤ) :
    J.PreservesLeftHomologyOf (K.sc n) := by
  have step (i : ℤ) (h : a ≤ i) :
      J.rightAcyclic (K.cycles i) ∧ J.PreservesLeftHomologyOf (K.sc i) := by
    induction i, h using Int.leInduction with
    | base =>
      have hf : (K.sc a).f = 0 :=
        (K.isZero_of_isStrictlyGE a ((ComplexShape.up ℤ).prev a) (by simp)).eq_of_src _ _
      have hi : IsIso (K.homologyπ a) := ShortComplex.isIso_homologyπ _ hf
      exact ⟨J.rightAcyclic.prop_of_iso (asIso (K.homologyπ a)).symm (hH _),
        J.preservesLeftHomology_of_zero_f _ hf⟩
    | succ i hi ih =>
      let j := (ComplexShape.up ℤ).prev (i+1)
      have hj : j = i := by simp [j]
      have hji : (ComplexShape.up ℤ).next j = i+1 := by simp [hj]
      let k : K.cycles j ⟶ (K.sc (i+1)).X₁ := K.iCycles j
      have w : k ≫ (K.sc (i+1)).toCycles = 0 := by
        rw [← cancel_mono (K.sc (i+1)).iCycles, Category.assoc,
          ShortComplex.toCycles_i, zero_comp]
        exact K.iCycles_d _ _
      have hk : IsLimit (KernelFork.ofι k w) :=
        isKernelOfComp (K.sc (i+1)).iCycles (K.sc (i+1)).f (K.cyclesIsKernel j _ hji)
          w (K.sc (i+1)).toCycles_i
      exact J.rightAcyclic_cycles_and_preservesLeftHomologyOf _ k w hk
        (hj.symm ▸ ih.1) (hX j) (hH (i+1))
  by_cases hn : a ≤ n
  · exact (step n hn).2
  · exact J.preservesLeftHomology_of_zero_f _
      ((K.isZero_of_isStrictlyGE a ((ComplexShape.up ℤ).prev n)
        (by simp; omega)).eq_of_src _ _)

private theorem homology_iso {K L : CochainComplex C ℤ} (g : K ⟶ L)
    (h : QuasiIso ((P.mapHomologicalComplex _).map g)) (i : ℤ) :
    IsIso (P.map (HomologicalComplex.homologyMap g i)) := by
  have h' := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h.quasiIsoAt i)
  exact (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso P)
    ((HomologicalComplex.shortComplexFunctor _ _ i).map g)).mp h'

private theorem detect {M N : C} (g : M ⟶ N)
    (hm : IsIso (adj.unit.app M)) (hn : IsIso (adj.unit.app N))
    (hg : IsIso (P.map g)) : IsIso g := by
  apply (isIso_comp_right_iff _ (adj.unit.app N)).mp
  apply (congrArg IsIso (adj.unit.naturality g)).mpr
  exact IsIso.comp_isIso' hm (J.map_isIso _)

/-- After applying the exact reflector `P`, the map is a quasi-isomorphism. The unit
of the reflection is invertible on both homologies, so we can detect this before
applying `P`. -/
private theorem descent_of_acyclic {K L : CochainComplex C ℤ} (g : K ⟶ L)
    (h : QuasiIso ((P.mapHomologicalComplex _).map g))
    (a : ℤ) [L.IsStrictlyGE a]
    (hi : ∀ n, ∃ I : D, Injective I ∧ Nonempty (L.X n ≅ J.obj I))
    (hs : ∀ i, IsIso (adj.unit.app (K.homology i)))
    (ha : ∀ i, J.rightAcyclic (P.obj (K.homology i))) : QuasiIso g := by
  let W : CochainComplex D ℤ := (P.mapHomologicalComplex _).obj L
  have hw : W.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i h => P.map_isZero (L.isZero_of_isStrictlyGE a i h)
  have hz (n : ℤ) : J.rightAcyclic (W.X n) := by
    obtain ⟨I, hI, ⟨e⟩⟩ := hi n
    let t : W.X n ≅ I := P.mapIso e ≪≫ asIso (adj.counit.app I)
    exact J.rightAcyclic.prop_of_iso t.symm (J.rightAcyclic_of_injective I)
  have hu (n : ℤ) : J.rightAcyclic (W.homology n) := by
    have h' := homology_iso P g h n
    exact J.rightAcyclic.prop_of_iso (asIso (P.map (HomologicalComplex.homologyMap g n)) ≪≫
      ((L.sc n).mapHomologyIso P).symm) (ha n)
  let t := (adj.unit.mapHomologicalComplex (.up ℤ)).app L
  have ht (n : ℤ) : IsIso (t.f n) := by
    obtain ⟨I, _, ⟨e⟩⟩ := hi n
    exact adj.isIso_unit_app_of_iso e
  have := HomologicalComplex.Hom.isIso_of_components t
  rw [quasiIso_iff]
  intro n
  have hJ := preserves_homology J W a hz hu n
  let e : L.homology n ≅ J.obj (W.homology n) :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (asIso t) ≪≫ (W.sc n).mapHomologyIso J
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (detect P J adj _ (hs n) (adj.isIso_unit_app_of_iso e) (homology_iso P g h n))

private theorem injectives_cone {K : CochainComplex C ℤ}
    (hi : ∀ n, ∃ I : D, Injective I ∧ Nonempty (K.X n ≅ J.obj I)) (g : K ⟶ K) (n : ℤ) :
    ∃ I : D, Injective I ∧ Nonempty ((mappingCone g).X n ≅ J.obj I) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hi (n+1)
  obtain ⟨I', hI', ⟨e'⟩⟩ := hi n
  have := preservesBinaryBiproducts_of_preservesBinaryProducts J
  exact ⟨I ⊞ I', Injective.of_iso (biprod.isoProd I I').symm inferInstance,
    ⟨HomologicalComplex.homotopyCofiber.XIsoBiprod g n (n+1) rfl ≪≫
      biprod.mapIso e e' ≪≫ (J.mapBiprod I I').symm⟩⟩

private theorem cone_ge {K : CochainComplex C ℤ} (a : ℤ) [K.IsStrictlyGE a] (g : K ⟶ K) :
    (mappingCone g).IsStrictlyGE (a - 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (mappingCone.isZero_X_iff g i).mpr
    ⟨K.isZero_of_isStrictlyGE a _ (by omega), K.isZero_of_isStrictlyGE a _ (by omega)⟩

variable {A : Type u} [CommRing A] [Linear A C]

private theorem conjugate {K L : CochainComplex C ℤ} (e : K ≅ L) (s : A) :
    QuasiIso (s • 𝟙 K) ↔ QuasiIso (s • 𝟙 L) := by
  have eq : e.hom ≫ (s • 𝟙 L) = (s • 𝟙 K) ≫ e.hom := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk e e eq)

/-- The first Koszul step is omitted when the defining equation is zero. -/
@[expose] public def firstStep (s : A) (K : CochainComplex C ℤ) : CochainComplex C ℤ :=
  open scoped Classical in
  if s = 0 then K else mappingCone (s • 𝟙 K)

private theorem first_zero (K : CochainComplex C ℤ) : firstStep (0 : A) K = K := by
  unfold firstStep
  split
  · rfl
  · contradiction

private theorem first_ne {s : A} (hs : s ≠ 0) (K : CochainComplex C ℤ) :
    firstStep s K = mappingCone (s • 𝟙 K) := by
  unfold firstStep
  split
  · contradiction
  · rfl

private theorem reduce_smul (s p : A) (K : CochainComplex C ℤ) :
    reduceMap s (p • 𝟙 K) = p • 𝟙 (mappingCone (s • 𝟙 K)) := by
  unfold reduceMap
  ext i : 1
  apply extCone
  · rw [l_map]
    change (p • 𝟙 _) ≫ _ = _ ≫ (p • 𝟙 _)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  · rw [r_map]
    change (p • 𝟙 _) ≫ _ = _ ≫ (p • 𝟙 _)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

variable {K L : CochainComplex C ℤ}

private theorem twice (s p : A) (g : K ⟶ L) :
    QuasiIso (reduceMap p (reduceMap s g)) ↔
      QuasiIso (s • 𝟙 (mappingCone (p • 𝟙 (mappingCone g)))) := by
  rw [reduceMap_test, conjugate (scalarSwap s g), ← reduce_smul, reduceMap_test]

private theorem once (p : A) (g : K ⟶ L) :
    QuasiIso (reduceMap p g) ↔
      QuasiIso ((0 : A) • 𝟙 (mappingCone (p • 𝟙 (mappingCone g)))) := by
  rw [reduceMap_test, cone_test, zero_smul, ← DerivedCategory.isIso_Q_map_iff_quasiIso,
    DerivedCategory.Q.map_zero]
  constructor
  · exact fun h => h.isIso h _
  · intro h
    rw [IsZero.iff_id_eq_zero]
    let W := DerivedCategory.Q.obj (mappingCone (p • 𝟙 (mappingCone g)))
    exact (IsIso.hom_inv_id (0 : W ⟶ W)).symm.trans zero_comp

private theorem reduced_exists (s p : A) (g : K ⟶ L) :
    ∃ t : mappingCone (p • 𝟙 (firstStep s K)) ⟶ mappingCone (p • 𝟙 (firstStep s L)),
    QuasiIso t ↔ QuasiIso (s • 𝟙 (mappingCone (p • 𝟙 (mappingCone g)))) := by
  by_cases h : s = 0
  · subst s
    rw [first_zero, first_zero]
    exact ⟨reduceMap p g, once p g⟩
  · rw [first_ne h, first_ne h]
    exact ⟨reduceMap p (reduceMap s g), twice s p g⟩

/-- Equivalences after two derived base changes induce isomorphisms on the
cohomology diagrams of the Koszul complexes in the order `s`, then `p`. -/
public theorem homology_of_reduction {G : ADIV.AllOrders.Prism A}
    (N : ADIV.AllOrders.Normalized G) (p : Nat.Primes)
    (s : A) (hs : G.I = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s)
    {B : Type (u+1)} [Category.{u} B] {K L : CochainComplex (B ⥤ ModuleCat.{u} A) ℤ}
    (g : K ⟶ L) (h : ∀ c, IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map g)))) (i : ℤ) :
    Nonempty ((mappingCone ((p.val : A) • 𝟙 (firstStep s K))).homology i ≅
      (mappingCone ((p.val : A) • 𝟙 (firstStep s L))).homology i) := by
  obtain ⟨t, ht⟩ := reduced_exists s (p.val : A) g
  have := ht.mpr ((Residue.evaluation_test N p s hs hr g).mpr h)
  exact ⟨asIso (HomologicalComplex.homologyMap t i)⟩

/-- Apply descent to the two successive scalar cones. -/
private theorem double_descent {K L : CochainComplex C ℤ} (g : K ⟶ L)
    (h : QuasiIso ((P.mapHomologicalComplex _).map g))
    (a : ℤ) [L.IsStrictlyGE a]
    (hi : ∀ n, ∃ I : D, Injective I ∧ Nonempty (L.X n ≅ J.obj I)) (p s : A)
    (hs : ∀ i, IsIso (adj.unit.app
      ((mappingCone (p • 𝟙 (firstStep s K))).homology i)))
    (ha : ∀ i, J.rightAcyclic (P.obj
      ((mappingCone (p • 𝟙 (firstStep s K))).homology i))) :
    QuasiIso (s • 𝟙 (mappingCone (p • 𝟙 (mappingCone g)))) := by
  by_cases h₀ : s = 0
  · subst s
    rw [first_zero] at hs ha
    have := cone_ge a (p • 𝟙 L)
    exact (once p g).mp (descent_of_acyclic P J adj _ (reduceMap_preserves P p g h)
      (a - 1) (injectives_cone J hi _) hs ha)
  · rw [first_ne h₀] at hs ha
    have := cone_ge a (s • 𝟙 L)
    have := cone_ge (a - 1) (p • 𝟙 (mappingCone (s • 𝟙 L)))
    exact (twice s p g).mp (descent_of_acyclic P J adj _
      (reduceMap_preserves P p _ (reduceMap_preserves P s g h))
      (a - 1 - 1) (injectives_cone J (injectives_cone J hi _) _) hs ha)

/-- Applying the reflector to the adjoint transpose of a quasi-isomorphism
gives the original morphism up to the invertible counit. -/
private theorem sheafified_map {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (i : (P.mapHomologicalComplex _).obj K ⟶ L) (hi : QuasiIso i) :
    QuasiIso ((P.mapHomologicalComplex _).map
      ((adj.unit.mapHomologicalComplex _).app K ≫ (J.mapHomologicalComplex _).map i)) := by
  let t := (adj.counit.mapHomologicalComplex (.up ℤ)).app L
  have ht (n : ℤ) : IsIso (t.f n) := inferInstanceAs (IsIso (adj.counit.app (L.X n)))
  have := HomologicalComplex.Hom.isIso_of_components t
  apply (quasiIso_iff_comp_right _ t).mp
  have eq : (P.mapHomologicalComplex _).map
      ((adj.unit.mapHomologicalComplex _).app K ≫ (J.mapHomologicalComplex _).map i) ≫ t = i := by
    ext n : 1
    change P.map (adj.unit.app (K.X n) ≫ J.map (i.f n)) ≫ adj.counit.app (L.X n) = _
    rw [P.map_comp, Category.assoc]
    exact (congrArg (P.map _ ≫ ·) (adj.counit.naturality (i.f n))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.f n) (adj.left_triangle_components _)).trans
        (Category.id_comp _)))
  rw [eq]
  exact hi
end

section Reindex
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {A : Type u} [CommRing A] [Linear A C] [Linear A D]
  (P : C ⥤ D) [P.Additive] [P.PreservesHomology]
local notation "F" => P.mapHomologicalComplex (ComplexShape.up ℤ)

private def cone_iso
  (hP : ∀ (a : A) (K : CochainComplex C ℤ),
    (P.mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 K) =
      a • 𝟙 ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (a : A) (K : CochainComplex C ℤ) :
    (F).obj (mappingCone (a • 𝟙 K)) ≅ mappingCone (a • 𝟙 ((F).obj K)) :=
  mappingCone.mapHomologicalComplexIso _ P ≪≫ eqToIso
    (congrArg (fun g : (F).obj K ⟶ (F).obj K => mappingCone g) (hP a K))

/-- A restriction of diagrams commutes with the cohomology of the Koszul complex. -/
public theorem reindex_iso
  (hP : ∀ (a : A) (K : CochainComplex C ℤ),
    (P.mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 K) =
      a • 𝟙 ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (s p : A) (K : CochainComplex C ℤ) (i : ℤ) :
    Nonempty ((mappingCone (p • 𝟙 (firstStep s ((F).obj K)))).homology i ≅
      P.obj ((mappingCone (p • 𝟙 (firstStep s K))).homology i)) := by
  have h : Nonempty ((F).obj (firstStep s K) ≅ firstStep s ((F).obj K)) := by
    by_cases hs : s = 0
    · subst s
      rw [first_zero, first_zero]
      exact ⟨Iso.refl _⟩
    · rw [first_ne hs, first_ne hs]
      exact ⟨cone_iso P hP s K⟩
  obtain ⟨e⟩ := h
  have hz := (cone_test e.inv).mp inferInstance
  have : QuasiIso (reduceMap p e.inv) := (reduceMap_test p e.inv).mpr
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hz.isIso hz _))
  let t := reduceMap p e.inv ≫ (cone_iso P hP p (firstStep s K)).inv
  exact ⟨asIso (HomologicalComplex.homologyMap t i) ≪≫
    ((mappingCone (p • 𝟙 (firstStep s K))).sc i).mapHomologyIso P⟩

end Reindex

section Ordinary
variable {A : Type u} [CommRing A] {D : Type (u+1)} [Category.{u} D]
  {K L M : CochainComplex (D ⥤ ModuleCat.{u} A) ℤ}

/-- An objectwise quotient by a scalar. -/
@[expose] public def QuotientBy (s : A) (g : K ⟶ L) : Prop :=
  ∀ (i : ℤ) (c : D), Function.Surjective ((g.f i).app c) ∧
    ∀ x, (g.f i).app c x = 0 ↔ ∃ y, s • y = x

private theorem exactAt {T : ShortComplex (D ⥤ ModuleCat.{u} A)}
    (h : ∀ c, (T.map ((evaluation _ _).obj c)).ShortExact) : T.ShortExact where
  exact := by
    rw [T.exact_iff_isZero_homology]
    exact Functor.isZero _ fun c =>
      ((T.map ((evaluation _ _).obj c)).exact_iff_isZero_homology.mp (h c).exact).of_iso
        (T.mapHomologyIso ((evaluation _ _).obj c)).symm
  mono_f := (NatTrans.mono_iff_mono_app _).mpr fun c => (h c).mono_f
  epi_g := (NatTrans.epi_iff_epi_app _).mpr fun c => (h c).epi_g

private theorem cone_quotient (s : A) (g : K ⟶ L) (hg : QuotientBy s g)
    (hr : ∀ i c, IsSMulRegular ((K.X i).obj c) s) :
    ∃ t : mappingCone (s • 𝟙 K) ⟶ L, QuasiIso t := by
  let S := ShortComplex.mk (s • 𝟙 K) g (by
    ext i c x
    exact ((hg i c).2 _).mpr ⟨x, rfl⟩)
  have h : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    apply exactAt
    intro c
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr (hr i c))
      ((ModuleCat.epi_iff_surjective _).mpr (hg i c).1)
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => ((hg i c).2 x).mp hx
  exact ⟨mappingCone.descShortComplex S, mappingCone.quasiIso_descShortComplex h⟩

private theorem first_quotient (s : A) (g : K ⟶ L) (hg : QuotientBy s g)
    (hr : s ≠ 0 → ∀ i c, IsSMulRegular ((K.X i).obj c) s) :
    ∃ t : firstStep s K ⟶ L, QuasiIso t := by
  by_cases h : s = 0
  · subst s
    rw [first_zero]
    have hi (i : ℤ) : IsIso (g.f i) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro c
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (hg i c).1⟩
      intro x hx
      obtain ⟨y, hy⟩ := ((hg i c).2 x).mp hx
      exact hy.symm.trans (zero_smul _ _)
    have := HomologicalComplex.Hom.isIso_of_components g
    exact ⟨g, inferInstance⟩
  · rw [first_ne h]
    exact cone_quotient s g hg (hr h)

/-- Compute the two Koszul steps by ordinary quotients of the terms when
each successive generator is regular. Omit the first cone at zero. -/
public theorem ordinary (s p : A) (g : K ⟶ L) (t : L ⟶ M)
    (hg : QuotientBy s g) (ht : QuotientBy p t)
    (hs : s ≠ 0 → ∀ i c, IsSMulRegular ((K.X i).obj c) s)
    (hp : ∀ i c, IsSMulRegular ((L.X i).obj c) p) (i : ℤ) :
    Nonempty ((mappingCone (p • 𝟙 (firstStep s K))).homology i ≅ M.homology i) := by
  obtain ⟨v, hv⟩ := first_quotient s g hg hs
  obtain ⟨w, hw⟩ := cone_quotient p t ht hp
  have hz := (cone_test v).mp hv
  have : QuasiIso (reduceMap p v) := (reduceMap_test p v).mpr
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hz.isIso hz _))
  exact ⟨asIso (HomologicalComplex.homologyMap (reduceMap p v ≫ w) i)⟩

end Ordinary

section
open Masullo.PartII.Chapter2 AlgebraicGeometry
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
  (k : ADIV.AllOrders.Choice) (p : Nat.Primes)
local notation "Top" => Scheme.AffineEtale.topology X
local notation "P" => presheafToSheaf Top (ModuleCat A)
local notation "J" => sheafToPresheaf Top (ModuleCat A)
local notation "Af" => ObjectProperty.FullSubcategory.obj (affineComplexOf f (completedLevels f N k))
local notation "M" s => mappingCone ((p.val : A) • 𝟙 (firstStep s (Af)))

private theorem reduce_affine (s : A)
    (hs : ∀ i, IsIso ((sheafificationAdjunction Top (ModuleCat.{u} A)).unit.app
      ((M s).homology i)))
    (ha : ∀ i, (J).rightAcyclic ((P).obj ((M s).homology i))) :
    QuasiIso (s • 𝟙 (mappingCone ((p.val : A) • 𝟙
      (mappingCone (affineToDerivedSections f (completedLevels f N k)).hom)))) := by
  let B := etaleSheafComplexOf f (completedLevels f N k)
  let I := injectiveModel B
  let adj := sheafificationAdjunction Top (ModuleCat.{u} A)
  have he : (P).PreservesHomology := CategoryTheory.Functor.preservesHomologyOfExact _
  have hq : QuasiIso (toInjectiveModel B).hom := (exists_injectiveModel B).choose_spec.choose_spec
  obtain ⟨a, hI⟩ := I.property
  let g := (affineToDerivedSections f (completedLevels f N k)).hom
  have hi (n : ℤ) : ∃ Z, Injective Z ∧ Nonempty
      ((((J).mapHomologicalComplex _).obj I.obj).X n ≅ (J).obj Z) :=
    ⟨I.obj.X n, injectiveModel_injective B n, ⟨Iso.refl _⟩⟩
  have hb : (derivedSections f (completedLevels f N k)).obj.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i h => (J).map_isZero (I.obj.isZero_of_isStrictlyGE a i h)
  have h : QuasiIso (((P).mapHomologicalComplex _).map g) :=
    sheafified_map _ _ adj (K := Af) (toInjectiveModel B).hom hq
  exact double_descent _ _ adj g h a hi (p.val : A) s hs ha

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. To obtain the comparison on a
given affine chart it suffices that the cohomology of the reduced affine presheaf
complex be sheaves acyclic for the inclusion into presheaves. -/
public theorem affine_of_homology (s : A) (hsI : G.I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s)
    (hs : ∀ i, IsIso ((sheafificationAdjunction Top (ModuleCat.{u} A)).unit.app
      ((M s).homology i)))
    (ha : ∀ i, (J).rightAcyclic ((P).obj ((M s).homology i))) (U : X.AffineEtale) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj (Opposite.op U)).mapHomologicalComplex _).map
        (affineToDerivedSections f (completedLevels f N k)).hom))) :=
  (Residue.evaluation_test N p s hsI hr _).mp (reduce_affine f N k p s hs ha) (Opposite.op U)
end
end Masullo.PartII.Chapter3.EtaleRestriction.Descent
