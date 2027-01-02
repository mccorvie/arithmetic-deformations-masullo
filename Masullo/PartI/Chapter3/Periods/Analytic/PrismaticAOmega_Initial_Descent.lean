module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Sum
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Split
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Descent of relations and ideals on a binary cover

Paper: Complete I.3.5.3.1, pp. 102–103.
Choose finitely many elements of an ideal generating its images on both
pieces. Their two local expressions for any other element differ by a relation
on the overlap. Split the relation and glue the corrected coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

section Mapping

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [T2Space A] [T2Space B] [T2Space C] [T2Space D]
variable {a : A} {i : A →+* B} {j : A →+* C} {d : A →+* D}

/-- The sum is open by the open mapping theorem over the original Tate ring. -/
theorem sumOpen (hi : Piece {true} a i) (hj : Piece {false} a j)
    (h : Piece Set.univ a d) (f : B →+* D) (g : C →+* D)
    (hf : Continuous f) (hg : Continuous g) (ef : f.comp i = d) (eg : g.comp j = d) :
    IsOpenMap (fun u : B × C => f u.1 + g u.2) := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := d.toAlgebra
  have : ContinuousSMul A B := continuousSMul_of_algebraMap A B hi.cont
  have : ContinuousSMul A C := continuousSMul_of_algebraMap A C hj.cont
  have : ContinuousSMul A D := continuousSMul_of_algebraMap A D h.cont
  have : (uniformity D).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let F : B × C →ₗ[A] D :=
    { toFun x := f x.1 + g x.2
      map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ac_rfl
      map_smul' x y := by
        change f (x • y.1) + g (x • y.2) = x • (f y.1 + g y.2)
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, mul_add,
          show f (i x) = d x from DFunLike.congr_fun ef x,
          show g (j x) = d x from DFunLike.congr_fun eg x] }
  exact F.isOpenMap_of_isTateRing (sumSurjective hi hj h f g hf hg ef eg)
    ((hf.comp continuous_fst).add (hg.comp continuous_snd)).continuousAt

/-- Closedness of the sheaf equalizer gives its topology. -/
theorem equalizerInducing {f : B →+* D} {g : C →+* D}
    (hi : Continuous i) (hj : Continuous j) (hf : Continuous f) (hg : Continuous g)
    (comm : ∀ a, f (i a) = g (j a))
    (inj : Function.Injective (i.prod j))
    (glue : ∀ b c, f b = g c → ∃ a, i a = b ∧ j a = c) :
    IsInducing (i.prod j) := by
  let := (i.prod j).toAlgebra
  have hc : Continuous (i.prod j) := hi.prodMk hj
  have : ContinuousSMul A (B × C) := continuousSMul_of_algebraMap A (B × C) hc
  have : (uniformity B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : (uniformity C).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let F : A →ₗ[A] B × C := Algebra.linearMap A (B × C)
  have e : (F.range : Set (B × C)) = {z | f z.1 = g z.2} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact comm x
    · intro hz
      obtain ⟨x, hx, hy⟩ := glue z.1 z.2 hz
      exact ⟨x, Prod.ext hx hy⟩
  have hclosed : IsClosed (F.range : Set (B × C)) := by
    rw [e]
    exact isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
  exact (isEmbedding_iff_isStrictMap_injective.mpr
    ⟨F.isStrictMap_of_isClosed_range_of_isTateRing hc.continuousAt hclosed, inj⟩).isInducing

end Mapping

section

variable {A B C D ι : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Fintype ι]

private def rel (x : ι → D) := LinearMap.ker (Fintype.linearCombination D x)

private theorem mem_rel (x z : ι → D) :
    z ∈ rel x ↔ ∑ i, x i * z i = 0 := by
  simp only [rel, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul, mul_comm]

private def side (f : B →+* D) (a : ι → B) (x : ι → D) : AddSubgroup (rel x) where
  carrier := {z | ∃ b ∈ rel a, ∀ i, f (b i) = z.val i}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun i => map_zero f⟩
  add_mem' := by
    rintro z w ⟨b, hb, e⟩ ⟨d, hd, h⟩
    exact ⟨b + d, (rel a).add_mem hb hd, fun i => by rw [Pi.add_apply, map_add, e, h]; rfl⟩
  neg_mem' := by
    rintro z ⟨b, hb, e⟩
    exact ⟨-b, (rel a).neg_mem hb, fun i => by rw [Pi.neg_apply, map_neg, e]; rfl⟩

private theorem side_smul (f : B →+* D) (a : ι → B) (x : ι → D) (b : B) :
    ∀ z ∈ side f a x, f b • z ∈ side f a x := by
  rintro z ⟨d, hd, e⟩
  exact ⟨b • d, (rel a).smul_mem b hd, fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, e]; rfl⟩

private theorem side_span (f : B →+* D) (hf : f.Flat) (a : ι → B) (x : ι → D)
    (e : ∀ i, f (a i) = x i) :
    Submodule.span D (side f a x : Set (rel x)) = ⊤ := by
  let := f.toAlgebra
  have : Module.Flat B D := hf
  refine top_unique fun z _ => ?_
  have hz : ∑ i, a i • z.val i = 0 := by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, e]
    exact (mem_rel x _).mp z.property
  obtain ⟨k, m, y, eq, hm⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hz
  have w (j : Fin k) : (fun i => f (m i j)) ∈ rel x := by
    rw [mem_rel]
    simpa only [map_sum, map_mul, map_zero, e] using congrArg f (hm j)
  let v (j : Fin k) : rel x := ⟨_, w j⟩
  have hv (j : Fin k) : v j ∈ side f a x :=
    ⟨fun i => m i j, (mem_rel a _).mpr (hm j), fun _ => rfl⟩
  have ez : ∑ j, y j • v j = z := by
    ext i
    rw [eq]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, v]
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  rw [← ez]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hv j))

private theorem dense_of_span {N : Type} [AddCommGroup N] [Module D N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [TopologicalSpace D] [ContinuousSMul D N]
    {g : C →+* D} (hg : DenseRange g) (R : AddSubgroup N)
    (hr : ∀ c : C, ∀ z ∈ R, g c • z ∈ R)
    (hs : Submodule.span D (R : Set N) = ⊤) : Dense (R : Set N) := by
  intro z
  have hz : z ∈ Submodule.span D (R : Set N) := hs.symm ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx => exact subset_closure hx
  | zero => exact R.topologicalClosure.zero_mem
  | add x y _ _ hx hy => exact R.topologicalClosure.add_mem hx hy
  | smul a x _ h =>
    refine hg.induction_on (p := fun b => b • x ∈ closure (R : Set N)) a
      (isClosed_closure.preimage (continuous_id.smul continuous_const)) fun c => ?_
    exact closure_minimal (t := (fun z : N => g c • z) ⁻¹' closure (R : Set N)) (fun z hz => subset_closure (hr c z hz))
      (isClosed_closure.preimage (continuous_const.smul continuous_id)) h

variable [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D] [T2Space D] [IsNoetherianRing D]

private theorem splitRel (f : B →+* D) (g : C →+* D) (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpenMap (fun p : B × C => f p.1 + g p.2)) (hd : DenseRange g)
    (hbf : f.Flat) (hcg : g.Flat)
    {s : B} {r : C} (hs : IsPseudoUniformizer s) (hr : IsPseudoUniformizer r)
    (he : f s = g r)
    (a : ι → B) (b : ι → C) (x : ι → D) (ha : ∀ i, f (a i) = x i) (hb : ∀ i, g (b i) = x i)
    (z : ι → D) (hz : z ∈ rel x) :
    ∃ l ∈ rel a, ∃ y ∈ rel b, ∀ i, f (l i) + g (y i) = z i := by
  have hclosed : IsClosed (rel x : Set (ι → D)) :=
    isClosed_singleton.preimage
      (IsModuleTopology.continuous_of_linearMap (Fintype.linearCombination D x))
  have : (uniformity D).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : TopologicalSpace.IsCompletelyMetrizableSpace (rel x) :=
    hclosed.isCompletelyMetrizableSpace
  have span := side_span f hbf a x ha
  obtain ⟨t, ht, et⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (side f a x : Set (rel x))).mp
    (IsNoetherian.noetherian (R := D) _)
  have htspan : Submodule.span D (Set.range fun i : t => i.val) = ⊤ := by
    have e : Set.range (fun i : t => i.val) = (t : Set (rel x)) := by ext; simp
    rw [e, ← et, span]
  obtain ⟨l, ⟨d, hd, ed⟩, y, ⟨w, hw, ew⟩, e⟩ :=
    splitModule f g hf hg ho hs hr he (side f a x) (side g b x) (side_smul f a x)
      (side_smul g b x) _ htspan (fun i => ht i.property)
      (dense_of_span hd _ (side_smul g b x) (side_span g hcg b x hb)) ⟨z, hz⟩
  refine ⟨d, hd, w, hw, fun i => ?_⟩
  rw [ed, ew]
  exact congrArg (fun q : rel x => q.val i) e

private theorem finiteImage [IsNoetherianRing B] (i : A →+* B) (I : Ideal A) :
    ∃ S : Finset A, (S : Set A) ⊆ I ∧ ∀ a ∈ I, i a ∈ Ideal.span (i '' (S : Set A)) := by
  classical
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (i '' (I : Set A))).mp
    (IsNoetherian.noetherian (R := B) _)
  choose x hx ex using fun b : t => ht b.property
  refine ⟨Finset.univ.image x, ?_, fun a ha => ?_⟩
  · intro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx b
  have h : i a ∈ Submodule.span B (i '' (I : Set A)) :=
    Submodule.subset_span (Set.mem_image_of_mem i ha)
  rw [e] at h
  refine Submodule.span_mono ?_ h
  exact fun y hy => ⟨x ⟨y, hy⟩, Finset.mem_image_of_mem x (Finset.mem_univ _), ex _⟩

/-- Descend Noetherianness from two pieces. Flatness is required only on
the maps from the two pieces to the intersection. -/
theorem descend [IsNoetherianRing B] [IsNoetherianRing C]
    (i : A →+* B) (j : A →+* C) (f : B →+* D) (g : C →+* D)
    (comm : ∀ a, f (i a) = g (j a))
    (inj : Function.Injective (i.prod j))
    (glue : ∀ b c, f b = g c → ∃ a, i a = b ∧ j a = c)
    (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpenMap (fun p : B × C => f p.1 + g p.2)) (hd : DenseRange g)
    (hbf : f.Flat) (hcg : g.Flat)
    {s : B} {r : C} (hs : IsPseudoUniformizer s) (hr : IsPseudoUniformizer r)
    (he : f s = g r) : IsNoetherianRing A := by
  classical
  refine (isNoetherianRing_iff_ideal_fg A).mpr fun I => ?_
  obtain ⟨S, hS, ei⟩ := finiteImage i I
  obtain ⟨T, hT, ej⟩ := finiteImage j I
  let F := S ∪ T
  refine ⟨F, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (fun h => hS h) (fun h => hT h)
  intro a ha
  let x (k : F) : A := k.val
  have hi : i a ∈ Ideal.span (Set.range (fun k => i (x k))) := by
    refine Submodule.span_mono ?_ (ei a ha)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b, Finset.mem_union_left _ hb⟩, rfl⟩
  have hj : j a ∈ Ideal.span (Set.range (fun k => j (x k))) := by
    refine Submodule.span_mono ?_ (ej a ha)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b, Finset.mem_union_right _ hb⟩, rfl⟩
  obtain ⟨b, eb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  obtain ⟨c, ec⟩ := Ideal.mem_span_range_iff_exists_fun.mp hj
  let z (k : F) := f (b k) - g (c k)
  have hz : z ∈ rel (fun k => g (j (x k))) := by
    rw [mem_rel]
    have e := (congrArg f eb).trans ((comm a).trans (congrArg g ec).symm)
    simp only [map_sum, map_mul, comm] at e
    simp only [z, sub_mul, Finset.sum_sub_distrib, mul_comm (g (j _)), e, sub_self]
  obtain ⟨l, hl, y, hy, e⟩ := splitRel f g hf hg ho hd hbf hcg hs hr he
    (fun k => i (x k)) (fun k => j (x k)) _ (fun k => comm (x k)) (fun _ => rfl) z hz
  have h (k : F) : f (b k - l k) = g (c k + y k) := by
    rw [map_sub, map_add, sub_eq_iff_eq_add]
    have eq : f (l k) + g (y k) = f (b k) - g (c k) := e k
    rw [← eq_sub_iff_add_eq.mp eq]
    ac_rfl
  choose d hi hj using fun k => glue _ _ (h k)
  rw [mem_rel] at hl hy
  have eq : ∑ k, d k * x k = a := by
    apply inj
    refine Prod.ext ?_ ?_
    · change i _ = i a
      simp only [map_sum, map_mul, hi, sub_mul, Finset.sum_sub_distrib, eb]
      rw [show (∑ k, l k * i (x k)) = 0 by simpa only [mul_comm] using hl, sub_zero]
    · change j _ = j a
      simp only [map_sum, map_mul, hj, add_mul, Finset.sum_add_distrib, ec]
      rw [show (∑ k, y k * j (x k)) = 0 by simpa only [mul_comm] using hy, add_zero]
  rw [← eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (d k) (Submodule.subset_span k.property)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
