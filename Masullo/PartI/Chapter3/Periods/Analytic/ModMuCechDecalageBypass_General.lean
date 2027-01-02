module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Almost
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Reduction
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Triangle

/-!
# Detecting the almost comparison on the reduction modulo μ

Paper: BhattBMS Lemma 5.14 and Example 5.15, p. 25. We use the telescope
argument of DecalageAinfComparison_Almost for the cone, and the signed
shift on pairs of DecalageAinfComparison_Bockstein for the boundary.
-/
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

open TauCeti
open scoped Pointwise

section Algebra

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {p : A}

private theorem almost_killed (hM : IsDerivedComplete (Ideal.span {p}) M)
    (a b : ℕ → A) (h : ∀ n, a n = (p + b n * a (n+1)) * a (n+1))
    (hd : ∀ n (x : M), ∃ y, a n • x = p • y) (n : ℕ) (x : M) : a n • x = 0 := by
  let S : Set M := {v | ∃ (i : ℕ) (z : M), v = a i • z}
  have hs : S ⊆ (LinearMap.range (0 : M →ₗ[A] M) : Set M) + p • S := by
    rintro _ ⟨i, z, rfl⟩
    obtain ⟨w, hw⟩ := hd (i+1) z
    refine ⟨0, Submodule.zero_mem _, _, Set.smul_mem_smul_set
      (show a (i+1) • (z + b i • w) ∈ S from ⟨_, _, rfl⟩), ?_⟩
    dsimp only
    rw [zero_add, h i, mul_smul, add_smul, smul_add, smul_add, mul_smul,
      smul_comm p (a (i+1)) (b i • w), smul_comm p (b i), ← hw, smul_comm (a (i+1)) (b i)]
  have hx := hM.subset_range_of_subset_range_add_smul hM (Ideal.mem_span_singleton_self p)
    0 hs (show a n • x ∈ S from ⟨_, _, rfl⟩)
  obtain ⟨y,hy⟩ := hx
  exact hy.symm

private theorem complete_middle {U V Z : Type*} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] [AddCommGroup Z] [Module A Z]
    (s : M →ₗ[A] N) (t : N →ₗ[A] U) (u : U →ₗ[A] V) (v : V →ₗ[A] Z)
    (e₁ : Function.Exact s t) (e₂ : Function.Exact t u) (e₃ : Function.Exact u v)
    (hm : IsDerivedComplete (Ideal.span {p}) M) (hn : IsDerivedComplete (Ideal.span {p}) N)
    (hv : IsDerivedComplete (Ideal.span {p}) V) (hz : IsDerivedComplete (Ideal.span {p}) Z) :
    IsDerivedComplete (Ideal.span {p}) U := by
  have ht : IsDerivedComplete (Ideal.span {p}) (LinearMap.range t) := by
    apply IsDerivedComplete.of_linearEquiv _ t.quotKerEquivRange
    rw [e₁.linearMap_ker_eq]
    exact hm.quotient_range hn s
  have hu : IsDerivedComplete (Ideal.span {p}) (LinearMap.range u) := by
    rw [← e₃.linearMap_ker_eq]
    exact hv.ker hz v
  refine IsDerivedComplete.of_exact (LinearMap.range t).subtype_injective ?_
    u.surjective_rangeRestrict ht hu
  intro x
  rw [Subtype.ext_iff]
  change u x = 0 ↔ _
  rw [e₂ x]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

end Algebra

section Completeness

universe u
variable {A : Type u} [CommRing A]

private theorem complete_cone {a : A} (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (hT : T ∈ distTriang _) (h₁ : completeCohomology a T.obj₁)
    (h₂ : completeCohomology a T.obj₂) : completeCohomology a T.obj₃ := by
  intro i
  refine complete_middle ((homologyFunctor _ i).map T.mor₁).hom
    ((homologyFunctor _ i).map T.mor₂).hom (HomologySequence.δ T i (i+1)).hom
    ((homologyFunctor _ (i+1)).map T.mor₁).hom ?_ ?_ ?_
    (h₁ i) (h₂ i) (h₁ (i+1)) (h₂ (i+1))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (HomologySequence.exact₂ T hT i)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₃ T hT i (i+1))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₁ T hT i (i+1))

/-- If the other two terms of a distinguished triangle have derived complete
cohomology, then so does the fibre. -/
public theorem complete_fibre {a : A} (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (hT : T ∈ distTriang _) (h₂ : completeCohomology a T.obj₂)
    (h₃ : completeCohomology a T.obj₃) : completeCohomology a T.obj₁ := by
  intro i
  refine complete_middle ((homologyFunctor _ (i-1)).map T.mor₂).hom
    (HomologySequence.δ T (i-1) i).hom ((homologyFunctor _ i).map T.mor₁).hom
    ((homologyFunctor _ i).map T.mor₂).hom ?_ ?_ ?_
    (h₂ (i-1)) (h₃ (i-1)) (h₂ i) (h₃ i)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₃ T hT (i-1) i)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₁ T hT (i-1) i)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₂ T hT i)

end Completeness

/-! ### A criterion independent of the universe of the coefficient ring

The cone argument needs only a collection of elements with the displayed
recursion and one divisibility. This also covers modules over the raised
coefficient ring in the comparison with pro-étale sections. -/

namespace Coefficient

universe v
variable {R : Type v} [CommRing R] (q : ℕ) (a : ℕ → R) (μ : R)

/-- Reduction modulo q of a cone has cohomology killed by each aₙ. -/
@[expose] public def Almost {C E : DerivedCategory (ModuleCat.{v} R)} (g : C ⟶ E) : Prop :=
  ∃ (Z : DerivedCategory (ModuleCat.{v} R)) (v : E ⟶ Z) (w : Z ⟶ C⟦(1 : ℤ)⟧), Triangle.mk g v w ∈ distTriang _ ∧
    ∃ (B : DerivedCategory (ModuleCat.{v} R)) (s : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk (q • 𝟙 Z) s t ∈ distTriang _ ∧
      ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj B), a n • x = 0

/-- The squared elements have trivial common kernel. -/
@[expose] public def Separated (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ x : M, (∀ n, (a n)^2 • x = 0) → x = 0

private theorem cone_annihilated (hrec : ∀ n, ∃ b, a n = ((q : R) + b * a (n+1)) * a (n+1))
    {Z B : DerivedCategory (ModuleCat.{v} R)} (s : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧)
    (hZ : completeCohomology (q : R) Z)
    (hT : Triangle.mk (q • 𝟙 Z) s t ∈ distTriang _)
    (hB : ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj B), a n • x = 0)
    (i : ℤ) (n : ℕ) (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z) :
    (a n) • x = 0 := by
  choose b hb using hrec
  refine almost_killed (hZ i)
    a b hb ?_ n x
  intro j y
  have he := (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ _ hT i)
  obtain ⟨w,hw⟩ := he ((a j) • y)
    ((map_smul ((homologyFunctor (ModuleCat.{v} R) i).map s).hom _ y).trans (hB i j _))
  refine ⟨w, ?_⟩
  change (homologyFunctor (ModuleCat.{v} R) i).map (q • 𝟙 Z) w = _ at hw
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hw
  rw [← Nat.cast_smul_eq_nsmul R] at hw
  exact hw.symm

/-- Paper: BMS Lemma 9.12, pp. 75–76. Derived completeness promotes the almost
comparison modulo p to annihilation of every cohomology module of the cone. -/
public theorem almostCone (hrec : ∀ n, ∃ b, a n = ((q : R) + b * a (n+1)) * a (n+1))
    {C E : DerivedCategory (ModuleCat.{v} R)} (g : C ⟶ E)
    (hC : completeCohomology (q : R) C) (hE : completeCohomology (q : R) E)
    (ha : Almost q a g) :
    ∃ (Z : DerivedCategory (ModuleCat.{v} R)) (v : E ⟶ Z) (w : Z ⟶ C⟦(1 : ℤ)⟧), Triangle.mk g v w ∈ distTriang _ ∧
      ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z), a n • x = 0 := by
  obtain ⟨Z,v,w,hT,B,s,t,hU,hB⟩ := ha
  exact ⟨Z,v,w,hT,cone_annihilated q a hrec s t (complete_cone _ hT hC hE) hU hB⟩

/-- A cone annihilated on cohomology by these factors has zero décalage. -/
public theorem etaConeZero (hdiv : a 0 ∣ μ) (Z : DerivedCategory (ModuleCat.{v} R)) (h : ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z), a n • x = 0) :
    IsZero ((moduleLEta μ).obj Z) := by
  let X := (moduleLEta μ).obj Z
  have hz : IsIso (0 : X ⟶ X) := by
    rw [DerivedCategory.isIso_iff]
    intro i
    have hμ (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z) : μ • x = 0 := by
      obtain ⟨b,hb⟩ := hdiv
      rw [hb, mul_comm, mul_smul, h, smul_zero]
    have he : (homologyFunctor (ModuleCat.{v} R) i).map (0 : X ⟶ X) = 𝟙 _ := by
      rw [Functor.map_zero]
      apply ConcreteCategory.hom_ext
      intro x
      obtain ⟨y,rfl⟩ := (moduleLEtaπ_spec μ i Z).1 x
      exact ((moduleLEtaπ_spec μ i Z).2 y |>.mpr (hμ y)).symm
    rw [he]
    infer_instance
  exact (IsZero.iff_id_eq_zero X).mpr (by rw [← cancel_mono (0 : X ⟶ X), comp_zero, comp_zero])

private def modCompute (Z : DerivedCategory (ModuleCat.{v} R)) (i : ℤ) :
    (modHomology μ i).obj Z ≅ (homologyFunctor (ModuleCat.{v} R) i).obj ((koszulMod μ).obj Z) :=
  let K := Q.objPreimage Z
  let e : Z ≅ Q.obj K := (Q.objObjPreimageIso Z).symm
  (modHomology μ i).mapIso e ≪≫ (modHomologyFactors μ i).app K ≪≫
    ((homologyFunctorFactors _ i).app ((koszulModComplex μ).obj K)).symm ≪≫
    (homologyFunctor (ModuleCat.{v} R) i).mapIso (((koszulMod μ).mapIso e ≪≫ (koszulModFactors μ).app K).symm)

/-- Paper: BhattBMS Example 5.15, p. 25. The two outer terms in the
multiplication triangle are killed by aₙ, hence the middle one by aₙ². -/
public theorem modConeKilled (Z : DerivedCategory (ModuleCat.{v} R)) (h : ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z), a n • x = 0)
    (i : ℤ) (n : ℕ) (x : (modHomology μ i).obj Z) : (a n)^2 • x = 0 := by
  apply (ModuleCat.mono_iff_injective (modCompute μ Z i).hom).mp inferInstance
  rw [map_smul, map_zero]
  generalize (modCompute μ Z i).hom x = z
  obtain ⟨u,v,ht⟩ := koszulMod_triangle μ Z
  let T := Triangle.mk (μ • 𝟙 Z) u v
  let hd := HomologySequence.δ T i (i+1)
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₃ T ht i (i+1)) (a n • z)
      ((map_smul hd.hom _ z).trans (h (i+1) n _))
  change (homologyFunctor (ModuleCat.{v} R) i).map u y = a n • z at hy
  rw [sq, mul_smul, ← hy, ← map_smul, h, map_zero]

section Shift

universe u
variable {A : Type u} [CommRing A] (f : A)

private def reduceShift (K : (CochainComplex (ModuleCat.{u} A) ℤ)) :
    koszulModObj f (K⟦(1 : ℤ)⟧) ⟶ (koszulModObj f K)⟦(1 : ℤ)⟧ where
  f i := ModuleCat.ofHom ((LinearMap.id : Module.End A (K.X (i+1))).prodMap
    (-LinearMap.id : Module.End A (K.X (i+1+1))))
  comm' := by
    rintro i _ rfl
    simp only [koszulModObj, CochainComplex.of_d, shiftFunctor_obj_d',
      Int.negOnePow_one, Units.neg_smul, one_smul]
    apply ConcreteCategory.hom_ext
    intro z
    let x : K.X (i+1) := z.1
    let y : K.X (i+1+1) := z.2
    have negd (j : ℤ) (u : K.X (j+1)) :
        (K⟦(1 : ℤ)⟧).d j (j+1) u = -K.d (j+1) (j+1+1) u := by
      rw [shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
      rfl
    apply Prod.ext
    · let v : K.X (i+1+1) := (K⟦(1 : ℤ)⟧).d i (i+1) x
      change -(K.d _ (i+1+1) x - f • (-y)) = v - f • y
      rw [show v = _ from negd i x, smul_neg, sub_neg_eq_add, neg_add, sub_eq_add_neg]
    · change -(-K.d _ (i+1+1+1) (-y)) = -(-(K⟦(1 : ℤ)⟧).d (i+1) (i+1+1) y)
      rw [negd, map_neg]

private def modShift (X : DerivedCategory (ModuleCat.{u} A)) :
    (koszulMod f).obj (X⟦(1 : ℤ)⟧) ≅ ((koszulMod f).obj X)⟦(1 : ℤ)⟧ := by
  let K := Q.objPreimage X
  let e : X ≅ Q.obj K := (Q.objObjPreimageIso X).symm
  let S := CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)
  have : ∀ i, IsIso ((reduceShift f K).f i) := by
    intro i
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact Function.Involutive.bijective (f := fun z : K.X (i+1) × K.X (i+1+1) =>
      (z.1,-z.2)) (fun z => Prod.ext rfl (neg_neg z.2))
  have hIso : IsIso (reduceShift f K) := HomologicalComplex.Hom.isIso_of_components (reduceShift f K)
  let eK := asIso (reduceShift f K)
  exact (koszulMod f).mapIso (S.mapIso e ≪≫ ((Q.commShiftIso (1 : ℤ)).app K).symm) ≪≫
    (koszulModFactors f).app _ ≪≫ Q.mapIso eK ≪≫
    (Q.commShiftIso (1 : ℤ)).app _ ≪≫
    (S.mapIso ((koszulMod f).mapIso e ≪≫ (koszulModFactors f).app K)).symm

end Shift

/-- Paper: BhattBMS Lemma 5.14, p. 25. The connecting map after reduction
lands in the common kernel, so vanishes under the torsion criterion. -/
public theorem boundaryZero {C Z : DerivedCategory (ModuleCat.{v} R)} (w : Z ⟶ C⟦(1 : ℤ)⟧)
    (h : ∀ i n (x : (homologyFunctor (ModuleCat.{v} R) i).obj Z), a n • x = 0)
    (ht : ∀ i, Separated a ((modHomology μ i).obj C)) (i : ℤ) :
    (modHomology μ i).map w = 0 := by
  let e : (modHomology μ i).obj (C⟦(1 : ℤ)⟧) ≅ (modHomology μ (i+1)).obj C :=
    modCompute μ _ _ ≪≫ (homologyFunctor (ModuleCat.{v} R) i).mapIso (modShift μ C) ≪≫
    ((homologyFunctor (ModuleCat.{v} R) 0).shiftIso (1 : ℤ) i (i+1) (add_comm _ _)).app ((koszulMod μ).obj C) ≪≫
    (modCompute μ C (i+1)).symm
  rw [← cancel_mono e.hom, zero_comp]
  apply ConcreteCategory.hom_ext
  intro x
  exact ht (i+1) _ fun n => by rw [← map_smul, modConeKilled a μ Z h i n, map_zero]

/-- Paper: Complete I.3.5.3.1, p. 102, via BhattBMS Lemma 5.14 and Example 5.15.
The mod-μ criterion implies the comparison without a separate injectivity assumption. -/
public theorem isIso_of_separated
    (hrec : ∀ n, ∃ b, a n = ((q : R) + b * a (n+1)) * a (n+1)) (hdiv : a 0 ∣ μ)
    {C E : DerivedCategory (ModuleCat.{v} R)} (g : C ⟶ E)
    (hC : completeCohomology (q : R) C) (hE : completeCohomology (q : R) E)
    (ha : Almost q a g)
    (ht : ∀ i, Separated a ((modHomology μ i).obj C)) :
    IsIso ((moduleLEta μ).map g) := by
  obtain ⟨Z,v,w,hT,h⟩ := almostCone q a hrec g hC hE ha
  obtain ⟨d,hd⟩ := moduleLEta_triangle μ _ hT (boundaryZero a μ w h ht)
  exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp (etaConeZero a μ hdiv Z h)

end Coefficient

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
