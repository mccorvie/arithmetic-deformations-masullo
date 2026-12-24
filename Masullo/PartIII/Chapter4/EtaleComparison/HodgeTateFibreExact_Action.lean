module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_BaseChange

/-! Vertex powers on the intrinsic Adams complex and the action of the
Frobenius-twisted chart on its reduction. -/

noncomputable section
namespace Masullo.ADIII.HTCups
open CategoryTheory Limits AlgebraicTopology SimplexCategory NumberField IsDedekindDomain
open Masullo.ADII.Scholze Masullo.ADII.Hab
open scoped TensorProduct Simplicial KaehlerDifferential Classical

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

local notation "S" => PowerSeries (𝓞 H)
local notation "O" => htFibreRing M v w

-- As in the one-generator argument in HodgeTateFibre, the basic fraction
-- witnesses divisibility. We also use this for sums, products and constants.
private theorem fraction {ι : Type} {K : Ideal P[ι]} {f : P[ι]} (h : f ∈ K) :
    ∃ z : adamsEnvelope M K, algebraMap P[ι] (adamsEnvelope M K)
      (polyFrobenius M v ι f) = M.divisionFactor v 1 • z := by
  let a := includePrimeLoc M v ι
  let d := M.divisionFactor v 1
  let j := algebraMap P[ι] (Localization (allDenoms M ι))
  have hf : primeFraction M v f ∈ primeEnvelope M v K :=
    Algebra.mem_sInf.mpr fun _ hE => hE.1 f h
  let z : adamsEnvelope M K := ⟨a (primeFraction M v f),
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, _, hf, rfl⟩)⟩
  have hz : j (MvPolynomial.C d) * a (primeFraction M v f) = j (polyFrobenius M v ι f) := by
    dsimp only [j]
    rw [← a.commutes, ← a.commutes, ← map_mul]
    congr 1
    rw [primeFraction, Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec _ (polyFrobenius M v ι f)
      (⟨MvPolynomial.C d, Submonoid.subset_closure ⟨0, rfl⟩⟩ : primeDenoms M v ι)
  refine ⟨z, ?_⟩
  rw [Algebra.smul_def]
  apply Subtype.ext
  exact hz.symm

private theorem edge_fraction {ι : Type} {K : Ideal P[ι]} {x y : ι}
    (h : MvPolynomial.X y - MvPolynomial.X x ∈ K) :
    ∃ z : adamsEnvelope M K, algebraMap P[ι] (adamsEnvelope M K)
      (MvPolynomial.X y ^ v.asIdeal.absNorm - MvPolynomial.X x ^ v.asIdeal.absNorm) =
        M.divisionFactor v 1 • z := by
  simpa only [map_sub, polyFrobenius, MvPolynomial.eval₂Hom_X'] using fraction M v h

/-- Paper: Complete III.4.4.1.1, p. 338. The two faces of a vertex power
differ by a multiple of the division factor in the integral Adams complex. -/
public theorem boundary (R : CommAlgCat.{0} (𝓞 H)) (x : R) :
    let C := (adamsComplexExtFunctor M).obj R
    ∃ b : C.X 1, C.d 0 1 (vertexPower M v R x) = M.divisionFactor v 1 • b := by
  let U : Finset R := {x}
  let i : U := ⟨x, Finset.mem_singleton_self _⟩
  let u := fun p : Fin 1 × U => p.2.val
  let u' := fun p : Fin 2 × U => p.2.val
  let K := RingHom.ker (presentationMap H u)
  let J := RingHom.ker (presentationMap H u')
  let p : P[Fin 1 × U] := MvPolynomial.X (0,i) ^ v.asIdeal.absNorm
  let a := toFactorialCompletion M K (presentationMap_ker_mem_h u)
    (algebraMap _ (adamsEnvelope M K) p)
  have hr : MvPolynomial.X (1,i) - MvPolynomial.X (0,i) ∈ J := by
    simp only [J, RingHom.mem_ker, presentationMap, map_sub, MvPolynomial.eval₂Hom_X', u', sub_self]
  obtain ⟨z, hz⟩ := edge_fraction M v hr
  let toJ := toFactorialCompletion M J (presentationMap_ker_mem_h u')
  refine htPushBoundary (adamsComplexFromSet M R U) (adamsComplexOfSet_X M R U 1)
    (M.divisionFactor v 1) ((eqToHom (adamsComplexOfSet_X M R U 0).symm) a) (toJ z) ?_
  refine (htTwoFaces (adamsCosimplicial M R U) _ (adamsComplexOfSet_eq M R U)
    (adamsCosimplicial_obj M R U ⦋0⦌) (adamsCosimplicial_obj M R U ⦋1⦌)
    (adamsComplexOfSet_X M R U 0) (adamsComplexOfSet_X M R U 1) a).trans ?_
  have hδ (k : Fin 2) := adamsCosimplicial_map_toFactorialCompletion M R U (δ k) p
  simp only [p, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at hδ
  refine (congrArg₂ (· - ·) (hδ 0) (hδ 1)).trans ?_
  have ht := congrArg toJ hz
  simp only [map_sub, map_smul] at ht
  exact ht

section
variable (R : CommAlgCat.{0} (𝓞 H))
local notation "E" => (Functor.obj (adamsCosimplicialFunctor M) R)
local notation "U₀" U => (fun q : Fin 1 × ↥(U : Finset R) => Subtype.val (Prod.snd q))
local notation "K" U => RingHom.ker (presentationMap H (U₀ U))
local notation "D" => adamsCosimplicialDiagram M R

private def vertexMap (U : Finset R) : adamsEnvelope M (K U) →ₐ[S] (E).obj ⦋0⦌ :=
  let hU := (congrArg (fun X : CosimplicialObject (CommAlgCat.{0} S) => X.obj ⦋0⦌)
    (adamsCosimplicialDiagram_obj M R U)).trans
    (adamsCosimplicial_obj M R U ⦋0⦌)
  let hE := congrArg (fun X : CosimplicialObject (CommAlgCat.{0} S) => X.obj ⦋0⦌) (adamsCosimplicialFunctor_obj M R)
  (eqToHom hU.symm ≫ (colimit.ι D U).app ⦋0⦌ ≫ eqToHom hE.symm).hom.comp
    (toFactorialCompletion M _ (presentationMap_ker_mem_h _))

private def variablePower (U : Finset R) (x : U) : (E).obj ⦋0⦌ :=
  vertexMap M R U (algebraMap P[Fin 1 × U] (adamsEnvelope M (K U))
    (MvPolynomial.X (0,x) ^ v.asIdeal.absNorm))

private theorem variablePower_mono {U V : Finset R} (h : U ⊆ V) (i : U) :
    variablePower M v R U i = variablePower M v R V ⟨i,h i.property⟩ := by
  let u : U ⟶ V := homOfLE h
  let p : P[Fin 1 × U] := MvPolynomial.X (0,i) ^ v.asIdeal.absNorm
  have he := adamsCosimplicialDiagram_map_toFactorialCompletion M R u ⦋0⦌ p
  dsimp only [p] at he
  rw [map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at he
  unfold variablePower vertexMap
  dsimp only [AlgHom.comp_apply]
  erw [← he, ← colimit.w D u]
  conv_rhs => erw [← AlgHom.comp_apply, ← CommAlgCat.hom_comp]
  simp only [NatTrans.comp_app, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem hom_apply {B : Type} [CommRing B] {X Y : CommAlgCat.{0} B} (a : X ⟶ Y) (x : X) :
    a.hom x = ((RelativeAlgebra.underlying B).map a) x := rfl

private theorem vertex_from_singleton (x : R) :
    (htAdamsTermIso M R 0).hom (vertexPower M v R x) =
      variablePower M v R {x} ⟨x,Finset.mem_singleton_self _⟩ := by
  unfold vertexPower htAdamsTermIso htAlternatingTermIso
  dsimp only [Iso.trans_hom, eqToIso.hom, ModuleCat.comp_apply]
  erw [← ModuleCat.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [adamsComplexFromSet_eq]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    ← ModuleCat.comp_apply, Category.assoc]
  erw [← ModuleCat.comp_apply, eqToHom_trans_assoc, eqToIso.hom, eqToHom_trans]
  unfold variablePower vertexMap
  dsimp only [AlgHom.comp_apply]
  erw [hom_apply, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

variable (A : CommAlgCat.{0} (htFibreRing M v w))
  (u : ((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌ →+* A)

private def reducedMap (U : Finset R) : P[Fin 1 × U] →+* A :=
  u.comp ((vertexMap M R U).toRingHom.comp ((algebraMap (P[Fin 1 × U]) (adamsEnvelope M (K U))).comp
    (polyFrobenius M v _)))

private theorem relations (hu : ∀ (s : S) x, u (s • x) = toHtFibreRing M v w s • u x)
    (U : Finset R) (x y : P[Fin 1 × U]) (h : presentationMap H (U₀ U) x = presentationMap H (U₀ U) y) :
    reducedMap M v w R A u U x = reducedMap M v w R A u U y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨z,hz⟩ := fraction M v (show x-y ∈ K U from RingHom.mem_ker.mpr (by rw [map_sub,h,sub_self]))
  change u (vertexMap M R U (algebraMap (P[Fin 1 × U]) _ (polyFrobenius M v _ (x-y)))) = 0
  rw [hz, map_smul, hu, toHtFibreRing_divisionFactor, zero_smul]

private theorem map_vertex (U : Finset R) (i : U) :
    reducedMap M v w R A u U (MvPolynomial.X (0,i)) =
      u ((htAdamsTermIso M R 0).hom (vertexPower M v R i.val)) := by
  have hm := variablePower_mono M v R (Finset.singleton_subset_iff.mpr i.property)
    ⟨i.val,Finset.mem_singleton_self _⟩
  erw [vertex_from_singleton, hm]
  unfold reducedMap variablePower polyFrobenius
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  rfl

private theorem map_constant (hu : ∀ (s : S) x, u (s • x) = toHtFibreRing M v w s • u x)
    (U : Finset R) (b : 𝓞 H) :
    reducedMap M v w R A u U (MvPolynomial.C (PowerSeries.C b)) =
      algebraMap O A (twistedHtFibreRingEquiv M v w (algebraMap (𝓞 H) (twistedHtFibreRing M v w) b)) := by
  rw [reducedMap, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, polyFrobenius,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, M.globalFrobenius_C, twistedHtFibreRing_algebraMap_B]
  let s := PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b)
  change u (vertexMap M R U (algebraMap S _ s)) = algebraMap O A (toHtFibreRing M v w s)
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hu, map_one, Algebra.smul_def, mul_one]

private theorem coord_hom (hu : ∀ (s : S) x, u (s • x) = toHtFibreRing M v w s • u x) :
    ∃ h : R →+* A,
      (∀ x : R, h x = u ((htAdamsTermIso M R 0).hom (vertexPower M v R x))) ∧
      ∀ b : 𝓞 H, h (algebraMap (𝓞 H) R b) =
        algebraMap O A (twistedHtFibreRingEquiv M v w (algebraMap (𝓞 H) (twistedHtFibreRing M v w) b)) := by
  let y (r : R) := u ((htAdamsTermIso M R 0).hom (vertexPower M v R r))
  let m := reducedMap M v w R A u
  have hy (U : Finset R) (r : R) (hr : r ∈ U) (z : P[Fin 1 × U])
      (hz : presentationMap H (U₀ U) z = r) : y r = m U z := by
    refine (map_vertex M v w R A u U ⟨r,hr⟩).symm.trans (relations M v w R A u hu U _ _ ?_)
    rw [hz, presentationMap, MvPolynomial.eval₂Hom_X']
  have hadd (a b : R) : y (a+b) = y a + y b := by
    let U : Finset R := {a,b,a+b}
    let i : U := ⟨a,by simp [U]⟩
    let j : U := ⟨b,by simp [U]⟩
    refine (hy U _ (by simp [U]) (MvPolynomial.X (0,i) + MvPolynomial.X (0,j)) ?_).trans ?_
    · rw [map_add, presentationMap, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    · rw [map_add]
      exact congrArg₂ (· + ·) (map_vertex M v w R A u U i) (map_vertex M v w R A u U j)
  have hmul (a b : R) : y (a*b) = y a * y b := by
    let U : Finset R := {a,b,a*b}
    let i : U := ⟨a,by simp [U]⟩
    let j : U := ⟨b,by simp [U]⟩
    refine (hy U _ (by simp [U]) (MvPolynomial.X (0,i) * MvPolynomial.X (0,j)) ?_).trans ?_
    · rw [map_mul, presentationMap, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    · rw [map_mul]
      exact congrArg₂ (· * ·) (map_vertex M v w R A u U i) (map_vertex M v w R A u U j)
  have hzero : y 0 = 0 := (hy {0} _ (Finset.mem_singleton_self _) 0 (map_zero _)).trans (map_zero _)
  have hone : y 1 = 1 := (hy {1} _ (Finset.mem_singleton_self _) 1 (map_one _)).trans (map_one _)
  refine ⟨⟨⟨⟨y,hone⟩,hmul⟩,hzero,hadd⟩,fun _ => rfl, fun b => ?_⟩
  let a := algebraMap (𝓞 H) R b
  refine (hy {a} a (Finset.mem_singleton_self _) (MvPolynomial.C (PowerSeries.C b)) ?_).trans
    (map_constant M v w R A u hu _ _)
  rw [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C]

private theorem twisted_action (hu : ∀ (s : S) x, u (s • x) = toHtFibreRing M v w s • u x) :
    ∃ j : htTwistedAlgebra M v w R →ₐ[O] A, ∀ x : R,
      j (htTwistedAlgebra.coord M v w x) = u ((htAdamsTermIso M R 0).hom (vertexPower M v R x)) := by
  obtain ⟨h,hx,hb⟩ := coord_hom M v w R A u hu
  let B := twistedHtFibreRing M v w
  let σ := twistedHtFibreRingEquiv M v w
  let j := (algebraMap O A).comp σ.toRingHom
  let : Algebra B A := j.toAlgebra
  let : Algebra (𝓞 H) A := (j.comp (algebraMap (𝓞 H) B)).toAlgebra
  have : IsScalarTower (𝓞 H) B A := .of_algebraMap_eq' rfl
  let g : R →ₐ[𝓞 H] A := { h with commutes' := hb }
  let G := AlgHom.liftEquiv (𝓞 H) B R A g
  refine ⟨{ G.toRingHom with commutes' := ?_ },?_⟩
  · intro a
    change G (algebraMap B (B ⊗[𝓞 H] R) (σ.symm a)) = algebraMap O A a
    rw [G.commutes]
    exact congrArg (algebraMap O A) (σ.apply_symm_apply a)
  · intro x
    change G ((1 : B) ⊗ₜ[𝓞 H] x) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact hx _

/-- Paper: Complete III.4.4.1.1, p. 337. Reduction of the actual Adams
terms is multiplicative over the twisted chart. Every polynomial relation
on a finite set vanishes after Frobenius and reduction by the division
factor, which identifies the chart action on every vertex power. -/
public theorem adams_reduction
    (hs : Submodule.span O (Set.range (fun r : R => htTwistedAlgebra.coord M v w r)) = ⊤)
    (hd : ∀ i : R, ∃ b : (E).obj ⦋1⦌,
      (E).map (δ 0) ((htAdamsTermIso M R 0).hom (vertexPower M v R i)) -
      (E).map (δ 1) ((htAdamsTermIso M R 0).hom (vertexPower M v R i)) = M.divisionFactor v 1 • b) :
    ∃ (Y : CosimplicialObject (CommAlgCat.{0} (htTwistedAlgebra M v w R)))
      (d : Reduction (toHtFibreRing M v w) E Y), ∀ r : R,
      d.ρ 0 ((htAdamsTermIso M R 0).hom (vertexPower M v R r)) =
        algebraMap (htTwistedAlgebra M v w R) (Y.obj ⦋0⦌) (htTwistedAlgebra.coord M v w r) := by
  let : Algebra S O := (toHtFibreRing M v w).toAlgebra
  exact reduction (fun r : R => htTwistedAlgebra.coord M v w r) E hs
    (fun i => (htAdamsTermIso M R 0).hom (vertexPower M v R i))
    (M.divisionFactor v 1) (toHtFibreRing_divisionFactor M v w) hd (twisted_action M v w R)
end
end Masullo.ADIII.HTCups
