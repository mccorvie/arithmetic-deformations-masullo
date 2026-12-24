module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Presentation
public import Masullo.PartIII.Chapter4.LubinTateSite

/-! # Reduction of the intrinsic cosimplicial algebra on the first divisor

For Complete III.4.4.1.1, pp. 335–338. The vertex power and its divided
boundary are first handled before reduction. Cancellation there gives the
subdivision law, including collapsed edges. The descended action of the
twisted chart then leaves the underlying reduced modules unchanged.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory Limits SimplexCategory AlgebraicTopology
open Masullo.ADII.Scholze
open scoped TensorProduct Simplicial ChangeOfRings

variable {S O T ι : Type} [CommRing S] [CommRing O] [CommRing T] [Algebra O T]

section Chart

variable (A : SimplexCategory ⥤ CommAlgCat.{0} O) (T : Type) [CommRing T] [Algebra O T]

/-- An action of the chart on degree zero, agreeing on the two ends of an edge. -/
structure Chart where
  base : T →ₐ[O] A.obj ⦋0⦌
  agree : ∀ x, (vertex A ⦋1⦌ 0).hom (base x) = (vertex A ⦋1⦌ 1).hom (base x)

namespace Chart

variable {A T} (c : Chart A T)

private theorem same (n : SimplexCategory) (k : Fin (n.len+1)) (x : T) :
    (vertex A n k).hom (c.base x) = (vertex A n 0).hom (c.base x) := by
  let f : ⦋1⦌ ⟶ n := mkOfLe 0 k (Fin.zero_le _)
  have h (i : Fin 2) : (A.map f).hom ((vertex A ⦋1⦌ i).hom (c.base x)) =
      (vertex A n (f.toOrderHom i)).hom (c.base x) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (A.map_comp _ f).symm) _
  exact (h 1).symm.trans ((congrArg (A.map f).hom (c.agree x).symm).trans (h 0))

/-- The chart action on any simplex via its initial vertex. -/
@[expose] def action (n : SimplexCategory) : T →ₐ[O] A.obj n :=
  (vertex A n 0).hom.comp c.base

/-- The corresponding algebra over the chart. -/
@[expose] def obj (n : SimplexCategory) : CommAlgCat.{0} T :=
  let : Algebra T (A.obj n) := (c.action n).toRingHom.toAlgebra
  CommAlgCat.of T (A.obj n)

/-- The original structure maps, linear over the chart by vertex independence. -/
@[expose] def map {n m : SimplexCategory} (θ : n ⟶ m) : c.obj n ⟶ c.obj m :=
  let : Algebra T (A.obj n) := (c.action n).toRingHom.toAlgebra
  let : Algebra T (A.obj m) := (c.action m).toRingHom.toAlgebra
  CommAlgCat.ofHom {
    toRingHom := (A.map θ).hom.toRingHom
    commutes' := fun x => by
      have h : vertex A n 0 ≫ A.map θ = vertex A m (θ.toOrderHom 0) := (A.map_comp _ _).symm
      exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) (c.base x)).trans
        (c.same m (θ.toOrderHom 0) x) }

/-- The cosimplicial algebra viewed over the chart. -/
@[expose] def diagram : SimplexCategory ⥤ CommAlgCat.{0} T where
  obj := c.obj
  map := c.map
  map_id n := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (A.map_id n)) x)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (A.map_comp f g)) x)

theorem action_zero (x : T) : algebraMap T (c.diagram.obj ⦋0⦌) x = c.base x := by
  change (A.map (const ⦋0⦌ ⦋0⦌ 0)).hom (c.base x) = _
  rw [const_eq_id, A.map_id]
  rfl

private def forget (n : SimplexCategory) :
    ((RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars (algebraMap O T)).obj
      (c.diagram.obj n)) ≅ (RelativeAlgebra.underlying O).obj (A.obj n) :=
  let L := (RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars (algebraMap O T)).obj
    (c.diagram.obj n)
  let e : L ≃ₗ[O] (A.obj n) := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => by
      let y : A.obj n := x
      change c.action n (algebraMap O T a) * y = a • y
      rw [AlgHom.commutes, Algebra.smul_def] }
  e.toModuleIso

/-- Restricting scalars recovers the given cosimplicial modules. -/
private def forgetIso : c.diagram ⋙ RelativeAlgebra.underlying T ⋙
    ModuleCat.restrictScalars (algebraMap O T) ≅ A ⋙ RelativeAlgebra.underlying O :=
  NatIso.ofComponents c.forget (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Chart

end Chart

section Reduction

variable (f : S →+* O) (X : SimplexCategory ⥤ CommAlgCat.{0} S)

/-- The actual termwise scalar extension, as a cosimplicial algebra. -/
@[expose] def reduce : SimplexCategory ⥤ CommAlgCat.{0} O :=
  let : Algebra S O := f.toAlgebra
  X ⋙ htAlgebraBaseChange S O

/-- The map from each simplex to its reduction. -/
@[expose] def red (n : SimplexCategory) : X.obj n →+* (reduce f X).obj n :=
  let : Algebra S O := f.toAlgebra
  (Algebra.TensorProduct.includeRight : X.obj n →ₐ[S] O ⊗[S] X.obj n).toRingHom

private theorem red_map {n m : SimplexCategory} (θ : n ⟶ m) (x : X.obj n) :
    ((reduce f X).map θ).hom (red f X n x) = red f X m ((X.map θ).hom x) := by
  let : Algebra S O := f.toAlgebra
  exact Algebra.TensorProduct.map_tmul (AlgHom.id O O) (X.map θ).hom 1 x

private theorem red_scalar (n : SimplexCategory) (a : S) :
    red f X n (algebraMap S (X.obj n) a) = algebraMap O ((reduce f X).obj n) (f a) := by
  let : Algebra S O := f.toAlgebra
  exact (Algebra.TensorProduct.includeRight : X.obj n →ₐ[S] O ⊗[S] X.obj n).commutes a

private theorem red_smul (n : SimplexCategory) (t : S) (ht : f t = 0) (x : X.obj n) :
    red f X n (t • x) = 0 := by
  rw [Algebra.smul_def, map_mul, red_scalar, ht, map_zero, zero_mul]

private def redIso (n : SimplexCategory) :
    (RelativeAlgebra.underlying O).obj ((reduce f X).obj n) ≅
    (ModuleCat.extendScalars f).obj ((RelativeAlgebra.underlying S).obj (X.obj n)) :=
  let : Algebra S O := f.toAlgebra
  let E := (ModuleCat.restrictScalars f).obj (ModuleCat.of O O)
  have : IsScalarTower S O E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : E ≃ₗ[O] O := LinearEquiv.refl O O
  let e := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl S (X.obj n))
  e.symm.toModuleIso

/-- The reduction of algebras agrees with the original base change of modules. -/
def comparison (c : Chart (reduce f X) T) :
    c.diagram ⋙ RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars (algebraMap O T) ≅
    X ⋙ RelativeAlgebra.underlying S ⋙ ModuleCat.extendScalars f :=
  c.forgetIso ≪≫ NatIso.ofComponents (redIso f X) (by
    intro n m θ
    let : Algebra S O := f.toAlgebra
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change O ⊗[S] X.obj n at x
    induction x using TensorProduct.inductionOn with
    | tmul s x => rfl
    | add a b ha hb => erw [LinearMap.map_add, LinearMap.map_add, ha, hb])

/-- The comparison sends a reduced input to its scalar extension. -/
theorem comparison_red (c : Chart (reduce f X) T) (n : SimplexCategory) (x : X.obj n) :
    (comparison f X c).hom.app n (red f X n x) = (1 : O) ⊗ₜ[S,f] x := by rfl

end Reduction

section Boundary

variable (X : SimplexCategory ⥤ CommAlgCat.{0} S)

private theorem interval {D : Type} [AddCommGroup D] {n : ℕ} (G : Fin (n+1) → D)
    {r s : Fin (n+1)} (h : r ≤ s) :
    (∑ j : Fin n, if r ≤ j.castSucc ∧ j.castSucc < s then G j.succ - G j.castSucc else 0) =
      G s - G r := by
  let p (k : Fin (n+1)) := ∑ j : Fin n, if j.castSucc < k then G j.succ - G j.castSucc else 0
  have hp (k : Fin (n+1)) : p k = G k - G 0 := by
    induction k using Fin.induction with
    | zero => simp only [p, Fin.not_lt_zero, ite_false, Finset.sum_const_zero, sub_self]
    | succ i ih =>
      have hd : p i.succ - p i.castSucc = G i.succ - G i.castSucc := by
        dsimp only [p]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp only [Fin.castSucc_lt_succ, ite_true, lt_self_iff_false, ite_false, sub_zero]
        · intro j _ hj
          apply sub_eq_zero.mpr
          have iff : j.castSucc < i.succ ↔ j.castSucc < i.castSucc := by
            rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, lt_iff_le_and_ne]
            exact ⟨fun h => ⟨h, hj⟩, And.left⟩
          simp only [iff]
        · exact fun h => (h (Finset.mem_univ _)).elim
      rw [← sub_add_cancel (p i.succ) (p i.castSucc), hd, ih, sub_add_sub_cancel]
  rw [← sub_sub_sub_cancel_right (G s) (G r) (G 0), ← hp, ← hp]
  dsimp only [p]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | exact (sub_zero _).symm | exact (sub_self _).symm

-- The algebraic identity on any edge follows from the degree-one boundary.
private theorem edgeBoundary (t : S) (p : ι → X.obj ⦋0⦌) (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    {n : ℕ} (j : Fin n) (x : ι) :
    t • edge X z j x =
      (vertex X ⦋n⦌ j.succ).hom (p x) - (vertex X ⦋n⦌ j.castSucc).hom (p x) := by
  rw [edge, ← map_smul, ← hz, map_sub]
  have h (i : Fin 2) :
      (X.map (mkOfSucc j)).hom ((vertex X ⦋1⦌ i).hom (p x)) =
        (vertex X ⦋n⦌ ((mkOfSucc j).toOrderHom i)).hom (p x) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (X.map_comp _ _).symm) _
  rw [h, h]
  rfl

private theorem subdivision (t : S) (p : ι → X.obj ⦋0⦌) (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (ht : ∀ n, IsSMulRegular (X.obj ⦋n⦌) t)
    {n m : SimplexCategory} (θ : n ⟶ m) (j : Fin n.len) (x : ι) :
    (X.map θ).hom (edge X z j x) = ∑ k : Fin m.len,
      if θ.toOrderHom j.castSucc ≤ k.castSucc ∧ k.castSucc < θ.toOrderHom j.succ
      then edge X z k x else 0 := by
  apply ht m.len
  dsimp only
  rw [← map_smul, edgeBoundary X t p z hz, map_sub, Finset.smul_sum]
  have h (i : Fin (n.len+1)) : (X.map θ).hom ((vertex X n i).hom (p x)) =
      (vertex X m (θ.toOrderHom i)).hom (p x) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (X.map_comp _ _).symm) _
  rw [h, h]
  refine (interval (fun k => (vertex X m k).hom (p x))
    (θ.toOrderHom.monotone (Fin.castSucc_lt_succ (i := j)).le)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact (edgeBoundary X t p z hz i x).symm
  · exact (smul_zero _).symm

end Boundary

section ReadTerms

variable (X : SimplexCategory ⥤ CommAlgCat.{0} S) (E : CochainComplex (ModuleCat.{0} S) ℕ)

/-- Reading a divided boundary in the first two terms gives the difference
of the two vertex maps, in terminal minus initial order. -/
theorem readBoundary (he : E = (alternatingCofaceMapComplex (ModuleCat S)).obj
    (X ⋙ RelativeAlgebra.underlying S)) (t : S)
    (a : (E.extend ComplexShape.embeddingUpNat).X 0) (b : (E.extend ComplexShape.embeddingUpNat).X 1)
    (h : (E.extend ComplexShape.embeddingUpNat).d 0 1 a = t • b) :
    let e := htAlternatingTermIso (X ⋙ RelativeAlgebra.underlying S) E he
    (vertex X ⦋1⦌ 1).hom ((e 0).hom a) - (vertex X ⦋1⦌ 0).hom ((e 0).hom a) =
      t • (show X.obj ⦋1⦌ from (e 1).hom b) := by
  subst E
  let K := (alternatingCofaceMapComplex (ModuleCat S)).obj (X ⋙ RelativeAlgebra.underlying S)
  let i := fun n => K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  have e : K.d 0 1 ((i 0).hom a) = t • (i 1).hom b := by
    rw [K.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
      ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    calc
      _ = (i 1).hom ((i 1).inv (K.d 0 1 ((i 0).hom a))) := (Iso.inv_hom_id_apply _ _).symm
      _ = _ := (congrArg (i 1).hom h).trans (map_smul (i 1).hom.hom t b)
  have d := htTwoFaces X K rfl rfl rfl rfl rfl ((i 0).hom a)
  have h₀ : δ (0 : Fin 2) = const ⦋0⦌ ⦋1⦌ 1 := by decide
  have h₁ : δ (1 : Fin 2) = const ⦋0⦌ ⦋1⦌ 0 := by decide
  rw [h₀, h₁] at d
  exact d.symm.trans e

/-- The edge law survives reduction along the first division factor and change
of the algebra structure to the twisted chart. -/
theorem reducedSubdivision (f : S →+* O) (c : Chart (reduce f X) T)
    (t : S) (p : ι → X.obj ⦋0⦌) (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (ht : ∀ n, IsSMulRegular (X.obj ⦋n⦌) t)
    {n m : SimplexCategory} (θ : n ⟶ m) (j : Fin n.len) (x : ι) :
    let w : ι → c.diagram.obj ⦋1⦌ := fun i => red f X ⦋1⦌ (z i)
    (c.diagram.map θ).hom (edge c.diagram w j x) = ∑ k : Fin m.len,
      if θ.toOrderHom j.castSucc ≤ k.castSucc ∧ k.castSucc < θ.toOrderHom j.succ
      then edge c.diagram w k x else 0 := by
  have h := congrArg (red f X m) (subdivision X t p z hz ht θ j x)
  rw [← red_map, edge, ← red_map, map_sum] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [edge, ← red_map]
    rfl
  · exact map_zero _

/-- An algebra map out of the chart agreeing with the reduced powers on
generators automatically agrees on both ends of every edge. -/
theorem chartOfPowers (f : S →+* O) (P : Algebra.Generators O T ι)
    (t : S) (ht : f t = 0) (p : ι → X.obj ⦋0⦌) (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (g : T →ₐ[O] (reduce f X).obj ⦋0⦌)
    (hg : ∀ i, g (P.val i) = red f X ⦋0⦌ (p i)) :
    ∃ c : Chart (reduce f X) T, c.base = g := by
  let u := fun j => (vertex (reduce f X) ⦋1⦌ j).hom.comp g
  have eq : u 0 = u 1 := by
    have h : (u 0).comp (MvPolynomial.aeval P.val) = (u 1).comp (MvPolynomial.aeval P.val) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, u, hg, vertex, red_map]
      apply Eq.symm
      rw [← sub_eq_zero, ← map_sub]
      exact (congrArg (red f X ⦋1⦌) (hz i)).trans (red_smul f X _ t ht _)
    refine AlgHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := P.aeval_val_surjective x
    exact DFunLike.congr_fun h y
  exact ⟨⟨g, DFunLike.congr_fun eq⟩, rfl⟩

end ReadTerms

section Colimit

private theorem readMap (U V W : SimplexCategory ⥤ CommAlgCat.{0} S)
    (f : U ⟶ V) (s : W = V)
    (K E : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : K = (alternatingCofaceMapComplex (ModuleCat S)).obj (U ⋙ RelativeAlgebra.underlying S))
    (hE : E = (alternatingCofaceMapComplex (ModuleCat S)).obj (W ⋙ RelativeAlgebra.underlying S))
    (A : CommAlgCat.{0} S) (hA : U.obj ⦋0⦌ = A) (h₀ : K.X 0 = ModuleCat.of S A)
    (x : A) :
    let F := alternatingCofaceMapComplex (ModuleCat S)
    let u := eqToHom hK ≫ F.map (Functor.whiskerRight f (RelativeAlgebra.underlying S)) ≫
      eqToHom ((congrArg F.obj (congrArg (· ⋙ RelativeAlgebra.underlying S) s.symm)).trans hE.symm)
    let e := E.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
    (htAlternatingTermIso (W ⋙ RelativeAlgebra.underlying S) E hE 0).hom
      (e.inv (u.f 0 (eqToHom h₀.symm x))) =
        (eqToHom hA.symm ≫ f.app ⦋0⦌ ≫ (eqToHom s.symm).app ⦋0⦌).hom x := by
  subst W E K A
  intro F u e
  rw [htAlternatingTermIso, Iso.trans_hom, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

open NumberField IsDedekindDomain
open scoped Classical

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (R : CommAlgCat.{0} (𝓞 H)) (v : HeightOneSpectrum (𝓞 F))

local notation "S₀" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι S₀
local notation "coord[" U "]" => (fun p : Fin 1 × ↥(U : Finset R) => Subtype.val (Prod.snd p))
local notation "K[" U "]" => RingHom.ker (presentationMap H coord[U])
local notation "A[" U "]" => factorialCompletion M K[U] (presentationMap_ker_mem_h coord[U])

/-- Degree zero of the finite diagram is the corresponding factorial completion. -/
theorem diagramObj (U : Finset R) :
    ((adamsCosimplicialDiagram M R).obj U).obj ⦋0⦌ = CommAlgCat.of S₀ A[U] :=
  (congrArg (fun X => X.obj ⦋0⦌) (adamsCosimplicialDiagram_obj M R U)).trans
    (adamsCosimplicial_obj M R U ⦋0⦌)

private def toVertex (U : Finset R) : CommAlgCat.of S₀ A[U] ⟶ ((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌ :=
  eqToHom (diagramObj M R U).symm ≫ (colimit.ι (adamsCosimplicialDiagram M R) U).app ⦋0⦌ ≫
    (eqToHom (adamsCosimplicialFunctor_obj M R).symm).app ⦋0⦌

private def polyMap (U : Finset R) : P[Fin 1 × U] →+* ((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌ :=
  (toVertex M R U).hom.toRingHom.comp
    ((toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U])).toRingHom.comp
      (algebraMap _ (adamsEnvelope M K[U])))

/-- The power read at the singleton stage of the intrinsic algebra. -/
def power (x : R) : ((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌ :=
  let U : Finset R := {x}
  polyMap M R U (MvPolynomial.X (0, ⟨x, Finset.mem_singleton_self _⟩) ^ v.asIdeal.absNorm)

/-- Reading the singleton power in the intrinsic complex gives its
image under the algebra colimit injection. -/
theorem readPower (x : R) :
    let U : Finset R := {x}
    let p : P[Fin 1 × U] := MvPolynomial.X (0, ⟨x, Finset.mem_singleton_self _⟩) ^ v.asIdeal.absNorm
    let y := toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U])
      (algebraMap _ (adamsEnvelope M K[U]) p)
    let E := (adamsComplexFunctor M).obj R
    let e := E.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
    (htAlternatingTermIso (((adamsCosimplicialFunctor M).obj R) ⋙ RelativeAlgebra.underlying S₀) E
      (adamsComplexFunctor_obj M R) 0).hom
      (e.inv ((adamsComplexFromSet M R U).f 0 (eqToHom (adamsComplexOfSet_X M R U 0).symm y))) =
      power M R v x := by
  intro U p y E e
  rw [adamsComplexFromSet_eq]
  exact readMap _ _ _ (colimit.ι (adamsCosimplicialDiagram M R) U)
    (adamsCosimplicialFunctor_obj M R) (adamsComplexOfSet M R U) E
    ((adamsComplexOfSet_eq M R U).trans (congrArg _ (congrArg
      (· ⋙ RelativeAlgebra.underlying S₀) (adamsCosimplicialDiagram_obj M R U).symm)))
    (adamsComplexFunctor_obj M R) _ (diagramObj M R U) (adamsComplexOfSet_X M R U 0) y

private theorem inclusion {U V : Finset R} (h : U ⟶ V) (p : P[Fin 1 × U]) :
    polyMap M R U p = polyMap M R V (MvPolynomial.rename
      (fun q : Fin 1 × U => (q.1, (⟨q.2.val, leOfHom h q.2.property⟩ : V))) p) := by
  let D := adamsCosimplicialDiagram M R
  let u := eqToHom (diagramObj M R U).symm ≫ (D.map h).app ⦋0⦌ ≫ eqToHom (diagramObj M R V)
  have e : u ≫ toVertex M R V = toVertex M R U := by
    have hh : (D.map h).app ⦋0⦌ ≫ (colimit.ι D V).app ⦋0⦌ = (colimit.ι D U).app ⦋0⦌ :=
      congrArg (fun z => z.app ⦋0⦌) (colimit.w D h)
    dsimp only [u, toVertex]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc ((D.map h).app ⦋0⦌), hh]
  have he := adamsCosimplicialDiagram_map_toFactorialCompletion M R h ⦋0⦌ p
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.symm) _).trans
    (congrArg (toVertex M R V).hom he)

private theorem power_eq (U : Finset R) (x : U) :
    power M R v x.val = polyMap M R U (MvPolynomial.X (0,x) ^ v.asIdeal.absNorm) := by
  let h : ({x.val} : Finset R) ⟶ U := homOfLE (Finset.singleton_subset_iff.mpr x.property)
  rw [power, inclusion M R h, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X]

private theorem polyMap_C (U : Finset R) (s : S₀) :
    polyMap M R U (MvPolynomial.C s) = algebraMap S₀ (((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌) s := by
  change (toVertex M R U).hom
    (toFactorialCompletion M K[U] _ (algebraMap S₀ (adamsEnvelope M K[U]) s)) = _
  rw [AlgHom.commutes, AlgHom.commutes]

-- Any relation gives a fraction in the prime envelope, including a difference of variables.
private theorem envelopeFraction {ι : Type} (K : Ideal P[ι]) (p : P[ι]) (hp : p ∈ K) :
    ∃ y : adamsEnvelope M K, algebraMap P[ι] (adamsEnvelope M K) (polyFrobenius M v _ p) =
      M.divisionFactor v 1 • y := by
  let a := includePrimeLoc M v (ι)
  let t := M.divisionFactor v 1
  have hm : primeFraction M v p ∈ primeEnvelope M v K :=
    Algebra.mem_sInf.mpr fun _ h => h.1 p hp
  let y : adamsEnvelope M K := ⟨a (primeFraction M v p),
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, _, hm, rfl⟩)⟩
  have he : algebraMap P[ι] (adamsEnvelope M K) (polyFrobenius M v _ p) = t • y := by
    rw [Algebra.smul_def]
    apply Subtype.ext
    change algebraMap _ (Localization (allDenoms M (ι))) _ =
      algebraMap P[ι] _ (MvPolynomial.C t) * a (primeFraction M v p)
    rw [← a.commutes, ← a.commutes, ← map_mul]
    congr 1
    rw [primeFraction, Localization.mk_eq_mk', mul_comm]
    exact (IsLocalization.mk'_spec _ (polyFrobenius M v _ p)
      (⟨MvPolynomial.C t, Submonoid.subset_closure ⟨0, rfl⟩⟩ : primeDenoms M v (ι))).symm
  exact ⟨y, he⟩

private theorem fraction (U : Finset R) (p : P[Fin 1 × U]) (hp : p ∈ K[U]) :
    ∃ z : ((adamsCosimplicialFunctor M).obj R).obj ⦋0⦌,
      polyMap M R U (polyFrobenius M v _ p) = M.divisionFactor v 1 • z := by
  obtain ⟨y, he⟩ := envelopeFraction M v K[U] p hp
  let u := (toVertex M R U).hom.comp (toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U]))
  exact ⟨u y, (congrArg u he).trans (map_smul u _ y)⟩

private theorem reducedPowerHom (f : S₀ →+* O) (ht : f (M.divisionFactor v 1) = 0) :
    let X := (adamsCosimplicialFunctor M).obj R
    let B := (reduce f X).obj ⦋0⦌
    ∃ b : R →+* B, (∀ x, b x = red f X ⦋0⦌ (power M R v x)) ∧
      ∀ u : 𝓞 H, b (algebraMap (𝓞 H) R u) = algebraMap O B
        (f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u))) := by
  intro X B
  let b : R → B := fun x => red f X ⦋0⦌ (power M R v x)
  let q (U : Finset R) := ((red f X ⦋0⦌).comp (polyMap M R U)).comp
    (polyFrobenius M v (Fin 1 × U))
  have hq (U : Finset R) (p : P[Fin 1 × U]) (x : R) (hx : x ∈ U)
      (e : presentationMap H coord[U] p = x) : q U p = b x := by
    let y : U := ⟨x,hx⟩
    let a : P[Fin 1 × U] := MvPolynomial.X (0,y)
    have ha : presentationMap H coord[U] a = x := by
      simp only [a, presentationMap, MvPolynomial.eval₂Hom_X']
      rfl
    have hm : p - a ∈ K[U] := by rw [RingHom.mem_ker, map_sub, e, ha, sub_self]
    obtain ⟨z, hz⟩ := fraction M R v U _ hm
    have hr : q U (p - a) = 0 :=
      (congrArg (red f X ⦋0⦌) hz).trans (red_smul f X _ _ ht z)
    rw [map_sub, sub_eq_zero] at hr
    refine hr.trans ?_
    have he : polyFrobenius M v _ a = a ^ v.asIdeal.absNorm := by
      simp only [a, polyFrobenius, MvPolynomial.eval₂Hom_X']
    exact (congrArg (red f X ⦋0⦌) ((congrArg (polyMap M R U) he).trans
      (power_eq M R v U y).symm))
  have hb (u : 𝓞 H) : b (algebraMap (𝓞 H) R u) = algebraMap O B
      (f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u))) := by
    let U : Finset R := {algebraMap (𝓞 H) R u}
    have he : presentationMap H coord[U] (MvPolynomial.C (PowerSeries.C u)) =
        algebraMap (𝓞 H) R u := by
      simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        PowerSeries.constantCoeff_C]
    rw [← hq U _ _ (Finset.mem_singleton_self _) he]
    simp only [q, RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_C,
      IntegralModel.globalFrobenius_C]
    rw [polyMap_C]
    exact red_scalar f X ⦋0⦌ _
  have ha (x y : R) : b (x+y) = b x + b y := by
    let U : Finset R := {x,y,x+y}
    have hx : x ∈ U := by simp [U]
    have hy : y ∈ U := by simp [U]
    let r : U → P[Fin 1 × U] := fun z => MvPolynomial.X (0,z)
    have h (z : U) : presentationMap H coord[U] (r z) = z.val := by
      simp only [r, presentationMap, MvPolynomial.eval₂Hom_X']
    rw [← hq U _ _ (show x+y ∈ U by simp [U])
      ((map_add _ (r ⟨x,hx⟩) (r ⟨y,hy⟩)).trans (congrArg₂ (· + ·) (h _) (h _))),
      map_add, hq U _ _ hx (h _), hq U _ _ hy (h _)]
  have hm (x y : R) : b (x*y) = b x * b y := by
    let U : Finset R := {x,y,x*y}
    have hx : x ∈ U := by simp [U]
    have hy : y ∈ U := by simp [U]
    let r : U → P[Fin 1 × U] := fun z => MvPolynomial.X (0,z)
    have h (z : U) : presentationMap H coord[U] (r z) = z.val := by
      simp only [r, presentationMap, MvPolynomial.eval₂Hom_X']
    rw [← hq U _ _ (show x*y ∈ U by simp [U])
      ((map_mul _ (r ⟨x,hx⟩) (r ⟨y,hy⟩)).trans (congrArg₂ (· * ·) (h _) (h _))),
      map_mul, hq U _ _ hx (h _), hq U _ _ hy (h _)]
  exact ⟨{ toFun := b
           map_add' := ha
           map_mul' := hm
           map_one' := by simpa only [map_one] using hb 1
           map_zero' := by simpa only [map_zero] using hb 0 }, fun _ => rfl, hb⟩

/-- Coordinates at a single finite vertex, before reduction or passage to
the filtered colimit. -/
@[expose] def stagePower (U : Finset R) (x : U) :
    ((adamsCosimplicialDiagram M R).obj U).obj ⦋0⦌ :=
  (eqToHom (diagramObj M R U).symm).hom
      (toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U])
        (algebraMap P[Fin 1 × U] (adamsEnvelope M K[U]) (MvPolynomial.X (0,x) ^ v.asIdeal.absNorm)))

/-- Enlarging the generating set preserves each power. -/
theorem stagePower_map {U V : Finset R} (h : U ⟶ V) (x : U) :
    (((adamsCosimplicialDiagram M R).map h).app ⦋0⦌).hom (stagePower M R v U x) =
      stagePower M R v V ⟨x.val, leOfHom h x.property⟩ := by
  let p : P[Fin 1 × U] := MvPolynomial.X (0,x) ^ v.asIdeal.absNorm
  have he := adamsCosimplicialDiagram_map_toFactorialCompletion M R h ⦋0⦌ p
  simp only [p, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at he
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (diagramObj M R V))).1
  refine he.trans ?_
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (eqToHom_trans (diagramObj M R V).symm (diagramObj M R V))) _).symm

/-- At the colimit the finite powers agree with the singleton representatives. -/
theorem stagePower_inc (U : Finset R) (x : U) :
    (((colimit.ι (adamsCosimplicialDiagram M R) U) ≫
      eqToHom (adamsCosimplicialFunctor_obj M R).symm).app ⦋0⦌).hom
      (stagePower M R v U x) = power M R v x.val :=
  (power_eq M R v U x).symm

private theorem stageTransport {X Y : SimplexCategory ⥤ CommAlgCat.{0} S₀}
    {A B : CommAlgCat.{0} S₀} (h : X = Y) (h₀ : Y.obj ⦋0⦌ = A) (h₁ : Y.obj ⦋1⦌ = B)
    (k : Fin 2) :
    eqToHom ((congrArg (fun W => W.obj ⦋0⦌) h).trans h₀).symm ≫ vertex X ⦋1⦌ k ≫
      eqToHom ((congrArg (fun W => W.obj ⦋1⦌) h).trans h₁) =
    eqToHom h₀.symm ≫ vertex Y ⦋1⦌ k ≫ eqToHom h₁ := by
  subst X
  rfl

private theorem stageEdges (U : Finset R) :
    let X := (adamsCosimplicialDiagram M R).obj U
    ∃ z : U → X.obj ⦋1⦌, ∀ i,
      (vertex X ⦋1⦌ 1).hom (stagePower M R v U i) -
      (vertex X ⦋1⦌ 0).hom (stagePower M R v U i) = M.divisionFactor v 1 • z i := by
  intro X
  suffices ∀ i : U, ∃ a : X.obj ⦋1⦌,
      (vertex X ⦋1⦌ 1).hom (stagePower M R v U i) -
      (vertex X ⦋1⦌ 0).hom (stagePower M R v U i) = M.divisionFactor v 1 • a from
    Classical.axiomOfChoice this
  intro i
  let u := fun p : Fin 2 × U => p.2.val
  let J := RingHom.ker (presentationMap H u)
  let p : P[Fin 1 × U] := MvPolynomial.X (0,i) ^ v.asIdeal.absNorm
  let a := toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U])
    (algebraMap P[Fin 1 × U] (adamsEnvelope M K[U]) p)
  have hr : MvPolynomial.X (1,i) - MvPolynomial.X (0,i) ∈ J := by
    simp only [J, RingHom.mem_ker, presentationMap, map_sub, MvPolynomial.eval₂Hom_X', u, sub_self]
  obtain ⟨z, hz⟩ := envelopeFraction M v J _ hr
  let toJ := toFactorialCompletion M J (presentationMap_ker_mem_h u)
  let e := eqToHom ((congrArg (fun W => W.obj ⦋1⦌) (adamsCosimplicialDiagram_obj M R U)).trans
    (adamsCosimplicial_obj M R U ⦋1⦌))
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso e).2 (toJ z)
  refine ⟨b, (ConcreteCategory.bijective_of_isIso e).1 ?_⟩
  have hδ (k : Fin 2) :
      e.hom ((vertex X ⦋1⦌ k).hom (stagePower M R v U i)) =
        toJ (algebraMap P[Fin 2 × U] (adamsEnvelope M J) (MvPolynomial.X (k,i) ^ v.asIdeal.absNorm)) := by
    have h := adamsCosimplicial_map_toFactorialCompletion M R U (const ⦋0⦌ ⦋1⦌ k) p
    simp only [p, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at h
    have hh := stageTransport (adamsCosimplicialDiagram_obj M R U)
      (adamsCosimplicial_obj M R U ⦋0⦌) (adamsCosimplicial_obj M R U ⦋1⦌) k
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh) a).trans h
  change e.hom _ = e.hom _
  rw [map_sub, hδ, hδ, map_smul, show e.hom b = _ from hb]
  have ht := congrArg toJ hz
  simp only [map_sub, map_smul, polyFrobenius, MvPolynomial.eval₂Hom_X'] at ht
  exact ht

private theorem stagePowerHom (U : Finset R) (hs : Function.Surjective (presentationMap H coord[U]))
    (f : S₀ →+* O) (ht : f (M.divisionFactor v 1) = 0) :
    let X := (adamsCosimplicialDiagram M R).obj U
    let B := (reduce f X).obj ⦋0⦌
    ∃ b : R →+* B, (∀ i : U, b i.val = red f X ⦋0⦌ (stagePower M R v U i)) ∧
      ∀ u : 𝓞 H, b (algebraMap (𝓞 H) R u) = algebraMap O B
        (f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u))) := by
  intro X B
  let a := (eqToHom (diagramObj M R U).symm).hom.comp
    (toFactorialCompletion M K[U] (presentationMap_ker_mem_h coord[U]))
  let r := (red f X ⦋0⦌).comp (a.toRingHom.comp (algebraMap P[Fin 1 × U] (adamsEnvelope M K[U])))
  let q := r.comp (polyFrobenius M v (Fin 1 × U))
  have hq : K[U] ≤ RingHom.ker q := by
    intro p hp
    obtain ⟨z, hz⟩ := envelopeFraction M v K[U] p hp
    exact (congrArg (red f X ⦋0⦌) ((congrArg a hz).trans (map_smul a _ z))).trans
      (red_smul f X _ _ ht (a z))
  let b := RingHom.liftOfSurjective (presentationMap H coord[U]) hs ⟨q, hq⟩
  have hb (p) : b (presentationMap H coord[U] p) = q p := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨b, fun i => ?_, fun u => ?_⟩
  · have h := hb (MvPolynomial.X (0,i))
    simp only [presentationMap, MvPolynomial.eval₂Hom_X', q, RingHom.comp_apply,
      polyFrobenius] at h
    exact h
  · have h := hb (MvPolynomial.C (PowerSeries.C u))
    simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C,
      q, polyFrobenius, IntegralModel.globalFrobenius_C] at h
    refine h.trans ?_
    let t := PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u)
    exact (congrArg (red f X ⦋0⦌) (a.commutes t)).trans (red_scalar f X ⦋0⦌ t)

end Colimit

section TwistedChart

variable {B J R A : Type} [CommRing B] [CommRing J] [CommRing R] [CommRing A]
    [Algebra B J] [Algebra B R] [Algebra O A] [Algebra O (J ⊗[B] R)]

private theorem tensorGenerators (e : J ≃+* O)
    (he : ∀ a, algebraMap O (J ⊗[B] R) a = e.symm a ⊗ₜ[B] 1) :
    ∃ P : Algebra.Generators O (J ⊗[B] R) R, ∀ x, P.val x = (1 : J) ⊗ₜ[B] x := by
  let y := fun x : R => (1 : J) ⊗ₜ[B] x
  suffices Function.Surjective (MvPolynomial.aeval (R := O) y) from
    ⟨Algebra.Generators.ofSurjective y this, fun _ => rfl⟩
  intro t
  induction t using TensorProduct.inductionOn with
  | add _ _ h k =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨z, rfl⟩ := k
    exact ⟨_, map_add _ x z⟩
  | tmul a x =>
    refine ⟨MvPolynomial.C (e a) * MvPolynomial.X x, ?_⟩
    rw [map_mul, MvPolynomial.aeval_C, he, RingEquiv.symm_apply_apply, MvPolynomial.aeval_X]
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])

private theorem tensorMap (e : J ≃+* O)
    (he : ∀ a, algebraMap O (J ⊗[B] R) a = e.symm a ⊗ₜ[B] 1)
    (b : R →+* A) (hb : ∀ u : B, b (algebraMap B R u) = algebraMap O A (e (algebraMap B J u))) :
    ∃ g : J ⊗[B] R →ₐ[O] A, ∀ x, g ((1 : J) ⊗ₜ[B] x) = b x := by
  let k := (algebraMap O A).comp e.toRingHom
  let : Algebra B A := (k.comp (algebraMap B J)).toAlgebra
  let j : J →ₐ[B] A := { __ := k, commutes' := fun _ => rfl }
  let r : R →ₐ[B] A := { __ := b, commutes' := hb }
  let u := Algebra.TensorProduct.lift j r (fun _ _ => Commute.all _ _)
  have h (a) : u (algebraMap O (J ⊗[B] R) a) = algebraMap O A a := by
    rw [he, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact congrArg (algebraMap O A) (e.apply_symm_apply a)
  refine ⟨{ toRingHom := u.toRingHom, commutes' := h }, fun x => ?_⟩
  change u _ = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

open NumberField IsDedekindDomain

/-- Paper: Complete III.4.4.1.1, pp. 335–337. Use every element of R as a
generator in the filtered colimit. The Q-th powers respect the presentation
relations after reduction because their twisted evaluations are multiples of t. -/
theorem twistedData {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (R : CommAlgCat.{0} (𝓞 H)) (v : HeightOneSpectrum (𝓞 F))
    (f : PowerSeries (𝓞 H) →+* O) (ht : f (M.divisionFactor v 1) = 0)
    (J : Type) [CommRing J] [Algebra (𝓞 H) J] (e : J ≃+* O)
    (hb : ∀ u : 𝓞 H, e (algebraMap (𝓞 H) J u) =
      f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u)))
    [Algebra O (J ⊗[𝓞 H] R)]
    (he : ∀ a, algebraMap O (J ⊗[𝓞 H] R) a = e.symm a ⊗ₜ[𝓞 H] 1) :
    let X := (adamsCosimplicialFunctor M).obj R
    ∃ (P : Algebra.Generators O (J ⊗[𝓞 H] R) R)
      (u : J ⊗[𝓞 H] R →ₐ[O] (reduce f X).obj ⦋0⦌),
      (∀ x, P.val x = (1 : J) ⊗ₜ[𝓞 H] x) ∧
      ∀ x, u (P.val x) = red f X ⦋0⦌ (power M R v x) := by
  obtain ⟨P, hp⟩ := tensorGenerators e he
  obtain ⟨b, hx, hc⟩ := reducedPowerHom M R v f ht
  obtain ⟨u, hu⟩ := tensorMap e he b (fun a => by rw [hc, hb])
  exact ⟨P, u, hp, fun x => by rw [hp, hu, hx]⟩

private theorem finiteTensorGenerators (e : J ≃+* O)
    (he : ∀ a, algebraMap O (J ⊗[B] R) a = e.symm a ⊗ₜ[B] 1)
    (U : Finset R) (hU : Algebra.adjoin B (U : Set R) = ⊤) :
    ∃ P : Algebra.Generators O (J ⊗[B] R) U, ∀ x : U, P.val x = (1 : J) ⊗ₜ[B] x.val := by
  let y := fun x : U => (1 : J) ⊗ₜ[B] x.val
  let L := Algebra.adjoin O (Set.range y)
  let j := (Algebra.TensorProduct.includeRight : R →ₐ[B] J ⊗[B] R)
  have hj (x : R) : j x ∈ L := by
    have hx : x ∈ Algebra.adjoin B (U : Set R) := by rw [hU]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact Algebra.subset_adjoin ⟨⟨x,h⟩, rfl⟩
    | algebraMap a =>
      have ha := L.algebraMap_mem (e (algebraMap B J a))
      rw [he, RingEquiv.symm_apply_apply] at ha
      rw [j.commutes]
      exact ha
    | add x z _ _ hx hz => rw [map_add]; exact L.add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact L.mul_mem hx hz
  suffices Function.Surjective (MvPolynomial.aeval (R := O) y) from
    ⟨Algebra.Generators.ofSurjective y this, fun _ => rfl⟩
  intro t
  suffices t ∈ L by
    rw [show L = (MvPolynomial.aeval (R := O) y).range from
      Algebra.adjoin_range_eq_range_aeval O y] at this
    exact this
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => exact L.add_mem h k
  | tmul a x =>
    have hx := L.mul_mem (L.algebraMap_mem (e a)) (hj x)
    rw [he, RingEquiv.symm_apply_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hx
    exact hx

/-- Paper: Complete III.4.4.1.1, p. 337. At a generating finite subset, the
powers descend through the relations and define a chart on all simplices.
The last coordinate data before reduction are the divided boundaries. -/
theorem twistedStage {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (R : CommAlgCat.{0} (𝓞 H)) (v : HeightOneSpectrum (𝓞 F))
    (f : PowerSeries (𝓞 H) →+* O) (ht : f (M.divisionFactor v 1) = 0)
    (J : Type) [CommRing J] [Algebra (𝓞 H) J] (e : J ≃+* O)
    (hb : ∀ u : 𝓞 H, e (algebraMap (𝓞 H) J u) =
      f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) u)))
    [Algebra O (J ⊗[𝓞 H] R)]
    (he : ∀ a, algebraMap O (J ⊗[𝓞 H] R) a = e.symm a ⊗ₜ[𝓞 H] 1)
    (U : Finset R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤)
    (hu : Function.Surjective (presentationMap H (fun p : Fin 1 × U => p.2.val))) :
    let X := (adamsCosimplicialDiagram M R).obj U
    ∃ (P : Algebra.Generators O (J ⊗[𝓞 H] R) U) (a : Chart (reduce f X) (J ⊗[𝓞 H] R))
      (z : U → X.obj ⦋1⦌),
      (∀ i : U, P.val i = (1 : J) ⊗ₜ[𝓞 H] i.val) ∧
      (∀ i, a.base (P.val i) = red f X ⦋0⦌ (stagePower M R v U i)) ∧
      ∀ i : U, (vertex X ⦋1⦌ 1).hom (stagePower M R v U i) -
        (vertex X ⦋1⦌ 0).hom (stagePower M R v U i) = M.divisionFactor v 1 • z i := by
  intro X
  obtain ⟨P, hp⟩ := finiteTensorGenerators e he U hU
  obtain ⟨b, hx, hc⟩ := stagePowerHom M R v U hu f ht
  obtain ⟨u, hu'⟩ := tensorMap e he b (fun a => by rw [hc, hb])
  obtain ⟨z, hz⟩ := stageEdges M R v U
  have h (i : U) : u (P.val i) = red f X ⦋0⦌ (stagePower M R v U i) := by
    rw [hp, hu', hx]
  obtain ⟨a, ha⟩ := chartOfPowers X f P _ ht (stagePower M R v U) z hz u h
  exact ⟨P, a, z, hp, ha.symm ▸ h, hz⟩

end TwistedChart

end Masullo.ADIII.HTPresentation
