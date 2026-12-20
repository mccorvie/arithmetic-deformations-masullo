module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Generators
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import StacksFrontier.AlgebraicGeometry.Etale.TopologicalProperties.RelativeFrobenius
import StacksFrontier.RingTheory.DividedPowers.Extend.Existence
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Frobenius_Imports

/-! # Frobenius scalars on the ordinary diagonal modulo `p`

Complete II.3.7.1.4, pp. 205–206. To multiply cochains by a function on a chart,
lift it to the polynomial presentation and take its `p`-th power. The divided power
ideal has zero Frobenius modulo `p`, so the action is independent of the lift.
It commutes with substitutions, including all cofaces. Passing to cohomology gives
the scalar action for the étale base change map.

For a map of presentations over an étale ring map `R → S`, the relative Frobenius
is an isomorphism. Use it to lift the target generators to the degree-zero
envelope of the source, reduced modulo `p` and extended to `S`. This supplies
a divided power map going back, preserving scalars and compatible with the
closed fibre. The coproduct property of the divided power presentations extends
the lift to every diagonal degree. Interpolation gives the two cochain homotopies,
and flat scalar extension identifies the resulting cohomology map with base change.
-/

noncomputable section

namespace Masullo.PartII.Chapter3.EtaleRestriction.Fractions
open CategoryTheory CategoryTheory.Limits ADIV AllOrders AlgebraicTopology
open Masullo.PartII.Chapter2 AlgebraicGeometry
open scoped TensorProduct

universe u

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : C)

private def applyEnd : CategoryTheory.End X →+* CategoryTheory.End (F.obj X) where
  toFun t := .of (F.map t.asHom)
  map_one' := CategoryTheory.End.ext (F.map_id _)
  map_mul' a b := CategoryTheory.End.ext (F.map_comp b.asHom a.asHom)
  map_zero' := CategoryTheory.End.ext (F.map_zero _ _)
  map_add' _ _ := CategoryTheory.End.ext F.map_add

end

section
variable {A : Type u} [CommRing A] (p : Nat.Primes)
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))

private theorem qzero (L : ModuleCat.{u} A) (x : (Q).obj L) : p.val • x = 0 := by
  let B := A ⧸ (Iₚ)
  have hz : (p.val : B) = 0 := (map_natCast (Ideal.Quotient.mk (Iₚ)) p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let T := (ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ))).obj L
  change p.val • (show T from x) = 0
  rw [← Nat.cast_smul_eq_nsmul B, hz, zero_smul]

private def mulEnd (A : Type u) [CommRing A] (B : Type u) [CommRing B] [Algebra A B] :
    B →+* CategoryTheory.End (ModuleCat.of A B) where
  toFun b := .of (ModuleCat.ofHom (LinearMap.mul A B b))
  map_one' := CategoryTheory.End.ext (ModuleCat.hom_ext (LinearMap.ext fun x => one_mul x))
  map_mul' x y := CategoryTheory.End.ext (ModuleCat.hom_ext (LinearMap.ext fun z => mul_assoc x y z))
  map_zero' := CategoryTheory.End.ext (ModuleCat.hom_ext (LinearMap.ext fun x => zero_mul x))
  map_add' a b := CategoryTheory.End.ext (ModuleCat.hom_ext (LinearMap.ext fun x => add_mul a b x))

private theorem pEnd (L : ModuleCat.{u} A) :
    (p.val : CategoryTheory.End ((Q).obj L)) = 0 := by
  rw [← nsmul_one (A := CategoryTheory.End ((Q).obj L))]
  apply CategoryTheory.End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (p.val • (𝟙 _ : (Q).obj L ⟶ _)).hom x = 0
  rw [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact qzero p L x

variable (A)
private def act (B : Type u) [CommRing B] [Algebra A B] :
    B ⧸ Ideal.span {(p.val : B)} →+* CategoryTheory.End ((Q).obj (ModuleCat.of A B)) :=
  letI : (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk (Iₚ))).Additive :=
    (ModuleCat.extendRestrictScalarsAdj _).left_adjoint_additive
  let t := (applyEnd (Q) (ModuleCat.of A B)).comp (mulEnd A B)
  Ideal.Quotient.lift _ t (by
    suffices Ideal.span {(p.val : B)} ≤ RingHom.ker t from fun _ hx => this hx
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
    exact pEnd p (ModuleCat.of A B))

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : AllOrders.Presentation G R σ)
  (p : Nat.Primes)

-- This also works if the quotient is the zero ring.
private def powPrime (B : Type u) [CommRing B] : B →+* B ⧸ Ideal.span {(p.val : B)} where
  toFun x := Ideal.Quotient.mk _ (x ^ p.val)
  map_zero' := by rw [zero_pow p.property.ne_zero, map_zero]
  map_one' := by rw [one_pow, map_one]
  map_mul' a b := by rw [mul_pow, map_mul]
  map_add' a b := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq p.property a b
    have h : Ideal.Quotient.mk (Ideal.span {(p.val : B)}) (p.val : B) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hr, map_add, map_add, map_mul, map_mul, map_mul, h, zero_mul, zero_mul, zero_mul, add_zero]

private def intoPD : MvPolynomial σ A →+* U.pdEnvelope.object :=
  U.pdEnvelope.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I))

private theorem kernel : RingHom.ker U.eval ≤ RingHom.ker ((powPrime p _).comp (intoPD U)) := by
  intro x hx
  have : Fact p.val.Prime := ⟨p.property⟩
  have h : intoPD U x ∈ U.pdEnvelope.object.ideal := by
    apply U.pdEnvelope.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    exact RingHom.mem_ker.mpr ((U.baseEval_map x).trans (RingHom.mem_ker.mp hx))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (PrimeComparison.dp_pow_mem_prime (p := p.val) U.pdEnvelope.object.dividedPowers h)

private def frob : R →+* U.pdEnvelope.object ⧸ Ideal.span {(p.val : U.pdEnvelope.object)} :=
  RingHom.liftOfSurjective U.eval U.eval_surjective ⟨_, kernel U p⟩

private theorem frob_apply (x : MvPolynomial σ A) :
    frob U p (U.eval x) = Ideal.Quotient.mk _ (intoPD U x ^ p.val) :=
  RingHom.liftOfSurjective_comp_apply U.eval U.eval_surjective ⟨_, kernel U p⟩ x

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalized G) (k : Choice)
  (p : Nat.Primes)
local notation "P" i:arg => Generators.presentation (chartGenerators f (Prod.fst i))
  (SimplexCategory.len (Prod.snd i))
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))

private def scalar (i : Chart f × SimplexCategory) :
    i.1.U.left.unop →+* CategoryTheory.End ((Q).obj (diagonal f i)) :=
  letI : Algebra A (P i).pdEnvelope.object :=
    ((P i).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
  (act A p (P i).pdEnvelope.object).comp (frob (P i) p)

private theorem scalar_apply (i : Chart f × SimplexCategory)
    (x : MvPolynomial (Fin (i.2.len + 1) × ↥(chartGenerators f i.1).elems) A) :
    letI : Algebra A (P i).pdEnvelope.object :=
      ((P i).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
    (scalar f p i ((P i).eval x)).asHom =
      (Q).map (mulEnd A _ (intoPD (P i) x ^ p.val)).asHom := by
  let : Algebra A (P i).pdEnvelope.object :=
    ((P i).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
  exact congrArg (fun z => (act A p (P i).pdEnvelope.object z).asHom) (frob_apply (P i) p x)

private theorem scalar_natural {i j : Chart f × SimplexCategory} (g : i ⟶ j)
    (r : i.1.U.left.unop) :
    (scalar f p i r).asHom ≫ (Q).map (diagonalMap f g) =
      (Q).map (diagonalMap f g) ≫ (scalar f p j (g.1.base.left.unop r)).asHom := by
  let t := renameDiagonal f g
  obtain ⟨x, rfl⟩ := (P i).eval_surjective r
  have h : g.1.base.left.unop ((P i).eval x) = (P j).eval (t.hom x) :=
    (Chart.evaluation_substitute g.1 g.2 x).symm
  have ht : t.pdMap (intoPD (P i) x) = intoPD (P j) (t.hom x) :=
    (RingHom.congr_fun t.pdMap_comp_algebraMap _).trans
      (congrArg (P j).pdEnvelope.algebraMap.toRingHom (t.reducedHom_map x))
  rw [h, scalar_apply, scalar_apply]
  refine ((Q).map_comp (X := diagonal f i) (Y := diagonal f i) (Z := diagonal f j) _
      (diagonalMap f g)).symm.trans (Eq.trans ?_
      ((Q).map_comp (X := diagonal f i) (Y := diagonal f j) (Z := diagonal f j) (diagonalMap f g) _))
  apply congrArg (Q).map
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (map_mul t.pdMap _ _).trans (congrArg (· * t.pdMap z) ((map_pow t.pdMap _ _).trans
    (congrArg (· ^ p.val) ht)))

end

section
variable {A : Type u} [CommRing A] {D : Type (u+1)} [Category.{u} D]

-- Evaluate cohomology objectwise before applying the Frobenius action.
private def collect_iso (F : D ⥤ CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    F ⋙ HomologicalComplex.homologyFunctor _ _ i ≅ (collect F).homology i :=
  let S := (collect F).sc i
  let ev := evaluation D (ModuleCat.{u} A)
  NatIso.ofComponents (fun c => S.mapHomologyIso (ev.obj c)) fun {c d} g => by
    have h := ShortComplex.homologyMap_mapNatTrans S (ev.map g)
    rw [← Category.assoc] at h
    exact (Iso.eq_comp_inv _).mp h

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalized G) (k : Choice)
  (p : Nat.Primes) (i : ℕ)
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))
local notation "Δ" => Functor.curry.obj (diagonals f N k ⋙ Q)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "H" => (Alt) ⋙ HomologicalComplex.homologyFunctor _ _ i

-- All cofaces and codegeneracies are linear over the same chart ring.
private def scalarCosimp (C : Chart f) :
    C.U.left.unop →+* CategoryTheory.End ((Δ).obj C) where
  toFun x := .of
    { app := fun n => (scalar f p (C,n) x).asHom
      naturality := fun {m n} θ => (scalar_natural f p
        (i := (C,m)) (j := (C,n)) (𝟙 C, θ) x).symm }
  map_one' := CategoryTheory.End.ext (NatTrans.ext (funext fun n =>
    congrArg CategoryTheory.End.asHom (map_one (scalar f p (C,n)))))
  map_zero' := CategoryTheory.End.ext (NatTrans.ext (funext fun n =>
    congrArg CategoryTheory.End.asHom (map_zero (scalar f p (C,n)))))
  map_mul' x y := CategoryTheory.End.ext (NatTrans.ext (funext fun n =>
    congrArg CategoryTheory.End.asHom (map_mul (scalar f p (C,n)) x y)))
  map_add' x y := CategoryTheory.End.ext (NatTrans.ext (funext fun n =>
    congrArg CategoryTheory.End.asHom (map_add (scalar f p (C,n)) x y)))

private theorem scalarCosimp_natural {C D : Chart f} (g : C ⟶ D) (x : C.U.left.unop) :
    (scalarCosimp f N k p C x).asHom ≫ (Δ).map g =
      (Δ).map g ≫ (scalarCosimp f N k p D (g.base.left.unop x)).asHom :=
  NatTrans.ext (funext fun n => scalar_natural f p (i := (C,n)) (j := (D,n)) (g, 𝟙 n) x)

private def scalarCoh (C : Chart f) :
    C.U.left.unop →+* CategoryTheory.End ((H).obj ((Δ).obj C)) :=
  letI : (alternatingCofaceMapComplex (ModuleCat.{u} A)).Additive := { }
  (applyEnd (H) _).comp (scalarCosimp f N k p C)

private theorem scalarCoh_natural {C D : Chart f} (g : C ⟶ D) (x : C.U.left.unop) :
    (scalarCoh f N k p i C x).asHom ≫ (H).map ((Δ).map g) =
      (H).map ((Δ).map g) ≫ (scalarCoh f N k p i D (g.base.left.unop x)).asHom :=
  ((H).map_comp _ _).symm.trans ((congrArg (H).map
    (scalarCosimp_natural f N k p g x)).trans ((H).map_comp _ _))

private def cohomology : Chart f ⥤ ModuleCat.{u} A := (Δ) ⋙ H

-- The remaining comparison can be made directly on nonnegative cochains.
private def cohomologyIso :
    cohomology f N k p i ≅ (pdCochains f N k p).homology (i : ℤ) :=
  let E := ComplexShape.embeddingUpNat
  let F := (Δ) ⋙ (Alt)
  let j : F ⋙ E.extendFunctor _ ⋙ HomologicalComplex.homologyFunctor _ _ (i : ℤ) ≅
      cohomology f N k p i :=
    NatIso.ofComponents (fun C => (F.obj C).extendHomologyIso E (j := i) rfl) fun g =>
      HomologicalComplex.extendHomologyIso_hom_naturality (F.map g) E (j := i) rfl
  j.symm ≪≫ collect_iso (F ⋙ E.extendFunctor _) (i : ℤ)

private theorem negative (j : ℤ) (hj : j < 0) (C : Chart f) :
    IsZero (((pdCochains f N k p).homology j).obj C) := by
  let E := ComplexShape.embeddingUpNat
  let F := (Δ) ⋙ (Alt)
  apply ((collect_iso (F ⋙ E.extendFunctor _) j).app C).isZero_iff.mp
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  exact HomologicalComplex.extend_exactAt (F.obj C) E j
    (fun n => ne_of_gt (lt_of_lt_of_le hj (Int.natCast_nonneg n)))

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

-- The coordinate ring varies with the chart.
private structure ChartAction (H : Chart f ⥤ ModuleCat.{u} A) where
  act : ∀ C, Module C.U.left.unop (H.obj C)
  semilinear : ∀ {C D : Chart f} (g : C ⟶ D) (x : C.U.left.unop) (m : H.obj C),
    letI := act C
    letI := act D
    H.map g (x • m) = g.base.left.unop x • H.map g m

variable [Smooth f] (N : Normalized G) (k : Choice) (p : Nat.Primes) (i : ℕ)

@[instance_reducible] private def moduleOfAction {R : Type u} [CommRing R] {M : ModuleCat.{u} A}
    (ρ : R →+* CategoryTheory.End M) : Module R M :=
  Module.compHom M (R := Module.End A M) ((ModuleCat.endRingEquiv M).toRingHom.comp ρ)

private def action : ChartAction (cohomology f N k p i) where
  act C := moduleOfAction (M := (cohomology f N k p i).obj C) (scalarCoh f N k p i C)
  semilinear g x m := ConcreteCategory.congr_hom (scalarCoh_natural f N k p i g x) m
end

namespace ChartAction
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {H : Chart f ⥤ ModuleCat.{u} A} (T : ChartAction H) {C D E : Chart f}

private def baseChange (g : C ⟶ D) :
    letI := g.base.left.unop.hom.toAlgebra
    letI := T.act C
    letI := T.act D
    D.U.left.unop ⊗[C.U.left.unop] H.obj C →ₗ[D.U.left.unop] H.obj D :=
  letI := g.base.left.unop.hom.toAlgebra
  letI := T.act C
  letI := T.act D
  letI := Module.compHom (H.obj D) g.base.left.unop.hom
  letI : IsScalarTower C.U.left.unop D.U.left.unop (H.obj D) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange D.U.left.unop
    { toFun := H.map g
      map_add' := map_add (H.map g).hom
      map_smul' := T.semilinear g }

private theorem baseChange_apply (g : C ⟶ D) (x : D.U.left.unop) (m : H.obj C) :
    letI := g.base.left.unop.hom.toAlgebra
    letI := T.act C
    letI := T.act D
    T.baseChange g (x ⊗ₜ[C.U.left.unop] m) = x • H.map g m := rfl

private theorem natural (g : C ⟶ D) (u : D ⟶ E) (x : D.U.left.unop) (m : H.obj C) :
    letI := g.base.left.unop.hom.toAlgebra
    letI := (g ≫ u).base.left.unop.hom.toAlgebra
    letI := T.act C
    H.map u (T.baseChange g (x ⊗ₜ[C.U.left.unop] m)) =
      T.baseChange (g ≫ u) ((u.base.left.unop x) ⊗ₜ[C.U.left.unop] m) := by
  rw [baseChange_apply, baseChange_apply, T.semilinear, H.map_comp]
  rfl

end ChartAction

section
variable {A R B : Type u} [CommRing A] [CommRing R] [CommRing B] [Algebra A B] (p : Nat.Primes)
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Jₚ" => Ideal.span {((Subtype.val p : ℕ) : B)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))

private def quotientTensor : B ⧸ (Jₚ) ≃+* (A ⧸ (Iₚ)) ⊗[A] B :=
  (Ideal.quotEquivOfEq (show (Jₚ) = (Iₚ).map (algebraMap A B) by
    rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (Iₚ)).toRingEquiv

private theorem quotientTensor_mk (x : B) :
    quotientTensor (A := A) p (Ideal.Quotient.mk (Jₚ) x) = (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x := by
  rw [quotientTensor, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B (Iₚ) x

private def quotientModule (φ : R →+* B ⧸ Ideal.span {(p.val : B)}) : ModuleCat.{u} R :=
  letI := φ.toAlgebra
  ModuleCat.of R (B ⧸ (Jₚ))

private def quotientActModule (φ : R →+* B ⧸ Ideal.span {(p.val : B)}) : ModuleCat.{u} R :=
  ScalarBridge.actionObj ((Q).obj (ModuleCat.of A B)) ((act A p B).comp φ)

private theorem quotientTensor_smul (φ : R →+* B ⧸ Ideal.span {(p.val : B)}) (r : R) (x : B ⧸ (Jₚ)) :
    letI : Module R ((Q).obj (ModuleCat.of A B)) := moduleOfAction ((act A p B).comp φ)
    (r • (show (Q).obj (ModuleCat.of A B) from quotientTensor (A := A) p x)) =
      quotientTensor (A := A) p (φ r * x) := by
  let : Module R ((Q).obj (ModuleCat.of A B)) := moduleOfAction ((act A p B).comp φ)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (φ r)
  have he : (act A p B (φ r)).asHom = (Q).map (mulEnd A B c).asHom := by
    rw [← hc]
    rfl
  have h : (act A p B (φ r)).asHom (quotientTensor (A := A) p (Ideal.Quotient.mk (Jₚ) b)) =
      quotientTensor (A := A) p (φ r * Ideal.Quotient.mk (Jₚ) b) := by
    rw [he, quotientTensor_mk, ← hc, ← map_mul, quotientTensor_mk]
    exact ModuleCat.ExtendScalars.map_tmul (Ideal.Quotient.mk (Iₚ)) (mulEnd A B c).asHom 1 b
  exact h

private def quotientActionIso (φ : R →+* B ⧸ Ideal.span {(p.val : B)}) :
    quotientModule p φ ≅ quotientActModule (A := A) p φ := by
  let e : quotientModule p φ ≃ₗ[R] quotientActModule (A := A) p φ :=
    { __ := (quotientTensor (A := A) p).toAddEquiv
      map_smul' := fun r x => (quotientTensor_smul (A := A) p φ r x).symm }
  exact e.toModuleIso

private theorem quotientActionIso_mk (φ : R →+* B ⧸ Ideal.span {(p.val : B)}) (x : B) :
    (quotientActionIso (A := A) p φ).hom (Ideal.Quotient.mk (Jₚ) x) = (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x :=
  quotientTensor_mk p x

end

section
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
  (i : R →+* S) (j : R →+* B)

private def flipModuleIso :
    letI := i.toAlgebra
    letI := j.toAlgebra
    letI := ((Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom).toAlgebra
    ModuleCat.of S (B ⊗[R] S) ≅ (ModuleCat.extendScalars i).obj (ModuleCat.of R B) := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := ((Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom).toAlgebra
  let e : B ⊗[R] S ≃ₐ[S] S ⊗[R] B :=
    AlgEquiv.ofCommutes (Algebra.TensorProduct.comm R B S).toRingEquiv fun _ => rfl
  exact e.toLinearEquiv.toModuleIso

private theorem flipModuleIso_tmul (x : B) (s : S) :
    letI := i.toAlgebra
    letI := j.toAlgebra
    (flipModuleIso i j).hom (x ⊗ₜ[R] s) = s ⊗ₜ[R] x := rfl

private theorem tensor_tmul_eq (x : B) (s : S) :
    letI := i.toAlgebra
    letI := j.toAlgebra
    x ⊗ₜ[R] s = ((1 : B) ⊗ₜ[R] s) * (x ⊗ₜ[R] (1 : S)) := by
  let := i.toAlgebra
  let := j.toAlgebra
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem tensor_hom_ext {T : ModuleCat.{u} S}
    (f g : letI := i.toAlgebra; letI := j.toAlgebra
      letI := ((Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom).toAlgebra
      ModuleCat.of S (B ⊗[R] S) ⟶ T)
    (h : letI := i.toAlgebra; letI := j.toAlgebra; ∀ x s, f (x ⊗ₜ[R] s) = g (x ⊗ₜ[R] s)) : f = g := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := ((Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom).toAlgebra
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact TensorProduct.inductionOn z (fun x s => h x s)
    (fun x y hx hy => (map_add f.hom x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g.hom x y).symm))

end


/-! ### The relative Frobenius square for an étale map -/

namespace Relative

open Stacks.Frobenius Algebra.TensorProduct

section
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (p : ℕ) [Fact p.Prime]

-- From the relative Frobenius isomorphism, as in StacksFrontier FrobeniusAlphaPCover.
private theorem cartesianFrob {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (hY : IsInCharacteristic Y p) :
    IsPullback (absoluteFrobenius X p (isInCharacteristic_of_hom f p hY)) f
      f (absoluteFrobenius Y p hY) := by
  have : Etale (Over.mk f).hom := ‹Etale f›
  have : IsIso (relativeFrobenius Y p hY (Over.mk f)).left :=
    (Over.forget Y).map_isIso (relativeFrobenius Y p hY (Over.mk f))
  exact IsPullback.of_iso_pullback
    ⟨absoluteFrobenius_naturality f p _ hY⟩
    (asIso (relativeFrobenius Y p hY (Over.mk f)).left)
    (relativeFrobenius_fst Y p hY (Over.mk f))
    (relativeFrobenius_snd Y p hY (Over.mk f))

-- Absolute Frobenius on an affine scheme raises sections to the p-th power.
private theorem preimage_frob (hR : IsInCharacteristic (Spec (.of R)) p) (x : R) :
    (Spec.preimage (absoluteFrobenius (Spec (.of R)) p hR)).hom x = x ^ p := by
  let F := absoluteFrobenius (Spec (.of R)) p hR
  have h : Spec.preimage F =
      (Scheme.ΓSpecIso (.of R)).inv ≫ F.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    have hF : Spec.map (Spec.preimage F) = F := Spec.map_preimage F
    have e := Scheme.ΓSpecIso_inv_naturality (Spec.preimage F)
    rw [hF] at e
    rw [← Category.assoc, ← e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Spec.preimage F).hom x = _
  rw [h]
  change (Scheme.ΓSpecIso (.of R)).hom.hom
    ((absoluteFrobenius (Spec (.of R)) p hR).appLE ⊤ ⊤ (by simp)
      ((Scheme.ΓSpecIso (.of R)).inv.hom x)) = x ^ p
  rw [absoluteFrobenius_appLE_apply]
  simp

-- On affine schemes the pullback gives the ring-theoretic lifting property.
private theorem etale_lift_charP (i : R →+* S) (hi : i.Etale) (hR : (p : R) = 0)
    (a : R →+* T) (b : S →+* T) (h : ∀ x, b (i x) = a x ^ p) :
    ∃! c : S →+* T, (∀ x, c (i x) = a x) ∧ (∀ x, c x ^ p = b x) := by
  let f := Spec.map (CommRingCat.ofHom i)
  have : Etale f := HasRingHomProperty.Spec_iff.mpr hi
  let F := Spec.map (CommRingCat.ofHom a)
  let G := Spec.map (CommRingCat.ofHom b)
  have hr : IsInCharacteristic (Spec (.of R)) p := by
    exact (map_natCast (Scheme.ΓSpecIso (.of R)).inv.hom p).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of R)).inv.hom hR).trans (map_zero _))
  have hs := isInCharacteristic_of_hom f p hr
  let Fr := absoluteFrobenius _ p hr
  let Fs := absoluteFrobenius _ p hs
  have pb := cartesianFrob p f hr
  have w : G ≫ f = F ≫ Fr := by
    have hc : (CommRingCat.ofHom i) ≫ (CommRingCat.ofHom b) =
        Spec.preimage Fr ≫ (CommRingCat.ofHom a) := by
      ext x
      exact (h x).trans ((map_pow a x p).symm.trans
        (congrArg a (preimage_frob p hr x).symm))
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map hc).trans
      ((Spec.map_comp _ _).trans (congrArg (F ≫ ·) (Spec.map_preimage _))))
  let l := pb.lift G F w
  let c := (Spec.preimage l).hom
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · have h1 : CommRingCat.ofHom i ≫ Spec.preimage l = CommRingCat.ofHom a := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact pb.lift_snd G F w
    exact fun x => ConcreteCategory.congr_hom h1 x
  · have h2 : Spec.preimage Fs ≫ Spec.preimage l = CommRingCat.ofHom b := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      exact pb.lift_fst G F w
    intro x
    rw [← map_pow, ← preimage_frob p hs]
    exact ConcreteCategory.congr_hom h2 x
  · intro d hd
    have hl : Spec.map (CommRingCat.ofHom d) = l := by
      apply pb.hom_ext
      · dsimp only [l]
        rw [pb.lift_fst]
        have he : Spec.preimage Fs ≫ CommRingCat.ofHom d = CommRingCat.ofHom b := by
          ext x
          exact (congrArg d (preimage_frob p hs x)).trans ((map_pow d _ _).trans (hd.2 x))
        exact (congrArg (Spec.map (CommRingCat.ofHom d) ≫ ·) (Spec.map_preimage Fs).symm).trans
          ((Spec.map_comp _ _).symm.trans (congrArg Spec.map he))
      · dsimp only [l]
        rw [pb.lift_snd]
        have he : CommRingCat.ofHom i ≫ CommRingCat.ofHom d = CommRingCat.ofHom a := by
          ext x
          exact hd.1 x
        exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map he)
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective (hl.trans (Spec.map_preimage l).symm))

-- As in AppendixA.SmallEtale.Thickenings, in an arbitrary universe.
private theorem etale_quotientMap_aux {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Etale) (I : Ideal A) (J : Ideal B) (hJ : I.map f = J) (hle : I ≤ J.comap f) :
    (Ideal.quotientMap J f hle).Etale := by
  algebraize [f]
  have hJ' : I.map (algebraMap A B) = J := hJ
  let e1 := (quotIdealMapEquivQuotTensor B I).symm
  let e2 := Ideal.quotEquivOfEq hJ'
  have hb : (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have key : Ideal.quotientMap J f hle =
      (e1.toRingEquiv.trans e2).toRingHom.comp (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Ideal.quotientMap_mk]
    rfl
  rw [key]
  exact RingHom.Etale.respectsIso.1 _ _ hb

private theorem liftModP (hT : (p : T) = 0) (a : R →+* T) :
    ∃ a' : R ⧸ Ideal.span {(p : R)} →+* T, ∀ r, a' (Ideal.Quotient.mk _ r) = a r := by
  have h : Ideal.span {(p : R)} ≤ RingHom.ker a := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
    exact hT
  exact ⟨Ideal.Quotient.lift _ a (fun _ hx => h hx), fun _ => rfl⟩

-- A diagram with target killed by p factors through reduction modulo p.
-- The cartesian square gives a unique Frobenius root lifting the map on R.
private theorem etale_lift (i : R →+* S) (hi : i.Etale) (hT : (p : T) = 0)
    (a : R →+* T) (b : S →+* T) (h : ∀ x, b (i x) = a x ^ p) :
    ∃! c : S →+* T, (∀ x, c (i x) = a x) ∧ (∀ x, c x ^ p = b x) := by
  let I := Ideal.span {(p : R)}
  let J := Ideal.span {(p : S)}
  have hIJ : I.map i = J := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : I ≤ J.comap i := Ideal.map_le_iff_le_comap.mp hIJ.le
  let j := Ideal.quotientMap J i hle
  have hj : j.Etale := etale_quotientMap_aux i hi I J hIJ hle
  obtain ⟨a', ha'⟩ := liftModP p hT a
  obtain ⟨b', hb'⟩ := liftModP p hT b
  have hR : (p : R ⧸ I) = 0 := (map_natCast (Ideal.Quotient.mk I) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have h' (r : R ⧸ I) : b' (j r) = a' r ^ p := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Ideal.quotientMap_mk, ha', hb']
    exact h x
  obtain ⟨c, hc, hu⟩ := etale_lift_charP p j hj hR a' b' h'
  refine ⟨c.comp (Ideal.Quotient.mk J), ⟨fun x => (hc.1 _).trans (ha' x),
    fun x => (hc.2 _).trans (hb' x)⟩, ?_⟩
  intro d hd
  obtain ⟨d', hd'⟩ := liftModP p hT d
  have hdc : d' = c := by
    apply hu
    constructor
    · intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [Ideal.quotientMap_mk, ha', hd']
      exact hd.1 x
    · intro s
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [hd', hb']
      exact hd.2 y
  rw [← hdc]
  exact RingHom.ext fun x => (hd' x).symm

end

/-! ### Reducing the divided power structure modulo the prime -/

open Crystalline DividedPowers
section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : AllOrders.Presentation G R σ)
  (N : Normalized G) (p : ℕ) [Fact p.Prime]

private theorem baseEval_surjective : Function.Surjective U.baseEval := by
  intro r
  obtain ⟨x, rfl⟩ := U.eval_surjective r
  exact ⟨_, U.baseEval_map x⟩

-- The quotient by the divided power ideal is the smooth algebra itself.
-- Its flatness over ℤ makes the ideal saturated for multiplication by p.
private theorem saturated_aux {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {f : K →+* B} (a : B →+* R) (ha : Function.Surjective a)
    {h : K.ideal.map f ≤ RingHom.ker a} (P : DividedPowerEnvelope K f (RingHom.ker a) h)
    [Module.Flat ℤ R] (x : P.object) (hx : (p : P.object) * x ∈ P.object.ideal) :
    x ∈ P.object.ideal := by
  obtain ⟨_, q, _, _, _, hq, _⟩ := dividedPowerEnvelope_factorization _ _ _ _ P
  rw [← hq, RingHom.mem_ker, map_mul, map_natCast] at hx
  rw [← hq, RingHom.mem_ker]
  let e := RingHom.quotientKerEquivOfSurjective ha
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := R)
    (IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))
  apply e.injective
  rw [map_zero]
  apply hr
  change (p : ℤ) • e (q x) = (p : ℤ) • (0 : R)
  rw [smul_zero, natCast_zsmul, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul,
    ← map_natCast e, ← map_mul, hx, map_zero]

include N in
private theorem saturated (x : U.pdEnvelope.object)
    (hx : (p : U.pdEnvelope.object) * x ∈ U.pdEnvelope.object.ideal) :
    x ∈ U.pdEnvelope.object.ideal := by
  have hf := N.flat
  have : Algebra.Smooth (A ⧸ G.I) R := U.smooth
  have : Module.Flat ℤ R := Module.Flat.trans ℤ (A ⧸ G.I) R
  exact saturated_aux p _ (baseEval_surjective U) U.pdEnvelope x hx

include N in
private theorem pdmod : IsSubDPIdeal U.pdEnvelope.object.dividedPowers
    (Ideal.span {(p : U.pdEnvelope.object)} ⊓ U.pdEnvelope.object.ideal) := by
  refine ⟨inf_le_right, ?_⟩
  intro n hn x hx
  refine ⟨?_, U.pdEnvelope.object.dividedPowers.dpow_mem hn hx.2⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx.1
  have hy := saturated U N p y hx.2
  rw [U.pdEnvelope.object.dividedPowers.dpow_mul hy]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
    (Ideal.mem_span_singleton_self _) n (Nat.pos_of_ne_zero hn))

private def residuePD : DividedPowerRing.{u} where
  carrier := U.pdEnvelope.object ⧸ Ideal.span {(p : U.pdEnvelope.object)}
  ideal := U.pdEnvelope.object.ideal.map (Ideal.Quotient.mk _)
  dividedPowers := DividedPowers.Quotient.dividedPowers _ (pdmod U N p)

end

section
variable (T : DividedPowerRing.{u}) (p : ℕ) [Fact p.Prime]
private def powerHom (h : (p : T) = 0) : T →+* T where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' := fun _ _ => mul_pow _ _ _
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' a b := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) a b
    rw [hr, h, zero_mul, zero_mul, zero_mul, add_zero]

private def powerLift (h : (p : T) = 0) : T ⧸ T.ideal →+* T :=
  Ideal.Quotient.lift _ (powerHom T p h) fun x hx => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
      (PrimeComparison.dp_pow_mem_prime (p := p) T.dividedPowers hx)
    change x ^ p = 0
    rw [hr, h, zero_mul]

-- After taking a root modulo the divided power ideal, its p-th power
-- gives the prescribed scalar in T itself, by a second use of uniqueness.
private theorem etale_scalars {R S : Type u} [CommRing R] [CommRing S]
    (i : R →+* S) (hi : i.Etale) (hT : (p : T) = 0)
    (a : R →+* T ⧸ T.ideal) (b : S →+* T)
    (h : ∀ x, b (i x) = powerLift T p hT (a x)) :
    ∃! c : S →+* T ⧸ T.ideal, (∀ x, c (i x) = a x) ∧
      (∀ x, powerLift T p hT (c x) = b x) := by
  let q := Ideal.Quotient.mk T.ideal
  have hu (x : T ⧸ T.ideal) : q (powerLift T p hT x) = x ^ p := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_pow q y p
  have ht : (p : T ⧸ T.ideal) = 0 :=
    (map_natCast q p).symm.trans ((congrArg q hT).trans (map_zero _))
  have hb (x : R) : (q.comp b) (i x) = a x ^ p :=
    (congrArg q (h x)).trans (hu _)
  obtain ⟨c, hc, hc'⟩ := etale_lift p i hi ht a (q.comp b) hb
  refine ⟨c, ⟨hc.1, ?_⟩, fun d hd => hc' d ⟨hd.1, fun x =>
    (hu _).symm.trans (congrArg q (hd.2 x))⟩⟩
  have he := etale_lift p i hi hT (b.comp i) ((powerHom T p hT).comp b) (fun _ => rfl)
  have he' : (powerLift T p hT).comp c = b := by
    apply he.unique _ (show (∀ x, b (i x) = b.comp i x) ∧
      (∀ x, b x ^ p = ((powerHom T p hT).comp b) x) from ⟨fun _ => rfl, fun _ => rfl⟩)
    refine ⟨fun x => (congrArg (powerLift T p hT) (hc.1 x)).trans (h x).symm, ?_⟩
    intro x
    exact (congrArg (powerLift T p hT) ((hu (c x)).trans (hc.2 x)))
  exact fun x => RingHom.congr_fun he' x
end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : AllOrders.Presentation G R σ)
  (T : DividedPowerRing.{u})
  (a : (A ⧸ G.I) →+* T)
  (c : R →+* T ⧸ T.ideal)

private theorem eval_comp
    (ha : ∀ r, c (algebraMap (A ⧸ G.I) R r) = Ideal.Quotient.mk T.ideal (a r))
    (v : σ → T) (hv : ∀ x, Ideal.Quotient.mk T.ideal (v x) = c (U.gen x)) :
    (Ideal.Quotient.mk T.ideal).comp (MvPolynomial.eval₂Hom a v) = c.comp U.baseEval := by
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun x => ?_)
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Presentation.baseEval, MvPolynomial.eval₂Hom_C, ha]
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
      Presentation.baseEval, MvPolynomial.eval₂Hom_X', hv]

private theorem lift_variables
    (ha : ∀ r, c (algebraMap (A ⧸ G.I) R r) = Ideal.Quotient.mk T.ideal (a r))
    (v : σ → T) (hv : ∀ x, Ideal.Quotient.mk T.ideal (v x) = c (U.gen x)) :
    ∃! k : U.pdEnvelope.object →+* T,
      U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers k ∧
      k.comp U.pdEnvelope.algebraMap.toRingHom = MvPolynomial.eval₂Hom a v := by
  apply DividedPower.unique_lift
  have he := eval_comp U T a c ha v hv
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change (MvPolynomial.eval₂Hom a v) x ∈ T.ideal
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (RingHom.congr_fun he x).trans
    ((congrArg c (RingHom.mem_ker.mp hx)).trans (map_zero c))

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
    {σ : Type u} (U : AllOrders.Presentation G S σ)
    (T : DividedPowerRing.{u}) (p : ℕ) [Fact p.Prime]

-- Lift each variable separately, then use the universal property of the envelope.
private theorem liftEnvelope
    (i : R →ₐ[A ⧸ G.I] S) (hi : i.toRingHom.Etale) (hT : (p : T) = 0)
    (a : (A ⧸ G.I) →+* T) (c : R →+* T ⧸ T.ideal) (b : S →+* T)
    (ha : ∀ r, c (algebraMap (A ⧸ G.I) R r) = Ideal.Quotient.mk T.ideal (a r))
    (h : ∀ x, b (i x) = powerLift T p hT (c x)) :
    ∃ k : U.pdEnvelope.object →+* T,
      U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers k ∧
      (∀ r : A ⧸ G.I, k (U.pdEnvelope.structureMap.toRingHom r) = a r) ∧
      (∀ x : MvPolynomial σ (A ⧸ G.I),
        (k (U.pdEnvelope.algebraMap.toRingHom x)) ^ p = b (U.baseEval x)) ∧
      ∀ (r : R) (x : MvPolynomial σ (A ⧸ G.I)), U.baseEval x = i r →
        Ideal.Quotient.mk T.ideal (k (U.pdEnvelope.algebraMap.toRingHom x)) = c r := by
  obtain ⟨d, ⟨hd, he⟩, _⟩ := etale_scalars T p i.toRingHom hi hT c b h
  have hd' (x : A ⧸ G.I) : d (algebraMap (A ⧸ G.I) S x) = Ideal.Quotient.mk T.ideal (a x) :=
    (congrArg d (i.commutes x).symm).trans ((hd _).trans (ha x))
  choose v hv using fun x => Ideal.Quotient.mk_surjective (d (U.gen x))
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := lift_variables U T a d hd' v hv
  have hp' := eval_comp U T a d hd' v hv
  have hq (x : MvPolynomial σ (A ⧸ G.I)) :
      Ideal.Quotient.mk T.ideal (k (U.pdEnvelope.algebraMap.toRingHom x)) =
        d (U.baseEval x) := (congrArg (Ideal.Quotient.mk T.ideal)
          (RingHom.congr_fun hk' x)).trans (RingHom.congr_fun hp' x)
  refine ⟨k, hk, ?_, fun x => (congrArg (powerLift T p hT) (hq x)).trans (he _),
    fun r x e => (hq x).trans ((congrArg d e).trans (hd _))⟩
  intro x
  rw [← U.pdEnvelope.algebraMap_comp]
  exact (RingHom.congr_fun hk' (MvPolynomial.C x)).trans (MvPolynomial.eval₂Hom_C _ _ _)
end

section
variable {A : Type u} [CommRing A] {G : Prism A}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
    {σ τ : Type u} (U : AllOrders.Presentation G R σ) (V : AllOrders.Presentation G S τ)
    (N : Normalized G) (p : Nat.Primes)
    (i : R →ₐ[A ⧸ G.I] S)

private theorem reduceMap (T : DividedPowerRing.{u}) (a : U.pdEnvelope.object →+* T)
    (ha : U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers a) :
    ∃ c : R →+* T ⧸ T.ideal,
      ∀ x : MvPolynomial σ (A ⧸ G.I),
        c (U.baseEval x) = Ideal.Quotient.mk T.ideal (a (U.pdEnvelope.algebraMap.toRingHom x)) := by
  let g : MvPolynomial σ (A ⧸ G.I) →+* T ⧸ T.ideal :=
    (Ideal.Quotient.mk _).comp (a.comp U.pdEnvelope.algebraMap.toRingHom)
  have hg : RingHom.ker U.baseEval ≤ RingHom.ker g := by
    intro x hx
    have h : U.pdEnvelope.algebraMap.toRingHom x ∈ U.pdEnvelope.object.ideal :=
      U.pdEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha.1 (Ideal.mem_map_of_mem a h))
  exact ⟨RingHom.liftOfSurjective U.baseEval (baseEval_surjective U) ⟨g, hg⟩,
    fun x => RingHom.liftOfSurjective_comp_apply _ _ ⟨g, hg⟩ x⟩

private theorem liftSource (hi : i.toRingHom.Etale)
    (T : DividedPowerRing.{u}) (hT : (p.val : T) = 0) (a : U.pdEnvelope.object →+* T)
    (ha : U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers a) (b : S →+* T)
    (h : ∀ x : MvPolynomial σ A, b (i (U.eval x)) = a (intoPD U x) ^ p.val) :
    ∃ k : V.pdEnvelope.object →+* T,
      V.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers k ∧
      (∀ r : A ⧸ G.I, k (V.pdEnvelope.structureMap.toRingHom r) =
        a (U.pdEnvelope.structureMap.toRingHom r)) ∧
      (∀ x : MvPolynomial τ A, k (intoPD V x) ^ p.val = b (V.eval x)) ∧
      ∀ (x : MvPolynomial σ A) (y : MvPolynomial τ A), V.eval y = i (U.eval x) →
        Ideal.Quotient.mk T.ideal (k (intoPD V y)) =
          Ideal.Quotient.mk T.ideal (a (intoPD U x)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨c, hc⟩ := reduceMap U T a ha
  have hw (r : A ⧸ G.I) : c (algebraMap (A ⧸ G.I) R r) =
      Ideal.Quotient.mk T.ideal (a (U.pdEnvelope.structureMap.toRingHom r)) := by
    have hx := hc (MvPolynomial.C r)
    rw [Presentation.baseEval, MvPolynomial.eval₂Hom_C] at hx
    rw [← U.pdEnvelope.algebraMap_comp]
    exact hx
  have he (r : R) : b (i r) = powerLift T p.val hT (c r) := by
    obtain ⟨x, rfl⟩ := U.eval_surjective r
    rw [h, ← U.baseEval_map x, hc]
    rfl
  obtain ⟨k, hk, hk', hpow, hq⟩ :=
    liftEnvelope V T p.val i hi hT (a.comp U.pdEnvelope.structureMap.toRingHom) c b hw he
  refine ⟨k, hk, hk', fun x => (hpow (MvPolynomial.map (Ideal.Quotient.mk G.I) x)).trans
    (congrArg b (V.baseEval_map x)), ?_⟩
  intro x y e
  exact (hq (U.eval x) (MvPolynomial.map (Ideal.Quotient.mk G.I) y)
    ((V.baseEval_map y).trans e)).trans
      ((congrArg c (U.baseEval_map x).symm).trans (hc _))

private def residue : DividedPowerRing.{u} :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  residuePD U N p.val

local notation "D" => residue U N p
local notation "F" => frob U p
local notation "L" => DividedPowerRing.carrier (D) ⊗[R] S

private theorem incFlat (hi : i.toRingHom.Etale) :
    letI := i.toRingHom.toAlgebra
    letI : Algebra R (D) := (F).toAlgebra
    (algebraMap (D) (L)).Flat := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (D) := (F).toAlgebra
  have : Algebra.Etale R S := hi
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

-- The scalar action is on the left tensor factor via Frobenius. Étale
-- flatness allows us to extend the divided powers to this tensor product.
private def onTensor (hi : i.toRingHom.Etale) : DividedPowerRing.{u} :=
  letI := i.toRingHom.toAlgebra
  letI : Algebra R (D) := (F).toAlgebra
  let j := algebraMap (D) (L)
  { carrier := (L)
    commRing := inferInstance
    ideal := (D).ideal.map j
    dividedPowers := DividedPowers.DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
      (D) j (Or.inr (Or.inr (incFlat U N p i hi))) }

local notation "B" h:arg => onTensor U N p i h

private def left (hi : i.toRingHom.Etale) : U.pdEnvelope.object →+* B hi :=
  letI := i.toRingHom.toAlgebra
  letI : Algebra R (D) := (F).toAlgebra
  (algebraMap (D) (L)).comp
    (Ideal.Quotient.mk (Ideal.span {(p.val : U.pdEnvelope.object)}))

private def right (hi : i.toRingHom.Etale) : S →+* B hi :=
  letI := i.toRingHom.toAlgebra
  letI : Algebra R (D) := (F).toAlgebra
  (Algebra.TensorProduct.includeRight : S →ₐ[R] (L)).toRingHom

private theorem left_dp (hi : i.toRingHom.Etale) :
    U.pdEnvelope.object.dividedPowers.IsDPMorphism (B hi).dividedPowers (left U N p i hi) := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (D) := (F).toAlgebra
  have : Fact p.val.Prime := ⟨p.property⟩
  exact IsDPMorphism.comp _
    (DividedPowers.DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
      (D) (algebraMap (D) (L)) (Or.inr (Or.inr (incFlat U N p i hi))))
    (DividedPowers.Quotient.isDPMorphism _ (pdmod U N p.val))

-- The map on the closed fibre extends the reduction of the original
-- presentation. The final equality records this for any pair of lifts.
private theorem tensor_lift (hi : i.toRingHom.Etale) :
    ∃ k : V.pdEnvelope.object →+* B hi,
      V.pdEnvelope.object.dividedPowers.IsDPMorphism (B hi).dividedPowers k ∧
      (∀ r : A ⧸ G.I, k (V.pdEnvelope.structureMap.toRingHom r) =
        left U N p i hi (U.pdEnvelope.structureMap.toRingHom r)) ∧
      (∀ x : MvPolynomial τ A, k (intoPD V x) ^ p.val = right U N p i hi (V.eval x)) ∧
      ∀ (x : MvPolynomial σ A) (y : MvPolynomial τ A), V.eval y = i (U.eval x) →
        Ideal.Quotient.mk (B hi).ideal (k (intoPD V y)) =
          Ideal.Quotient.mk (B hi).ideal (left U N p i hi (intoPD U x)) := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (D) := (F).toAlgebra
  let j := algebraMap (D) (L)
  let y := (Algebra.TensorProduct.includeRight : S →ₐ[R] (L))
  have hp : (p.val : D) = 0 :=
    (map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : U.pdEnvelope.object)})) p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hB : (p.val : B hi) = 0 := (map_natCast j p.val).symm.trans
    ((congrArg j hp).trans (map_zero j))
  refine liftSource U V p i hi (B hi) hB (left U N p i hi) (left_dp U N p i hi) (right U N p i hi) ?_
  intro x
  have hr (r : R) : y (i r) = j ((F) r) :=
    (y.commutes r).trans ((Algebra.TensorProduct.includeLeft : (D) →ₐ[R] (L)).commutes r).symm
  exact (hr _).trans ((congrArg j (frob_apply U p x)).trans (map_pow (left U N p i hi) _ _))
end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
  (N : Normalized G) (p : Nat.Primes)
local instance framePrime : Fact p.val.Prime := ⟨p.property⟩

private theorem residue_char : (p.val : residue U N p) = 0 :=
  (map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : U.pdEnvelope.object)})) p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

private def residueMap : U.pdEnvelope.object →+* residue U N p := Ideal.Quotient.mk _

private theorem residueMap_dp : U.pdEnvelope.object.dividedPowers.IsDPMorphism
    (residue U N p).dividedPowers (residueMap U N p) :=
  DividedPowers.Quotient.isDPMorphism _ (pdmod U N p.val)

private def residueClosed : R →+* residue U N p ⧸ (residue U N p).ideal :=
  (reduceMap U (residue U N p) (residueMap U N p) (residueMap_dp U N p)).choose

private theorem residueClosed_spec (x : MvPolynomial σ (A ⧸ G.I)) :
    residueClosed U N p (U.baseEval x) = Ideal.Quotient.mk (residue U N p).ideal
      (residueMap U N p (U.pdEnvelope.algebraMap.toRingHom x)) :=
  (reduceMap U (residue U N p) (residueMap U N p) (residueMap_dp U N p)).choose_spec x

private def residueTarget : Thickening (A ⧸ G.I) R p.val := by
  let T := residue U N p
  let a := residueMap U N p
  let hT := residue_char U N p
  refine ⟨T, hT, a.comp U.pdEnvelope.structureMap.toRingHom, residueClosed U N p, ?_, frob U p, ?_⟩
  · intro x
    have h := residueClosed_spec U N p (MvPolynomial.C x)
    have hC : U.baseEval (MvPolynomial.C x) = algebraMap (A ⧸ G.I) R x := MvPolynomial.eval₂Hom_C _ _ _
    exact (congrArg (residueClosed U N p) hC.symm).trans (h.trans
      (congrArg (fun z => Ideal.Quotient.mk T.ideal (a z)) (RingHom.congr_fun U.pdEnvelope.algebraMap_comp x)))
  · intro r y hy
    obtain ⟨x, rfl⟩ := U.eval_surjective r
    have h := residueClosed_spec U N p (MvPolynomial.map (Ideal.Quotient.mk G.I) x)
    rw [U.baseEval_map x] at h
    have e := congrArg (powerLift T p.val hT) (hy.trans h)
    exact e.trans (frob_apply U p x).symm

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
  {σ : Type u} (U : Presentation G R σ) (N : Normalized G) (p : Nat.Primes)
  (i : R →ₐ[A ⧸ G.I] S)
local instance tensorPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "T" h:arg => onTensor U N p i h
local notation "a" h:arg => left U N p i h
local notation "b" h:arg => right U N p i h

private theorem tensor_char (hi : i.toRingHom.Etale) : (p.val : T hi) = 0 := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (residue U N p) := (frob U p).toAlgebra
  let j := algebraMap (residue U N p) (DividedPowerRing.carrier (residue U N p) ⊗[R] S)
  exact (map_natCast j p.val).symm.trans ((congrArg j (residue_char U N p)).trans (map_zero j))

private theorem tensor_scalar (hi : i.toRingHom.Etale) (x : MvPolynomial σ A) : (b hi) (i (U.eval x)) = (a hi) (intoPD U x) ^ p.val := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (residue U N p) := (frob U p).toAlgebra
  let j := algebraMap (residue U N p) (DividedPowerRing.carrier (residue U N p) ⊗[R] S)
  let y := (Algebra.TensorProduct.includeRight : S →ₐ[R] (DividedPowerRing.carrier (residue U N p) ⊗[R] S))
  have hr (r : R) : y (i r) = j (frob U p r) :=
    (y.commutes r).trans ((Algebra.TensorProduct.includeLeft : residue U N p →ₐ[R] _).commutes r).symm
  exact (hr _).trans ((congrArg j (frob_apply U p x)).trans (map_pow (a hi) _ _))

private def tensorClosedSource (hi : i.toRingHom.Etale) : R →+* (T hi) ⧸ (T hi).ideal :=
  (reduceMap U (T hi) (a hi) (left_dp U N p i hi)).choose

private theorem tensorClosedSource_spec (hi : i.toRingHom.Etale) (x : MvPolynomial σ (A ⧸ G.I)) :
    tensorClosedSource U N p i hi (U.baseEval x) =
      Ideal.Quotient.mk (T hi).ideal ((a hi) (U.pdEnvelope.algebraMap.toRingHom x)) :=
  (reduceMap U (T hi) (a hi) (left_dp U N p i hi)).choose_spec x

private theorem tensorClosed_compat (hi : i.toRingHom.Etale) (r : R) : (b hi) (i r) =
    powerLift (T hi) p.val (tensor_char U N p i hi) (tensorClosedSource U N p i hi r) := by
  obtain ⟨x, rfl⟩ := U.eval_surjective r
  have hx := tensorClosedSource_spec U N p i hi (MvPolynomial.map (Ideal.Quotient.mk G.I) x)
  rw [U.baseEval_map x] at hx
  rw [hx]
  exact tensor_scalar U N p i hi x

private def tensorClosed (hi : i.toRingHom.Etale) : S →+* (T hi) ⧸ (T hi).ideal :=
  (etale_scalars (T hi) p.val i.toRingHom hi (tensor_char U N p i hi)
    (tensorClosedSource U N p i hi) (b hi) (tensorClosed_compat U N p i hi)).exists.choose

private theorem tensorClosed_spec (hi : i.toRingHom.Etale) (x : MvPolynomial σ (A ⧸ G.I)) :
    tensorClosed U N p i hi (i (U.baseEval x)) =
      Ideal.Quotient.mk (T hi).ideal ((a hi) (U.pdEnvelope.algebraMap.toRingHom x)) :=
  ((etale_scalars (T hi) p.val i.toRingHom hi (tensor_char U N p i hi)
    (tensorClosedSource U N p i hi) (b hi) (tensorClosed_compat U N p i hi)).exists.choose_spec.1 _).trans
    (tensorClosedSource_spec U N p i hi x)

private def tensorTarget (hi : i.toRingHom.Etale) : Thickening (A ⧸ G.I) S p.val := by
  let hT := tensor_char U N p i hi
  refine ⟨T hi, hT, (a hi).comp U.pdEnvelope.structureMap.toRingHom, tensorClosed U N p i hi, ?_, (b hi), ?_⟩
  · intro x
    have hx := tensorClosed_spec U N p i hi (MvPolynomial.C x)
    have hC : U.baseEval (MvPolynomial.C x) = algebraMap (A ⧸ G.I) R x := MvPolynomial.eval₂Hom_C _ _ _
    exact (congrArg (tensorClosed U N p i hi) ((i.commutes x).symm.trans (congrArg i hC.symm))).trans
      (hx.trans (congrArg (fun z => Ideal.Quotient.mk (T hi).ideal ((a hi) z))
        (RingHom.congr_fun U.pdEnvelope.algebraMap_comp x)))
  · intro s y hy
    exact (congrArg (powerLift (T hi) p.val hT) hy).trans
      ((etale_scalars (T hi) p.val i.toRingHom hi hT
        (tensorClosedSource U N p i hi) (b hi) (tensorClosed_compat U N p i hi)).exists.choose_spec.2 s)

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
  {σ : Type u} (U : Presentation G R σ) (p : Nat.Primes)
  (i : R →ₐ[A ⧸ G.I] S)
local instance liftPrime : Fact p.val.Prime := ⟨p.property⟩

private theorem envelope_ext (T : DividedPowerRing.{u}) {a b : U.pdEnvelope.object →+* T}
    (ha : U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers a)
    (hb : U.pdEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers b)
    (hc : ∀ r, a (U.pdEnvelope.structureMap.toRingHom r) = b (U.pdEnvelope.structureMap.toRingHom r))
    (hv : ∀ x : σ, a (U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x)) =
      b (U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x))) : a = b := by
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext U.pdEnvelope T (.mk' ha) (.mk' hb) ?_ ?_)
  · exact DPMorphism.ext (funext hc)
  · apply MvPolynomial.ringHom_ext
    · intro r
      exact (congrArg a (RingHom.congr_fun U.pdEnvelope.algebraMap_comp r)).trans
        ((hc r).trans (congrArg b (RingHom.congr_fun U.pdEnvelope.algebraMap_comp r).symm))
    · exact hv

private theorem envelopeLift (T : Thickening (A ⧸ G.I) S p.val) (v : σ → T.ring)
    (hv : ∀ x, Ideal.Quotient.mk T.ring.ideal (v x) = T.closed (i (U.gen x))) :
    ∃ k : U.pdEnvelope.object →+* T.ring,
      U.pdEnvelope.object.dividedPowers.IsDPMorphism T.ring.dividedPowers k ∧
      (∀ r, k (U.pdEnvelope.structureMap.toRingHom r) = T.coeff r) ∧
      (∀ x : σ, k (U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x)) = v x) ∧
      (∀ x : MvPolynomial σ (A ⧸ G.I),
        Ideal.Quotient.mk T.ring.ideal (k (U.pdEnvelope.algebraMap.toRingHom x)) = T.closed (i (U.baseEval x))) := by
  let c := T.closed.comp i.toRingHom
  have hc (r : A ⧸ G.I) : c (algebraMap (A ⧸ G.I) R r) = Ideal.Quotient.mk T.ring.ideal (T.coeff r) :=
    (congrArg T.closed (i.commutes r)).trans (T.coeff_closed r)
  obtain ⟨k, ⟨hk, he⟩, _⟩ := lift_variables U T.ring T.coeff c hc v hv
  have eq := eval_comp U T.ring T.coeff c hc v hv
  refine ⟨k, hk, ?_, fun x => (RingHom.congr_fun he (MvPolynomial.X x)).trans (MvPolynomial.eval₂Hom_X' _ _ _),
    fun x => (congrArg (Ideal.Quotient.mk T.ring.ideal) (RingHom.congr_fun he x)).trans
      (RingHom.congr_fun eq x)⟩
  intro r
  rw [← U.pdEnvelope.algebraMap_comp]
  exact (RingHom.congr_fun he (MvPolynomial.C r)).trans (MvPolynomial.eval₂Hom_C _ _ _)

end

section
variable {B R S : Type u} [CommRing B] [CommRing R] [CommRing S] [Algebra B S]
  (p : Nat.Primes) (i : R →+* S)
local instance closedPrime : Fact p.val.Prime := ⟨p.property⟩

private theorem quotient_eq_of_dp {P T : DividedPowerRing.{u}} {k : P →+* T}
    (hk : P.dividedPowers.IsDPMorphism T.dividedPowers k) {x y : P}
    (h : Ideal.Quotient.mk P.ideal x = Ideal.Quotient.mk P.ideal y) :
    Ideal.Quotient.mk T.ideal (k x) = Ideal.Quotient.mk T.ideal (k y) :=
  congrArg (Ideal.quotientMap T.ideal k (Ideal.map_le_iff_le_comap.mp hk.1)) h

private theorem closed_natural_of_etale (hi : i.Etale) {Src Dst : Thickening B S p.val} (k : Src.ring →+* Dst.ring)
    (hk : Src.ring.dividedPowers.IsDPMorphism Dst.ring.dividedPowers k)
    (hs : ∀ s, k (Src.scalar s) = Dst.scalar s)
    (hr : ∀ r y, Ideal.Quotient.mk Src.ring.ideal y = Src.closed (i r) →
      Ideal.Quotient.mk Dst.ring.ideal (k y) = Dst.closed (i r)) :
    ∀ s y, Ideal.Quotient.mk Src.ring.ideal y = Src.closed s →
      Ideal.Quotient.mk Dst.ring.ideal (k y) = Dst.closed s := by
  let q := Ideal.Quotient.mk Dst.ring.ideal
  let kq := Ideal.quotientMap Dst.ring.ideal k (Ideal.map_le_iff_le_comap.mp hk.1)
  let c := kq.comp Src.closed
  have hT : (p.val : Dst.ring ⧸ Dst.ring.ideal) = 0 :=
    (map_natCast q p.val).symm.trans ((congrArg q Dst.char).trans (map_zero q))
  have hp (s : S) : Dst.closed s ^ p.val = q (Dst.scalar s) := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Dst.closed s)
    exact (congrArg (· ^ p.val) hz.symm).trans ((map_pow q z p.val).symm.trans
      (congrArg q (Dst.scalar_power s z hz)))
  have hd : ∀ r, (q.comp Dst.scalar) (i r) = (Dst.closed.comp i) r ^ p.val := fun r => (hp (i r)).symm
  let e := etale_lift p.val i hi hT (Dst.closed.comp i) (q.comp Dst.scalar) hd
  have he : c = Dst.closed := e.unique (by
    constructor
    · intro r
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Src.closed (i r))
      exact (congrArg kq hy.symm).trans (hr r y hy)
    · intro s
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Src.closed s)
      have hq : c s = q (k y) := congrArg kq hy.symm
      exact (congrArg (· ^ p.val) hq).trans ((map_pow q (k y) p.val).symm.trans
        (congrArg q ((map_pow k y p.val).symm.trans ((congrArg k (Src.scalar_power s y hy)).trans (hs s)))))
    ) ⟨fun _ => rfl, hp⟩
  intro s y hy
  exact (congrArg kq hy).trans (RingHom.congr_fun he s)

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
  (N : Normalized G) (p : Nat.Primes)
local instance residueLiftPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => residueTarget U N p
local notation "a" => residueMap U N p
local notation "alg" => U.pdEnvelope.algebraMap.toRingHom

private theorem residue_lift (T : Thickening (A ⧸ G.I) R p.val) (v : σ → T.ring)
    (hv : ∀ x, Ideal.Quotient.mk T.ring.ideal (v x) = T.closed (U.gen x)) :
    ∃! f : (P) ⟶ T, ∀ x : σ, f.hom (a (alg (MvPolynomial.X x))) = v x := by
  obtain ⟨k, hk, hc, hx, hq⟩ := envelopeLift U p (AlgHom.id _ R) T v hv
  obtain ⟨d, hd⟩ := liftModP p.val T.char k
  have hcomp : d.comp (a) = k := RingHom.ext hd
  have hdp : (P).ring.dividedPowers.IsDPMorphism T.ring.dividedPowers d :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ (a) d rfl (residueMap_dp U N p) (hcomp.symm ▸ hk)
  have hclosed (s : R) (y : (P).ring) (hy : Ideal.Quotient.mk (P).ring.ideal y = (P).closed s) :
      Ideal.Quotient.mk T.ring.ideal (d y) = T.closed s := by
    obtain ⟨x, rfl⟩ := baseEval_surjective U s
    have he : Ideal.Quotient.mk (P).ring.ideal y = Ideal.Quotient.mk (P).ring.ideal (a (alg x)) :=
      hy.trans (residueClosed_spec U N p x)
    exact (quotient_eq_of_dp hdp he).trans ((congrArg (Ideal.Quotient.mk T.ring.ideal) (hd _)).trans (hq x))
  let f : (P) ⟶ T := ⟨d, hdp, fun r => (hd _).trans (hc r), hclosed⟩
  refine ⟨f, fun x => (hd _).trans (hx x), ?_⟩
  intro g hg
  apply Thickening.hom_ext
  have eq : g.hom.comp (a) = k := envelope_ext U T.ring (g.dp.comp _ (residueMap_dp U N p)) hk
    (fun r => (g.coeff r).trans (hc r).symm) (fun x => (hg x).trans (hx x).symm)
  apply RingHom.ext
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (RingHom.congr_fun eq z).trans (hd z).symm

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
  {σ : Type u} (U : Presentation G R σ) (N : Normalized G) (p : Nat.Primes)
  (i : R →ₐ[A ⧸ G.I] S)
local instance tensorLiftPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" h:arg => tensorTarget U N p i h
local notation "a" h:arg => left U N p i h
local notation "b" h:arg => right U N p i h
local notation "alg" => U.pdEnvelope.algebraMap.toRingHom

private theorem left_ideal (hi : i.toRingHom.Etale) : (P hi).ring.ideal = U.pdEnvelope.object.ideal.map (a hi) := by
  let := i.toRingHom.toAlgebra
  let : Algebra R (residue U N p) := (frob U p).toAlgebra
  exact Ideal.map_map _ _

private theorem tensor_ext (hi : i.toRingHom.Etale) {T : Thickening (A ⧸ G.I) S p.val} (f g : (P hi) ⟶ T)
    (hc : ∀ x : σ, f.hom ((a hi) (alg (MvPolynomial.X x))) = g.hom ((a hi) (alg (MvPolynomial.X x)))) : f = g := by
  have he : f.hom.comp (a hi) = g.hom.comp (a hi) := envelope_ext U T.ring
    (f.dp.comp _ (left_dp U N p i hi)) (g.dp.comp _ (left_dp U N p i hi))
    (fun r => (f.coeff r).trans (g.coeff r).symm) hc
  let := i.toRingHom.toAlgebra
  let : Algebra R (residue U N p) := (frob U p).toAlgebra
  apply Thickening.hom_ext
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact RingHom.congr_fun he z
  · exact RingHom.ext fun s => (Thickening.scalar_natural f s).trans (Thickening.scalar_natural g s).symm

private theorem tensor_lift_vars (hi : i.toRingHom.Etale) (T : Thickening (A ⧸ G.I) S p.val) (v : σ → T.ring)
    (hv : ∀ x, Ideal.Quotient.mk T.ring.ideal (v x) = T.closed (i (U.gen x))) :
    ∃! f : (P hi) ⟶ T, ∀ x : σ, f.hom ((a hi) (alg (MvPolynomial.X x))) = v x := by
  obtain ⟨k, hk, hc, hx, hq⟩ := envelopeLift U p i T v hv
  obtain ⟨d, hd⟩ := liftModP p.val T.char k
  let := i.toRingHom.toAlgebra
  let : Algebra R (residue U N p) := (frob U p).toAlgebra
  let : Algebra R T.ring := (T.scalar.comp i.toRingHom).toAlgebra
  have hcomm (r : R) : d (frob U p r) = T.scalar (i r) := by
    obtain ⟨x, rfl⟩ := U.eval_surjective r
    have e := hq (MvPolynomial.map (Ideal.Quotient.mk G.I) x)
    rw [U.baseEval_map x] at e
    exact (congrArg d (frob_apply U p x)).trans ((hd _).trans
      ((map_pow k _ _).trans (T.scalar_power (i (U.eval x)) _ e)))
  let dl : residue U N p →ₐ[R] T.ring := { d with commutes' := hcomm }
  let dr : S →ₐ[R] T.ring := { T.scalar with commutes' := fun _ => rfl }
  let z := (Algebra.TensorProduct.lift dl dr (fun _ _ => Commute.all _ _)).toRingHom
  have hleft : ∀ x : U.pdEnvelope.object, z ((a hi) x) = k x := by
    intro x
    have h := DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft dl dr (fun _ _ => Commute.all _ _))
      (residueMap U N p x)
    exact h.trans (hd x)
  have hright (s : S) : z ((b hi) s) = T.scalar s :=
    DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight' dl dr (fun _ _ => Commute.all _ _)) s
  have hzcomp : z.comp (a hi) = k := RingHom.ext hleft
  have hdp : (P hi).ring.dividedPowers.IsDPMorphism T.ring.dividedPowers z :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ (a hi) z (left_ideal U N p i hi)
      (left_dp U N p i hi) (hzcomp.symm ▸ hk)
  have hclosed (r : R) (y : (P hi).ring) (hy : Ideal.Quotient.mk (P hi).ring.ideal y = (P hi).closed (i r)) :
      Ideal.Quotient.mk T.ring.ideal (z y) = T.closed (i r) := by
    obtain ⟨x, rfl⟩ := baseEval_surjective U r
    have he : Ideal.Quotient.mk (P hi).ring.ideal y = Ideal.Quotient.mk (P hi).ring.ideal ((a hi) (alg x)) :=
      hy.trans (tensorClosed_spec U N p i hi x)
    exact (quotient_eq_of_dp hdp he).trans ((congrArg (Ideal.Quotient.mk T.ring.ideal) (hleft _)).trans (hq x))
  let f : (P hi) ⟶ T := ⟨z, hdp, fun r => (hleft _).trans (hc r),
    closed_natural_of_etale p i.toRingHom hi (Src := (P hi)) (Dst := T) z hdp hright hclosed⟩
  refine ⟨f, fun x => (hleft _).trans (hx x), ?_⟩
  intro g hg
  exact tensor_ext U N p i hi g f (fun x => (hg x).trans ((hleft _).trans (hx x)).symm)

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (V : Generators G R)
  (N : Normalized G) (p : Nat.Primes)
local instance residueFramePrime : Fact p.val.Prime := ⟨p.property⟩
local notation "U" n:arg => Generators.presentation V n

private def residueFrame : Frame (B := A ⧸ G.I) (p := p.val) (↥V.elems) Subtype.val where
  obj n := residueTarget (U n) N p
  vars n x := residueMap (U n) N p ((U n).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x))
  closed n x := by
    have h := residueClosed_spec (U n) N p (MvPolynomial.X x)
    have hx : (U n).baseEval (MvPolynomial.X x) = x.2.val := MvPolynomial.eval₂Hom_X' _ _ _
    exact h.symm.trans (congrArg (residueClosed (U n) N p) hx)
  lift n T v hv := residue_lift (U n) N p T v hv

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) S]
  (V : Generators G R) (N : Normalized G) (p : Nat.Primes)
  (i : R →ₐ[A ⧸ G.I] S)
local instance tensorFramePrime : Fact p.val.Prime := ⟨p.property⟩
local notation "U" n:arg => Generators.presentation V n

private def tensorFrame (hi : i.toRingHom.Etale) : Frame (B := A ⧸ G.I) (p := p.val) (↥V.elems) (fun x => i x.val) where
  obj n := tensorTarget (U n) N p i hi
  vars n x := left (U n) N p i hi ((U n).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x))
  closed n x := by
    have h := tensorClosed_spec (U n) N p i hi (MvPolynomial.X x)
    have hx : (U n).baseEval (MvPolynomial.X x) = x.2.val := MvPolynomial.eval₂Hom_X' _ _ _
    exact h.symm.trans (congrArg (tensorClosed (U n) N p i hi) (congrArg i hx))
  lift n T v hv := tensor_lift_vars (U n) N p i hi T v hv

end


section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] (N : Normalized G) (p : Nat.Primes)
  {C D : Chart f} (g : C ⟶ D)

private theorem chartEtale : (etaleAlgebraMap f g.base).hom.toRingHom.Etale := by
  have h : Etale ((Scheme.AffineEtale.Spec X).map g.base).left := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.base.left.unop)).mp h

local notation "U" => Generators.presentation (chartGenerators f C) 0
local notation "V" => Generators.presentation (chartGenerators f D) 0
local notation "ι" => CommAlgCat.Hom.hom (etaleAlgebraMap f (Chart.Hom.base g))
local notation "P" => onTensor (U) N p (ι) (chartEtale g)

-- A divided power map from the degree-zero envelope of D to the scalar
-- extension of that of C, preserving the closed fibre and Frobenius scalars.
private structure ReverseLift where
  hom : (V).pdEnvelope.object →+* P
  dp : (V).pdEnvelope.object.dividedPowers.IsDPMorphism (P).dividedPowers hom
  coeff : ∀ r : A ⧸ G.I, hom ((V).pdEnvelope.structureMap.toRingHom r) =
    left (U) N p (ι) (chartEtale g) ((U).pdEnvelope.structureMap.toRingHom r)
  scalars : ∀ x : MvPolynomial (D.Variables 0) A,
    hom (intoPD (V) x) ^ p.val = right (U) N p (ι) (chartEtale g) ((V).eval x)
  closed : ∀ (x : MvPolynomial (C.Variables 0) A) (y : MvPolynomial (D.Variables 0) A),
    (V).eval y = (ι) ((U).eval x) →
    Ideal.Quotient.mk (P).ideal (hom (intoPD (V) y)) =
      Ideal.Quotient.mk (P).ideal (left (U) N p (ι) (chartEtale g) (intoPD (U) x))

private theorem reverseLift_nonempty : Nonempty (ReverseLift N p g) := by
  obtain ⟨k, hk, hc, hs, hq⟩ := tensor_lift (U) (V) N p (ι) (chartEtale g)
  exact ⟨⟨k, hk, hc, hs, hq⟩⟩

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] (N : Normalized G) (p : Nat.Primes)
  {C D : Chart f} (g : C ⟶ D)
local instance chartFramePrime : Fact p.val.Prime := ⟨p.property⟩
local notation "U" n:arg => Generators.presentation (chartGenerators f C) n
local notation "V" n:arg => Generators.presentation (chartGenerators f D) n
local notation "ι" => CommAlgCat.Hom.hom (etaleAlgebraMap f (Chart.Hom.base g))
local notation "SFrame" => tensorFrame (chartGenerators f C) N p (ι) (chartEtale g)
local notation "DFrame" => residueFrame (chartGenerators f D) N p

private def labelMap (x : C.V) : D.V := ⟨g.base.left.unop x.val, g.labels _ x.property⟩

private def chartForward : (SFrame).obj 0 ⟶ (DFrame).obj 0 :=
  ((SFrame).lift 0 ((DFrame).obj 0) (fun x => (DFrame).vars 0 (0,labelMap g x.2))
    (fun x => (DFrame).closed 0 (0,labelMap g x.2))).exists.choose

private theorem chartForward_vars (x : C.V) :
    (chartForward N p g).hom ((SFrame).vars 0 (0,x)) = (DFrame).vars 0 (0,labelMap g x) :=
  ((SFrame).lift 0 ((DFrame).obj 0) (fun x => (DFrame).vars 0 (0,labelMap g x.2))
    (fun x => (DFrame).closed 0 (0,labelMap g x.2))).exists.choose_spec (0,x)

private def chartBackward (l : ReverseLift N p g) : (DFrame).obj 0 ⟶ (SFrame).obj 0 := by
  let T := (SFrame).obj 0
  let P := (DFrame).obj 0
  let d := (liftModP p.val T.char l.hom).choose
  have hd := (liftModP p.val T.char l.hom).choose_spec
  have hcomp : d.comp (residueMap (V 0) N p) = l.hom := RingHom.ext hd
  have hdp : P.ring.dividedPowers.IsDPMorphism T.ring.dividedPowers d :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ (residueMap (V 0) N p) d rfl
      (residueMap_dp (V 0) N p) (hcomp.symm ▸ l.dp)
  have hs (s : D.U.left.unop) : d (P.scalar s) = T.scalar s := by
    obtain ⟨x, rfl⟩ := (V 0).eval_surjective s
    exact (congrArg d (frob_apply (V 0) p x)).trans ((hd _).trans
      ((map_pow l.hom _ _).trans (l.scalars x)))
  have hr (r : C.U.left.unop) (y : P.ring) (hy : Ideal.Quotient.mk P.ring.ideal y = P.closed (ι r)) :
      Ideal.Quotient.mk T.ring.ideal (d y) = T.closed (ι r) := by
    obtain ⟨x, rfl⟩ := (U 0).eval_surjective r
    obtain ⟨w, hw⟩ := (V 0).eval_surjective (ι ((U 0).eval x))
    have hV := residueClosed_spec (V 0) N p (MvPolynomial.map (Ideal.Quotient.mk G.I) w)
    rw [(V 0).baseEval_map w, hw] at hV
    have hU := tensorClosed_spec (U 0) N p (ι) (chartEtale g) (MvPolynomial.map (Ideal.Quotient.mk G.I) x)
    rw [(U 0).baseEval_map x] at hU
    exact (quotient_eq_of_dp hdp (hy.trans hV)).trans
      ((congrArg (Ideal.Quotient.mk T.ring.ideal) (hd _)).trans ((l.closed x w hw).trans hU.symm))
  exact ⟨d, hdp, fun r => (hd _).trans (l.coeff r),
    closed_natural_of_etale p (ι).toRingHom (chartEtale g) (Src := P) (Dst := T) d hdp hs hr⟩

private theorem renameDiagonal_var {E L : Chart f} (g' : E ⟶ L) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : E.Variables a.len) :
    (renameDiagonal f (i := (E,a)) (j := (L,b)) (g',θ)).pdMap
      ((Generators.presentation (chartGenerators f E) a.len).pdEnvelope.algebraMap.toRingHom (MvPolynomial.X x)) =
    ((Generators.presentation (chartGenerators f L) b.len).pdEnvelope.algebraMap.toRingHom
      (MvPolynomial.X (Chart.substitute g' θ x))) := by
  let s := renameDiagonal f (i := (E,a)) (j := (L,b)) (g',θ)
  refine (RingHom.congr_fun s.pdMap_comp_algebraMap _).trans ?_
  apply congrArg (Generators.presentation (chartGenerators f L) b.len).pdEnvelope.algebraMap.toRingHom
  simp only [s, renameDiagonal, Substitution.reducedHom, Substitution.rename]
  exact (MvPolynomial.eval₂Hom_X' _ _ _).trans
    ((congrArg (MvPolynomial.map (Ideal.Quotient.mk G.I)) (MvPolynomial.rename_X _ _)).trans
      (MvPolynomial.map_X _ _))

private def residueSlotMap (E : Chart f) {a b : SimplexCategory} (θ : a ⟶ b) :
    (residueFrame (chartGenerators f E) N p).obj a.len ⟶ (residueFrame (chartGenerators f E) N p).obj b.len :=
  SlotSystem.slots (F := (residueFrame (chartGenerators f E) N p).toSlots) θ.toOrderHom (fun _ => 𝟙 _)

private def tensorSlotMap {a b : SimplexCategory} (θ : a ⟶ b) : (SFrame).obj a.len ⟶ (SFrame).obj b.len :=
  SlotSystem.slots (F := (SFrame).toSlots) θ.toOrderHom (fun _ => 𝟙 _)

private def forwardSlotMap (n : ℕ) : (SFrame).obj n ⟶ (DFrame).obj n :=
  SlotSystem.slots (F := (SFrame).toSlots) (G := (DFrame).toSlots) id (fun _ => chartForward N p g)

private theorem residueSlot_pdMap (E : Chart f) {a b : SimplexCategory} (θ : a ⟶ b) :
    (residueSlotMap N p E θ).hom.comp (residueMap (Generators.presentation (chartGenerators f E) a.len) N p) =
      (residueMap (Generators.presentation (chartGenerators f E) b.len) N p).comp
        (renameDiagonal f (i := (E,a)) (j := (E,b)) (𝟙 E, θ)).pdMap := by
  let G₁ := residueFrame (chartGenerators f E) N p
  let Ua := Generators.presentation (chartGenerators f E) a.len
  let Ub := Generators.presentation (chartGenerators f E) b.len
  let s := renameDiagonal f (i := (E,a)) (j := (E,b)) (𝟙 E, θ)
  let t := residueSlotMap N p E θ
  apply envelope_ext Ua _ (t.dp.comp _ (residueMap_dp Ua N p))
    ((residueMap_dp Ub N p).comp _ s.pdMap_isDPMorphism)
  · intro r
    exact (t.coeff r).trans (congrArg (residueMap Ub N p) (s.pdMap_structureMap r).symm)
  · intro x
    have h := Frame.slots_vars G₁ G₁ θ.toOrderHom (fun _ => 𝟙 _) x
    exact h.trans ((Frame.slot_vars G₁ b.len (θ.toOrderHom x.1) x.2).trans
      (congrArg (residueMap Ub N p) (renameDiagonal_var (𝟙 E) θ x).symm))

private theorem tensorSlot_pdMap {a b : SimplexCategory} (θ : a ⟶ b) :
    (tensorSlotMap N p g θ).hom.comp (left (U a.len) N p (ι) (chartEtale g)) =
      (left (U b.len) N p (ι) (chartEtale g)).comp
        (renameDiagonal f (i := (C,a)) (j := (C,b)) (𝟙 C, θ)).pdMap := by
  let s := renameDiagonal f (i := (C,a)) (j := (C,b)) (𝟙 C, θ)
  let t := tensorSlotMap N p g θ
  apply envelope_ext (U a.len) _ (t.dp.comp _ (left_dp (U a.len) N p (ι) (chartEtale g)))
    ((left_dp (U b.len) N p (ι) (chartEtale g)).comp _ s.pdMap_isDPMorphism)
  · intro r
    exact (t.coeff r).trans (congrArg (left (U b.len) N p (ι) (chartEtale g)) (s.pdMap_structureMap r).symm)
  · intro x
    have h := Frame.slots_vars (SFrame) (SFrame) θ.toOrderHom (fun _ => 𝟙 _) x
    exact h.trans ((Frame.slot_vars (SFrame) b.len (θ.toOrderHom x.1) x.2).trans
      (congrArg (left (U b.len) N p (ι) (chartEtale g)) (renameDiagonal_var (𝟙 C) θ x).symm))

private theorem forwardSlot_pdMap (a : SimplexCategory) :
    (forwardSlotMap N p g a.len).hom.comp (left (U a.len) N p (ι) (chartEtale g)) =
      (residueMap (V a.len) N p).comp (renameDiagonal f (i := (C,a)) (j := (D,a)) (g, 𝟙 a)).pdMap := by
  let s := renameDiagonal f (i := (C,a)) (j := (D,a)) (g, 𝟙 a)
  let t := forwardSlotMap N p g a.len
  apply envelope_ext (U a.len) _ (t.dp.comp _ (left_dp (U a.len) N p (ι) (chartEtale g)))
    ((residueMap_dp (V a.len) N p).comp _ s.pdMap_isDPMorphism)
  · intro r
    exact (t.coeff r).trans (congrArg (residueMap (V a.len) N p) (s.pdMap_structureMap r).symm)
  · intro x
    have h := Frame.slots_vars (SFrame) (DFrame) id (fun _ => chartForward N p g) x
    exact h.trans ((congrArg ((DFrame).slot a.len x.1).hom (chartForward_vars N p g x.2)).trans
      ((Frame.slot_vars (DFrame) a.len x.1 (labelMap g x.2)).trans
        (congrArg (residueMap (V a.len) N p) (renameDiagonal_var g (𝟙 a) x).symm)))

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (N : Normalized G) (k : Choice) (p : Nat.Primes)
local instance chartComparePrime : Fact p.val.Prime := ⟨p.property⟩
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))
local notation "Δ" => Functor.curry.obj (diagonals f N k ⋙ Q)
local notation "P" E:arg n:arg => Generators.presentation (chartGenerators f E) (SimplexCategory.len n)
private def liftedChart (E : Chart f) : CosimplicialObject (ModuleCat.{u} (etaleAlgebra f E.U)) :=
  ScalarBridge.liftCosimp (scalarCosimp f N k p E)
local notation "L" E:arg => liftedChart N k p E

private def residueDiagram (E : Chart f) : CosimplicialObject (ModuleCat.{u} (etaleAlgebra f E.U)) :=
  SlotSystem.diagram (Thickening.modFunctor (B := A ⧸ G.I) (S := etaleAlgebra f E.U) (p := p.val))
    (residueFrame (chartGenerators f E) N p).toSlots

private def residueTermIso (E : Chart f) (n : SimplexCategory) :
    (residueDiagram N p E).obj n ≅ (L E).obj n :=
  letI : Algebra A (P E n).pdEnvelope.object :=
    ((P E n).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
  quotientActionIso (A := A) p (frob (P E n) p)

private theorem residueTermIso_mk (E : Chart f) (n : SimplexCategory) (x : (P E n).pdEnvelope.object) :
    letI : Algebra A (P E n).pdEnvelope.object :=
      ((P E n).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
    (residueTermIso N k p E n).hom (residueMap (P E n) N p x) = (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x :=
  by
    let := ((P E n).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
    exact quotientActionIso_mk (A := A) p (frob (P E n) p) x

private theorem residueTerm_natural (E : Chart f) {a b : SimplexCategory} (θ : a ⟶ b) :
    (residueDiagram N p E).map θ ≫ (residueTermIso N k p E b).hom =
      (residueTermIso N k p E a).hom ≫ (L E).map θ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p.val : (P E a).pdEnvelope.object)}) y
  let s := renameDiagonal f (i := (E,a)) (j := (E,b)) (𝟙 E,θ)
  have he : (residueDiagram N p E).map θ (residueMap (P E a) N p x) =
      residueMap (P E b) N p (s.pdMap x) := RingHom.congr_fun (residueSlot_pdMap N p E θ) x
  have hm := ModuleCat.ExtendScalars.map_tmul (Ideal.Quotient.mk (Iₚ))
    (diagonalMap f (i := (E,a)) (j := (E,b)) (𝟙 E,θ)) 1 x
  exact (congrArg (residueTermIso N k p E b).hom he).trans
    ((residueTermIso_mk N k p E b (s.pdMap x)).trans
      (hm.symm.trans (congrArg ((L E).map θ) (residueTermIso_mk N k p E a x).symm)))

private def residueIso (E : Chart f) : residueDiagram N p E ≅ L E :=
  NatIso.ofComponents (residueTermIso N k p E) (residueTerm_natural N k p E)

variable {C D : Chart f} (g : C ⟶ D)
local notation "ι" => CommAlgCat.Hom.hom (etaleAlgebraMap f (Chart.Hom.base g))
local notation "T" => ModuleCat.extendScalars (AlgHom.toRingHom (ι))
local notation "SF" => tensorFrame (chartGenerators f C) N p (ι) (chartEtale g)
local notation "DF" => residueFrame (chartGenerators f D) N p

private def tensorDiagram : CosimplicialObject (ModuleCat.{u} (etaleAlgebra f D.U)) :=
  SlotSystem.diagram (Thickening.modFunctor (B := A ⧸ G.I) (S := etaleAlgebra f D.U) (p := p.val)) (SF).toSlots

private def tensorTermIso (n : SimplexCategory) : (tensorDiagram N p g).obj n ≅ (L C ⋙ T).obj n :=
  flipModuleIso (ι).toRingHom (frob (P C n) p) ≪≫ (T).mapIso (residueTermIso N k p C n)

private theorem tensorTermIso_left (n : SimplexCategory) (x : (P C n).pdEnvelope.object) :
    letI : Algebra A (P C n).pdEnvelope.object :=
      ((P C n).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
    letI : Algebra (etaleAlgebra f C.U) (etaleAlgebra f D.U) := (ι).toRingHom.toAlgebra
    (tensorTermIso N k p g n).hom (left (P C n) N p (ι) (chartEtale g) x) =
      (1 : (etaleAlgebra f D.U)) ⊗ₜ[(etaleAlgebra f C.U)] (show (L C).obj n from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x) := by
  let : Algebra A (P C n).pdEnvelope.object :=
    ((P C n).pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra
  let : Algebra (etaleAlgebra f C.U) (etaleAlgebra f D.U) := (ι).toRingHom.toAlgebra
  let : Algebra (etaleAlgebra f C.U) (residue (P C n) N p) := (frob (P C n) p).toAlgebra
  have h₁ := flipModuleIso_tmul (ι).toRingHom (frob (P C n) p) (residueMap (P C n) N p x) (1 : (etaleAlgebra f D.U))
  have h₂ := ModuleCat.ExtendScalars.map_tmul (ι).toRingHom (residueTermIso N k p C n).hom 1
    (residueMap (P C n) N p x)
  exact (congrArg ((T).map (residueTermIso N k p C n).hom) h₁).trans
    (h₂.trans (congrArg ((1 : (etaleAlgebra f D.U)) ⊗ₜ[(etaleAlgebra f C.U)] ·) (residueTermIso_mk N k p C n x)))

private theorem tensor_hom_ext_left (n : SimplexCategory) {M : ModuleCat.{u} (etaleAlgebra f D.U)}
    (a b : (tensorDiagram N p g).obj n ⟶ M)
    (h : ∀ x : (P C n).pdEnvelope.object,
      a (left (P C n) N p (ι) (chartEtale g) x) = b (left (P C n) N p (ι) (chartEtale g) x)) : a = b := by
  let : Algebra (etaleAlgebra f C.U) (etaleAlgebra f D.U) := (ι).toRingHom.toAlgebra
  let : Algebra (etaleAlgebra f C.U) (residue (P C n) N p) := (frob (P C n) p).toAlgebra
  apply tensor_hom_ext (ι).toRingHom (frob (P C n) p) a b
  intro y s
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have e : (show (tensorDiagram N p g).obj n from (residueMap (P C n) N p x) ⊗ₜ[(etaleAlgebra f C.U)] s) =
      s • (show (tensorDiagram N p g).obj n from left (P C n) N p (ι) (chartEtale g) x) :=
    tensor_tmul_eq (ι).toRingHom (frob (P C n) p) (residueMap (P C n) N p x) s
  exact (congrArg a e).trans ((map_smul a.hom s _).trans
    ((congrArg (s • ·) (h x)).trans ((map_smul b.hom s _).symm.trans (congrArg b e.symm))))

private theorem tensorTerm_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    (tensorDiagram N p g).map θ ≫ (tensorTermIso N k p g b).hom =
      (tensorTermIso N k p g a).hom ≫ (L C ⋙ T).map θ := by
  apply tensor_hom_ext_left N p g a
  intro x
  let : Algebra (etaleAlgebra f C.U) (etaleAlgebra f D.U) := (ι).toRingHom.toAlgebra
  let s := renameDiagonal f (i := (C,a)) (j := (C,b)) (𝟙 C, θ)
  have he : (tensorDiagram N p g).map θ (left (P C a) N p (ι) (chartEtale g) x) =
      left (P C b) N p (ι) (chartEtale g) (s.pdMap x) := RingHom.congr_fun (tensorSlot_pdMap N p g θ) x
  have hm : (L C).map θ (show (L C).obj a from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x) =
      (show (L C).obj b from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] s.pdMap x) := ModuleCat.ExtendScalars.map_tmul (Ideal.Quotient.mk (Iₚ))
    (diagonalMap f (i := (C,a)) (j := (C,b)) (𝟙 C,θ)) 1 x
  have hA := tensorTermIso_left N k p g a x
  have hB := tensorTermIso_left N k p g b (s.pdMap x)
  have ht := ModuleCat.ExtendScalars.map_tmul (ι).toRingHom ((L C).map θ) 1
    (show (L C).obj a from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x)
  exact (congrArg (tensorTermIso N k p g b).hom he).trans
    (hB.trans ((congrArg (fun z : (L C).obj b =>
      (1 : etaleAlgebra f D.U) ⊗ₜ[etaleAlgebra f C.U] z) hm.symm).trans
      (ht.symm.trans (congrArg ((L C ⋙ T).map θ) hA.symm))))

private def tensorIso : tensorDiagram N p g ≅ L C ⋙ T :=
  NatIso.ofComponents (tensorTermIso N k p g) (tensorTerm_natural N k p g)

private def forwardDiagram : tensorDiagram N p g ⟶ residueDiagram N p D :=
  SlotSystem.along (F := (SF).toSlots) (G := (DF).toSlots) Thickening.modFunctor (chartForward N p g)

private def extendedChartMap : L C ⋙ T ⟶ L D :=
  ScalarBridge.extendCosimpMor (scalarCosimp f N k p C) (scalarCosimp f N k p D)
    (ι).toRingHom ((Δ).map g) (scalarCosimp_natural f N k p g)

private theorem forward_comm : forwardDiagram N p g ≫ (residueIso N k p D).hom =
    (tensorIso N k p g).hom ≫ extendedChartMap N k p g := by
  apply NatTrans.ext
  funext a
  apply tensor_hom_ext_left N p g a
  intro x
  let : Algebra (etaleAlgebra f C.U) (etaleAlgebra f D.U) := (ι).toRingHom.toAlgebra
  let s := renameDiagonal f (i := (C,a)) (j := (D,a)) (g, 𝟙 a)
  have he : (forwardDiagram N p g).app a (left (P C a) N p (ι) (chartEtale g) x) =
      residueMap (P D a) N p (s.pdMap x) := RingHom.congr_fun (forwardSlot_pdMap N p g a) x
  have hm := ModuleCat.ExtendScalars.map_tmul (Ideal.Quotient.mk (Iₚ))
    (diagonalMap f (i := (C,a)) (j := (D,a)) (g,𝟙 a)) 1 x
  have hA := tensorTermIso_left N k p g a x
  have hB := residueTermIso_mk N k p D a (s.pdMap x)
  let e := ScalarBridge.liftCosimpMor (scalarCosimp f N k p C) (scalarCosimp f N k p D)
    (ι).toRingHom ((Δ).map g) (scalarCosimp_natural f N k p g)
  have ht := ModuleCat.ExtendScalars.map_tmul (ι).toRingHom (e.app a) 1
    (show (L C).obj a from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x)
  let c := (ModuleCat.extendRestrictScalarsAdj (ι).toRingHom).counit.app ((L D).obj a)
  have hc := ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (ι).toRingHom ((L D).obj a)
    (e.app a (show (L C).obj a from (1 : A ⧸ (Iₚ)) ⊗ₜ[A] x))
  exact (congrArg (residueTermIso N k p D a).hom he).trans
    (hB.trans (hm.symm.trans (hc.symm.trans ((congrArg c ht.symm).trans
      (congrArg ((extendedChartMap N k p g).app a) hA.symm)))))

private theorem extendedChart_quasi (l : ReverseLift N p g) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} (etaleAlgebra f D.U))).map (extendedChartMap N k p g)) := by
  let F := alternatingCofaceMapComplex (ModuleCat.{u} (etaleAlgebra f D.U))
  let h := SlotSystem.homotopyEquiv (F := (SF).toSlots) (G := (DF).toSlots)
    Thickening.modFunctor (chartForward N p g) (chartBackward N p g l)
  have hq : QuasiIso (F.map (forwardDiagram N p g)) :=
    (SlotSystem.homotopyEquiv_hom (F := (SF).toSlots) (G := (DF).toSlots)
      Thickening.modFunctor (chartForward N p g) (chartBackward N p g l)) ▸ h.quasiIso_hom
  have hs : F.map (forwardDiagram N p g) ≫ (F.mapIso (residueIso N k p D)).hom =
      (F.mapIso (tensorIso N k p g)).hom ≫ F.map (extendedChartMap N k p g) :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (forward_comm N k p g)).trans (F.map_comp _ _))
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (F.mapIso (tensorIso N k p g))
    (F.mapIso (residueIso N k p D)) hs.symm)).mp hq

end

end Relative

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (N : Normalized G) (k : Choice) (p : Nat.Primes) (i : ℕ)
local notation "Iₚ" => Ideal.span {((Subtype.val p : ℕ) : A)}
local notation "Q" => ModuleCat.extendScalars (Ideal.Quotient.mk (Iₚ)) ⋙
  ModuleCat.restrictScalars (Ideal.Quotient.mk (Iₚ))
local notation "Δ" => Functor.curry.obj (diagonals f N k ⋙ Q)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "Sc" => HomologicalComplex.shortComplexFunctor (ModuleCat A) (ComplexShape.up ℕ) i

private def chartSc (C : Chart f) : ShortComplex (ModuleCat.{u} A) :=
  (Sc).obj ((Alt).obj ((Δ).obj C))

private def chartScAction (C : Chart f) : C.U.left.unop →+* CategoryTheory.End (chartSc N k p i C) :=
  ScalarBridge.scAction (scalarCosimp f N k p C) i

private def chartScMap {C D : Chart f} (g : C ⟶ D) : chartSc N k p i C ⟶ chartSc N k p i D :=
  (Sc).map ((Alt).map ((Δ).map g))

private theorem chartSc_natural {C D : Chart f} (g : C ⟶ D) (r : C.U.left.unop) :
    (chartScAction N k p i C r).asHom ≫ chartScMap N k p i g =
      chartScMap N k p i g ≫ (chartScAction N k p i D (g.base.left.unop r)).asHom :=
  ScalarBridge.sc_natural (scalarCosimp f N k p C) (scalarCosimp f N k p D) i
    g.base.left.unop.hom ((Δ).map g) (scalarCosimp_natural f N k p g) r

/-- Paper: Complete (II.3.7.1.14), pp. 205–206. For the cochain map after scalar
extension, the degree-zero divided power lift gives a quasi-isomorphism. -/
private theorem chartSc_extended_iso {C D : Chart f} (g : C ⟶ D)
    (l : Relative.ReverseLift N p g) :
    IsIso (ShortComplex.homologyMap (ScalarBridge.extendMor (chartScAction N k p i C)
      (chartScAction N k p i D) g.base.left.unop.hom (chartScMap N k p i g)
      (chartSc_natural N k p i g))) := by
  exact ScalarBridge.shortIso_of_quasiIso (scalarCosimp f N k p C) (scalarCosimp f N k p D) i
    g.base.left.unop.hom ((Δ).map g) (scalarCosimp_natural f N k p g)
    (Relative.extendedChart_quasi N k p g l)

end

section
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- A diagram on charts comes by extension of scalars from each fixed chart
on its under category. Only the additive groups of the values are identified. -/
@[expose] public def Cartesian (H : Chart f ⥤ ModuleCat.{u} A) : Prop :=
  ∀ C : Chart f, ∃ (M : ModuleCat.{u} C.U.left.unop)
    (e : ∀ {D : Chart f} (g : C ⟶ D), letI := g.base.left.unop.hom.toAlgebra
      (D.U.left.unop ⊗[C.U.left.unop] M) ≃+ H.obj D),
    ∀ {D E : Chart f} (g : C ⟶ D) (u : D ⟶ E) (x : D.U.left.unop) (m : M),
      letI := g.base.left.unop.hom.toAlgebra
      letI := (g ≫ u).base.left.unop.hom.toAlgebra
      H.map u (e g (x ⊗ₜ[C.U.left.unop] m)) =
        e (g ≫ u) ((u.base.left.unop x) ⊗ₜ[C.U.left.unop] m)

/-- Transport the tensor description along an isomorphism of diagrams. -/
public theorem Cartesian.of_iso {H L : Chart f ⥤ ModuleCat.{u} A} (j : H ≅ L)
    (h : Cartesian H) : Cartesian L := by
  intro C
  obtain ⟨M, e, he⟩ := h C
  refine ⟨M, fun {D} g => (e g).trans (j.app D).toLinearEquiv.toAddEquiv, ?_⟩
  intro D E g u x m
  let := g.base.left.unop.hom.toAlgebra
  exact (ConcreteCategory.congr_hom (j.hom.naturality u).symm (e g (x ⊗ₜ[C.U.left.unop] m))).trans
    (congrArg (j.hom.app E) (he g u x m))

private theorem cartesian_of_bijective {H : Chart f ⥤ ModuleCat.{u} A} (T : ChartAction H)
    (h : ∀ {C D : Chart f} (g : C ⟶ D), Function.Bijective (T.baseChange g)) :
    Cartesian H := by
  intro C
  let := T.act C
  exact ⟨ModuleCat.of C.U.left.unop (H.obj C), fun {D} g =>
    letI := g.base.left.unop.hom.toAlgebra
    letI := T.act D
    (LinearEquiv.ofBijective (T.baseChange g) (h g)).toAddEquiv,
    fun g u x m => T.natural g u x m⟩

private theorem cartesian_zero {H : Chart f ⥤ ModuleCat.{u} A}
    (h : ∀ C, IsZero (H.obj C)) : Cartesian H := by
  intro C
  let M := ModuleCat.of C.U.left.unop (Fin 0 → C.U.left.unop)
  have hm : Subsingleton M := inferInstanceAs (Subsingleton (Fin 0 → C.U.left.unop))
  have hz (D : Chart f) : Subsingleton (H.obj D) := ModuleCat.isZero_iff_subsingleton.mp (h D)
  refine ⟨M, ?_, fun {_ E} _ _ _ _ => @Subsingleton.elim _ (hz E) _ _⟩
  intro D g
  let := g.base.left.unop.hom.toAlgebra
  exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

variable [Smooth f] (N : Normalized G) (k : Choice) (p : Nat.Primes) (i : ℕ)

/-- Paper: Complete (II.3.7.1.14), pp. 205–206. Étale base change on a single
arrow of smooth affine presentations. On the ordinary divided power diagonal
modulo `p`, given a reverse lift in degree zero, the base change map
`x ⊗ m ↦ x • g⁎m` is bijective in cohomology. The lift respects the
coefficients, Frobenius scalars and the reduction to the closed fibre. -/
private theorem baseChange_of_lift {C D : Chart f} (g : C ⟶ D)
    (l : Relative.ReverseLift N p g) :
    Function.Bijective ((action N k p i).baseChange g) := by
  let I := g.base.left.unop.hom
  let := I.toAlgebra
  have : Algebra.Etale C.U.left.unop D.U.left.unop := Relative.chartEtale g
  have hf : I.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let := (action N k p i).act C
  let := (action N k p i).act D
  let M := ScalarBridge.actionObj (chartSc N k p i C).homology
    ((applyEnd (ShortComplex.homologyFunctor _) (chartSc N k p i C)).comp (chartScAction N k p i C))
  let L := ScalarBridge.actionObj (chartSc N k p i D).homology
    ((applyEnd (ShortComplex.homologyFunctor _) (chartSc N k p i D)).comp (chartScAction N k p i D))
  let b : (ModuleCat.extendScalars I).obj M ⟶ L :=
    ModuleCat.ofHom (X := (ModuleCat.extendScalars I).obj M) (Y := L) ((action N k p i).baseChange g)
  have hb (z : (chartSc N k p i C).homology) :
      b ((ModuleCat.extendRestrictScalarsAdj I).unit.app _ z) =
        ShortComplex.homologyMap (chartScMap N k p i g) z :=
    ((action N k p i).baseChange_apply g 1 z).trans (one_smul _ _)
  have hbij := ScalarBridge.bijective (chartScAction N k p i C) (chartScAction N k p i D)
    I hf (chartScMap N k p i g) (chartSc_natural N k p i g) (chartSc_extended_iso N k p i g l) b hb
  exact hbij

/-- The cohomology of the divided power diagonal is given by tensor products
over any fixed affine presentation, compatibly with substitution. -/
public theorem pd_cartesian (i : ℤ) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    Cartesian ((pdCochains f N k p).homology i) := by
  rcases lt_or_ge i 0 with h | h
  · exact cartesian_zero (negative f N k p i h)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact Cartesian.of_iso (cohomologyIso f N k p n)
    (cartesian_of_bijective (action N k p n) (fun g =>
      baseChange_of_lift N k p n g (Relative.reverseLift_nonempty N p g).some))

end

end Masullo.PartII.Chapter3.EtaleRestriction.Fractions
