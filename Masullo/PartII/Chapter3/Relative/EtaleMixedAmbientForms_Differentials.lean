module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalForms
public import StacksFrontier.RingTheory.DeRham.Complex

/-!
# Ordinary relative forms for an extended divided power ideal

Complete II.3.5.2.2, p. 189, and GB Remark 2.2.3, p. 8. The graph of a
relative derivation agrees with the zero section on the base. The divided
power product and sum rules (in `IsDPMorphism.on_span`) therefore give the
chain rule on the whole extended ideal.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AmbientForms

open CategoryTheory Crystalline DividedPowers VerticalForms

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (X : Cris S)

/-- A relative derivation automatically respects the PD structure on an extended ideal. -/
theorem chainRule (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {L : Type u} [AddCommGroup L] [Module X.B L] [Module A L] [IsScalarTower A X.B L]
    (d : Derivation A X.B L) (k : ℕ) (x : X.B) (hx : x ∈ X.B.ideal) :
    d (X.B.dividedPowers.dpow (k + 1) x) = X.B.dividedPowers.dpow k x • d x := by
  let : Module X.Bᵐᵒᵖ L := Module.compHom L (RingEquiv.toOpposite X.B).symm.toRingHom
  let : IsCentralScalar X.B L := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨z, hz, hp⟩ := (X.graph_pd_iff (0 : Derivation A X.B L)).mpr
    (by intros; rw [FunLike.coe_zero, Pi.zero_apply, Pi.zero_apply, smul_zero])
  let q : X.B →+* TrivSqZeroExt X.B L := {
    toFun := fun b ↦ (b, d b)
    map_one' := TrivSqZeroExt.ext rfl d.map_one_eq_zero
    map_zero' := TrivSqZeroExt.ext rfl d.map_zero
    map_add' := fun a b ↦ TrivSqZeroExt.ext rfl (d.map_add a b)
    map_mul' := fun a b ↦ TrivSqZeroExt.ext rfl (d.leibniz a b) }
  have eq (a : A) : q (algebraMap A X.B a) = z (algebraMap A X.B a) := by
    rw [hz]
    exact TrivSqZeroExt.ext rfl (d.map_algebraMap a)
  have pd : A.dividedPowers.IsDPMorphism X.B.dividedPowers (algebraMap A X.B) := by
    obtain ⟨δ, ha, hb⟩ := X.compatible
    exact ⟨h.ge, fun y hy ↦ (hb.dpow_comp _ (h.ge (Ideal.mem_map_of_mem _ hy))).symm.trans
      (ha.dpow_comp y hy)⟩
  refine (X.graph_pd_iff d).mp ⟨q, fun _ ↦ rfl, ?_⟩ k x hx
  refine IsDPMorphism.on_span _ _ (S := (algebraMap A X.B) '' A.ideal) h ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [eq]
    exact hp.ideal_comp (Ideal.mem_map_of_mem _ (h.ge (Ideal.mem_map_of_mem _ ha)))
  · rintro i _ ⟨a, ha, rfl⟩
    rw [eq, hp.dpow_comp _ (h.ge (Ideal.mem_map_of_mem _ ha)), pd.dpow_comp _ ha, eq]

section

private def pdD (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) :
    DividedPowerDerivation A X.B (algebraMap A X.B) (KaehlerDifferential A X.B) where
  toDerivation := (KaehlerDifferential.D A X.B).restrictScalars ℤ
  map_ringHom' := (KaehlerDifferential.D A X.B).map_algebraMap
  map_dpow' n hn x hx := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact chainRule X h (KaehlerDifferential.D A X.B) k x hx

private def ordinaryD [Module A X.Omega] [IsScalarTower A X.B X.Omega] :
    Derivation A X.B X.Omega where
  toFun := X.d
  map_add' := X.d.map_add
  map_smul' a b := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul X.B a (X.d b)]
    rw [Algebra.smul_def, X.d.leibniz, X.d.map_ringHom, smul_zero, add_zero]
  map_one_eq_zero' := X.d.toDerivation.map_one_eq_zero
  leibniz' := X.d.leibniz

end

/-- The universal PD differential module is the ordinary Kähler module. -/
def omega (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) :
    X.Omega ≃ₗ[X.B] KaehlerDifferential A X.B :=
  letI : Module A X.Omega := Module.compHom X.Omega (algebraMap A X.B)
  letI : IsScalarTower A X.B X.Omega := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let l := (X.d_universal (pdD X h)).choose
  let r : KaehlerDifferential A X.B →ₗ[X.B] X.Omega :=
    (ordinaryD X).liftKaehlerDifferential
  have hl (b : X.B) : l (X.d b) = KaehlerDifferential.D A X.B b :=
    (X.d_universal (pdD X h)).choose_spec.1 b
  have hr (b : X.B) : r (KaehlerDifferential.D A X.B b) = X.d b :=
    Derivation.liftKaehlerDifferential_comp_D (ordinaryD X) b
  LinearEquiv.ofLinearMap l r (by
    ext b
    exact (congrArg l (hr b)).trans (hl b)) (by
    exact (X.d_universal X.d).unique (fun b ↦ by rw [LinearMap.comp_apply, hl, hr])
      (fun _ ↦ rfl))

theorem omega_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (b : X.B) :
    omega X h (X.d b) = KaehlerDifferential.D A X.B b :=
  (X.d_universal (pdD X h)).choose_spec.1 b

section

private def exteriorEquiv {R V W : Type u} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) (k : ℕ) :
    (⋀[R]^k V) ≃ₗ[R] (⋀[R]^k W) :=
  LinearEquiv.ofLinearMap (exteriorPower.map k e.toLinearMap)
    (exteriorPower.map k e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, e.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, e.symm_comp, exteriorPower.map_id])

private def term (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) (k : ℕ) :
    ((D S).obj X).X k ≃ₗ[A] (KaehlerDifferential.deRhamComplex A X.B).X k :=
  let e := exteriorEquiv (omega X h) k
  (exterior X k).trans
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun a t ↦ (e.map_smul (algebraMap A X.B a) t).trans
        (IsScalarTower.algebraMap_smul X.B a (e t)) }

private theorem term_word (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    term X h k (word X m w) =
      m • exteriorPower.ιMulti X.B k (fun i ↦ KaehlerDifferential.D A X.B (w i)) := by
  change exteriorPower.map k (omega X h).toLinearMap (exterior X k (word X m w)) = _
  rw [exterior_word, map_smul, exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def, LinearEquiv.coe_toLinearMap, omega_apply]

end

/-- Paper: Complete II.3.5.2.2, p. 189. The structure crystal complex on the
ambient object is the ordinary Stacks de Rham complex, including its differential. -/
def ordinary (h : X.B.ideal = A.ideal.map (algebraMap A X.B)) :
    (D S).obj X ≅ KaehlerDifferential.deRhamComplex A X.B :=
  HomologicalComplex.Hom.isoOfComponents (fun k ↦ (term X h k).toModuleIso) (by
    intro k j hkj
    change k + 1 = j at hkj
    subst j
    apply word_ext X k
    intro m w
    change (KaehlerDifferential.deRhamComplex A X.B).d k (k+1)
      (term X h k (word X m w)) = term X h (k+1) (((D S).obj X).d k (k+1) (word X m w))
    rw [d_word, term_word, term_word, one_smul]
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := A) k (Fin.cons m w))

theorem ordinary_apply (h : X.B.ideal = A.ideal.map (algebraMap A X.B))
    {k : ℕ} (m : X.B) (w : Fin k → X.B) :
    (ordinary X h).hom.f k (word X m w) =
      m • exteriorPower.ιMulti X.B k (fun i ↦ KaehlerDifferential.D A X.B (w i)) :=
  term_word X h m w

end Masullo.PartII.Chapter3.EtaleMixed.AmbientForms
