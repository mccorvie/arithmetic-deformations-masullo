module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolReduction
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CartierSymbols_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. Inverse Cartier on the ordered symbols.

After evaluation at 1, the cyclotomic divisor specializes to p. Cancel its
powers on integral forms before reducing the comparison modulo p. Both
complexes have p-torsion-free terms, so this preserves the quasi-isomorphism. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
open TaylorNerve
open KaehlerDifferential
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "H" => algebraMap S Habiro h
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℕ))
local notation "GZ[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

section Reduction

variable {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) (t : A)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj f)
local notation "extF" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℕ)
local notation "resF" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) (ComplexShape.up ℕ)

private theorem principal (hs : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    (M : ModuleCat.{0} A) :
    Function.Exact (fun x : M => t • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  obtain ⟨h₁,h₂⟩ := IntegralNerve.residue_exact f M ⟨hs,hk⟩
  exact ⟨fun x => (h₂ x).trans (exists_congr fun _ => eq_comm), h₁⟩

/-- The quotient unit on complexes, after restricting scalars. -/
private def reductionUnit (K : CochainComplex (ModuleCat.{0} A) ℕ) :
    K ⟶ (resF).obj ((extF).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem reduction_shortExact (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t}) (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ w : (t • 𝟙 K) ≫ reductionUnit f K = 0,
      (ShortComplex.mk (t • 𝟙 K) (reductionUnit f K) w).ShortExact := by
  have w : (t • 𝟙 K) ≫ reductionUnit f K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((principal f t hs hk (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hsur⟩ := principal f t hs hk (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hsur

/-- Compare the multiplication sequences of the two complexes over the source ring.
Restriction of scalars detects quasi-isomorphisms. -/
private theorem reduction_quasiIso (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t})
    {P K : CochainComplex (ModuleCat.{0} A) ℕ} (q : P ⟶ K) [QuasiIso q]
    (hP : ∀ i, IsSMulRegular (P.X i) t) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    QuasiIso ((extF).map q) := by
  obtain ⟨wP, sP⟩ := reduction_shortExact f t hs hk P hP
  obtain ⟨wK, sK⟩ := reduction_shortExact f t hs hk K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := q
      τ₂ := q
      τ₃ := (resF).map ((extF).map q)
      comm₁₂ := by
        change q ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (q.f i)).symm }
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)).mp
  exact HomologySequence.quasiIso_τ₃ a sP sK (by assumption) (by assumption)

end Reduction

section Regularity

-- To cancel t modulo r, first cancel r modulo t, then cancel t before reduction.
private theorem interchange {R : Type} [CommRing R] (t r : R) (M : ModuleCat.{0} R)
    (ht : IsSMulRegular M t)
    (hr : IsSMulRegular ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).obj M)
      (Ideal.Quotient.mk (Ideal.span {t}) r))
    (x y : M) (he : t • x = r • y) : ∃ z : M, x = r • z := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let u := (ModuleCat.extendRestrictScalarsAdj q).unit.app M
  have h₀ : u (r • y) = 0 := ((StageDecalage.unit_exact t M).1 _).mpr ⟨x, he⟩
  have h₁ : u y = 0 := by
    have h : q r • (show (ModuleCat.extendScalars q).obj M from u y) = 0 :=
      (map_smul u.hom r y).symm.trans h₀
    exact hr (h.trans (smul_zero _).symm)
  obtain ⟨z, rfl⟩ := ((StageDecalage.unit_exact t M).1 _).mp h₁
  exact ⟨z, ht (he.trans (smul_comm r t z))⟩

private theorem aug_cycl (p : Nat.Primes) : aug t[p.val] = (p.val : ℤ) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [aug_polynomial, cycl, Polynomial.eval_one_cyclotomic_prime]

private theorem aug_regular (p : Nat.Primes) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular ((ModuleCat.extendScalars aug).obj (E[A].X i)) (p.val : ℤ) := by
  let q := Ideal.Quotient.mk (Ideal.span {t[p.val]})
  have hr := term_regular p A q ⟨RingHom.id _, RingHom.Flat.id _, rfl⟩ i
  have ht := habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val) i
  let M := E[A].X i
  let u := (ModuleCat.extendRestrictScalarsAdj aug).unit.app M
  obtain ⟨hs,hk⟩ := IntegralNerve.residue_exact aug M aug_quotient
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨y,rfl⟩ := hs x
  rw [← aug_cycl p] at hx
  have hy : u (t[p.val] • y) = 0 := (map_smul u.hom _ y).trans hx
  obtain ⟨w,hw⟩ := (hk _).mp hy
  exact (hk _).mpr (interchange t[p.val] H M ht hr y w hw)

private theorem terms_regular (p : Nat.Primes) (A : SmoothZ) (m : ℕ) :
    IsSMulRegular ((G[aug].obj (totalComplex habiroData A)).X m) (p.val : ℤ) := by
  let e := ((ModuleCat.extendScalars aug).mapIso (J[A,m]).symm).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective (aug_regular p A m)

private theorem forms_regular (p : Nat.Primes) (A : SmoothZ) (m : ℕ) :
    IsSMulRegular ((deRham.obj A).X m) (p.val : ℤ) := by
  let L := A.obj
  have : Algebra.Smooth ℤ L := A.property
  let X := ↥(⋀[L]^m Ω[L⁄ℤ])
  have : Module.Projective L X := exteriorPower.instProjective m
  have : Module.Flat L X := Module.Flat.of_projective
  have : Module.Flat ℤ X := Module.Flat.trans ℤ L X
  exact Module.Flat.isSMulRegular_of_isRegular (M := X)
    (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero))

end Regularity

section Evaluation

open ClassicalCartier exteriorPower

-- Each differential contributes one factor of p, including the empty product in degree zero.
private theorem powers {L : Type} [CommRing L] (p m : ℕ) (a : L) (x : Fin m → L) :
    a ^ p • ιMulti L m (fun i => D ℤ L (x i ^ p)) =
      (p : ℤ) ^ m • cartier ℤ p m a x := by
  have h (i : Fin m) : D ℤ L (x i ^ p) = (p : L) • (x i ^ (p-1) • D ℤ L (x i)) := by
    rw [Derivation.leibniz_pow, Nat.cast_smul_eq_nsmul]
  simp only [h]
  rw [AlternatingMap.map_smul_univ _ (fun _ => (p : L)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_comm, ← Nat.cast_pow, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rfl

private theorem integral_divided (A : SmoothZ) (p : Nat.Primes) :
    ∃ g : G[aug].obj (totalComplex habiroData A) ⟶ deRham.obj A, QuasiIso g ∧
      ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (w : (totalComplex habiroData A).X m),
        (t[p.val] ^ m) • w = numerator p A m a x →
          g.f m ((1 : ℤ) ⊗ₜ[Habiro,aug] w) = cartier ℤ p.val m a x := by
  obtain ⟨g,hg,he⟩ := IntegralNerve.integral A
  refine ⟨g,hg,fun m a x w hw => ?_⟩
  let M := (totalComplex habiroData A).X m
  let u := (ModuleCat.extendRestrictScalarsAdj aug).unit.app M
  have h₁ : (p.val : ℤ) ^ m • residue aug M w = residue aug M (numerator p A m a x) := by
    rw [← aug_cycl p, ← map_pow]
    exact (map_smul u.hom (t[p.val] ^ m) w).symm.trans (congrArg u hw)
  refine IsSMulRegular.pow m (forms_regular p A m) ?_
  exact (map_smul (g.f m).hom ((p.val : ℤ) ^ m) (residue aug M w)).symm.trans
    ((congrArg (g.f m) h₁).trans ((he p m a x).trans (powers p.val m a x)))

private theorem cartier_baseChange (k : Type) [CommRing k] (A : SmoothZ) (p m : ℕ)
    (a : A.obj) (x : Fin m → A.obj) :
    (NaturalForms.baseChangeIso k A).hom.f m
      ((1 : k) ⊗ₜ[ℤ,algebraMap ℤ k] (cartier ℤ p m a x)) =
        cartier k p m ((1 : k) ⊗ₜ[ℤ] a) (fun i => (1 : k) ⊗ₜ[ℤ] x i) := by
  let u : A.obj →+* k ⊗[ℤ] A.obj := Algebra.TensorProduct.includeRight.toRingHom
  have he : cartier ℤ p m a x = (a ^ p * ∏ i, x i ^ (p-1)) •
      ιMulti A.obj m (fun i => D ℤ A.obj (x i)) := by
    rw [cartier, AlternatingMap.map_smul_univ, mul_smul]
  rw [he, NaturalForms.baseChangeIso_hom_tmul]
  change u _ • ιMulti (k ⊗[ℤ] A.obj) m (fun i => D k _ (u (x i))) =
    cartier k p m (u a) (fun i => u (x i))
  rw [cartier, AlternatingMap.map_smul_univ, map_mul, map_prod, mul_smul]
  simp only [map_pow]

local notation "f[" p "]" => RingHom.comp (algebraMap ℤ (ZMod (Subtype.val p))) aug

private theorem modComparison (A : SmoothZ) (p : Nat.Primes) :
    ∃ g : G[f[p]].obj (totalComplex habiroData A) ⟶ deRhamComplexOver (ZMod p.val) A,
      QuasiIso g ∧ ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj)
        (w : (totalComplex habiroData A).X m), (t[p.val] ^ m) • w = numerator p A m a x →
          g.f m ((1 : ZMod p.val) ⊗ₜ[Habiro,f[p]] w) =
            cartier (ZMod p.val) p.val m ((1 : ZMod p.val) ⊗ₜ[ℤ] a)
              (fun i => (1 : ZMod p.val) ⊗ₜ[ℤ] x i) := by
  let k := ZMod p.val
  let j := algebraMap ℤ k
  obtain ⟨g,hg,he⟩ := integral_divided A p
  have hr : QuasiIso (G[j].map g) :=
    reduction_quasiIso j (p.val : ℤ) (ZMod.ringHom_surjective _)
      (ZMod.ker_intCastRingHom p.val) g (terms_regular p A) (forms_regular p A)
  obtain ⟨e,he'⟩ := compose_scalars aug j f[p] (.up ℕ) rfl (totalComplex habiroData A)
  let b := NaturalForms.baseChangeIso k A
  refine ⟨e.hom ≫ G[j].map g ≫ b.hom, quasiIso_comp _ _
    (hφ' := quasiIso_comp _ _ (hφ := hr) (hφ' := quasiIso_of_isIso b.hom)), ?_⟩
  intro m a x w hw
  let u := (ModuleCat.extendRestrictScalarsAdj j).unit.app ((deRham.obj A).X m)
  have hx := (ModuleCat.ExtendScalars.map_tmul j (g.f m) 1 ((1 : ℤ) ⊗ₜ[Habiro,aug] w)).trans
    (congrArg u (he m a x w hw))
  exact (congrArg (b.hom.f m) ((congrArg ((G[j].map g).f m) (he' m w)).trans hx)).trans
    (cartier_baseChange k A p.val m a x)

private theorem reducedCycle {R k : Type} [CommRing R] [CommRing k] (f : R →+* k)
    (t : R) (ht : f t = 0) (X : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (y : decalageCycles t X i) :
    ∃ z : (GZ[f].obj X).cycles i, (GZ[f].obj X).iCycles i z = (1 : k) ⊗ₜ[R,f] y.val := by
  let Y := GZ[f].obj X
  obtain ⟨w,hw⟩ := (mem_decalageCycles_iff ..).mp y.property
  have hd : Y.d i (i+1) ((1 : k) ⊗ₜ[R,f] y.val) = 0 := by
    let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app (X.X (i+1))
    refine (ModuleCat.ExtendScalars.map_tmul f (X.d i (i+1)) 1 y.val).trans ?_
    refine (congrArg u hw.symm).trans ((map_smul u.hom t w).trans ?_)
    change f t • (show (ModuleCat.extendScalars f).obj (X.X (i+1)) from u w) = 0
    rw [ht, zero_smul]
  exact ⟨Y.cyclesMk (i := i) _ (i+1) (by simp) hd, Y.i_cyclesMk ..⟩

-- Commute termwise extension of scalars with extension by zero, keeping track of a cycle.
private theorem homology_extend {R k : Type} [CommRing R] [CommRing k] (f : R →+* k)
    (X : CochainComplex (ModuleCat.{0} R) ℕ) (m : ℕ) :
    let Y := GZ[f].obj (X.extend upN)
    let L := G[f].obj X
    ∃ b : Y.homology m ≅ L.homology m, ∀ (z : Y.cycles m) (y : (X.extend upN).X m),
      Y.iCycles m z = (1 : k) ⊗ₜ[R,f] y →
        ∃ w : L.cycles m,
          L.iCycles m w = (1 : k) ⊗ₜ[R,f] ((X.extendXIso upN (i := m) (i' := m) rfl).hom y) ∧
          b.hom (Y.homologyπ m z) = L.homologyπ m w := by
  intro Y L
  let F := ModuleCat.extendScalars f
  let e : L.extend upN ≅ Y := mapHomologicalComplexExtendIso F X upN
  let h := ComplexShape.embeddingUpNat_f m
  let v := L.extendCyclesIso upN h
  let j := X.extendXIso upN h
  refine ⟨homologyMapIso e.symm m ≪≫ L.extendHomologyIso upN h, fun z y hz => ?_⟩
  let u := cyclesMap e.inv (m : ℤ) z
  refine ⟨v.hom u, ?_, ?_⟩
  · have h₁ := (ConcreteCategory.congr_hom (cyclesMap_i e.inv (m : ℤ)) z).trans
      (congrArg (e.inv.f m) hz)
    have h₂ : e.inv.f m ≫ (L.extendXIso upN h).hom = F.map j.hom := by
      rw [← cancel_epi (e.hom.f (m : ℤ)), ← Category.assoc,
        show e.hom.f (m : ℤ) ≫ e.inv.f (m : ℤ) = 𝟙 _ from
          ((eval _ _ (m : ℤ)).mapIso e).hom_inv_id, Category.id_comp]
      rw [show e.hom.f m = _ from mapHomologicalComplexExtendIso_hom_f F X upN h,
        Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id]
      exact (Category.comp_id (L.extendXIso upN h).hom).symm
    refine (ConcreteCategory.congr_hom (L.extendCyclesIso_hom_iCycles upN h) u).trans ?_
    exact (congrArg (L.extendXIso upN h).hom h₁).trans
      ((ConcreteCategory.congr_hom h₂ _).trans (ModuleCat.ExtendScalars.map_tmul f j.hom 1 y))
  · exact (congrArg (L.extendHomologyIso upN h).hom
      (ConcreteCategory.congr_hom (homologyπ_naturality e.inv (m : ℤ)) z)).trans
      (ConcreteCategory.congr_hom (L.homologyπ_extendHomologyIso_hom upN h) u)

/-- Paper: Complete Theorem I.3.1.4.1, p. 80, (I.3.1.4.5). On the common
special fibre of the cyclotomic and Taylor points, the ordered classes of
divided differences agree with inverse Cartier. -/
theorem specialAt_mod_p (p : Nat.Primes) (A : SmoothZ) (m : ℕ) :
    SpecialAt p A f[p] m := by
  let k := ZMod p.val
  let X := totalComplex habiroData A
  let Y := GZ[f[p]].obj E[A]
  let D' := deRhamComplexOver k A
  have : Fact p.val.Prime := ⟨p.property⟩
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨c,hc⟩ := ClassicalCartier.comparison p.val (k ⊗[ℤ] A.obj) m
  obtain ⟨g,hg,he⟩ := modComparison A p
  obtain ⟨b,hb⟩ := homology_extend f[p] X m
  let d : Y.homology m ≅ D'.homology m := b ≪≫ isoOfQuasiIsoAt g m
  refine ⟨F[k,A,m] ≪≫ c ≪≫ d.symm, ?_⟩
  intro a x y hy
  have ht : f[p] t[p.val] = 0 := by
    rw [RingHom.comp_apply, aug_cycl, map_natCast, ZMod.natCast_self]
  obtain ⟨z,hz⟩ := reducedCycle f[p] t[p.val] ht E[A] m y
  refine ⟨z,hz,?_⟩
  obtain ⟨w,hw,hw'⟩ := hb z y.val hz
  obtain ⟨v,hv,hv'⟩ := hc ((1 : k) ⊗ₜ[ℤ] a) (fun i => (1 : k) ⊗ₜ[ℤ] x i)
  have hvw : cyclesMap g m w = v := by
    apply (ModuleCat.mono_iff_injective (D'.iCycles m)).mp inferInstance
    exact (ConcreteCategory.congr_hom (cyclesMap_i g m) w).trans
      ((congrArg (g.f m) hw).trans ((he m a x _ hy).trans hv.symm))
  have hclass : d.hom (Y.homologyπ m z) = c.hom (form k A m a x) := by
    refine (congrArg (homologyMap g m) hw').trans ?_
    refine (ConcreteCategory.congr_hom (homologyπ_naturality g m) w).trans ?_
    exact (congrArg (D'.homologyπ m) hvw).trans hv'.symm
  change d.inv (c.hom ((F[k,A,m]).hom ((F[k,A,m]).inv (form k A m a x)))) = _
  rw [ModuleCat.hom_inv_apply, ← hclass, ModuleCat.inv_hom_apply]

end Evaluation

end Masullo.ADII.Hab.PrimePower.Symbols
