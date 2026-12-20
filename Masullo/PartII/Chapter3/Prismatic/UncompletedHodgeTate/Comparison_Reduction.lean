module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Fractions
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Reduction_Imports

/-! Complete Theorem II.3.1.3.1, pp. 175–176. Lifting from the special fibre:
the image in cochains modulo boundaries controls regularity of the following degree. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open scoped TensorProduct ChangeOfRings

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

namespace FractionComparison

section
open HomologicalComplex
variable {S : Type} [CommRing S] (K : CochainComplex (ModuleCat.{0} S) ℤ) (t : S)

-- Lift cycles modulo t one degree earlier, then cancel t in the cochain group.
private theorem regular_homology_step (i j : ℤ) (hij : i + 1 = j)
    (hr : IsSMulRegular (K.X j) t)
    (hs : ∀ (x : K.X i) (y : K.X j), (K.d i j).hom x = t • y →
      ∃ (c : K.homology i) (w : K.opcycles i),
        (K.pOpcycles i).hom x = (K.homologyι i).hom c + t • w) :
    IsSMulRegular (K.homology j) t := by
  subst j
  let sc := ShortComplex.mk _ _ (K.d_pOpcycles i (i+1))
  have ex : Function.Exact (K.d i (i+1)).hom (K.pOpcycles (i+1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (sc.exact_of_g_is_cokernel (K.opcyclesIsCokernel i (i+1) (ComplexShape.prev_eq' _ rfl)))
  refine IsSMulRegular.of_injective (K.homologyι (i+1)).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance) ?_
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles (i+1))).mp inferInstance z
  obtain ⟨x, hx⟩ := (ex (t • y)).mp (by rw [map_smul]; exact hz)
  obtain ⟨c, w, hw⟩ := hs x y hx
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles i)).mp inferInstance w
  have hδ (u : K.X i) :
      (K.fromOpcycles i (i+1)).hom ((K.pOpcycles i).hom u) = (K.d i (i+1)).hom u :=
    ConcreteCategory.congr_hom (K.p_fromOpcycles i (i+1)) u
  have hc : (K.fromOpcycles i (i+1)).hom ((K.homologyι i).hom c) = 0 :=
    ConcreteCategory.congr_hom (K.homologyι_comp_fromOpcycles i (i+1)) c
  apply (ex y).mpr
  refine ⟨v, hr ?_⟩
  suffices t • (K.d i (i+1)).hom v = t • y from this
  rw [← hx, ← hδ x, hw, map_add, hc, zero_add, map_smul]
  exact congrArg (t • ·) (hδ v).symm

-- A model for inverse Cartier in cochains modulo boundaries and t.
/-- Inverse Cartier expressed in cochains modulo boundaries and the generator. -/
structure ClosedTest (i : ℕ) (X : ModuleCat.{0} S) where
  Z : ModuleCat.{0} S
  π : K.opcycles i →ₗ[S] Z
  kerπ : ∀ w, π w = 0 ↔ ∃ v, w = t • v
  ρ : X →ₗ[S] Z
  independent : ∀ x, ρ x = 0 → ∃ x', x = t • x'
  spans : ∀ (x : K.X i) (y : K.X ((i : ℤ)+1)), (K.d i ((i : ℤ)+1)).hom x = t • y →
    ∃ a, π ((K.pOpcycles i).hom x) = ρ a

/-- Lifting all the classes from the quotient forces regularity on cohomology. -/
theorem regular_homology (h0 : IsZero (K.X (-1)))
    (hr : ∀ i : ℕ, IsSMulRegular (K.X i) t)
    {X : ℕ → ModuleCat.{0} S} (C : ∀ i, ClosedTest K t i (X i))
    (lift : ∀ i (x : X i), ∃ y : K.homology i,
      (C i).ρ x = (C i).π ((K.homologyι i).hom y)) (i : ℕ) :
    IsSMulRegular (K.homology i) t := by
  cases i with
  | zero =>
    apply regular_homology_step K t (-1) _ (by decide) (hr 0)
    intro x y _
    have : Subsingleton (K.X (-1)) := ModuleCat.subsingleton_of_isZero h0
    exact ⟨0, 0, by rw [Subsingleton.elim x 0, map_zero, map_zero, smul_zero, add_zero]⟩
  | succ i =>
    rw [Nat.cast_succ]
    refine regular_homology_step K t i _ rfl (hr (i+1)) ?_
    intro x y hxy
    obtain ⟨u, hu⟩ := (C i).spans x y hxy
    obtain ⟨v, hv⟩ := lift i u
    obtain ⟨w, hw⟩ := ((C i).kerπ ((K.pOpcycles i).hom x - (K.homologyι i).hom v)).mp
      (by rw [map_sub, hu, hv, sub_self])
    exact ⟨v, w, (sub_eq_iff_eq_add'.mp hw)⟩

end

section
-- In the zero ideal case, the closed comparison already sees the whole cohomology.
/-- If the generator is zero the special fibre already gives the whole comparison. -/
theorem comparison_at_zero {S : Type} [CommRing S] (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (i : ℕ) (X : ModuleCat.{0} S) (C : ClosedTest K 0 i X)
    (lift : ∀ x, ∃ y, C.ρ x = C.π ((K.homologyι i).hom y)) :
    ∃ e : X ≅ K.homology i, ∀ x y, e.hom x = y ↔ C.ρ x = C.π ((K.homologyι i).hom y) := by
  let g := C.π.comp (K.homologyι i).hom
  have hf : Function.Injective C.ρ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := C.independent x hx
    exact hy.trans (zero_smul _ y)
  have hπ : Function.Injective C.π := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := (C.kerπ _).mp hx
    exact hy.trans (zero_smul _ y)
  have hg : Function.Injective g :=
    hπ.comp ((ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance)
  have heq : LinearMap.range C.ρ = LinearMap.range g := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := lift x
      exact ⟨y, hy.symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance y
      have hd : (K.d i ((i : ℤ)+1)).hom ((K.iCycles i).hom v) = 0 :=
        ConcreteCategory.congr_hom (K.iCycles_d i ((i : ℤ)+1)) v
      obtain ⟨x, hx⟩ := C.spans _ 0 (hd.trans (smul_zero _).symm)
      have he : (K.homologyι i).hom ((K.homologyπ i).hom v) =
          (K.pOpcycles i).hom ((K.iCycles i).hom v) :=
        ConcreteCategory.congr_hom (K.homology_π_ι i) v
      exact ⟨x, hx.symm.trans (congrArg C.π he.symm)⟩
  let a := LinearEquiv.ofInjective C.ρ hf
  let b := LinearEquiv.ofInjective g hg
  let c := a.trans (LinearEquiv.ofEq _ _ heq)
  refine ⟨(c.trans b.symm).toModuleIso, fun x y => ?_⟩
  exact (b.symm_apply_eq).trans (Subtype.ext_iff)
end

section
open HomologicalComplex
variable {S : Type} [CommRing S] {K L : CochainComplex (ModuleCat.{0} S) ℤ} (t : S)
    (r : K ⟶ L)

-- The kernel of reduction on cochains modulo boundaries is t times the quotient.
private theorem opcycles_kernel (hs : ∀ j, Function.Surjective (r.f j).hom)
    (hk : ∀ j, Function.Exact (fun x : K.X j => t • x) (r.f j).hom)
    (i : ℤ) (w : K.opcycles i) :
    (opcyclesMap r i).hom w = 0 ↔ ∃ v, w = t • v := by
  let j := (ComplexShape.up ℤ).prev i
  let sc := ShortComplex.mk _ _ (L.d_pOpcycles j i)
  have ex : Function.Exact (L.d j i).hom (L.pOpcycles i).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (sc.exact_of_g_is_cokernel (L.opcyclesIsCokernel j i rfl))
  have hπ (x : K.X i) : (opcyclesMap r i).hom ((K.pOpcycles i).hom x) =
      (L.pOpcycles i).hom ((r.f i).hom x) := ConcreteCategory.congr_hom (p_opcyclesMap r i) x
  constructor
  · obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles i)).mp inferInstance w
    intro hx
    obtain ⟨y, hy⟩ := (ex _).mp ((hπ x).symm.trans hx)
    obtain ⟨z, rfl⟩ := hs j y
    have hz : (r.f i).hom ((K.d j i).hom z) = (r.f i).hom x :=
      (ConcreteCategory.congr_hom (r.comm j i) z).symm.trans hy
    obtain ⟨u, hu⟩ := (hk i (x - (K.d j i).hom z)).mp (by rw [map_sub, hz, sub_self])
    have hzero : (K.pOpcycles i).hom ((K.d j i).hom z) = 0 :=
      ConcreteCategory.congr_hom (K.d_pOpcycles j i) z
    refine ⟨(K.pOpcycles i).hom u, ?_⟩
    have hu1 : t • u = x - (K.d j i).hom z := hu
    rw [← map_smul, hu1, map_sub, hzero, sub_zero]
  · rintro ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles i)).mp inferInstance v
    have hx : (r.f i).hom (t • x) = 0 := (hk i _).mpr ⟨x, rfl⟩
    rw [← map_smul, hπ, hx, map_zero]

-- An isomorphism on the actual special fibre supplies all the closed tests.
private theorem closed_test (hs : ∀ j, Function.Surjective (r.f j).hom)
    (hk : ∀ j, Function.Exact (fun x : K.X j => t • x) (r.f j).hom)
    (i : ℕ) (X : ModuleCat.{0} S) (a : X →ₗ[S] L.homology i)
    (ha : Function.Surjective a) (he : Function.Exact (fun x : X => t • x) a) :
    ∃ C : ClosedTest K t i X, ∀ x y,
      C.ρ x = C.π ((K.homologyι i).hom y) ↔ a x = (homologyMap r i).hom y := by
  let b := (L.homologyι i).hom
  have hb : Function.Injective b := (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨⟨L.opcycles i, (opcyclesMap r i).hom, opcycles_kernel t r hs hk i,
    b.comp a, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨v, hv⟩ := (he x).mp (hb (hx.trans (map_zero b).symm))
    exact ⟨v, hv.symm⟩
  · intro x y hxy
    have hz : (L.d i ((i : ℤ)+1)).hom ((r.f i).hom x) = 0 :=
      (ConcreteCategory.congr_hom (r.comm i ((i : ℤ)+1)) x).trans
        ((congrArg (r.f _).hom hxy).trans ((hk _ _).mpr ⟨y, rfl⟩))
    let z := cycleOf L i _ hz
    obtain ⟨u, hu⟩ := ha ((L.homologyπ i).hom z)
    refine ⟨u, ?_⟩
    rw [LinearMap.comp_apply, hu]
    have hι : (L.iCycles i).hom z = (r.f i).hom x := iCycles_cycleOf L i _ hz
    exact (ConcreteCategory.congr_hom (p_opcyclesMap r i) x).trans
      ((congrArg (L.pOpcycles i).hom hι.symm).trans
        (ConcreteCategory.congr_hom (L.homology_π_ι i) z).symm)
  · intro x y
    have hι : b ((homologyMap r i).hom y) = (opcyclesMap r i).hom ((K.homologyι i).hom y) :=
      ConcreteCategory.congr_hom (homologyι_naturality r i) y
    exact (congrArg (b (a x) = ·) hι.symm).to_iff.trans hb.eq_iff

end

section
open HomologicalComplex
variable {S : Type} [CommRing S] (t : S)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))

/-- Ordinary quotient by a scalar followed by restriction of scalars. -/
@[expose] def residue : ModuleCat.{0} S ⥤ ModuleCat.{0} S :=
  ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q

instance residue_additive : (residue t).Additive :=
  inferInstanceAs (ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).Additive

/-- The quotient map of modules. -/
@[expose] def residueUnit : 𝟭 (ModuleCat.{0} S) ⟶ residue t :=
  (ModuleCat.extendRestrictScalarsAdj q).unit

/-- Termwise reduction of a complex. -/
@[expose] def reductionMap (K : CochainComplex (ModuleCat.{0} S) ℤ) :
    K ⟶ ((residue t).mapHomologicalComplex (.up ℤ)).obj K where
  f i := (residueUnit t).app (K.X i)
  comm' i j _ := ((residueUnit t).naturality (K.d i j)).symm

/-- When the scalar acts regularly on cochains, cohomology reduces with kernel
exactly its multiples. The assertion also holds for reduction by zero. -/
theorem reduction_kernel (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (i : ℕ) (hr : t = 0 ∨ IsSMulRegular (K.X (↑(i+1 : ℕ) : ℤ)) t)
    (c : K.homology (i : ℤ)) (hc : homologyMap (reductionMap t K) i c = 0) :
    ∃ c', t • c' = c := by
  let j : ℤ := ↑(i+1 : ℕ)
  let r := reductionMap t K
  have h : (opcyclesMap r i).hom ((K.homologyι i).hom c) = 0 :=
    (ConcreteCategory.congr_hom (homologyι_naturality r i) c).symm.trans
      (by rw [ConcreteCategory.comp_apply]; erw [hc, map_zero])
  obtain ⟨v, hv⟩ := (opcycles_kernel t r (fun a => (quotient_exact t (K.X a)).2)
    (fun a => (quotient_exact t (K.X a)).1) i _).mp h
  have hi := (ModuleCat.mono_iff_injective (K.homologyι (i : ℤ))).mp inferInstance
  rcases hr with ht | ht
  · refine ⟨0, hi ?_⟩
    rw [hv, ht, zero_smul, zero_smul, map_zero]
  have hz : (K.fromOpcycles i j).hom v = 0 := by
    apply ht.right_eq_zero_of_smul
    rw [← map_smul, ← hv]
    exact ConcreteCategory.congr_hom (K.homologyι_comp_fromOpcycles i j) c
  let sc := ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles i j)
  have ex : Function.Exact (K.homologyι i).hom (K.fromOpcycles i j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (sc.exact_of_f_is_kernel (K.homologyIsKernel i j (by
        rw [CochainComplex.next, show j = (i : ℤ)+1 from Nat.cast_succ _])))
  obtain ⟨c', hc'⟩ := (ex v).mp hz
  exact ⟨c', hi ((map_smul _ _ _).trans ((congrArg (t • ·) hc').trans hv.symm))⟩

/-- An isomorphism on the quotient complexes supplies the special fibre test. -/
theorem transfer_quotient {L K : CochainComplex (ModuleCat.{0} S) ℤ} (e : L ≅ K)
    (i : ℕ) (X : ModuleCat.{0} S)
    (a : (residue t).obj X ≅
      (((residue t).mapHomologicalComplex (.up ℤ)).obj L).homology i) :
    ∃ C : ClosedTest K t i X, ∀ x y,
      C.ρ x = C.π ((K.homologyι i).hom ((homologyMap e.hom i).hom y)) ↔
        a.hom ((residueUnit t).app X x) = (homologyMap (reductionMap t L) i).hom y := by
  let r := e.inv ≫ reductionMap t L
  have hs (j : ℤ) : Function.Surjective (r.f j).hom :=
    (quotient_exact t (L.X j)).2.comp (ConcreteCategory.bijective_of_isIso (e.inv.f j)).2
  have hk (j : ℤ) : Function.Exact (fun x : K.X j => t • x) (r.f j).hom := by
    intro x
    refine ((quotient_exact t (L.X j)).1 (e.inv.f j x)).trans ?_
    let d := (HomologicalComplex.eval (ModuleCat.{0} S) (.up ℤ) j).mapIso e
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨d.hom v, ?_⟩
      exact (map_smul d.hom.hom t v).symm.trans
        ((congrArg d.hom hv).trans (ModuleCat.hom_inv_apply d x))
    · rintro ⟨v, rfl⟩
      exact ⟨e.inv.f j v, (map_smul (e.inv.f j).hom t v).symm⟩
  let b := ((residueUnit t).app X ≫ a.hom).hom
  have hb : Function.Surjective b :=
    (ConcreteCategory.bijective_of_isIso a.hom).2.comp (quotient_exact t X).2
  have he : Function.Exact (fun x : X => t • x) b := fun x =>
    (a.toLinearEquiv.map_eq_zero_iff (x := (residueUnit t).app X x)).trans
      ((quotient_exact t X).1 x)
  obtain ⟨C, hc⟩ := closed_test t r hs hk i X b hb he
  refine ⟨C, fun x y => (hc x _).trans ?_⟩
  have h : homologyMap e.hom i ≫ homologyMap r i = homologyMap (reductionMap t L) i := by
    dsimp only [r]
    rw [← homologyMap_comp, Iso.hom_inv_id_assoc]
  exact (congrArg (b x = ·) (ConcreteCategory.congr_hom h y)).to_iff

end

section
open HomologicalComplex
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
  (M : Submonoid (A ⧸ G.J (primeOrder p).val))
local notation "n" => primeOrder p
local notation "D" => Coeff (primeOrder p) M

/-- Paper: Complete Theorem II.3.1.3.1, pp. 175–176. The inverse Cartier calculation on
the fraction algebra modulo the divisor and the generator of the base ideal. -/
@[expose] def SpecialComparison (h : A) (P : Pair G) : Prop :=
  let t := toCoeff n M h
  let L := (fibre n M).obj (fractionNerve N k P)
  ∃ a : ∀ i : ℕ, (residue t).obj (((forms n M).obj P.alg).X i) ≅
      (((residue t).mapHomologicalComplex (.up ℤ)).obj L).homology i,
    ClassRules n M N k P fun i ω c =>
      (a i).hom ((residueUnit t).app _ ω) = (homologyMap (reductionMap t L) i).hom c

end

end FractionComparison
end Masullo.PartII.Chapter3.UncompletedHodgeTate
