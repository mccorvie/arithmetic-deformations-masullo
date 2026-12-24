module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Products
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-! Representative formulas for passing between the reduced cosimplicial
presentation on p. 337 of Complete and the two cochain complexes in (III.4.4.1.3). -/

noncomputable section
namespace Masullo.ADIII.HTCups

open CategoryTheory Limits HomologicalComplex SimplexCategory
open Masullo.ADII.Scholze Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped Simplicial TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

variable {O T S : Type} [CommRing O] [CommRing T] [CommRing S] [Algebra O T]
local notation "J" => ModuleCat.restrictScalars (algebraMap O T)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "hf" => ComplexShape.embeddingUpNat_f

/-- Restrict a cycle, keeping both its representative and its class. -/
private theorem restrict_cycle (D : CochainComplex (ModuleCat.{0} T) ℤ) (i : ℤ) (z : D.cycles i) :
    let C := ((J).mapHomologicalComplex (.up ℤ)).obj D
    ∃ a : C.cycles i, C.iCycles i a = D.iCycles i z ∧
      C.homologyπ i a = ((D.sc i).mapHomologyIso J).inv (D.homologyπ i z) := by
  intro C
  refine ⟨((D.sc i).mapCyclesIso J).inv z,?_,?_⟩
  · exact ConcreteCategory.congr_hom ((D.sc i).mapCyclesIso_inv_comp_iCycles J) z
  · exact (ConcreteCategory.congr_hom ((D.sc i).π_comp_mapHomologyIso_inv J) z).symm

variable (Y : CosimplicialObject (CommAlgCat.{0} T))
local notation "K" => (Functor.obj (affineCochains T) Y)
local notation "H" k:arg => ModuleCat.carrier (homology K k)
local notation "L" => (htChartAlternatingComplex (O := O) Y)

/-- A class on the reduced presentation, extended by zero and read over the fibre. -/
public def classIso (n : ℕ) :
    (J).obj ((K).homology n) ≅ (L).homology (n : ℤ) :=
  (J).mapIso ((K).extendHomologyIso emb (hf n)).symm ≪≫
    ((((K).extend emb).sc (n : ℤ)).mapHomologyIso J).symm

private theorem lift_class (n : ℕ) (x : Y.obj ⦋n⦌) (a : H n)
    (hx : (K).homologyι n a = project Y n x) :
    ∃ z : (K).cycles n, (K).iCycles n z = x ∧ (K).homologyπ n z = a := by
  have h := (homology_iff Y n x).mp ⟨a,hx⟩
  let P := ShortComplex.mk _ _ ((K).iCycles_d n (n+1))
  have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact P).mp
    (P.exact_of_f_is_kernel ((K).cyclesIsKernel n (n+1) (ComplexShape.next_eq' _ rfl)))
  have hd : (K).d n (n+1) x = 0 := (affineCochains_d_apply Y n x).trans h
  obtain ⟨z,hz⟩ := (e x).mp hd
  refine ⟨z,hz,?_⟩
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  refine (ConcreteCategory.congr_hom ((K).homology_π_ι n) z).trans ?_
  exact (congrArg (project Y n) hz).trans hx.symm

/-- A representative on the cosimplicial algebra gives a cycle of its
integer-indexed complex with exactly the corresponding homology class. -/
public theorem classIso_cycle (n : ℕ) (x : Y.obj ⦋n⦌) (a : H n)
    (hx : (K).homologyι n a = project Y n x) :
    ∃ z : (L).cycles (n : ℤ),
      (L).iCycles (n : ℤ) z = ((K).extendXIso emb (hf n)).inv x ∧
      (L).homologyπ (n : ℤ) z = (classIso (O := O) Y n).hom a := by
  obtain ⟨b,hb,rfl⟩ := lift_class Y n x a hx
  obtain ⟨z,hz,hz'⟩ := restrict_cycle (O := O) ((K).extend emb) (n : ℤ)
    (((K).extendCyclesIso emb (hf n)).inv b)
  refine ⟨z,hz.trans ?_,hz'.trans ?_⟩
  · refine (ConcreteCategory.congr_hom ((K).extendCyclesIso_inv_iCycles emb (hf n)) b).trans ?_
    exact congrArg ((K).extendXIso emb (hf n)).inv hb
  · exact congrArg ((((K).extend emb).sc (n : ℤ)).mapHomologyIso J).inv
      (ConcreteCategory.congr_hom ((K).homologyπ_extendHomologyIso_inv emb (hf n)) b).symm

/-- The class of the constant cochain one. -/
public theorem unit_exists : ∃ a : H 0, (K).homologyι 0 a = project Y 0 1 := by
  apply (homology_iff Y 0 1).mpr
  simp [diagonalDifferential_apply, Fin.sum_univ_two]

variable {M : Type} [AddCommGroup M] [Module T M]

/-- Alternating products of a linear family of one-classes on the chart. -/
private theorem exterior_exists (a : H 0) (D : M →ₗ[T] H 1)
    (ht : ∀ z : H 2, z + z = 0 → z = 0) (n : ℕ) :
    ∃ p : (⋀[T]^n M) →ₗ[T] H n, ∀ x, p (exteriorPower.ιMulti T n x) =
      products Y a n (fun i => D (x i)) := by
  have hs (x : M) : cup Y (rfl : 1+1 = 2) (D x) (D x) = 0 :=
    ht _ (cup_skew Y _ _)
  let m : M [⋀^Fin n]→ₗ[T] (H n) :=
    { alternatingProducts Y a (fun k => algebraMap T (Module.End T (H k)))
        (fun k c u v => by
          change cup Y _ (c • u) v = c • cup Y _ u v
          rw [map_smul, LinearMap.smul_apply])
        (fun k c u v => (cup Y (Nat.add_comm 1 k) u).map_smul c v)
        D.toAddMonoidHom (fun c x => D.map_smul c x) hs n with }
  refine ⟨exteriorPower.alternatingMapLinearEquiv m,fun x => ?_⟩
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

section Bar
variable (X : CosimplicialObject (CommAlgCat.{0} O))
  (η : X ⋙ htAlgebraBaseChange O T ⟶ Y)
local notation "N" => (Functor.obj (RelativeAlgebra.cochains O) X)
local notation "B₀" => (Functor.obj
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (algebraMap O T)) (ComplexShape.up ℤ))
    (HomologicalComplex.extend N emb))

/-- The chart morphism multiplies the individual edge images and preserves
coefficients. -/
private theorem eta_edges (n : ℕ) (s : T) (x : Fin n → X.obj ⦋1⦌) :
    (η.app ⦋n⦌).hom (s ⊗ₜ[O] edges X n x) =
      s • edges Y n (fun k => (η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] x k)) := by
  let P := Algebra.TensorProduct.includeRight (R := O) (A := T) (B := X.obj ⦋n⦌)
  have he (k : Fin n) (f : ⦋1⦌ ⟶ ⦋n⦌) :
      (η.app ⦋n⦌).hom (P ((X.map f).hom (x k))) =
        (Y.map f).hom ((η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] x k)) := by
    have h := ConcreteCategory.congr_hom (η.naturality f) ((1 : T) ⊗ₜ[O] x k)
    change (η.app ⦋n⦌).hom ((Algebra.TensorProduct.map (AlgHom.id T T) (X.map f).hom)
      ((1 : T) ⊗ₜ[O] x k)) = _ at h
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h
    exact h
  have hs : s ⊗ₜ[O] edges X n x = s • P (edges X n x) := by
    rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  erw [hs, map_smul, edges, edges, map_prod, map_prod]
  exact congrArg (s • ·) (Finset.prod_congr rfl fun i _ => he i _)

/-- Compute the class of a normalized word in the reduced presentation,
keeping the chart scalar and the comparison for restriction of scalars. -/
private theorem bar_value (n : ℕ) (s : T) (x : (N).X n) (a : (B₀).cycles (n : ℤ))
    (ha : (B₀).iCycles (n : ℤ) a = (1 : T) ⊗ₜ[O,algebraMap O T]
      ((N).extendXIso emb (hf n)).inv x) (y : H n)
    (hy : (K).homologyι n y = project Y n ((η.app ⦋n⦌).hom
      (s ⊗ₜ[O] (((RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj X)).f n x)))) :
    homologyMap (htChartAlternatingMap X η) (n : ℤ)
      ((((B₀).sc (n : ℤ)).mapHomologyIso J).inv (s • (B₀).homologyπ (n : ℤ) a)) =
        (classIso (O := O) Y n).hom y := by
  obtain ⟨b,hb,hb'⟩ := restrict_cycle (O := O) B₀ (n : ℤ) (s • a)
  obtain ⟨z,hz,hz'⟩ := classIso_cycle (O := O) Y n _ y hy
  have he : cyclesMap (htChartAlternatingMap X η) (n : ℤ) b = z := by
    apply (ModuleCat.mono_iff_injective ((L).iCycles (n : ℤ))).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i (htChartAlternatingMap X η) (n : ℤ)) b).trans ?_
    rw [ModuleCat.comp_apply, hb, map_smul, ha, hz]
    have hs : ∀ (j : O →+* T) (D : ModuleCat.{0} O) (u : D),
        s • (show ((ModuleCat.extendScalars j).obj D) from (1 : T) ⊗ₜ[O,j] u) =
          s ⊗ₜ[O,j] u := by
      intro j D u
      let := j.toAlgebra
      change s • ((1 : T) ⊗ₜ[O] u) = s ⊗ₜ[O] u
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    erw [hs (algebraMap O T) (((N).extend emb).X (n : ℤ))]
    exact htChartAlternatingMap_apply X η n s x
  rw [map_smul] at hb'
  rw [← hb', ← hz', ← he]
  exact ConcreteCategory.congr_hom (homologyπ_naturality (htChartAlternatingMap X η) (n : ℤ)) b
end Bar

section
variable {A B D : CochainComplex (ModuleCat.{0} O) ℤ}

/-- Use the inverse of the quasi-isomorphism from the chart, with the
cohomology functor factors in the direction of the comparison. -/
public theorem transport_exists (q : B ⟶ D) (hq : QuasiIso q) (p : D ≅ A) :
    ∃ α : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B,
      ∀ i : ℤ, ∀ (x : A.homology i) (y : B.homology i),
        homologyMap p.inv i x = homologyMap q i y →
        let h := DerivedCategory.homologyFunctor (ModuleCat.{0} O) i
        let u := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) i
        (u.symm.app A ≪≫ h.mapIso α ≪≫ u.app B).hom x = y := by
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  let α := DerivedCategory.Q.mapIso p.symm ≪≫ (asIso (DerivedCategory.Q.map q)).symm
  refine ⟨α,?_⟩
  intro i x y hx h u
  have hi : (u.symm.app A ≪≫ h.mapIso α ≪≫ u.app B).hom ≫ homologyMap q i =
      homologyMap p.inv i := by
    change (u.inv.app A ≫ h.map α.hom ≫ u.hom.app B) ≫ _ = _
    have hn : u.hom.app B ≫ homologyMap q i = h.map (DerivedCategory.Q.map q) ≫ u.hom.app D :=
      (u.hom.naturality q).symm
    have hp : u.inv.app A ≫ h.map (DerivedCategory.Q.map p.inv) = homologyMap p.inv i ≫ u.inv.app D :=
      (u.inv.naturality p.inv).symm
    have hc : α.hom ≫ DerivedCategory.Q.map q = DerivedCategory.Q.map p.inv := by
      change (DerivedCategory.Q.map p.inv ≫ (asIso (DerivedCategory.Q.map q)).inv) ≫
        (asIso (DerivedCategory.Q.map q)).hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, hn, ← h.map_comp_assoc, hc, ← Category.assoc, hp,
      Category.assoc, u.inv_hom_id_app]
    exact Category.comp_id _
  apply (ModuleCat.mono_iff_injective (homologyMap q i)).mp inferInstance
  exact (ConcreteCategory.congr_hom hi x).trans hx

/-- Read an alternating cocycle back through an isomorphism of complexes. -/
public theorem forward_cycle (p : D ≅ A) (i : ℤ) (x : A.X i) (y : D.homology i)
    (h : ∃ z : D.cycles i, p.hom.f i (D.iCycles i z) = x ∧ D.homologyπ i z = y) :
    ∃ a : A.cycles i, A.iCycles i a = x ∧ homologyMap p.inv i (A.homologyπ i a) = y := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨cyclesMap p.hom i z, (ConcreteCategory.congr_hom (cyclesMap_i p.hom i) z).trans hz, ?_⟩
  have he : homologyMap p.hom i (D.homologyπ i z) = A.homologyπ i (cyclesMap p.hom i z) :=
    ConcreteCategory.congr_hom (homologyπ_naturality p.hom i) z
  rw [← he]
  exact ConcreteCategory.congr_hom (homologyMapIso p i).hom_inv_id _
end

/-- Compare additive maps on all multiples of frame wedges. -/
private theorem frame_ext {l : ℕ} {D : Type} [AddCommGroup D]
    (b : Module.Basis (Fin l) T M) (n : ℕ) (f g : (⋀[T]^n M) →+ D)
    (h : ∀ (s : T) (I : Fin n ↪o Fin l),
      f (s • exteriorPower.ιMulti T n (b ∘ I)) = g (s • exteriorPower.ιMulti T n (b ∘ I))) :
    ∀ x, f x = g x := by
  let v := (b.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have he (I : Fin n ↪o Fin l) : v I = exteriorPower.ιMulti T n (b ∘ I) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  intro x
  rw [← v.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he, h]

section
variable (X : CosimplicialObject (CommAlgCat.{0} O))
  (η : X ⋙ htAlgebraBaseChange O T ⟶ Y)
local notation "N" => (Functor.obj (RelativeAlgebra.cochains O) X)
local notation "B₀" => (Functor.obj
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (algebraMap O T)) (ComplexShape.up ℤ))
    (HomologicalComplex.extend N emb))
local notation "q" => htChartAlternatingMap X η
local notation "res" k:arg => (ShortComplex.mapHomologyIso (HomologicalComplex.sc B₀ (k : ℤ)) J)
local notation "inc" => (NatTrans.app (RelativeTotal.inclusion O) (Functor.obj (RelativeAlgebra.modules O) X))

private theorem no_two_torsion (hq : QuasiIso q) (e : (⋀[T]^2 M) ≃ₗ[T] (B₀).homology 2)
    (ht : ∀ x : (⋀[T]^2 M), x + x = 0 → x = 0) (z : H 2) (hz : z + z = 0) : z = 0 := by
  let f : (H 2) ≃+ (⋀[T]^2 M) :=
    (classIso (O := O) Y 2).toLinearEquiv.toAddEquiv.trans
      ((asIso (homologyMap q 2)).toLinearEquiv.symm.toAddEquiv.trans
        ((res 2).toLinearEquiv.toAddEquiv.trans e.symm.toAddEquiv))
  apply f.injective
  rw [map_zero]
  exact ht _ (by rw [← map_add, hz, map_zero])

/-- Paper: Complete III.4.4.1.1, p. 338. On any chart comparison with the
prescribed primitive representatives, the map on all exterior products
is computed by multiplying the representatives on successive edges. -/
public theorem chart_products {l : ℕ} (hq : QuasiIso q)
    (b : Module.Basis (Fin l) T M) (ht : ∀ x : (⋀[T]^2 M), x + x = 0 → x = 0)
    (u : Fin l → X.obj ⦋1⦌)
    (e : ∀ n : ℕ, (⋀[T]^n M) ≃ₗ[T] (B₀).homology (n : ℤ))
    (he : ∀ (n : ℕ) (I : Fin n ↪o Fin l), ∃ (x : (N).X n) (a : (B₀).cycles (n : ℤ)),
        (inc).f n x = edges X n (u ∘ I) ∧
        (B₀).iCycles (n : ℤ) a = (1 : T) ⊗ₜ[O,algebraMap O T]
          ((N).extendXIso emb (hf n)).inv x ∧
        e n (exteriorPower.ιMulti T n (b ∘ I)) = (B₀).homologyπ (n : ℤ) a)
    (D : M →ₗ[T] H 1)
    (hD : ∀ i, (K).homologyι 1 (D (b i)) =
      project Y 1 ((η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] u i)))
    (n : ℕ) (s : T) (v : Fin n → M) (x : Fin n → Y.obj ⦋1⦌)
    (hx : ∀ i, (K).homologyι 1 (D (v i)) = project Y 1 (x i)) :
    ∃ z : (L).cycles (n : ℤ),
      (L).iCycles (n : ℤ) z = ((K).extendXIso emb (hf n)).inv (s • edges Y n x) ∧
      (L).homologyπ (n : ℤ) z = homologyMap q (n : ℤ)
        ((res n).inv (e n (s • exteriorPower.ιMulti T n v))) := by
  obtain ⟨one,ho⟩ := unit_exists Y
  obtain ⟨p,hp⟩ := exterior_exists Y one D (no_two_torsion Y X η hq (e 2) ht) n
  let f : (⋀[T]^n M) →+ (L).homology (n : ℤ) :=
    ((homologyMap q (n : ℤ)).hom.toAddMonoidHom.comp
      (res n).inv.hom.toAddMonoidHom).comp (e n).toAddEquiv.toAddMonoidHom
  let g : (⋀[T]^n M) →+ (L).homology (n : ℤ) :=
    (classIso (O := O) Y n).hom.hom.toAddMonoidHom.comp p.toAddMonoidHom
  have hfg : ∀ ω, f ω = g ω := by
    apply frame_ext b n
    intro t I
    obtain ⟨r,a,hr,ha,he'⟩ := he n I
    change homologyMap q _ ((res n).inv (e n _)) = (classIso (O := O) Y n).hom (p _)
    rw [(e n).map_smul, he']
    apply bar_value Y X η n t r a ha
    erw [map_smul, hp, map_smul, hr, eta_edges, map_smul]
    exact congrArg (t • ·) (products_apply Y one ho n _ _ (fun i => hD (I i)))
  have hy : (K).homologyι n (p (s • exteriorPower.ιMulti T n v)) =
      project Y n (s • edges Y n x) := by
    rw [map_smul, hp, map_smul, map_smul]
    exact congrArg (s • ·) (products_apply Y one ho n _ x hx)
  obtain ⟨z,hz,hz'⟩ := classIso_cycle (O := O) Y n _ _ hy
  exact ⟨z,hz,hz'.trans (hfg _).symm⟩
end

end Masullo.ADIII.HTCups
