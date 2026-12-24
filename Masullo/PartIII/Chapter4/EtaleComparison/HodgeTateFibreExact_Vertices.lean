module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Action
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Etale
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-! The vertex and one-edge calculations used to compare cup products in
Complete, III.4.4.1.1. The geometric presentation is needed for just one model
of the integral bar. -/

noncomputable section
namespace Masullo.ADIII.HTCups
open CategoryTheory Limits AlgebraicTopology SimplexCategory NumberField IsDedekindDomain
open Masullo.ADII.Scholze Masullo.ADII.Hab
open scoped TensorProduct Simplicial KaehlerDifferential Classical

section
variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T] {l Q : ℕ} {π : O}

/-- Flatness of the twisted chart over the fibre follows from an étale frame. -/
public theorem flat_of_frame (fr : MvPolynomial (Fin l) O →ₐ[O] T) (het : fr.toRingHom.Etale) :
    Module.Flat O T := by
  let P := MvPolynomial (Fin l) O
  let : Algebra P T := fr.toRingHom.toAlgebra
  have : IsScalarTower O P T := IsScalarTower.of_algebraMap_eq fun a => (fr.commutes a).symm
  have : Module.Flat P T :=
    RingHom.flat_algebraMap_iff.mp (RingHom.Etale.iff_flat_and_formallyUnramified.mp het).1
  exact Module.Flat.trans O P T

/-- The lattice and subdivision rules determine the comparison between
two models of the same bar, including its action on the edge generators. -/
private theorem bar_iso (U W : HodgeTateBar O π Q l) :
    ∃ e : U.bar ≅ W.bar, ∀ n x, W.embed n (e.hom.app n x) = U.embed n x := by
  let a (n : SimplexCategory) := (AlgEquiv.ofInjective (U.embed n) (U.inj n)).trans
    ((Subalgebra.equivOfEq _ _ ((U.lattice n).trans (W.lattice n).symm)).trans
      (AlgEquiv.ofInjective (W.embed n) (W.inj n)).symm)
  have ha (n : SimplexCategory) (x : U.bar.obj n) : W.embed n (a n x) = U.embed n x := by
    let i := AlgEquiv.ofInjective (W.embed n) (W.inj n)
    exact congrArg Subtype.val (i.apply_symm_apply
      ((Subalgebra.equivOfEq _ _ ((U.lattice n).trans (W.lattice n).symm))
        ((AlgEquiv.ofInjective (U.embed n) (U.inj n)) x)))
  refine ⟨NatIso.ofComponents (fun n => CommAlgCat.isoMk (a n)) ?_, ha⟩
  intro n m f
  ext x
  apply W.inj
  change W.embed m (a m (U.bar.map f x)) = W.embed m (W.bar.map f (a n x))
  rw [ha, U.subdivision, W.subdivision, ha]

private theorem change_bar (U W : HodgeTateBar O π Q l)
    (Y : CosimplicialObject (CommAlgCat.{0} T))
    (η : W.bar ⋙ htAlgebraBaseChange O T ⟶ Y)
    (hf : Module.FaithfullyFlat T (Y.obj ⦋0⦌))
    (hc : ∀ n, Nonempty (IsColimit (htVertexCofan η (Y.obj ⦋0⦌)
      (fun m k => Y.map (SimplexCategory.const ⦋0⦌ m k)) n)))
    (hflat : Module.Flat O T) :
    ∃ θ : U.bar ⋙ htAlgebraBaseChange O T ⟶ Y, QuasiIso (htChartAlternatingMap U.bar θ) ∧
      ∀ x : U.bar.obj ⦋1⦌, ∃ y : W.bar.obj ⦋1⦌, W.embed ⦋1⦌ y = U.embed ⦋1⦌ x ∧
        (η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] y) = (θ.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] x) := by
  obtain ⟨e,he⟩ := bar_iso U W
  let a := Functor.isoWhiskerRight e (htAlgebraBaseChange O T)
  refine ⟨a.hom ≫ η, htChartAlternatingMap_quasiIso _ _ hflat ?_, fun x =>
    ⟨e.hom.app _ x, he _ x, ?_⟩⟩
  · have hη := htVertexCoproduct_quasiIso η _ _ hf hc (by
      intro n m f i
      rw [← Y.map_comp]
      rfl)
    rw [Functor.whiskerRight_comp, Functor.map_comp]
    exact quasiIso_comp _ _ (hφ' := hη)
  · change _ = (η.app ⦋1⦌).hom ((Algebra.TensorProduct.map (AlgHom.id T T)
      (e.hom.app ⦋1⦌).hom) ((1 : T) ⊗ₜ[O] x))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Flatness removes two-torsion from the exterior square, including in residue characteristic two. -/
public theorem no_two_torsion_exterior {P : Type} [AddCommGroup P] [Module T P]
    [IsDomain O] [Module.Flat O T] (h : (2 : O) ≠ 0) (b : Module.Basis (Fin l) T P)
    (x : ⋀[T]^2 P) (hx : x + x = 0) : x = 0 := by
  apply (b.exteriorPower 2).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply (smul_eq_zero_iff_right h).mp
  rw [two_smul, ← Finsupp.add_apply, ← map_add, hx, map_zero, Finsupp.zero_apply]

end

section Uniqueness

open scoped ChangeOfRings
variable {O S T : Type} [CommRing O] [CommRing S] [CommRing T] [Algebra O T]
  {f : S →+* O} {E : CosimplicialObject (CommAlgCat.{0} S)}
  {X Y : CosimplicialObject (CommAlgCat.{0} T)}

local notation "j" => algebraMap O T
local notation "res" => RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars j

/-- The image of reduction spans each simplex over the fibre ring. -/
private theorem Reduction.induction (d : Reduction f E X) (n : ℕ) (P : X.obj ⦋n⦌ → Prop)
    (h : ∀ (a : O) x, P (j a • d.ρ n x))
    (add : ∀ x y, P x → P y → P (x + y)) (x : X.obj ⦋n⦌) : P x := by
  let A := (E ⋙ RelativeAlgebra.underlying S).obj ⦋n⦌
  let e := d.cmp.app ⦋n⦌
  have step (z : (ModuleCat.extendScalars f).obj A) : P (e.inv z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      let b : O := a
      have eq : e.hom (j b • d.ρ n y) = a ⊗ₜ[S] y := by
        have he : e.hom (d.ρ n y) = (1 : O) ⊗ₜ[S,f] y := d.read n y
        refine (map_smul e.hom.hom b (show (X ⋙ res).obj ⦋n⦌ from d.ρ n y)).trans ?_
        erw [he]
        exact (ModuleCat.ExtendScalars.smul_tmul f (M := A) b 1 y).trans
          (congrArg (fun s : O => s ⊗ₜ[S,f] y) (mul_one b))
      exact (congrArg P (e.toLinearEquiv.symm_apply_eq.mpr eq.symm)).mpr (h b y)
    | add u v hx hy =>
      exact (congrArg P (e.inv.hom.map_add u v)).mpr (add _ _ hx hy)
  exact (congrArg P (e.toLinearEquiv.symm_apply_apply x)).mp (step (e.hom x))

private def Reduction.compare (d : Reduction f E X) (d' : Reduction f E Y)
    (n : SimplexCategory) : X.obj n ≃+ Y.obj n :=
  ((d.cmp ≪≫ d'.cmp.symm).app n).toLinearEquiv.toAddEquiv

private theorem Reduction.compare_read (d : Reduction f E X) (d' : Reduction f E Y) (n : ℕ)
    (x : E.obj ⦋n⦌) : d.compare d' ⦋n⦌ (d.ρ n x) = d'.ρ n x := by
  change d'.cmp.inv.app ⦋n⦌ (d.cmp.hom.app ⦋n⦌ (d.ρ n x)) = _
  rw [d.read, ← d'.read]
  exact (d'.cmp.app ⦋n⦌).toLinearEquiv.symm_apply_apply _

private theorem Reduction.compare_smul (d : Reduction f E X) (d' : Reduction f E Y)
    (n : SimplexCategory) (a : O) (x : X.obj n) :
    d.compare d' n (j a • x) = j a • d.compare d' n x :=
  map_smul ((d.cmp ≪≫ d'.cmp.symm).hom.app n).hom a (show (X ⋙ res).obj n from x)

private theorem Reduction.compare_mul (d : Reduction f E X) (d' : Reduction f E Y) (n : ℕ)
    (x y : X.obj ⦋n⦌) :
    d.compare d' ⦋n⦌ (x * y) = d.compare d' ⦋n⦌ x * d.compare d' ⦋n⦌ y := by
  induction x using d.induction n with
  | h a x =>
    induction y using d.induction n with
    | h b y =>
      rw [smul_mul_assoc, mul_smul_comm, ← map_mul, compare_smul, compare_smul,
        compare_smul, compare_smul, compare_read, compare_read, compare_read, map_mul,
        smul_mul_assoc, mul_smul_comm]
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]

private theorem Reduction.compare_base (d : Reduction f E X) (d' : Reduction f E Y)
    {R : Type} (c : R → T) (hs : Submodule.span O (Set.range c) = ⊤)
    (h : ∀ r, d.compare d' ⦋0⦌ (algebraMap T (X.obj ⦋0⦌) (c r)) =
      algebraMap T (Y.obj ⦋0⦌) (c r))
    (n : SimplexCategory) (t : T) :
    d.compare d' n (algebraMap T (X.obj n) t) = algebraMap T (Y.obj n) t := by
  have h₀ : d.compare d' ⦋0⦌ (algebraMap T (X.obj ⦋0⦌) t) = algebraMap T (Y.obj ⦋0⦌) t := by
    have ht : t ∈ Submodule.span O (Set.range c) := hs ▸ Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem _ hr => obtain ⟨r,rfl⟩ := hr; exact h r
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul (algebraMap T (X.obj ⦋0⦌)), ← Algebra.smul_def,
        compare_smul, hx, Algebra.smul_def, map_mul]
  let θ := SimplexCategory.const ⦋0⦌ n 0
  have hn : d.compare d' n ((X.map θ).hom (algebraMap T (X.obj ⦋0⦌) t)) =
      (Y.map θ).hom (d.compare d' ⦋0⦌ (algebraMap T (X.obj ⦋0⦌) t)) :=
    ConcreteCategory.congr_hom ((d.cmp ≪≫ d'.cmp.symm).hom.naturality θ)
      (algebraMap T (X.obj ⦋0⦌) t)
  rw [h₀, AlgHom.commutes, AlgHom.commutes] at hn
  exact hn

/-- The comparison between two reductions respects the algebra structures
when their chart actions agree on the spanning vertex powers. -/
private theorem Reduction.iso (d : Reduction f E X) (d' : Reduction f E Y)
    {R : Type} (c : R → T) (hs : Submodule.span O (Set.range c) = ⊤)
    (v : R → E.obj ⦋0⦌)
    (hv : ∀ r, d.ρ 0 (v r) = algebraMap T (X.obj ⦋0⦌) (c r))
    (hv' : ∀ r, d'.ρ 0 (v r) = algebraMap T (Y.obj ⦋0⦌) (c r)) :
    ∃ e : X ≅ Y, ∀ (n : ℕ) x, (e.hom.app ⦋n⦌).hom (d.ρ n x) = d'.ρ n x := by
  have hb := d.compare_base d' c hs (fun r => by rw [← hv, compare_read, hv'])
  let a (n : SimplexCategory) : X.obj n ≃ₐ[T] Y.obj n :=
    { d.compare d' n with
      map_mul' := d.compare_mul d' n.len
      map_smul' := fun t x => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (d.compare_mul d' n.len _ _).trans (congrArg (· * d.compare d' n x) (hb n t)) }
  refine ⟨NatIso.ofComponents (fun n => CommAlgCat.isoMk (a n)) ?_, d.compare_read d'⟩
  intro n m θ
  exact CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((d.cmp ≪≫ d'.cmp.symm).hom.naturality θ) x)

/-- Transport the coproduct, changing both its apex and each vertex factor. -/
private theorem vertex_coproduct {B : CosimplicialObject (CommAlgCat.{0} T)}
    (η : B ⟶ X) (e : X ≅ Y) (n : SimplexCategory)
    (hc : Nonempty (IsColimit (htVertexCofan η (X.obj ⦋0⦌)
      (fun m k => X.map (SimplexCategory.const ⦋0⦌ m k)) n))) :
    Nonempty (IsColimit (htVertexCofan (η ≫ e.hom) (Y.obj ⦋0⦌)
      (fun m k => Y.map (SimplexCategory.const ⦋0⦌ m k)) n)) := by
  let D (Z : CosimplicialObject (CommAlgCat.{0} T)) (k : Option (Fin (n.len+1))) :=
    k.elim (B.obj n) (fun _ => Z.obj ⦋0⦌)
  let a : ∀ k, D X k ≅ D Y k
    | none => Iso.refl _
    | some _ => e.app ⦋0⦌
  let α : Discrete.functor (D X) ≅ Discrete.functor (D Y) := Discrete.natIso fun k => a k.as
  refine ⟨(IsColimit.equivOfNatIsoOfIso α
    (htVertexCofan η _ (fun m k => X.map (SimplexCategory.const ⦋0⦌ m k)) n)
    (htVertexCofan (η ≫ e.hom) _ (fun m k => Y.map (SimplexCategory.const ⦋0⦌ m k)) n)
    (Cocone.ext (e.app n) ?_)) hc.some⟩
  rintro ⟨_|k⟩
  · change (𝟙 _ ≫ η.app n) ≫ e.hom.app n = η.app n ≫ e.hom.app n
    rw [Category.id_comp]
  · let θ := SimplexCategory.const ⦋0⦌ n k
    change (e.inv.app ⦋0⦌ ≫ X.map θ) ≫ e.hom.app n = Y.map θ
    rw [Category.assoc, e.hom.naturality, e.inv_hom_id_app_assoc]

end Uniqueness

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "O" => htFibreRing M v w
local notation "T" R => htTwistedAlgebra M v w R
local notation "Bar" l => HodgeTateBar O (htFibreUniformizer M v w) v.asIdeal.absNorm l

/-- The constant two survives on the fibre. In the completed local ring it
divides a power of the coherent generator. -/
public theorem two_ne_zero_fibre (hw : w.asIdeal.LiesOver v.asIdeal)
    (hπ : htFibreUniformizer M v w ≠ 0) : (2 : O) ≠ 0 := by
  have := htFibreRing_isDomain M v hw
  let V := w.adicCompletionIntegers H
  let d := algebraMap (𝓞 H) V (c.pi v)
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (two_ne_zero : (2 : V) ≠ 0) (primeGenerator_uniformizer c hw)
  obtain ⟨_,_,e,he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  let j := (Ideal.Quotient.mk (Ideal.span {M.localDivisionFactor v w 1})).comp PowerSeries.C
  have h : e (htFibreUniformizer M v w) = j d := by
    rw [htFibreUniformizer, he, localDiscMap, PowerSeries.map_C]
    rfl
  have hd := (hn.map (e.symm.toRingHom.comp j)).dvd
  change e.symm (j (2 : V)) ∣ e.symm (j (d ^ n)) at hd
  intro hz
  rw [map_pow, ← h, map_pow, e.symm_apply_apply, map_ofNat, map_ofNat, hz, zero_dvd_iff] at hd
  exact pow_ne_zero _ hπ hd

/-- The chart coordinates linearly span after the twist. -/
public theorem coord_span (R : CommAlgCat.{0} (𝓞 H))
    (ht : ∀ (a : twistedHtFibreRing M v w) (r : R),
      (a ⊗ₜ[𝓞 H] r : T R) = twistedHtFibreRingEquiv M v w a • htTwistedAlgebra.coord M v w r) :
    Submodule.span O (Set.range (fun r : R => htTwistedAlgebra.coord M v w r)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a r =>
    erw [ht a r]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩)
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb

/-- Paper: Complete III.4.4.1.1, p. 337, (III.4.4.1.4). The degree-zero
algebra is a faithfully flat cover of the twisted chart. In each simplex the
copies of that algebra at the vertices, together with the bar coordinates
on successive edges, present the reduced Adams algebra as a coproduct.
The primitive coordinates are the divided first differences of the frame.

The input is the Witt description of the lifts of relations over a fixed
chart point. Projection to the frame and normal directions splits the action
on the lifts. Only the algebra presentation for one bar model is required. -/
public theorem adams_vertex_algebra (hw : w.asIdeal.LiesOver v.asIdeal)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (Y : CosimplicialObject (CommAlgCat.{0} (T R.obj)))
    (d : Reduction (toHtFibreRing M v w) ((adamsCosimplicialFunctor M).obj R.obj) Y)
    (hv : ∀ r : R.obj, d.ρ 0 ((htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj r)) =
      algebraMap (T R.obj) (Y.obj ⦋0⦌) (htTwistedAlgebra.coord M v w r)) :
    let C := (adamsComplexExtFunctor M).obj R.obj
    Module.FaithfullyFlat (T R.obj) (Y.obj ⦋0⦌) ∧
    ∃ (W : Bar l) (η : W.bar ⋙ htAlgebraBaseChange O (T R.obj) ⟶ Y),
      (∀ n, Nonempty (IsColimit (htVertexCofan η (Y.obj ⦋0⦌)
        (fun m k => Y.map (SimplexCategory.const ⦋0⦌ m k)) n))) ∧
      ∀ (i : Fin l) (b : C.X 1) (z : W.bar.obj ⦋1⦌),
        C.d 0 1 (vertexPower M v R.obj (frame (MvPolynomial.X i))) = M.divisionFactor v 1 • b →
        W.embed ⦋1⦌ z = MvPolynomial.X (0,i) →
        d.ρ 1 ((htAdamsTermIso M R.obj 1).hom b) =
          (η.app ⦋1⦌).hom ((1 : T R.obj) ⊗ₜ[O] z) := by
  obtain ⟨W⟩ := exists_hodgeTateBar M v hw l
  obtain ⟨X, η, cmp, ρ, hρ, hx, hf, hc, he⟩ :=
    htAdams_reduced_presentation M v w R hw l frame et W
  let d₀ : Reduction (toHtFibreRing M v w) ((adamsCosimplicialFunctor M).obj R.obj) X :=
    ⟨cmp, ρ, hρ⟩
  have hs := coord_span M v w R.obj (by
    intro a r
    rw [Algebra.smul_def]
    change _ = ((twistedHtFibreRingEquiv M v w).symm
      (twistedHtFibreRingEquiv M v w a) ⊗ₜ[𝓞 H] (1 : R.obj)) *
      ((1 : twistedHtFibreRing M v w) ⊗ₜ[𝓞 H] r)
    rw [RingEquiv.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  obtain ⟨e, hr⟩ := d₀.iso d (htTwistedAlgebra.coord M v w) hs
    (fun r => (htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj r)) hx hv
  refine ⟨Module.FaithfullyFlat.of_linearEquiv _ (X.obj ⦋0⦌)
    (CommAlgCat.algEquivOfIso (e.app ⦋0⦌)).symm.toLinearEquiv,
    W, η ≫ e.hom, fun n => vertex_coproduct η e n (hc n), ?_⟩
  intro i b z hb hz
  exact (hr 1 _).symm.trans (congrArg (e.hom.app ⦋1⦌).hom (he i b z hb hz))

/-- Descent and invariance under a change of integral bar model. -/
public theorem chart (hw : w.asIdeal.LiesOver v.asIdeal)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : Bar l) (hflat : Module.Flat O (T R.obj))
    (hs : Submodule.span O (Set.range (fun r : R.obj => htTwistedAlgebra.coord M v w r)) = ⊤)
    (hd : ∀ i : R.obj, ∃ b : ((adamsCosimplicialFunctor M).obj R.obj).obj ⦋1⦌,
      ((adamsCosimplicialFunctor M).obj R.obj).map (δ 0)
        ((htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj i)) -
      ((adamsCosimplicialFunctor M).obj R.obj).map (δ 1)
        ((htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj i)) = M.divisionFactor v 1 • b) :
    let C := (adamsComplexExtFunctor M).obj R.obj
    ∃ (Y : CosimplicialObject (CommAlgCat.{0} (T R.obj)))
      (η : U.bar ⋙ htAlgebraBaseChange O (T R.obj) ⟶ Y)
      (d : Reduction (toHtFibreRing M v w) ((adamsCosimplicialFunctor M).obj R.obj) Y),
      QuasiIso (htChartAlternatingMap U.bar η) ∧
      (∀ r : R.obj, d.ρ 0 ((htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj r)) =
        algebraMap (T R.obj) (Y.obj ⦋0⦌) (htTwistedAlgebra.coord M v w r)) ∧
      ∀ (i : Fin l) (b : C.X 1) (z : U.bar.obj ⦋1⦌),
        C.d 0 1 (vertexPower M v R.obj (frame (MvPolynomial.X i))) = M.divisionFactor v 1 • b →
        U.embed ⦋1⦌ z = MvPolynomial.X (0,i) →
        d.ρ 1 ((htAdamsTermIso M R.obj 1).hom b) =
          (η.app ⦋1⦌).hom ((1 : T R.obj) ⊗ₜ[O] z) := by
  obtain ⟨Y,d,hv⟩ := adams_reduction M v w R.obj hs hd
  obtain ⟨hf,W,η,hc,he⟩ := adams_vertex_algebra M v w hw R l frame et Y d hv
  obtain ⟨θ,hθ,ht⟩ := change_bar U W Y η hf hc hflat
  refine ⟨Y,θ,d,hθ,hv,?_⟩
  intro i b z hb hz
  obtain ⟨y,hy,hy'⟩ := ht z
  exact (he i b y hb (hy.trans hz)).trans hy'

end Masullo.ADIII.HTCups
