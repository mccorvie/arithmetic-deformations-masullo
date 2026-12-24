module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.Complex
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ScalarExtension
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.DerivedCategoryOfTorsionSheaves
import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransfer_Imports

/-!
# Change of algebraically closed field for finite étale cohomology

Paper: Complete Theorem I.3.5.3.2, p. 103. The two embeddings of the algebraic closure
of the rationals are fixed for every scheme, coefficient level and degree.

We use one extension to a field isomorphism respecting both embeddings.
`changeClosed_restrict` gives its action on the actual restrictions from ℚ̄.
The comparison and both naturality laws are unconditional. Only the identification
with the inverse of one restriction followed by the other uses `ProperRestriction`,
the specialization of Stacks Tag 0DDG. The module proving that tag imports
`MapHomologicalComplexExactness`, which conflicts with TauCeti in this project.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Masullo.ADI.Scholze

attribute [local instance] HasDerivedCategory.standard HasExt.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "Qbar" => AlgebraicClosure ℚ

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The two fixed embeddings of ℚ̄. -/
structure Embeddings (p : Nat.Primes) where
  complex : Qbar →ₐ[ℚ] ℂ
  padic : Qbar →ₐ[ℚ] ℂ_[p.val]

instance Embeddings.nonempty (p : Nat.Primes) : Nonempty (Embeddings p) :=
  ⟨⟨IsAlgClosed.lift, IsAlgClosed.lift⟩⟩

section Extension

open Cardinal

/-- Extend an identification of transcendence bases while keeping the base field fixed. -/
private theorem extendBases {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [IsAlgClosed K] [IsAlgClosed L]
    {ι κ : Type} {v : ι → K} {w : κ → L} (e : ι ≃ κ)
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) :
    Nonempty (K ≃ₐ[R] L) := by
  let S := Algebra.adjoin R (Set.range v)
  let T := Algebra.adjoin R (Set.range w)
  let a : S ≃ₐ[R] T := hv.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv R e).trans hw.1.aevalEquiv)
  let : IsAlgClosure S K := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let : IsAlgClosure T L := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  refine ⟨AlgEquiv.ofCommutes (IsAlgClosure.equivOfEquiv K L a.toRingEquiv) ?_⟩
  intro r
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L a.toRingEquiv (algebraMap R S r)
  exact h.trans (congrArg (algebraMap T L) (a.commutes r))

private theorem extendCountable {R K L : Type} [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [IsAlgClosed K] [IsAlgClosed L]
    (hr : #R ≤ ℵ₀) (hk : #K = 𝔠) (hl : #L = 𝔠) : Nonempty (K ≃ₐ[R] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hs' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hr
    (aleph0_lt_continuum.trans_eq hk.symm)
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hr
    (aleph0_lt_continuum.trans_eq hl.symm)
  obtain ⟨e⟩ := Cardinal.eq.mp (hs'.symm.trans (hk.trans (hl.symm.trans ht')))
  exact extendBases e hs ht

open Filter Topology in
private theorem completionBound {K : Type} [MetricSpace K] (h : #K ≤ 𝔠) :
    #(UniformSpace.Completion K) ≤ 𝔠 := by
  have hd (z : UniformSpace.Completion K) : ∃ a : ℕ → K,
      Tendsto (fun n => (a n : UniformSpace.Completion K)) atTop (𝓝 z) := by
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe z)
    choose a ha using hu
    exact ⟨a, hl.congr (fun n => (ha n).symm)⟩
  choose a ha using hd
  refine (Cardinal.mk_le_of_injective (f := a) fun x y hxy =>
    tendsto_nhds_unique (ha x) (hxy.symm ▸ ha y)).trans ?_
  rw [← power_def, mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

private theorem cardinalCp (p : Nat.Primes) : #ℂ_[p.val] = 𝔠 := by
  have hq : #ℚ_[p.val] ≤ 𝔠 := calc
    #ℚ_[p.val] ≤ #(PadicSeq p.val) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by rw [← power_def, Cardinal.mkRat, mk_nat, aleph0_power_aleph0]
  have ha := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p.val] (PadicAlgCl p.val)).trans
    (max_le hq aleph0_le_continuum)
  exact (completionBound ha).antisymm (continuum_le_cardinal_of_nontriviallyNormedField _)

/-- The field isomorphism can be required to respect both prescribed embeddings. -/
private theorem existsExtension {p : Nat.Primes} (e : Embeddings p) :
    ∃ a : ℂ_[p.val] ≃+* ℂ, ∀ x, a (e.padic x) = e.complex x := by
  let := e.padic.toRingHom.toAlgebra
  let := e.complex.toRingHom.toAlgebra
  have h : #Qbar ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans
    (max_le (le_of_eq Cardinal.mkRat) le_rfl)
  obtain ⟨a⟩ := extendCountable h (cardinalCp p) mk_complex
  exact ⟨a.toRingEquiv, a.commutes⟩

end Extension

section Restriction

variable {U V W : Scheme.{0}}

/-- Cohomology with constant coefficients, in the universes of `etaleCohomology_spec`. -/
@[expose] def finiteEtaleFunctor (X : Scheme.{0}) (n : ℕ) :
    AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2} :=
  constantSheaf X.smallEtaleTopology _ ⋙ Sheaf.functorH.{2,1} X.smallEtaleTopology n

private theorem restrict_map (f : U ⟶ V) {F G : Sheaf V.smallEtaleTopology AddCommGrpCat.{1}}
    (r : F ⟶ G) (n : ℕ) (x : Sheaf.H.{2} F n) :
    etaleCohomologyRestrictionMap.{0,0,2} f G n (Sheaf.H.map.{2} r n x) =
      Sheaf.H.map.{2} ((etaleAbelianInverseImage.{0,0} f).map r) n
        (etaleCohomologyRestrictionMap.{0,0,2} f F n x) :=
  etaleCohomologyRestrictionMap_comp_mk₀.{0,0,2} f r n x

/-- Pull back the class by the Stacks restriction map, then identify the pulled-back
constant sheaf with the constant sheaf on the source. -/
def finiteEtaleMap (f : U ⟶ V) (n : ℕ) :
    finiteEtaleFunctor V n ⟶ finiteEtaleFunctor U n where
  app A := AddCommGrpCat.ofHom
    ((Sheaf.H.map.{2} ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A) n).comp
      (etaleCohomologyRestrictionMap.{0,0,2} f
        ((constantSheaf V.smallEtaleTopology _).obj A) n))
  naturality := by
    intro A B r
    apply AddCommGrpCat.ext
    intro x
    let a := (constantSheaf V.smallEtaleTopology AddCommGrpCat.{1}).map r
    let b := (constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}).map r
    let e := etaleAbelianInverseImageConstantIso.{0,0} f
    let F := etaleAbelianInverseImage.{0,0} f
    have h : F.map a ≫ e.hom.app B = e.hom.app A ≫ b := e.hom.naturality r
    let y : Sheaf.H.{2} ((constantSheaf V.smallEtaleTopology _).obj A) n := x
    change Sheaf.H.map.{2} (e.hom.app B) n
        (etaleCohomologyRestrictionMap.{0,0,2} f _ n (Sheaf.H.map.{2} a n y)) =
      Sheaf.H.map.{2} b n (Sheaf.H.map.{2} (e.hom.app A) n
        (etaleCohomologyRestrictionMap.{0,0,2} f _ n y))
    rw [restrict_map f a n y, ← Sheaf.H.map_comp_apply, h, Sheaf.H.map_comp_apply]

theorem finiteEtaleMap_apply (f : U ⟶ V) (n : ℕ) (A : AddCommGrpCat.{1})
    (x : (finiteEtaleFunctor V n).obj A) :
    (finiteEtaleMap f n).app A x =
      Sheaf.H.map.{2} ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A) n
        (etaleCohomologyRestrictionMap.{0,0,2} f
          ((constantSheaf V.smallEtaleTopology _).obj A) n x) := by rfl

theorem finiteEtaleMap_comp (a : V ⟶ W) (b : U ⟶ V) (ba : U ⟶ W) (h : ba = b ≫ a)
    (n : ℕ) (A : AddCommGrpCat.{1}) (x : (finiteEtaleFunctor W n).obj A) :
    (finiteEtaleMap b n).app A ((finiteEtaleMap a n).app A x) =
      (finiteEtaleMap ba n).app A x := by
  rw [finiteEtaleMap_apply, finiteEtaleMap_apply, finiteEtaleMap_apply, restrict_map,
    ← Sheaf.H.map_comp_apply, etaleAbelianInverseImageConstantIso_comp.{0,0} a b ba h A,
    Sheaf.H.map_comp_apply]
  exact congrArg (Sheaf.H.map.{2} _ n) (etaleCohomologyRestrictionMap_comp.{0,0,2} a b ba h
    ((constantSheaf W.smallEtaleTopology _).obj A) n x)

open CategoryTheory.Abelian in
theorem finiteEtaleMap_id (n : ℕ) (A : AddCommGrpCat.{1})
    (x : (finiteEtaleFunctor U n).obj A) :
    (finiteEtaleMap (𝟙 U) n).app A x = x := by
  let e := (smallEtaleBaseChangeId U).symm
  let w := etaleSheafInverseImageComparison U (𝟙 U) e AddCommGrpCat.{1}
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let y : Sheaf.H.{2} ((constantSheaf U.smallEtaleTopology _).obj A) n := x
  let : (etaleAbelianInverseImage.{0,0} (𝟙 U)).Additive :=
    etaleAbelianInverseImage_additive.{0,0} _
  have : PreservesFiniteLimits (etaleAbelianInverseImage.{0,0} (𝟙 U)) :=
    etaleAbelianInverseImage_preservesFiniteLimits.{0,0} _
  have hw := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor.{2,2} w.hom _ n y
  rw [Stacks.ExtFunctorial.mapExactFunctor_id _ n y,
    etaleSheafInverseImageComparison_app_constantSheaf.{0,0} _ e Z,
    etaleSheafInverseImageComparison_app_constantSheaf.{0,0} _ e A] at hw
  let c := etaleAbelianInverseImageConstantIso.{0,0} (𝟙 U)
  change ((Ext.mk₀.{2} (c.inv.app Z)).comp
    (Ext.mapExactFunctor.{2,2} (etaleAbelianInverseImage.{0,0} (𝟙 U)) y) (zero_add n)).comp
      (Ext.mk₀.{2} (c.hom.app A)) (add_zero n) = y
  rw [Ext.comp_assoc_of_third_deg_zero, ← hw, Ext.mk₀_comp_mk₀_assoc,
    Iso.inv_hom_id_app, Ext.mk₀_id_comp]

/-- Restriction along a scheme isomorphism is an equivalence, with the inverse
given by restriction in the opposite direction. -/
def finiteEtaleEquiv (i : U ≅ V) (n : ℕ) (A : AddCommGrpCat.{1}) :
    (finiteEtaleFunctor V n).obj A ≃+ (finiteEtaleFunctor U n).obj A where
  toFun := (finiteEtaleMap i.hom n).app A
  invFun := (finiteEtaleMap i.inv n).app A
  left_inv x := (finiteEtaleMap_comp i.hom i.inv _ i.inv_hom_id.symm n A x).trans
    (finiteEtaleMap_id n A x)
  right_inv x := (finiteEtaleMap_comp i.inv i.hom _ i.hom_inv_id.symm n A x).trans
    (finiteEtaleMap_id n A x)
  map_add' := ((finiteEtaleMap i.hom n).app A).hom.map_add

theorem finiteEtaleEquiv_apply (i : U ≅ V) (n : ℕ) (A : AddCommGrpCat.{1})
    (x : (finiteEtaleFunctor V n).obj A) :
    finiteEtaleEquiv i n A x = (finiteEtaleMap i.hom n).app A x := by rfl

end Restriction

section BettiPullbacks

open CategoryTheory.Abelian

variable {U V : Scheme.{0}} (f : U ⟶ V)

private def inverseImageIso : etaleAbelianInverseImage.{0,0} f ≅ smallEtalePullbackAb f :=
  (etaleAbelianInverseImageDirectImageAdj.{0,0} f).leftAdjointUniq (smallEtaleAdjunctionAb f)

/-- The constant-sheaf isomorphism defined using the terminal objects agrees with
that of the explicit inverse image after the unique comparison of left adjoints. -/
private theorem inverseImageIso_constant (A : AddCommGrpCat.{1}) :
    (inverseImageIso f).hom.app ((constantSheaf V.smallEtaleTopology _).obj A) ≫
      (smallEtalePullbackAbConstantIso f).hom.app A =
        (etaleAbelianInverseImageConstantIso.{0,0} f).hom.app A := by
  let D := etaleAbelianInverseImageDirectImageAdj.{0,0} f
  let S : smallEtalePullbackAb f ⊣ etaleAbelianDirectImage.{0,0} f := smallEtaleAdjunctionAb f
  let C := smallEtaleConstantAdj V
  let B := (constantSheaf U.smallEtaleTopology _).obj A
  let m := (smallEtalePullbackAbConstantIso f).hom.app A
  apply ((C.comp D).homEquiv A B).injective
  refine Eq.trans ?_ (homEquiv_etaleAbelianInverseImageConstantIso.{0,0} f A).symm
  have h : D.homEquiv _ B ((inverseImageIso f).hom.app _ ≫ m) = S.homEquiv _ B m := by
    rw [Adjunction.homEquiv_naturality_right, S.homEquiv_unit]
    exact congrArg (fun a => a ≫ (etaleAbelianDirectImage.{0,0} f).map m)
      (Adjunction.homEquiv_leftAdjointUniq_hom_app D S _)
  have h' : (C.comp S).homEquiv A B m = (smallEtaleConstantAdj U).unit.app A ≫
      (smallEtalePushforwardAbΓIso f).inv.app B := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_conjugateEquiv_symm (smallEtaleConstantAdj U) (C.comp S)
      (smallEtalePushforwardAbΓIso f).inv A).symm
  refine (congrArg (C.homEquiv A _) h).trans (h'.trans ?_)
  exact Stacks.ConstantSheaf.constantSheafSection_restrict U.smallEtaleTopology _ A
    ((etaleSiteTerminalIsTerminal U).from ((smallEtaleBaseChange f).obj (etaleSiteTerminal V)))

/-- The restriction above is the exact inverse-image formula for finite pullbacks
in `BettiPullbacksExact`, using `Ext` in universe 2 on both sites. -/
theorem finiteEtaleMap_eq_pullback (n : ℕ) (A : AddCommGrpCat.{1})
    (x : Sheaf.H.{2} ((constantSheaf V.smallEtaleTopology _).obj A) n) :
    (finiteEtaleMap f n).app A x =
      (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).inv.app
        (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
          ((Ext.mapExactFunctor.{2,2} (smallEtalePullbackAb f) x).comp
            (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).hom.app A)) (add_zero n))
          (zero_add n) := by
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let F := constantSheaf V.smallEtaleTopology AddCommGrpCat.{1}
  let e := etaleAbelianInverseImageConstantIso.{0,0} f
  let d := smallEtalePullbackAbConstantIso f
  let i := inverseImageIso f
  have hi : e.inv.app Z ≫ i.hom.app (F.obj Z) = d.inv.app Z := by
    rw [← cancel_mono (d.hom.app Z), Category.assoc, inverseImageIso_constant,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  let : (etaleAbelianInverseImage.{0,0} f).Additive := etaleAbelianInverseImage_additive.{0,0} f
  have : PreservesFiniteLimits (etaleAbelianInverseImage.{0,0} f) :=
    etaleAbelianInverseImage_preservesFiniteLimits.{0,0} f
  have h := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor.{2,2} i.hom (F.obj Z) n x
  change ((Ext.mk₀.{2} (e.inv.app Z)).comp
      (Ext.mapExactFunctor.{2,2} (etaleAbelianInverseImage.{0,0} f) x) (zero_add n)).comp
      (Ext.mk₀.{2} (e.hom.app A)) (add_zero n) = _
  rw [Ext.comp_assoc_of_third_deg_zero, ← inverseImageIso_constant,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero
      (Ext.mapExactFunctor.{2,2} (etaleAbelianInverseImage.{0,0} f) x), ← h,
    ← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, hi,
    Ext.comp_assoc_of_third_deg_zero]

end BettiPullbacks

section Coefficients

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The finite coefficient group,
lifted to the universe of the small étale site. -/
@[expose] def coeff (p : Nat.Primes) (k : ℕ) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k)))

/-- Reduction from level `k + 1` to level `k`, as in `etaleCohomology_spec`. -/
@[expose] def reduce (p : Nat.Primes) (k : ℕ) : coeff p (k + 1) ⟶ coeff p k :=
  AddCommGrpCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p.val k.le_succ) _).comp
      ULift.ringEquiv.toRingHom)).toAddMonoidHom)

/-- The lifted finite constant sheaf is annihilated by its modulus. -/
theorem coeff_nsmul (p : Nat.Primes) (k : ℕ) (U : Scheme.{0}) :
    p.val ^ k • 𝟙 ((constantSheaf U.smallEtaleTopology _).obj (coeff p k)) = 0 := by
  have hc : p.val ^ k • 𝟙 (coeff p k) = 0 := by
    apply AddCommGrpCat.ext
    intro x
    apply ULift.ext
    exact ZModModule.char_nsmul_eq_zero (p.val ^ k) x.down
  let F := constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}
  simpa only [F.map_nsmul, F.map_id, F.map_zero] using congrArg F.map hc

theorem coeff_torsion (p : Nat.Primes) (k : ℕ) (U : Scheme.{0}) :
    Stacks.Torsion.torsionSheafProperty U.smallEtaleTopology
      ((constantSheaf U.smallEtaleTopology _).obj (coeff p k)) := by
  let F := (constantSheaf U.smallEtaleTopology _).obj (coeff p k)
  have kill (V : U.Etaleᵒᵖ) (x : ToType (F.obj.obj V)) : p.val ^ k • x = 0 := by
    have h : (p.val ^ k • 𝟙 F).hom.app V x = p.val ^ k • x := by
      change (p.val ^ k • 𝟙 F.obj).app V x = _
      rw [NatTrans.app_nsmul]
      rfl
    rw [coeff_nsmul] at h
    exact h.symm
  intro V x
  exact ⟨⊤, U.smallEtaleTopology.top_mem V, fun W f _ =>
    ⟨p.val ^ k, pow_pos p.property.pos k, kill (Opposite.op W) (F.obj.map f.op x)⟩⟩

end Coefficients

section Fibres

variable {N : ℕ+} {Y : Scheme.{0}}

/-- The base map from the spectrum of the chosen algebraic closure of ℚ. -/
@[expose] def qbarSpec (N : ℕ+) :=
  Spec.map (CommRingCat.ofHom ((algebraMap ℚ Qbar).comp (bettiToRat N)))

/-- The base map used to define `etaleCohomology`. -/
@[expose] def padicSpec (p : Nat.Primes) (N : ℕ+) :=
  Spec.map (CommRingCat.ofHom ((algebraMap ℚ ℂ_[p.val]).comp (bettiToRat N)))

/-- The base map defining the complex fibre. -/
@[expose] def complexSpec (N : ℕ+) :=
  Spec.map (CommRingCat.ofHom (bettiToComplex N))

/-- Finite étale cohomology of the geometric generic fibre over ℚ̄. -/
@[expose] def FinEtQbar (p : Nat.Primes) (g : Y ⟶ Base(N)) (k n : ℕ) : AddCommGrpCat.{2} :=
  (finiteEtaleFunctor (pullback g (qbarSpec N)) n).obj (coeff p k)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Étale cohomology over ℂₚ
with coefficients in ℤ/pᵏ. -/
@[expose] def FinEtCp (p : Nat.Primes) (g : Y ⟶ Base(N)) (k n : ℕ) : AddCommGrpCat.{2} :=
  (finiteEtaleFunctor (pullback g (padicSpec p N)) n).obj (coeff p k)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Étale cohomology over ℂ
with coefficients in ℤ/pᵏ. -/
@[expose] def FinEtC (p : Nat.Primes) (g : Y ⟶ Base(N)) (k n : ℕ) : AddCommGrpCat.{2} :=
  (finiteEtaleFunctor (pullback g (complexSpec N)) n).obj (coeff p k)

end Fibres

section FibreMaps

variable {N : ℕ+} {Y : Scheme.{0}} {K L M : CommRingCat.{0}}

private theorem spec_unique (s t : Spec K ⟶ Base(N)) : s = t := by
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (N.val : ℤ))
  exact Subsingleton.elim _ _

/-- The map of fibres induced by a map of spectra over ℤ[1/N]. -/
def fibreMap (g : Y ⟶ Base(N)) (s : Spec K ⟶ Base(N)) (t : Spec L ⟶ Base(N))
    (u : Spec K ⟶ Spec L) : pullback g s ⟶ pullback g t :=
  pullback.map g s g t (𝟙 _) u (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (spec_unique _ _)

variable (g : Y ⟶ Base(N)) (s : Spec K ⟶ Base(N)) (t : Spec L ⟶ Base(N))
  (u : Spec K ⟶ Spec L)

@[reassoc] theorem fibreMap_fst :
    fibreMap g s t u ≫ pullback.fst g t = pullback.fst g s := by
  simp only [fibreMap, pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc] theorem fibreMap_snd :
    fibreMap g s t u ≫ pullback.snd g t = pullback.snd g s ≫ u := by
  simp only [fibreMap, pullback.map, pullback.lift_snd]

/-- This identifies the direct fibre with scalar extension of the intermediate fibre. -/
theorem fibreMap_isPullback :
    IsPullback (fibreMap g s t u) (pullback.snd g s) (pullback.snd g t) u := by
  refine IsPullback.of_right ?_ (fibreMap_snd g s t u) (IsPullback.of_hasPullback g t)
  rw [fibreMap_fst, spec_unique (u ≫ t) s]
  exact IsPullback.of_hasPullback g s

private theorem fibreMap_comp (r : Spec M ⟶ Base(N)) (v : Spec L ⟶ Spec M)
    (w : Spec K ⟶ Spec M) (h : w = u ≫ v) :
    fibreMap g s r w = fibreMap g s t u ≫ fibreMap g t r v := by
  apply pullback.hom_ext
  · rw [Category.assoc, fibreMap_fst, fibreMap_fst, fibreMap_fst]
  · rw [Category.assoc, fibreMap_snd, fibreMap_snd, fibreMap_snd_assoc, h]

private theorem fibreMap_natural {X Z : Over Base(N)} (f : X ⟶ Z) :
    ((Over.pullback s).map f).left ≫ fibreMap Z.hom s t u =
      fibreMap X.hom s t u ≫ ((Over.pullback t).map f).left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, fibreMap_fst, Over.pullback_map_left,
      pullback.lift_fst, fibreMap_fst_assoc]
  · simp only [Category.assoc, fibreMap_snd, Over.pullback_map_left,
      pullback.lift_snd, pullback.lift_snd_assoc]

private def fibreIso (i : Spec K ≅ Spec L) : pullback g s ≅ pullback g t :=
  have : IsIso (fibreMap g s t i.hom) := by
    unfold fibreMap
    infer_instance
  asIso (fibreMap g s t i.hom)

end FibreMaps

section Comparison

variable {N : ℕ+} {Y : Scheme.{0}} {g : Y ⟶ Base(N)} {p : Nat.Primes}

/-- An isomorphism of the two spectra over the specified copy of ℚ̄. -/
def Embeddings.specIso (e : Embeddings p) :
    Spec (CommRingCat.of ℂ) ≅ Spec (CommRingCat.of ℂ_[p.val]) :=
  Scheme.Spec.mapIso (existsExtension e).choose.toCommRingCatIso.op

theorem Embeddings.specIso_commutes (e : Embeddings p) :
    Spec.map (CommRingCat.ofHom e.complex.toRingHom) =
      e.specIso.hom ≫ Spec.map (CommRingCat.ofHom e.padic.toRingHom) := by
  change _ = Spec.map (CommRingCat.ofHom (existsExtension e).choose.toRingHom) ≫ _
  rw [← Spec.map_comp]
  apply congrArg (Spec.map (R := CommRingCat.of Qbar) (S := CommRingCat.of ℂ))
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => ((existsExtension e).choose_spec x).symm

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Restriction from ℚ̄
along the specified embedding into ℂₚ. -/
@[expose] def restrictPadic (e : Embeddings p) (g : Y ⟶ Base(N)) (k n : ℕ) :
    FinEtQbar p g k n →+ FinEtCp p g k n :=
  ((finiteEtaleMap (fibreMap g (padicSpec p N) (qbarSpec N)
    (Spec.map (CommRingCat.ofHom e.padic.toRingHom))) n).app (coeff p k)).hom

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Restriction from ℚ̄
along the specified embedding into ℂ. -/
@[expose] def restrictComplex (e : Embeddings p) (g : Y ⟶ Base(N)) (k n : ℕ) :
    FinEtQbar p g k n →+ FinEtC p g k n :=
  ((finiteEtaleMap (fibreMap g (complexSpec N) (qbarSpec N)
    (Spec.map (CommRingCat.ofHom e.complex.toRingHom))) n).app (coeff p k)).hom

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Change of closed field for
finite coefficients. We extend the two embeddings to one isomorphism over ℚ̄, fixed
independently of the scheme and coefficients. This construction works even without
properness. The restriction equation below identifies it with the proper base change
comparison whenever the restriction from ℚ̄ to ℂₚ is bijective. -/
def changeClosed (e : Embeddings p) (_hp : IsProper g) (k n : ℕ) :
    FinEtCp p g k n ≃+ FinEtC p g k n :=
  finiteEtaleEquiv (fibreIso g (complexSpec N) (padicSpec p N) e.specIso) n (coeff p k)

theorem changeClosed_apply (e : Embeddings p) (hp : IsProper g) (k n : ℕ)
    (x : FinEtCp p g k n) :
    changeClosed e hp k n x =
      (finiteEtaleMap (fibreMap g (complexSpec N) (padicSpec p N) e.specIso.hom) n).app
        (coeff p k) x := by rfl

/-- The comparison carries the actual restriction of each class over ℚ̄ to its
restriction along the other chosen embedding. -/
theorem changeClosed_restrict (e : Embeddings p) (hp : IsProper g) (k n : ℕ)
    (x : FinEtQbar p g k n) :
    changeClosed e hp k n (restrictPadic e g k n x) = restrictComplex e g k n x :=
  finiteEtaleMap_comp _ _ _ (fibreMap_comp g (complexSpec N) (padicSpec p N) e.specIso.hom
    (qbarSpec N) _ _ e.specIso_commutes) n (coeff p k) x

/-- Surjectivity on the p-adic side suffices to make the restriction equation
determine the comparison independently of the chosen extension. -/
theorem changeClosed_unique (e : Embeddings p) (hp : IsProper g) (k n : ℕ)
    (hs : Function.Surjective (restrictPadic e g k n))
    (a : FinEtCp p g k n ≃+ FinEtC p g k n)
    (ha : ∀ x, a (restrictPadic e g k n x) = restrictComplex e g k n x) :
    changeClosed e hp k n = a := by
  apply AddEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact (changeClosed_restrict e hp k n y).trans (ha y).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback along any morphism over
the base commutes with change of field. -/
theorem changeClosed_pullback (e : Embeddings p) {X Z : Over Base(N)}
    (hX : IsProper X.hom) (hZ : IsProper Z.hom) (f : X ⟶ Z) (k n : ℕ)
    (x : FinEtCp p Z.hom k n) :
    changeClosed e hX k n
        ((finiteEtaleMap ((Over.pullback (padicSpec p N)).map f).left n).app (coeff p k) x) =
      (finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k)
        (changeClosed e hZ k n x) :=
  (finiteEtaleMap_comp _ _ _ (fibreMap_natural (complexSpec N) (padicSpec p N)
    e.specIso.hom f) n (coeff p k) x).trans
      (finiteEtaleMap_comp (fibreMap Z.hom (complexSpec N) (padicSpec p N) e.specIso.hom)
        ((Over.pullback (complexSpec N)).map f).left _ rfl n (coeff p k) x).symm

/-- Naturality for any homomorphism between two coefficient levels. -/
theorem changeClosed_coeff (e : Embeddings p) (hp : IsProper g) {k l : ℕ} (n : ℕ)
    (r : coeff p k ⟶ coeff p l) (x : FinEtCp p g k n) :
    changeClosed e hp l n ((finiteEtaleFunctor (pullback g (padicSpec p N)) n).map r x) =
      (finiteEtaleFunctor (pullback g (complexSpec N)) n).map r (changeClosed e hp k n x) := by
  let f := fibreMap g (complexSpec N) (padicSpec p N) e.specIso.hom
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((finiteEtaleMap f n).naturality r)) x

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Change of field commutes
with reduction of the coefficients from ℤ/pᵏ⁺¹ to ℤ/pᵏ. -/
theorem changeClosed_reduce (e : Embeddings p) (hp : IsProper g) (k n : ℕ)
    (x : FinEtCp p g (k + 1) n) :
    changeClosed e hp k n
        ((finiteEtaleFunctor (pullback g (padicSpec p N)) n).map (reduce p k) x) =
      (finiteEtaleFunctor (pullback g (complexSpec N)) n).map (reduce p k)
        (changeClosed e hp (k + 1) n x) :=
  changeClosed_coeff e hp n (reduce p k) x

end Comparison

section ProperBaseChange

variable {N : ℕ+} {Y : Scheme.{0}} {g : Y ⟶ Base(N)} {p : Nat.Primes}

/-- The instance of Stacks Tag 0DDG used in the field transfer, at the universe
of `etaleCohomology_spec`. Only extensions of ℚ̄ are needed. -/
@[expose] def ProperRestriction : Prop :=
  ∀ (K : Type) [Field K] [Algebra Qbar K] [IsSepClosed K] {U : Scheme.{0}}
    (f : U ⟶ Spec (CommRingCat.of Qbar)) [IsProper f]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1}),
    Stacks.Torsion.torsionSheafProperty U.smallEtaleTopology F → ∀ n : ℕ,
      Function.Bijective
        (etaleCohomologyRestrictionMap.{0,0,2} (scalarExtensionFst Qbar K f) F n)

private theorem bijective_constant {U V : Scheme.{0}} (f : U ⟶ V)
    (n : ℕ) (A : AddCommGrpCat.{1})
    (h : Function.Bijective (etaleCohomologyRestrictionMap.{0,0,2} f
      ((constantSheaf V.smallEtaleTopology _).obj A) n)) :
    Function.Bijective ((finiteEtaleMap f n).app A).hom := by
  let T := Sheaf.functorH.{2,1} U.smallEtaleTopology n
  let c := (etaleAbelianInverseImageConstantIso.{0,0} f).app A
  exact (ConcreteCategory.bijective_of_isIso (T.map c.hom)).comp h

private theorem bijective_fibreMap (bc : ProperRestriction) (hp : IsProper g)
    {K : Type} [Field K] [IsSepClosed K] (s : Spec (CommRingCat.of K) ⟶ Base(N))
    (a : Qbar →+* K) (p : Nat.Primes) (k n : ℕ) :
    Function.Bijective ((finiteEtaleMap (fibreMap g s (qbarSpec N)
      (Spec.map (CommRingCat.ofHom a))) n).app (coeff p k)).hom := by
  let := a.toAlgebra
  let f := pullback.snd g (qbarSpec N)
  have : IsProper f := inferInstance
  let u := Spec.map (CommRingCat.ofHom a)
  let sq := fibreMap_isPullback g s (qbarSpec N) u
  let j := scalarExtensionFst Qbar K f
  have hj := bijective_constant j n (coeff p k) (bc K f _ (coeff_torsion p k _) n)
  have h := (finiteEtaleEquiv sq.isoPullback n (coeff p k)).bijective.comp hj
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h
  exact finiteEtaleMap_comp j sq.isoPullback.hom _ sq.isoPullback_hom_fst.symm n (coeff p k) x

/-- The p-adic leg obtained by proper base change on the ℚ̄-fibre. -/
theorem restrictPadic_bijective (bc : ProperRestriction) (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : Function.Bijective (restrictPadic e g k n) :=
  bijective_fibreMap bc hp (padicSpec p N) e.padic.toRingHom p k n

/-- The complex leg obtained by proper base change on the same ℚ̄-fibre. -/
theorem restrictComplex_bijective (bc : ProperRestriction) (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : Function.Bijective (restrictComplex e g k n) :=
  bijective_fibreMap bc hp (complexSpec N) e.complex.toRingHom p k n

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Given proper base change
for separably closed extensions of ℚ̄, the comparison is exactly inverse restriction
on the p-adic side followed by restriction on the complex side. -/
theorem changeClosed_eq_of_properRestriction (bc : ProperRestriction) (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) :
    changeClosed e hp k n =
      (AddEquiv.ofBijective _ (restrictPadic_bijective bc e hp k n)).symm.trans
        (AddEquiv.ofBijective _ (restrictComplex_bijective bc e hp k n)) := by
  let P := AddEquiv.ofBijective _ (restrictPadic_bijective bc e hp k n)
  refine changeClosed_unique e hp k n P.surjective _ fun x => ?_
  exact congrArg (restrictComplex e g k n) (P.symm_apply_apply x)

end ProperBaseChange

end Masullo.Complete.BettiLattices.EtaleComparison
