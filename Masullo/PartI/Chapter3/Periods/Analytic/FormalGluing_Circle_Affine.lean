module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_BigSmall
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Rigidity
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportGeneric
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.InverseImageSectionsLimit

/-!
# Torsion étale cochains of rings and étale cohomology of affine schemes

Paper: Complete Theorem I.3.5.3.2, p. 103. The complex `ArcSupport.etale m` on rings computes the
étale cohomology of affine schemes with coefficients in `ℤ/m`, with the degree raised by one,
naturally in the ring. The comparison without the shift fails in degree zero for every nonzero
ring. Gabber's theorem on henselian pairs gives a quasi-isomorphism of these complexes.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent IntegralEtale EtaleComparison
universe w'

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable (m : ℕ)

local notation "Zm" => (AddCommGrpCat.of (ULift (ZMod m)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cohomology of affine schemes with
coefficients in `ℤ/m`, as a functor on rings. -/
@[expose] public def affineEtale (n : ℕ) : CommRingCat.{0} ⥤ AddCommGrpCat.{2} where
  obj R := (etaleFunctor (Spec R) n).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))
  map f := (finiteEtaleMap (Spec.map f) n).app (AddCommGrpCat.of (ULift.{1} (ZMod m)))
  map_id R := by
    ext x
    rw [Spec.map_id]
    exact finiteEtaleMap_id n _ x
  map_comp f g := by
    ext x
    exact (finiteEtaleMap_comp _ _ _ (Spec.map_comp f g) n _ x).symm

variable [NeZero m]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion étale cochains of a ring have no
cohomology in degree zero. -/
public theorem etale_zero (R : CommRingCat.{0}) :
    IsZero (((ArcSupport.etale.{0} m).obj R).homology 0) :=
  bigTorsion_zero m Generic.integers (Spec R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion étale cochains of a ring in degree
`n + 1`, for extension groups in any universe. -/
public def etaleEquiv (R : CommRingCat.{0})
    [HasExt.{w'} (Sheaf (Spec R).smallEtaleTopology AddCommGrpCat.{1})] (n : ℕ) :
    ((ArcSupport.etale.{0} m).obj R).homology (n + 1) ≃+
      Sheaf.H.{w'} ((constantSheaf (Spec R).smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod m)))) n :=
  bigSmallEquiv m Generic.integers (Spec R) n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification commutes with the maps induced
by every ring homomorphism. -/
public theorem etaleEquiv_natural {R S : CommRingCat.{0}} (f : R ⟶ S)
    [HasExt.{w'} (Sheaf (Spec R).smallEtaleTopology AddCommGrpCat.{1})]
    [HasExt.{w'} (Sheaf (Spec S).smallEtaleTopology AddCommGrpCat.{1})] (n : ℕ)
    (x : ((ArcSupport.etale.{0} m).obj R).homology (n + 1)) :
    constantPullback.{w'} (Spec.map f) (AddCommGrpCat.of (ULift.{1} (ZMod m))) n
        (etaleEquiv m R n x) =
      etaleEquiv m S n (homologyMap ((ArcSupport.etale.{0} m).map f) (n + 1) x) :=
  bigSmallEquiv_natural m Generic.integers (Spec.map f) n x

/-- A commuting square of additive maps stays commutative after lifting the source. -/
private theorem lift_square {G G' : AddCommGrpCat.{1}} {H H' : Type 2} [AddCommGroup H]
    [AddCommGroup H'] (a : G ≃+ H) (a' : G' ≃+ H') (g : G ⟶ G') (h : H →+ H')
    (e : ∀ x, h (a x) = a' (g x)) :
    AddCommGrpCat.uliftFunctor.{2, 1}.map g ≫
        (AddEquiv.toAddCommGrpIso (X := .of (ULift.{2} G')) (AddEquiv.ulift.trans a')).hom =
      (AddEquiv.toAddCommGrpIso (X := .of (ULift.{2} G)) (AddEquiv.ulift.trans a)).hom ≫
        AddCommGrpCat.ofHom h :=
  AddCommGrpCat.ext fun x ↦ (e x.down).symm

private def etaleIso (n : ℕ) (R : CommRingCat.{0}) :
    AddCommGrpCat.uliftFunctor.{2, 1}.obj (((ArcSupport.etale.{0} m).obj R).homology (n + 1)) ≅
      AddCommGrpCat.of (Sheaf.H.{2} ((constantSheaf (Spec R).smallEtaleTopology
        AddCommGrpCat.{1}).obj Zm) n) :=
  AddEquiv.toAddCommGrpIso (X := .of (ULift.{2} _)) (AddEquiv.ulift.trans (etaleEquiv.{2} m R n))

private theorem etaleIso_square (n : ℕ) {R S : CommRingCat.{0}} (f : R ⟶ S) :
    AddCommGrpCat.uliftFunctor.{2, 1}.map (homologyMap ((ArcSupport.etale.{0} m).map f) (n + 1)) ≫
        (etaleIso m n S).hom =
      (etaleIso m n R).hom ≫ AddCommGrpCat.ofHom (constantPullback.{2} (Spec.map f) Zm n) :=
  lift_square _ _ _ _ (etaleEquiv_natural.{2} m f n)

omit [NeZero m] in
private theorem affineEtale_map (n : ℕ) {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (affineEtale m n).map f = AddCommGrpCat.ofHom (constantPullback.{2} (Spec.map f) Zm n) :=
  AddCommGrpCat.ext fun x ↦ finiteEtaleMap_apply (Spec.map f) n _ x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the torsion étale cochains in
degree `n + 1` is the étale cohomology of the affine scheme in degree `n`, as functors on rings. -/
public def bigSmallIso (n : ℕ) :
    ArcSupport.etale.{0} m ⋙ homologyFunctor _ _ (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{2, 1} ≅
      affineEtale m n :=
  NatIso.ofComponents (fun R ↦ etaleIso m n R) fun {R _} f ↦
    (etaleIso_square m n f).trans (congrArg ((etaleIso m n R).hom ≫ ·) (affineEtale_map m n f)).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A ring map induces a quasi-isomorphism on torsion
étale cochains exactly when it induces bijections on étale cohomology in all degrees. -/
public theorem etale_quasiIso_iff {R S : CommRingCat.{0}} (f : R ⟶ S)
    [HasExt.{w'} (Sheaf (Spec R).smallEtaleTopology AddCommGrpCat.{1})]
    [HasExt.{w'} (Sheaf (Spec S).smallEtaleTopology AddCommGrpCat.{1})] :
    QuasiIso ((ArcSupport.etale.{0} m).map f) ↔ ∀ n, Function.Bijective
      (constantPullback.{w'} (Spec.map f) (AddCommGrpCat.of (ULift.{1} (ZMod m))) n) := by
  have key (n : ℕ) : IsIso (homologyMap ((ArcSupport.etale.{0} m).map f) (n + 1)) ↔
      Function.Bijective
        (constantPullback.{w'} (Spec.map f) (AddCommGrpCat.of (ULift.{1} (ZMod m))) n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h : constantPullback.{w'} (Spec.map f) (AddCommGrpCat.of (ULift.{1} (ZMod m))) n ∘
        etaleEquiv.{w'} m R n = etaleEquiv.{w'} m S n ∘
          homologyMap ((ArcSupport.etale.{0} m).map f) (n + 1) :=
      funext (etaleEquiv_natural.{w'} m f n)
    rw [← (etaleEquiv.{w'} m S n).bijective.of_comp_iff', ← h,
      (etaleEquiv.{w'} m R n).bijective.of_comp_iff]
  rw [quasiIso_iff]
  constructor
  · intro h n
    exact (key n).mp ((quasiIsoAt_iff_isIso_homologyMap _ _).mp (h (n + 1)))
  · rintro h (_ | n)
    · rw [quasiIsoAt_iff_isIso_homologyMap]
      exact (etale_zero m R).isIso (etale_zero m S) _
    · exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ((key n).mpr (h n))

section Rigidity
variable (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion étale cochains of a `p`-adic
completion and of its reduction modulo `p` are quasi-isomorphic. This is Gabber's theorem,
transported from the small étale sites. -/
public theorem completion_quasiIso (k : ℕ) : QuasiIso ((ArcSupport.etale.{0} (p ^ k)).map
    (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : completion R p)})))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine (etale_quasiIso_iff.{1} (p ^ k) _).mpr fun n ↦ ?_
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : completion R p)})))
  let c := (etaleAbelianInverseImageConstantIso.{0,0} f).app (coefficients ⟨p, Fact.out⟩ k)
  have hc : Function.Bijective (Sheaf.H.map.{1} c.hom n) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨Sheaf.H.map.{1} c.inv n, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [← Sheaf.H.map_comp_apply, c.hom_inv_id, Sheaf.H.map_id_apply]
    · rw [← Sheaf.H.map_comp_apply, c.inv_hom_id, Sheaf.H.map_id_apply]
  exact hc.comp (completion_rigidity R p k n)

end Rigidity

section Unshifted

omit [NeZero m] in
private theorem section_injective (X : Scheme.{0}) [hX : Nonempty X] (G : AddCommGrpCat.{1}) :
    Function.Injective (constantSheafSection X.smallEtaleTopology AddCommGrpCat.{1} G
      (etaleSiteTerminal X)) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  let P := (Functor.const X.Etaleᵒᵖ).obj G
  have := GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal X.smallEtaleTopology
  have hw : Presheaf.IsLocallyInjective X.smallEtaleTopology (toSheafify _ P) :=
    ((GrothendieckTopology.W_iff_isLocallyBijective _ _).mp
      (GrothendieckTopology.W_toSheafify _ P)).1
  have hs := hw.equalizerSieve_mem (X := op (etaleSiteTerminal X)) g 0
    (hg.trans (map_zero _).symm)
  obtain ⟨x⟩ := hX
  obtain ⟨U, a, ha, _⟩ := exists_mem_range_of_mem_smallEtaleTopology _ hs x
  exact ha

omit [NeZero m] in
private theorem zeroth_nontrivial (R : CommRingCat.{0}) [Nontrivial R] (hm : 1 < m) :
    Nontrivial ((etaleFunctor (Spec R) 0).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  have : Fact (1 < m) := ⟨hm⟩
  have : Nonempty (Spec R) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  let J := (Spec R).smallEtaleTopology
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let g : Z ⟶ Zm := (AddCommGrpCat.uliftZMultiplesAddEquiv Zm).symm (ULift.up 1)
  refine ⟨Ext.mk₀.{2} ((constantSheaf J AddCommGrpCat.{1}).map g), 0, fun h ↦ ?_⟩
  have h₁ : (constantSheaf J AddCommGrpCat.{1}).map g = 0 := (Ext.mk₀_eq_zero_iff _).mp h
  have h₂ : g ≫ constantSheafSection J AddCommGrpCat.{1} Zm (etaleSiteTerminal (Spec R)) = 0 := by
    have k := NatTrans.congr_app ((toSheafification J AddCommGrpCat.{1}).naturality
      ((Functor.const _).map g)) (op (etaleSiteTerminal (Spec R)))
    refine k.trans ?_
    have k' := congrArg (fun a ↦ a.hom.app (op (etaleSiteTerminal (Spec R)))) h₁
    exact (congrArg (constantSheafSection J AddCommGrpCat.{1} Z _ ≫ ·) k').trans comp_zero
  have h₃ : g = 0 := by
    refine AddCommGrpCat.ext fun x ↦ ?_
    exact section_injective (Spec R) Zm ((ConcreteCategory.congr_hom h₂ x).trans (map_zero _).symm)
  have h₄ : (ULift.up 1 : ULift.{1} (ZMod m)) = 0 := by
    have := (AddCommGrpCat.uliftZMultiplesAddEquiv Zm).apply_symm_apply (ULift.up 1)
    exact this.symm.trans ((congrArg _ h₃).trans (map_zero _))
  exact one_ne_zero (congrArg ULift.down h₄)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The degrees cannot be matched without the shift.
For every nonzero ring and every `m > 1` the torsion étale cochains in degree zero are not
isomorphic to the étale cohomology in degree zero. -/
public theorem unshifted_false (hm : 1 < m) (R : CommRingCat.{0}) [Nontrivial R] :
    ¬ Nonempty (AddCommGrpCat.uliftFunctor.{2, 1}.obj
        (((ArcSupport.etale.{0} m).obj R).homology 0) ≅
      (etaleFunctor (Spec R) 0).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  rintro ⟨e⟩
  have := zeroth_nontrivial m R hm
  have hz := (AddCommGrpCat.uliftFunctor.{2, 1}.map_isZero (etale_zero m R)).of_iso e.symm
  have := AddCommGrpCat.subsingleton_of_isZero hz
  exact not_subsingleton _ this

end Unshifted

end Masullo.Complete.BettiLattices.FormalGluing
