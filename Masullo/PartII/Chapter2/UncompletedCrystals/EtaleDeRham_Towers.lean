module

public import Masullo.GeneralBases.Sec6_SlotTower
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
import StacksFrontier.RingTheory.Smooth.Lifting
public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals
public import Masullo.PartII.Chapter2.Globalisation.CrystallineDiagram
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient

/-! The projection from the de Rham tower to the closed fibre is a quasi-isomorphism. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory CategoryTheory.Limits Opposite Crystalline
open scoped TensorProduct Pointwise
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

section Lifts
variable {X U V : Cris S}

private theorem from_closed (hX : Function.Bijective X.augmentation)
    (s : S.R →ₐ[A] V.B) (hs : V.augmentation.comp s = AlgHom.id _ _) :
    ∃ f : X ⟶ V, f.hom = s.comp X.augmentation := by
  have h : X.B.ideal = ⊥ :=
    X.ker_eq.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp hX.1)
  refine ⟨⟨s.comp X.augmentation, ?_, by rw [← AlgHom.comp_assoc, hs]; rfl⟩, rfl⟩
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim

private theorem continue_lift [Algebra.Smooth A S.R] (hX : Function.Bijective X.augmentation)
    (p : U ⟶ V) (hp : Function.Surjective p.hom) (s : X ⟶ V) :
    ∃ t : X ⟶ U, t ≫ p = s := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  let a := AlgEquiv.ofBijective X.augmentation hX
  have hnil : Ideal.IsLocallyNilpotent (RingHom.ker p.hom.toRingHom) := by
    intro x hx
    have hu : x ∈ U.B.ideal := by
      rw [← U.ker_eq, RingHom.mem_ker]
      exact (AlgHom.congr_fun p.over x).symm.trans
        ((congrArg V.augmentation (RingHom.mem_ker.mp hx)).trans (map_zero _))
    obtain ⟨m, n, hb⟩ := U.bounded
    exact ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot
      U.B.dividedPowers m.pos n.pos hb x hu⟩
  obtain ⟨f, hf⟩ := main_theorem07K4 A S.R U.B _ hnil
    (e.symm.toAlgHom.comp (s.hom.comp a.symm.toAlgHom))
  have he (x : S.R) : p.hom (f x) = s.hom (a.symm x) :=
    (Ideal.quotientKerAlgEquivOfSurjective_mk hp (f x)).symm.trans
      ((congrArg e (AlgHom.congr_fun hf x)).trans (e.apply_symm_apply _))
  have h : U.augmentation.comp f = AlgHom.id _ _ := by
    refine AlgHom.ext fun x ↦ (AlgHom.congr_fun p.over (f x)).symm.trans ?_
    exact (congrArg V.augmentation (he x)).trans
      ((AlgHom.congr_fun s.over _).trans (a.apply_symm_apply _))
  obtain ⟨t, ht⟩ := from_closed hX f h
  refine ⟨t, Cris.Hom.ext (AlgHom.ext fun x ↦ ?_)⟩
  change p.hom (t.hom x) = s.hom x
  rw [ht]
  exact (he _).trans (congrArg s.hom (a.symm_apply_apply _))

omit [Algebra.FiniteType A S.R] in
public theorem into_closed (hX : Function.Bijective X.augmentation) (f g : U ⟶ X) :
    f = g := Cris.Hom.ext (AlgHom.ext fun x ↦ hX.1
      ((AlgHom.congr_fun f.over x).trans (AlgHom.congr_fun g.over x).symm))

private theorem split [Algebra.Smooth A S.R] (hX : Function.Bijective X.augmentation)
    (T : ℕᵒᵖ ⥤ Cris S) (hs : ∀ {i j} (p : i ⟶ j), Function.Surjective (T.map p).hom)
    (q : T ⟶ (Functor.const _).obj X) :
    ∃ s : (Functor.const _).obj X ⟶ T, s ≫ q = 𝟙 _ := by
  obtain ⟨v,hv⟩ := (T.obj (op 0)).exists_lift (AlgHom.id A S.R) Function.surjective_id
  obtain ⟨z,_⟩ := from_closed hX v hv
  let d (i : ℕ) := (homOfLE (Nat.le_succ i)).op
  let g (i : ℕ) (s : X ⟶ T.obj (op i)) := continue_lift hX (T.map (d i)) (hs _) s
  let t : ∀ i : ℕ, X ⟶ T.obj (op i) := Nat.rec z (fun i r => (g i r).choose)
  have ht (i j : ℕ) (p : op i ⟶ op j) : t i ≫ T.map p = t j := by
    have hij := leOfHom p.unop
    change j ≤ i at hij
    induction i, hij using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim p (𝟙 _), T.map_id, Category.comp_id]
    | succ i _ ih =>
      let p' : op i ⟶ op j := (homOfLE (by omega : j ≤ i)).op
      rw [Subsingleton.elim p (d i ≫ p'), T.map_comp, ← Category.assoc]
      exact (congrArg (· ≫ T.map p') (g i (t i)).choose_spec).trans (ih p')
  refine ⟨⟨fun i => t i.unop, ?_⟩, NatTrans.ext (funext fun i => into_closed hX _ _)⟩
  intro i j p
  exact (Category.id_comp _).trans (ht _ _ p).symm

end Lifts

private theorem qiso_of_model [Algebra.Smooth A S.R] {X : Cris S}
    (hX : Function.Bijective X.augmentation) (T : ℕᵒᵖ ⥤ Cris S)
    (hs : ∀ {i j} (p : i ⟶ j), Function.Surjective (T.map p).hom)
    {ι : Type} [Fintype ι] (R : Framing T ι)
    (q : T ⟶ (Functor.const _).obj X) {F : Crystal S} (M : Model F) :
    QuasiIso (lim.map (Functor.whiskerRight q M.D)) := by
  obtain ⟨s,h⟩ := split hX T hs q
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj M.D ⋙ lim
  have h₁ : L.map s ≫ L.map q = 𝟙 _ := by rw [← L.map_comp,h,L.map_id]
  have h₂ : Nonempty (Homotopy (L.map q ≫ L.map s) (𝟙 _)) := by
    rw [← L.map_comp, ← L.map_id]
    exact R.homotopic M (q ≫ s) (𝟙 _)
  exact (HomotopyEquiv.mk (L.map s) (L.map q) (Homotopy.ofEq h₁) h₂.some).quasiIso_inv

private theorem vertical [Algebra.Smooth A S.R] {X : Cris S}
    (hX : Function.Bijective X.augmentation) (T : ℕᵒᵖ ⥤ Cris S)
    (hs : ∀ {i j} (p : i ⟶ j), Function.Surjective (T.map p).hom)
    {ι : Type} [Fintype ι] (R : Framing T ι)
    (q : T ⟶ (Functor.const _).obj X) (F : Crystal S)
    (G : Cris S ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
    (e : ∀ X, G.obj X ≅ F.deRhamComplex X)
    (he : ∀ {X Y : Cris S} (f : X ⟶ Y) (k : ℕ) (m : F.value X) (b : Fin k → X.B),
      ((e X).inv ≫ G.map f ≫ (e Y).hom).f k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
        (show F.value Y from F.obj.map f.op.op m) ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f.hom (b i)))) :
    QuasiIso (lim.map (Functor.whiskerRight q G)) := by
  let W := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  let H := W.mapHomologicalComplex (.up ℕ)
  let r (X : Cris S) (k : ℕ) :
      (F.value X ⊗[X.B] X.forms k) ≃+ (G.obj X).X k :=
    ((HomologicalComplex.eval _ _ k).mapIso (e X).symm).toLinearEquiv.toAddEquiv
  have de (X : Cris S) (k : ℕ) (x : F.value X ⊗[X.B] X.forms k) :
      ((G ⋙ H).obj X).d k (k+1) (r X k x) = r X (k+1) (diff F X k x) := by
    have hd : (F.deRhamComplex X).d k (k+1) = X.covariantDifferential (F.connection X) k :=
      CochainComplex.of_d _ _ k
    have h := (e X).inv.comm k (k+1)
    rw [hd] at h
    exact ConcreteCategory.congr_hom h x
  have me {X Y : Cris S} (f : X ⟶ Y) (k : ℕ) (m : F.value X) (b : Fin k → X.B) :
      ((G ⋙ H).map f).f k (r X k (word F X m b)) =
        r Y k (word F Y (res F f m) (f.hom ∘ b)) := by
    have ht := congrArg ((e Y).inv.f k) (he f k m b)
    have eq : (e X).inv ≫ G.map f ≫ (e Y).hom ≫ (e Y).inv = (e X).inv ≫ G.map f := by
      rw [Iso.hom_inv_id, Category.comp_id]
    have hh := congrArg (fun z : F.deRhamComplex X ⟶ G.obj Y => z.f k (word F X m b)) eq
    exact hh.symm.trans ht
  let M : Model F := ⟨G ⋙ H, r, de, me⟩
  have h := qiso_of_model hX T hs R q M
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ W).mp
  let j := preservesLimitNatIso (J := ℕᵒᵖ) (H)
  exact (quasiIso_iff_of_arrow_mk_iso (H.map (lim.map (Functor.whiskerRight q G))) (lim.map (Functor.whiskerRight q M.D))
    (Arrow.isoMk (j.app (T ⋙ G)) (j.app ((Functor.const _).obj X ⋙ G)) (j.hom.naturality (Functor.whiskerRight q G)).symm)).mpr h

end Masullo.Slot

end
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialTower
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open ADIV.AllOrders ADIV.ChartDescent ADIV.CompletionBridge
open scoped TensorProduct Pointwise
universe u

variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalized G) (k : Choice) (C : Chart f)

local notation "S₀" => A ⧸ G.I
local notation "I" => ℕ+ᵒᵈ × SimplexCategory

@[expose] public def base : CrisBase (botDPRing S₀) :=
  letI := (chartScalars f C.U).toAlgebra
  trivialCrisBase (CommAlgCat.of S₀ C.U.left.unop)

open ADIV.AdicComparison
public theorem pdEnvelopeHom_ext {B : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {b : B →+* P} {J : Ideal P} {hJ : B.ideal.map b ≤ J} (D : DividedPowerEnvelope B b J hJ)
    {T : DividedPowerRing.{u}} {s t : D.object →+* T}
    (hs : D.object.dividedPowers.IsDPMorphism T.dividedPowers s)
    (ht : D.object.dividedPowers.IsDPMorphism T.dividedPowers t)
    (h : s.comp D.algebraMap.toRingHom = t.comp D.algebraMap.toRingHom) : s = t := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D T (.mk' hs) (.mk' ht) ?_ h)
  have h' : s.comp D.structureMap.toRingHom = t.comp D.structureMap.toRingHom := by
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact RingHom.congr_fun h' x

private theorem pdAugmentation_of_quotient {B : DividedPowerRing.{u}}
    {P R : Type u} [CommRing P] [CommRing R]
    {b : B →+* P} (ε : P →+* R) (hsurj : Function.Surjective ε)
    (hJ : B.ideal.map b ≤ RingHom.ker ε) (D : DividedPowerEnvelope B b (RingHom.ker ε) hJ)
    (K : Ideal D.object) (hK : K ≤ D.object.ideal) :
    ∃ s : (D.object ⧸ K) →+* R,
      RingHom.ker s = D.object.ideal.map (Ideal.Quotient.mk K) ∧
      (s.comp (Ideal.Quotient.mk K)).comp D.algebraMap.toRingHom = ε := by
  obtain ⟨_, p, hp, _, _, hk, _⟩ := dividedPowerEnvelope_factorization B b (RingHom.ker ε) hJ D
  let e := ε.quotientKerEquivOfSurjective hsurj
  let q := Ideal.Quotient.mk K
  let v := e.toRingHom.comp p
  have hv : RingHom.ker v = D.object.ideal := (RingHom.ker_comp_of_injective p e.injective).trans hk
  have hvε : v.comp D.algebraMap.toRingHom = ε := by
    rw [RingHom.comp_assoc, hp]
    exact RingHom.ext (RingHom.quotientKerEquivOfSurjective_apply_mk hsurj)
  let s := Ideal.Quotient.lift K v (fun _ hx => RingHom.mem_ker.mp (hv.symm ▸ hK hx))
  have hs : s.comp q = v := Ideal.Quotient.lift_comp_mk _ _ _
  have hker : RingHom.ker s = D.object.ideal.map q := by
    rw [← hv, ← hs, ← RingHom.comap_ker, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  exact ⟨s, hker, by rw [hs,hvε]⟩

private theorem pdQuotient_preserves {D : DividedPowerRing.{u}} {J : Ideal D}
    (hJ : D.dividedPowers.IsSubDPIdeal J) :
    D.dividedPowers.IsDPMorphism (Cris.pdQuotient D (.mk' hJ)).dividedPowers (Ideal.Quotient.mk J) :=
  DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr hJ.isSubideal).symm ▸ hJ)

private theorem pdDescend {D T : DividedPowerRing.{u}} {J : Ideal D}
    (hJ : D.dividedPowers.IsSubDPIdeal J) (f : D →+* T)
    (hf : D.dividedPowers.IsDPMorphism T.dividedPowers f) (h : J ≤ RingHom.ker f) :
    ∃ s : Cris.pdQuotient D (.mk' hJ) →+* T,
      s.comp (Ideal.Quotient.mk J) = f ∧
      (Cris.pdQuotient D (.mk' hJ)).dividedPowers.IsDPMorphism T.dividedPowers s := by
  let s := Ideal.Quotient.lift J f (fun _ hx => RingHom.mem_ker.mp (h hx))
  have hs : s.comp (Ideal.Quotient.mk J) = f := Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨s, hs, DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ rfl (pdQuotient_preserves hJ) ?_⟩
  exact hs.symm ▸ hf

public theorem compatible_of_pdMap {B D : DividedPowerRing.{u}} (f : B →+* D)
    (hf : B.dividedPowers.IsDPMorphism D.dividedPowers f) : B.IsCompatible D f := by
  have h : D.ideal + B.ideal.map f = D.ideal :=
    Ideal.add_eq_sup.trans (sup_eq_left.mpr hf.ideal_comp)
  show ∃ δ : DividedPowers (D.ideal + B.ideal.map f), _
  rw [h]
  exact ⟨D.dividedPowers, hf, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

@[expose] public def cut (D : DividedPowerRing.{u}) (n : ℕ) : DividedPowerRing.{u} :=
  Cris.pdQuotient D (.mk' (truncationIdeal_isSubDPIdeal D
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat))

public theorem cut_dp (D : DividedPowerRing.{u}) (n : ℕ) :
    D.dividedPowers.IsDPMorphism (cut D n).dividedPowers
      (Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))) := by
  have h := truncationIdeal_isSubDPIdeal D ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat
  exact DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

public theorem bound (D : DividedPowerRing.{u}) (n : ℕ) :
    (pdSystem (cut D n).dividedPowers).level (n+1) = ⊥ := by
  let q := Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))
  let δ : DividedPowers (D.ideal.map q) := (cut D n).dividedPowers
  have h : D.dividedPowers.IsDPMorphism δ q := cut_dp D n
  change ((n+1).factorial : D ⧸ (pdSystem D.dividedPowers).level (n+1)) • δ.pdFiltration (n+1) = ⊥
  rw [← h.map_pdFiltration_eq rfl, ← map_natCast q, ← Ideal.map_pointwise_smul]
  exact Ideal.map_quotient_self _

variable (a : SimplexCategory)
@[expose] public def eps : MvPolynomial (C.Variables a.len) S₀ →+* C.U.left.unop :=
  MvPolynomial.eval₂Hom (chartScalars f C.U) (fun v => v.2.val)

public theorem eps_surj : Function.Surjective (eps C a) := by
  intro y
  obtain ⟨p,hp⟩ := C.generates y
  refine ⟨MvPolynomial.rename (fun v : C.V => ((0 : Fin (a.len+1)),v)) p, ?_⟩
  unfold eps
  erw [MvPolynomial.eval₂Hom_rename]
  exact hp

@[expose] public def D := diagonalPD (etaleKernel f (C, a))
@[expose] public def Q (n : ℕ) := cut (D C a).object n
@[expose] public def project (n : ℕ) : (D C a).object →+* Q C a n :=
  Ideal.Quotient.mk ((pdSystem (D C a).object.dividedPowers).level (n+1))
@[expose] public def pol (n : ℕ) : MvPolynomial (C.Variables a.len) S₀ →+* Q C a n :=
  (project C a n).comp (D C a).algebraMap.toRingHom
@[expose] public def sc (n : ℕ) : S₀ →+* Q C a n := (pol C a n).comp MvPolynomial.C
public theorem aug (n : ℕ) :
    ∃ s : Q C a n →+* C.U.left.unop,
      RingHom.ker s = (Q C a n).ideal ∧ s.comp (pol C a n) = eps C a :=
  pdAugmentation_of_quotient _ (eps_surj C a) _ (D C a) _
    (truncationIdeal_isSubDPIdeal (D C a).object
      ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat).isSubideal

@[expose] public def obj (n : ℕ) : Cris (base C) := by
  letI : Algebra (botDPRing S₀) (Q C a n) := (sc C a n).toAlgebra
  let s := (aug C a n).choose
  have hs := (aug C a n).choose_spec.2
  refine { B := Q C a n
           compatible := compatible_of_pdMap _ (isDPMorphism_botDPRing _ _)
           augmentation := { s with commutes' := fun z =>
              (RingHom.congr_fun hs (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ z) }
           surjective := ?_
           ker_eq := (aug C a n).choose_spec.1
           bounded := ⟨⟨(n+1).factorial, Nat.factorial_pos _⟩, n.succPNat, bound _ _⟩ }
  intro y
  obtain ⟨z,rfl⟩ := eps_surj C a y
  exact ⟨pol C a n z, RingHom.congr_fun hs z⟩

@[expose] public def var (n : ℕ) (i : C.Variables a.len) : (obj C a n).B := pol C a n (MvPolynomial.X i)

public theorem var_aug (n : ℕ) (i : C.Variables a.len) :
    (obj C a n).augmentation (var C a n i) = i.2.val :=
  (RingHom.congr_fun (aug C a n).choose_spec.2 _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

public theorem bound_obj (n : ℕ) : Slot.Bound (obj C a n) n := bound _ _

public theorem special : Function.Bijective (obj C a 0).augmentation := by
  let T := obj C a 0
  have h : ((1 : ℕ).factorial : T.B) • T.B.dividedPowers.pdFiltration 1 = ⊥ := bound_obj C a 0
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at h
  exact ⟨(RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mpr
    (T.ker_eq.trans h), T.surjective⟩

public theorem ext_q {n : ℕ} {Z : DividedPowerRing.{u}} {p q : (obj C a n).B →+* Z}
    (hp : (obj C a n).B.dividedPowers.IsDPMorphism Z.dividedPowers p)
    (hq : (obj C a n).B.dividedPowers.IsDPMorphism Z.dividedPowers q)
    (hc : ∀ x, p (sc C a n x) = q (sc C a n x))
    (hx : ∀ i, p (var C a n i) = q (var C a n i)) : p = q := by
  have hd : (D C a).object.dividedPowers.IsDPMorphism (obj C a n).B.dividedPowers
      (project C a n) := cut_dp _ _
  apply Ideal.Quotient.ringHom_ext
  apply pdEnvelopeHom_ext (D C a) (T := Z) (hp.comp _ hd) (hq.comp _ hd)
  exact MvPolynomial.ringHom_ext hc hx

public theorem ext_obj {n : ℕ} {Z : Cris (base C)} (p q : obj C a n ⟶ Z)
    (hx : ∀ i, p.hom (var C a n i) = q.hom (var C a n i)) : p = q :=
  Cris.Hom.ext (AlgHom.toRingHom_injective (ext_q C a (Z := Z.B) p.pd q.pd
    (fun x => (p.hom.commutes x).trans (q.hom.commutes x).symm) hx))

public theorem lifts (n : ℕ) (Z : Cris (base C)) (hb : Slot.Bound Z n)
    (x : C.Variables a.len → Z.B) (hx : ∀ i, Z.augmentation (x i) = i.2.val) :
    ∃ u : obj C a n ⟶ Z, ∀ i, u.hom (var C a n i) = x i := by
  let w : S₀ →+* Z.B := algebraMap (botDPRing S₀) Z.B
  let b := MvPolynomial.eval₂Hom w x
  have he : Z.augmentation.toRingHom.comp b = eps C a := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (Z.augmentation.commutes z).trans (MvPolynomial.eval₂Hom_C (chartScalars f C.U) (fun i : C.Variables a.len => i.2.val) z).symm
    · intro i
      simp only [b, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (hx i).trans (MvPolynomial.eval₂Hom_X' (chartScalars f C.U) (fun i : C.Variables a.len => i.2.val) i).symm
  have hK : (RingHom.ker (eps C a)).map b ≤ Z.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← Z.ker_eq]
    intro y hy
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he y).trans (RingHom.mem_ker.mp hy))
  obtain ⟨v,hv,hpd⟩ := envelopeHom_exists (D C a) Z.B b hK (isDPMorphism_botDPRing Z.B _)
  have hl : (pdSystem (D C a).object.dividedPowers).level (n+1) ≤ RingHom.ker v := by
    intro y hy
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (by
      rw [show (⊥ : Ideal Z.B) = (pdSystem Z.B.dividedPowers).level (n+1) from hb.symm]
      exact pd_le hpd (n+1) hy))
  obtain ⟨r,hr,hrd⟩ := pdDescend (D := (D C a).object) (T := Z.B)
    (truncationIdeal_isSubDPIdeal _ ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat) v hpd hl
  have hp : r.comp (pol C a n) = b := by
    exact (congrArg (fun p : (D C a).object →+* Z.B =>
      p.comp (D C a).algebraMap.toRingHom) hr).trans hv
  have hc (z) : r (sc C a n z) = algebraMap (botDPRing S₀) Z.B z :=
    (RingHom.congr_fun hp (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C w x z)
  have ht (i) : r (var C a n i) = x i :=
    (RingHom.congr_fun hp (MvPolynomial.X i)).trans (MvPolynomial.eval₂Hom_X' w x i)
  let g : (obj C a n).B →ₐ[botDPRing S₀] Z.B := { r with commutes' := hc }
  refine ⟨⟨g, hrd, ?_⟩, ht⟩
  have dp (T : Cris (base C)) : T.B.dividedPowers.IsDPMorphism
      (botDPRing C.U.left.unop).dividedPowers T.augmentation.toRingHom :=
    (dpMorphismToBot _ _ (fun y hy => RingHom.mem_ker.mp (T.ker_eq.symm ▸ hy))).isDPMorphism
  refine AlgHom.toRingHom_injective (ext_q C a (Z := botDPRing C.U.left.unop)
    ((dp Z).comp _ hrd) (dp (obj C a n)) ?_ ?_)
  · exact fun z => ((Z.augmentation.comp g).commutes z).trans
      ((obj C a n).augmentation.commutes z).symm
  · exact fun i => (congrArg Z.augmentation (ht i)).trans ((hx i).trans (var_aug C a n i).symm)

variable {a} {b : SimplexCategory} {n m : ℕ}

public theorem subst_exists (g : a ⟶ b) (h : m ≤ n) :
    ∃ u : obj C a n ⟶ obj C b m, ∀ i,
      u.hom (var C a n i) = var C b m (g.toOrderHom i.1, i.2) :=
  lifts C a n _ (le_bot_iff.mp (((pdSystem (obj C b m).B.dividedPowers).anti (Nat.succ_le_succ h)).trans_eq (bound_obj C b m)))
    (fun i => var C b m (g.toOrderHom i.1, i.2)) (fun i => var_aug C b m (g.toOrderHom i.1, i.2))

@[expose] public def sub (g : a ⟶ b) (h : m ≤ n) : obj C a n ⟶ obj C b m := (subst_exists C g h).choose

public theorem sub_var (g : a ⟶ b) (h : m ≤ n) (i) :
    (sub C g h).hom (var C a n i) = var C b m (g.toOrderHom i.1, i.2) :=
  (subst_exists C g h).choose_spec i

@[expose] public def nerve : SimplexCategory × ℕᵒᵖ ⥤ Cris (base C) where
  obj i := obj C i.1 i.2.unop
  map g := sub C g.1 (leOfHom g.2.unop)
  map_id i := ext_obj C i.1 _ _ (fun j => sub_var C _ _ _)
  map_comp {i j l} g h := by
    apply ext_obj C i.1
    intro v
    exact (sub_var C _ _ v).trans
      ((congrArg (sub C h.1 (leOfHom h.2.unop)).hom
        (sub_var C g.1 (leOfHom g.2.unop) v)).trans (sub_var C _ _ _)).symm

variable (a)

@[expose] public def tower : ℕᵒᵖ ⥤ Cris (base C) := Prod.sectR a _ ⋙ nerve C

private theorem surj {i j : ℕᵒᵖ} (p : i ⟶ j) : Function.Surjective ((tower C a).map p).hom := by
  let g := (tower C a).map p
  have hd (k : ℕ) : (D C a).object.dividedPowers.IsDPMorphism (obj C a k).B.dividedPowers
      (project C a k) := cut_dp _ _
  have h : g.hom.toRingHom.comp (project C a i.unop) = project C a j.unop := by
    apply pdEnvelopeHom_ext (D C a) (T := (obj C a j.unop).B) (g.pd.comp _ (hd _)) (hd _)
    exact MvPolynomial.ringHom_ext (fun z => g.hom.commutes z)
      (fun v => sub_var C (𝟙 a) (leOfHom p.unop) v)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective
    (show (D C a).object ⧸ (pdSystem (D C a).object.dividedPowers).level (j.unop+1) from y)
  exact ⟨project C a i.unop x, RingHom.congr_fun h x⟩

private theorem framed : ∃ d : ℕ, Nonempty (Slot.Framing (tower C a) (Fin d)) := by
  let : Fintype (C.Variables a.len) := inferInstanceAs (Fintype (Fin (a.len+1) × C.V))
  let e := (Fintype.equivFin (C.Variables a.len)).symm
  refine ⟨Fintype.card (C.Variables a.len), ⟨⟨fun n => bound_obj C a n.unop, fun n i => var C a n.unop (e i),
    fun {n m} p i => sub_var C (𝟙 a) (leOfHom p.unop) _, ?_⟩⟩⟩
  intro n Z h v hv
  obtain ⟨g,hg⟩ := lifts C a n.unop Z h (v ∘ e.symm) (fun i =>
    (hv (e.symm i)).trans ((var_aug C a _ _).trans (congrArg (fun i : C.Variables a.len => i.2.val)
      (e.apply_symm_apply i))))
  have H (i) : g.hom (var C a n.unop (e i)) = v i :=
    (hg (e i)).trans (congrArg v (e.symm_apply_apply i))
  refine ⟨g,H, fun t ht => ext_obj C a t g (fun i => ?_)⟩
  obtain ⟨z,rfl⟩ := e.surjective i
  exact (ht z).trans (H z).symm

@[expose] public def closed := obj C (.mk 0) 0

@[expose] public def augmap : tower C a ⟶ (Functor.const _).obj (closed C) where
  app _ := sub C (SimplexCategory.const a (.mk 0) 0) (Nat.zero_le _)
  naturality _ _ _ := Slot.into_closed (special C (.mk 0)) _ _

variable [Algebra.FiniteType (botDPRing (A ⧸ G.I)) (base C).R]
  [Algebra.Smooth (botDPRing (A ⧸ G.I)) (base C).R]

public theorem local_quasiIso (F : Crystal (base C))
    (M : Cris (base C) ⥤ CochainComplex (ModuleCat.{u} S₀) ℕ)
    (e : ∀ X, M.obj X ≅ F.deRhamComplex X)
    (he : ∀ {X Y : Cris (base C)} (f : X ⟶ Y) (k : ℕ) (m : F.value X) (b : Fin k → X.B),
      ((e X).inv ≫ M.map f ≫ (e Y).hom).f k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
        (show F.value Y from F.obj.map f.op.op m) ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f.hom (b i)))) :
    QuasiIso (Limits.lim.map (Functor.whiskerRight (augmap C a) M)) := by
  obtain ⟨d, ⟨R⟩⟩ := framed C a
  exact Slot.vertical (special C _) (tower C a) (surj C a) R (augmap C a) F M e he

end Masullo.PartII.Chapter2.FactorialTower
