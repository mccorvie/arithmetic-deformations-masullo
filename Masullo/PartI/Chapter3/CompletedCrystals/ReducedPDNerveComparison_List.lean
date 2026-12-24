module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Basic
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_List_Imports

/-! # Reduction of the fixed-list nerve

The diagonal tower is computed as a system of ideals. After killing
the parameter the terms added on the diagonal disappear, and the remaining
system is cofinal with the exact PD filtration by the two refinements of §I.1.4.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve

local notation "S" => Polynomial ℤ
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ

section Systems
variable {T E : Type} [CommRing T] [CommRing E]

private def diagSys (F : Masullo.System T) (t : T) : Masullo.System T where
  level n := F.level n ⊔ Ideal.span {t ^ n}
  anti _ _ h := sup_le_sup (F.anti h)
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h))

private theorem diagColon (F : Masullo.System T) (t : T) (hc : F.ColonShrinks t) :
    (diagSys F t).ColonShrinks t := by
  intro n
  obtain ⟨m, h, k⟩ := hc n
  refine ⟨m+1, by omega, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have h1 : x - t^m * c ∈ F.level n := by
    apply k
    rw [mul_sub, ← he, pow_succ', mul_assoc, add_sub_cancel_right]
    exact F.anti (Nat.le_succ m) ha
  exact Submodule.mem_sup.mpr ⟨_, h1, _, Ideal.mem_span_singleton.mpr
    ⟨t^(m-n) * c, by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]⟩, sub_add_cancel _ _⟩

private theorem quotientIso (p : T →+* E) (hp : Function.Surjective p)
    (I : Ideal T) (hk : RingHom.ker p = I) :
    ∃ e : (T ⧸ I) ≃+* E, ∀ x, e (Ideal.Quotient.mk I x) = p x := by
  subst I
  exact ⟨RingHom.quotientKerEquivOfSurjective hp, RingHom.quotientKerEquivOfSurjective_apply_mk hp⟩

-- For a positive tower a compatible family includes exactly the data
-- of a section at every positive index. Level zero is redundant.
private theorem systemLimit (F : Masullo.System T) {D : J ⥤ CommRingCat.{0}}
    (c : Cone D) (hc : IsLimit c)
    (p : ∀ n : ℕ+, T →+* D.obj (op n)) (hs : ∀ n, Function.Surjective (p n))
    (hk : ∀ n, RingHom.ker (p n) = F.level n.val)
    (ht : ∀ {i j : J} (f : i ⟶ j) (x : T), D.map f (p i.unop x) = p j.unop x) :
    ∃ e : c.pt ≃+* F.limit, ∀ (x : c.pt) (n : ℕ+) (b : T),
      p n b = c.π.app (op n) x → (e x).val n.val = Ideal.Quotient.mk _ b := by
  choose r hr using fun n => quotientIso (p n) (hs n) _ (hk n)
  let z (n : ℕ+) : F.limit →+* D.obj (op n) :=
    (r n).toRingHom.comp ((Pi.evalRingHom _ n.val).comp F.limit.subtype)
  have hz (n : ℕ+) (x : F.limit) (b : T) (h : x.val n.val = Ideal.Quotient.mk _ b) :
      z n x = p n b := by
    change r n (x.val n.val) = _
    rw [h, hr]
  let l : Cone D := {
    pt := CommRingCat.of F.limit
    π := {
      app := fun i => CommRingCat.ofHom (z i.unop)
      naturality := by
        intro i j f
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val i.unop.val)
        have h := F.compat x (show j.unop.val ≤ i.unop.val from leOfHom f.unop)
        rw [← hb, Ideal.Quotient.factor_mk] at h
        exact (hz _ x b h.symm).trans ((ht f b).symm.trans
          (congrArg (D.map f) (hz _ x b hb.symm).symm)) } }
  let g : F.limit →+* c.pt := (hc.lift l).hom
  have hg (n : ℕ+) (x : F.limit) : c.π.app (op n) (g x) = z n x :=
    CategoryTheory.congr_fun (hc.fac l (op n)) x
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    funext n
    let j : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
    have h : x.val j.val = y.val j.val := (r j).injective
      ((hg j x).symm.trans ((congrArg (c.π.app (op j)) he).trans (hg j y)))
    exact (F.compat x (Nat.le_succ n)).symm.trans
      ((congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ n))) h).trans (F.compat y (Nat.le_succ n)))
  have ho : Function.Surjective g := by
    intro x
    choose b hb using fun n => hs n (c.π.app (op n) x)
    have h (i j : ℕ+) (hij : i ≤ j) : b j - b i ∈ F.level i.val := by
      let f := (homOfLE hij).op
      rw [← hk, RingHom.mem_ker, map_sub, sub_eq_zero, ← ht f, hb, hb]
      exact CategoryTheory.congr_fun (c.w f) x
    let k (n : ℕ) : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
    let y : F.limit := ⟨fun n => Ideal.Quotient.mk _ (b (k n)), by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
      exact F.anti (Nat.le_succ n) (h (k n) (k (n+1)) (Nat.le_succ _))⟩
    refine ⟨y, Concrete.isLimit_ext _ hc _ _ ?_⟩
    intro i
    exact (hg i.unop y).trans ((hz _ y (b i.unop)
      (Ideal.Quotient.eq.mpr (h _ (k _) (Nat.le_succ _)))).trans (hb i.unop))
  let e := RingEquiv.ofBijective g ⟨hi, ho⟩
  refine ⟨e.symm, fun x n b hb => (r n).injective ?_⟩
  exact (hg n (e.symm x)).symm.trans ((congrArg (c.π.app (op n)) (e.apply_symm_apply x)).trans
    (hb.symm.trans (hr n b).symm))

end Systems

section Precision
variable {T : Type} [CommRing T] (F : Masullo.System T) (t : T)

private theorem diagEq (h₀ : F.level 0 = ⊤) (n : ℕ) :
    ((diagSys F t).addIdeal (Ideal.span {t})).level n =
      (F.addIdeal (Ideal.span {t})).level n := by
  change F.level n ⊔ Ideal.span {t^n} ⊔ Ideal.span {t} = F.level n ⊔ Ideal.span {t}
  cases n with
  | zero => rw [h₀, top_sup_eq, top_sup_eq]
  | succ n =>
    rw [sup_assoc, sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr
      (dvd_pow_self _ (Nat.succ_ne_zero n)))]

private theorem diagCompare (h₀ : F.level 0 = ⊤) (hc : F.ColonShrinks t) :
    let K := diagSys F t
    ∃ e : (K.limit ⧸ Ideal.span {K.of t}) ≃+* (F.limit ⧸ Ideal.span {F.of t}),
      ∀ (z : K.limit) (x : F.limit), e (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ x →
        ∀ n b c, z.val n = Ideal.Quotient.mk _ b → x.val n = Ideal.Quotient.mk _ c →
          b - c ∈ F.level n ⊔ Ideal.span {t} := by
  intro K
  let I := Ideal.span {t}
  let e := K.quotientAddIdealEquiv t (diagColon F t hc)
  let d := F.quotientAddIdealEquiv t hc
  let a := (K.addIdeal I).cofinal (F.addIdeal I) id id monotone_id monotone_id
    (fun n => (diagEq F t h₀ n).le) (fun n => (diagEq F t h₀ n).ge)
    (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨e.trans (a.trans d.symm), fun z x h n b c hb hc' => ?_⟩
  have w : a (e (Ideal.Quotient.mk _ z)) = d (Ideal.Quotient.mk _ x) :=
    d.symm_apply_eq.mp h
  have w' : a (K.addIdealMap I z) = F.addIdealMap I x := by
    unfold e d at w
    rwa [Masullo.System.quotientAddIdealEquiv_mk, Masullo.System.quotientAddIdealEquiv_mk] at w
  have he := congrArg (fun y : (F.addIdeal I).limit => y.val n) w'
  change Ideal.quotientMap ((F.addIdeal I).level n) (RingHom.id T) (show (K.addIdeal I).level n ≤ (F.addIdeal I).level n
    from (diagEq F t h₀ n).le) ((K.addIdealMap I z).val n) = (F.addIdealMap I x).val n at he
  rw [Masullo.System.addIdealMap_apply, Masullo.System.addIdealMap_apply, hb, hc',
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at he
  exact Ideal.Quotient.eq.mp he

end Precision

section Fraction
variable {P T : Type} [CommRing P] [Algebra S P] [CommRing T] [Algebra S T]
  {U : Presentation P T} {A : CommAlgCat.{0} P} (X : OrderRing U A)

private theorem ghParameter :
    X.GHEquiv (X.GSystem.of (parameter A)) = parameter X.HLimit :=
  X.GSystem.map_of X.HSystem (RingHom.id _) id monotone_id X.G_le_H _

private theorem fractionCompare :
    let K := diagSys X.GSystem (parameter A)
    ∃ e : (K.limit ⧸ Ideal.span {K.of (parameter A)}) ≃+* pdCompletion U.specialEnvelope.object,
      ∀ (z : K.limit) (n : ℕ+) (b : A), z.val n.val = Ideal.Quotient.mk _ b →
        (e (Ideal.Quotient.mk _ z)).val n.val = Ideal.Quotient.mk _ (show U.specialEnvelope.object from X.rho b) := by
  intro K
  have hc : X.GSystem.ColonShrinks (parameter A) := by
    simpa only [PNat.val_ofNat, pow_one] using X.G_colonShrinks 1
  obtain ⟨e, he⟩ := diagCompare X.GSystem (parameter A) rfl hc
  let g := Ideal.quotientEquiv (Ideal.span {X.GSystem.of (parameter A)})
    (Ideal.span {parameter X.HLimit}) X.GHEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun y => Ideal.span {y}) (ghParameter X).symm)
  let D := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (D.of.comp (algebraMap P U.C)).toAlgebra
  refine ⟨e.trans (g.trans X.specialFiberEquiv.toRingEquiv), fun z n b hb => ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk _ z))
  obtain ⟨c, hc'⟩ := Ideal.Quotient.mk_surjective (x.val n.val)
  have hz := he z x hx.symm n.val _ _ hb hc'.symm
  obtain ⟨a, ha, y, hy, hw⟩ := Submodule.mem_sup.mp hz
  have hx' : (X.GHEquiv x).val n.val = Ideal.Quotient.mk (X.H n.val) c := by
    change Ideal.quotientMap _ (RingHom.id _) (X.G_le_H n.val) (x.val n.val) = _
    rw [← hc']
    rfl
  have hh : Ideal.Quotient.mk (D.level n.val) (X.rho (parameter A)) = 0 := by
    have w := X.exists_specialFiberEquiv.choose_spec (X.HSystem.of (parameter A)) n.val
      (parameter A) rfl
    have h0 : Ideal.Quotient.mk (Ideal.span {parameter X.HLimit})
        (X.HSystem.of (parameter A)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h0, map_zero] at w
    exact w.symm
  erw [RingEquiv.trans_apply, ← hx, RingEquiv.trans_apply]
  change (X.specialFiberEquiv (Ideal.Quotient.mk _ (X.GHEquiv x))).val n.val = _
  refine (X.exists_specialFiberEquiv.choose_spec _ n.val _ hx').trans (Ideal.Quotient.eq.mpr ?_)
  rw [← map_sub, ← neg_sub, ← hw, map_neg, map_add]
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [map_mul]
  exact (D.level n.val).neg_mem ((D.level n.val).add_mem
    ((Set.ext_iff.mp (X.rho_image_H n.val) _).mp ⟨a, X.G_le_H _ ha, rfl⟩)
    (Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.mp hh)))
end Fraction

section List

variable (U : Sm) (V : generatingSets U.obj) (a : Δ)
local notation "L" => listLabel U V
local notation "P" => listPresentation L a
local notation "T" =>  (Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation P)) (Presentation.J (ToricPresentation.toPresentation P)))
local notation:max "res" n:arg => chartRes L (a, op n, op n)

private theorem listSystem :
    let K := diagSys (P).fractional.GSystem (parameter T)
    ∃ e : (DV U V).obj a ≃+* K.limit, ∀ (x : (DV U V).obj a) (n : ℕ+) (b : T),
      res n b = listProj U V a n n x → (e x).val n.val = Ideal.Quotient.mk _ b := by
  intro K
  let ev := (evaluation Δ CommRingCat.{0}).obj a
  obtain ⟨e, he⟩ := systemLimit K _ (isLimitOfPreserves ev (limit.isLimit (diagonalTower U V)))
    (fun n => res n) (fun n => chartRes_surjective L _) (fun n => chartRes_ker L _)
    (fun {i j} f x => chartRes_change L a (leOfHom f.unop) (leOfHom f.unop) x)
  refine ⟨e, fun x n b hb => he x n b ?_⟩
  rw [listProj_diag] at hb
  exact hb

private theorem listSpecial :
    ∃ e : Masullo.ADII.Site.Lifting.reduction.obj ((DV U V).obj a) ≃+* pdCompletion (stageRing U V a.len),
      ∀ (x : (DV U V).obj a) (n : ℕ+) (b : T), res n b = listProj U V a n n x →
        (e (modOne _ x)).val n.val = Ideal.Quotient.mk _ (show stageRing U V a.len from
          (P).fractional.rho b) := by
  let K := diagSys (P).fractional.GSystem (parameter T)
  obtain ⟨e, he⟩ := listSystem U V a
  have ht : e (algebraMap S ((DV U V).obj a) h) = K.of (parameter T) := by
    apply Subtype.ext
    funext n
    have hw := he (algebraMap S ((DV U V).obj a) h) ⟨n+1, Nat.succ_pos _⟩ (parameter T)
      ((chartRes_h L _).trans (listProj_scalar U V a _ _ h).symm)
    have h₁ := K.compat (e (algebraMap S ((DV U V).obj a) h)) (Nat.le_succ n)
    exact h₁.symm.trans ((congrArg (Ideal.Quotient.factor (K.anti (Nat.le_succ n))) hw).trans
      (Ideal.Quotient.factor_mk _ _))
  obtain ⟨d, hd⟩ := fractionCompare (P).fractional
  let g := Ideal.quotientEquiv (Ideal.span {algebraMap S ((DV U V).obj a) h})
    (Ideal.span {K.of (parameter T)}) e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun y => Ideal.span {y}) ht.symm)
  refine ⟨modOneEquiv _ (g.trans d), fun x n b hb => ?_⟩
  rw [modOneEquiv_mk]
  exact hd (e x) n b (he x n b hb)

/-- The reduction isomorphism before assembling the simplicial operators. -/
def listSpecialEquiv :
    Masullo.ADII.Site.Lifting.reduction.obj ((DV U V).obj a) ≃+* pdCompletion (stageRing U V a.len) :=
  (listSpecial U V a).choose

theorem listSpecial_residue (x : (DV U V).obj a) (n : ℕ+) (b : T)
    (hb : res n b = listProj U V a n n x) :
    (listSpecialEquiv U V a (modOne _ x)).val n.val =
      Ideal.Quotient.mk _ (show stageRing U V a.len from (P).fractional.rho b) :=
  (listSpecial U V a).choose_spec x n b hb

end List

section Rename
open ToricPresentation
variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  (U : ToricPresentation e R) (V : ToricPresentation k R')

/-- At every precision, specialization acts on a fraction by applying ρ.
For a renaming, checking the PD map on the variables suffices. -/
theorem fractional_rename (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (v : Fin e → Fin k) (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (r : U.specialEnvelope.object ⟶ V.specialEnvelope.object)
    (hv : ∀ i, r (algebraMap (MvPolynomial (Fin e) S) U.C (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin k) S) V.C (MvPolynomial.X (v i)))
    (x : U.Bf U.J) (n : ℕ) :
    Ideal.Quotient.mk ((pdSystem V.specialEnvelope.object.dividedPowers).level n)
      (r (U.fractional.rho x)) =
    Ideal.Quotient.mk _ (show V.specialEnvelope.object from V.fractional.rho (fractionalMap g x)) := by
  have w := habiroPD_square U V g v hg (𝟙 _) (𝟙 _) r hv (U.toHabiroEnvelope x)
  rw [completeMap_id, completeMap_id, habiroEnvelopeMap_apply] at w
  exact (completeMap_val r _ n _ (habiroPD_residue U _ n x rfl)).symm.trans
    ((congrArg (fun z : complete V.specialEnvelope.object => z.val n) w).trans
       (habiroPD_residue V _ n _ rfl))

theorem pdMap_res {D E : DividedPowerRing.{0}} (f : D ⟶ E) (x : pdCompletion D)
    (n : ℕ) (y : D) (hy : x.val n = Ideal.Quotient.mk _ y) :
    (pdCompletionFunctor.map f x).val n = Ideal.Quotient.mk _ (f y) :=
  liftPD_val (f ≫ toPDCompletion _) x n y hy.symm

theorem pdExt {D : DividedPowerRing.{0}} {x y : pdCompletion D}
    (h : ∀ n : ℕ+, x.val n.val = y.val n.val) : x = y := by
  refine Subtype.ext (funext fun n => ?_)
  let F := pdSystem D.dividedPowers
  exact (F.compat x (Nat.le_succ n)).symm.trans
    ((congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ n))) (h ⟨n+1, Nat.succ_pos _⟩)).trans
      (F.compat y (Nat.le_succ n)))
end Rename

section Operators
variable (U : Sm) (V : generatingSets U.obj)

private theorem special_natural {a b : Δ} (f : a ⟶ b) (x : (DV U V).obj a) :
    listSpecialEquiv U V b (modOne _ ((DV U V).map f x)) =
      pdCompletionFunctor.map (stageReindex U V f.toOrderHom)
        (listSpecialEquiv U V a (modOne _ x)) := by
  apply pdExt
  intro n
  let L := listLabel U V
  let t := (a, op n, op n)
  let s := (b, op n, op n)
  let i : listIndex L s ⟶ listIndex L t := ⟨⟨𝟙 L, le_rfl⟩, f⟩
  obtain ⟨p, hp, he⟩ := Index.ringMap_spec i
  obtain ⟨z, hz⟩ := chartRes_surjective L t (listProj U V a n n x)
  have hx : chartRes L s (ToricPresentation.fractionalMap p z) =
      listProj U V b n n ((DV U V).map f x) := by
    have h₁ := CategoryTheory.congr_fun (NatTrans.naturality (listProjection U V n n) f) x
    exact (congrArg (modRes (listIndex L s) n) (he z).symm).trans
      ((congrArg (((atList U V).obj (op n, op n)).map f) hz).trans h₁.symm)
  refine (listSpecial_residue U V b _ n _ hx).trans (Eq.trans ?_
    (pdMap_res (stageReindex U V f.toOrderHom) _ _ _ (listSpecial_residue U V a x n z hz)).symm)
  symm
  refine fractional_rename (listPresentation L a) (listPresentation L b) p _ hp
    (stageReindex U V f.toOrderHom) (fun k => ?_) z _
  obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hl : Index.Hom.labels i (finProdFinEquiv (j,l)) = finProdFinEquiv (f.toOrderHom j,l) := by
    simp only [Index.Hom.labels, Equiv.symm_apply_apply]
    exact congrArg (fun r => finProdFinEquiv (f.toOrderHom j,r)) (V.val.equivFin.apply_symm_apply l)
  erw [hl]
  exact stageReindex_variable U V _ j l

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The actual fixed-list
nerve modulo h is the factorial PD nerve of its polynomial presentation. -/
@[expose] def redListIso : redObj (DV U V) 1 ≅ PDnerve (poly V) U :=
  NatIso.ofComponents (fun a => (listSpecialEquiv U V a).toCommRingCatIso) (by
    intro a b f
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨z, rfl⟩ := modOne_surjective ((DV U V).obj a) x
    exact (congrArg (listSpecialEquiv U V b) (modOne_map ((DV U V).map f) z)).trans
      (special_natural U V f z))

end Operators

section Enlargement
variable (U : Sm) {V W : generatingSets U.obj}

/-- The position of an old label in the enlarged list. -/
@[expose] def larger (hVW : V ≤ W) (i : Fin V.val.card) : Fin W.val.card :=
  W.val.equivFin ⟨(V.val.equivFin.symm i).val, hVW (V.val.equivFin.symm i).property⟩

theorem larger_label (hVW : V ≤ W) (i : Fin V.val.card) :
    (W.val.equivFin.symm (larger U hVW i)).val = (V.val.equivFin.symm i).val :=
  congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)

private theorem enlarge_labels (hVW : V ≤ W) (a : Δ) (n : ℕ+) (j : Fin (a.len+1)) (l : Fin V.val.card) :
    let t := (a, op n, op n)
    let i : listIndex (listLabel U W) t ⟶ listIndex (listLabel U V) t :=
      ⟨⟨enlargeArrow U hVW, le_rfl⟩, 𝟙 a⟩
    Index.Hom.labels i (finProdFinEquiv (j,l)) = finProdFinEquiv (j,larger U hVW l) := by
  intro t i
  simp only [Index.Hom.labels, Equiv.symm_apply_apply]
  rfl

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The reduction of the actual
enlargement acts by the PD extension of the inclusion on each block. -/
theorem enlarge_special (hVW : V ≤ W) (a : Δ) :
    ∃ r : stageRing U V a.len ⟶ stageRing U W a.len,
      (∀ j i, r (stageVariable U V j i) = stageVariable U W j (larger U hVW i)) ∧
      ∀ x : (DV U V).obj a,
        listSpecialEquiv U W a (modOne _ ((enlargeMap U hVW).app a x)) =
          pdCompletionFunctor.map r (listSpecialEquiv U V a (modOne _ x)) := by
  let L := listLabel U V
  let M := listLabel U W
  let t (n : ℕ+) := (a, op n, op n)
  let i (n : ℕ+) : listIndex M (t n) ⟶ listIndex L (t n) :=
    ⟨⟨enlargeArrow U hVW, le_rfl⟩, 𝟙 a⟩
  obtain ⟨p, hp, _⟩ := Index.ringMap_spec (i 1)
  obtain ⟨r, hr, _⟩ := specialize_natural (listPresentation L a) (listPresentation M a) p
  have hvar (j : Fin (a.len+1)) (l : Fin V.val.card) :
      r (stageVariable U V j l) = stageVariable U W j (larger U hVW l) := by
    refine (hr (MvPolynomial.X (finProdFinEquiv (j,l)))).trans ?_
    have hh : p.toRingHom (MvPolynomial.X (finProdFinEquiv (j,l))) =
        MvPolynomial.X (finProdFinEquiv (j, larger U hVW l)) :=
      (RingHom.congr_fun hp _).trans ((MvPolynomial.rename_X _ _).trans
        (congrArg MvPolynomial.X (enlarge_labels U hVW a 1 j l)))
    erw [hh]
    rfl
  refine ⟨r, hvar, fun x => ?_⟩
  apply pdExt
  intro n
  obtain ⟨q, hq, he⟩ := Index.ringMap_spec (i n)
  obtain ⟨z, hz⟩ := chartRes_surjective L (t n) (listProj U V a n n x)
  have hx : chartRes M (t n) (ToricPresentation.fractionalMap q z) =
      listProj U W a n n ((enlargeMap U hVW).app a x) :=
    (congrArg (modRes (listIndex M (t n)) n) (he z).symm).trans
      ((congrArg (((enlargeLevel U hVW).app (op n, op n)).app a) hz).trans
        (enlargeMap_proj U hVW a n n x).symm)
  refine (listSpecial_residue U W a _ n _ hx).trans (Eq.trans ?_
    (pdMap_res r _ _ _ (listSpecial_residue U V a x n z hz)).symm)
  symm
  refine fractional_rename (listPresentation L a) (listPresentation M a) q _ hq r
    (fun k => ?_) z _
  obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
  erw [enlarge_labels U hVW a n j l]
  exact hvar j l

end Enlargement
end Masullo.Complete.Crystals
