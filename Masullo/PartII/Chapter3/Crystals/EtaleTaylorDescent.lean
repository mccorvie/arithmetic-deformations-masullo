module

public import Masullo.PartII.Chapter3.Crystals.EtaleTaylorBridge
import Masullo.PartII.Chapter3.Crystals.EtaleTaylorBridge_Imports

/-! # Morphisms in the étale Taylor comparison

At each positive factorial order we test a morphism on divided power
rings and their localizations. On local tests, refining charts and combining
lists of lifts identifies all the presentations. A dual frame then reduces
gluing the image of each section to Zariski gluing of scalar coordinates.
The final comparison transports fullness through the completion equivalences.
-/

noncomputable section
namespace Masullo.ADIV.CompletionBridge
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry MonoidalCategory
open PartII.Chapter2 (chartScalars chartScalars_comp chartScalars_map)
open AdicComparison ChartDescent ModuleCat
universe u

open scoped Pointwise
section Tests
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "R₀" => A ⧸ G.I
local notation:max "sp[" b "]" => Spec.map (CommRingCat.ofHom b)

private structure etd330_Test (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  B : DividedPowerRing.{u}
  n : ℕ
  bound : (pdSystem B.dividedPowers).level (n+1) = ⊥
  a : A ⧸ G.I →+* B
  x : Spec (CommRingCat.of (B ⧸ B.ideal)) ⟶ X
  base_eq : x ≫ f = sp[(Ideal.Quotient.mk B.ideal).comp a]

local notation "Test" => etd330_Test f
variable {T S U : etd330_Test f}
local notation:max "res[" t "]" => ((etd330_Test.B t) ⧸ (DividedPowerRing.ideal (etd330_Test.B t)))
local notation:max "red[" t "]" => Ideal.Quotient.mk (DividedPowerRing.ideal (etd330_Test.B t))

private def etd330_red {B D : DividedPowerRing.{u}} {g : B →+* D}
    (h : B.dividedPowers.IsDPMorphism D.dividedPowers g) : B ⧸ B.ideal →+* D ⧸ D.ideal :=
  Ideal.quotientMap _ g (Ideal.map_le_iff_le_comap.mp h.ideal_comp)

private structure etd330_Map (T S : etd330_Test f) where
  hom : T.B →+* S.B
  dp : T.B.dividedPowers.IsDPMorphism S.B.dividedPowers hom
  le : S.n ≤ T.n
  scal : hom.comp T.a = S.a
  w : sp[etd330_red dp] ≫ T.x = S.x

private theorem etd330_ext {p q : etd330_Map T S} (h : p.hom = q.hom) : p = q := by
  cases p
  cases q
  simp only at h
  cases h
  rfl

private def etd330_comp (p : etd330_Map T S) (q : etd330_Map S U) : etd330_Map T U where
  hom := q.hom.comp p.hom
  dp := q.dp.comp _ p.dp
  le := q.le.trans p.le
  scal := by rw [RingHom.comp_assoc, p.scal, q.scal]
  w := by
    have h : etd330_red (q.dp.comp _ p.dp) = (etd330_red q.dp).comp (etd330_red p.dp) := by
      ext x
      rfl
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, p.w, q.w]

private def etd330_id (T : Test) : etd330_Map T T where
  hom := RingHom.id _
  dp := (DividedPowers.DPMorphism.id _).isDPMorphism
  le := le_rfl
  scal := rfl
  w := by
    have h : etd330_red (B := T.B) (D := T.B) (g := RingHom.id _) (DividedPowers.DPMorphism.id T.B.dividedPowers).isDPMorphism =
        RingHom.id _ := by ext x; rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

local infixr:80 " ≫ₜ " => etd330_comp

private def etd330_loc (T : Test) (r : T.B) : Test :=
  let L := Localization.Away r
  let δ := T.B.dividedPowers.mapOfIsLocalization (.powers r) L
  let h := T.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers r) L
  { B := DividedPowerRing.of L _ δ
    n := T.n
    bound := by
      change ((T.n+1).factorial : L) • δ.pdFiltration (T.n+1) = ⊥
      rw [← h.map_pdFiltration_eq rfl, ← map_natCast (algebraMap T.B L),
        ← Ideal.map_pointwise_smul]
      exact (congrArg (Ideal.map (algebraMap T.B L)) T.bound).trans Ideal.map_bot
    a := (algebraMap T.B L).comp T.a
    x := sp[etd330_red (B := T.B) (D := DividedPowerRing.of L _ δ) h] ≫ T.x
    base_eq := by
      rw [Category.assoc, T.base_eq, ← Spec.map_comp]
      rfl }

private def etd330_inc (T : Test) (r : T.B) : etd330_Map T (etd330_loc T r) :=
  ⟨_, T.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers r) (Localization.Away r),
    le_rfl, rfl, rfl⟩

private theorem etd330_lift (p : etd330_Map T S) (r : T.B) (h : IsUnit (p.hom r)) :
    ∃ q : etd330_Map (etd330_loc T r) S, etd330_inc T r ≫ₜ q = p := by
  let L := Localization.Away r
  let b : L →+* S.B := IsLocalization.Away.lift r h
  have e : b.comp (algebraMap T.B L) = p.hom := RingHom.ext (IsLocalization.Away.lift_eq r h)
  have d : (etd330_loc T r).B.dividedPowers.IsDPMorphism S.B.dividedPowers b :=
    (T.B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers r) L _ b).mpr
      (e.symm ▸ p.dp)
  refine ⟨⟨b, d, p.le, ?_, ?_⟩, etd330_ext e⟩
  · exact (congrArg (fun g => RingHom.comp g T.a) e).trans p.scal
  · change sp[etd330_red (B := (etd330_loc T r).B) (D := S.B) d] ≫
      sp[etd330_red (etd330_inc T r).dp] ≫ T.x = _
    rw [← Category.assoc, ← Spec.map_comp, ← p.w]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    exact congrArg (red[S]) (RingHom.congr_fun e x)


private theorem etd330_localize (T : Test) (P : Ideal T.B) [P.IsPrime] :
    ∃ (S : Test) (p : etd330_Map T S), IsLocalRing S.B ∧
      ∀ x : T.B, p.hom x = 0 → algebraMap T.B (Localization.AtPrime P) x = 0 := by
  let L := Localization.AtPrime P
  let δ := T.B.dividedPowers.mapOfIsLocalization P.primeCompl L
  let h := T.B.dividedPowers.isDPMorphism_mapOfIsLocalization P.primeCompl L
  let D := DividedPowerRing.of L _ δ
  refine ⟨⟨D, T.n, ?_, (algebraMap T.B L).comp T.a,
    sp[etd330_red (B := T.B) (D := D) h] ≫ T.x, ?_⟩,
    ⟨_, h, le_rfl, rfl, rfl⟩, (inferInstance : IsLocalRing L), fun _ h => h⟩
  · change ((T.n+1).factorial : L) • δ.pdFiltration (T.n+1) = ⊥
    rw [← h.map_pdFiltration_eq rfl, ← map_natCast (algebraMap T.B L),
      ← Ideal.map_pointwise_smul]
    exact (congrArg (Ideal.map (algebraMap T.B L)) T.bound).trans Ideal.map_bot
  · rw [Category.assoc, T.base_eq, ← Spec.map_comp]
    rfl

private theorem etd330_sep {x y : T.B}
    (h : ∀ (S : Test) (p : etd330_Map T S), IsLocalRing S.B → p.hom x = p.hom y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro P hP
  have : P.IsPrime := hP.isPrime
  obtain ⟨S,p,hS,hp⟩ := etd330_localize T P
  apply hp
  rw [map_sub, h S p hS, sub_self]


private theorem etd330_factor (p : etd330_Map T S) (r : T.B) (h : IsUnit (p.hom r))
    (b : Localization.Away r →+* S.B) (hb : ∀ x, b (algebraMap T.B _ x) = p.hom x) :
    ∃ q : etd330_Map (etd330_loc T r) S, etd330_inc T r ≫ₜ q = p ∧ q.hom = b := by
  obtain ⟨q,hq⟩ := etd330_lift p r h
  refine ⟨q,hq,?_⟩
  apply IsLocalization.ringHom_ext (S := Localization.Away r) (Submonoid.powers r)
  exact RingHom.ext fun x => (congrArg (fun k => etd330_Map.hom k x) hq).trans (hb x).symm

private theorem etd330_scalar (T : Test)
    (v : ∀ (S : Test) (_ : etd330_Map T S), IsLocalRing S.B → S.B)
    (s : Set T.B) (hs : Ideal.span s = ⊤)
    (hv : ∀ r : s, ∃ x : Localization.Away r.val, ∀ (S : Test)
      (q : etd330_Map (etd330_loc T r.val) S) (h : IsLocalRing S.B),
      q.hom x = v S (etd330_inc T r.val ≫ₜ q) h) :
    ∃ x : T.B, ∀ (S : Test) (p : etd330_Map T S) (h : IsLocalRing S.B), p.hom x = v S p h := by
  choose x hx using hv
  obtain ⟨z,hz,_⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs x
    (by
      intro a b
      let U := etd330_loc T (a.val * b.val)
      let p := etd330_inc T (a.val * b.val)
      have hu : IsUnit (p.hom a.val * p.hom b.val) := by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a.val*b.val)) (a.val*b.val)
      obtain ⟨l,hl,el⟩ := etd330_factor p a.val (isUnit_of_mul_isUnit_left hu)
        (IsLocalization.Away.awayToAwayRight (P := Localization.Away (a.val*b.val)) a.val b.val)
        (IsLocalization.Away.awayToAwayRight_eq (P := Localization.Away (a.val*b.val)) _ _)
      obtain ⟨r,hr,er⟩ := etd330_factor p b.val (isUnit_of_mul_isUnit_right hu)
        (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a.val*b.val)) b.val a.val)
        (IsLocalization.Away.awayToAwayLeft_eq (P := Localization.Away (a.val*b.val)) _ _)
      rw [← el, ← er]
      apply etd330_sep (T := U)
      intro S q h
      exact (hx a S (l ≫ₜ q) h).trans ((congrArg (fun k => v S (k ≫ₜ q) h)
        (hl.trans hr.symm)).trans (hx b S (r ≫ₜ q) h).symm))
  refine ⟨z, fun S p h => ?_⟩
  obtain ⟨r,hr,hu⟩ : ∃ r ∈ s, IsUnit (p.hom r) := by
    by_contra! e
    have le : Ideal.span s ≤ (IsLocalRing.maximalIdeal S.B).comap p.hom :=
      Ideal.span_le.mpr fun r hr => e r hr
    exact (IsLocalRing.maximalIdeal.isMaximal S.B).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by
        rw [← map_one p.hom]
        exact le (hs.symm ▸ Submodule.mem_top)))
  obtain ⟨q,rfl⟩ := etd330_lift p r hu
  exact (congrArg q.hom (hz ⟨r,hr⟩)).trans (hx ⟨r,hr⟩ S q h)


section Base
variable {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
  {P : ModuleCat.{u} R} {Q : ModuleCat.{u} B} {L : ModuleCat.{u} D}
  {g : R →+* B} {l : B →+* D}

private def etd330_BC (a : P →ₛₗ[g] Q) : Prop :=
  ∀ {E : Type u} [CommRing E] (h : B →+* E) (W : ModuleCat.{u} E) (t : P →ₛₗ[h.comp g] W),
    ∃! b : Q →ₛₗ[h] W, ∀ x, b (a x) = t x

private def etd330_gen (g : R →+* B) (P : ModuleCat.{u} R) :
    P →ₛₗ[g] (extendScalars g).obj P where
  toFun := fun x => gen g x
  map_add' := map_add ((extendRestrictScalarsAdj g).unit.app P).hom
  map_smul' := fun r x => map_smul ((extendRestrictScalarsAdj g).unit.app P).hom r x

private theorem etd330_gen_bc (g : R →+* B) (P : ModuleCat.{u} R) : etd330_BC (etd330_gen g P) := by
  intro E _ h W t
  let N := (restrictScalars h).obj W
  let b : P ⟶ (restrictScalars g).obj N := ofHom (Y := (restrictScalars g).obj N)
    ⟨t.toAddHom, fun r x => t.map_smulₛₗ r x⟩
  let e := (extendRestrictScalarsAdj g).homEquiv P N
  let a := e.symm b
  refine ⟨⟨a.hom.toAddHom, fun r x => map_smul a.hom r x⟩, fun x =>
    congrArg (fun k => k x) (e.apply_symm_apply b), ?_⟩
  intro z hz
  let y : (extendScalars g).obj P ⟶ N := ofHom (X := (extendScalars g).obj P) (Y := N)
    ⟨z.toAddHom, fun r x => z.map_smulₛₗ r x⟩
  have he : y = a := e.injective ((show e y = b from ModuleCat.hom_ext
    (LinearMap.ext hz)).trans (e.apply_symm_apply b).symm)
  exact LinearMap.ext fun x => congrArg (fun k => k x) he

private theorem etd330_unique {a : P →ₛₗ[g] Q} (ha : etd330_BC a)
    {b c : Q →ₛₗ[l] L} (h : ∀ x, b (a x) = c (a x)) : b = c := by
  have : RingHomCompTriple g l (l.comp g) := ⟨rfl⟩
  exact (ha l L (show P →ₛₗ[l.comp g] L from b.comp a)).unique (fun _ => rfl) (fun x => (h x).symm)

private theorem etd330_iso_bc {a : P →ₛₗ[g] Q} (e : (extendScalars g).obj P ≅ Q)
    (he : ∀ x, e.hom (gen g x) = a x) : etd330_BC a := by
  intro E _ h W t
  obtain ⟨b,hb,_⟩ := etd330_gen_bc g P h W t
  refine ⟨b.comp e.inv.hom, fun x => ?_, fun c hc => ?_⟩
  · rw [LinearMap.comp_apply, ← he]
    exact (congrArg b (show e.inv (e.hom (gen g x)) = gen g x from
      congrArg (fun k => k (gen g x)) e.hom_inv_id)).trans (hb x)
  · have hcb : c.comp e.hom.hom = b := etd330_unique (etd330_gen_bc g P) (fun x =>
      (congrArg c (he x)).trans ((hc x).trans (hb x).symm))
    rw [← hcb, LinearMap.comp_assoc]
    exact LinearMap.ext fun x => congrArg c
      (congrArg (fun k => k x) e.inv_hom_id.symm)




private theorem etd330_coord {a : P →ₛₗ[g] Q} (ha : etd330_BC a) (d : P →ₗ[R] R) :
    ∃ b : Q →ₗ[B] B, ∀ x, b (a x) = g (d x) := by
  let t : P →ₛₗ[(RingHom.id B).comp g] B :=
    ⟨g.toAddMonoidHom.toAddHom.comp d.toAddHom, fun r x => by
      change g (d (r • x)) = g r * g (d x)
      rw [map_smul, smul_eq_mul, map_mul]⟩
  exact (ha (RingHom.id B) (ModuleCat.of B B) t).exists

private theorem etd330_frame {a : P →ₛₗ[g] Q} (ha : etd330_BC a)
    {n : ℕ} (b : Fin n → P) (d : Fin n → P →ₗ[R] R)
    (e : Fin n → Q →ₗ[B] B) (he : ∀ i x, e i (a x) = g (d i x))
    (hd : ∀ x, ∑ i, d i x • b i = x) (y : Q) :
    ∑ i, e i y • a (b i) = y := by
  let m : Q →ₗ[B] Q := ∑ i, (e i).smulRight (a (b i))
  have hm : m = LinearMap.id := by
    apply etd330_unique (l := RingHom.id B) ha
    intro x
    change m (a x) = a x
    simp only [m, LinearMap.sum_apply, LinearMap.smulRight_apply, he, ← a.map_smulₛₗ,
      ← map_sum, hd]
  simpa only [m, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
    using LinearMap.congr_fun hm y

end Base

private theorem etd330_patch {P : ModuleCat.{u} T.B}
    (hp : Module.Finite T.B P ∧ Module.Projective T.B P)
    (W : ∀ (S : Test), etd330_Map T S → ModuleCat.{u} S.B)
    (a : ∀ S p, P →ₛₗ[etd330_Map.hom p] W S p)
    (ha : ∀ S p, etd330_BC (a S p))
    (v : ∀ S p, IsLocalRing S.B → W S p)
    (s : Set T.B) (hs : Ideal.span s = ⊤)
    (hv : ∀ r : s, let t := etd330_inc T r.val
      ∃ x : W _ t, ∀ (S : Test) (q : etd330_Map (etd330_loc T r.val) S)
        (h : IsLocalRing S.B), ∃ z : W _ t →ₛₗ[q.hom] W S (t ≫ₜ q),
          (∀ y, z (a _ t y) = a S (t ≫ₜ q) y) ∧ z x = v S (t ≫ₜ q) h) :
    ∃! x : P, ∀ S p h, a S p x = v S p h := by
  obtain ⟨hf,hj⟩ := hp
  obtain ⟨n,b,d,hd⟩ := dual_frame P
  choose e he using fun S p i => etd330_coord (ha S p) (d i).hom
  have ex (i : Fin n) : ∃ x : T.B, ∀ S (p : etd330_Map T S) h,
      p.hom x = e S p i (v S p h) := by
    apply etd330_scalar T (fun S p h => e S p i (v S p h)) s hs
    intro r
    let t := etd330_inc T r.val
    obtain ⟨x,hx⟩ := hv r
    refine ⟨e _ t i x, fun S q h => ?_⟩
    obtain ⟨z,hz,hzx⟩ := hx S q h
    obtain ⟨l,hl⟩ := etd330_coord (etd330_gen_bc q.hom (W _ t)) (e _ t i)
    let k : W _ t →ₛₗ[q.hom] S.B := l.comp (etd330_gen q.hom (W _ t))
    have hk : k = (e S (t ≫ₜ q) i).comp z := by
      apply etd330_unique (L := ModuleCat.of S.B S.B) (ha _ t)
      intro y
      exact (hl _).trans ((congrArg q.hom (he _ t i y)).trans
        ((he S _ i y).symm.trans (congrArg (e S _ i) (hz y).symm)))
    exact (hl x).symm.trans ((LinearMap.congr_fun hk x).trans (congrArg (e S _ i) hzx))
  choose c hc using ex
  refine ⟨∑ i, c i • b i, fun S p h => ?_, fun x hx => ?_⟩
  · rw [map_sum]
    simp only [LinearMap.map_smulₛₗ, fun i => hc i S p h]
    exact etd330_frame (ha S p) b (fun i => (d i).hom) (e S p) (he S p) hd _
  · refine (hd x).symm.trans (Finset.sum_congr rfl (fun i _ => congrArg (fun z : T.B => z • b i) ?_))
    apply etd330_sep (T := T)
    intro S p h
    exact (he S p i x).symm.trans ((congrArg (e S p i) (hx S p h)).trans (hc i S p h).symm)

local notation "Et" => PartII.Chapter2.Chart f
local notation "Iₑ" => PartII.Chapter2.Chart f × SimplexCategory
local notation "Jₑ" => (PartII.Chapter2.Chart f × SimplexCategory) × ℕᵒᵈ
local notation:max "Env[" i "]" => diagonalPD (etaleKernel f i)
local notation:max "PD[" i "]" => DividedPowerEnvelope.object (Env[i])
local notation:max "j[" i "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (Env[i]))
local notation:max "Fil[" i "]" => pdSystem (DividedPowerRing.dividedPowers PD[i])
local notation:max "π[" i "," n "]" => Ideal.Quotient.mk (System.level (Fil[i]) (n+1))
local notation:max "Q[" i "]" => etaleFactorialRing f i
local notation:max "idx[" i "]" => op (op i)
open MvPolynomial

section Evaluation
variable {T : DividedPowerRing.{u}}
private theorem etd330_eval_ext {i : Iₑ} {k l : PD[i] →+* T}
    (hk : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k)
    (hl : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers l)
    (hc : ∀ a, k (j[i] (C a)) = l (j[i] (C a)))
    (hx : ∀ x, k (j[i] (MvPolynomial.X x)) = l (j[i] (MvPolynomial.X x))) :
    k = l := by
  have he : k.comp (j[i]) = l.comp (j[i]) := MvPolynomial.ringHom_ext hc hx
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext (Env[i]) T (.mk' hk) (.mk' hl) ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext r
  change k ((Env[i]).structureMap.toRingHom r) = l ((Env[i]).structureMap.toRingHom r)
  rw [← (Env[i]).algebraMap_comp]
  exact RingHom.congr_fun he (C r)

private theorem etd330_eval (i : Iₑ) (a : R₀ →+* T) (b : i.1.U.left.unop →+* T ⧸ T.ideal)
    (ha : (Ideal.Quotient.mk T.ideal).comp a = b.comp (chartScalars f i.1.U))
    (x : i.1.Variables i.2.len → T)
    (hx : ∀ v, Ideal.Quotient.mk T.ideal (x v) = b v.2.val) :
    ∃ k : PD[i] →+* T, (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k ∧
      (∀ r, k (j[i] (C r)) = a r) ∧ (∀ v, k (j[i] (MvPolynomial.X v)) = x v) := by
  let p := eval₂Hom a x
  let e := eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)
  have he : (Ideal.Quotient.mk T.ideal).comp p = b.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [p,e,RingHom.comp_apply,eval₂Hom_C]
      exact RingHom.congr_fun ha r
    · intro v
      simp only [p,e,RingHom.comp_apply,eval₂Hom_X']
      exact hx v
  have hp : (etaleKernel f i).map p ≤ T.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change p z ∈ T.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun he z).trans
      ((congrArg b (RingHom.mem_ker.mp hz)).trans (map_zero _)))
  obtain ⟨k,hk,hd⟩ := AffineCharts.envelope_exists (Env[i]) T p hp
    (AffineCharts.isDPMorphism_bot _ _)
  exact ⟨k,hd,fun r => (RingHom.congr_fun hk (C r)).trans (eval₂Hom_C _ _ _),
    fun v => (RingHom.congr_fun hk (MvPolynomial.X v)).trans (eval₂Hom_X' _ _ _)⟩

private theorem etd330_residue {i : Iₑ} {k : PD[i] →+* T}
    (hk : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k) :
    ∃ b : i.1.U.left.unop →+* T ⧸ T.ideal,
      (Ideal.Quotient.mk T.ideal).comp (k.comp (j[i])) =
        b.comp (eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)) := by
  let e := eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨p,hp⟩ := i.1.generates y
    refine ⟨MvPolynomial.rename (fun v : i.1.V => ((0 : Fin (i.2.len+1)),v)) p, ?_⟩
    unfold e
    erw [eval₂Hom_rename]
    exact hp
  let l := (Ideal.Quotient.mk T.ideal).comp (k.comp (j[i]))
  have hl : RingHom.ker e ≤ RingHom.ker l := by
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hk.ideal_comp (Ideal.mem_map_of_mem _
      ((Env[i]).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz))))
  let m := Ideal.Quotient.lift (RingHom.ker e) l (fun z hz => RingHom.mem_ker.mp (hl hz))
  exact ⟨m.comp (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom,
    RingHom.ext fun z => congrArg m (RingHom.quotientKerEquivOfSurjective_symm_apply hs z).symm⟩
end Evaluation

private structure etd330_Node (T : Test) where
  i : Jₑ
  le : T.n ≤ OrderDual.ofDual i.2
  b : i.1.1.U.left.unop →+* res[T]
  w : sp[b] ≫ i.1.1.U.hom = T.x
  lift : i.1.1.Variables i.1.2.len → T.B
  eq : ∀ v, red[T] (lift v) = b v.2.val

private def etd330_push (p : etd330_Map T S) (a : etd330_Node T) : etd330_Node S where
  i := a.i
  le := p.le.trans a.le
  b := (etd330_red p.dp).comp a.b
  w := by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, a.w, p.w]
  lift v := p.hom (a.lift v)
  eq v := congrArg (etd330_red p.dp) (a.eq v)

private structure etd330_Step (a b : etd330_Node T) where
  g : a.i ⟶ b.i
  base : b.b.comp g.1.1.base.left.unop.hom = a.b
  eq : ∀ v, b.lift (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v) = a.lift v

private theorem etd330_value (a : etd330_Node T) :
    let i := a.i.1
    let q := π[i,OrderDual.ofDual a.i.2]
    ∃ k : Q[a.i] →+* T.B, (PD[i]).dividedPowers.IsDPMorphism T.B.dividedPowers (k.comp q) ∧
      (∀ r, k (q (j[i] (C r))) = T.a r) ∧
      (∀ v, k (q (j[i] (MvPolynomial.X v))) = a.lift v) := by
  intro i q
  have h : (red[T]).comp T.a = a.b.comp (chartScalars f a.i.1.1.U) := by
    suffices h : CommRingCat.ofHom ((red[T]).comp T.a) =
        CommRingCat.ofHom (a.b.comp (chartScalars f a.i.1.1.U)) from congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp (chartScalars f a.i.1.1.U), Spec.map_comp, chartScalars_map, ← Category.assoc,
      a.w, T.base_eq]
  obtain ⟨k,hk,hc,hx⟩ := etd330_eval i T.a a.b h a.lift a.eq
  have hl : (Fil[i]).level (OrderDual.ofDual a.i.2 + 1) ≤ RingHom.ker k :=
    fun _ hz => RingHom.mem_ker.mpr (Ideal.mem_bot.mp (T.bound ▸ pd_le hk _
      ((Fil[i]).anti (Nat.succ_le_succ a.le) hz)))
  exact ⟨Ideal.Quotient.lift _ k (fun _ hz => RingHom.mem_ker.mp (hl hz)),hk,hc,hx⟩

private def etd330_ev (a : etd330_Node T) : (etaleFactorialPD f).obj (idx[a.i]) →+* T.B := (etd330_value a).choose

private theorem etd330_compat (p : etd330_Map T S) (a : etd330_Node T) (b : etd330_Node S)
    (g : a.i ⟶ b.i)
    (hx : ∀ v, b.lift (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v) = p.hom (a.lift v)) :
    (etd330_ev b).comp ((etaleFactorialPD f).map g.op.op).hom =
      p.hom.comp (etd330_ev a) := by
  obtain ⟨m,hm,mc,mx,he⟩ := (etalePDMap_exists f g.1).choose_spec
  obtain ⟨ha,ac,ax⟩ := (etd330_value a).choose_spec
  obtain ⟨hb,bc,bx⟩ := (etd330_value b).choose_spec
  have e := etd330_eval_ext (i := a.i.1) (hb.comp _ hm) (p.dp.comp _ ha)
    (fun r => (congrArg ((etd330_ev b).comp (π[b.i.1,OrderDual.ofDual b.i.2])) (mc r)).trans ((bc r).trans
      ((RingHom.congr_fun p.scal r).symm.trans (congrArg p.hom (ac r).symm))))
    (fun v => (congrArg ((etd330_ev b).comp (π[b.i.1,OrderDual.ofDual b.i.2])) (mx v)).trans ((bx (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v)).trans
      ((hx v).trans (congrArg p.hom (ax v).symm))))
  let n := OrderDual.ofDual b.i.2 + 1
  have hl : n ≤ OrderDual.ofDual a.i.2 + 1 := Nat.succ_le_succ (leOfHom g.2)
  let k := (Ideal.quotientMap _ m (pd_le hm n)).comp (Ideal.Quotient.factor ((Fil[a.i.1]).anti hl))
  have hk : k = ((etaleFactorialPD f).map g.op.op).hom := by
    refine (etaleFactorialMap_exists f g).unique ?_ (etaleFactorialMap_exists f g).choose_spec.1
    intro x
    rw [he]
    exact congrArg (Ideal.quotientMap _ m (pd_le hm n)) ((Fil[a.i.1]).compat x hl)
  rw [← hk]
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact RingHom.congr_fun e x


private def etd330_cut (D : DividedPowerRing.{u}) (n : ℕ) : DividedPowerRing.{u} :=
  Cris.pdQuotient D (.mk' (truncationIdeal_isSubDPIdeal D
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat))

private theorem etd330_cut_dp (D : DividedPowerRing.{u}) (n : ℕ) :
    D.dividedPowers.IsDPMorphism (etd330_cut D n).dividedPowers
      (Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))) := by
  have h := truncationIdeal_isSubDPIdeal D ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat
  exact DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

private theorem etd330_bound (D : DividedPowerRing.{u}) (n : ℕ) :
    (pdSystem (etd330_cut D n).dividedPowers).level (n+1) = ⊥ := by
  let q := Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))
  let δ : DividedPowers (D.ideal.map q) := (etd330_cut D n).dividedPowers
  have h : D.dividedPowers.IsDPMorphism δ q := etd330_cut_dp D n
  change ((n+1).factorial : D ⧸ (pdSystem D.dividedPowers).level (n+1)) • δ.pdFiltration (n+1) = ⊥
  rw [← h.map_pdFiltration_eq rfl, ← map_natCast q, ← Ideal.map_pointwise_smul]
  exact Ideal.map_quotient_self _

local notation:max "cut[" i "]" =>
  etd330_cut PD[Prod.fst i] (OrderDual.ofDual (Prod.snd i))
local notation:max "pr[" i "]" => π[Prod.fst i,OrderDual.ofDual (Prod.snd i)]
local notation:max "poly[" i "]" => RingHom.comp (pr[i]) (j[Prod.fst i])
local notation:max "resid[" i "]" =>
  etd330_residue (i := Prod.fst i) (T := cut[i]) (etd330_cut_dp _ _)

private def etd330_test (i : Jₑ) : Test where
  B := cut[i]
  n := OrderDual.ofDual i.2
  bound := etd330_bound _ _
  a := (poly[i]).comp C
  x := sp[(resid[i]).choose] ≫ i.1.1.U.hom
  base_eq := by
    rw [Category.assoc, ← chartScalars_map, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => ((RingHom.congr_fun (resid[i]).choose_spec (C r)).trans
      (congrArg (resid[i]).choose (eval₂Hom_C _ _ _))).symm

private def etd330_univ (i : Jₑ) : etd330_Node (etd330_test i) where
  i := i
  le := le_rfl
  b := (resid[i]).choose
  w := rfl
  lift v := poly[i] (MvPolynomial.X v)
  eq v := (RingHom.congr_fun (resid[i]).choose_spec (MvPolynomial.X v)).trans
    (congrArg (resid[i]).choose (eval₂Hom_X' _ _ _))

private theorem etd330_id_ev (i : Jₑ) :
    etd330_ev (etd330_univ i) = RingHom.id Q[i] := by
  obtain ⟨hd,hc,hx⟩ := (etd330_value (etd330_univ i)).choose_spec
  have h := etd330_eval_ext (i := i.1) hd (etd330_cut_dp PD[i.1] (OrderDual.ofDual i.2)) hc hx
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact RingHom.congr_fun h x

private theorem etd330_point (a : etd330_Node T) :
    ∃ p : etd330_Map (etd330_test a.i) T, etd330_push p (etd330_univ a.i) = a := by
    let i := a.i
    let u := etd330_univ i
    have h : (etd330_test i).B.dividedPowers.IsDPMorphism T.B.dividedPowers (etd330_ev a) :=
      (DividedPowers.isDPMorphism_comp_iff_of_map _ (etd330_cut_dp _ _) _ _).mpr
        (etd330_value a).choose_spec.1
    have he : (etd330_red h).comp u.b = a.b := by
      apply RingHom.ext
      intro y
      obtain ⟨z,rfl⟩ := i.1.1.generates y
      suffices e : ((etd330_red h).comp u.b).comp (eval₂Hom (chartScalars f i.1.1.U)
          (Subtype.val : i.1.1.V → _)) = a.b.comp (eval₂Hom (chartScalars f i.1.1.U)
            (Subtype.val : i.1.1.V → _)) from RingHom.congr_fun e z
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply,eval₂Hom_C]
        erw [eval₂Hom_C]
        have base (v : etd330_Node T) : (red[T]).comp T.a =
            v.b.comp (chartScalars f v.i.1.1.U) := by
          apply_fun CommRingCat.ofHom
          · apply Spec.map_injective
            rw [CommRingCat.ofHom_comp (chartScalars f _), Spec.map_comp, chartScalars_map,
              ← Category.assoc, v.w, T.base_eq]
          · exact fun _ _ h => congrArg CommRingCat.Hom.hom h
        have hu := (RingHom.congr_fun (resid[i]).choose_spec (C r)).trans
          (congrArg (resid[i]).choose (eval₂Hom_C _ _ _))
        exact (congrArg (etd330_red h) hu.symm).trans
          ((congrArg (red[T]) ((etd330_value a).choose_spec.2.1 r)).trans (RingHom.congr_fun (base a) r))
      · intro v
        simp only [RingHom.comp_apply,eval₂Hom_X']
        erw [eval₂Hom_X']
        exact (congrArg (etd330_red h) (u.eq (0,v)).symm).trans
          ((congrArg (red[T]) ((etd330_value a).choose_spec.2.2 (0,v))).trans (a.eq (0,v)))
    have w : sp[etd330_red h] ≫ sp[u.b] ≫ i.1.1.U.hom = T.x := by
      erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
      exact a.w
    let p : etd330_Map (etd330_test i) T :=
      ⟨_,h,a.le,RingHom.ext (etd330_value a).choose_spec.2.1,w⟩
    refine ⟨p,?_⟩
    have ext {x y : etd330_Node T} (e : x.i = y.i) (b : HEq x.b y.b) (l : HEq x.lift y.lift) :
        x = y := by
      cases x; cases y; cases e; cases b; cases l; rfl
    exact ext rfl (heq_of_eq he) (heq_of_eq (funext (etd330_value a).choose_spec.2.2))

private theorem etd330_nil (T : Test) : T.B.ideal ≤ nilradical T.B := by
  intro x hx
  refine mem_nilradical.mpr ⟨T.n+1, ?_⟩
  rw [← T.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← T.bound]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (T.B.dividedPowers.dpow_mem_pdFiltration hx)

private theorem etd330_reslocal (T : Test) [IsLocalRing T.B] : IsLocalRing res[T] := by
  have h : T.B.ideal ≠ ⊤ := fun e => (IsLocalRing.maximalIdeal.isMaximal T.B).ne_top
    (top_unique (e ▸ ((etd330_nil T).trans
      (nilradical_le_prime (IsLocalRing.maximalIdeal T.B)))))
  have : Nontrivial res[T] := Ideal.Quotient.nontrivial_iff.mpr h
  exact IsLocalRing.of_surjective' (red[T]) Ideal.Quotient.mk_surjective

private theorem etd330_cover (T : Test) (s : Set T.B)
    (h : ∀ x : PrimeSpectrum res[T], ∃ V : Set (PrimeSpectrum res[T]), x ∈ V ∧ IsOpen V ∧
      ∀ r : T.B, Set.range (PrimeSpectrum.comap (etd330_red (etd330_inc T r).dp)) ⊆ V → r ∈ s) :
    Ideal.span s = ⊤ := by
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩ : x ∈ Set.range (PrimeSpectrum.comap (red[T])) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    exact (etd330_nil T).trans (nilradical_le_prime _)
  obtain ⟨V,hzV,ho,hV⟩ := h z
  obtain ⟨_, ⟨_, ⟨a,rfl⟩,rfl⟩,ha,hav⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hzV ho
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr : r ∈ s := by
    apply hV
    rintro _ ⟨y,rfl⟩
    apply hav
    intro hy
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy
      (IsUnit.map (red[etd330_loc T r])
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)))
  exact (le_iSup₂ (f := fun i (_ : i ∈ s) => PrimeSpectrum.basicOpen i) r hr)
    (show x ∈ PrimeSpectrum.basicOpen r from hz ▸ ha)

private structure etd330_Fact (T : Test) where
  Y : Et
  b : Y.U.left.unop →+* res[T]
  w : sp[b] ≫ Y.U.hom = T.x

private def etd330_base (a : etd330_Node T) : etd330_Fact T := ⟨a.i.1.1,a.b,a.w⟩

private structure etd330_Arr (a b : etd330_Fact T) where
  g : a.Y ⟶ b.Y
  w : b.b.comp g.base.left.unop.hom = a.b

private theorem etd330_mono {a b : Et} [Mono a.U.hom] (g h : a ⟶ b) : g = h := by
  apply PartII.Chapter2.Chart.Hom.ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact (cancel_mono a.U.hom).mp (g.base.w.trans h.base.w.symm)

variable (N : AllOrders.Normalized G) [Smooth f]
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "incl" => openToEtale f N

private theorem etd330_refine (Y Z : Et) {R : CommRingCat.{u}} (j : Spec R ⟶ Spec Y.U.left.unop)
    [IsOpenImmersion j] (k : Spec R ⟶ Spec Z.U.left.unop) (hk : k ≫ Z.U.hom = j ≫ Y.U.hom) :
    ∃ (W : Et) (g : Y ⟶ W) (h : Z ⟶ W) (e : Spec R ≅ Spec W.U.left.unop),
      e.hom ≫ Spec.map g.base.left.unop = j ∧ e.hom ≫ Spec.map h.base.left.unop = k := by
  classical
  have hY : Etale Y.U.hom := Y.U.prop
  let U := Scheme.AffineEtale.mk (R := R) (j ≫ Y.U.hom)
  let a : U ⟶ Y.U := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage j))
    trivial (by change Spec.map (Spec.preimage j) ≫ Y.U.hom = j ≫ Y.U.hom; rw [Spec.map_preimage])
  let b : U ⟶ Z.U := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage k))
    trivial (by change Spec.map (Spec.preimage k) ≫ Z.U.hom = _; rw [Spec.map_preimage]; exact hk)

  obtain ⟨V, hv⟩ : ∃ V : Finset U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop)) := by
    obtain ⟨L, hl⟩ := PartII.Chapter2.exists_chart (f := f) U
    exact hl ▸ (show ∃ V : Finset L.U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f L.U) (Subtype.val : V → L.U.left.unop)) from
        ⟨L.V, L.generates⟩)
  let V' := V ∪ (Y.V.image a.left.unop ∪ Z.V.image b.left.unop)
  have hV : V ⊆ V' := Finset.subset_union_left
  have hv' : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V' → U.left.unop)) := by
    intro y
    obtain ⟨z, rfl⟩ := hv y
    exact ⟨MvPolynomial.rename (fun v : V => (⟨v.1, hV v.2⟩ : V')) z,
      MvPolynomial.eval₂Hom_rename _ _ _ _⟩
  refine ⟨⟨U, V', hv'⟩, ⟨a, fun v hv => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))⟩,
    ⟨b, fun v hv => Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩, Iso.refl _, ?_, ?_⟩
  · exact (Category.id_comp (Spec.map (Spec.preimage j))).trans (Spec.map_preimage j)
  · exact (Category.id_comp (Spec.map (Spec.preimage k))).trans (Spec.map_preimage k)

private theorem etd330_fac {R D B : CommRingCat.{u}} (a : R ⟶ D) (b : R ⟶ B)
    (q : Spec B ⟶ Spec D) (e : q ≫ Spec.map a = Spec.map b) :
    (Spec.preimage q).hom.comp a.hom = b.hom := by
  apply congrArg CommRingCat.Hom.hom (a₁ := a ≫ Spec.preimage q)
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, e]

private theorem etd330_square [IsLocalRing res[T]] {a b c : etd330_Fact T}
    (g : etd330_Arr a b) (i : etd330_Arr a c) (hi : IsOpenImmersion (Spec.map i.g.base.left.unop)) :
    ∃ (d : etd330_Fact T) (j : etd330_Arr b d) (k : etd330_Arr c d),
      IsOpenImmersion (Spec.map j.g.base.left.unop) ∧ g.g ≫ j.g = i.g ≫ k.g := by
  let m := Spec.map i.g.base.left.unop
  let l := Spec.map g.g.base.left.unop
  have e : sp[b.b] ≫ l = sp[c.b] ≫ m := by
    rw [show l = sp[g.g.base.left.unop.hom] from rfl, show m = sp[i.g.base.left.unop.hom] from rfl,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, g.w, i.w]
  let z := IsLocalRing.closedPoint res[T]
  have hz : l (sp[b.b] z) ∈ Set.range m := ⟨sp[c.b] z, congrArg (fun t => t z) e.symm⟩
  obtain ⟨R,j,hj,hz',hs⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := l ⁻¹ᵁ m.opensRange) (x := sp[b.b] z) hz
  have h : Set.range (j ≫ l) ⊆ Set.range m := by
    rintro _ ⟨x,rfl⟩
    exact hs (Set.mem_range_self x)
  let k := IsOpenImmersion.lift m (j ≫ l) h
  have hk : k ≫ m = j ≫ l := IsOpenImmersion.lift_fac _ _ h
  have hw : k ≫ c.Y.U.hom = j ≫ b.Y.U.hom := by
    have he : m ≫ a.Y.U.hom = c.Y.U.hom := i.g.base.w.trans (Category.comp_id _)
    have he' : l ≫ a.Y.U.hom = b.Y.U.hom := g.g.base.w.trans (Category.comp_id _)
    rw [← he, ← Category.assoc, hk, Category.assoc, he']
  obtain ⟨W,u,v,t,hu,hv⟩ := etd330_refine b.Y c.Y j k hw
  have he : Spec.map u.base.left.unop ≫ l = Spec.map v.base.left.unop ≫ m := by
    apply (cancel_epi t.hom).mp
    rw [← Category.assoc,hu,← Category.assoc,hv,hk]
  have opu : IsOpenImmersion (Spec.map u.base.left.unop) := by
    rw [← (show t.inv ≫ j = Spec.map u.base.left.unop by rw [← hu, Iso.inv_hom_id_assoc])]
    infer_instance
  have sub : Set.range sp[b.b] ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map (sp[b.b]).continuous).mem_open
      j.isOpenEmbedding.isOpen_range hz'
  let q := IsOpenImmersion.lift j sp[b.b] sub ≫ t.hom
  have eq : q ≫ Spec.map u.base.left.unop = sp[b.b] := by
    rw [show q = _ ≫ _ from rfl, Category.assoc,hu,IsOpenImmersion.lift_fac]
  have eq' : q ≫ Spec.map v.base.left.unop = sp[c.b] := by
    apply (cancel_mono m).mp
    rw [Category.assoc, ← he, ← Category.assoc, eq,e]
  have w : sp[(Spec.preimage q).hom] ≫ W.U.hom = T.x := by
    have hw' : Spec.map u.base.left.unop ≫ b.Y.U.hom = W.U.hom := u.base.w.trans (Category.comp_id _)
    change Spec.map (Spec.preimage q) ≫ W.U.hom = _
    rw [Spec.map_preimage, ← hw', ← Category.assoc,eq,b.w]
  refine ⟨⟨W,_,w⟩, ⟨u,etd330_fac _ (CommRingCat.ofHom b.b) _ eq⟩,
    ⟨v,etd330_fac _ (CommRingCat.ofHom c.b) _ eq'⟩,opu,?_⟩
  apply PartII.Chapter2.Chart.Hom.ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact (Spec.map_comp g.g.base.left.unop u.base.left.unop).trans
    (he.trans (Spec.map_comp _ _).symm)


private structure etd330_Action (T : Test) where
  V : etd330_Node T → Type u
  m : ∀ {a b}, etd330_Step a b → V a ≃ V b
  sq : ∀ {a b c d} (i : etd330_Step a b) (j : etd330_Step a c) (k : etd330_Step b d)
    (l : etd330_Step c d), i.g ≫ k.g = j.g ≫ l.g → ∀ x, m k (m i x) = m l (m j x)

private def etd330_root (a : etd330_Fact T) : etd330_Node T where
  i := ((a.Y, .mk 0),OrderDual.toDual T.n)
  le := le_rfl
  b := a.b
  w := a.w
  lift v := (Ideal.Quotient.mk_surjective (a.b v.2.val)).choose
  eq _ := (Ideal.Quotient.mk_surjective _).choose_spec

private def etd330_horiz {a b : etd330_Fact T} (g : etd330_Arr a b) :
    etd330_Step (etd330_root a) (etd330_root b) where
  g := ((g.g,𝟙 _),𝟙 _)
  base := g.w
  eq v := congrArg (fun z : res[T] => (Ideal.Quotient.mk_surjective z).choose)
    (RingHom.congr_fun g.w v.2.val)

private def etd330_cone (a : etd330_Node T) : etd330_Node T where
  i := ((a.i.1.1, .mk (a.i.1.2.len+1)),OrderDual.toDual T.n)
  le := le_rfl
  b := a.b
  w := a.w
  lift v := Fin.cases ((etd330_root (etd330_base a)).lift (0,v.2))
    (fun k => a.lift (k,v.2)) v.1
  eq := by
    rintro ⟨k,v⟩
    refine Fin.cases ((etd330_root (etd330_base a)).eq (0,v)) (fun i => ?_) k
    exact a.eq (i,v)

private def etd330_left (a : etd330_Node T) : etd330_Step a (etd330_cone a) :=
  ⟨((𝟙 _,SimplexCategory.mkHom (Fin.succOrderEmb _).toOrderHom),homOfLE a.le),rfl,fun _ => rfl⟩

private def etd330_right (a : etd330_Node T) :
    etd330_Step (etd330_root (etd330_base a)) (etd330_cone a) :=
  ⟨((𝟙 _,SimplexCategory.const _ _ 0),𝟙 _),rfl,fun _ => rfl⟩

private theorem etd330_normalize (D : etd330_Action T)
    (v : ∀ a, D.V (etd330_root a))
    (h : ∀ {a b} (g : etd330_Arr a b), D.m (etd330_horiz g) (v a) = v b) :
    ∃ w : ∀ a, D.V a, (∀ {a b} (g : etd330_Step a b), D.m g (w a) = w b) ∧
      ∀ a, D.m (etd330_left a) (w a) = D.m (etd330_right a) (v (etd330_base a)) := by
  let w a := (D.m (etd330_left a)).symm (D.m (etd330_right a) (v (etd330_base a)))
  have hw (a) : D.m (etd330_left a) (w a) = _ := (D.m _).apply_symm_apply _
  refine ⟨w,?_,hw⟩
  intro a b g
  let u : etd330_Arr (etd330_base a) (etd330_base b) := ⟨g.g.1.1,g.base⟩
  let θ : (etd330_cone a).i.1.2 ⟶ (etd330_cone b).i.1.2 :=
    SimplexCategory.mkHom ⟨Fin.cases 0 (fun i => (g.g.1.2.toOrderHom i).succ), by
      intro i j
      refine Fin.cases (fun _ => Fin.zero_le _) (fun k => ?_) i
      refine Fin.cases (fun e => False.elim ((not_le_of_gt (Fin.succ_pos _)) e)) (fun l e => ?_) j
      exact Fin.succ_le_succ_iff.mpr (g.g.1.2.toOrderHom.monotone (Fin.succ_le_succ_iff.mp e))⟩
  have e : ∀ v, (etd330_cone b).lift (PartII.Chapter2.Chart.substitute g.g.1.1 θ v) =
      (etd330_cone a).lift v := by
    rintro ⟨i,v⟩
    exact Fin.cases ((etd330_horiz u).eq (0,v)) (fun k => g.eq (k,v)) i
  let r : etd330_Step (etd330_cone a) (etd330_cone b) := ⟨((g.g.1.1,θ),𝟙 _),g.base,e⟩
  apply (D.m (etd330_left b)).injective
  rw [D.sq g (etd330_left a) (etd330_left b) r (by
    apply Prod.ext
    · apply Prod.ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · rfl
    · exact Subsingleton.elim _ _), hw, hw, ← h u]
  exact D.sq _ (etd330_horiz u) r _ (by
    apply Prod.ext
    · apply Prod.ext
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · rfl
    · rfl) _


private def etd330_Open (N : AllOrders.Normalized G) (a : etd330_Fact T) : Prop :=
  ∃ c, (openToEtale f N).obj c = a.Y

private theorem etd330_open_mono {c : etd330_Fact T} (hc : etd330_Open N c) :
    Mono c.Y.U.hom := by
  obtain ⟨d,e⟩ := hc
  rw [← e]
  have := d.affine.isOpenImmersion_fromSpec
  exact inferInstanceAs (Mono d.affine.fromSpec)

private theorem etd330_range (d : OpC)
    (h : Set.range T.x ⊆ d.U) :
    ∃ c : etd330_Fact T, c.Y = (incl).obj d := by
  have := d.affine.isOpenImmersion_fromSpec
  let t := IsOpenImmersion.lift d.affine.fromSpec T.x (d.affine.range_fromSpec.symm ▸ h)
  refine ⟨⟨(incl).obj d,(Spec.preimage t).hom,?_⟩,rfl⟩
  change Spec.map (Spec.preimage t) ≫ d.affine.fromSpec = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

private theorem etd330_join (a : etd330_Fact T) :
    ∀ z : PrimeSpectrum res[T], ∃ V : Set (PrimeSpectrum res[T]), z ∈ V ∧ IsOpen V ∧
      ∀ (S : Test) (p : etd330_Map T S), Set.range (PrimeSpectrum.comap (etd330_red p.dp)) ⊆ V →
      ∃ c d : etd330_Fact S, etd330_Open N c ∧
        Nonempty (etd330_Arr ⟨a.Y,(etd330_red p.dp).comp a.b,by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, a.w, p.w]⟩ d) ∧
        Nonempty (etd330_Arr c d) := by
  intro z
  let y := sp[a.b] z
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (x := a.Y.U.hom y) (U := ⊤) trivial
  let B := completedCrystalSpace N f
  have : Smooth B.toBase := B.smooth
  obtain ⟨c,hc⟩ := diagonalChart_exists B.normalization (f := B.toBase) U ha
  obtain ⟨Z,g,v,hg,hy⟩ := etale_local_refinement f N a.Y c y (hc.symm ▸ hx)
  let j := Spec.map g.base.left.unop
  refine ⟨sp[a.b] ⁻¹' Set.range j,hy,j.isOpenEmbedding.isOpen_range.preimage (sp[a.b]).continuous,
    fun S p hp => ?_⟩
  let b := (etd330_red p.dp).comp a.b
  have hb : sp[b] ≫ a.Y.U.hom = S.x := by
    rw [show b = _ from rfl, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, a.w,p.w]
  have h : Set.range sp[b] ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [show b = _ from rfl, CommRingCat.ofHom_comp, Spec.map_comp]
    exact hp (Set.mem_range_self x)
  let q := IsOpenImmersion.lift j sp[b] h
  let d := Spec.preimage q
  have hd : Spec.map d ≫ Z.U.hom = S.x := by
    have e : j ≫ a.Y.U.hom = Z.U.hom := g.base.w.trans (Category.comp_id _)
    rw [show d = _ from rfl, Spec.map_preimage, ← e, ← Category.assoc,
      IsOpenImmersion.lift_fac, hb]
  have hw : sp[d.hom.comp v.base.left.unop.hom] ≫ ((incl).obj c).U.hom = S.x := by
    have e : Spec.map v.base.left.unop ≫ ((incl).obj c).U.hom = Z.U.hom :=
      v.base.w.trans (Category.comp_id _)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact (congrArg (fun u => Spec.map d ≫ u) e).trans hd
  exact ⟨⟨_,_,hw⟩,⟨Z,d.hom,hd⟩,⟨c,rfl⟩,⟨⟨g,etd330_fac _ (CommRingCat.ofHom b) q
    (IsOpenImmersion.lift_fac _ _ h)⟩⟩,⟨⟨v,rfl⟩⟩⟩

private theorem etd330_span [IsLocalRing res[T]] (a c : etd330_Fact T) (hc : etd330_Open N c) :
    ∃ (d : etd330_Fact T) (i : etd330_Arr a d) (_ : etd330_Arr c d),
      IsOpenImmersion (Spec.map i.g.base.left.unop) := by
  obtain ⟨u,hu⟩ := hc
  have := etd330_open_mono N (c := c) ⟨u,hu⟩
  let z := IsLocalRing.closedPoint res[T]
  have h : a.Y.U.hom (sp[a.b] z) ∈ u.U := by
    change (sp[a.b] ≫ a.Y.U.hom) z ∈ (u.U : Set X)
    rw [a.w, ← c.w, ← u.affine.range_fromSpec]
    have e : Set.range c.Y.U.hom = Set.range u.affine.fromSpec := by rw [← hu]; rfl
    rw [← e]
    exact Set.mem_range_self _
  obtain ⟨Z,g,v,hg,hy⟩ := etale_local_refinement f N a.Y u _ h
  let j := Spec.map g.base.left.unop
  have sub : Set.range sp[a.b] ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map (sp[a.b]).continuous).mem_open
      j.isOpenEmbedding.isOpen_range hy
  let q := IsOpenImmersion.lift j sp[a.b] sub
  let d := Spec.preimage q
  have hd : Spec.map d ≫ Z.U.hom = T.x := by
    have e : j ≫ a.Y.U.hom = Z.U.hom := g.base.w.trans (Category.comp_id _)
    rw [show d = _ from rfl, Spec.map_preimage, ← e, ← Category.assoc,
      IsOpenImmersion.lift_fac, a.w]
  let l : c.Y ⟶ Z := hu ▸ v
  refine ⟨⟨Z,d.hom,hd⟩,⟨g,etd330_fac _ (CommRingCat.ofHom a.b) q
    (IsOpenImmersion.lift_fac _ _ sub)⟩, ⟨l,?_⟩,hg⟩
  have e : Spec.map l.base.left.unop ≫ c.Y.U.hom = Z.U.hom := l.base.w.trans (Category.comp_id _)
  suffices hl : l.base.left.unop ≫ d = CommRingCat.ofHom c.b from congrArg CommRingCat.Hom.hom hl
  apply Spec.map_injective
  apply (cancel_mono c.Y.U.hom).mp
  rw [Spec.map_comp,Category.assoc,e,hd,c.w]


private theorem etd330_neighbour [IsLocalRing res[T]] (V : X.Opens)
    (h : T.x (IsLocalRing.closedPoint res[T]) ∈ V) :
    ∃ d : OpC, Set.range T.x ⊆ d.U ∧ d.U ≤ V := by
  obtain ⟨U,hU,hx,hs⟩ := exists_isAffineOpen_mem_and_subset h
  let B := completedCrystalSpace N f
  have : Smooth B.toBase := B.smooth
  obtain ⟨c,hc⟩ := diagonalChart_exists B.normalization (f := B.toBase) U hU
  refine ⟨c,?_,hc.symm ▸ hs⟩
  rw [hc]
  rintro _ ⟨z,rfl⟩
  exact ((IsLocalRing.specializes_closedPoint z).map T.x.continuous).mem_open U.isOpen hx

private theorem etd330_common [IsLocalRing res[T]] (a b : etd330_Fact T)
    (ha : etd330_Open N a) (hb : etd330_Open N b) :
    ∃ d, etd330_Open N d ∧ Nonempty (etd330_Arr a d) ∧ Nonempty (etd330_Arr b d) := by
  classical
  have hx (c : etd330_Fact T) (u : OpC) (e : (incl).obj u = c.Y) :
      T.x (IsLocalRing.closedPoint res[T]) ∈ u.U := by
    have he : Set.range c.Y.U.hom = (u.U : Set X) := by rw [← e]; exact u.affine.range_fromSpec
    change _ ∈ (u.U : Set X)
    rw [← he, ← c.w]
    exact Set.mem_range_self _
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  obtain ⟨E,hE,h⟩ := etd330_neighbour N (C.U ⊓ D.U) ⟨hx a C hC,hx b D hD⟩
  let A₁ : Γ(X, C.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_left)).op
  let A₂ : Γ(X, D.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_right)).op
  let V := E.V ∪ (C.V.image A₁ ∪ D.V.image A₂)
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective (eval₂Hom (openScalars (completedCrystalSpace N f).toBase E.U)
      (Subtype.val : V → Γ(X, E.U))) := by
    intro z
    obtain ⟨p,hp⟩ := E.generates z
    exact ⟨rename j p,(eval₂Hom_rename _ _ _ _).trans hp⟩
  let H : OpC := ⟨E.U,E.affine,V,hv⟩
  obtain ⟨d,hd⟩ := etd330_range N H hE
  have l (c : etd330_Fact T) (u : OpC) (e : (incl).obj u = c.Y) (hu : u.Refines H) :
      Nonempty (etd330_Arr c d) := by
    have := etd330_open_mono N (c := c) ⟨u,e⟩
    let g : c.Y ⟶ d.Y := by rw [hd, ← e]; exact (incl).map (homOfLE hu)
    refine ⟨⟨g,?_⟩⟩
    have he : Spec.map g.base.left.unop ≫ c.Y.U.hom = d.Y.U.hom := g.base.w.trans (Category.comp_id _)
    suffices hl : g.base.left.unop ≫ CommRingCat.ofHom d.b = CommRingCat.ofHom c.b from
      congrArg CommRingCat.Hom.hom hl
    apply Spec.map_injective
    apply (cancel_mono c.Y.U.hom).mp
    rw [Spec.map_comp,Category.assoc,he,d.w,c.w]
  refine ⟨d,⟨H,hd.symm⟩,l a C hC ⟨h.trans inf_le_left,?_⟩,l b D hD ⟨h.trans inf_le_right,?_⟩⟩
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem A₁ hv))
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem A₂ hv))

private theorem etd330_section [IsLocalRing res[T]] (D : etd330_Action T)
    (t : ∀ a, etd330_Open N (etd330_base a) → D.V a)
    (ht : ∀ {a b} (g : etd330_Step a b) ha hb, D.m g (t a ha) = t b hb) :
    ∃ w : ∀ a, D.V a, (∀ {a b} (g : etd330_Step a b), D.m g (w a) = w b) ∧
      ∀ a ha, w a = t a ha := by
  obtain ⟨u,hu,_⟩ := etd330_neighbour (T := T) N ⊤ trivial
  obtain ⟨c,hc⟩ := etd330_range N u hu
  have oc : etd330_Open N c := ⟨u,hc.symm⟩
  have := etd330_open_mono N oc
  choose d i j hi using fun a => etd330_span N a c oc
  let m {a b : etd330_Fact T} (g : etd330_Arr a b) := D.m (etd330_horiz g)
  let v a := (m (i a)).symm (m (j a) (t (etd330_root c) oc))
  have hv (a) : m (i a) (v a) = m (j a) (t (etd330_root c) oc) :=
    (m (i a)).apply_symm_apply _
  have sq {a b e l : etd330_Fact T} (p : etd330_Arr a b) (q : etd330_Arr a e)
      (r : etd330_Arr b l) (s : etd330_Arr e l) (h : p.g ≫ r.g = q.g ≫ s.g) (x) :
      m r (m p x) = m s (m q x) := D.sq (etd330_horiz p) (etd330_horiz q)
        (etd330_horiz r) (etd330_horiz s) (Prod.ext (Prod.ext h rfl) rfl) x
  have nat {a b} (g : etd330_Arr a b) : m g (v a) = v b := by
    obtain ⟨e,p,q,hp,he⟩ := etd330_square g (i a) (hi a)
    obtain ⟨l,r,s,_,hl⟩ := etd330_square p (i b) (hi b)
    apply (m p).injective
    apply (m r).injective
    rw [sq g _ _ _ he, hv, sq p _ _ _ hl, hv]
    let z : etd330_Arr c e := ⟨(j a).g ≫ q.g, by
      change (e.b.comp q.g.base.left.unop.hom).comp (j a).g.base.left.unop.hom = _
      rw [q.w,(j a).w]⟩
    have hid : etd330_Arr c c := ⟨𝟙 _,rfl⟩
    rw [sq (j a) hid q z (etd330_mono _ _), show m hid _ = _ from ht (etd330_horiz hid) oc oc]
    exact sq z (j b) r s (etd330_mono _ _) _
  have hv' (a : etd330_Fact T) (ha : etd330_Open N a) : v a = t (etd330_root a) ha := by
    have vc : v c = t (etd330_root c) oc := by
      apply (m (i c)).injective
      rw [hv]
      have he : j c = i c := by
        have ex {p q : etd330_Arr c (d c)} (h : p.g = q.g) : p = q := by
          cases p; cases q; congr
        exact ex (etd330_mono _ _)
      rw [he]
    obtain ⟨l,hl,⟨p⟩,⟨q⟩⟩ := etd330_common N a c ha oc
    apply (m p).injective
    rw [nat,← nat q,vc]
    exact (ht (etd330_horiz q) oc hl).trans (ht (etd330_horiz p) ha hl).symm
  obtain ⟨w,hw,e⟩ := etd330_normalize D v nat
  refine ⟨w,hw,fun a ha => (D.m (etd330_left a)).injective ?_⟩
  rw [e,hv' _ ha]
  exact (ht (etd330_right a) ha ha).trans (ht (etd330_left a) ha ha).symm


local notation "RingDiag" => etaleFactorialPD f
local notation "Sys" => ObjectProperty.FullSubcategory (FiniteCartesian (etaleFactorialPD f))
local notation "V₀" => Functor.prod (openSimplex f N) (𝟭 ℕᵒᵈ)

variable (M L : ObjectProperty.FullSubcategory (FiniteCartesian (etaleFactorialPD f)))
private def etd330_mod (i : Jₑ) : ModuleCat.{u} ((RingDiag).obj (idx[i])) := M.obj.obj (idx[i])
local notation:max "M₀[" m "," i "]" => etd330_mod m i
local notation:max "Val[" m "," a "]" =>
  Functor.obj (extendScalars (etd330_ev a)) M₀[m,etd330_Node.i a]
local notation:max "G₀[" m "," a "]" =>
  etd330_gen (etd330_ev a) M₀[m,etd330_Node.i a]

private theorem etd330_iso {a b : etd330_Node T} (g : etd330_Step a b) :
    ∃ e : Val[M,a] ≅ Val[M,b], ∀ x : M₀[M,a.i],
      e.hom (G₀[M,a] x) = G₀[M,b] (M.obj.map g.g.op.op x) := by
  have := M.property.2 g.g.op.op
  obtain ⟨e,he⟩ := comp_iso _ _ (etd330_ev a) (etd330_compat (etd330_id T) a b g.g g.eq)
    (asIso (chartPullback RingDiag M.obj g.g.op.op))
  exact ⟨e,fun x => (he x).trans (congrArg (G₀[M,b]) (chartPullback_one_tmul RingDiag M.obj _ x))⟩

local notation:max "E[" m "," g "]" => Exists.choose (etd330_iso m g)

private theorem etd330_sq {a b c d : etd330_Node T} (i : etd330_Step a b)
    (j : etd330_Step a c) (k : etd330_Step b d) (l : etd330_Step c d)
    (h : i.g ≫ k.g = j.g ≫ l.g) :
    E[M,i] ≪≫ E[M,k] = E[M,j] ≪≫ E[M,l] := by
  apply Iso.ext
  apply ext_gen (etd330_ev a)
  intro x
  change E[M,k].hom (E[M,i].hom (G₀[M,a] x)) = E[M,l].hom (E[M,j].hom (G₀[M,a] x))
  erw [(etd330_iso M i).choose_spec,(etd330_iso M j).choose_spec,
    (etd330_iso M k).choose_spec,(etd330_iso M l).choose_spec]
  exact congrArg (G₀[M,d]) (((M.obj.map_comp_apply i.g.op.op k.g.op.op x).symm.trans
    (M.obj.congr_map_apply (congrArg (fun g => Quiver.Hom.op (Quiver.Hom.op g)) h) x)).trans
      (M.obj.map_comp_apply j.g.op.op l.g.op.op x))

private def etd330_action (T : Test) : etd330_Action T where
  V a := Val[M,a] ⟶ Val[L,a]
  m g := Iso.homCongr E[M,g] E[L,g]
  sq i j k l h x := by
    change E[M,k].inv ≫ (E[M,i].inv ≫ x ≫ E[L,i].hom) ≫ E[L,k].hom =
      E[M,l].inv ≫ (E[M,j].inv ≫ x ≫ E[L,j].hom) ≫ E[L,l].hom
    have e := congrArg Iso.inv (etd330_sq M i j k l h)
    have e' := congrArg Iso.hom (etd330_sq L i j k l h)
    simp only [Iso.trans_inv,Iso.trans_hom] at e e'
    simp only [Category.assoc,e']
    rw [← Category.assoc, e, Category.assoc]

variable {M L}
private theorem etd330_linear {a b : etd330_Node T} (g : etd330_Step a b)
    {x : Val[M,a] ⟶ Val[L,a]} {y : Val[M,b] ⟶ Val[L,b]} :
    (etd330_action M L T).m g x = y ↔
      ∀ z : M₀[M,a.i], E[L,g].hom (x (G₀[M,a] z)) = y (G₀[M,b] (M.obj.map g.g.op.op z)) := by
  change E[M,g].inv ≫ x ≫ E[L,g].hom = y ↔ _
  rw [Iso.inv_comp_eq]
  constructor
  · intro h z
    rw [← (etd330_iso M g).choose_spec]
    exact congrArg (fun k => k (G₀[M,a] z)) h
  · intro h
    apply ext_gen (etd330_ev a)
    intro z
    exact (h z).trans (congrArg y ((etd330_iso M g).choose_spec z).symm)


local notation "Jₒ" => (DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f)) × SimplexCategory) × ℕᵒᵈ
variable (φ : (AdicComparison.res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).obj M ⟶
  (AdicComparison.res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).obj L)

include φ in
private theorem etd330_open_data :
    ∃ t : ∀ (i : Jₑ), i ∈ Set.range (V₀).obj → (M₀[M,i] ⟶ M₀[L,i]),
      (∀ {i j} (g : i ⟶ j) hi hj (x : M₀[M,i]),
        L.obj.map g.op.op (t i hi x) = t j hj (M.obj.map g.op.op x)) ∧
      ∀ i : Jₒ, t _ (Set.mem_range_self i) = φ.hom.app (idx[i]) := by
  have hf {i j : Jₒ} (g : (V₀).obj i ⟶ (V₀).obj j) : ∃ h, (V₀).map h = g := by
    obtain ⟨h,he⟩ := openToEtale_full f N g.1.1
    exact ⟨((h,g.1.2),g.2),Prod.ext (Prod.ext he rfl) rfl⟩
  have nat {i j : Jₒ} (g : (V₀).obj i ⟶ (V₀).obj j) (x : M₀[M,(V₀).obj i]) :
      L.obj.map g.op.op (φ.hom.app (idx[i]) x) =
        φ.hom.app (idx[j]) (M.obj.map g.op.op x) := by
    obtain ⟨h,rfl⟩ := hf g
    exact congrArg (fun k => k x) (φ.hom.naturality h.op.op).symm
  let P (i : Jₑ) := M₀[M,i] ⟶ M₀[L,i]
  have ex (i : Jₑ) (hi : i ∈ Set.range (V₀).obj) :
      ∃ z : P i, ∀ (j : Jₒ) (g : i ⟶ (V₀).obj j) (x : M₀[M,i]),
        L.obj.map g.op.op (z x) = φ.hom.app (idx[j]) (M.obj.map g.op.op x) := by
    obtain ⟨l,rfl⟩ := hi
    exact ⟨φ.hom.app (idx[l]),fun _ g x => nat g x⟩
  choose t ht using ex
  have eq (i : Jₒ) : t _ (Set.mem_range_self i) = φ.hom.app (idx[i]) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (L.obj.map_id_apply _ _).symm.trans ((ht _ _ i (𝟙 _) x).trans
      (congrArg (φ.hom.app (idx[i])) (M.obj.map_id_apply _ _)))
  refine ⟨t,?_,eq⟩
  rintro i _ g hi ⟨j,rfl⟩ x
  rw [eq]
  exact ht i hi j g x


private theorem etd330_mem (a : etd330_Node T) (h : etd330_Open N (etd330_base a)) :
    a.i ∈ Set.range (V₀).obj := by
  obtain ⟨c,e⟩ := h
  exact ⟨((c,a.i.1.2),a.i.2),Prod.ext (Prod.ext e rfl) rfl⟩

local notation:max "data[" i "," h "]" => Exists.choose (etd330_open_data N φ) i h

private theorem etd330_local (T : Test) (h : IsLocalRing T.B) :
    ∃ w : ∀ a : etd330_Node T, Val[M,a] ⟶ Val[L,a],
      (∀ {a b} (g : etd330_Step a b), (etd330_action M L T).m g (w a) = w b) ∧
      ∀ a (ha : etd330_Open N (etd330_base a)), w a =
        (extendScalars (etd330_ev a)).map (data[a.i,etd330_mem N a ha]) := by
  have := etd330_reslocal T
  apply etd330_section N (etd330_action M L T)
    (fun a ha => (extendScalars (etd330_ev a)).map (data[a.i,etd330_mem N a ha]))
  intro a b g ha hb
  apply (etd330_linear g).mpr
  intro z
  exact (congrArg E[L,g].hom (map_gen (etd330_ev a) (data[a.i,etd330_mem N a ha]) z)).trans
    (((etd330_iso L g).choose_spec _).trans ((congrArg (G₀[L,b])
      ((etd330_open_data N φ).choose_spec.1 g.g _ _ z)).trans (map_gen _ _ _).symm))


private def etd330_pstep {a b : etd330_Node T} (p : etd330_Map T S) (g : etd330_Step a b) :
    etd330_Step (etd330_push p a) (etd330_push p b) :=
  ⟨g.g,congrArg (RingHom.comp (etd330_red p.dp)) g.base,fun v => congrArg p.hom (g.eq v)⟩

private theorem etd330_post (M : Sys) (p : etd330_Map T S) (a : etd330_Node T) :
    ∃ l : ↑Val[M,a] →ₛₗ[p.hom] ↑Val[M,etd330_push p a],
      ∀ x, l (G₀[M,a] x) = G₀[M,etd330_push p a] x := by
  have h : p.hom.comp (etd330_ev a) = etd330_ev (etd330_push p a) := by
    have he := etd330_compat p a (etd330_push p a) (𝟙 a.i) (fun _ => rfl)
    erw [(RingDiag).map_id (idx[a.i])] at he
    exact he.symm
  exact (etd330_gen_bc (etd330_ev a) M₀[M,a.i] p.hom Val[M,etd330_push p a]
    (show M₀[M,a.i] →ₛₗ[p.hom.comp (etd330_ev a)] ↑Val[M,etd330_push p a] from
      ⟨(G₀[M,etd330_push p a]).toAddHom,fun r x =>
        ((G₀[M,etd330_push p a]).map_smulₛₗ r x).trans
          (congrArg (fun t : S.B => t • G₀[M,etd330_push p a] x) (RingHom.congr_fun h r).symm)⟩)).exists

local notation:max "post[" m "," p "," a "]" => Exists.choose (etd330_post m p a)
private theorem etd330_post_comm (M : Sys) (p : etd330_Map T S) {a b : etd330_Node T}
    (g : etd330_Step a b) (x : ↑Val[M,a]) :
    post[M,p,b] (E[M,g].hom x) = E[M,etd330_pstep p g].hom (post[M,p,a] x) := by
  suffices h : (post[M,p,b]).comp E[M,g].hom.hom =
      E[M,etd330_pstep p g].hom.hom.comp post[M,p,a] from LinearMap.congr_fun h x
  apply etd330_unique (etd330_gen_bc _ _)
  intro z
  exact (congrArg (fun y => post[M,p,b] y) ((etd330_iso M g).choose_spec z)).trans
    (((etd330_post M p b).choose_spec _).trans (((etd330_iso M (etd330_pstep p g)).choose_spec z).symm.trans
      (congrArg E[M,etd330_pstep p g].hom ((etd330_post M p a).choose_spec z).symm)))


local notation:max "localMap[" s "," h "," a "]" => Exists.choose (etd330_local N φ s h) a

private def etd330_matches (a : etd330_Node T) (x : Val[M,a] ⟶ Val[L,a]) : Prop :=
  ∀ (S : Test) (p : etd330_Map T S) (h : IsLocalRing S.B) (z : ↑Val[M,a]),
    post[L,p,a] (x z) = localMap[S,h,etd330_push p a] (post[M,p,a] z)

private theorem etd330_move {a b : etd330_Node T} (g : etd330_Step a b)
    (x : Val[M,a] ⟶ Val[L,a]) :
    etd330_matches N φ a x ↔ etd330_matches N φ b ((etd330_action M L T).m g x) := by
  let y : Val[M,b] ⟶ Val[L,b] := (etd330_action M L T).m g x
  have sq {U : Test} {u v : etd330_Node U} (i : etd330_Step u v)
      (z : Val[M,u] ⟶ Val[L,u]) (w : ↑Val[M,u]) :
      (show Val[M,v] ⟶ Val[L,v] from (etd330_action M L U).m i z) (E[M,i].hom w) =
        E[L,i].hom (z w) := by
    exact congrArg (fun k => k w) (E[M,i].hom_inv_id_assoc (z ≫ E[L,i].hom))
  have eq (S : Test) (p : etd330_Map T S) (h : IsLocalRing S.B) (z : ↑Val[M,a]) :
      post[L,p,b] (y (E[M,g].hom z)) =
          localMap[S,h,etd330_push p b] (post[M,p,b] (E[M,g].hom z)) ↔
        post[L,p,a] (x z) = localMap[S,h,etd330_push p a] (post[M,p,a] z) := by
    have hw := (etd330_local N φ S h).choose_spec.1 (etd330_pstep p g)
    rw [show y _ = _ from sq g x z, etd330_post_comm, etd330_post_comm, ← hw, sq]
    exact (ConcreteCategory.bijective_of_isIso E[L,etd330_pstep p g].hom).1.eq_iff
  constructor
  · intro hx S p h w
    obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso E[M,g].hom).2 w
    exact (eq S p h z).mpr (hx S p h z)
  · intro hy S p h z
    exact (eq S p h z).mp (hy S p h _)


private theorem etd330_locally (a : etd330_Node T) :
    Ideal.span {r : T.B | ∃ x, etd330_matches N φ (etd330_push (etd330_inc T r) a) x} = ⊤ := by
  have move {S : Test} {u v : etd330_Node S} (g : etd330_Step u v) :
      (∃ x, etd330_matches N φ u x) ↔ ∃ y, etd330_matches N φ v y :=
    ⟨fun ⟨x,hx⟩ => ⟨_,(etd330_move N φ g x).mp hx⟩, fun ⟨y,hy⟩ => by
      obtain ⟨x,rfl⟩ := ((etd330_action M L S).m g).surjective y
      exact ⟨x,(etd330_move N φ g x).mpr hy⟩⟩
  apply etd330_cover
  intro z
  obtain ⟨V,hz,ho,hV⟩ := etd330_join N (etd330_base a) z
  refine ⟨V,hz,ho,fun r hr => ?_⟩
  let u := etd330_push (etd330_inc T r) a
  obtain ⟨c,d,hc,⟨i⟩,⟨j⟩⟩ := hV _ (etd330_inc T r) hr
  apply (move (etd330_left u)).mpr
  apply (move (etd330_right u)).mp
  apply (move (etd330_horiz i)).mpr
  apply (move (etd330_horiz j)).mp
  let b := etd330_root c
  let t := data[b.i,etd330_mem N b hc]
  refine ⟨(extendScalars (etd330_ev b)).map t, fun S p h => ?_⟩
  rw [(etd330_local N φ S h).choose_spec.2 (etd330_push p b) hc]
  let l := (extendScalars (etd330_ev (etd330_push p b))).map t
  suffices e : (post[L,p,b]).comp ((extendScalars (etd330_ev b)).map t).hom =
      l.hom.comp post[M,p,b] from fun x => LinearMap.congr_fun e x
  apply etd330_unique (etd330_gen_bc _ _)
  intro x
  exact (congrArg (fun y => post[L,p,b] y) (map_gen (etd330_ev b) t x)).trans
    (((etd330_post L p b).choose_spec _).trans ((map_gen _ t x).symm.trans
      (congrArg l ((etd330_post M p b).choose_spec x).symm)))


local notation:max "univ[" i "," p "]" => etd330_push p (etd330_univ i)

private theorem etd330_basechange (M : Sys) (i : Jₑ) (p : etd330_Map (etd330_test i) S) :
    ∃ a : ↑(show ModuleCat.{u} (etd330_test i).B from M₀[M,i]) →ₛₗ[p.hom] ↑Val[M,univ[i,p]], etd330_BC (R := (etd330_test i).B) (P := M₀[M,i])
      (Q := Val[M,univ[i,p]]) a ∧ ∀ z, a z = G₀[M,univ[i,p]] z := by
  have e : etd330_ev (univ[i,p]) = p.hom := by
    have he := etd330_compat p (etd330_univ i) (univ[i,p]) (𝟙 i) (fun _ => rfl)
    erw [(RingDiag).map_id (idx[i]),etd330_id_ev] at he
    exact he
  generalize etd330_ev (univ[i,p]) = q at e ⊢
  subst q
  exact ⟨_,etd330_gen_bc p.hom (show ModuleCat.{u} (etd330_test i).B from M₀[M,i]),fun _ => rfl⟩

private theorem etd330_element (i : Jₑ) (x : M₀[M,i]) :
    ∃! y : M₀[L,i], ∀ (S : Test) (p : etd330_Map (etd330_test i) S) (h : IsLocalRing S.B),
      G₀[L,univ[i,p]] y = localMap[S,h,univ[i,p]] (G₀[M,univ[i,p]] x) := by
  let a (S : Test) (p : etd330_Map (etd330_test i) S) := (etd330_basechange L i p).choose
  have he (S : Test) (p : etd330_Map (etd330_test i) S) (y : M₀[L,i]) :
      a S p y = G₀[L,univ[i,p]] y := (etd330_basechange L i p).choose_spec.2 y
  simp_rw [← he]
  apply etd330_patch (T := etd330_test i) (P := M₀[L,i]) (L.property.1 (idx[i]))
    (fun S p => Val[L,univ[i,p]]) a (fun S p => (etd330_basechange L i p).choose_spec.1)
    (fun S p h => localMap[S,h,univ[i,p]] (G₀[M,univ[i,p]] x)) _
    (etd330_locally N φ (etd330_univ i))
  intro r t
  obtain ⟨y,hy⟩ := r.property
  refine ⟨y (G₀[M,univ[i,t]] x),fun S q h => ⟨post[L,q,univ[i,t]],fun z => ?_,?_⟩⟩
  · exact (congrArg (fun w => post[L,q,univ[i,t]] w) (he _ t z)).trans
      (((etd330_post L q (univ[i,t])).choose_spec z).trans (he _ (t ≫ₜ q) z).symm)
  · let b := etd330_push q (univ[i,t])
    refine (hy S q h _).trans ((congrArg (localMap[S,h,b])
      ((etd330_post M q (univ[i,t])).choose_spec x)).trans ?_)
    have he : b = univ[i,t ≫ₜ q] := by
      have e : b.b = (univ[i,t ≫ₜ q]).b := by
        have eq : etd330_red (t ≫ₜ q).dp = (etd330_red q.dp).comp (etd330_red t.dp) := by
          ext z
          rfl
        exact congrArg (fun u => RingHom.comp u (etd330_univ i).b) eq.symm
      have ext {a c : etd330_Node S} (e : a.i = c.i) (hb : HEq a.b c.b)
          (hl : HEq a.lift c.lift) : a = c := by
        cases a; cases c; cases e; cases hb; cases hl; rfl
      exact ext rfl (heq_of_eq e) HEq.rfl
    have ee : HEq (localMap[S,h,b]) (localMap[S,h,univ[i,t ≫ₜ q]]) :=
      by
        exact (show ∀ a c : etd330_Node S, a = c → HEq (localMap[S,h,a]) (localMap[S,h,c])
          from fun a c e => by cases e; rfl) _ _ he
    exact congrArg (fun z => z (G₀[M,b] x)) (eq_of_heq ee)


local notation:max "lifted[" i "," x "]" => Exists.choose (etd330_element N φ i x)
private def etd330_component (i : Jₑ) : M₀[M,i] ⟶ M₀[L,i] :=
  ofHom (X := M₀[M,i]) (Y := M₀[L,i])
    { toFun := fun x => lifted[i,x]
      map_add' := fun x y => by
        symm
        apply (etd330_element N φ i _).unique _ (etd330_element N φ i _).choose_spec.1
        intro S p h
        erw [map_add,map_add, (etd330_element N φ i x).choose_spec.1 S p h,
          (etd330_element N φ i y).choose_spec.1 S p h]
        exact (map_add (localMap[S,h,univ[i,p]]).hom _ _).symm
      map_smul' := fun r x => by
        symm
        apply (etd330_element N φ i _).unique _ (etd330_element N φ i _).choose_spec.1
        intro S p h
        let b := univ[i,p]
        exact ((G₀[L,b]).map_smulₛₗ r lifted[i,x]).trans
          ((congrArg (fun z : ↑Val[L,b] => etd330_ev b r • z)
            ((etd330_element N φ i x).choose_spec.1 S p h)).trans
          ((map_smul (localMap[S,h,b]).hom _ _).symm.trans
            (congrArg (localMap[S,h,b]) ((G₀[M,b]).map_smulₛₗ r x).symm))) }

private theorem etd330_any (h : IsLocalRing T.B) (a : etd330_Node T) :
    ∀ x : M₀[M,a.i], G₀[L,a] (etd330_component N φ a.i x) = localMap[T,h,a] (G₀[M,a] x) := by
  obtain ⟨p,e⟩ := etd330_point a
  exact Eq.mp (congrArg (fun b : etd330_Node T => ∀ x : M₀[M,b.i],
    G₀[L,b] (etd330_component N φ b.i x) = localMap[T,h,b] (G₀[M,b] x)) e)
    (fun x => (etd330_element N φ a.i x).choose_spec.1 T p h)


private def etd330_restrict (b : etd330_Node T) {i : Jₑ} (g : i ⟶ b.i) : etd330_Node T where
  i := i
  le := b.le.trans (leOfHom g.2)
  b := b.b.comp g.1.1.base.left.unop.hom
  w := by
    have e : Spec.map g.1.1.base.left.unop ≫ i.1.1.U.hom = b.i.1.1.U.hom :=
      g.1.1.base.w.trans (Category.comp_id _)
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    exact (congrArg (fun u => sp[b.b] ≫ u) e).trans b.w
  lift v := b.lift (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v)
  eq v := b.eq _

private theorem etd330_natural {i j : Jₑ} (g : i ⟶ j) (x : M₀[M,i]) :
    L.obj.map g.op.op (etd330_component N φ i x) =
      etd330_component N φ j (M.obj.map g.op.op x) := by
  apply (etd330_element N φ j (M.obj.map g.op.op x)).unique _
    (etd330_element N φ j _).choose_spec.1
  intro S p h
  let b := univ[j,p]
  let a := etd330_restrict b (i := i) g
  let t : etd330_Step a b := ⟨g,rfl,fun _ => rfl⟩
  have he := (etd330_linear (M := M) (L := L) t).mp
    ((etd330_local N φ S h).choose_spec.1 t) x
  exact ((etd330_iso L t).choose_spec (etd330_component N φ i x)).symm.trans
    ((congrArg E[L,t].hom (etd330_any N φ h a x)).trans he)


private theorem etd330_agree (i : Jₒ) :
    etd330_component N φ ((V₀).obj i) = φ.hom.app (idx[i]) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  symm
  apply (etd330_element N φ ((V₀).obj i) x).unique _ (etd330_element N φ _ _).choose_spec.1
  intro S p h
  have ha : etd330_Open N (etd330_base (univ[(V₀).obj i,p])) := ⟨i.1.1,rfl⟩
  rw [(etd330_local N φ S h).choose_spec.2 _ ha]
  have he := (etd330_open_data N φ).choose_spec.2 i
  exact (congrArg (fun g => G₀[L,univ[(V₀).obj i,p]] (g x)) he.symm).trans
    (map_gen _ _ _).symm

public section

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Every morphism of the
systems restricted to affine opens extends over the original étale charts,
compatibly with simplex substitutions and all positive factorial orders. -/
theorem etaleFactorialRes_full (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : AllOrders.Normalized G) [Smooth f] :
    (AdicComparison.res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).Full := by
  constructor
  intro M L φ
  refine ⟨ObjectProperty.homMk { app := fun i => etd330_component N φ i.unop.unop,
                                  naturality := ?_ },?_⟩
  · intro i j g
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (etd330_natural N φ g.unop.unop x).symm
  · apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    exact fun i => etd330_agree N φ i.unop.unop

variable (f)

private theorem etd330_transfer :
    (res (openSimplex f N).op (etaleCompletedPD f)).Full ∧
    (res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).Faithful := by
  let V := (openSimplex f N).op.op
  let W := ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op.op
  let p := etaleProjection f
  let q := Functor.whiskerLeft W p
  let S := etaleCompletedPD f
  let T := etaleFactorialPD f
  let L := (CategoryTheory.Prod.fst (Iₑ) ℕᵒᵈ).op.op
  let K := (CategoryTheory.Prod.fst
    (DiagonalChart (completedCrystalSpace N f).toBase × SimplexCategory) ℕᵒᵈ).op.op
  let G := changeSystem L (R := S) (W := T) p
  let H := changeSystem K (R := V ⋙ S) (W := W ⋙ T) q
  let U := res (openSimplex f N).op S
  let Z := res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op T
  have hG : G.IsEquivalence := etaleProjection_isEquivalence f (𝟭 _)
  have hH : H.IsEquivalence := etaleProjection_isEquivalence f (openSimplex f N)
  obtain ⟨a⟩ := change_comp V (R := S) (W := V ⋙ S) (𝟙 _) K (T := W ⋙ T) q q (fun _ => rfl)
  obtain ⟨b⟩ := change_res (openSimplex f N).op S (𝟭 _) (S := S) (𝟙 _)
  let c := Functor.isoWhiskerRight (change_id S).some U
  let e : G ⋙ Z ≅ U ⋙ H :=
    (change_res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op T L p).some ≪≫
      a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  have : Z.Full := etaleFactorialRes_full f N
  have : U.Faithful := etaleRes_faithful f N
  have h : (G ⋙ Z).Faithful := Functor.Faithful.of_iso e.symm
  refine ⟨Functor.Full.of_comp_faithful_iso e.symm, Functor.faithful_of_comp_essSurj Z G ?_⟩
  intro X Y g h e
  obtain ⟨g,rfl⟩ := G.map_surjective g
  obtain ⟨h,rfl⟩ := G.map_surjective h
  exact congrArg G.map ((G ⋙ Z).map_injective e)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The restriction on the
completed diagonals is full, without an effectivity hypothesis. -/
theorem etaleRes_full : (res (openSimplex f N).op (etaleCompletedPD f)).Full :=
  (etd330_transfer f N).1

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Restriction to open
presentations detects equality of morphisms at positive factorial orders. -/
theorem etaleFactorialRes_faithful :
    (res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).Faithful :=
  (etd330_transfer f N).2

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Effectivity of objects
at positive orders suffices for descent on completed diagonals. -/
theorem etaleRes_isEquivalence_iff_factorial_essSurj :
    (res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence ↔
    (res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).EssSurj := by
  rw [etaleRes_isEquivalence_iff_factorial]
  constructor
  · intro h
    infer_instance
  · intro h
    have := etaleFactorialRes_faithful f N
    have := etaleFactorialRes_full f N
    exact {}

variable (D : AdicCharts (completedCrystalSpace N f))
local notation "FstPD" => (Functor.op (Functor.op (adicFirst (completedCrystalSpace N f))) ⋙ AdicCharts.rings D)
local notation "Rest" => (Functor.op (Functor.op (openSimplex f N)) ⋙ etaleCompletedPD f)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Evaluation on the special
fibre is full on the entire étale diagram. -/
theorem etaleEvaluation_full (hc : G.IsICrystalline) :
    (etaleEvaluation f N D hc).Full := by
  let E := (openPDComparison f N D).symm
  let V := res (openSimplex f N).op (etaleCompletedPD f)
  let H := changeSystem (𝟭 _) (R := Rest) (W := FstPD) E.hom
  have hH : H.IsEquivalence := change_iso E
  have hV : V.Full := etaleRes_full f N
  obtain ⟨a⟩ := change_comp (openSimplex f N).op.op (R := etaleCompletedPD f) (W := Rest)
    (𝟙 (Rest)) (𝟭 _) (T := FstPD) E.hom E.hom (fun _ => rfl)
  obtain ⟨b⟩ := change_res (openSimplex f N).op (etaleCompletedPD f)
    (𝟭 _) (S := etaleCompletedPD f) (𝟙 _)
  let c := Functor.isoWhiskerRight (change_id (etaleCompletedPD f)).some V
  let e : etaleToOpen N f D ≅ V ⋙ H := a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  have hVH : (V ⋙ H).Full := by
    constructor
    intro M L g
    obtain ⟨g,rfl⟩ := H.map_surjective (X := V.obj M) (Y := V.obj L) g
    obtain ⟨g,rfl⟩ := V.map_surjective g
    exact ⟨g,rfl⟩
  have : (etaleToOpen N f D).Full := @Functor.Full.of_iso _ _ _ _ _ _ hVH e.symm
  let L := (uncompletedBundleEquivalence N f).trans
    (uncompletedTaylorModel N f hc D).equivalence
  exact inferInstanceAs (etaleToOpen N f D ⋙ L.inverse).Full

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Between any two identified
lifts of the same bundle with connection there exists a unique isomorphism
over the identity on that bundle. -/
theorem etale_taylorFibre_iso_unique (hc : G.IsICrystalline)
    {T T' : EtaleStratified N f} {M : UncompletedTaylorBundle N f}
    (a : (etaleEvaluation f N D hc).obj T ≅ M)
    (b : (etaleEvaluation f N D hc).obj T' ≅ M) :
    ∃! e : T ≅ T', (etaleEvaluation f N D hc).map e.hom ≫ b.hom = a.hom := by
  let V := etaleEvaluation f N D hc
  have : V.Full := etaleEvaluation_full f N D hc
  have : V.Faithful := etaleEvaluation_faithful f N D hc
  let u := a ≪≫ b.symm
  refine ⟨V.preimageIso u, ?_, fun z hz => ?_⟩
  · exact (Iso.eq_comp_inv b).mp (V.map_preimage u.hom)
  · apply Iso.ext
    apply V.map_injective
    exact ((Iso.eq_comp_inv b).mpr hz).trans (V.map_preimage u.hom).symm

end
end Tests

open Polynomial in
/-- Paper: Complete Example II.1.2.2.1, p. 141 and Theorem II.3.4.1.3,
p. 183. On the affine line over the incomplete cyclotomic prism, the two
proper basic opens cover. Evaluation is full and the compatible unit at
all factorial orders has a unique automorphism over its evaluation. -/
public theorem etale_taylorDescent_witness :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      (∀ n, G.J n = Ideal.span {cyclotomic n ℤ}) ∧
      G.I = Ideal.span {X - 1} ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (hc : G.IsICrystalline)
        (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
      let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
        Spec.map e.toCommRingCatIso.hom
      ∃ hg : Smooth g,
        letI := hg
        ∃ (D : AdicCharts (completedCrystalSpace N g))
          (c d : DiagonalChart (completedCrystalSpace N g).toBase),
          c.U = PrimeSpectrum.basicOpen (X : Polynomial ℤ) ∧
          d.U = PrimeSpectrum.basicOpen (1 - X : Polynomial ℤ) ∧
          c.U ≠ ⊤ ∧ d.U ≠ ⊤ ∧ c.U ⊔ d.U = ⊤ ∧ (etaleEvaluation g N D hc).Full ∧
          let p := changeSystem (CategoryTheory.Prod.fst
            (PartII.Chapter2.Chart g × SimplexCategory) ℕᵒᵈ).op.op (etaleProjection g)
          ∃ T : EtaleStratified N g,
            Nonempty (p.obj T ≅ (⟨_, finiteCartesian_unit (etaleFactorialPD g)⟩)) ∧
            ∃! i : T ≅ T, (etaleEvaluation g N D hc).map i.hom = 𝟙 _ := by
  obtain ⟨G,hJ,hI,hi,N,hc,e,hg,D,c,d,hc',hd,h₁,h₂,h₃,_⟩ := etale_taylorBridge_witness
  exact ⟨G,hJ,hI,hi,N,hc,e,hg,D,c,d,hc',hd,h₁,h₂,h₃,etaleEvaluation_full _ N D hc,
    etale_taylorFibre_unit_witness _ N D hc⟩

end Masullo.ADIV.CompletionBridge
