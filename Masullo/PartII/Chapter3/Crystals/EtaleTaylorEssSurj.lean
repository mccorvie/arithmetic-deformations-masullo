module

public import Masullo.PartII.Chapter3.Crystals.EtaleTaylorDescent
import Masullo.PartII.Chapter3.Crystals.EtaleTaylorEssSurj_Imports

/-! # Effective descent on factorial PD diagonals

The tests and scalar patching argument below are adapted from the private
construction in EtaleTaylorDescent. Here the nodes use only open charts.
A test has a bounded factorial PD ideal and a map from its reduction to X.
A node presents that map in an affine open and lifts the generators.
We compare nodes using the simplex operators, then glue finite projectives
over a finite principal cover of each test. Evaluating on the universal
tests gives the extension, including its maps for arbitrary étale arrows.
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

private structure etes335_Test (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  B : DividedPowerRing.{u}
  n : ℕ
  bound : (pdSystem B.dividedPowers).level (n+1) = ⊥
  a : A ⧸ G.I →+* B
  x : Spec (CommRingCat.of (B ⧸ B.ideal)) ⟶ X
  base_eq : x ≫ f = sp[(Ideal.Quotient.mk B.ideal).comp a]

local notation "Test" => etes335_Test f
variable {T S U : etes335_Test f}
local notation:max "res[" t "]" => ((etes335_Test.B t) ⧸ (DividedPowerRing.ideal (etes335_Test.B t)))
local notation:max "red[" t "]" => Ideal.Quotient.mk (DividedPowerRing.ideal (etes335_Test.B t))

private def etes335_red {B D : DividedPowerRing.{u}} {g : B →+* D}
    (h : B.dividedPowers.IsDPMorphism D.dividedPowers g) : B ⧸ B.ideal →+* D ⧸ D.ideal :=
  Ideal.quotientMap _ g (Ideal.map_le_iff_le_comap.mp h.ideal_comp)

private structure etes335_Map (T S : etes335_Test f) where
  hom : T.B →+* S.B
  dp : T.B.dividedPowers.IsDPMorphism S.B.dividedPowers hom
  le : S.n ≤ T.n
  scal : hom.comp T.a = S.a
  w : sp[etes335_red dp] ≫ T.x = S.x

private theorem etes335_ext {p q : etes335_Map T S} (h : p.hom = q.hom) : p = q := by
  cases p
  cases q
  simp only at h
  cases h
  rfl

private def etes335_comp (p : etes335_Map T S) (q : etes335_Map S U) : etes335_Map T U where
  hom := q.hom.comp p.hom
  dp := q.dp.comp _ p.dp
  le := q.le.trans p.le
  scal := by rw [RingHom.comp_assoc, p.scal, q.scal]
  w := by
    have h : etes335_red (q.dp.comp _ p.dp) = (etes335_red q.dp).comp (etes335_red p.dp) := by
      ext x
      rfl
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, p.w, q.w]

private def etes335_id (T : Test) : etes335_Map T T where
  hom := RingHom.id _
  dp := (DividedPowers.DPMorphism.id _).isDPMorphism
  le := le_rfl
  scal := rfl
  w := by
    have h : etes335_red (B := T.B) (D := T.B) (g := RingHom.id _) (DividedPowers.DPMorphism.id T.B.dividedPowers).isDPMorphism =
        RingHom.id _ := by ext x; rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

local infixr:80 " ≫ₜ " => etes335_comp

private def etes335_loc (T : Test) (r : T.B) : Test :=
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
    x := sp[etes335_red (B := T.B) (D := DividedPowerRing.of L _ δ) h] ≫ T.x
    base_eq := by
      rw [Category.assoc, T.base_eq, ← Spec.map_comp]
      rfl }

private def etes335_inc (T : Test) (r : T.B) : etes335_Map T (etes335_loc T r) :=
  ⟨_, T.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers r) (Localization.Away r),
    le_rfl, rfl, rfl⟩

private theorem etes335_lift (p : etes335_Map T S) (r : T.B) (h : IsUnit (p.hom r)) :
    ∃ q : etes335_Map (etes335_loc T r) S, etes335_inc T r ≫ₜ q = p := by
  let L := Localization.Away r
  let b : L →+* S.B := IsLocalization.Away.lift r h
  have e : b.comp (algebraMap T.B L) = p.hom := RingHom.ext (IsLocalization.Away.lift_eq r h)
  have d : (etes335_loc T r).B.dividedPowers.IsDPMorphism S.B.dividedPowers b :=
    (T.B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers r) L _ b).mpr
      (e.symm ▸ p.dp)
  refine ⟨⟨b, d, p.le, ?_, ?_⟩, etes335_ext e⟩
  · exact (congrArg (fun g => RingHom.comp g T.a) e).trans p.scal
  · change sp[etes335_red (B := (etes335_loc T r).B) (D := S.B) d] ≫
      sp[etes335_red (etes335_inc T r).dp] ≫ T.x = _
    rw [← Category.assoc, ← Spec.map_comp, ← p.w]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    exact congrArg (red[S]) (RingHom.congr_fun e x)

private theorem etes335_localize (T : Test) (P : Ideal T.B) [P.IsPrime] :
    ∃ (S : Test) (p : etes335_Map T S), IsLocalRing S.B ∧
      ∀ x : T.B, p.hom x = 0 → algebraMap T.B (Localization.AtPrime P) x = 0 := by
  let L := Localization.AtPrime P
  let δ := T.B.dividedPowers.mapOfIsLocalization P.primeCompl L
  let h := T.B.dividedPowers.isDPMorphism_mapOfIsLocalization P.primeCompl L
  let D := DividedPowerRing.of L _ δ
  refine ⟨⟨D, T.n, ?_, (algebraMap T.B L).comp T.a,
    sp[etes335_red (B := T.B) (D := D) h] ≫ T.x, ?_⟩,
    ⟨_, h, le_rfl, rfl, rfl⟩, (inferInstance : IsLocalRing L), fun _ h => h⟩
  · change ((T.n+1).factorial : L) • δ.pdFiltration (T.n+1) = ⊥
    rw [← h.map_pdFiltration_eq rfl, ← map_natCast (algebraMap T.B L),
      ← Ideal.map_pointwise_smul]
    exact (congrArg (Ideal.map (algebraMap T.B L)) T.bound).trans Ideal.map_bot
  · rw [Category.assoc, T.base_eq, ← Spec.map_comp]
    rfl

private theorem etes335_sep {x y : T.B}
    (h : ∀ (S : Test) (p : etes335_Map T S), IsLocalRing S.B → p.hom x = p.hom y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro P hP
  have : P.IsPrime := hP.isPrime
  obtain ⟨S,p,hS,hp⟩ := etes335_localize T P
  apply hp
  rw [map_sub, h S p hS, sub_self]

private theorem etes335_factor (p : etes335_Map T S) (r : T.B) (h : IsUnit (p.hom r))
    (b : Localization.Away r →+* S.B) (hb : ∀ x, b (algebraMap T.B _ x) = p.hom x) :
    ∃ q : etes335_Map (etes335_loc T r) S, etes335_inc T r ≫ₜ q = p ∧ q.hom = b := by
  obtain ⟨q,hq⟩ := etes335_lift p r h
  refine ⟨q,hq,?_⟩
  apply IsLocalization.ringHom_ext (S := Localization.Away r) (Submonoid.powers r)
  exact RingHom.ext fun x => (congrArg (fun k => etes335_Map.hom k x) hq).trans (hb x).symm

private theorem etes335_scalar (T : Test)
    (v : ∀ (S : Test) (_ : etes335_Map T S), IsLocalRing S.B → S.B)
    (s : Set T.B) (hs : Ideal.span s = ⊤)
    (hv : ∀ r : s, ∃ x : Localization.Away r.val, ∀ (S : Test)
      (q : etes335_Map (etes335_loc T r.val) S) (h : IsLocalRing S.B),
      q.hom x = v S (etes335_inc T r.val ≫ₜ q) h) :
    ∃ x : T.B, ∀ (S : Test) (p : etes335_Map T S) (h : IsLocalRing S.B), p.hom x = v S p h := by
  choose x hx using hv
  obtain ⟨z,hz,_⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs x
    (by
      intro a b
      let U := etes335_loc T (a.val * b.val)
      let p := etes335_inc T (a.val * b.val)
      have hu : IsUnit (p.hom a.val * p.hom b.val) := by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a.val*b.val)) (a.val*b.val)
      obtain ⟨l,hl,el⟩ := etes335_factor p a.val (isUnit_of_mul_isUnit_left hu)
        (IsLocalization.Away.awayToAwayRight (P := Localization.Away (a.val*b.val)) a.val b.val)
        (IsLocalization.Away.awayToAwayRight_eq (P := Localization.Away (a.val*b.val)) _ _)
      obtain ⟨r,hr,er⟩ := etes335_factor p b.val (isUnit_of_mul_isUnit_right hu)
        (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a.val*b.val)) b.val a.val)
        (IsLocalization.Away.awayToAwayLeft_eq (P := Localization.Away (a.val*b.val)) _ _)
      rw [← el, ← er]
      apply etes335_sep (T := U)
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
  obtain ⟨q,rfl⟩ := etes335_lift p r hu
  exact (congrArg q.hom (hz ⟨r,hr⟩)).trans (hx ⟨r,hr⟩ S q h)

/- The universal property of extension of scalars in semilinear form
keeps the base ring explicit when several different ring maps occur. -/
section Base
variable {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
  {P : ModuleCat.{u} R} {Q : ModuleCat.{u} B} {L : ModuleCat.{u} D}
  {g : R →+* B} {l : B →+* D}

private def etes335_BC (a : P →ₛₗ[g] Q) : Prop :=
  ∀ {E : Type u} [CommRing E] (h : B →+* E) (W : ModuleCat.{u} E) (t : P →ₛₗ[h.comp g] W),
    ∃! b : Q →ₛₗ[h] W, ∀ x, b (a x) = t x

private def etes335_gen (g : R →+* B) (P : ModuleCat.{u} R) :
    P →ₛₗ[g] (extendScalars g).obj P where
  toFun := fun x => gen g x
  map_add' := map_add ((extendRestrictScalarsAdj g).unit.app P).hom
  map_smul' := fun r x => map_smul ((extendRestrictScalarsAdj g).unit.app P).hom r x

private theorem etes335_gen_bc (g : R →+* B) (P : ModuleCat.{u} R) : etes335_BC (etes335_gen g P) := by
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

private theorem etes335_unique {a : P →ₛₗ[g] Q} (ha : etes335_BC a)
    {b c : Q →ₛₗ[l] L} (h : ∀ x, b (a x) = c (a x)) : b = c := by
  have : RingHomCompTriple g l (l.comp g) := ⟨rfl⟩
  exact (ha l L (show P →ₛₗ[l.comp g] L from b.comp a)).unique (fun _ => rfl) (fun x => (h x).symm)

private theorem etes335_iso_bc {a : P →ₛₗ[g] Q} (e : (extendScalars g).obj P ≅ Q)
    (he : ∀ x, e.hom (gen g x) = a x) : etes335_BC a := by
  intro E _ h W t
  obtain ⟨b,hb,_⟩ := etes335_gen_bc g P h W t
  refine ⟨b.comp e.inv.hom, fun x => ?_, fun c hc => ?_⟩
  · rw [LinearMap.comp_apply, ← he]
    exact (congrArg b (show e.inv (e.hom (gen g x)) = gen g x from
      congrArg (fun k => k (gen g x)) e.hom_inv_id)).trans (hb x)
  · have hcb : c.comp e.hom.hom = b := etes335_unique (etes335_gen_bc g P) (fun x =>
      (congrArg c (he x)).trans ((hc x).trans (hb x).symm))
    rw [← hcb, LinearMap.comp_assoc]
    exact LinearMap.ext fun x => congrArg c
      (congrArg (fun k => k x) e.inv_hom_id.symm)

private theorem etes335_bc_comp {a : P →ₛₗ[g] Q} {b : Q →ₛₗ[l] L}
    (ha : etes335_BC a) (hb : etes335_BC b) {k : R →+* D} (e : l.comp g = k)
    {c : P →ₛₗ[k] L} (h : ∀ x, b (a x) = c x) : etes335_BC c := by
  subst k
  intro E _ u W t
  obtain ⟨m,hm,um⟩ := ha (u.comp l) W t
  obtain ⟨n,hn,un⟩ := hb u W m
  refine ⟨n,fun x => by rw [← h,hn,hm],fun z hz => un z ?_⟩
  have : RingHomCompTriple l u (u.comp l) := ⟨rfl⟩
  have he : z.comp b = m := um _ (fun x => (congrArg z (h x)).trans (hz x))
  exact LinearMap.congr_fun he

private theorem etes335_bc_cancel {a : P →ₛₗ[g] Q} {b : Q →ₛₗ[l] L}
    (ha : etes335_BC a) {k : R →+* D} (e : l.comp g = k)
    {c : P →ₛₗ[k] L} (hc : etes335_BC c) (h : ∀ x, b (a x) = c x) : etes335_BC b := by
  subst k
  intro E _ u W t
  have : RingHomCompTriple g (u.comp l) (u.comp (l.comp g)) := ⟨rfl⟩
  have : RingHomCompTriple l u (u.comp l) := ⟨rfl⟩
  obtain ⟨n,hn,un⟩ := hc u W (t.comp a)
  refine ⟨n,LinearMap.congr_fun (show n.comp b = t from etes335_unique ha
    (fun x => (congrArg n (h x)).trans (hn x))), fun z hz => un z ?_⟩
  exact fun x => (congrArg z (h x).symm).trans (hz _)

private theorem etes335_bc_iso {a : P →ₛₗ[g] Q} (ha : etes335_BC a)
    {m : (extendScalars g).obj P ⟶ Q} (hm : ∀ x, m (gen g x) = a x) : IsIso m := by
  obtain ⟨n,hn,_⟩ := ha (RingHom.id B) ((extendScalars g).obj P) (etes335_gen g P)
  refine ⟨ofHom (X := Q) (Y := (extendScalars g).obj P) n,?_,?_⟩
  · apply ext_gen g
    exact fun x => (congrArg n (hm x)).trans (hn x)
  · apply ModuleCat.hom_ext
    apply etes335_unique ha
    exact fun x => (congrArg m (hn x)).trans (hm x)

private theorem etes335_coord {a : P →ₛₗ[g] Q} (ha : etes335_BC a) (d : P →ₗ[R] R) :
    ∃ b : Q →ₗ[B] B, ∀ x, b (a x) = g (d x) := by
  let t : P →ₛₗ[(RingHom.id B).comp g] B :=
    ⟨g.toAddMonoidHom.toAddHom.comp d.toAddHom, fun r x => by
      change g (d (r • x)) = g r * g (d x)
      rw [map_smul, smul_eq_mul, map_mul]⟩
  exact (ha (RingHom.id B) (ModuleCat.of B B) t).exists

private theorem etes335_frame {a : P →ₛₗ[g] Q} (ha : etes335_BC a)
    {n : ℕ} (b : Fin n → P) (d : Fin n → P →ₗ[R] R)
    (e : Fin n → Q →ₗ[B] B) (he : ∀ i x, e i (a x) = g (d i x))
    (hd : ∀ x, ∑ i, d i x • b i = x) (y : Q) :
    ∑ i, e i y • a (b i) = y := by
  let m : Q →ₗ[B] Q := ∑ i, (e i).smulRight (a (b i))
  have hm : m = LinearMap.id := by
    apply etes335_unique (l := RingHom.id B) ha
    intro x
    change m (a x) = a x
    simp only [m, LinearMap.sum_apply, LinearMap.smulRight_apply, he, ← a.map_smulₛₗ,
      ← map_sum, hd]
  simpa only [m, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
    using LinearMap.congr_fun hm y

private def etes335_lin [Algebra R B] (a : P →ₛₗ[algebraMap R B] Q) :
    P →ₗ[R] (restrictScalars (algebraMap R B)).obj Q :=
  ⟨a.toAddHom,fun r x => a.map_smulₛₗ r x⟩

private theorem etes335_loc_bc [Algebra R B] (s : Submonoid R) [IsLocalization s B]
    {a : P →ₛₗ[algebraMap R B] Q} (h : etes335_BC a) :
    IsLocalizedModule s (etes335_lin (P := P) (Q := Q) a) := by
  let : Module R Q := Module.compHom Q (algebraMap R B)
  let : IsScalarTower R B Q := ⟨fun x y z => by
    change (x • y) • z = algebraMap R B x • y • z
    rw [Algebra.smul_def,mul_smul]⟩
  let b : P →ₗ[R] Q := etes335_lin (P := P) (Q := Q) a
  change IsLocalizedModule s b
  rw [isLocalizedModule_iff_isBaseChange s B]
  apply IsBaseChange.of_lift_unique
  intro W _ _ _ _ t
  let := Module.addCommMonoidToAddCommGroup B (M := W)
  let u : P →ₛₗ[(RingHom.id B).comp (algebraMap R B)] W :=
    ⟨t.toAddHom,fun r x => by
      rw [RingHom.comp_apply,RingHom.id_apply,IsScalarTower.algebraMap_smul B]
      exact t.map_smul r x⟩
  obtain ⟨k,hk,uk⟩ := h (RingHom.id B) (ModuleCat.of B W) u
  exact ⟨k,LinearMap.ext hk,fun z hz => uk z (LinearMap.congr_fun hz)⟩

private theorem etes335_bc_loc [Algebra R B] (s : Submonoid R) [IsLocalization s B]
    {a : P →ₛₗ[algebraMap R B] Q} (h : IsLocalizedModule s (etes335_lin (P := P) (Q := Q) a)) :
    etes335_BC a := by
  let : Module R Q := Module.compHom Q (algebraMap R B)
  let : IsScalarTower R B Q := ⟨fun x y z => by
    change (x • y) • z = algebraMap R B x • y • z
    rw [Algebra.smul_def,mul_smul]⟩
  let b : P →ₗ[R] Q := etes335_lin (P := P) (Q := Q) a
  have hb := (isLocalizedModule_iff_isBaseChange s B b).mp h
  intro E _ k W t
  let : Module B W := Module.compHom W k
  let : Module R W := Module.compHom W (k.comp (algebraMap R B))
  let : IsScalarTower R B W := ⟨fun x y z => by
    change k (x • y) • z = k (algebraMap R B x) • k y • z
    rw [Algebra.smul_def,map_mul,mul_smul]⟩
  let u : P →ₗ[R] W := ⟨t.toAddHom,fun r x => t.map_smulₛₗ r x⟩
  obtain ⟨l,hl,ul⟩ := IsBaseChange.iff_lift_unique.mp hb W u
  refine ⟨⟨l.toAddHom,fun r x => l.map_smul r x⟩,LinearMap.congr_fun hl,fun z hz => ?_⟩
  let z' : Q →ₗ[B] W := ⟨z.toAddHom,fun r x => z.map_smulₛₗ r x⟩
  have e := ul z' (LinearMap.ext hz)
  exact LinearMap.ext fun x => congrArg (fun m => m x) e

private theorem etes335_local_iso {Q' : ModuleCat.{u} R} (m : P ⟶ Q') (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ i : s, ∃ (V : ModuleCat.{u} (Localization.Away i.val))
      (l : Q' →ₛₗ[algebraMap R (Localization.Away i.val)] V),
      etes335_BC l ∧ etes335_BC (P := P) (Q := V) (l.comp m.hom)) : IsIso m := by
  choose V l hl hk using h
  let W (i : s) := (restrictScalars (algebraMap R (Localization.Away i.val))).obj (V i)
  let u (i : s) : Q' →ₗ[R] W i := etes335_lin (Q := V i) (l i)
  have hu : ∀ i : s, IsLocalizedModule.Away i.val (u i) :=
    fun i => etes335_loc_bc (.powers i.val) (hl i)
  have hv : ∀ i : s, IsLocalizedModule.Away i.val ((u i).comp m.hom) :=
    fun i => etes335_loc_bc (.powers i.val) (hk i)
  have bij : Function.Bijective m.hom := by
    apply bijective_of_isLocalized_span s hs (fun i => ↑(W i)) (fun i => (u i).comp m.hom)
      (fun i => ↑(W i)) u
    intro i
    let v := (u i).comp m.hom
    have e : IsLocalizedModule.map (.powers i.val) v (u i) m.hom = LinearMap.id := by
      apply IsLocalizedModule.ext (.powers i.val) v (IsLocalizedModule.map_units (u i))
      exact IsLocalizedModule.map_comp _ _ _ _
    rw [e]
    exact Function.bijective_id
  exact (ConcreteCategory.isIso_iff_bijective m).mpr bij

private theorem etes335_bc_local {a : P →ₛₗ[g] Q} (s : Set B) (hs : Ideal.span s = ⊤)
    (h : ∀ i : s, ∃ (V : ModuleCat.{u} (Localization.Away i.val))
      (l : Q →ₛₗ[algebraMap B (Localization.Away i.val)] V),
      etes335_BC l ∧ ∃ c : P →ₛₗ[(algebraMap B (Localization.Away i.val)).comp g] V,
        etes335_BC c ∧ ∀ x, l (a x) = c x) : etes335_BC a := by
  obtain ⟨k,hk,_⟩ := etes335_gen_bc g P (RingHom.id B) Q a
  let m : (extendScalars g).obj P ⟶ Q := ofHom (X := (extendScalars g).obj P) (Y := Q) k
  have : IsIso m := by
    apply etes335_local_iso m s hs
    intro i
    obtain ⟨V,l,hl,c,hc,e⟩ := h i
    refine ⟨V,l,hl,etes335_bc_cancel (etes335_gen_bc g P) rfl hc ?_⟩
    exact fun x => (congrArg l (hk x)).trans (e x)
  intro E _ l W t
  exact etes335_iso_bc (a := a) (asIso m) hk l W t

end Base

/- Apply scalar gluing to the coordinates of a dual frame. The values on
local tests detect equality, even for rings with nilpotents. -/
private theorem etes335_patch {P : ModuleCat.{u} T.B}
    (hp : Module.Finite T.B P ∧ Module.Projective T.B P)
    (W : ∀ (S : Test), etes335_Map T S → ModuleCat.{u} S.B)
    (a : ∀ S p, P →ₛₗ[etes335_Map.hom p] W S p)
    (ha : ∀ S p, etes335_BC (a S p))
    (v : ∀ S p, IsLocalRing S.B → W S p)
    (s : Set T.B) (hs : Ideal.span s = ⊤)
    (hv : ∀ r : s, let t := etes335_inc T r.val
      ∃ x : W _ t, ∀ (S : Test) (q : etes335_Map (etes335_loc T r.val) S)
        (h : IsLocalRing S.B), ∃ z : W _ t →ₛₗ[q.hom] W S (t ≫ₜ q),
          (∀ y, z (a _ t y) = a S (t ≫ₜ q) y) ∧ z x = v S (t ≫ₜ q) h) :
    ∃! x : P, ∀ S p h, a S p x = v S p h := by
  obtain ⟨hf,hj⟩ := hp
  obtain ⟨n,b,d,hd⟩ := dual_frame P
  choose e he using fun S p i => etes335_coord (ha S p) (d i).hom
  have ex (i : Fin n) : ∃ x : T.B, ∀ S (p : etes335_Map T S) h,
      p.hom x = e S p i (v S p h) := by
    apply etes335_scalar T (fun S p h => e S p i (v S p h)) s hs
    intro r
    let t := etes335_inc T r.val
    obtain ⟨x,hx⟩ := hv r
    refine ⟨e _ t i x, fun S q h => ?_⟩
    obtain ⟨z,hz,hzx⟩ := hx S q h
    obtain ⟨l,hl⟩ := etes335_coord (etes335_gen_bc q.hom (W _ t)) (e _ t i)
    let k : W _ t →ₛₗ[q.hom] S.B := l.comp (etes335_gen q.hom (W _ t))
    have hk : k = (e S (t ≫ₜ q) i).comp z := by
      apply etes335_unique (L := ModuleCat.of S.B S.B) (ha _ t)
      intro y
      exact (hl _).trans ((congrArg q.hom (he _ t i y)).trans
        ((he S _ i y).symm.trans (congrArg (e S _ i) (hz y).symm)))
    exact (hl x).symm.trans ((LinearMap.congr_fun hk x).trans (congrArg (e S _ i) hzx))
  choose c hc using ex
  refine ⟨∑ i, c i • b i, fun S p h => ?_, fun x hx => ?_⟩
  · rw [map_sum]
    simp only [LinearMap.map_smulₛₗ, fun i => hc i S p h]
    exact etes335_frame (ha S p) b (fun i => (d i).hom) (e S p) (he S p) hd _
  · refine (hd x).symm.trans (Finset.sum_congr rfl (fun i _ => congrArg (fun z : T.B => z • b i) ?_))
    apply etes335_sep (T := T)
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
private theorem etes335_eval_ext {i : Iₑ} {k l : PD[i] →+* T}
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

private theorem etes335_eval (i : Iₑ) (a : R₀ →+* T) (b : i.1.U.left.unop →+* T ⧸ T.ideal)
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

private theorem etes335_residue {i : Iₑ} {k : PD[i] →+* T}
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

/- Evaluation of an arbitrary étale presentation. The universal tests
below are the actual positive factorial quotients of its PD envelope. -/
private structure etes335_Raw (T : Test) where
  i : Jₑ
  le : T.n ≤ OrderDual.ofDual i.2
  b : i.1.1.U.left.unop →+* res[T]
  w : sp[b] ≫ i.1.1.U.hom = T.x
  lift : i.1.1.Variables i.1.2.len → T.B
  eq : ∀ v, red[T] (lift v) = b v.2.val

private theorem etes335_value (a : etes335_Raw T) :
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
  obtain ⟨k,hk,hc,hx⟩ := etes335_eval i T.a a.b h a.lift a.eq
  have hl : (Fil[i]).level (OrderDual.ofDual a.i.2 + 1) ≤ RingHom.ker k :=
    fun _ hz => RingHom.mem_ker.mpr (Ideal.mem_bot.mp (T.bound ▸ pd_le hk _
      ((Fil[i]).anti (Nat.succ_le_succ a.le) hz)))
  exact ⟨Ideal.Quotient.lift _ k (fun _ hz => RingHom.mem_ker.mp (hl hz)),hk,hc,hx⟩

private def etes335_ev (a : etes335_Raw T) : (etaleFactorialPD f).obj (idx[a.i]) →+* T.B := (etes335_value a).choose

private theorem etes335_compat (p : etes335_Map T S) (a : etes335_Raw T) (b : etes335_Raw S)
    (g : a.i ⟶ b.i)
    (hx : ∀ v, b.lift (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v) = p.hom (a.lift v)) :
    (etes335_ev b).comp ((etaleFactorialPD f).map g.op.op).hom =
      p.hom.comp (etes335_ev a) := by
  obtain ⟨m,hm,mc,mx,he⟩ := (etalePDMap_exists f g.1).choose_spec
  obtain ⟨ha,ac,ax⟩ := (etes335_value a).choose_spec
  obtain ⟨hb,bc,bx⟩ := (etes335_value b).choose_spec
  have e := etes335_eval_ext (i := a.i.1) (hb.comp _ hm) (p.dp.comp _ ha)
    (fun r => (congrArg ((etes335_ev b).comp (π[b.i.1,OrderDual.ofDual b.i.2])) (mc r)).trans ((bc r).trans
      ((RingHom.congr_fun p.scal r).symm.trans (congrArg p.hom (ac r).symm))))
    (fun v => (congrArg ((etes335_ev b).comp (π[b.i.1,OrderDual.ofDual b.i.2])) (mx v)).trans
      ((bx (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v)).trans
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

private def etes335_cut (D : DividedPowerRing.{u}) (n : ℕ) : DividedPowerRing.{u} :=
  Cris.pdQuotient D (.mk' (truncationIdeal_isSubDPIdeal D
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat))

private theorem etes335_cut_dp (D : DividedPowerRing.{u}) (n : ℕ) :
    D.dividedPowers.IsDPMorphism (etes335_cut D n).dividedPowers
      (Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))) := by
  have h := truncationIdeal_isSubDPIdeal D ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat
  exact DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

private theorem etes335_bound (D : DividedPowerRing.{u}) (n : ℕ) :
    (pdSystem (etes335_cut D n).dividedPowers).level (n+1) = ⊥ := by
  let q := Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n+1))
  let δ : DividedPowers (D.ideal.map q) := (etes335_cut D n).dividedPowers
  have h : D.dividedPowers.IsDPMorphism δ q := etes335_cut_dp D n
  change ((n+1).factorial : D ⧸ (pdSystem D.dividedPowers).level (n+1)) • δ.pdFiltration (n+1) = ⊥
  rw [← h.map_pdFiltration_eq rfl, ← map_natCast q, ← Ideal.map_pointwise_smul]
  exact Ideal.map_quotient_self _

local notation:max "cut[" i "]" =>
  etes335_cut PD[Prod.fst i] (OrderDual.ofDual (Prod.snd i))
local notation:max "pr[" i "]" => π[Prod.fst i,OrderDual.ofDual (Prod.snd i)]
local notation:max "poly[" i "]" => RingHom.comp (pr[i]) (j[Prod.fst i])
local notation:max "resid[" i "]" =>
  etes335_residue (i := Prod.fst i) (T := cut[i]) (etes335_cut_dp _ _)

private def etes335_test (i : Jₑ) : Test where
  B := cut[i]
  n := OrderDual.ofDual i.2
  bound := etes335_bound _ _
  a := (poly[i]).comp C
  x := sp[(resid[i]).choose] ≫ i.1.1.U.hom
  base_eq := by
    rw [Category.assoc, ← chartScalars_map, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => ((RingHom.congr_fun (resid[i]).choose_spec (C r)).trans
      (congrArg (resid[i]).choose (eval₂Hom_C _ _ _))).symm

private def etes335_univ (i : Jₑ) : etes335_Raw (etes335_test i) where
  i := i
  le := le_rfl
  b := (resid[i]).choose
  w := rfl
  lift v := poly[i] (MvPolynomial.X v)
  eq v := (RingHom.congr_fun (resid[i]).choose_spec (MvPolynomial.X v)).trans
    (congrArg (resid[i]).choose (eval₂Hom_X' _ _ _))

private theorem etes335_id_ev (i : Jₑ) :
    etes335_ev (etes335_univ i) = RingHom.id Q[i] := by
  obtain ⟨hd,hc,hx⟩ := (etes335_value (etes335_univ i)).choose_spec
  have h := etes335_eval_ext (i := i.1) hd (etes335_cut_dp PD[i.1] (OrderDual.ofDual i.2)) hc hx
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact RingHom.congr_fun h x

private theorem etes335_point (a : etes335_Raw T) :
    ∃ p : etes335_Map (etes335_test a.i) T, ∀ v, p.hom ((etes335_univ a.i).lift v) = a.lift v := by
    let i := a.i
    let u := etes335_univ i
    have h : (etes335_test i).B.dividedPowers.IsDPMorphism T.B.dividedPowers (etes335_ev a) :=
      (DividedPowers.isDPMorphism_comp_iff_of_map _ (etes335_cut_dp _ _) _ _).mpr
        (etes335_value a).choose_spec.1
    have he : (etes335_red h).comp u.b = a.b := by
      apply RingHom.ext
      intro y
      obtain ⟨z,rfl⟩ := i.1.1.generates y
      suffices e : ((etes335_red h).comp u.b).comp (eval₂Hom (chartScalars f i.1.1.U)
          (Subtype.val : i.1.1.V → _)) = a.b.comp (eval₂Hom (chartScalars f i.1.1.U)
            (Subtype.val : i.1.1.V → _)) from RingHom.congr_fun e z
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply,eval₂Hom_C]
        erw [eval₂Hom_C]
        have base (v : etes335_Raw T) : (red[T]).comp T.a =
            v.b.comp (chartScalars f v.i.1.1.U) := by
          apply_fun CommRingCat.ofHom
          · apply Spec.map_injective
            rw [CommRingCat.ofHom_comp (chartScalars f _), Spec.map_comp, chartScalars_map,
              ← Category.assoc, v.w, T.base_eq]
          · exact fun _ _ h => congrArg CommRingCat.Hom.hom h
        have hu := (RingHom.congr_fun (resid[i]).choose_spec (C r)).trans
          (congrArg (resid[i]).choose (eval₂Hom_C _ _ _))
        exact (congrArg (etes335_red h) hu.symm).trans
          ((congrArg (red[T]) ((etes335_value a).choose_spec.2.1 r)).trans (RingHom.congr_fun (base a) r))
      · intro v
        simp only [RingHom.comp_apply,eval₂Hom_X']
        erw [eval₂Hom_X']
        exact (congrArg (etes335_red h) (u.eq (0,v)).symm).trans
          ((congrArg (red[T]) ((etes335_value a).choose_spec.2.2 (0,v))).trans (a.eq (0,v)))
    have w : sp[etes335_red h] ≫ sp[u.b] ≫ i.1.1.U.hom = T.x := by
      erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
      exact a.w
    let p : etes335_Map (etes335_test i) T :=
      ⟨_,h,a.le,RingHom.ext (etes335_value a).choose_spec.2.1,w⟩
    exact ⟨p,(etes335_value a).choose_spec.2.2⟩

private def etes335_restrict (b : etes335_Raw T) {i : Jₑ} (g : i ⟶ b.i) : etes335_Raw T where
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

private theorem etes335_nil (T : Test) : T.B.ideal ≤ nilradical T.B := by
  intro x hx
  refine mem_nilradical.mpr ⟨T.n+1, ?_⟩
  rw [← T.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← T.bound]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (T.B.dividedPowers.dpow_mem_pdFiltration hx)

private theorem etes335_reslocal (T : Test) [IsLocalRing T.B] : IsLocalRing res[T] := by
  have h : T.B.ideal ≠ ⊤ := fun e => (IsLocalRing.maximalIdeal.isMaximal T.B).ne_top
    (top_unique (e ▸ ((etes335_nil T).trans
      (nilradical_le_prime (IsLocalRing.maximalIdeal T.B)))))
  have : Nontrivial res[T] := Ideal.Quotient.nontrivial_iff.mpr h
  exact IsLocalRing.of_surjective' (red[T]) Ideal.Quotient.mk_surjective

private theorem etes335_cover (T : Test) (s : Set T.B)
    (h : ∀ x : PrimeSpectrum res[T], ∃ V : Set (PrimeSpectrum res[T]), x ∈ V ∧ IsOpen V ∧
      ∀ r : T.B, Set.range (PrimeSpectrum.comap (etes335_red (etes335_inc T r).dp)) ⊆ V → r ∈ s) :
    Ideal.span s = ⊤ := by
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩ : x ∈ Set.range (PrimeSpectrum.comap (red[T])) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    exact (etes335_nil T).trans (nilradical_le_prime _)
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
      (IsUnit.map (red[etes335_loc T r])
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)))
  exact (le_iSup₂ (f := fun i (_ : i ∈ s) => PrimeSpectrum.basicOpen i) r hr)
    (show x ∈ PrimeSpectrum.basicOpen r from hz ▸ ha)

variable (N : AllOrders.Normalized G) [Smooth f]
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "incl" => openToEtale f N
local notation "Jₒ" => (DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f)) × SimplexCategory) × ℕᵒᵈ
local notation "V₀" => Functor.prod (openSimplex f N) (𝟭 ℕᵒᵈ)

private def etes335_b {c : OpC} (h : Set.range T.x ⊆ c.U) : Γ(X, c.U) →+* res[T] :=
  (Spec.preimage (IsOpenImmersion.lift c.affine.fromSpec T.x (c.affine.range_fromSpec.symm ▸ h))).hom

private theorem etes335_bw {c : OpC} (h : Set.range T.x ⊆ c.U) :
    sp[etes335_b N h] ≫ c.affine.fromSpec = T.x := by
  unfold etes335_b
  erw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

private theorem etes335_buniq {c : OpC} (h : Set.range T.x ⊆ c.U)
    (b : Γ(X, c.U) →+* res[T]) (hb : sp[b] ≫ c.affine.fromSpec = T.x) :
    b = etes335_b N h := by
  have := c.affine.isOpenImmersion_fromSpec
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective
    ((cancel_mono c.affine.fromSpec).mp (hb.trans (etes335_bw N h).symm)))

/- For an open chart the residue map is forced by the range condition.
Only the lifts remain as choices. Pushing them forward is functorial. -/
private structure etes335_Node (T : Test) where
  i : Jₒ
  le : T.n ≤ OrderDual.ofDual i.2
  sub : Set.range T.x ⊆ i.1.1.U
  lift : ((incl).obj i.1.1).Variables i.1.2.len → T.B
  eq : ∀ v, red[T] (lift v) = etes335_b N sub v.2.val

variable {N}
local notation:max "Nd[" t "]" => etes335_Node N t
private def etes335_raw (a : Nd[T]) : etes335_Raw T :=
  ⟨(V₀).obj a.i,a.le,etes335_b N a.sub,etes335_bw N a.sub,a.lift,a.eq⟩

private theorem etes335_sub (p : etes335_Map T S) : Set.range S.x ⊆ Set.range T.x := by
  rw [← p.w]
  rintro _ ⟨x,rfl⟩
  exact Set.mem_range_self (sp[etes335_red p.dp] x)

private def etes335_push (p : etes335_Map T S) (a : Nd[T]) : Nd[S] where
  i := a.i
  le := p.le.trans a.le
  sub := (etes335_sub p).trans a.sub
  lift v := p.hom (a.lift v)
  eq v := by
    have e := etes335_buniq N (T := S) (c := a.i.1.1) ((etes335_sub p).trans a.sub)
      ((etes335_red p.dp).comp (etes335_b N a.sub)) (by
        rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,etes335_bw,p.w])
    exact (congrArg (etes335_red p.dp) (a.eq v)).trans (RingHom.congr_fun e v.2.val)

private structure etes335_Step (a b : Nd[T]) where
  g : a.i ⟶ b.i
  eq : ∀ v, b.lift (PartII.Chapter2.Chart.substitute ((incl).map g.1.1) g.1.2 v) = a.lift v

private structure etes335_Fact (T : Test) where
  Y : OpC
  sub : Set.range T.x ⊆ Y.U

private def etes335_base (a : Nd[T]) : etes335_Fact (N := N) T := ⟨a.i.1.1,a.sub⟩

private theorem etes335_base_eq {a b : etes335_Fact (N := N) T} (g : a.Y ⟶ b.Y) :
    (etes335_b N b.sub).comp ((incl).map g).base.left.unop.hom = etes335_b N a.sub := by
  apply etes335_buniq
  have e : Spec.map ((incl).map g).base.left.unop ≫ a.Y.affine.fromSpec =
      b.Y.affine.fromSpec := ((incl).map g).base.w.trans (Category.comp_id _)
  erw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  exact (congrArg (fun u => sp[etes335_b N b.sub] ≫ u) e).trans (etes335_bw N _)

private structure etes335_Action (T : Test) where
  V : Nd[T] → Type u
  m : ∀ {a b}, etes335_Step a b → V a ≃ V b
  unit : ∀ {a} (g : etes335_Step a a), g.g = 𝟙 a.i → ∀ x, m g x = x
  sq : ∀ {a b c d} (i : etes335_Step a b) (j : etes335_Step a c) (k : etes335_Step b d)
    (l : etes335_Step c d), i.g ≫ k.g = j.g ≫ l.g → ∀ x, m k (m i x) = m l (m j x)

private def etes335_root (a : etes335_Fact (N := N) T) : Nd[T] where
  i := ((a.Y, .mk 0),OrderDual.toDual T.n)
  le := le_rfl
  sub := a.sub
  lift v := (Ideal.Quotient.mk_surjective (etes335_b N a.sub v.2.val)).choose
  eq _ := (Ideal.Quotient.mk_surjective _).choose_spec

private def etes335_horiz {a b : etes335_Fact (N := N) T} (g : a.Y ⟶ b.Y) :
    etes335_Step (etes335_root a) (etes335_root b) where
  g := ((g,𝟙 _),𝟙 _)
  eq v := congrArg (fun z : res[T] => (Ideal.Quotient.mk_surjective z).choose)
    (RingHom.congr_fun (etes335_base_eq (a := a) (b := b) g) v.2.val)

/- Prepending the chosen lift as a new initial vertex compares every
simplex to the chosen zero-simplex, naturally under substitutions. -/
private def etes335_cone (a : Nd[T]) : Nd[T] where
  i := ((a.i.1.1, .mk (a.i.1.2.len+1)),OrderDual.toDual T.n)
  le := le_rfl
  sub := a.sub
  lift v := Fin.cases ((etes335_root (etes335_base a)).lift (0,v.2))
    (fun k => a.lift (k,v.2)) v.1
  eq := by
    rintro ⟨k,v⟩
    refine Fin.cases ((etes335_root (etes335_base a)).eq (0,v)) (fun i => ?_) k
    exact a.eq (i,v)

private def etes335_left (a : Nd[T]) : etes335_Step a (etes335_cone a) :=
  ⟨((𝟙 _,SimplexCategory.mkHom (Fin.succOrderEmb _).toOrderHom),homOfLE a.le),by intro v; dsimp only; erw [(incl).map_id]; rfl⟩

private def etes335_right (a : Nd[T]) :
    etes335_Step (etes335_root (etes335_base a)) (etes335_cone a) :=
  ⟨((𝟙 _,SimplexCategory.const _ _ 0),𝟙 _),by intro v; dsimp only; erw [(incl).map_id]; rfl⟩

private theorem etes335_normalize (D : etes335_Action (N := N) T)
    (v : ∀ a, D.V (etes335_root a))
    (h : ∀ {a b : etes335_Fact (N := N) T} (g : a.Y ⟶ b.Y), D.m (etes335_horiz (a := a) (b := b) g) (v a) = v b) :
    ∃ w : ∀ a, D.V a, (∀ {a b} (g : etes335_Step a b), D.m g (w a) = w b) ∧
      ∀ a, D.m (etes335_left a) (w a) = D.m (etes335_right a) (v (etes335_base a)) := by
  let w a := (D.m (etes335_left a)).symm (D.m (etes335_right a) (v (etes335_base a)))
  have hw (a) : D.m (etes335_left a) (w a) = _ := (D.m _).apply_symm_apply _
  refine ⟨w,?_,hw⟩
  intro a b g
  let u : (etes335_base a).Y ⟶ (etes335_base b).Y := g.g.1.1
  let θ : (etes335_cone a).i.1.2 ⟶ (etes335_cone b).i.1.2 :=
    SimplexCategory.mkHom ⟨Fin.cases 0 (fun i => (g.g.1.2.toOrderHom i).succ), by
      intro i j
      refine Fin.cases (fun _ => Fin.zero_le _) (fun k => ?_) i
      refine Fin.cases (fun e => False.elim ((not_le_of_gt (Fin.succ_pos _)) e)) (fun l e => ?_) j
      exact Fin.succ_le_succ_iff.mpr (g.g.1.2.toOrderHom.monotone (Fin.succ_le_succ_iff.mp e))⟩
  have e : ∀ v, (etes335_cone b).lift (PartII.Chapter2.Chart.substitute ((incl).map g.g.1.1) θ v) =
      (etes335_cone a).lift v := by
    rintro ⟨i,v⟩
    exact Fin.cases ((etes335_horiz (a := etes335_base a) (b := etes335_base b) u).eq (0,v)) (fun k => g.eq (k,v)) i
  let r : etes335_Step (etes335_cone a) (etes335_cone b) := ⟨((g.g.1.1,θ),𝟙 _),e⟩
  apply (D.m (etes335_left b)).injective
  rw [D.sq g (etes335_left a) (etes335_left b) r (by
    apply Prod.ext
    · apply Prod.ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · rfl
    · exact Subsingleton.elim _ _), hw, hw, ← h (a := etes335_base a) (b := etes335_base b) u]
  exact D.sq _ (etes335_horiz (a := etes335_base a) (b := etes335_base b) u) r _ (by
    apply Prod.ext
    · apply Prod.ext
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · rfl
    · rfl) _
local notation:max "Ft[" t "]" => etes335_Fact (N := N) t
variable (N) in
private theorem etes335_neighbour (x : PrimeSpectrum res[T]) (V : X.Opens)
    (h : T.x x ∈ V) : ∃ d : OpC, T.x x ∈ d.U ∧ d.U ≤ V := by
  obtain ⟨U,hU,hx,hs⟩ := exists_isAffineOpen_mem_and_subset h
  let B := completedCrystalSpace N f
  have : Smooth B.toBase := B.smooth
  obtain ⟨c,hc⟩ := diagonalChart_exists B.normalization (f := B.toBase) U hU
  exact ⟨c,hc.symm ▸ hx,hc.symm ▸ hs⟩

private theorem etes335_union (C D E : OpC) (h : E.U ≤ C.U ⊓ D.U) :
    ∃ H : OpC, H.U = E.U ∧ C ≤ H ∧ D ≤ H := by
  classical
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
  refine ⟨H,rfl,⟨h.trans inf_le_left,?_⟩,⟨h.trans inf_le_right,?_⟩⟩
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem A₁ hv))
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem A₂ hv))

private theorem etes335_common [IsLocalRing res[T]] (a b : Ft[T]) :
    ∃ c : Ft[T], a.Y ≤ c.Y ∧ b.Y ≤ c.Y := by
  let z := IsLocalRing.closedPoint res[T]
  obtain ⟨E,hE,h⟩ := etes335_neighbour (T := T) N z (a.Y.U ⊓ b.Y.U)
    ⟨a.sub (Set.mem_range_self _),b.sub (Set.mem_range_self _)⟩
  obtain ⟨H,e,h₁,h₂⟩ := etes335_union a.Y b.Y E h
  refine ⟨⟨H,?_⟩,h₁,h₂⟩
  rw [e]
  rintro _ ⟨x,rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map T.x.continuous).mem_open E.U.isOpen hE

private theorem etes335_coherent [IsLocalRing res[T]] (D : etes335_Action (N := N) T)
    (a : Nd[T]) (x : D.V a) :
    ∃ w : ∀ b, D.V b, (∀ {b c} (g : etes335_Step b c), D.m g (w b) = w c) ∧ w a = x := by
  let A := etes335_base a
  let y := (D.m (etes335_right a)).symm (D.m (etes335_left a) x)
  let m (b c : Ft[T]) (g : b.Y ≤ c.Y) := D.m (etes335_horiz (a := b) (b := c) (homOfLE g))
  have sq (b c d e : Ft[T]) (i : b.Y ≤ c.Y) (j : b.Y ≤ d.Y)
      (k : c.Y ≤ e.Y) (l : d.Y ≤ e.Y) (z) : m c e k (m b c i z) = m d e l (m b d j z) :=
    D.sq (etes335_horiz (a := b) (b := c) (homOfLE i)) (etes335_horiz (a := b) (b := d) (homOfLE j))
      (etes335_horiz (a := c) (b := e) (homOfLE k)) (etes335_horiz (a := d) (b := e) (homOfLE l))
      (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl) z
  choose u i j using fun b => etes335_common A b
  let v b := (m b (u b) (j b)).symm (m A (u b) (i b) y)
  have hv (b) : m b (u b) (j b) (v b) = m A (u b) (i b) y := (m _ _ _).apply_symm_apply _
  have nat {b c : Ft[T]} (g : b.Y ⟶ c.Y) :
      D.m (etes335_horiz (a := b) (b := c) g) (v b) = v c := by
    obtain ⟨e,k,l⟩ := etes335_common (u b) (u c)
    apply (m c (u c) (j c)).injective
    apply (m (u c) e l).injective
    change m (u c) e l (m c (u c) (j c) (m b c (leOfHom g) (v b))) = _
    have t (b c d : Ft[T]) (i : b.Y ≤ c.Y) (j : c.Y ≤ d.Y) (z) :
        m c d j (m b c i z) = m d d le_rfl (m b d (i.trans j) z) := sq b c d d i (i.trans j) j le_rfl z
    rw [hv,t c, sq b c (u b) e (leOfHom g) (j b) ((j c).trans l) k, hv, show ∀ z, m e e le_rfl z = z from D.unit _ rfl]
    exact sq A (u b) (u c) e (i b) (i c) k l y
  obtain ⟨w,hw,h⟩ := etes335_normalize D v nat
  refine ⟨w,hw,(D.m (etes335_left a)).injective ?_⟩
  have e : v A = y := (m A (u A) (j A)).injective (hv A)
  rw [h,show v (etes335_base a) = y from e]
  exact (D.m _).apply_symm_apply _

local notation "RingDiag" => Functor.op (Functor.op (V₀)) ⋙ etaleFactorialPD f
private structure etes335_Data {K : Type*} [Category* K] (R : Kᵒᵖᵒᵖ ⥤ CommRingCat.{u}) where
  P : ∀ i : K, ModuleCat.{u} (R.obj (idx[i]))
  fin : ∀ i, Module.Finite (R.obj (idx[i])) (P i) ∧ Module.Projective (R.obj (idx[i])) (P i)
  m : ∀ {i j : K}, (i ⟶ j) → P i → P j
  unit : ∀ (i : K) (x : P i), m (𝟙 i) x = x
  cart : ∀ {i j : K} (g : i ⟶ j),
    ∃ e : (extendScalars (R.map g.op.op).hom).obj (P i) ≅ P j,
      ∀ x, e.hom (gen (R.map g.op.op).hom x) = m g x
  sq : ∀ {a b c d : K} (i : a ⟶ b) (j : a ⟶ c) (k : b ⟶ d) (l : c ⟶ d),
    i ≫ k = j ≫ l → ∀ x, m k (m i x) = m l (m j x)

private def etes335_data {K : Type*} [Category* K] (R : Kᵒᵖᵒᵖ ⥤ CommRingCat.{u})
    (L : ObjectProperty.FullSubcategory (FiniteCartesian R)) : etes335_Data R where
  P i := L.obj.obj (idx[i])
  fin i := L.property.1 _
  m g x := L.obj.map g.op.op x
  unit i x := L.obj.map_id_apply _ x
  cart g := by
    have := L.property.2 g.op.op
    exact ⟨asIso (chartPullback R L.obj g.op.op),chartPullback_one_tmul R L.obj g.op.op⟩
  sq i j k l h x := (L.obj.map_comp_apply i.op.op k.op.op x).symm.trans
    ((L.obj.congr_map_apply (congrArg (fun g => Quiver.Hom.op (Quiver.Hom.op g)) h) x).trans
      (L.obj.map_comp_apply j.op.op l.op.op x))

/- Keep the ring diagram abstract during transport. This separates the
cartesian module calculations from reduction of the concrete PD rings. -/
private structure etes335_View (N : AllOrders.Normalized G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] where
  R : ((DiagonalChart (completedCrystalSpace N f).toBase × SimplexCategory) × ℕᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}
  data : etes335_Data R
  ev : ∀ {T : etes335_Test f} (a : etes335_Node N T), R.obj (idx[a.i]) →+* T.B
  step : ∀ {T : etes335_Test f} {a b : etes335_Node N T} (g : etes335_Step a b),
    (ev b).comp (R.map g.g.op.op).hom = ev a
  push : ∀ {T S : etes335_Test f} (p : etes335_Map T S) (a : etes335_Node N T),
    p.hom.comp (ev a) = ev (etes335_push p a)

private def etes335_view (Z : etes335_Data (K := Jₒ) (RingDiag)) :
    etes335_View N f where
  R := RingDiag
  data := Z
  ev a := etes335_ev (etes335_raw a)
  step {T a b} g :=
    etes335_compat (etes335_id T) (etes335_raw a) (etes335_raw b) ((V₀).map g.g) g.eq
  push p a := by
    have he := etes335_compat p (etes335_raw a) (etes335_raw (etes335_push p a)) (𝟙 ((V₀).obj a.i)) (fun _ => rfl)
    erw [(etaleFactorialPD f).map_id (idx[(V₀).obj a.i])] at he
    exact he.symm

variable (M : etes335_View N f)
local notation:max "M₀[" m "," i "]" => etes335_Data.P (etes335_View.data m) i
local notation:max "Val[" m "," a "]" =>
  Functor.obj (extendScalars (etes335_View.ev m a)) M₀[m,etes335_Node.i a]
local notation:max "G₀[" m "," a "]" =>
  etes335_gen (etes335_View.ev m a) M₀[m,etes335_Node.i a]

private theorem etes335_iso {a b : Nd[T]} (g : etes335_Step a b) :
    ∃ e : Val[M,a] ≅ Val[M,b], ∀ x : M₀[M,a.i],
      e.hom (G₀[M,a] x) = G₀[M,b] (M.data.m g.g x) := by
  obtain ⟨d,hd⟩ := M.data.cart g.g
  have h := M.step g
  obtain ⟨e,he⟩ := comp_iso _ _ (M.ev a) h d
  exact ⟨e,fun x => (he x).trans (congrArg (G₀[M,b]) (hd x))⟩

local notation:max "E[" m "," g "]" => Exists.choose (etes335_iso m g)

private theorem etes335_sq {a b c d : Nd[T]} (i : etes335_Step a b)
    (j : etes335_Step a c) (k : etes335_Step b d) (l : etes335_Step c d)
    (h : i.g ≫ k.g = j.g ≫ l.g) :
    E[M,i] ≪≫ E[M,k] = E[M,j] ≪≫ E[M,l] := by
  apply Iso.ext
  apply ext_gen (M.ev a)
  intro x
  change E[M,k].hom (E[M,i].hom (G₀[M,a] x)) = E[M,l].hom (E[M,j].hom (G₀[M,a] x))
  erw [(etes335_iso M i).choose_spec,(etes335_iso M j).choose_spec,
    (etes335_iso M k).choose_spec,(etes335_iso M l).choose_spec]
  exact congrArg (G₀[M,d]) (M.data.sq i.g j.g k.g l.g h x)

private def etes335_action (T : Test) : etes335_Action (N := N) T where
  V a := ↑Val[M,a]
  m g := E[M,g].toLinearEquiv.toEquiv
  unit {a} g h x := by
    suffices e : E[M,g].hom = 𝟙 _ from congrArg (fun k => k x) e
    apply ext_gen (M.ev a)
    intro z
    exact ((etes335_iso M g).choose_spec z).trans (congrArg G₀[M,a] (by rw [h, M.data.unit]))
  sq i j k l h x := congrArg (fun e => e.hom x) (etes335_sq M i j k l h)
private def etes335_pstep {a b : Nd[T]} (p : etes335_Map T S) (g : etes335_Step a b) :
    etes335_Step (etes335_push p a) (etes335_push p b) :=
  ⟨g.g,fun v => congrArg p.hom (g.eq v)⟩

private theorem etes335_post (p : etes335_Map T S) (a : Nd[T]) :
    ∃ l : ↑Val[M,a] →ₛₗ[p.hom] ↑Val[M,etes335_push p a],
      ∀ x, l (G₀[M,a] x) = G₀[M,etes335_push p a] x := by
  have h := M.push p a
  exact (etes335_gen_bc (M.ev a) M₀[M,a.i] p.hom Val[M,etes335_push p a]
    (show M₀[M,a.i] →ₛₗ[p.hom.comp (M.ev a)] ↑Val[M,etes335_push p a] from
      ⟨(G₀[M,etes335_push p a]).toAddHom,fun r x =>
        ((G₀[M,etes335_push p a]).map_smulₛₗ r x).trans
          (congrArg (fun t : S.B => t • G₀[M,etes335_push p a] x) (RingHom.congr_fun h r).symm)⟩)).exists

local notation:max "post[" m "," p "," a "]" => Exists.choose (etes335_post m p a)
private theorem etes335_post_comm (p : etes335_Map T S) {a b : Nd[T]}
    (g : etes335_Step a b) (x : ↑Val[M,a]) :
    post[M,p,b] (E[M,g].hom x) = E[M,etes335_pstep p g].hom (post[M,p,a] x) := by
  suffices h : (post[M,p,b]).comp E[M,g].hom.hom =
      E[M,etes335_pstep p g].hom.hom.comp post[M,p,a] from LinearMap.congr_fun h x
  apply etes335_unique (etes335_gen_bc _ _)
  intro z
  exact (congrArg (fun y => post[M,p,b] y) ((etes335_iso M g).choose_spec z)).trans
    (((etes335_post M p b).choose_spec _).trans (((etes335_iso M (etes335_pstep p g)).choose_spec z).symm.trans
      (congrArg E[M,etes335_pstep p g].hom ((etes335_post M p a).choose_spec z).symm)))

local notation:max "ps[" p "," a "]" => etes335_push p a
private theorem etes335_post_bc (p : etes335_Map T S) (a : Nd[T]) :
    etes335_BC (P := Val[M,a]) (Q := Val[M,ps[p,a]]) post[M,p,a] := by
  have step {R B C : Type u} [CommRing R] [CommRing B] [CommRing C] (g : R →+* B)
      (l : B →+* C) (k : R →+* C) (P : ModuleCat.{u} R) (e : l.comp g = k)
      (b : ↑((extendScalars g).obj P) →ₛₗ[l] ↑((extendScalars k).obj P))
      (h : ∀ x, b (etes335_gen g P x) = etes335_gen k P x) :
      etes335_BC (P := (extendScalars g).obj P) (Q := (extendScalars k).obj P) b :=
    etes335_bc_cancel (Q := (extendScalars g).obj P) (L := (extendScalars k).obj P) (l := l)
      (b := b) (etes335_gen_bc g P) e (etes335_gen_bc k P) h
  intro E _ l W t
  exact step (M.ev a) p.hom (M.ev (ps[p,a])) M₀[M,a.i] (M.push p a) post[M,p,a]
    (etes335_post M p a).choose_spec l W t

private theorem etes335_post_comp (p : etes335_Map T S) (q : etes335_Map S U) (a : Nd[T])
    (x : ↑Val[M,a]) : post[M,q,ps[p,a]] (post[M,p,a] x) = post[M,p ≫ₜ q,a] x := by
  have : RingHomCompTriple p.hom q.hom (p ≫ₜ q).hom := ⟨rfl⟩
  suffices h : (post[M,q,ps[p,a]]).comp post[M,p,a] = post[M,p ≫ₜ q,a] from LinearMap.congr_fun h x
  apply etes335_unique (etes335_gen_bc _ _)
  intro z
  exact (congrArg (fun y => post[M,q,ps[p,a]] y) ((etes335_post M p a).choose_spec z)).trans
    (((etes335_post M q (ps[p,a])).choose_spec z).trans ((etes335_post M (p ≫ₜ q) a).choose_spec z).symm)

private theorem etes335_fin (a : Nd[T]) :
    Module.Finite T.B ↑Val[M,a] ∧ Module.Projective T.B ↑Val[M,a] :=
  extend_finite (M.ev a) (M := M₀[M,a.i]) (Iso.refl _) (M.data.fin a.i)

/- Two vectors agree if they select the same coherent families on every
local test. Common refinements suffice locally, and patching then gives
a unique corresponding vector even on a nonlocal test. -/
private def etes335_same {a b : Nd[T]} (x : ↑Val[M,a]) (y : ↑Val[M,b]) : Prop :=
  ∀ (S : Test) (p : etes335_Map T S), IsLocalRing S.B →
    ∀ w : ∀ c : Nd[S], ↑Val[M,c], (∀ {c d} (g : etes335_Step c d), E[M,g].hom (w c) = w d) →
      (w (ps[p,a]) = post[M,p,a] x ↔ w (ps[p,b]) = post[M,p,b] y)

local notation:max "eqv[" c "," x "," d "," y "]" => etes335_same M (a := c) (b := d) x y

private theorem etes335_link {a b : Nd[T]} (g : etes335_Step a b) (x : ↑Val[M,a]) :
    eqv[a,x,b,E[M,g].hom x] := by
  intro S p _ w hw
  rw [etes335_post_comm, ← hw (etes335_pstep p g)]
  exact (E[M,etes335_pstep p g].toLinearEquiv.injective.eq_iff).symm

private theorem etes335_connect (a b : Nd[T]) (d : Ft[T])
    (i : a.i.1.1 ≤ d.Y) (j : b.i.1.1 ≤ d.Y) (x : ↑Val[M,a]) :
    ∃ y : ↑Val[M,b], eqv[a,x,b,y] := by
  let r (c : Nd[T]) (k : c.i.1.1 ≤ d.Y) :=
    etes335_horiz (a := etes335_base c) (b := d) (homOfLE k)
  have e (c : Nd[T]) (k : c.i.1.1 ≤ d.Y) :
      ∃ u : Val[M,c] ≅ Val[M,etes335_root d], ∀ z, eqv[c,z,etes335_root d,u.hom z] := by
    let l := etes335_left c
    let h := etes335_right c
    refine ⟨E[M,l] ≪≫ E[M,h].symm ≪≫ E[M,r c k],fun z S p hs w hw => ?_⟩
    let t := E[M,h].inv (E[M,l].hom z)
    have ht : E[M,h].hom t = E[M,l].hom z :=
      congrArg (fun m => m (E[M,l].hom z)) E[M,h].inv_hom_id
    have u := etes335_link M h t S p hs w hw
    rw [ht] at u
    exact (etes335_link M l z S p hs w hw).trans
      (u.symm.trans (etes335_link M (r c k) t S p hs w hw))
  obtain ⟨u,hu⟩ := e a i
  obtain ⟨v,hv⟩ := e b j
  refine ⟨v.inv (u.hom x), fun S p hs w hw => ?_⟩
  have h := hv (v.inv (u.hom x)) S p hs w hw
  rw [show v.hom (v.inv (u.hom x)) = u.hom x from congrArg (fun m => m (u.hom x)) v.inv_hom_id] at h
  exact (hu x S p hs w hw).trans h.symm

private theorem etes335_post_sep (a : Nd[T]) {x y : ↑Val[M,a]}
    (h : ∀ S (p : etes335_Map T S), IsLocalRing S.B → post[M,p,a] x = post[M,p,a] y) :
    x = y := by
  obtain ⟨_,_⟩ := etes335_fin M a
  obtain ⟨n,b,d,hd⟩ := dual_frame (A := T.B) Val[M,a]
  rw [← hd x,← hd y]
  refine Finset.sum_congr rfl (fun i _ => congrArg (fun z : T.B => z • b i) ?_)
  apply etes335_sep (T := T)
  intro S p hs
  obtain ⟨u,hu⟩ := etes335_coord (etes335_post_bc M p a) (d i).hom
  exact (hu x).symm.trans ((congrArg u (h S p hs)).trans (hu y))

private theorem etes335_w (a : Nd[T]) (x : ↑Val[M,a]) (h : IsLocalRing T.B) :
    ∃ w : ∀ c : Nd[T], ↑Val[M,c], (∀ {c d} (g : etes335_Step c d), E[M,g].hom (w c) = w d) ∧
      w a = x := by
  have := etes335_reslocal T
  exact etes335_coherent (etes335_action M T) a x

private theorem etes335_exist (a b : Nd[T]) (x : ↑Val[M,a]) :
    ∃! y : ↑Val[M,b], eqv[a,x,b,y] := by
  let W S (p : etes335_Map T S) := Val[M,ps[p,b]]
  let u S (p : etes335_Map T S) := post[M,p,b]
  let v S (p : etes335_Map T S) (h : IsLocalRing S.B) :=
    (etes335_w M (ps[p,a]) (post[M,p,a] x) h).choose (ps[p,b])
  let s : Set T.B := {r | ∃ d : Ft[etes335_loc T r], a.i.1.1 ≤ d.Y ∧ b.i.1.1 ≤ d.Y}
  have hs : Ideal.span s = ⊤ := by
    apply etes335_cover
    intro z
    obtain ⟨E,hE,h⟩ := etes335_neighbour (T := T) N z (a.i.1.1.U ⊓ b.i.1.1.U)
      ⟨a.sub (Set.mem_range_self _),b.sub (Set.mem_range_self _)⟩
    obtain ⟨H,e,i,j⟩ := etes335_union a.i.1.1 b.i.1.1 E h
    refine ⟨T.x ⁻¹' E.U,hE,E.U.isOpen.preimage T.x.continuous,fun r hr => ⟨⟨H,?_⟩,i,j⟩⟩
    rw [e]
    rintro _ ⟨y,rfl⟩
    exact hr (Set.mem_range_self y)
  obtain ⟨y,hy,_⟩ := etes335_patch (etes335_fin M b) W u (fun _ p => etes335_post_bc M p b) v s hs (by
    intro r t
    obtain ⟨d,i,j⟩ := r.property
    obtain ⟨z,hz⟩ := etes335_connect M (ps[t,a]) (ps[t,b]) d i j (post[M,t,a] x)
    refine ⟨z,fun S q h => ⟨post[M,q,ps[t,b]],etes335_post_comp M t q b,?_⟩⟩
    obtain ⟨hw,he⟩ := (etes335_w M (ps[t ≫ₜ q,a]) (post[M,t ≫ₜ q,a] x) h).choose_spec
    exact ((hz S q h _ hw).mp (he.trans (etes335_post_comp M t q a x).symm)).symm)
  have only (z) (hz : eqv[a,x,b,z]) : z = y := by
    apply etes335_post_sep M b
    intro S p h
    obtain ⟨hw,he⟩ := (etes335_w M (ps[p,a]) (post[M,p,a] x) h).choose_spec
    exact ((hz S p h _ hw).mp he).symm.trans (hy S p h).symm
  refine ⟨y,?_,only⟩
  intro S p h w hw
  have := etes335_reslocal S
  obtain ⟨d,i,j⟩ := etes335_common (etes335_base (ps[p,a])) (etes335_base (ps[p,b]))
  obtain ⟨z,hz⟩ := etes335_connect M (ps[p,a]) (ps[p,b]) d i j (post[M,p,a] x)
  have hid (c : Nd[S]) (t : ↑Val[M,c]) : post[M,etes335_id S,c] t = t := by
    suffices e : post[M,etes335_id S,c] = LinearMap.id from LinearMap.congr_fun e t
    exact etes335_unique (etes335_gen_bc _ _) (etes335_post M (etes335_id S) c).choose_spec
  have h' := hz S (etes335_id S) h
  simp only [hid] at h'
  obtain ⟨hw',he⟩ := (etes335_w M (ps[p,a]) (post[M,p,a] x) h).choose_spec
  have e : post[M,p,b] y = z := (hy S p h).trans ((h' _ hw').mp he)
  rw [e]
  exact h' _ hw

private theorem etes335_spec (a b : Nd[T]) (x : ↑Val[M,a]) (S : Test)
    (p : etes335_Map T S) (h : IsLocalRing S.B) (w : ∀ c : Nd[S], ↑Val[M,c])
    (hw : ∀ {c d} (g : etes335_Step c d), E[M,g].hom (w c) = w d)
    (he : w (ps[p,a]) = post[M,p,a] x) :
    w (ps[p,b]) = post[M,p,b] (etes335_exist M a b x).choose :=
  ((etes335_exist M a b x).choose_spec.1 S p h w hw).mp he

private def etes335_move (a b : Nd[T]) : ↑Val[M,a] →ₗ[T.B] ↑Val[M,b] where
  toFun x := (etes335_exist M a b x).choose
  map_add' x y := by
    apply etes335_post_sep M b
    intro S p h
    obtain ⟨w,hw,he⟩ := etes335_w M (ps[p,a]) (post[M,p,a] x) h
    obtain ⟨u,hu,hf⟩ := etes335_w M (ps[p,a]) (post[M,p,a] y) h
    rw [map_add, ← etes335_spec M a b x S p h w hw he, ← etes335_spec M a b y S p h u hu hf]
    exact (etes335_spec M a b (x+y) S p h (fun c => w c + u c)
      (fun {_ _} g => (map_add E[M,g].hom.hom _ _).trans (congrArg₂ (· + ·) (hw g) (hu g)))
      ((congrArg₂ (· + ·) he hf).trans (map_add _ _ _).symm)).symm
  map_smul' r x := by
    apply etes335_post_sep M b
    intro S p h
    obtain ⟨w,hw,he⟩ := etes335_w M (ps[p,a]) (post[M,p,a] x) h
    change _ = post[M,p,b] (r • _)
    rw [LinearMap.map_smulₛₗ, ← etes335_spec M a b x S p h w hw he]
    exact (etes335_spec M a b (r • x) S p h (fun c => p.hom r • w c)
      (fun {_ _} g => (map_smul E[M,g].hom.hom _ _).trans (congrArg (p.hom r • ·) (hw g)))
      ((congrArg (p.hom r • ·) he).trans (LinearMap.map_smulₛₗ _ _ _).symm)).symm

private def etes335_tr (p : etes335_Map T S) (a : Nd[T]) (b : Nd[S]) :
    ↑Val[M,a] →ₛₗ[p.hom] ↑Val[M,b] :=
  (etes335_move M (ps[p,a]) b).comp post[M,p,a]

private theorem etes335_tr_eq (p : etes335_Map T S) (a : Nd[T]) (b : Nd[S])
    (x : ↑Val[M,a]) : eqv[ps[p,a],post[M,p,a] x,b,etes335_tr M p a b x] :=
  (etes335_exist M (ps[p,a]) b _).choose_spec.1

private theorem etes335_tr_comp (p : etes335_Map T S) (q : etes335_Map S U)
    (a : Nd[T]) (b : Nd[S]) (c : Nd[U]) (x : ↑Val[M,a]) :
    etes335_tr M q b c (etes335_tr M p a b x) = etes335_tr M (p ≫ₜ q) a c x := by
  apply (etes335_exist M _ _ _).unique _ (etes335_tr_eq M (p ≫ₜ q) a c x)
  intro D t h w hw
  have u := etes335_tr_eq M p a b x D (q ≫ₜ t) h w hw
  have v := etes335_tr_eq M q b c (etes335_tr M p a b x) D t h w hw
  rw [etes335_post_comp] at u v ⊢
  exact u.trans v

private theorem etes335_tr_post (p : etes335_Map T S) (a : Nd[T]) (x : ↑Val[M,a]) :
    etes335_tr M p a (ps[p,a]) x = post[M,p,a] x :=
  (etes335_exist M _ _ _).unique (etes335_tr_eq M p a _ _) (fun _ _ _ _ _ => Iff.rfl)

private theorem etes335_tr_id (a : Nd[T]) (x : ↑Val[M,a]) :
    etes335_tr M (etes335_id T) a a x = x := by
  rw [show etes335_tr M (etes335_id T) a a x = post[M,etes335_id T,a] x from
    etes335_tr_post M (etes335_id T) a x]
  suffices e : post[M,etes335_id T,a] = LinearMap.id from LinearMap.congr_fun e x
  exact etes335_unique (etes335_gen_bc _ _) (etes335_post M (etes335_id T) a).choose_spec

private theorem etes335_tr_bc (p : etes335_Map T S) (a : Nd[T]) (b : Nd[S]) :
    etes335_BC (P := Val[M,a]) (Q := Val[M,b]) (etes335_tr M p a b) := by
  intro E _ h W t
  let c := ps[p,a]
  let i := etes335_id S
  have : RingHomCompTriple i.hom h h := ⟨rfl⟩
  obtain ⟨k,hk,uk⟩ := etes335_post_bc M p a h W t
  refine ⟨k.comp (etes335_tr M i b c),fun x => ?_,fun z hz => ?_⟩
  · rw [LinearMap.comp_apply,etes335_tr_comp]
    exact (congrArg k (etes335_tr_post M p a x)).trans (hk x)
  · have e : z.comp (etes335_tr M i c b) = k := by
      apply uk
      intro x
      rw [LinearMap.comp_apply,← etes335_tr_post,etes335_tr_comp]
      exact hz x
    refine LinearMap.ext fun x => ?_
    rw [← e,LinearMap.comp_apply,LinearMap.comp_apply,etes335_tr_comp]
    exact congrArg z (etes335_tr_id M _ x).symm

/- On a test admitting a presentation we have a finite projective with
canonical base changes to every other presented test over it. -/
private structure etes335_Atlas (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  C : etes335_Test f → Type u
  push : ∀ {T S}, etes335_Map T S → C T → C S
  cover : ∀ T : etes335_Test f, Ideal.span {r : T.B | Nonempty (C (etes335_loc T r))} = ⊤
  P : ∀ {T}, C T → ModuleCat.{u} T.B
  fin : ∀ {T} (a : C T), Module.Finite T.B (P a) ∧ Module.Projective T.B (P a)
  m : ∀ {T S} (p : etes335_Map T S) (a : C T) (b : C S), P a →ₛₗ[p.hom] P b
  bc : ∀ {T S} (p : etes335_Map T S) (a : C T) (b : C S), etes335_BC (m p a b)
  id : ∀ {T} (a : C T) x, m (etes335_id T) a a x = x
  comp : ∀ {T S U} (p : etes335_Map T S) (q : etes335_Map S U)
    (a : C T) (b : C S) (c : C U) x, m q b c (m p a b x) = m (p ≫ₜ q) a c x

private def etes335_atlas : etes335_Atlas f where
  C T := Nd[T]
  push p := etes335_push p
  cover T := by
    apply etes335_cover
    intro z
    obtain ⟨E,hE,_⟩ := etes335_neighbour (T := T) N z ⊤ trivial
    refine ⟨T.x ⁻¹' E.U,hE,E.U.isOpen.preimage T.x.continuous,fun r hr =>
      ⟨etes335_root ⟨E,?_⟩⟩⟩
    rintro _ ⟨y,rfl⟩
    exact hr (Set.mem_range_self y)
  P a := Val[M,a]
  fin := etes335_fin M
  m := etes335_tr M
  bc := etes335_tr_bc M
  id := etes335_tr_id M
  comp := etes335_tr_comp M

variable (D : etes335_Atlas f)
local notation:max "loc[" t "," r "]" => etes335_loc t r
local notation:max "inc[" t "," r "]" => etes335_inc t r

private theorem etes335_coverData (T : Test) :
    ∃ s : Finset T.B, Ideal.span (s : Set T.B) = ⊤ ∧
      Nonempty (∀ i : s, D.C (loc[T,i.val])) := by
  obtain ⟨s,h,hs⟩ := (Ideal.span_eq_top_iff_finite _).mp (D.cover T)
  exact ⟨s,hs,⟨fun i => (h i.property).some⟩⟩

private structure etes335_Cover (D : etes335_Atlas f) (T : Test) where
  s : Finset T.B
  hs : Ideal.span (s : Set T.B) = ⊤
  a : ∀ i : s, D.C (loc[T,i.val])

variable {D} (F : etes335_Cover D T)
local notation:max "ι[" i "]" => etes335_inc T (Subtype.val i)
local notation:max "L[" i "]" => etes335_loc T (Subtype.val i)

/- Matching tuples on a finite principal cover. Testing on every common
target avoids any choice of coordinates for the double intersections. -/
private def etes335_glue : Submodule T.B
    (∀ i : F.s, ↑((restrictScalars (ι[i]).hom).obj (D.P (F.a i)))) where
  carrier := {x | ∀ (i j : F.s) (S : Test) (p : etes335_Map (L[i]) S)
    (q : etes335_Map (L[j]) S) (b : D.C S), ι[i] ≫ₜ p = ι[j] ≫ₜ q →
      D.m p (F.a i) b (x i) = D.m q (F.a j) b (x j)}
  zero_mem' _ _ _ _ _ _ _ := (map_zero _).trans (map_zero _).symm
  add_mem' {_ _} hx hy i j S p q b h :=
    (map_add _ _ _).trans ((congrArg₂ (· + ·) (hx i j S p q b h)
      (hy i j S p q b h)).trans (map_add _ _ _).symm)
  smul_mem' r x hx i j S p q b h :=
    ((D.m p (F.a i) b).map_smulₛₗ ((ι[i]).hom r) (x i)).trans ((congrArg₂ (· • ·)
      (congrArg (fun t => etes335_Map.hom t r) h) (hx i j S p q b h)).trans
        ((D.m q (F.a j) b).map_smulₛₗ ((ι[j]).hom r) (x j)).symm)

private theorem etes335_lift_unique {r : T.B} {p q : etes335_Map (loc[T,r]) S}
    (e : inc[T,r] ≫ₜ p = inc[T,r] ≫ₜ q) : p = q := by
  apply etes335_ext
  apply IsLocalization.ringHom_ext (S := Localization.Away r) (Submonoid.powers r)
  exact congrArg etes335_Map.hom e

private theorem etes335_unit (r : T.B) : IsUnit ((inc[T,r]).hom r) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r

private theorem etes335_hit (p : etes335_Map T S) (h : IsLocalRing S.B) :
    ∃ (i : F.s) (q : etes335_Map (L[i]) S), ι[i] ≫ₜ q = p := by
  obtain ⟨r,hr,hu⟩ : ∃ r ∈ F.s, IsUnit (p.hom r) := by
    by_contra! e
    have le : Ideal.span (F.s : Set T.B) ≤ (IsLocalRing.maximalIdeal S.B).comap p.hom :=
      Ideal.span_le.mpr fun r hr => e r hr
    exact (IsLocalRing.maximalIdeal.isMaximal S.B).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by
        rw [← map_one p.hom]
        exact le (F.hs.symm ▸ Submodule.mem_top)))
  exact ⟨⟨r,hr⟩,etes335_lift p r hu⟩

private theorem etes335_sepP {a : D.C T} {x y : D.P a}
    (h : ∀ S (p : etes335_Map T S) (_ : IsLocalRing S.B) (b : D.C S),
      D.m p a b x = D.m p a b y) : x = y := by
  obtain ⟨_,_⟩ := D.fin a
  obtain ⟨n,b,d,hd⟩ := dual_frame (D.P a)
  rw [← hd x,← hd y]
  refine Finset.sum_congr rfl (fun i _ => congrArg (fun z : T.B => z • b i) ?_)
  apply etes335_sep (T := T)
  intro S p hs
  obtain ⟨u,hu⟩ := etes335_coord (D.bc p a (D.push p a)) (d i).hom
  exact (hu x).symm.trans ((congrArg u (h S p hs _)).trans (hu y))

private theorem etes335_evalGlue (x : etes335_glue F) (p : etes335_Map T S) (b : D.C S) :
    ∃! y : D.P b, ∀ (i : F.s) (U : Test) (q : etes335_Map S U)
      (l : etes335_Map (L[i]) U) (c : D.C U), p ≫ₜ q = ι[i] ≫ₜ l →
        D.m q b c y = D.m l (F.a i) c (x.val i) := by
  choose i l hl using fun U (q : etes335_Map S U) h => etes335_hit F (p ≫ₜ q) h
  let v U (q : etes335_Map S U) h := D.m (l U q h) (F.a (i U q h)) (D.push q b) (x.val _)
  have hv U (q : etes335_Map S U) h (j : F.s) (t : etes335_Map (L[j]) U)
      (e : p ≫ₜ q = ι[j] ≫ₜ t) : D.m t (F.a j) (D.push q b) (x.val j) = v U q h :=
    x.property j _ U t _ _ (e.symm.trans (hl U q h).symm)
  let s := p.hom '' (F.s : Set T.B)
  have hs : Ideal.span s = ⊤ := by rw [← Ideal.map_span,F.hs,Ideal.map_top]
  obtain ⟨y,hy,_⟩ := etes335_patch (D.fin b) (fun U q => D.P (D.push q b))
    (fun U q => D.m q b _) (fun U q => D.bc q b _) v s hs (by
      rintro ⟨_,j,hj,rfl⟩
      let t := inc[S,p.hom j]
      obtain ⟨w,hw⟩ := etes335_lift (p ≫ₜ t) j (etes335_unit _)
      refine ⟨D.m w (F.a ⟨j,hj⟩) (D.push t b) (x.val _),fun U q h =>
        ⟨D.m q (D.push t b) (D.push (t ≫ₜ q) b),D.comp _ _ _ _ _,?_⟩⟩
      erw [D.comp]
      exact hv U (t ≫ₜ q) h ⟨j,hj⟩ (w ≫ₜ q) (congrArg (· ≫ₜ q) hw.symm))
  refine ⟨y,?_,fun z hz => etes335_sepP (a := b) ?_⟩
  · intro j U q t c e
    apply etes335_sepP (a := c)
    intro V r hr d
    erw [D.comp,D.comp]
    have g := (hy V (q ≫ₜ r) hr).trans (hv V (q ≫ₜ r) hr j (t ≫ₜ r)
      (congrArg (· ≫ₜ r) e)).symm
    exact (D.comp _ (etes335_id V) b (D.push (q ≫ₜ r) b) d y).symm.trans
      ((congrArg (D.m (etes335_id V) _ d) g).trans (D.comp _ _ _ _ _ _))
  · intro U q h c
    rw [hz (i U q h) U q (l U q h) c (hl U q h).symm]
    exact (D.comp (l U q h) (etes335_id U) _ (D.push q b) c _).symm.trans
      ((congrArg (D.m (etes335_id U) _ c) (hy U q h).symm).trans (D.comp _ _ _ _ _ _))

private def etes335_P : ModuleCat.{u} T.B := ModuleCat.of T.B (etes335_glue F)
local notation:max "P₀[" z "]" => etes335_P z
private def etes335_proj (i : F.s) : ↑P₀[F] →ₛₗ[(ι[i]).hom] D.P (F.a i) where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem etes335_uniform {ι : Type*} [Finite ι] (p : ι → ℕ → Prop)
    (h : ∀ i, ∃ n, ∀ m ≥ n, p i m) : ∃ n, ∀ i, p i n := by
  choose n hn using h
  let := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup n,fun i => hn i _ (Finset.le_sup (f := n) (Finset.mem_univ i))⟩

private theorem etes335_kill (a : D.C T) (r : T.B) (x y : D.P a)
    (h : ∀ (S : Test) (p : etes335_Map T S) (b : D.C S), IsUnit (p.hom r) →
      D.m p a b x = D.m p a b y) :
    ∃ n : ℕ, ∀ m ≥ n, r ^ m • x = r ^ m • y := by
  let t := inc[T,r]
  let b := D.push t a
  have hl := etes335_loc_bc (B := Localization.Away r) (.powers r) (D.bc t a b)
  obtain ⟨⟨_,n,rfl⟩,he⟩ := hl.exists_of_eq (x₁ := x) (x₂ := y) (h _ t b (etes335_unit r))
  refine ⟨n,fun m hm => ?_⟩
  rw [← Nat.sub_add_cancel hm,pow_add,mul_smul,mul_smul]
  exact congrArg (r ^ (m-n) • ·) he

/- Extend a section from patch i to each patch j up to a power of the
i-th denominator. On double overlaps a further power kills the difference.
Finiteness gives one power working for every patch and pair. -/
private theorem etes335_clear (i : F.s) (x : D.P (F.a i)) (j : F.s) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ y : D.P (F.a j),
      ∀ (S : Test) (p : etes335_Map (L[i]) S) (q : etes335_Map (L[j]) S)
        (b : D.C S), ι[i] ≫ₜ p = ι[j] ≫ₜ q →
          D.m q (F.a j) b y = (ι[j] ≫ₜ q).hom i.val ^ m • D.m p (F.a i) b x := by
  let r := (ι[j]).hom i.val
  let t := inc[L[j],r]
  obtain ⟨w,hw⟩ := etes335_lift (ι[j] ≫ₜ t) i.val (etes335_unit r)
  let b := D.push t (F.a j)
  have h := etes335_loc_bc (B := Localization.Away r) (.powers r) (D.bc t (F.a j) b)
  obtain ⟨⟨y,⟨_,n,rfl⟩⟩,hy⟩ := h.surj (D.m w (F.a i) b x)
  have e : D.m t (F.a j) b y = t.hom (r ^ n) • D.m w (F.a i) b x := hy.symm
  refine ⟨n,fun m hm => ⟨r ^ (m-n) • y,fun S p q c eq => ?_⟩⟩
  have hu : IsUnit (q.hom r) := by
    change IsUnit ((ι[j] ≫ₜ q).hom i.val)
    rw [← eq]
    exact (etes335_unit i.val).map p.hom
  obtain ⟨l,rfl⟩ := etes335_lift q r hu
  have hp : w ≫ₜ l = p := etes335_lift_unique
    ((congrArg (· ≫ₜ l) hw).trans eq.symm)
  have he := congrArg (D.m l b c) e
  rw [D.comp,LinearMap.map_smulₛₗ,D.comp,hp] at he
  rw [LinearMap.map_smulₛₗ,he,smul_smul]
  change _ = (t ≫ₜ l).hom r ^ m • _
  rw [map_pow,map_pow,map_pow]
  change ((t ≫ₜ l).hom r ^ (m-n) * (t ≫ₜ l).hom r ^ n) • _ = _
  rw [← pow_add,Nat.sub_add_cancel hm]

private theorem etes335_pair (i j : F.s) (r : T.B)
    (x : D.P (F.a i)) (y : D.P (F.a j))
    (h : ∀ (S : Test) (p : etes335_Map (L[i]) S) (q : etes335_Map (L[j]) S) (b : D.C S),
      ι[i] ≫ₜ p = ι[j] ≫ₜ q → IsUnit ((ι[i] ≫ₜ p).hom r) →
      D.m p (F.a i) b x = D.m q (F.a j) b y) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ (S : Test) (p : etes335_Map (L[i]) S) (q : etes335_Map (L[j]) S)
      (b : D.C S), ι[i] ≫ₜ p = ι[j] ≫ₜ q →
        D.m p (F.a i) b ((ι[i]).hom (r ^ m) • x) =
        D.m q (F.a j) b ((ι[j]).hom (r ^ m) • y) := by
  let t := inc[L[i],(ι[i]).hom j.val]
  obtain ⟨w,hw⟩ := etes335_lift (ι[i] ≫ₜ t) j.val (etes335_unit _)
  let a := D.push t (F.a i)
  obtain ⟨n,hn⟩ := etes335_kill (D := D) a ((ι[i] ≫ₜ t).hom r)
    (D.m t (F.a i) a x) (D.m w (F.a j) a y) (by
      intro S p b hu
      rw [D.comp,D.comp]
      exact h S _ _ b (congrArg (· ≫ₜ p) hw.symm) hu)
  refine ⟨n,fun m hm S p q b e => ?_⟩
  have hu : IsUnit ((ι[i] ≫ₜ p).hom j.val) := by
    rw [e]
    exact (etes335_unit j.val).map q.hom
  obtain ⟨l,rfl⟩ := etes335_lift p ((ι[i]).hom j.val) hu
  have hq : w ≫ₜ l = q := etes335_lift_unique ((congrArg (· ≫ₜ l) hw).trans e)
  have he := congrArg (D.m l a b) (hn m hm)
  rw [LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ,D.comp,D.comp,hq,← map_pow] at he
  rw [LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ]
  exact he.trans (congrArg (· • D.m q _ b y) (congrArg (fun u => etes335_Map.hom u (r^m)) e))

private theorem etes335_surj (i : F.s) (x : D.P (F.a i)) :
    ∃ (m : ℕ) (y : etes335_glue F), y.val i = (ι[i]).hom (i.val ^ m) • x := by
  classical
  obtain ⟨n,hn⟩ := etes335_uniform _ (etes335_clear F i x)
  choose y hy using hn
  have hh (j k : F.s) (S : Test) (p : etes335_Map (L[j]) S) (q : etes335_Map (L[k]) S)
      (b : D.C S) (e : ι[j] ≫ₜ p = ι[k] ≫ₜ q) (hu : IsUnit ((ι[j] ≫ₜ p).hom i.val)) :
      D.m p (F.a j) b (y j) = D.m q (F.a k) b (y k) := by
    obtain ⟨l,hl⟩ := etes335_lift _ _ hu
    rw [hy j S l p b hl,hy k S l q b (hl.trans e),e]
  obtain ⟨m,hm⟩ := etes335_uniform (ι := (↥F.s × ↥F.s)) _ (fun z =>
    etes335_pair F z.1 z.2 i.val (y z.1) (y z.2) (hh _ _))
  refine ⟨m+n,⟨fun j => (ι[j]).hom (i.val ^ m) • y j,fun j k => hm (j,k)⟩,?_⟩
  have e := hy i _ (etes335_id _) (etes335_id _) (F.a i) rfl
  rw [D.id,D.id] at e
  change (ι[i]).hom (i.val ^ m) • y i = _
  rw [e,pow_add,map_mul,mul_smul,map_pow (ι[i]).hom i.val n]
  rfl

private theorem etes335_inj (i : F.s) (x y : etes335_glue F) (h : x.val i = y.val i) :
    ∃ n : ℕ, i.val ^ n • x = i.val ^ n • y := by
  have k (j : F.s) : ∃ n : ℕ, ∀ m ≥ n,
      (ι[j]).hom i.val ^ m • (show D.P (F.a j) from x.val j) =
      (ι[j]).hom i.val ^ m • (show D.P (F.a j) from y.val j) := by
    apply etes335_kill (a := F.a j)
    intro S p b hu
    obtain ⟨q,hq⟩ := etes335_lift (ι[j] ≫ₜ p) i.val hu
    exact (x.property i j S q p b hq).symm.trans
      ((congrArg (D.m q (F.a i) b) h).trans (y.property i j S q p b hq))
  obtain ⟨n,hn⟩ := etes335_uniform _ k
  refine ⟨n,Subtype.ext (funext fun j => ?_)⟩
  have e := hn j
  rw [← map_pow] at e
  exact e

private theorem etes335_localized (i : F.s) :
    IsLocalizedModule (.powers i.val) (etes335_lin (B := Localization.Away i.val)
      (P := P₀[F]) (Q := D.P (F.a i)) (etes335_proj F i)) where
  map_units s := by
    let B := Localization.Away i.val
    let Q : ModuleCat.{u} B := D.P (F.a i)
    let V := (restrictScalars (algebraMap T.B B)).obj Q
    let : Module B V := inferInstanceAs (Module B Q)
    let : IsScalarTower T.B B V := ⟨fun x y z => by
      change (x • y) • (show Q from z) = algebraMap T.B B x • y • (show Q from z)
      rw [Algebra.smul_def,mul_smul]⟩
    exact (IsLocalization.map_units B s).map (Algebra.lsmul T.B (A := B) T.B V)
  surj x := by
    obtain ⟨m,y,he⟩ := etes335_surj F i x
    exact ⟨⟨y,⟨i.val ^ m,m,rfl⟩⟩,he.symm⟩
  exists_of_eq {x y} e := by
    obtain ⟨m,hm⟩ := etes335_inj F i x y e
    exact ⟨⟨i.val ^ m,m,rfl⟩,hm⟩

private theorem etes335_proj_bc (i : F.s) :
    etes335_BC (P := P₀[F]) (Q := D.P (F.a i)) (etes335_proj F i) :=
  etes335_bc_loc (B := Localization.Away i.val) (.powers i.val) (etes335_localized F i)

private theorem etes335_finite : Module.Finite T.B ↑P₀[F] ∧ Module.Projective T.B ↑P₀[F] := by
  let B (i : F.s) := Localization.Away i.val
  let W (i : F.s) : ModuleCat.{u} (B i) := D.P (F.a i)
  let (i : F.s) : Module T.B (W i) := Module.compHom _ (algebraMap T.B (B i))
  let (i : F.s) : IsScalarTower T.B (B i) (W i) := ⟨fun x y z => by
    change (x • y) • z = algebraMap T.B (B i) x • y • z
    rw [Algebra.smul_def,mul_smul]⟩
  let a (i : F.s) : ↑P₀[F] →ₗ[T.B] W i := etes335_lin (B := B i)
    (P := P₀[F]) (Q := W i) (etes335_proj F i)
  have : ∀ i : F.s, IsLocalizedModule (.powers i.val) (a i) := etes335_localized F
  have fin (i : F.s) : Module.Finite (B i) (W i) := (D.fin (F.a i)).1
  have proj (i : F.s) : Module.Projective (B i) (W i) := (D.fin (F.a i)).2
  have hp : Module.FinitePresentation T.B ↑P₀[F] :=
    Module.FinitePresentation.of_localizationSpan' _ F.hs (Rₚ := B) a
      (fun i => Module.finitePresentation_of_projective (B i) (W i))
  have hf : Module.Flat T.B ↑P₀[F] := Module.flat_of_isLocalized_span _ _ _ F.hs
    (fun i => ↑(W i)) a (fun i => Module.Flat.trans T.B (B i) (W i))
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

private def etes335_atMap (p : etes335_Map T S) (b : D.C S) : ↑P₀[F] →ₛₗ[p.hom] D.P b where
  toFun x := (etes335_evalGlue F x p b).choose
  map_add' x y := by
    symm
    apply (etes335_evalGlue F _ p b).unique _ (etes335_evalGlue F _ p b).choose_spec.1
    intro i U q l c e
    rw [map_add,(etes335_evalGlue F x p b).choose_spec.1 i U q l c e,
      (etes335_evalGlue F y p b).choose_spec.1 i U q l c e]
    exact (map_add (D.m l _ c) _ _).symm
  map_smul' r x := by
    symm
    apply (etes335_evalGlue F _ p b).unique _ (etes335_evalGlue F _ p b).choose_spec.1
    intro i U q l c e
    rw [LinearMap.map_smulₛₗ,(etes335_evalGlue F x p b).choose_spec.1 i U q l c e]
    exact (congrArg (· • D.m l (F.a i) c (x.val i)) (congrArg (fun u => etes335_Map.hom u r) e)).trans
      ((D.m l (F.a i) c).map_smulₛₗ ((ι[i]).hom r) (x.val i)).symm

private theorem etes335_at_comp (p : etes335_Map T S) (q : etes335_Map S U)
    (b : D.C S) (c : D.C U) (x : ↑P₀[F]) :
    D.m q b c (etes335_atMap F p b x) = etes335_atMap F (p ≫ₜ q) c x := by
  apply (etes335_evalGlue F x (p ≫ₜ q) c).unique _ (etes335_evalGlue F x _ c).choose_spec.1
  intro i V t l d e
  rw [D.comp]
  exact (etes335_evalGlue F x p b).choose_spec.1 i V (q ≫ₜ t) l d e

private theorem etes335_at_proj (i : F.s) (x : ↑P₀[F]) :
    etes335_atMap F ι[i] (F.a i) x = etes335_proj F i x := by
  symm
  apply (etes335_evalGlue F x _ _).unique _ (etes335_evalGlue F x _ _).choose_spec.1
  exact fun j V t l d e => x.property i j V t l d e

private theorem etes335_at_bc (p : etes335_Map T S) (b : D.C S) :
    etes335_BC (P := P₀[F]) (Q := D.P b) (etes335_atMap F p b) := by
  apply etes335_bc_local (p.hom '' (F.s : Set T.B)) (by rw [← Ideal.map_span,F.hs,Ideal.map_top])
  rintro ⟨_,r,hr,rfl⟩
  let i : F.s := ⟨r,hr⟩
  let t := inc[S,p.hom r]
  let c := D.push t b
  obtain ⟨q,hq⟩ := etes335_lift (p ≫ₜ t) r (etes335_unit _)
  refine ⟨D.P c,D.m t b c,D.bc t b c,etes335_atMap F (p ≫ₜ t) c,?_,
    etes335_at_comp F p t b c⟩
  apply etes335_bc_comp (etes335_proj_bc F i) (D.bc q (F.a i) c) (congrArg etes335_Map.hom hq)
  intro x
  rw [← etes335_at_proj,etes335_at_comp]
  exact congrArg (fun k => etes335_atMap F k c x) hq

variable (H : etes335_Cover D S)
private def etes335_transition (p : etes335_Map T S) : etes335_glue F →ₛₗ[p.hom] etes335_glue H where
  toFun x := ⟨fun j => etes335_atMap F (p ≫ₜ inc[S,j.val]) (H.a j) x,by
    intro j k U q l c e
    exact (etes335_at_comp F (p ≫ₜ inc[S,j.val]) q (H.a j) c x).trans ((congrArg
      (fun u => etes335_atMap F (p ≫ₜ u) c x) e).trans (etes335_at_comp F (p ≫ₜ inc[S,k.val]) l (H.a k) c x).symm)⟩
  map_add' x y := Subtype.ext (funext fun j => map_add (etes335_atMap F (p ≫ₜ inc[S,j.val]) (H.a j)) x y)
  map_smul' r x := Subtype.ext (funext fun j =>
    (etes335_atMap F (p ≫ₜ inc[S,j.val]) (H.a j)).map_smulₛₗ r x)

private theorem etes335_transition_bc (p : etes335_Map T S) :
    etes335_BC (P := P₀[F]) (Q := P₀[H]) (etes335_transition F H p) := by
  apply etes335_bc_local _ H.hs
  intro i
  let j : H.s := ⟨i.val,i.property⟩
  exact ⟨D.P (H.a j),etes335_proj H j,etes335_proj_bc H j,
    etes335_atMap F (p ≫ₜ inc[S,j.val]) (H.a j),etes335_at_bc F (p ≫ₜ inc[S,j.val]) (H.a j),fun _ => rfl⟩

private theorem etes335_transition_at (p : etes335_Map T S) (q : etes335_Map S U)
    (c : D.C U) (x : ↑P₀[F]) :
    etes335_atMap H q c (etes335_transition F H p x) = etes335_atMap F (p ≫ₜ q) c x := by
  symm
  apply (etes335_evalGlue H _ q c).unique _ (etes335_evalGlue H _ _ _).choose_spec.1
  intro i V l t d e
  rw [etes335_at_comp]
  exact (congrArg (fun u => etes335_atMap F (p ≫ₜ u) d x) e).trans
    (etes335_at_comp F (p ≫ₜ inc[S,i.val]) t (H.a i) d x).symm

private theorem etes335_transition_id (x : ↑P₀[F]) :
    etes335_transition F F (etes335_id T) x = x :=
  Subtype.ext (funext fun i => etes335_at_proj F i x)

private theorem etes335_transition_comp (K : etes335_Cover D U)
    (p : etes335_Map T S) (q : etes335_Map S U) (x : ↑P₀[F]) :
    etes335_transition F K (p ≫ₜ q) x = etes335_transition H K q (etes335_transition F H p x) :=
  Subtype.ext (funext fun i => (etes335_transition_at F H p (q ≫ₜ inc[U,i.val]) (K.a i) x).symm)

/- Evaluation on universal tests gives the desired cartesian diagram. -/
private theorem etes335_arrow_exists {i j : Jₑ} (g : i ⟶ j) :
    ∃ p : etes335_Map (etes335_test i) (etes335_test j),
      p.hom = ((etaleFactorialPD f).map g.op.op).hom ∧
      ∀ v, (etes335_univ j).lift (PartII.Chapter2.Chart.substitute g.1.1 g.1.2 v) =
        p.hom ((etes335_univ i).lift v) := by
  obtain ⟨p,hp⟩ := etes335_point (etes335_restrict (etes335_univ j) (i := i) g)
  refine ⟨p,?_,fun v => (hp v).symm⟩
  have h := etes335_compat p (etes335_univ i) (etes335_univ j) g (fun v => (hp v).symm)
  erw [etes335_id_ev,etes335_id_ev] at h
  exact h.symm

private def etes335_arrow {i j : Jₑ} (g : i ⟶ j) :
    etes335_Map (etes335_test i) (etes335_test j) :=
  let p := (etes335_arrow_exists g).choose
  { hom := ((etaleFactorialPD f).map g.op.op).hom
    dp := (etes335_arrow_exists g).choose_spec.1 ▸ p.dp
    le := p.le
    scal := by rw [← (etes335_arrow_exists g).choose_spec.1]; exact p.scal
    w := by
      generalize_proofs h
      revert h
      rw [← (etes335_arrow_exists g).choose_spec.1]
      exact fun _ => p.w }

private def etes335_coverOf (D : etes335_Atlas f) (T : Test) : etes335_Cover D T :=
  ⟨(etes335_coverData D T).choose,(etes335_coverData D T).choose_spec.1,
    (etes335_coverData D T).choose_spec.2.some⟩

local notation:max "cov[" d "," i "]" => etes335_coverOf d (etes335_test i)
local notation:max "EtR" => etaleFactorialPD f
private def etes335_valueAt (D : etes335_Atlas f) (i : Jₑ) : ModuleCat.{u} ((EtR).obj (idx[i])) :=
  P₀[cov[D,i]]

private def etes335_mapHom (p : etes335_Map T S) (F : etes335_Cover D T) (H : etes335_Cover D S) :
    P₀[F] ⟶ (restrictScalars p.hom).obj P₀[H] :=
  ofHom (X := P₀[F]) (Y := (restrictScalars p.hom).obj P₀[H])
    ⟨(etes335_transition F H p).toAddHom,fun r x => (etes335_transition F H p).map_smulₛₗ r x⟩

private def etes335_system (D : etes335_Atlas f) :
    PresheafOfModules.{u} ((EtR) ⋙ forget₂ _ RingCat) where
  obj i := etes335_valueAt D i.unop.unop
  map {i j} g := etes335_mapHom (etes335_arrow g.unop.unop) cov[D,i.unop.unop] cov[D,j.unop.unop]
  map_id i := by
    have e : etes335_arrow (𝟙 i.unop.unop) = etes335_id _ :=
      etes335_ext (congrArg CommRingCat.Hom.hom ((EtR).map_id i))
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun p => etes335_transition cov[D,i.unop.unop] cov[D,i.unop.unop] p x)
      e).trans (etes335_transition_id _ _)
  map_comp {i j k} g h := by
    have e : etes335_arrow (g.unop.unop ≫ h.unop.unop) =
        etes335_arrow g.unop.unop ≫ₜ etes335_arrow h.unop.unop :=
      etes335_ext (congrArg CommRingCat.Hom.hom ((EtR).map_comp g h))
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun p => etes335_transition cov[D,i.unop.unop] cov[D,k.unop.unop] p x)
      e).trans (etes335_transition_comp cov[D,i.unop.unop] cov[D,j.unop.unop] cov[D,k.unop.unop]
        (etes335_arrow g.unop.unop) (etes335_arrow h.unop.unop) x)

private theorem etes335_cart (D : etes335_Atlas f) :
    FiniteCartesian (EtR) (etes335_system D) := by
  refine ⟨fun i => etes335_finite cov[D,i.unop.unop],fun {i j} g => ?_⟩
  exact etes335_bc_iso (etes335_transition_bc cov[D,i.unop.unop] cov[D,j.unop.unop]
    (etes335_arrow g.unop.unop)) (chartPullback_one_tmul (EtR) (etes335_system D) g)

private theorem etes335_idIso {R : Type u} [CommRing R] {P Q : ModuleCat.{u} R}
    {g : R →+* R} (e : g = RingHom.id R) (a : P →ₛₗ[g] Q) (h : etes335_BC a) :
    ∃ i : P ≅ Q, ∀ x, i.hom x = a x := by
  subst g
  obtain ⟨k,hk,_⟩ := h (RingHom.id R) P LinearMap.id
  have w : a.comp k = LinearMap.id := etes335_unique h (fun x => congrArg a (hk x))
  exact ⟨⟨ofHom a,ofHom k,ModuleCat.hom_ext (LinearMap.ext hk),ModuleCat.hom_ext w⟩,fun _ => rfl⟩

local notation:max "uT[" i "]" => etes335_test (Functor.obj (V₀) i)
private def etes335_openNode (i : Jₒ) : Nd[uT[i]] :=
  let a := etes335_univ ((V₀).obj i)
  have h : Set.range (uT[i]).x ⊆ i.1.1.U := by
    rw [← i.1.1.affine.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    exact Set.mem_range_self (sp[a.b] z)
  ⟨i,le_rfl,h,a.lift,fun v => (a.eq v).trans (RingHom.congr_fun
    (etes335_buniq N (T := uT[i]) (c := i.1.1) h a.b rfl) v.2.val)⟩

private theorem etes335_openId (i : Jₒ) :
    etes335_ev (etes335_raw (etes335_openNode i)) = RingHom.id Q[(V₀).obj i] := by
  let a := etes335_raw (etes335_openNode i)
  let b := etes335_univ ((V₀).obj i)
  have e := etes335_compat (etes335_id _) a b (𝟙 ((V₀).obj i)) (fun _ => rfl)
  erw [(EtR).map_id (idx[(V₀).obj i])] at e
  exact (show etes335_ev a = etes335_ev b from e.symm).trans (etes335_id_ev _)

private theorem etes335_tr_step (p : etes335_Map T S) (a : Nd[T]) (b : Nd[S])
    (g : etes335_Step (ps[p,a]) b) (x : M₀[M,a.i]) :
    etes335_tr M p a b (G₀[M,a] x) = G₀[M,b] (M.data.m g.g x) := by
  have h := (etes335_exist M _ _ _).unique (etes335_tr_eq M p a b (G₀[M,a] x))
    (etes335_link M g (post[M,p,a] (G₀[M,a] x)))
  exact h.trans ((congrArg E[M,g].hom ((etes335_post M p a).choose_spec x)).trans
    ((etes335_iso M g).choose_spec _))

private def etes335_openStep {i j : Jₒ} (g : i ⟶ j) :
    etes335_Step (ps[etes335_arrow ((V₀).map g),etes335_openNode i]) (etes335_openNode j) where
  g := g
  eq v := by
    let l := (V₀).map g
    exact ((etes335_arrow_exists l).choose_spec.2 v).trans
      (RingHom.congr_fun (etes335_arrow_exists l).choose_spec.1 _)

private theorem etes335_atIso (M : etes335_View N f) (a : Nd[T])
    (F : etes335_Cover (etes335_atlas M) T) :
    ∃ e : P₀[F] ≅ Val[M,a], ∀ x, e.hom x = etes335_atMap F (etes335_id T) a x :=
  etes335_idIso rfl (etes335_atMap F (etes335_id T) a) (etes335_at_bc F (etes335_id T) a)

private theorem etes335_genIso {R : Type u} [CommRing R] (g : R →+* R)
    (P : ModuleCat.{u} R) (e : g = RingHom.id R) :
    ∃ b : P ≅ (extendScalars g).obj P, ∀ x, b.hom x = etes335_gen g P x :=
  etes335_idIso e (etes335_gen g P) (etes335_gen_bc g P)

private theorem etes335_conj {R : Type u} [CommRing R] {P Q L : ModuleCat.{u} R}
    (x : P → L) (y : Q → L)
    (h : ∃ e : P ≅ L, ∀ z, e.hom z = x z) (k : ∃ e : Q ≅ L, ∀ z, e.hom z = y z) :
    ∃ e : P ≅ Q, ∀ z, y (e.hom z) = x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a ≪≫ b.symm,fun z => ?_⟩
  exact (hb _).symm.trans ((congrArg (fun m => m (a.hom z)) b.inv_hom_id).trans (ha z))

/- Reindexing through a general functor first keeps the comparison of
the two module types independent of the size of the PD presentation. -/
private structure etes335_Input (N : AllOrders.Normalized G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] where
  d : etes335_Data (K := ((DiagonalChart (completedCrystalSpace N f).toBase × SimplexCategory) × ℕᵒᵈ))
    (((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op.op ⋙ etaleFactorialPD f)

variable (Z : etes335_Input N f)
local notation "ViewZ" => etes335_view Z.d
local notation "AZ" => etes335_atlas (ViewZ)
local notation:max "node[" i "]" => etes335_openNode i
local notation:max "oCov[" i "]" => etes335_coverOf (AZ) (uT[i])

private def etes335_reindex {K J : Type*} [Category* K] [Category* J]
    (V : K ⥤ J) (R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}) (W : etes335_Data (V.op.op ⋙ R)) (i : K) :
    ModuleCat.{u} (R.obj (idx[V.obj i])) := W.P i

private def etes335_Zmod (i : Jₒ) : ModuleCat.{u} ((EtR).obj (idx[(V₀).obj i])) :=
  etes335_reindex (V₀) (EtR) Z.d i

private theorem etes335_compare (i : Jₒ) :
    ∃ e : etes335_valueAt (AZ) ((V₀).obj i) ≅ etes335_Zmod Z i,
      ∀ x, G₀[ViewZ,node[i]] (e.hom x) =
        etes335_atMap oCov[i] (etes335_id (uT[i])) (node[i]) x := by
  exact etes335_conj (P := P₀[oCov[i]]) (Q := etes335_Zmod Z i) (L := Val[ViewZ,node[i]])
    (etes335_atMap oCov[i] (etes335_id (uT[i])) (node[i])) G₀[ViewZ,node[i]]
    (etes335_atIso (ViewZ) (node[i]) oCov[i])
    (etes335_genIso ((ViewZ).ev (node[i])) (etes335_Zmod Z i) (etes335_openId i))

local notation:max "cmp[" z "," i "]" => Exists.choose (etes335_compare z i)
private theorem etes335_natural {i j : Jₒ} (g : i ⟶ j) (x : ↑P₀[oCov[i]]) :
    cmp[Z,j].hom (etes335_transition oCov[i] oCov[j] (etes335_arrow ((V₀).map g)) x) =
    Z.d.m g (cmp[Z,i].hom x) := by
  let a := node[i]
  let b := node[j]
  let p := etes335_arrow ((V₀).map g)
  obtain ⟨e,he⟩ := etes335_genIso ((ViewZ).ev b) (etes335_Zmod Z j) (etes335_openId j)
  apply e.toLinearEquiv.injective
  refine (he _).trans (Eq.trans ?_ (he _).symm)
  have t := etes335_tr_step (ViewZ) p a b (etes335_openStep g) (cmp[Z,i].hom x)
  exact ((etes335_compare Z j).choose_spec _).trans
    ((etes335_transition_at oCov[i] oCov[j] p (etes335_id _) b x).trans
      ((etes335_at_comp oCov[i] (etes335_id _) p a b x).symm.trans
        ((congrArg (etes335_tr (ViewZ) p a b) ((etes335_compare Z i).choose_spec x).symm).trans t)))

public section
variable (f N)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Every finite projective
cartesian system on the open presentations extends to the affine étale
presentations, simultaneously in the simplex and positive factorial orders. -/
theorem etaleFactorialRes_essSurj :
    (res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).EssSurj := by
  constructor
  intro L
  let Z : etes335_Input N f := ⟨etes335_data (RingDiag) L⟩
  let D := etes335_atlas (etes335_view Z.d)
  let Y : ObjectProperty.FullSubcategory (FiniteCartesian (EtR)) :=
    ⟨etes335_system D,etes335_cart D⟩
  refine ⟨Y,⟨ObjectProperty.isoMk _ (PresheafOfModules.isoMk
    (M₁ := ((res (V₀).op (EtR)).obj Y).obj) (M₂ := L.obj)
    (fun i => cmp[Z,i.unop.unop]) ?_)⟩⟩
  intro i j g
  apply ConcreteCategory.hom_ext
  exact etes335_natural Z g.unop.unop

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Restriction to affine open
presentations is an equivalence on the factorially completed PD diagonals. -/
theorem etaleRes_isEquivalence :
    (res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence :=
  (etaleRes_isEquivalence_iff_factorial_essSurj f N).mpr (etaleFactorialRes_essSurj f N)

end
end Tests

public section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) [Smooth f]
  (D : AdicCharts (completedCrystalSpace N f))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Evaluation on the special
fibre identifies étale stratifications with the Taylor bundles over the
original residue ring. -/
theorem etaleEvaluation_isEquivalence (hc : G.IsICrystalline) :
    (etaleEvaluation f N D hc).IsEquivalence :=
  (etaleTaylorModelOfDescent f N D hc (etaleRes_isEquivalence f N)).isEquivalence_inverse

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The equivalence in the
direction of evaluation, with inverse given by the Taylor construction. -/
@[expose] def etaleTaylor_equivalence (hc : G.IsICrystalline) :
    EtaleStratified N f ≌ UncompletedTaylorBundle N f :=
  (etaleTaylorModelOfDescent f N D hc (etaleRes_isEquivalence f N)).symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Each Taylor bundle has
a stratified lift unique up to unique isomorphism over its identity. -/
theorem etale_taylorFibre_exists_unique (hc : G.IsICrystalline)
    (M : UncompletedTaylorBundle N f) :
    ∃ T : EtaleStratified N f, ∃ a : (etaleEvaluation f N D hc).obj T ≅ M,
      ∀ (T' : EtaleStratified N f) (b : (etaleEvaluation f N D hc).obj T' ≅ M),
        ∃! e : T ≅ T', (etaleEvaluation f N D hc).map e.hom ≫ b.hom = a.hom :=
  etale_taylorFibre_exists_unique_of_descent f N D hc (etaleRes_isEquivalence f N) M

open Monoidal in
/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The inverse equivalence
from Taylor bundles to stratifications and its evaluation functor preserve
tensor products, the unit and the symmetry. -/
theorem etale_taylorModel_symmetricMonoidalEquivalence (hc : G.IsICrystalline) :
    let F := uncompletedTaylorModel N f hc D
    let E := uncompletedBundleEquivalence N f
    letI := F.monoidal
    letI := F.symmetric
    letI := transport E.symm
    letI : SymmetricCategory (UncompletedTaylorBundle N f) :=
      Transported.instSymmetricCategory E.symm
    let t := (etaleTaylor_equivalence f N D hc).symm
    ∃ (b : t.functor.Braided) (c : t.inverse.Braided),
      @Equivalence.IsMonoidal _ _ _ _ _ _ t b.toMonoidal c.toMonoidal :=
  etale_taylorModel_symmetricMonoidalEquivalence_of_descent f N D hc (etaleRes_isEquivalence f N)

end

open Polynomial in
/-- Paper: Complete Example II.1.2.2.1, p. 141 and Theorem II.3.4.1.3,
p. 183. On the affine line over the incomplete cyclotomic prism the two
proper basic opens cover. Both comparison functors are equivalences
and the unit system at every order has a unique automorphism over its evaluation. -/
public theorem etale_taylorEssSurj_witness :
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
          c.U ≠ ⊤ ∧ d.U ≠ ⊤ ∧ c.U ⊔ d.U = ⊤ ∧
          (res ((openSimplex g N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD g)).EssSurj ∧
          (res (openSimplex g N).op (etaleCompletedPD g)).IsEquivalence ∧
          (etaleEvaluation g N D hc).IsEquivalence ∧
          let p := changeSystem (CategoryTheory.Prod.fst
            (PartII.Chapter2.Chart g × SimplexCategory) ℕᵒᵈ).op.op (etaleProjection g)
          ∃ T : EtaleStratified N g,
            Nonempty (p.obj T ≅ (⟨_, finiteCartesian_unit (etaleFactorialPD g)⟩)) ∧
            ∃! i : T ≅ T, (etaleEvaluation g N D hc).map i.hom = 𝟙 _ := by
  obtain ⟨G,hJ,hI,hi,N,hc,e,hg,D,c,d,hc',hd,h₁,h₂,h₃,_,hu⟩ := etale_taylorDescent_witness
  exact ⟨G,hJ,hI,hi,N,hc,e,hg,D,c,d,hc',hd,h₁,h₂,h₃,etaleFactorialRes_essSurj _ N,
    etaleRes_isEquivalence _ N,etaleEvaluation_isEquivalence _ N D hc,hu⟩

end Masullo.ADIV.CompletionBridge
