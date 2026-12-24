module

public import Masullo.PartI.Chapter3.FrameChange.ChCrystalAttachment_Descent

/-! # Attachment of a quasi-nilpotent q-connection to a Chatzistamatiou crystal

Complete I.3.5.6.2, pp. 110–111. Recover the operators by evaluating
Taylor transport along the coordinate dilations. Evaluation of the
descended crystal realizes the prescribed Taylor comparison.

The last section tests essential surjectivity for the larger target
`ChFrameModule`, where a comparison may fail the diagonal identity.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets TaylorCrystal
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
local instance instPrimeChRecovery (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R} {a : Lift p F}

section BaseChange

private def rest {T U : ChTest p R} (C : ChCrystal p R) (u : T ⟶ U) :
    chValue C T →+ chValue C U := (C.obj.map u.op.op).hom.toAddMonoidHom

private def bc {T U : ChTest p R} (C : ChCrystal p R) (u : T ⟶ U) :
    (extendScalars χ(u)).obj (chValue C T) ≅ chValue C U :=
  (CrystalEvaluation.baseChange (chRings p R) u.op.op).app C

private theorem bc_gen {T U : ChTest p R} (C : ChCrystal p R) (u : T ⟶ U) (x : chValue C T) :
    (bc C u).hom (gen χ(u) (chValue C T) x) = rest C u x :=
  extension_gen χ(u) (M := chValue C T) (N := chValue C U) (C.obj.map u.op.op) x

end BaseChange

open Attachment

section Recovery

local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)
local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X * Lift.chart a c(p,R,x(F,i))

private theorem shift_base (a : Lift p F) (i : Fin d) :
    ρ(a.dilation i).comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom := by
  have c := shift_right (Lift.endpoint a) i
  have e := legEndpoints (a := a) (T := a.chTest) (Lift.pd a).preg (a.chDilation i) (𝟙 _)
  refine Endpoints.eq_of_coordinates (T := Lift.pd a) (F := F)
    ⟨e.first, c.second, ?_, e.x, c.y⟩ ?_
  · intro z
    have h := Ideal.add_mem a.T.pair.ideal (e.agree z) (c.agree z)
    erw [sub_add_sub_cancel] at h
    exact h
  intro j
  change ρ(a.dilation i) (a.includeBase (F.lift.t j)) = a.includeBase (F.lift.shift i (F.lift.t j))
  rw [Lift.inc_t a, a.scale, F.lift.shift_t]
  split
  · rw [map_mul, Lift.inc_q a, Lift.inc_t a]
  · rw [one_mul, Lift.inc_t a]

private theorem step_regular (a : Lift p F) (i : Fin d) : IsRegular step(a,i) := by
  let A := mixedTest F F p.val
  obtain ⟨g,hg⟩ := Lift.leg a A.test A.right A.endpoints.second
  let t := A.toTest (Lift.endpoint a)
  have ht : t.comp g = RingHom.id _ := by
    have he := (A.toTest_spec (Lift.endpoint a)).2.2.2
    apply Lift.ext_map a (Lift.pd a)
    · erw [← Lift.inc_q a, ← RingHom.comp_apply, RingHom.comp_assoc, hg, he, Lift.inc_q a]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc, hg, he, RingHom.id_comp]
  have hu : g step(a,i) = (A.test.q-1) * A.right (F.lift.t i) := by
    erw [map_mul, ← Lift.inc_t a, ← RingHom.comp_apply, hg, Lift.h_eq a, map_sub, map_one,
      ← Lift.inc_q a, ← RingHom.comp_apply, hg, A.endpoints.second]
  have htg (x) : t (g x) = x := RingHom.congr_fun ht x
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  have h' := congrArg g h
  dsimp only at h'
  rw [map_mul, map_mul g _ y, hu] at h'
  exact Function.LeftInverse.injective htg ((right_coordinate A i).1.left h')

private theorem scalar_ops (a : Lift p F) :
    ∃ δ : Fin d → B(a.T) →+ B(a.T), ∀ i x,
      step(a,i) * δ i x = ρ(a.dilation i) x - x := by
  obtain ⟨A, _, ha⟩ := unitChAssociated_at a
  subst a
  exact ⟨A.op.scalar, fun i x => by rw [A.op.quotient, add_sub_cancel_left]⟩

private theorem rest_smul (C : ChCrystal p R) {T U : ChTest p R} (f : T ⟶ U)
    (b : B(T.obj)) (x : chValue C T) :
    rest C f (b • x) = χ(f) b • rest C f x := C.obj.map_smul f.op.op b x

private theorem rest_comp (C : ChCrystal p R) {T U V : ChTest p R} (f : T ⟶ U) (g : U ⟶ V)
    (x : chValue C T) : rest C g (rest C f x) = rest C (f ≫ g) x :=
  (C.obj.map_comp_apply f.op.op g.op.op x).symm

private theorem commute (a : Lift p F) (i j : Fin d) :
    a.chDilation i ≫ a.chDilation j = a.chDilation j ≫ a.chDilation i := by
  apply InducedCategory.hom_ext
  apply ChToric.arrow_ext a
  intro k
  change ρ(a.dilation j) (ρ(a.dilation i) (a.chart c(p,R,x(F,k)))) =
    ρ(a.dilation i) (ρ(a.dilation j) (a.chart c(p,R,x(F,k))))
  rw [a.scale, a.scale j, map_mul, map_mul, a.scale, a.scale]
  simp only [apply_ite, pqc_q, map_one]
  exact mul_left_comm _ _ _

private theorem step_fixed (a : Lift p F) {i j : Fin d} (hij : i ≠ j) :
    χ(a.chDilation i) step(a,j) = step(a,j) := by
  change ρ(a.dilation i) _ = _
  erw [map_mul, Lift.h_eq a, map_sub, map_one, pqc_q, a.scale, ite_eq_right hij.symm, one_mul]

variable (X : QObj F) (P : ChMixed a a)

local notation "C₀" => crystal X P
local notation "L₀" => Lift.chTest a
local notation "J₀" => iso X P (𝟙 L₀)
local notation "N₀" => chValue C₀ L₀
local notation "η(" v ")" => gen (Lift.includeBase a) (QObj.M X) v

-- On a generator the Taylor series at a coordinate dilation specializes
-- to the linear term and the constant term.
private theorem taylor_dilation (i : Fin d) (v : X.M) :
    go X P (𝟙 L₀) (𝟙 L₀) (a.chDilation i) η(v) = η(X.conn.dilation i v) := by
  have hp : IsRegular (p.val : B(a.T)) := (Lift.pd a).preg
  erw [go_apply, chTransport_regular X P hp, changeScalars, push_gen]
  let b := ρ(a.dilation i).comp a.includeBase
  have hc : Endpoints (Lift.pd a) F F a.includeBase b :=
    legEndpoints hp (𝟙 L₀) (a.chDilation i)
  change pdTaylorTransport (Lift.pd a) a.includeBase b hc X (gen b X.M v) = _
  have hb : b = a.includeBase.comp (F.lift.shift i).toRingHom := shift_base a i
  clear_value b
  subst b
  refine (pdTaylorTransport_dilation (Lift.endpoint a) X i _ v).trans ?_
  erw [pdTaylorTransport_diag]
  rfl

private theorem on_generator (i : Fin d) (v : X.M) :
    rest C₀ (a.chDilation i) ((J₀).hom η(v)) =
      (J₀).hom η(v) + step(a,i) • (J₀).hom η(X.conn.D i v) := by
  refine (iso_natural X P (𝟙 L₀) (𝟙 L₀) (a.chDilation i) η(v)).trans ?_
  rw [taylor_dilation]
  let r := algebraMap S Ah(R) h * F.lift.t i
  have hs : a.includeBase r = step(a,i) := by dsimp only [r]; rw [map_mul, Lift.inc_h, Lift.inc_t]
  have hg : η(X.conn.dilation i v) = η(v) + step(a,i) • η(X.conn.D i v) := by
    let u := (extendRestrictScalarsAdj a.includeBase).unit.app X.M
    refine (map_add u.hom v (r • X.conn.D i v)).trans (congrArg (η(v) + ·) ?_)
    rw [← hs]
    exact map_smul u.hom r _
  erw [hg, map_add, map_smul]

private theorem generator_induction (H : N₀ → Prop) (ha : ∀ x y, H x → H y → H (x+y))
    (hs : ∀ (b : B(a.T)) (v : X.M), H (b • (J₀).hom η(v))) (x : N₀) : H x := by
  let := a.includeBase.toAlgebra
  obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (J₀).hom).mp inferInstance).2 x
  let k : B(a.T) ⊗[Ah(R)] X.M →ₗ[B(a.T)] N₀ := (J₀).hom.hom
  change H (k z)
  induction (show B(a.T) ⊗[Ah(R)] X.M from z) using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul b v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
    exact hs b v

private theorem step_injective (i : Fin d) : IsSMulRegular N₀ step(a,i) := by
  have : Module.Projective B(a.T) N₀ := ((C₀).property.2 (op (op L₀))).2
  exact Module.Flat.isSMulRegular_of_isRegular (step_regular a i)

-- The scalar quotient and the formula on generators imply divisibility
-- on the entire module. Regularity makes the resulting quotient additive.
private theorem operator (i : Fin d) :
    ∃ D : N₀ →+ N₀, ∀ x, step(a,i) • D x = rest C₀ (a.chDilation i) x - x := by
  obtain ⟨δ,hδ⟩ := scalar_ops a
  have hd : ∀ x : N₀, ∃ y : N₀, step(a,i) • y = rest C₀ (a.chDilation i) x - x := by
    refine generator_induction X P _ ?_ ?_
    · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v, by rw [smul_add, hu, hv, map_add, add_sub_add_comm]⟩
    intro b v
    refine ⟨δ i b • (J₀).hom η(v) + ρ(a.dilation i) b • (J₀).hom η(X.conn.D i v), ?_⟩
    rw [smul_add, ← mul_smul, hδ, sub_smul, smul_comm step(a,i), rest_smul,
      on_generator, smul_add, sub_add_eq_add_sub]
    rfl
  choose D hD using hd
  refine ⟨AddMonoidHom.mk' D ?_, hD⟩
  intro x y
  apply step_injective X P i
  dsimp only
  rw [hD, smul_add, hD, hD, map_add, add_sub_add_comm]


private theorem operators :
    ∃ D : ChOperators C₀ a, ∀ i v, D.D i ((J₀).hom η(v)) = (J₀).hom η(X.conn.D i v) := by
  obtain ⟨δ,hδ⟩ := scalar_ops a
  choose D hd using operator X P
  have hreg := step_injective X P
  have hcomm (i j : Fin d) (hij : i ≠ j) (v : N₀) :
      step(a,j) • step(a,i) • D i (D j v) =
      (rest C₀ (a.chDilation j ≫ a.chDilation i) v - rest C₀ (a.chDilation i) v) -
      (rest C₀ (a.chDilation j) v - v) := by
    rw [hd, smul_sub, ← step_fixed a hij, ← rest_smul, step_fixed a hij, hd, map_sub, rest_comp]
  refine ⟨⟨δ, D, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i r
    rw [hδ, add_comm, sub_add_cancel]
  · intro i v
    rw [hd, add_comm, sub_add_cancel]
    rfl
  · intro i r v
    apply hreg i
    dsimp only
    rw [hd, rest_smul, smul_add, ← mul_smul, hδ, sub_smul, smul_comm step(a,i), hd, smul_sub]
    abel_nf
    exact add_comm _ _
  · intro i j v
    by_cases hij : i = j
    · rw [hij]
    apply hreg j
    apply hreg i
    dsimp only
    rw [smul_comm step(a,i) _ (D i _), hcomm i j hij, hcomm j i (Ne.symm hij), commute a i j,
      sub_sub_sub_comm]
  intro i v
  apply hreg i
  dsimp only
  rw [hd, on_generator, add_sub_cancel_left]

end Recovery

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. The descended crystal
recovers the given connection on the specified toric lift. -/
theorem chCrystal_at (X : QObj F) (P : ChMixed a a) :
    ∃ A : ChAssociated p X, A.crystal = crystal X P ∧ A.source = a := by
  obtain ⟨D,hD⟩ := operators X P
  exact ⟨⟨crystal X P, a, D, iso X P (𝟙 a.chTest), hD⟩, rfl, rfl⟩

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. Every quasi-nilpotent
q-connection on a finite projective module has an associated Ch q-crystal. -/
theorem chCrystal_exists (p : Nat.Primes) (X : QObj F) : Nonempty (ChAssociated p X) := by
  obtain ⟨a⟩ := PComplete.lift_exists p F
  obtain ⟨P⟩ := chMixed_exists a a
  exact ⟨(chCrystal_at X P).choose⟩

section Image

private def frameIso {P : ChMixed a a} {U V : ChFrameModule P} (e : U.M ≅ V.M)
    (h : (extendScalars χ(P.right)).map e.hom ≫ V.comparison.hom =
      U.comparison.hom ≫ (extendScalars χ(P.left)).map e.hom) : U ≅ V where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi ((extendScalars χ(P.right)).map e.hom), ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, ← Category.assoc, h, Category.assoc, ← CategoryTheory.Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable (X : QObj F) (P : ChMixed a a)

local notation "C₀" => crystal X P
local notation "J₀" => iso X P (𝟙 a.chTest)
local notation "via(" u ")" => through χ(u) (a := Lift.includeBase a) rfl (QObj.M X)

private theorem ext_square {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} {W Y : ModuleCat.{0} E}
    {b : A →+* B} {e : A →+* E} (t : B →+* E) (h : t.comp b = e)
    (i : (extendScalars b).obj M ⟶ N) (j : (extendScalars t).obj N ⟶ W)
    (k : (extendScalars e).obj M ⟶ Y) (u : Y ⟶ W)
    (H : ∀ x, j (gen t _ (i x)) = u (k (changeScalars t h M x))) :
    (extendScalars t).map i ≫ j = (through t h M).hom ≫ k ≫ u := by
  refine ExtendScalars.hom_ext fun x => (H x).trans ?_
  exact congrArg (fun y => u (k y)) (through_apply t h M x).symm

private theorem comp_square {A : Type} [CommRing A] {M N M' N' Y Z U : ModuleCat.{0} A}
    (i : M ⟶ M') (j : N ⟶ N') (r : M' ≅ U) (l : N' ≅ U)
    (s : M ≅ Y) (t : N ≅ Z) (w : Y ≅ Z) (u : Z ⟶ U)
    (hr : i ≫ r.hom = s.hom ≫ w.hom ≫ u) (hl : j ≫ l.hom = t.hom ≫ 𝟙 Z ≫ u) :
    i ≫ r.hom ≫ l.inv = (s.hom ≫ w.hom ≫ t.inv) ≫ j := by
  rw [Category.id_comp] at hl
  rw [← cancel_mono l.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hr, Category.assoc, hl, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

private theorem pull_iso {T : ChTest p R} (l r : a.chTest ⟶ T) :
    (extendScalars χ(l)).map (J₀).hom ≫ (bc C₀ l).hom =
      (via(l)).hom ≫ (chTransport X P r l).hom ≫ (iso X P r).hom := by
  refine ext_square χ(l) (b := a.includeBase) (e := chLeg l) rfl
    (M := X.M) (J₀).hom (bc C₀ l).hom (chTransport X P r l).hom (iso X P r).hom ?_
  intro x
  refine (bc_gen C₀ l ((J₀).hom x)).trans ?_
  exact iso_natural X P (𝟙 a.chTest) r l x

private theorem comparison_iso :
    (extendScalars χ(P.right)).map (J₀).hom ≫ (chMixedIso C₀ P).hom =
      (chTaylorFrame X P).comparison.hom ≫ (extendScalars χ(P.left)).map (J₀).hom := by
  have hl := pull_iso X P P.left P.left
  rw [chTransport_diag] at hl
  have hr := pull_iso X P P.right P.left
  have ht : (chTransport X P P.left P.right).hom = (chTaylorIso X P).hom :=
    (chTransport_regular X P P.prime_regular _ _).trans
      (pdTaylorIso_hom_app (legEndpoints P.prime_regular P.left P.right) X).symm
  rw [ht] at hr
  exact comp_square ((extendScalars χ(P.right)).map (J₀).hom)
    ((extendScalars χ(P.left)).map (J₀).hom) (bc C₀ P.right) (bc C₀ P.left)
    via(P.right) via(P.left) (chTaylorIso X P) (iso X P P.left).hom hr hl

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. Evaluating the descended
crystal gives the Taylor frame with its prescribed comparison. -/
def chTaylorFrameIso : chTaylorFrame X P ≅ (chEvaluation P).obj (crystal X P) :=
  frameIso J₀ (comparison_iso X P)

/-- Every frame coming from a Taylor stratification is in the essential image. -/
theorem chTaylorFrame_mem_essImage : (chEvaluation P).essImage (chTaylorFrame X P) :=
  ⟨C₀, ⟨(chTaylorFrameIso X P).symm⟩⟩

end Image

section Obstruction

private def negIso {A : Type} [CommRing A] {M N : ModuleCat.{0} A} (e : M ≅ N) : M ≅ N where
  hom := -e.hom
  inv := -e.inv
  hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
  inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.inv_hom_id]

local notation "𝒪" => unitChCrystal p R

private def signedUnit (P : ChMixed a a) : ChFrameModule P :=
  { (chEvaluation P).obj 𝒪 with comparison := negIso (chMixedIso 𝒪 P) }

private theorem comparison_one (P : ChMixed a a) :
    (chMixedIso 𝒪 P).hom (gen χ(P.right) (chValue 𝒪 a.chTest) (1 : B(a.T))) =
      gen χ(P.left) (chValue 𝒪 a.chTest) (1 : B(a.T)) := by
  apply ((ConcreteCategory.isIso_iff_bijective (bc 𝒪 P.left).hom).mp inferInstance).1
  change (bc 𝒪 P.left).hom ((bc 𝒪 P.left).inv ((bc 𝒪 P.right).hom _)) = _
  erw [Iso.inv_hom_id_apply, bc_gen 𝒪 P.right, bc_gen 𝒪 P.left]
  exact (map_one χ(P.right)).trans (map_one χ(P.left)).symm

private theorem signed_restrictions (P : ChMixed a a) (C : ChCrystal p R)
    (f : signedUnit P ⟶ (chEvaluation P).obj C) :
    let x : chValue C a.chTest := f.val (1 : B(a.T))
    rest C P.right x = -rest C P.left x := by
  let x : chValue C a.chTest := f.val (1 : B(a.T))
  let u : chValue 𝒪 a.chTest ⟶ chValue C a.chTest := f.val
  have h := congrArg (fun g => g (gen χ(P.right) (chValue 𝒪 a.chTest) (1 : B(a.T)))) f.property
  change (bc C P.left).inv ((bc C P.right).hom (gen χ(P.right) (chValue C a.chTest) x)) =
    (extendScalars χ(P.left)).map u (-((chMixedIso 𝒪 P).hom
      (gen χ(P.right) (chValue 𝒪 a.chTest) (1 : B(a.T))))) at h
  rw [comparison_one, map_neg, bc_gen] at h
  have he := congrArg (fun y => (bc C P.left).hom y) h
  rw [Iso.inv_hom_id_apply, map_neg] at he
  exact he.trans (congrArg Neg.neg (bc_gen C P.left x))

private theorem fold_rest {Y : ChTest p R} (C : ChCrystal p R) (u : a.chTest ⟶ Y)
    (v : Y ⟶ a.chTest) (hu : u ≫ v = 𝟙 _) (x : chValue C a.chTest) :
    rest C v (rest C u x) = x := by
  have h : rest C v (rest C u x) = rest C (u ≫ v) x :=
    (C.obj.map_comp_apply u.op.op v.op.op x).symm
  rw [h, hu]
  exact congrArg (fun g => g x) (C.obj.map_id (op (op a.chTest)))

/-- The target of evaluation allows arbitrary comparisons. Negating the
unit comparison violates the identity along the fold of the two legs. -/
theorem chEvaluation_not_essSurj (P : ChMixed a a) (h : (2 : B(a.T)) ≠ 0) :
    ¬ (chEvaluation P).EssSurj := by
  intro H
  obtain ⟨C, ⟨e⟩⟩ := H.mem_essImage (signedUnit P)
  obtain ⟨v, hl, hr⟩ := P.desc (𝟙 _) (𝟙 _)
  have hh := congrArg (rest C v) (signed_restrictions P C e.inv)
  erw [map_neg, fold_rest C _ _ hr, fold_rest C _ _ hl] at hh
  have hi : Function.Injective e.inv.val :=
    Function.LeftInverse.injective (show Function.LeftInverse e.hom.val e.inv.val from
      fun x => congrArg (fun g => g.val x) e.inv_hom_id)
  have he : (1 : B(a.T)) = -1 := hi (hh.trans (map_neg e.inv.val.hom _).symm)
  exact h (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp he)

local notation "plane" => MvPolynomial (Fin 2) ℤ

private theorem plane_nontrivial (p : Nat.Primes) : Nontrivial Rp(p,plane) := by
  let I := Ideal.span {(p.val : plane)}
  have hp : I ≠ ⊤ := by
    dsimp only [I]
    rw [ne_eq, Ideal.span_singleton_eq_top]
    intro h
    have h' := h.map (MvPolynomial.eval (0 : Fin 2 → ℤ))
    rw [map_natCast] at h'
    exact (Nat.prime_iff_prime_int.mp p.property).not_isUnit h'
  have : Nontrivial (plane ⧸ I ^ 1) := Ideal.Quotient.nontrivial_iff.mpr (by rw [pow_one]; exact hp)
  exact (AdicCompletion.evalₐ I 1).toRingHom.domain_nontrivial

/-- A concrete counterexample to essential surjectivity into the category
of all comparisons. The negative unit comparison fails the diagonal
identity required of a stratification. -/
theorem chEvaluation_plane_counterexample :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (a : Lift p (ZFrame.polynomial 2)) (P : ChMixed a a),
      ¬ (chEvaluation P).EssSurj ∧ ¬ (chEvaluation P).IsEquivalence := by
  intro p
  obtain ⟨a⟩ := PComplete.lift_exists p (ZFrame.polynomial 2)
  obtain ⟨P⟩ := chMixed_exists a a
  have := plane_nontrivial p
  have : Nontrivial B(a.T) := a.chart.injective.nontrivial
  have hr : IsRegular (2 : B(a.T)) := by
    have hh : IsRegular (↑(2 : ℕ) : B(a.T)) := (Lift.pd a).preg
    rwa [Nat.cast_ofNat] at hh
  have hn := chEvaluation_not_essSurj P (fun he =>
    one_ne_zero (hr.left (by simp only [he, zero_mul])))
  exact ⟨a, P, hn, fun _ => hn inferInstance⟩

end Obstruction

end Masullo.ADII.Scholze.PComplete.Ch
