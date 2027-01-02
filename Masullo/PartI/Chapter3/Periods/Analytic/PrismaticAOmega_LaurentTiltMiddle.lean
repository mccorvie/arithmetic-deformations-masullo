module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentStages

/-!
# Gluing Laurent residues by correcting the lifts in the tilt

Paper: Complete I.3.5.3.1, pp. 102–103. The first scalar factor allows
both residues to lift through reduced sharp. The second factor splits the
error divided by the generator of the overlap kernel. The resulting pair
glues before reduction.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

section Algebra

variable {A L R H A₀ L₀ R₀ H₀ : Type*}
  [CommRing A] [CommRing L] [CommRing R] [CommRing H]
  [CommRing A₀] [CommRing L₀] [CommRing R₀] [CommRing H₀]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. In a square of rings with
compatible reductions, glue matching residues after multiplication by the
square of a scalar. The scalar only needs to lift the given pair and split
the overlap difference after multiplication. -/
theorem glueTiltResidues (f : A →+* L) (g : A →+* R) (l : L →+* H) (r : R →+* H)
    (f₀ : A₀ →+* L₀) (g₀ : A₀ →+* R₀) (l₀ : L₀ →+* H₀) (r₀ : R₀ →+* H₀)
    (σA : A →+* A₀) (σL : L →+* L₀) (σR : R →+* R₀) (σH : H →+* H₀)
    (square : ∀ t, l (f t) = r (g t))
    (hf : ∀ t, σL (f t) = f₀ (σA t)) (hg : ∀ t, σR (g t) = g₀ (σA t))
    (hl : ∀ t, σH (l t) = l₀ (σL t)) (hr : ∀ t, σH (r t) = r₀ (σR t))
    (π : A) (ker : RingHom.ker σH = Ideal.span {l (f π)})
    (hL : σL (f π) = 0) (hR : σR (g π) = 0)
    (G : ∀ a b, l a = r b → ∃ t, f t = a ∧ g t = b)
    (u : A) (D : ∀ z, ∃ α β, l (f u) * z = l α - r β)
    (a : L₀) (b : R₀) (matchRes : l₀ a = r₀ b)
    (a₁ : L) (b₁ : R) (ha : σL a₁ = σL (f u) * a) (hb : σR b₁ = σR (g u) * b) :
    ∃ t : A₀, f₀ t = f₀ (σA u) * f₀ (σA u) * a ∧
      g₀ t = g₀ (σA u) * g₀ (σA u) * b := by
  have h : l a₁ - r b₁ ∈ RingHom.ker σH := by
    rw [RingHom.sub_mem_ker_iff, hl, hr, ha, hb, map_mul, map_mul, ← hl, ← hr,
      square, matchRes]
  rw [ker, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨α, β, hd⟩ := D z
  have he : l (f u * a₁ - f π * α) = r (g u * b₁ - g π * β) := by
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, ← square, ← square,
      ← sub_eq_zero, sub_sub_sub_comm, ← mul_sub, ← mul_sub, hz, ← hd, mul_left_comm, sub_self]
  obtain ⟨t, ht, hs⟩ := G _ _ he
  refine ⟨σA t, ?_, ?_⟩
  · rw [← hf, ht, map_sub, map_mul, map_mul, hL, zero_mul, sub_zero, ha, hf, mul_assoc]
  · rw [← hg, hs, map_sub, map_mul, map_mul, hR, zero_mul, sub_zero, hb, hg, mul_assoc]

end Algebra

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber SharpResidue
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U V W : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I]
  {p : Nat.Primes} [hp : Fact p.val.Prime]
  (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "M" => modPresheaf S Γ p.val
local notation "m" Y:max => CommRingCat.Hom.hom (NatTrans.app (residueScalars S Γ c b) (op Y))

namespace StageChart

section

variable {J : Stages V.obj I} {K : Stages W.obj I}
  {A E : Type*} [CommRing A] [TopologicalSpace A] [CommRing E] [TopologicalSpace E]
  {P : Subring A} {T : Subring E}
  (X : StageChart S Γ p.val J) (Y : StageChart S Γ p.val K)

private theorem inverseMk (z : X.mixed.pair.plus) :
    X.inverse (Ideal.Quotient.mk _ z) = X.reduce z := by
  obtain ⟨a, ha⟩ := modClass_surjective S Γ p.val (op V) (X.reduce z)
  have h := (X.reduce_eq _ _).mp (ha.symm.trans (X.reduce_apply a).symm)
  rw [← ha, ← X.inverse_apply a, X.inverse.injective.eq_iff, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact h

private theorem liftTilt (t : X.Tilt P) (x : 𝒪[c.C]) (hx : ¬ IsUnit x)
    (a : (M).obj (op V)) :
    ∃ u : P, IsTopologicallyNilpotent (u : A) ∧
      (X.comparison t).sigma u = (m V) (ULift.up x) * a := by
  obtain ⟨z, rfl⟩ := X.reduce_onto a
  obtain ⟨u, hu, he⟩ := (X.comparison t).liftWeighted c (X.scalar c b)
    (continuousScalar c X.mixed _) x hx (Ideal.Quotient.mk _ z)
  refine ⟨u, hu, he.trans ?_⟩
  have h := X.inverseMk (X.scalar c b x * z)
  rw [map_mul (Ideal.Quotient.mk _), map_mul X.inverse, X.reduce_mul] at h
  exact h

variable {X Y} {t : X.Tilt P} {v : Y.Tilt T} {d : K.F ⟶ J.F} {j : W ⟶ V}
  {φ : A →+* E}

private theorem plusAlong (h : X.Arrow Y t v d φ) :
    ∃ f : P →+* T, ∀ a : P, (f a : E) = φ a := by
  refine ⟨(φ.comp P.subtype).codRestrict T (fun a => ?_), fun _ => rfl⟩
  change φ a ∈ T
  rw [← h.tilt a]
  exact Subtype.property _

private theorem scalarAlong (hd : K.Represents J j.hom d)
    (h : X.Arrow Y t v d φ) (x : 𝒪[c.C]) :
    ((M).map j.op).hom ((m V) (ULift.up x)) = (m W) (ULift.up x) := by
  let k : X.Map Y d := ⟨h.hom.toRingHom.restrict _ _ h.hom.map_mem_plus, h.stages⟩
  have e := k.reduce_restrict (l := j) hd (X.scalar c b x)
  rw [k.scalar_restrict c b] at e
  have hX : X.reduce (X.scalar c b x) = (m V) (ULift.up x) := X.reduce_apply _
  rw [hX] at e
  exact e.symm.trans (Y.reduce_apply _)

private theorem sigmaAlong (hd : K.Represents J j.hom d)
    (h : X.Arrow Y t v d φ) (f : P →+* T) (hf : ∀ a : P, (f a : E) = φ a) (a : P) :
    (Y.comparison v).sigma (f a) = ((M).map j.op).hom ((X.comparison t).sigma a) :=
  (X.comparison t).restrict (Y.comparison v) (X.restriction Y (l := j) hd h) a _ (hf a)

end

end StageChart

namespace BinaryStages

variable {B : Stages U.obj I} {i : I} {L₁ R₁ : C} {d : L₁ ⟶ B.F.obj i} {e : R₁ ⟶ B.F.obj i}
  (Q : BinaryStages S B i d e)

section Tilt

variable {A L R H : Type*} [CommRing A] [CommRing L] [CommRing R] [CommRing H]
  [TopologicalSpace A] [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace H]
  {P : Subring A} {PL : Subring L} {PR : Subring R} {PH : Subring H}
  {F : A →+* L} {G₀ : A →+* R} {L₀ : L →+* H} {R₀ : R →+* H}
  {O : StageChart S Γ p.val (B.reindex (Over.forget i))}
  {X : StageChart S Γ p.val Q.J} {Y : StageChart S Γ p.val Q.K} {Z : StageChart S Γ p.val Q.T}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Exact integral gluing and
the difference formula for topologically nilpotent scalars on the tilt
give almost gluing on the actual presheaf modulo p. The four chart arrows
identify the restrictions, and the kernel hypothesis is on the overlap alone. -/
theorem glueTilt (o : O.Tilt P) (x : X.Tilt PL) (y : Y.Tilt PR) (z : Z.Tilt PH)
    (af : O.Arrow X o x Q.a F) (ag : O.Arrow Y o y Q.b G₀)
    (al : X.Arrow Z x z Q.s L₀) (ar : Y.Arrow Z y z Q.t R₀)
    (f : P →+* PL) (g : P →+* PR) (l : PL →+* PH) (r : PR →+* PH)
    (hf : ∀ a : P, (f a : L) = F a) (hg : ∀ a : P, (g a : R) = G₀ a)
    (hl : ∀ a : PL, (l a : H) = L₀ a) (hr : ∀ a : PR, (r a : H) = R₀ a)
    (square : ∀ a, l (f a) = r (g a))
    (π : P) (ker : RingHom.ker (Z.comparison z).sigma = Ideal.span {l (f π)})
    (hL : (X.comparison x).sigma (f π) = 0) (hR : (Y.comparison y).sigma (g π) = 0)
    (G : ∀ a b, l a = r b → ∃ t, f t = a ∧ g t = b)
    (D : ∀ u : P, IsTopologicallyNilpotent (u : A) →
      ∀ v, ∃ α β, l (f u) * v = l α - r β) :
    Q.Middle c b := by
  intro s hs a aR he
  obtain ⟨w, hw, rfl⟩ := integer_nonunit_factors c hs
  obtain ⟨u, hu, hu₀⟩ := (O.comparison o).liftScalar c (O.scalar c b)
    (continuousScalar c O.mixed _) w hw
  have hu₁ : (O.comparison o).sigma u = (m U) (ULift.up w) :=
    hu₀.trans (O.inverse_apply _)
  obtain ⟨a₁, _, ha₁⟩ := X.liftTilt c b x w hw a
  obtain ⟨b₁, _, hb₁⟩ := Y.liftTilt c b y w hw aR
  have sf := StageChart.sigmaAlong (j := Q.f) Q.ha af f hf
  have sg := StageChart.sigmaAlong (j := Q.g) Q.hb ag g hg
  have wf := StageChart.scalarAlong c b (j := Q.f) Q.ha af w
  have wg := StageChart.scalarAlong c b (j := Q.g) Q.hb ag w
  obtain ⟨t, ht, htR⟩ := glueTiltResidues f g l r
    ((M).map Q.f.op).hom ((M).map Q.g.op).hom ((M).map Q.l.op).hom ((M).map Q.r.op).hom
    (O.comparison o).sigma (X.comparison x).sigma (Y.comparison y).sigma (Z.comparison z).sigma
    square sf sg (StageChart.sigmaAlong (j := Q.l) Q.hs al l hl)
    (StageChart.sigmaAlong (j := Q.r) Q.ht ar r hr) π ker hL hR G u (D u hu) a aR he a₁ b₁
    (by rw [sf, hu₁, wf, ha₁]) (by rw [sg, hu₁, wg, hb₁])
  rw [hu₁, wf, ← map_mul] at ht
  rw [hu₁, wg, ← map_mul] at htR
  exact ⟨t, ht, htR⟩

private theorem glueTiltAmbient (o : O.Tilt P) (x : X.Tilt PL) (y : Y.Tilt PR) (z : Z.Tilt PH)
    (af : O.Arrow X o x Q.a F) (ag : O.Arrow Y o y Q.b G₀)
    (al : X.Arrow Z x z Q.s L₀) (ar : Y.Arrow Z y z Q.t R₀)
    (δ : A →+* H) (hδl : L₀.comp F = δ) (hδr : R₀.comp G₀ = δ)
    (π : P) (hπ : O.mixed.residue (o.equiv π) = 0)
    (ker : ∀ a : PH, Z.mixed.residue (z.equiv a) = 0 ↔ ∃ v : PH, (a : H) = δ π * v)
    (G : ∀ (a : PL) (b : PR), L₀ a = R₀ b → ∃ t : P, F t = a ∧ G₀ t = b)
    (D : ∀ u : P, IsTopologicallyNilpotent (u : A) →
      ∀ v : PH, ∃ (α : PL) (β : PR), δ u * v = L₀ α - R₀ β) :
    Q.Middle c b := by
  obtain ⟨f, hf⟩ := StageChart.plusAlong af
  obtain ⟨g, hg⟩ := StageChart.plusAlong ag
  obtain ⟨l, hl⟩ := StageChart.plusAlong al
  obtain ⟨r, hr⟩ := StageChart.plusAlong ar
  have left (t : P) : (l (f t) : H) = δ t := by
    rw [hl, hf, ← RingHom.comp_apply, hδl]
  have base : (O.comparison o).sigma π = 0 := by
    change O.inverse (O.mixed.residue (o.equiv π)) = 0
    rw [hπ, map_zero]
  refine Q.glueTilt c b o x y z af ag al ar f g l r hf hg hl hr ?_ π ?_ ?_ ?_ ?_ ?_
  · intro t
    apply Subtype.ext
    rw [left, hr, hg, ← RingHom.comp_apply, hδr]
  · ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Z.inverse (Z.mixed.residue (z.equiv a)) = 0 ↔ _
    rw [map_eq_zero_iff _ Z.inverse.injective, ker]
    exact exists_congr fun v => by rw [← Subtype.coe_inj, Subring.coe_mul, left]
  · rw [StageChart.sigmaAlong (j := Q.f) Q.ha af f hf, base, map_zero]
  · rw [StageChart.sigmaAlong (j := Q.g) Q.hb ag g hg, base, map_zero]
  · intro a b he
    obtain ⟨t, ht, hs⟩ := G a b ((hl a).symm.trans ((congrArg PH.subtype he).trans (hr b)))
    exact ⟨t, Subtype.ext ((hf t).trans ht), Subtype.ext ((hg t).trans hs)⟩
  · intro u hu v
    obtain ⟨α, β, he⟩ := D u hu v
    refine ⟨α, β, Subtype.ext ?_⟩
    rw [Subring.coe_mul, AddSubgroupClass.coe_sub, left, hl, hr, he]

end Tilt

section Laurent

open UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (A₀ : Subring A) (h : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away h R]
  [CommRing H] [Algebra A H] [IsLocalization.Away h H]

local notation "Tl" => (Singleton.singleton h : Finset A)
local notation "Tr" => ({1} : Finset A)
local notation "Th" => ({1, h * h} : Finset A)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Laurent specialization with
the canonical two restrictions on the completions. It suffices to test
vanishing of reduced sharp on the base generator and to identify the
overlap kernel before applying the inverse comparison with sections. -/
theorem glueLaurentTilt (dl : P.HasDenominatorPower Tl 1 L)
    (dr : P.HasDenominatorPower Tr h R) (dh : P.HasDenominatorPower Th h H)
    (O : StageChart S Γ p.val (B.reindex (Over.forget i)))
    (X : StageChart S Γ p.val Q.J) (Y : StageChart S Γ p.val Q.K)
    (Z : StageChart S Γ p.val Q.T) :
    letI := P.locUniformSpace Tl 1 L dl
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L dl
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L dl
    letI := P.locUniformSpace Tr h R dr
    letI := P.isUniformAddGroup_locUniformSpace Tr h R dr
    letI := P.isTopologicalRing_locUniformSpace Tr h R dr
    letI := P.locUniformSpace Th h H dh
    letI := P.isUniformAddGroup_locUniformSpace Th h H dh
    letI := P.isTopologicalRing_locUniformSpace Th h H dh
    let PL := P.completedPlusSubring A₀ Tl 1 L dl
    let PR := P.completedPlusSubring A₀ Tr h R dr
    let PH := P.completedPlusSubring A₀ Th h H dh
    let f := P.toCompletionLoc Tl 1 L dl
    let g := P.toCompletionLoc Tr h R dr
    let δ := P.toCompletionLoc Th h H dh
    let l := P.restrictionRingHom Tl 1 L dl Th h H dh h (one_mul h).symm (by simp)
    let r := P.restrictionRingHom Tr h R dr Th h H dh 1 (mul_one h).symm (by simp)
    ∀ (o : O.Tilt A₀) (x : X.Tilt PL) (y : Y.Tilt PR) (z : Z.Tilt PH),
      O.Arrow X o x Q.a f → O.Arrow Y o y Q.b g →
      X.Arrow Z x z Q.s l → Y.Arrow Z y z Q.t r →
      ∀ π : A₀, O.mixed.residue (o.equiv π) = 0 →
      (∀ a : PH, Z.mixed.residue (z.equiv a) = 0 ↔ ∃ v : PH, (a : Completion H) = δ π * v) →
      (∀ (a : PL) (b : PR), l a = r b → ∃ t : A₀, f t = a ∧ g t = b) →
      (∀ u : A₀, IsTopologicallyNilpotent (u : A) →
        ∀ v : PH, ∃ (α : PL) (β : PR), δ u * v = l α - r β) →
      Q.Middle c b := by
  let _ := P.locUniformSpace Tl 1 L dl
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L dl
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L dl
  let _ := P.locUniformSpace Tr h R dr
  have _ := P.isUniformAddGroup_locUniformSpace Tr h R dr
  have _ := P.isTopologicalRing_locUniformSpace Tr h R dr
  let _ := P.locUniformSpace Th h H dh
  have _ := P.isUniformAddGroup_locUniformSpace Th h H dh
  have _ := P.isTopologicalRing_locUniformSpace Th h H dh
  intro PL PR PH f g δ l r o x y z af ag al ar
  exact Q.glueTiltAmbient c b o x y z af ag al ar δ
    (P.restrictionRingHom_comp_toCompletionLoc Tl 1 L dl Th h H dh h (one_mul h).symm (by simp))
    (P.restrictionRingHom_comp_toCompletionLoc Tr h R dr Th h H dh 1 (mul_one h).symm (by simp))

end Laurent

end BinaryStages

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
