module

public import Masullo.AppendixA.Graphs.ModuleBasis
public import Masullo.GeneralBases.PDPoly

/-! Complete, Appendix A, §A.3.1. The ordinary divided power envelope at `q = 1`. -/

public section

namespace Masullo.ADI.Graph

local notation "P[" n "]" => MvPolynomial (Fin n) (Polynomial ℤ)
local notation "P₀[" n "]" => (P[n] ⧸ hIdeal P[n])
local notation "f₀[" a ", " i "]" => Ideal.Quotient.mk (hIdeal _) (equation a i)
local notation "D₀[" a "]" =>
  ordinaryEnvelope (Crystalline.botDPRing _) (RingHom.id _)
    (Ideal.span (Set.range fun i ↦ f₀[a, i]))
    (le_trans (le_of_eq (Ideal.map_bot (f := RingHom.id _))) bot_le)

section

open Crystalline MvPolynomial

private theorem sfb338_bot_dpmorphism {A : DividedPowerRing} (hA : A.ideal = ⊥)
    (T : DividedPowerRing) (f : A →+* T) :
    A.dividedPowers.IsDPMorphism T.dividedPowers f := by
  refine (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨?_, ?_⟩
  · rw [hA, Ideal.map_bot]
    exact bot_le
  · intro n hn x hx
    have hx0 : x = 0 := Ideal.mem_bot.mp (hA ▸ hx)
    subst x
    rw [map_zero, T.dividedPowers.dpow_eval_zero hn,
      A.dividedPowers.dpow_eval_zero hn, map_zero]

universe u

private theorem sfb338_envelope_universal {A : DividedPowerRing.{u}} (hA : A.ideal = ⊥)
    {J : Ideal A} {hJ : A.ideal.map (RingHom.id A) ≤ J}
    (D : DividedPowerEnvelope A (RingHom.id A) J hJ)
    (T : DividedPowerRing.{u}) (f : A →+* T) (hf : J.map f ≤ T.ideal) :
    ∃! g : D.object →+* T, g.comp D.algebraMap.toRingHom = f ∧
      D.object.dividedPowers.IsDPMorphism T.dividedPowers g := by
  let a := DividedPowers.DPMorphism.mk' (sfb338_bot_dpmorphism hA T f)
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A) hJ)
      (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom f hf, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (D.homEquiv T a).symm t
  have hg := D.homEquiv_apply T a g
  rw [show D.homEquiv T a g = t from (D.homEquiv T a).apply_symm_apply t] at hg
  have hcomp : g.val.toRingHom.comp D.algebraMap.toRingHom = f :=
    (congrArg IdealPair.Hom.toRingHom hg).symm
  refine ⟨g.val.toRingHom, ⟨hcomp, g.val.isDPMorphism⟩, fun k hk ↦ ?_⟩
  let kdp := DividedPowers.DPMorphism.mk' hk.2
  have hstruct : kdp.comp D.structureMap = g.val.comp D.structureMap := by
    apply DFunLike.coe_injective
    funext x
    have hx := DFunLike.congr_fun D.algebraMap_comp x
    change D.algebraMap.toRingHom x = D.structureMap.toRingHom x at hx
    change k (D.structureMap.toRingHom x) = g.val.toRingHom (D.structureMap.toRingHom x)
    rw [← hx, ← RingHom.comp_apply, hk.1, ← RingHom.comp_apply, hcomp]
  exact congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D T kdp g.val hstruct (hk.1.trans hcomp.symm))

private theorem sfb338_hIdeal_le_ker {n : ℕ} {T : Type} [CommRing T]
    (f : P[n] →+* T) (hf : f (MvPolynomial.C Masullo.ADII.h) = 0) :
    hIdeal P[n] ≤ RingHom.ker f := by
  rw [hIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  exact hf

private theorem sfb338_graph_eval {d e : ℕ} (a : Fin e → P[d])
    {T : Type} [CommRing T] (c : P₀[d] →+* T) (v : Fin e → T) :
    ∃ f : P₀[d + e] →+* T,
      (∀ b : P[d], f (Ideal.Quotient.mk _ (left d e b)) = c (Ideal.Quotient.mk _ b)) ∧
      (∀ i, f f₀[a, i] = v i) := by
  let q := Ideal.Quotient.mk (hIdeal P[d])
  let F := c.comp q
  let f : P[d + e] →+* T :=
    eval₂Hom (F.comp C) (Fin.addCases (fun j ↦ F (X j)) (fun i ↦ v i + F (a i)))
  have hleft : f.comp (left d e).toRingHom = F := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change f (left d e (C b)) = F (C b)
      simp only [left, rename_C, f, eval₂Hom_C, RingHom.comp_apply]
    · intro j
      change f (left d e (X j)) = F (X j)
      simp only [left, rename_X, f, eval₂Hom_X', Fin.addCases_left]
  have hq : q (C Masullo.ADII.h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hh : hIdeal P[d + e] ≤ RingHom.ker f :=
    sfb338_hIdeal_le_ker f (by
      simp only [f, eval₂Hom_C, RingHom.comp_apply, F, hq, map_zero])
  refine ⟨Ideal.Quotient.lift _ f (fun _ hb ↦ RingHom.mem_ker.mp (hh hb)),
    fun b ↦ DFunLike.congr_fun hleft b, fun i ↦ ?_⟩
  have hli : f (left d e (a i)) = F (a i) := DFunLike.congr_fun hleft (a i)
  rw [Ideal.Quotient.lift_mk, equation, map_sub, hli]
  simp only [f, eval₂Hom_X', Fin.addCases_right, add_sub_cancel_right]

private theorem sfb338_graph_ext {d e : ℕ} (a : Fin e → P[d])
    {T : Type} [CommRing T] {f g : P₀[d + e] →+* T}
    (hc : ∀ b : P[d], f (Ideal.Quotient.mk _ (left d e b)) =
      g (Ideal.Quotient.mk _ (left d e b)))
    (hv : ∀ i, f f₀[a, i] = g f₀[a, i]) : f = g := by
  let q := Ideal.Quotient.mk (hIdeal P[d + e])
  suffices h : f.comp q = g.comp q by
    apply RingHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h b
  apply MvPolynomial.ringHom_ext
  · intro b
    simpa only [RingHom.comp_apply, left, rename_C] using hc (C b)
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [RingHom.comp_apply, left, rename_X] using hc (X i)
    · have h := hv i
      rw [equation, map_sub, map_sub, map_sub, hc (a i)] at h
      simpa only [RingHom.comp_apply, sub_add_cancel, q] using
        (congrArg (fun z ↦ z + g (Ideal.Quotient.mk _ (left d e (a i)))) h)

private theorem sfb338_polynomial_compatible {A : DividedPowerRing}
    (hA : A.ideal = ⊥) (T : DividedPowerRing) (c : A →+* T) : A.IsCompatible T c := by
  have hsum : T.ideal + A.ideal.map c = T.ideal := by
    rw [hA, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  exact (congrArg (fun I : Ideal T ↦ ∃ δ : DividedPowers I,
      A.dividedPowers.IsDPMorphism δ c ∧
      T.dividedPowers.IsDPMorphism δ (RingHom.id T)) hsum).mpr
    ⟨T.dividedPowers, sfb338_bot_dpmorphism hA T c,
      (DividedPowers.DPMorphism.id T.dividedPowers).isDPMorphism⟩

end

/-- Paper: Complete Proposition A.3.1.7, p. 467. Clause c6 of (A.3.1.5).
The PD envelope of the ideal generated by the reduced graph equations is the free divided
power algebra over `B/h`. Its canonical identification sends each reduced graph equation to
the corresponding free generator and the reduced X-factor to the coefficient algebra. -/
theorem specialFibreEnvelope_equiv_free {d e : ℕ} (a : Fin e → P[d]) :
    let D := D₀[a]
    ∃! φ : D.object ≃+* PDPoly P₀[d] e,
      (∀ b : P[d], φ (D.algebraMap.toRingHom (Ideal.Quotient.mk _ (left d e b))) =
        algebraMap P₀[d] (PDPoly P₀[d] e) (Ideal.Quotient.mk _ b)) ∧
      (∀ i : Fin e, φ (D.algebraMap.toRingHom f₀[a, i]) = PDPoly.X P₀[d] e i) ∧
      D.object.dividedPowers.IsDPMorphism (PDPoly.gamma P₀[d] e) φ.toRingHom ∧
      (PDPoly.gamma P₀[d] e).IsDPMorphism D.object.dividedPowers φ.symm.toRingHom := by
  classical
  let D := D₀[a]
  let R := P₀[d]
  let P : DividedPowerRing := .of (PDPoly R e) (PDPoly.augIdeal R e) (PDPoly.gamma R e)
  let m : P₀[d + e] →+* D.object := D.algebraMap.toRingHom
  let y := fun i ↦ f₀[a, i]
  have hy (i : Fin e) : m (y i) ∈ D.object.ideal :=
    D.algebraMap.ideal_comp (Ideal.mem_map_of_mem m (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨f, hfC, hfX⟩ := sfb338_graph_eval a (algebraMap R (PDPoly R e)) (PDPoly.X R e)
  have hf : (Ideal.span (Set.range y)).map f ≤ P.ideal := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_comap.mpr (hfX i ▸ PDPoly.X_mem_augIdeal R e i)
  obtain ⟨F, ⟨hFm, hFdp⟩, hunique⟩ := sfb338_envelope_universal rfl D P f hf
  have hFC (b : P[d]) : F (m (Ideal.Quotient.mk _ (left d e b))) =
      algebraMap R (PDPoly R e) (Ideal.Quotient.mk _ b) :=
    (DFunLike.congr_fun hFm _).trans (hfC b)
  have hFX (i : Fin e) : F (m (y i)) = PDPoly.X R e i :=
    (DFunLike.congr_fun hFm _).trans (hfX i)
  let l := m.comp ((Ideal.Quotient.mk (hIdeal P[d + e])).comp (left d e).toRingHom)
  have hl : hIdeal P[d] ≤ RingHom.ker l :=
    sfb338_hIdeal_le_ker l (by
      have hq : Ideal.Quotient.mk (hIdeal P[d + e]) (MvPolynomial.C Masullo.ADII.h) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have hC : left d e (MvPolynomial.C Masullo.ADII.h : P[d]) =
          MvPolynomial.C Masullo.ADII.h := MvPolynomial.rename_C _ _
      change m (Ideal.Quotient.mk _ (left d e (MvPolynomial.C Masullo.ADII.h))) = 0
      rw [hC, hq, map_zero])
  let A := Crystalline.botDPRing R
  let c : A →+* D.object := Ideal.Quotient.lift _ l (fun _ hb ↦ RingHom.mem_ker.mp (hl hb))
  let T : CompatibleTarget A (MvPolynomial.C : A →+* MvPolynomial (Fin e) A)
      (Ideal.span (Set.range MvPolynomial.X)) :=
    { object := D.object
      map := MvPolynomial.eval₂Hom c (fun i ↦ m (y i))
      carries := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_comap.mpr ((MvPolynomial.eval₂Hom_X' c _ i).symm ▸ hy i)
      compat := by
        have h : (MvPolynomial.eval₂Hom c (fun i ↦ m (y i))).comp MvPolynomial.C = c :=
          RingHom.ext (MvPolynomial.eval₂Hom_C c _)
        exact h.symm ▸ sfb338_polynomial_compatible (A := A) rfl D.object c }
  obtain ⟨G, ⟨hGT, hGdp⟩, _⟩ := PDPoly.isCompatibleEnvelope e A T
  let U := PDPoly.compatibleTarget e A
  have hUC (b : R) : U.map (MvPolynomial.C b) = algebraMap R (PDPoly R e) b :=
    MvPolynomial.aeval_C (PDPoly.X R e) b
  have hUX (i : Fin e) : U.map (MvPolynomial.X i) = PDPoly.X R e i :=
    show (MvPolynomial.aeval (R := R) (PDPoly.X R e)) (MvPolynomial.X i) = _ from
      MvPolynomial.aeval_X _ _
  have hGC (b : R) : G (algebraMap R (PDPoly R e) b) = c b :=
    (congrArg G (hUC b).symm).trans
      ((DFunLike.congr_fun hGT (MvPolynomial.C b)).trans (MvPolynomial.eval₂Hom_C c _ b))
  have hGX (i : Fin e) : G (PDPoly.X R e i) = m (y i) :=
    (congrArg G (hUX i).symm).trans
      ((DFunLike.congr_fun hGT (MvPolynomial.X i)).trans (MvPolynomial.eval₂Hom_X' c _ i))
  have hleft : G.comp F = RingHom.id D.object := by
    have hrestr : (G.comp F).comp m = m := by
      apply sfb338_graph_ext a
      · intro b
        exact (congrArg G (hFC b)).trans (hGC _)
      · intro i
        exact (congrArg G (hFX i)).trans (hGX i)
    exact (sfb338_envelope_universal rfl D D.object m D.algebraMap.ideal_comp).unique
      ⟨hrestr, hGdp.comp _ hFdp⟩
      ⟨RingHom.id_comp m, (DividedPowers.DPMorphism.id D.object.dividedPowers).isDPMorphism⟩
  have hright : F.comp G = RingHom.id P := by
    have hrestr : (F.comp G).comp U.map = U.map := by
      apply MvPolynomial.ringHom_ext
      · intro b
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact (congrArg (F.comp G) (hUC _)).trans
          ((congrArg F (hGC _)).trans ((hFC b).trans (hUC _).symm))
      · intro i
        exact (congrArg (F.comp G) (hUX i)).trans
          ((congrArg F (hGX i)).trans ((hFX i).trans (hUX i).symm))
    exact (PDPoly.isCompatibleEnvelope e A U).unique ⟨hrestr, hFdp.comp _ hGdp⟩
      ⟨RingHom.id_comp U.map, (DividedPowers.DPMorphism.id P.dividedPowers).isDPMorphism⟩
  let φ : D.object ≃+* PDPoly R e :=
    RingEquiv.ofRingHom F G hright hleft
  refine ⟨φ, ⟨hFC, hFX, hFdp, hGdp⟩, fun ψ hψ ↦ ?_⟩
  have hψm : ψ.toRingHom.comp m = f :=
    sfb338_graph_ext a (fun b ↦ (hψ.1 b).trans (hfC b).symm)
      (fun i ↦ (hψ.2.1 i).trans (hfX i).symm)
  exact RingEquiv.toRingHom_injective (hunique ψ.toRingHom ⟨hψm, hψ.2.2.1⟩)

/-- Paper: Complete Example A.3.1.4, p. 466. The translation of the affine line
witnesses clause c6 of Proposition A.3.1.7. The graph equation and its second divided power
remain nonzero in the ordinary envelope, and the latter maps to the second divided power
of the free generator. -/
theorem specialFibreEnvelope_translation_witness :
    let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + 1
    let D := D₀[a]
    let x := D.algebraMap.toRingHom f₀[a, 0]
    let x₂ := D.object.dividedPowers.dpow 2 x
    ∃ φ : D.object ≃+* PDPoly P₀[1] 1,
      (∀ b : P[1], φ (D.algebraMap.toRingHom (Ideal.Quotient.mk _ (left 1 1 b))) =
        algebraMap P₀[1] (PDPoly P₀[1] 1) (Ideal.Quotient.mk _ b)) ∧
      (∀ i : Fin 1, φ (D.algebraMap.toRingHom f₀[a, i]) = PDPoly.X P₀[1] 1 i) ∧
      D.object.dividedPowers.IsDPMorphism (PDPoly.gamma P₀[1] 1) φ.toRingHom ∧
      (PDPoly.gamma P₀[1] 1).IsDPMorphism D.object.dividedPowers φ.symm.toRingHom ∧
      x ∈ D.object.ideal ∧ x ≠ 0 ∧ x₂ ≠ 0 ∧
      φ x₂ = (PDPoly.gamma P₀[1] 1).dpow 2 (PDPoly.X P₀[1] 1 0) := by
  let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + 1
  let D := D₀[a]
  let x := D.algebraMap.toRingHom f₀[a, 0]
  let x₂ := D.object.dividedPowers.dpow 2 x
  let R := P₀[1]
  obtain ⟨φ, ⟨hC, hX, hpd, hpd'⟩, _⟩ := specialFibreEnvelope_equiv_free a
  have hx : x ∈ D.object.ideal :=
    D.algebraMap.ideal_comp (Ideal.mem_map_of_mem D.algebraMap.toRingHom
      (Ideal.subset_span (Set.mem_range_self (0 : Fin 1))))
  let f : P[1] →+* ℤ :=
    MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hf : hIdeal P[1] ≤ RingHom.ker f := sfb338_hIdeal_le_ker f (by
    simp only [f, MvPolynomial.eval₂Hom_C, Masullo.ADII.h, map_sub, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self])
  let g : R →+* ℤ := Ideal.Quotient.lift _ f (fun _ hb ↦ RingHom.mem_ker.mp (hf hb))
  let : Nontrivial R := g.domain_nontrivial
  have h₁ : PDPoly.lineBasis R 1 = PDPoly.X R 1 0 := by
    rw [PDPoly.lineBasis_apply, (PDPoly.gamma R 1).dpow_one (PDPoly.X_mem_augIdeal R 1 0)]
  have h₂ : φ x₂ = (PDPoly.gamma R 1).dpow 2 (PDPoly.X R 1 0) :=
    (hpd.map_dpow (n := 2) hx).trans (congrArg ((PDPoly.gamma R 1).dpow 2) (hX 0))
  refine ⟨φ, hC, hX, hpd, hpd', hx, ?_, ?_, h₂⟩
  · intro h
    exact (PDPoly.lineBasis R).ne_zero 1
      (h₁.trans ((hX 0).symm.trans ((congrArg φ h).trans (map_zero φ))))
  · intro h
    exact (PDPoly.lineBasis R).ne_zero 2
      ((PDPoly.lineBasis_apply R 2).trans (h₂.symm.trans ((congrArg φ h).trans (map_zero φ))))

end Masullo.ADI.Graph
