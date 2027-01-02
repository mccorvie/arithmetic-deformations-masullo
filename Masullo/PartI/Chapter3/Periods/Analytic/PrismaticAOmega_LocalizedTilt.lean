module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Witt

/-!
# Tilts and Witt vectors of the localized Kummer limit

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(v)–(vi), p. 46, and
Proposition 9.14, pp. 77–80. Fix a chart `g : ℤ[T₁^±, …, T_d^±] ⟶ R`, for example the torus
coordinates of a very small frame. We apply the tilt and then the Witt vectors to the presheaf
`limitPresheaf`, the completed limit of the Kummer tower of `g` on all principal formal opens of
`𝒪_C ⊗ R`.

* `tiltPresheaf`, `wittPresheaf` and `ainfPresheaf` are the presheaves of rings. The tilt is the
  inverse limit of reductions modulo `p` along `specialFrob`. The empty open is allowed, and the
  value there is the zero ring.
* `tiltPresheafEquiv` and `ainfPresheafEquiv` identify the values on `D(f)` with `PreTilt` and with
  its Witt vectors if `p` is not a unit in the localized limit at `f`.
* `tiltAction`, `wittPresheafAction` and `ainfAction` are the Kummer actions. They fix the constants
  `tiltConstants`, `wittConstants` and `ainfConstants` from the tilt of `𝒪_C` and its Witt vectors.
* `tilt_pairExact`, `witt_pairExact` and `ainf_pairExact` are two-open descent for every covering
  of a principal open by two principal opens.

These are statements on the tower of completed localizations. The identification of this tower with
a restricted object of the pro-étale site is not addressed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower TauCeti
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "U" => Limit(q, c, d, g)
local notation "Γ" => gamma q d O
local notation "W₀" => WittVector q (PreTilt O q)

section Presheaves

/-- Paper: BMS Definition 5.4(v), p. 46. The tilt of the completed limit of the Kummer tower, on all
principal formal opens. -/
@[expose] def tiltPresheaf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  limitPresheaf c d g ⋙ specialTilt q

/-- The Witt vectors of length `n` of the tilted limit, on all principal formal opens. -/
@[expose] def wittPresheaf (n : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  tiltPresheaf c d g ⋙ truncatedWitt q n

/-- Paper: BMS Definition 5.4(vi), p. 46. The presheaf `𝔸_inf` of the completed limit of the Kummer
tower, on all principal formal opens. -/
@[expose] def ainfPresheaf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  tiltPresheaf c d g ⋙ fullWitt q

/-- The projections of the tilt to the limit modulo `p`. -/
@[expose] def tiltReduction (n : ℕ) : tiltPresheaf c d g ⟶ limitPresheaf c d g ⋙ reduction q :=
  Functor.whiskerLeft (limitPresheaf c d g) (tiltProjection q n)

theorem tiltReduction_frob (n : ℕ) : tiltReduction c d g (n + 1) ≫
    Functor.whiskerLeft (limitPresheaf c d g) (specialFrob q) = tiltReduction c d g n :=
  congrArg (Functor.whiskerLeft (limitPresheaf c d g)) (tiltProjection_frob q n)

/-- The restriction maps between Witt vectors of finite length. -/
@[expose] def wittStep {m n : ℕ} (h : m ≤ n) : wittPresheaf c d g n ⟶ wittPresheaf c d g m :=
  Functor.whiskerLeft (tiltPresheaf c d g) (wittRestriction q h)

/-- The restriction from `𝔸_inf` to Witt vectors of finite length. -/
@[expose] def ainfTruncation (n : ℕ) : ainfPresheaf c d g ⟶ wittPresheaf c d g n :=
  Functor.whiskerLeft (tiltPresheaf c d g) (wittTruncation q n)

theorem ainfTruncation_step {m n : ℕ} (h : m ≤ n) :
    ainfTruncation c d g n ≫ wittStep c d g h = ainfTruncation c d g m :=
  congrArg (Functor.whiskerLeft (tiltPresheaf c d g)) (wittTruncation_restriction q h)

/-- The presheaf `𝔸_inf` is the inverse limit of the Witt vectors of finite length. -/
theorem ainfPresheaf_lift {G : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0}}
    (u : ∀ n, G ⟶ wittPresheaf c d g n)
    (h : ∀ {m n : ℕ} (i : m ≤ n), u n ≫ wittStep c d g i = u m) :
    ∃! v : G ⟶ ainfPresheaf c d g, ∀ n, v ≫ ainfTruncation c d g n = u n :=
  fullWitt_lift q u h

/-- On the empty open the tilt and its Witt vectors are zero. -/
theorem tilt_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((tiltPresheaf c d g).obj (op b)) ∧
      (∀ n, Subsingleton ((wittPresheaf c d g n).obj (op b))) ∧
        Subsingleton ((ainfPresheaf c d g).obj (op b)) := by
  have h₀ : Subsingleton ((limitPresheaf c d g).obj (op b)) := (presheaf_empty c d g h).2
  let A := SpecialTilt q ((limitPresheaf c d g).obj (op b))
  have h₁ : Subsingleton A := inferInstance
  have h₂ (n : ℕ) : Subsingleton (TruncatedWittVector q n A) :=
    ⟨fun _ _ => TruncatedWittVector.ext fun _ => h₁.elim _ _⟩
  have h₃ : Subsingleton (WittVector q A) := ⟨fun _ _ => WittVector.ext fun _ => h₁.elim _ _⟩
  exact ⟨h₁, h₂, h₃⟩

end Presheaves

section Action

/-- The Kummer action on the tilt. -/
@[expose] def tiltAction (t : Γ) : tiltPresheaf c d g ⟶ tiltPresheaf c d g :=
  Functor.whiskerRight (limitPresheafAction c d g t) (specialTilt q)

/-- The Kummer action on Witt vectors of finite length. -/
@[expose] def wittPresheafAction (n : ℕ) (t : Γ) : wittPresheaf c d g n ⟶ wittPresheaf c d g n :=
  Functor.whiskerRight (tiltAction c d g t) (truncatedWitt q n)

/-- The Kummer action on `𝔸_inf`. -/
@[expose] def ainfAction (t : Γ) : ainfPresheaf c d g ⟶ ainfPresheaf c d g :=
  Functor.whiskerRight (tiltAction c d g t) (fullWitt q)

theorem tiltAction_one : tiltAction c d g 1 = 𝟙 _ := by
  rw [tiltAction, limitPresheafAction_one, Functor.whiskerRight_id']; rfl

theorem tiltAction_mul (s t : Γ) :
    tiltAction c d g (s * t) = tiltAction c d g t ≫ tiltAction c d g s :=
  (congrArg (fun u => Functor.whiskerRight u (specialTilt q))
    (limitPresheafAction_mul c d g s t)).trans (Functor.whiskerRight_comp _ _ _)

theorem wittPresheafAction_one (n : ℕ) : wittPresheafAction c d g n 1 = 𝟙 _ := by
  rw [wittPresheafAction, tiltAction_one, Functor.whiskerRight_id']; rfl

theorem wittPresheafAction_mul (n : ℕ) (s t : Γ) : wittPresheafAction c d g n (s * t) =
    wittPresheafAction c d g n t ≫ wittPresheafAction c d g n s :=
  (congrArg (fun u => Functor.whiskerRight u (truncatedWitt q n)) (tiltAction_mul c d g s t)).trans
    (Functor.whiskerRight_comp _ _ _)

theorem ainfAction_one : ainfAction c d g 1 = 𝟙 _ := by
  rw [ainfAction, tiltAction_one, Functor.whiskerRight_id']; rfl

theorem ainfAction_mul (s t : Γ) :
    ainfAction c d g (s * t) = ainfAction c d g t ≫ ainfAction c d g s :=
  (congrArg (fun u => Functor.whiskerRight u (fullWitt q)) (tiltAction_mul c d g s t)).trans
    (Functor.whiskerRight_comp _ _ _)

/-- The components of the action on the tilt are the reductions of the action on the limit. -/
theorem tiltAction_reduction (t : Γ) (n : ℕ) : tiltAction c d g t ≫ tiltReduction c d g n =
    tiltReduction c d g n ≫ Functor.whiskerRight (limitPresheafAction c d g t) (reduction q) :=
  NatTrans.ext (funext fun b =>
    (tiltProjection q n).naturality ((limitPresheafAction c d g t).app b))

/-- The actions are compatible with restriction of Witt vectors. -/
theorem wittPresheafAction_step (t : Γ) {m n : ℕ} (h : m ≤ n) :
    wittPresheafAction c d g n t ≫ wittStep c d g h =
      wittStep c d g h ≫ wittPresheafAction c d g m t :=
  NatTrans.ext (funext fun b => (wittRestriction q h).naturality ((tiltAction c d g t).app b))

theorem ainfAction_truncation (t : Γ) (n : ℕ) :
    ainfAction c d g t ≫ ainfTruncation c d g n =
      ainfTruncation c d g n ≫ wittPresheafAction c d g n t :=
  NatTrans.ext (funext fun b => (wittTruncation q n).naturality ((tiltAction c d g t).app b))

end Action

section Constants

/-- The constants from the valuation ring on a principal open. -/
@[expose] def limitConstants (b : BasisOpens 𝓑) : O →+* OpenRing c (limitMapS c d g) b :=
  (toOpen c (limitMapS c d g) b).comp ((limitMapS c d g).comp ψ)

theorem limitConstants_restrict {b V : BasisOpens 𝓑} (h : V.open ≤ b.open) :
    (openRestrict c (limitMapS c d g) h).comp (limitConstants c d g b) = limitConstants c d g V :=
  RingHom.ext fun x => openRestrict_apply c _ h (limitMapS c d g (ψ x))

theorem limitConstants_action (t : Γ) (b : BasisOpens 𝓑) :
    ((limitPresheafAction c d g t).app (op b)).hom.comp (limitConstants c d g b) =
      limitConstants c d g b :=
  RingHom.ext fun x => (limitPresheafAction_apply c d g t b _).trans
    (congrArg (toOpen c (limitMapS c d g) b) (onLimit_limitMapS c d g t (ψ x)))

/-- The constants from the tilt of the valuation ring. -/
@[expose] def tiltConstants (b : BasisOpens 𝓑) : PreTilt O q →+* (tiltPresheaf c d g).obj (op b) :=
  (tiltMap q (limitConstants c d g b)).comp (tiltEquiv q O).symm.toRingHom

/-- The constants from `𝔸_inf(𝒪_C)` in Witt vectors of finite length. -/
@[expose] def wittConstants (n : ℕ) (b : BasisOpens 𝓑) :
    W₀ →+* (wittPresheaf c d g n).obj (op b) :=
  (TruncatedWittVector.map n (tiltConstants c d g b)).comp (WittVector.truncate n)

/-- The constants from `𝔸_inf(𝒪_C)` in `𝔸_inf`. -/
@[expose] def ainfConstants (b : BasisOpens 𝓑) : W₀ →+* (ainfPresheaf c d g).obj (op b) :=
  WittVector.map (tiltConstants c d g b)

theorem tiltConstants_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((tiltPresheaf c d g).map i).hom.comp (tiltConstants c d g b.unop) =
      tiltConstants c d g V.unop :=
  congrArg (fun u => u.comp (tiltEquiv q O).symm.toRingHom) ((tiltMap_comp _ _).symm.trans
    (congrArg (tiltMap q) (limitConstants_restrict c d g (basis_le i.unop))))

theorem tiltConstants_action (t : Γ) (b : BasisOpens 𝓑) :
    ((tiltAction c d g t).app (op b)).hom.comp (tiltConstants c d g b) = tiltConstants c d g b :=
  congrArg (fun u => u.comp (tiltEquiv q O).symm.toRingHom) ((tiltMap_comp _ _).symm.trans
    (congrArg (tiltMap q) (limitConstants_action c d g t b)))

theorem wittConstants_restrict (n : ℕ) {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((wittPresheaf c d g n).map i).hom.comp (wittConstants c d g n b.unop) =
      wittConstants c d g n V.unop := by
  change (TruncatedWittVector.map n ((tiltPresheaf c d g).map i).hom).comp
    ((TruncatedWittVector.map n (tiltConstants c d g b.unop)).comp _) = _
  rw [← RingHom.comp_assoc, ← TruncatedWittVector.map_comp, tiltConstants_restrict, wittConstants]

theorem wittConstants_action (n : ℕ) (t : Γ) (b : BasisOpens 𝓑) :
    ((wittPresheafAction c d g n t).app (op b)).hom.comp (wittConstants c d g n b) =
      wittConstants c d g n b := by
  change (TruncatedWittVector.map n ((tiltAction c d g t).app (op b)).hom).comp
    ((TruncatedWittVector.map n (tiltConstants c d g b)).comp _) = _
  rw [← RingHom.comp_assoc, ← TruncatedWittVector.map_comp, tiltConstants_action, wittConstants]

theorem ainfConstants_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((ainfPresheaf c d g).map i).hom.comp (ainfConstants c d g b.unop) =
      ainfConstants c d g V.unop := by
  change (WittVector.map ((tiltPresheaf c d g).map i).hom).comp
    (WittVector.map (tiltConstants c d g b.unop)) = _
  rw [← WittVector.map_comp, tiltConstants_restrict, ainfConstants]

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The Kummer action on `𝔸_inf` is linear over
`𝔸_inf(𝒪_C)`. -/
theorem ainfConstants_action (t : Γ) (b : BasisOpens 𝓑) :
    ((ainfAction c d g t).app (op b)).hom.comp (ainfConstants c d g b) = ainfConstants c d g b := by
  change (WittVector.map ((tiltAction c d g t).app (op b)).hom).comp
    (WittVector.map (tiltConstants c d g b)) = _
  rw [← WittVector.map_comp, tiltConstants_action, ainfConstants]

theorem ainfConstants_truncation (n : ℕ) (b : BasisOpens 𝓑) :
    ((ainfTruncation c d g n).app (op b)).hom.comp (ainfConstants c d g b) =
      wittConstants c d g n b :=
  RingHom.ext fun x =>
    (TruncatedWittVector.map_wittVector_truncate n (tiltConstants c d g b) x).symm

end Constants

section Descent

variable {b V W : BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)))}

/-- Frobenius is surjective modulo `p` on the values of the limit presheaf. -/
theorem limit_frobenius (hg : g.Etale) (b : BasisOpens 𝓑) :
    Function.Surjective fun x : ModP (OpenRing c (limitMapS c d g) b) q => x ^ q :=
  (localLimit_perfectoid c d g (equation c b) hg).frobenius_surjective

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for the tilt. If the principal opens
`V` and `W` cover the principal open `b`, then `0 ⟶ F(b) ⟶ F(V) × F(W) ⟶ F(V ⊓ W) ⟶ 0` is exact
for the tilt `F` of the completed limit. Each of the opens can be empty. -/
theorem tilt_pairExact (hg : g.Etale) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    PairExact ((tiltPresheaf c d g).map (basisHom hV).op).hom
      ((tiltPresheaf c d g).map (basisHom hW).op).hom
      ((tiltPresheaf c d g).map (basisHom (interOpen_left c V W)).op).hom
      ((tiltPresheaf c d g).map (basisHom (interOpen_right c V W)).op).hom :=
  (limit_pairExact c d g 1 hV hW hb).modP.tilt (limit_frobenius c d g hg b)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for Witt vectors of finite length. -/
theorem witt_pairExact (hg : g.Etale) (n : ℕ) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    PairExact ((wittPresheaf c d g n).map (basisHom hV).op).hom
      ((wittPresheaf c d g n).map (basisHom hW).op).hom
      ((wittPresheaf c d g n).map (basisHom (interOpen_left c V W)).op).hom
      ((wittPresheaf c d g n).map (basisHom (interOpen_right c V W)).op).hom :=
  (tilt_pairExact c d g hg hV hW hb).truncated n

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for `𝔸_inf` of the completed limit of
the Kummer tower. -/
theorem ainf_pairExact (hg : g.Etale) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    PairExact ((ainfPresheaf c d g).map (basisHom hV).op).hom
      ((ainfPresheaf c d g).map (basisHom hW).op).hom
      ((ainfPresheaf c d g).map (basisHom (interOpen_left c V W)).op).hom
      ((ainfPresheaf c d g).map (basisHom (interOpen_right c V W)).op).hom :=
  (tilt_pairExact c d g hg hV hW hb).witt

end Descent

private theorem periodMap_coeff {l : ℕ} [Fact l.Prime] {A T : Type} [CommRing A] [CommRing T]
    [Fact ¬IsUnit (l : A)] [Fact ¬IsUnit (l : T)] (u : A →+* T) (x : WittVector l (PreTilt A l))
    (i : ℕ) : (periodMap l u x).coeff i = PreTilt.map l u (x.coeff i) := by
  have h : periodMap l u = WittVector.map (PreTilt.map l u) :=
    WittVector.ringHom_ext_teichmuller fun a => by rw [periodMap_teich, WittVector.map_teichmuller]
  rw [h, WittVector.map_coeff]

section Values

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) [hf : Fact ¬IsUnit (p.val : LocalLimit c d g f)]

private def valueEquiv : SpecialTilt q (LocalLimit c d g f) ≃+*
    (tiltPresheaf c d g).obj (op (principalObj ψ f)) :=
  RingEquiv.ofRingHom (tiltMap q (limitPresheafEquiv c d g f).toRingHom)
    (tiltMap q (limitPresheafEquiv c d g f).symm.toRingHom)
    ((tiltMap_comp _ _).symm.trans ((congrArg (tiltMap q)
      (limitPresheafEquiv c d g f).toRingHom_comp_symm_toRingHom).trans tiltMap_id))
    ((tiltMap_comp _ _).symm.trans ((congrArg (tiltMap q)
      (limitPresheafEquiv c d g f).symm_toRingHom_comp_toRingHom).trans tiltMap_id))

/-- Paper: BMS Definition 5.4(v), p. 46. If `p` is not a unit in the localized limit at `f`, the
value on `D(f)` of the tilted presheaf is Mathlib's tilt of the localized limit. -/
def tiltPresheafEquiv : PreTilt (LocalLimit c d g f) q ≃+*
    (tiltPresheaf c d g).obj (op (principalObj ψ f)) :=
  (tiltEquiv q (LocalLimit c d g f)).symm.trans (valueEquiv c d g f)

/-- The identification with Mathlib's tilt, computed on components. -/
theorem tiltPresheafEquiv_coeff (n : ℕ) (x : PreTilt (LocalLimit c d g f) q) :
    tiltCoeff n (tiltPresheafEquiv c d g f x) =
      ModP.map q (limitPresheafEquiv c d g f).toRingHom (PreTilt.coeff n x) := by
  obtain ⟨x, rfl⟩ := (tiltEquiv q (LocalLimit c d g f)).surjective x
  rw [tiltPresheafEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, coeff_tiltEquiv]
  exact tiltCoeff_map _ n x

/-- The value on `D(f)` of the presheaf `𝔸_inf`. -/
def ainfPresheafEquiv : WittVector q (PreTilt (LocalLimit c d g f) q) ≃+*
    (ainfPresheaf c d g).obj (op (principalObj ψ f)) :=
  RingEquiv.ofBijective (WittVector.map (tiltPresheafEquiv c d g f).toRingHom)
    ⟨WittVector.map_injective _ (tiltPresheafEquiv c d g f).injective,
      WittVector.map_surjective _ (tiltPresheafEquiv c d g f).surjective⟩

theorem ainfPresheafEquiv_apply (x : WittVector q (PreTilt (LocalLimit c d g f) q)) :
    ainfPresheafEquiv c d g f x = WittVector.map (tiltPresheafEquiv c d g f).toRingHom x := by rfl

theorem limitPresheafEquiv_action (t : Γ) (x : LocalLimit c d g f) :
    ((limitPresheafAction c d g t).app (op (principalObj ψ f))).hom (limitPresheafEquiv c d g f x) =
      limitPresheafEquiv c d g f (localLimitAction c d g f t x) := by
  let u := ((limitPresheafAction c d g t).app (op (principalObj ψ f))).hom.comp
    (limitPresheafEquiv c d g f).toRingHom
  let v := (limitPresheafEquiv c d g f).toRingHom.comp
    (localLimitAction c d g f t).toAlgHom.toRingHom
  have : IsAdicComplete (span {(q : (limitPresheaf c d g).obj (op (principalObj ψ f)))})
      ((limitPresheaf c d g).obj (op (principalObj ψ f))) :=
    openRingComplete c (limitMapS c d g) (principalObj ψ f)
  have h : u = v := localLimit_ext c d g f fun y => by
    refine (congrArg _ (limitPresheafEquiv_apply c d g f y)).trans ?_
    refine (limitPresheafAction_apply c d g t _ y).trans ?_
    exact ((congrArg (limitPresheafEquiv c d g f) (localLimitAction_apply c d g f t y)).trans
      (limitPresheafEquiv_apply c d g f _)).symm
  exact DFunLike.congr_fun h x

/-- The identification with Mathlib's tilt is equivariant. -/
theorem tiltPresheafEquiv_action (t : Γ) (x : PreTilt (LocalLimit c d g f) q) :
    ((tiltAction c d g t).app (op (principalObj ψ f))).hom (tiltPresheafEquiv c d g f x) =
      tiltPresheafEquiv c d g f
        (PreTilt.map q (localLimitAction c d g f t).toAlgHom.toRingHom x) := by
  refine tilt_ext fun n => ?_
  have e : ((limitPresheafAction c d g t).app (op (principalObj ψ f))).hom.comp
      (limitPresheafEquiv c d g f).toRingHom = (limitPresheafEquiv c d g f).toRingHom.comp
        (localLimitAction c d g f t).toAlgHom.toRingHom :=
    RingHom.ext (limitPresheafEquiv_action c d g f t)
  have h := (ModP.map_comp q _ _).symm.trans ((congrArg (ModP.map q) e).trans
    (ModP.map_comp q _ _))
  refine (tiltCoeff_map _ n _).trans ((congrArg _ (tiltPresheafEquiv_coeff c d g f n x)).trans ?_)
  rw [tiltPresheafEquiv_coeff, PreTilt.coeff_map]
  exact DFunLike.congr_fun h (PreTilt.coeff n x)

/-- The value of `𝔸_inf` on `D(f)`, with its Kummer action. -/
theorem ainfPresheafEquiv_action (t : Γ) (x : WittVector q (PreTilt (LocalLimit c d g f) q)) :
    ((ainfAction c d g t).app (op (principalObj ψ f))).hom (ainfPresheafEquiv c d g f x) =
      ainfPresheafEquiv c d g f
        (periodMap q (localLimitAction c d g f t).toAlgHom.toRingHom x) := by
  refine WittVector.ext fun i => ?_
  refine (WittVector.map_coeff _ _ i).trans ?_
  rw [ainfPresheafEquiv_apply, ainfPresheafEquiv_apply, WittVector.map_coeff, WittVector.map_coeff,
    periodMap_coeff]
  exact tiltPresheafEquiv_action c d g f t _

end Values

section Global

variable [hn : Fact (¬ IsUnit (p.val : ChartRing p.val (limitMap c d) g))]

/-- Restriction from `𝔸_inf` of the completed limit to a principal open. -/
def ainfRestrict (b : BasisOpens 𝓑) :
    WittVector q (PreTilt U q) →+* (ainfPresheaf c d g).obj (op b) :=
  WittVector.map ((tiltMap q (toOpen c (limitMapS c d g) b)).comp (tiltEquiv q U).symm.toRingHom)

theorem ainfRestrict_apply (b : BasisOpens 𝓑) (x : WittVector q (PreTilt U q)) :
    ainfRestrict c d g b x = WittVector.map ((tiltMap q (toOpen c (limitMapS c d g) b)).comp
      (tiltEquiv q U).symm.toRingHom) x := by rfl

/-- The action on the presheaf `𝔸_inf` extends the action on `𝔸_inf` of the completed limit. -/
theorem ainfRestrict_action (t : Γ) (b : BasisOpens 𝓑) (x : WittVector q (PreTilt U q)) :
    ((ainfAction c d g t).app (op b)).hom (ainfRestrict c d g b x) =
      ainfRestrict c d g b (periodMap q (onLimit c d g t).toAlgHom.toRingHom x) := by
  refine WittVector.ext fun i => ?_
  refine (WittVector.map_coeff _ _ i).trans ?_
  rw [ainfRestrict_apply, ainfRestrict_apply, WittVector.map_coeff, WittVector.map_coeff,
    periodMap_coeff, RingHom.comp_apply, RingHom.comp_apply]
  refine Eq.trans ?_ (congrArg (tiltMap q (toOpen c (limitMapS c d g) b))
    (tiltEquiv_symm_map _ _)).symm
  have h : ((limitPresheafAction c d g t).app (op b)).hom.comp (toOpen c (limitMapS c d g) b) =
      (toOpen c (limitMapS c d g) b).comp (onLimit c d g t).toAlgHom.toRingHom :=
    RingHom.ext (limitPresheafAction_apply c d g t b)
  exact DFunLike.congr_fun ((tiltMap_comp _ _).symm.trans ((congrArg (tiltMap q) h).trans
    (tiltMap_comp _ _))) _

/-- Restriction from the completed limit carries the constants from `𝔸_inf(𝒪_C)` to those of the
presheaf. -/
theorem ainfRestrict_scalars (b : BasisOpens 𝓑) :
    (ainfRestrict c d g b).comp (periodMap q ((toric q (limitMap c d) g).comp
      (algebraMap O Torus(q, O, lattice q d)))) = ainfConstants c d g b := by
  have h : (toOpen c (limitMapS c d g) b).comp ((toric q (limitMap c d) g).comp
      (algebraMap O Torus(q, O, lattice q d))) = limitConstants c d g b :=
    RingHom.ext fun x => congrArg (toOpen c (limitMapS c d g) b)
      ((limitMapS_tmul c d g x 1).trans (by rw [map_one, mul_one]; rfl)).symm
  refine RingHom.ext fun x => WittVector.ext fun i => ?_
  rw [RingHom.comp_apply, ainfRestrict_apply, WittVector.map_coeff, periodMap_coeff]
  refine Eq.trans ?_ (WittVector.map_coeff _ _ i).symm
  refine (congrArg (tiltMap q (toOpen c (limitMapS c d g) b)) (tiltEquiv_symm_map _ _)).trans ?_
  exact DFunLike.congr_fun ((tiltMap_comp _ _).symm.trans (congrArg (tiltMap q) h)) _

end Global

end Masullo.Foundations.PrismaticSite.LocalizedTower
