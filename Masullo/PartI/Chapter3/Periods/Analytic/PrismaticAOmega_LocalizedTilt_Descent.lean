module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Koszul

/-!
# Descent for the tilt, Witt vectors and Koszul complexes of the localized Kummer limit

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. The presheaves
`tiltPresheaf`, `wittPresheaf` and `ainfPresheaf` are presheaves of modules over the constants from
`𝒪_C`. They satisfy derived descent for every covering of a principal open by two principal opens,
and so do the Koszul complexes of the operators `γᵢ - 1` for any finite family `γᵢ` in the Kummer
group. This is the form of the field `descent` of `SeparatedModel`.

No comparison with pro-étale cohomology is made here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Ideal KummerTorus
open EtaleKummerTower Masullo.ADI.Scholze AOmega AOmega.FormalLeg DerivedCategory
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Maps

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A]

/-- A map of ring presheaves that respects the constants, as a map of presheaves of modules. -/
@[expose] def constantModulesMap {F G : Bᵒᵖ ⥤ CommRingCat.{0}} {a : ∀ V, A →+* F.obj V}
    {a' : ∀ V, A →+* G.obj V} (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W)
    (h' : ∀ {V W} (i : V ⟶ W), (G.map i).hom.comp (a' V) = a' W) (u : F ⟶ G)
    (hu : ∀ V, (u.app V).hom.comp (a V) = a' V) :
    constantModules F a h ⟶ constantModules G a' h' where
  app V := liftedMap (a V) (a' V) (u.app V).hom (hu V)
  naturality _ _ i := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ConcreteCategory.congr_hom (u.naturality i) x.down))

theorem constantModulesMap_id {F : Bᵒᵖ ⥤ CommRingCat.{0}} {a : ∀ V, A →+* F.obj V}
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) (u : F ⟶ F)
    (hu : ∀ V, (u.app V).hom.comp (a V) = a V) (e : u = 𝟙 F) :
    constantModulesMap h h u hu = 𝟙 _ := by
  subst e; rfl

theorem constantModulesMap_comp {F G H : Bᵒᵖ ⥤ CommRingCat.{0}} {a : ∀ V, A →+* F.obj V}
    {a' : ∀ V, A →+* G.obj V} {a'' : ∀ V, A →+* H.obj V}
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W)
    (h' : ∀ {V W} (i : V ⟶ W), (G.map i).hom.comp (a' V) = a' W)
    (h'' : ∀ {V W} (i : V ⟶ W), (H.map i).hom.comp (a'' V) = a'' W) (u : F ⟶ G) (v : G ⟶ H)
    (w : F ⟶ H) (hu : ∀ V, (u.app V).hom.comp (a V) = a' V)
    (hv : ∀ V, (v.app V).hom.comp (a' V) = a'' V) (hw : ∀ V, (w.app V).hom.comp (a V) = a'' V)
    (e : w = u ≫ v) : constantModulesMap h h'' w hw =
      constantModulesMap h h' u hu ≫ constantModulesMap h' h'' v hv := by
  subst e; rfl

variable {F : Bᵒᵖ ⥤ CommRingCat.{0}} {a : ∀ V, A →+* F.obj V}

/-- The operators `uᵢ - 1` on the presheaf of modules. -/
@[expose] def constantDifference
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) {n : ℕ} (u : Fin n → (F ⟶ F))
    (hu : ∀ i V, ((u i).app V).hom.comp (a V) = a V) (i : Fin n) :
    constantModules F a h ⟶ constantModules F a h :=
  constantModulesMap h h (u i) (hu i) - 𝟙 _

theorem constantDifference_apply
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) {n : ℕ} (u : Fin n → (F ⟶ F))
    (hu : ∀ i V, ((u i).app V).hom.comp (a V) = a V) (i : Fin n) (V : Bᵒᵖ) (x : F.obj V) :
    ((constantDifference h u hu i).app V).hom (ULift.up x) = ULift.up ((u i).app V x - x) := rfl

theorem constantDifference_comm
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) {n : ℕ} (u : Fin n → (F ⟶ F))
    (hu : ∀ i V, ((u i).app V).hom.comp (a V) = a V)
    (hc : ∀ i j, u i ≫ u j = u j ≫ u i) (i j : Fin n) :
    constantDifference h u hu i ≫ constantDifference h u hu j =
      constantDifference h u hu j ≫ constantDifference h u hu i := by
  have e : constantModulesMap h h (u i) (hu i) ≫ constantModulesMap h h (u j) (hu j) =
      constantModulesMap h h (u j) (hu j) ≫ constantModulesMap h h (u i) (hu i) :=
    NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg ULift.up (ConcreteCategory.congr_hom (congrArg (fun r => r.app V) (hc i j)) x.down)))
  simp only [constantDifference, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, e]
  abel

/-- The Koszul complex of the operators `uᵢ - 1`, for commuting ring endomorphisms `uᵢ` that fix
the constants. -/
@[expose] def constantKoszul
    (h : ∀ {V W} (i : V ⟶ W), (F.map i).hom.comp (a V) = a W) {n : ℕ} (u : Fin n → (F ⟶ F))
    (hu : ∀ i V, ((u i).app V).hom.comp (a V) = a V)
    (hc : ∀ i j, u i ≫ u j = u j ≫ u i) :
    CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  koszulCochains (constantModules F a h) (constantDifference h u hu)
    (constantDifference_comm h u hu hc)

end Maps

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "Γ" => gamma q d O
local notation "W₀" => WittVector q (PreTilt O q)

section Modules

variable {A : Type 1} [CommRing A]

/-- The constants of the tilt are compatible with restriction. -/
theorem tiltModules_constants (a : A →+* PreTilt O q) {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((tiltPresheaf c d g).map i).hom.comp ((tiltConstants c d g V.unop).comp a) =
      (tiltConstants c d g W.unop).comp a :=
  congrArg (fun r => r.comp a) (tiltConstants_restrict c d g i)

/-- The constants of the Witt vectors of finite length are compatible with restriction. -/
theorem wittModules_constants (a : A →+* W₀) (n : ℕ) {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((wittPresheaf c d g n).map i).hom.comp ((wittConstants c d g n V.unop).comp a) =
      (wittConstants c d g n W.unop).comp a :=
  congrArg (fun r => r.comp a) (wittConstants_restrict c d g n i)

/-- The constants of `𝔸_inf` are compatible with restriction. -/
theorem ainfModules_constants (a : A →+* W₀) {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((ainfPresheaf c d g).map i).hom.comp ((ainfConstants c d g V.unop).comp a) =
      (ainfConstants c d g W.unop).comp a :=
  congrArg (fun r => r.comp a) (ainfConstants_restrict c d g i)

/-- The Kummer action on Witt vectors of finite length fixes the constants. -/
theorem wittModules_action (a : A →+* W₀) (n : ℕ) (t : Γ) (V : (BasisOpens 𝓑)ᵒᵖ) :
    ((wittPresheafAction c d g n t).app V).hom.comp ((wittConstants c d g n V.unop).comp a) =
      (wittConstants c d g n V.unop).comp a :=
  congrArg (fun r => r.comp a) (wittConstants_action c d g n t V.unop)

/-- The Kummer action on `𝔸_inf` fixes the constants. -/
theorem ainfModules_action (a : A →+* W₀) (t : Γ) (V : (BasisOpens 𝓑)ᵒᵖ) :
    ((ainfAction c d g t).app V).hom.comp ((ainfConstants c d g V.unop).comp a) =
      (ainfConstants c d g V.unop).comp a :=
  congrArg (fun r => r.comp a) (ainfConstants_action c d g t V.unop)

/-- The tilt as a presheaf of modules over a ring mapping to the tilt of `𝒪_C`. -/
@[expose] def tiltModules (a : A →+* PreTilt O q) : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (tiltPresheaf c d g) _ (tiltModules_constants c d g a)

/-- The Witt vectors of length `n` as a presheaf of modules over a ring mapping to
`𝔸_inf(𝒪_C)`. -/
@[expose] def wittModules (a : A →+* W₀) (n : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (wittPresheaf c d g n) _ (wittModules_constants c d g a n)

/-- `𝔸_inf` as a presheaf of modules over a ring mapping to `𝔸_inf(𝒪_C)`. -/
@[expose] def ainfModules (a : A →+* W₀) : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (ainfPresheaf c d g) _ (ainfModules_constants c d g a)

/-- The linear restriction from `𝔸_inf` to Witt vectors of finite length. -/
@[expose] def ainfModulesTruncation (a : A →+* W₀) (n : ℕ) :
    ainfModules c d g a ⟶ wittModules c d g a n :=
  constantModulesMap (ainfModules_constants c d g a) (wittModules_constants c d g a n)
    (ainfTruncation c d g n)
    (fun V => congrArg (fun r => r.comp a) (ainfConstants_truncation c d g n V.unop))

/-- The linear Kummer action on Witt vectors of finite length. -/
@[expose] def wittModulesAction (a : A →+* W₀) (n : ℕ) (t : Γ) :
    wittModules c d g a n ⟶ wittModules c d g a n :=
  constantModulesMap (wittModules_constants c d g a n) (wittModules_constants c d g a n)
    (wittPresheafAction c d g n t) (wittModules_action c d g a n t)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The linear Kummer action on `𝔸_inf`. -/
@[expose] def ainfModulesAction (a : A →+* W₀) (t : Γ) :
    ainfModules c d g a ⟶ ainfModules c d g a :=
  constantModulesMap (ainfModules_constants c d g a) (ainfModules_constants c d g a)
    (ainfAction c d g t) (ainfModules_action c d g a t)

theorem wittModulesAction_one (a : A →+* W₀) (n : ℕ) : wittModulesAction c d g a n 1 = 𝟙 _ :=
  constantModulesMap_id _ _ _ (wittPresheafAction_one c d g n)

theorem wittModulesAction_mul (a : A →+* W₀) (n : ℕ) (s t : Γ) :
    wittModulesAction c d g a n (s * t) =
      wittModulesAction c d g a n t ≫ wittModulesAction c d g a n s :=
  constantModulesMap_comp _ _ _ _ _ _ _ _ _ (wittPresheafAction_mul c d g n s t)

theorem ainfModulesAction_one (a : A →+* W₀) : ainfModulesAction c d g a 1 = 𝟙 _ :=
  constantModulesMap_id _ _ _ (ainfAction_one c d g)

theorem ainfModulesAction_mul (a : A →+* W₀) (s t : Γ) : ainfModulesAction c d g a (s * t) =
    ainfModulesAction c d g a t ≫ ainfModulesAction c d g a s :=
  constantModulesMap_comp _ _ _ _ _ _ _ _ _ (ainfAction_mul c d g s t)

/-- The linear restriction is equivariant for the Kummer action. -/
theorem ainfModulesAction_truncation (a : A →+* W₀) (n : ℕ) (t : Γ) :
    ainfModulesAction c d g a t ≫ ainfModulesTruncation c d g a n =
      ainfModulesTruncation c d g a n ≫ wittModulesAction c d g a n t :=
  (constantModulesMap_comp _ _ _ _ _ _ _ _
    (fun V => (congrArg (fun r => r.hom.comp ((ainfConstants c d g V.unop).comp a))
      (congrArg (fun r => r.app V) (ainfAction_truncation c d g t n))).trans
        ((congrArg (((wittPresheafAction c d g n t).app V).hom.comp ·)
          (congrArg (fun r => r.comp a) (ainfConstants_truncation c d g n V.unop))).trans
            (wittModules_action c d g a n t V))) rfl).symm.trans
    (constantModulesMap_comp _ _ _ _ _ _ _ _ _ (ainfAction_truncation c d g t n))

end Modules

section Koszul

variable {A : Type 1} [CommRing A] {k : ℕ}

theorem wittPresheafAction_comm (n : ℕ) (s t : Γ) :
    wittPresheafAction c d g n s ≫ wittPresheafAction c d g n t =
      wittPresheafAction c d g n t ≫ wittPresheafAction c d g n s :=
  (wittPresheafAction_mul c d g n t s).symm.trans
    ((congrArg (wittPresheafAction c d g n) (mul_comm t s)).trans
      (wittPresheafAction_mul c d g n s t))

theorem ainfAction_comm (s t : Γ) : ainfAction c d g s ≫ ainfAction c d g t =
    ainfAction c d g t ≫ ainfAction c d g s :=
  (ainfAction_mul c d g t s).symm.trans
    ((congrArg (ainfAction c d g) (mul_comm t s)).trans (ainfAction_mul c d g s t))

/-- The Koszul complex of the operators `γᵢ - 1` on Witt vectors of finite length. -/
@[expose] def wittKoszul (a : A →+* W₀) (n : ℕ) (γ : Fin k → Γ) :
    CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  constantKoszul (wittModules_constants c d g a n)
    (fun i => wittPresheafAction c d g n (γ i))
    (fun i => wittModules_action c d g a n (γ i))
    (fun i j => wittPresheafAction_comm c d g n (γ i) (γ j))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The Koszul complex of the operators `γᵢ - 1` on
`𝔸_inf` of the completed limit of the Kummer tower. -/
@[expose] def ainfKoszul (a : A →+* W₀) (γ : Fin k → Γ) :
    CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  constantKoszul (ainfModules_constants c d g a)
    (fun i => ainfAction c d g (γ i))
    (fun i => ainfModules_action c d g a (γ i))
    (fun i j => ainfAction_comm c d g (γ i) (γ j))

end Koszul

section Descent

variable {A : Type 1} [CommRing A] {k : ℕ}
  {b V W : BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)))}

/-- Two-open exactness for the tilt as a presheaf of modules. -/
theorem tiltModules_termExact (hg : g.Etale) (a : A →+* PreTilt O q)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    TermExact (pairSquare (principalOpens_inter ψ) b V W hV hW) (tiltModules c d g a) :=
  constantModules_termExact _ _ _ _ (tilt_pairExact c d g hg hV hW hb)

/-- Two-open exactness for Witt vectors of finite length as a presheaf of modules. -/
theorem wittModules_termExact (hg : g.Etale) (a : A →+* W₀) (n : ℕ)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    TermExact (pairSquare (principalOpens_inter ψ) b V W hV hW) (wittModules c d g a n) :=
  constantModules_termExact _ _ _ _ (witt_pairExact c d g hg n hV hW hb)

/-- Two-open exactness for `𝔸_inf` as a presheaf of modules. -/
theorem ainfModules_termExact (hg : g.Etale) (a : A →+* W₀)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    TermExact (pairSquare (principalOpens_inter ψ) b V W hV hW) (ainfModules c d g a) :=
  constantModules_termExact _ _ _ _ (ainf_pairExact c d g hg hV hW hb)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Derived two-open descent for the tilt. -/
theorem tiltModules_descent (hg : g.Etale) (a : A →+* PreTilt O q)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W)
      ((DerivedCategory.singleFunctor _ 0).obj (tiltModules c d g a)) :=
  descentAt_single _ (tiltModules_termExact c d g hg a hV hW hb)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Derived two-open descent for Witt vectors of
finite length. -/
theorem wittModules_descent (hg : g.Etale) (a : A →+* W₀) (n : ℕ)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W)
      ((DerivedCategory.singleFunctor _ 0).obj (wittModules c d g a n)) :=
  descentAt_single _ (wittModules_termExact c d g hg a n hV hW hb)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Derived two-open descent for `𝔸_inf`. -/
theorem ainfModules_descent (hg : g.Etale) (a : A →+* W₀)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W)
      ((DerivedCategory.singleFunctor _ 0).obj (ainfModules c d g a)) :=
  descentAt_single _ (ainfModules_termExact c d g hg a hV hW hb)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for every complex whose terms are
products of the presheaves `𝔸_inf`, for example a complex of finite cochains. -/
theorem ainf_descent_of_products (hg : g.Etale) (a : A →+* W₀)
    (E : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (ι : ℤ → Type)
    (e : ∀ i, E.X i ≅ productPresheaf fun _ : ι i => ainfModules c d g a)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj E) :=
  descentAt_of_terms (pairSquare (principalOpens_inter ψ) b V W hV hW) E fun i =>
    (TermExact.product _ fun _ => ainfModules_termExact c d g hg a hV hW hb).of_iso _ (e i).symm

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for every complex whose terms are
products of the presheaves of Witt vectors of length `n`. -/
theorem witt_descent_of_products (hg : g.Etale) (a : A →+* W₀) (n : ℕ)
    (E : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ) (ι : ℤ → Type)
    (e : ∀ i, E.X i ≅ productPresheaf fun _ : ι i => wittModules c d g a n)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj E) :=
  descentAt_of_terms (pairSquare (principalOpens_inter ψ) b V W hV hW) E fun i =>
    (TermExact.product _ fun _ => wittModules_termExact c d g hg a n hV hW hb).of_iso _ (e i).symm

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for the Koszul complex on Witt vectors
of finite length. -/
theorem wittKoszul_descent (hg : g.Etale) (a : A →+* W₀) (n : ℕ) (γ : Fin k → Γ)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj (wittKoszul c d g a n γ)) :=
  koszulCochains_descent (pairSquare (principalOpens_inter ψ) b V W hV hW)
    (wittModules_termExact c d g hg a n hV hW hb) _ _

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for the Koszul complex on `𝔸_inf`. -/
theorem ainfKoszul_descent (hg : g.Etale) (a : A →+* W₀) (γ : Fin k → Γ)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj (ainfKoszul c d g a γ)) :=
  koszulCochains_descent (pairSquare (principalOpens_inter ψ) b V W hV hW)
    (ainfModules_termExact c d g hg a hV hW hb) _ _

end Descent

section Period

variable [PeriodPair c]

/-- The ring `𝔸_inf(𝒪_C)` in the large universe, mapping to the Witt vectors of the tilt. This is
the ring of coefficients of `SeparatedModel`. -/
@[expose] def periodConstants : LargeRing (Ainf c) →+* W₀ :=
  largeDown (Ainf c)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. The Koszul
complex over `𝔸_inf(𝒪_C)` has the property required by the field `descent` of `SeparatedModel`, for
all principal opens, including the empty one. -/
theorem ainfKoszul_period_descent (hg : g.Etale) {k : ℕ} (γ : Fin k → Γ) (b V W : BasisOpens 𝓑)
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj (ainfKoszul c d g (periodConstants c) γ)) :=
  ainfKoszul_descent c d g hg (periodConstants c) γ hV hW hb

end Period

end Masullo.Foundations.PrismaticSite.LocalizedTower
