module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodSiteEval

/-!
# Calibration of the unconditional coherent Taylor comparison against `labelledComparison`

Tasks 2486/2494. Evaluation at an index `i` of the unconditional coherent Taylor comparison
`System.unconditionalTaylorPeriodIso` (Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104;
BS Remark 16.16) is computed by `taylorDiagramAt`, the completion-unit automorphism
`taylorCompletionTwist` and `labelledComparison` (resp. `taylorQ`). As a consequence, every value
`taylorToQDiagramIsoAt c Y U i` of the coherent cover comparison is
`taylorCompletionTwist ≫ taylorQ` (`taylorToQDiagramIsoAt_eq_twist_taylorQ`), in particular on
the one-chart cover `spectrumCover E` (`taylorToQDiagramIsoAt_spectrumCover_eq_taylorQ`).
-/

public section
noncomputable section

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace Masullo.Foundations.PrismaticSite.CoherentChange

/-! ### Generic evaluation lemmas -/

section ReflectionUnit

open DerivedCompletion

/-- Maps out of a derived completion into a derived complete object are determined by their
precomposition with the derived completion unit. -/
private theorem completion_hom_ext (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (Y : DerivedCategory (ModuleCat.{0} A)) {Z : DerivedCategory (ModuleCat.{0} A)}
    (hZ : IsDerivedComplete (Ideal.span (Set.range f)) Z)
    {a b : (derivedCompletionFunctor A f).obj Y ⟶ Z}
    (h : (derivedCompletionUnit A f).app Y ≫ a = (derivedCompletionUnit A f).app Y ≫ b) :
    a = b :=
  ((derivedCompletion_isReflection A f).2 Y Z hZ).1 h

/-- Maps out of a derived completion into a derived complete object are determined by their
precomposition with the explicit Čech unit. -/
private theorem cech_hom_ext (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)
    (Y : DerivedCategory (ModuleCat.{0} A)) {Z : DerivedCategory (ModuleCat.{0} A)}
    (hZ : IsDerivedComplete (Ideal.span (Set.range f)) Z)
    {a b : (derivedCompletionFunctor A f).obj Y ⟶ Z}
    (h : (cechUnit A f).app Y ≫ a = (cechUnit A f).app Y ≫ b) : a = b := by
  have hc : (cechUnit A f).app Y ≫ (cechUnitToDerivedCompletionUnitIso A f).hom.app Y =
      (derivedCompletionUnit A f).app Y := by
    rw [← NatTrans.comp_app, cechUnit_comp_toDerivedCompletionUnitIso]
  have hd : (derivedCompletionUnit A f).app Y ≫
        (cechUnitToDerivedCompletionUnitIso A f).inv.app Y = (cechUnit A f).app Y := by
    rw [← hc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h' := completion_hom_ext A f Y hZ (a := (cechUnitToDerivedCompletionUnitIso A f).inv.app Y ≫ a)
    (b := (cechUnitToDerivedCompletionUnitIso A f).inv.app Y ≫ b)
    (by rw [reassoc_of% hd, reassoc_of% hd, h])
  exact (cancel_epi _).1 h'

end ReflectionUnit

section Paste

/-- Abstract pasting used for the flat evaluation identity. -/
private theorem flat_paste {𝒞 : Type*} [Category* 𝒞]
    {FQ FH WQ WH W' V V₁ V₂ V₃ : 𝒞}
    (fqi : FQ ⟶ FH) (fq : FH ⟶ FQ) (eQ : FQ ⟶ WQ) (eH : FH ⟶ WH) (gq : WH ⟶ WQ)
    (d : WQ ⟶ W') (c : W' ⟶ V) (si : V ⟶ V₁) (ti : V₁ ⟶ V₂) (mi : V₂ ⟶ V₃)
    (k : FH ⟶ V₃) (mt : V₃ ⟶ V₁) (sh : V₁ ⟶ V)
    (hn : fq ≫ eQ = eH ≫ gq) (hc : eH ≫ gq ≫ d ≫ c ≫ si ≫ ti ≫ mi = k)
    (hf : fqi ≫ fq = 𝟙 _) (hm : ti ≫ mi ≫ mt = 𝟙 _) (hs : si ≫ sh = 𝟙 _) :
    fqi ≫ k ≫ mt ≫ sh = eQ ≫ d ≫ c := by
  rw [← hc]
  simp only [Category.assoc, reassoc_of% hm, hs, Category.comp_id]
  rw [← reassoc_of% hn, reassoc_of% hf]

/-- Abstract pasting used for evaluation at an index. -/
private theorem eval_paste {𝒞 : Type*} [Category* 𝒞]
    {K' L' Z K L W W₁ W₂ : 𝒞}
    (evφ : K' ⟶ L') (fS : L' ⟶ Z) (aKi : K' ⟶ K) (aK : K ⟶ K') (dφ : K ⟶ L) (aL : L ⟶ L')
    (qS : L ⟶ Z) (fSi : Z ⟶ L') (eEi : K ⟶ W) (tb : W ⟶ W₁) (tf : W₁ ⟶ W₂) (ci : W₂ ⟶ Z)
    (tq : W ⟶ W₂)
    (hφ : dφ ≫ aL = aK ≫ evφ) (haL : aL = qS ≫ fSi) (hf : fSi ≫ fS = 𝟙 Z)
    (hK : aKi ≫ aK = 𝟙 K') (hTq : tb ≫ tf = tq) (hd : dφ ≫ qS = eEi ≫ tq ≫ ci) :
    evφ ≫ fS = aKi ≫ eEi ≫ tb ≫ tf ≫ ci := by
  have h1 : evφ = aKi ≫ dφ ≫ qS ≫ fSi := by
    rw [← haL, hφ, reassoc_of% hK]
  rw [h1]
  simp only [Category.assoc, hf, Category.comp_id]
  rw [hd, ← hTq]
  simp only [Category.assoc]

/-- Abstract pasting used for evaluating units. -/
private theorem unit_paste {𝒞 : Type*} [Category* 𝒞]
    {X X' Y Y' Z Z' : 𝒞}
    (u : X' ⟶ Y') (ai : Y' ⟶ Y) (e : Y ⟶ Z) (hb : Z ⟶ Z') (c : X' ⟶ Z')
    (ai' : X' ⟶ X) (du : X ⟶ Y) (c' : X ⟶ Z) (b : X ⟶ X')
    (hnat : u ≫ ai = ai' ≫ du) (h : du ≫ e = c') (hc : b ≫ c = c' ≫ hb) (hb' : ai' ≫ b = 𝟙 X') :
    u ≫ ai ≫ e ≫ hb = c := by
  rw [reassoc_of% hnat, reassoc_of% h, ← hc, reassoc_of% hb']

/-- Abstract pasting used for the realization step. -/
private theorem realize_paste {𝒞 : Type*} [Category* 𝒞] {P0 P1 P2 D0 D1 M T : 𝒞}
    (a : P0 ⟶ P1) (cwm : P1 ⟶ P2) (m2 : P2 ⟶ M) (ui : M ⟶ T)
    (di0 : P0 ⟶ D0) (b : D0 ⟶ D1) (q : D1 ⟶ M) (tail : M ⟶ T) (di1 : P1 ⟶ D1) (dh1 : D1 ⟶ P1)
    (m : P1 ⟶ M) (mi : M ⟶ P1)
    (hnat : a ≫ di1 = di0 ≫ b) (hd : dh1 = q ≫ mi) (hdd : di1 ≫ dh1 = 𝟙 _) (hmi : mi ≫ m = 𝟙 _)
    (hcw : cwm ≫ m2 = m) (htail : tail = ui) :
    a ≫ cwm ≫ m2 ≫ ui = di0 ≫ b ≫ q ≫ tail := by
  have hq : di1 ≫ q = m := by
    rw [← Category.comp_id q, ← hmi, ← Category.assoc q, ← hd, ← Category.assoc, hdd,
      Category.id_comp]
  rw [htail, ← reassoc_of% hnat, reassoc_of% hq, reassoc_of% hcw]

/-- Abstract pasting for a functor image of a split identity. -/
private theorem tail_paste {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (G : 𝒞 ⥤ 𝒟)
    {M : 𝒟} {A B C : 𝒞} (x34 : M ⟶ G.obj B) (x3 : M ⟶ G.obj A) (d : A ⟶ B) (y12 : B ⟶ C)
    (y3 : C ⟶ A) (hx : x34 = x3 ≫ G.map d) (hy : d ≫ y12 ≫ y3 = 𝟙 A) :
    x34 ≫ G.map y12 ≫ G.map y3 = x3 := by
  rw [hx, Category.assoc, ← G.map_comp, ← G.map_comp, hy, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Abstract pasting for the iterated flat extension. -/
private theorem iterated_paste {𝒞 : Type*} [Category* 𝒞] {Y0 Y1 Y2 Y3 Y4 Y5 Z1 Z2 W1 : 𝒞}
    (ci : Y0 ⟶ Y1) (Gcf : Y1 ⟶ Y2) (Gqm : Y2 ⟶ Y3) (cg' : Y3 ⟶ Y4) (qmg : Y4 ⟶ Y5)
    (cF : Y0 ⟶ Z1) (qmF : Z1 ⟶ Z2) (qsp : Z2 ⟶ Y5) (cg : Y2 ⟶ W1) (es : W1 ⟶ Z1)
    (qmf : W1 ⟶ Y4) (ch : Y1 ⟶ Y0) (Gcfq : Y1 ⟶ Y3) (hG : Gcfq = Gcf ≫ Gqm)
    (hc : Gcf ≫ cg ≫ es = ch ≫ cF) (hci : ci ≫ ch = 𝟙 _) (hn : Gqm ≫ cg' = cg ≫ qmf)
    (hchain : qmf ≫ qmg = es ≫ qmF ≫ qsp) :
    ci ≫ Gcfq ≫ cg' ≫ qmg = (cF ≫ qmF) ≫ qsp := by
  rw [hG]
  have hF : cF = ci ≫ Gcf ≫ cg ≫ es := by rw [hc, reassoc_of% hci]
  rw [hF]
  simp only [Category.assoc]
  rw [reassoc_of% hn, hchain]

/-- Abstract pasting reducing the universe-lifted comparison to level zero. -/
private theorem lift_paste {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (G : 𝒞 ⥤ 𝒟)
    {S1 T1 T2 Z1 : 𝒟} {S0 T0 Z0 Y0 : 𝒞}
    (EAR : S1 ⟶ T2) (EA : S1 ⟶ T1) (ER : T1 ⟶ T2) (cq1 : T2 ⟶ Z1) (ql : Z1 ⟶ G.obj Z0)
    (vS : S1 ⟶ G.obj S0) (vT : T1 ⟶ G.obj T0) (x : S0 ⟶ T0) (cq0 : T0 ⟶ Z0)
    (y : S0 ⟶ Y0) (tw : Y0 ⟶ Y0) (lc : Y0 ⟶ Z0) (TW : G.obj Y0 ⟶ G.obj Y0)
    (LC : G.obj Y0 ⟶ G.obj Z0)
    (hcomp : EAR = EA ≫ ER) (hr : ER ≫ cq1 ≫ ql = vT ≫ G.map cq0)
    (hnat : EA ≫ vT = vS ≫ G.map x) (htw : TW = G.map tw) (hlc : LC = G.map lc)
    (h0 : x ≫ cq0 = y ≫ tw ≫ lc) :
    EAR ≫ cq1 ≫ ql = (vS ≫ G.map y) ≫ TW ≫ LC := by
  rw [hcomp, htw, hlc, Category.assoc, hr, reassoc_of% hnat, ← G.map_comp, h0, G.map_comp,
    G.map_comp, Category.assoc]

/-- Abstract pasting cancelling a diagram completion unit. -/
private theorem diag_paste {𝒞 : Type*} [Category* 𝒞] (Cf : 𝒞 ⥤ 𝒞) (η : 𝟭 𝒞 ⟶ Cf)
    {K T1 T2 T3 T8 : 𝒞} (y1 : K ⟶ T1) (pr : T1 ⟶ T2) (co : T2 ⟶ T3) (iu : Cf.obj T3 ⟶ T3)
    (per' : T3 ⟶ T8) (hiu : η.app T3 ≫ iu = 𝟙 _) :
    η.app K ≫ Cf.map y1 ≫ Cf.map pr ≫ (Cf.map co ≫ iu) ≫ per' = y1 ≫ pr ≫ co ≫ per' := by
  simp only [Category.assoc]
  rw [← reassoc_of% (η.naturality y1), ← reassoc_of% (η.naturality pr),
    ← reassoc_of% (η.naturality co), reassoc_of% hiu]

/-- Abstract pasting reducing a completed comparison to its unit precomposition. -/
private theorem unit_cancel_paste {𝒞 : Type*} [Category* 𝒞]
    {evK evcK HevK T8e Z HY Y : 𝒞}
    (EX : evcK ⟶ T8e) (cq : T8e ⟶ Z) (ec : evcK ⟶ HevK) (eci : HevK ⟶ evcK) (Hh : HevK ⟶ HY)
    (tw : HY ⟶ HY) (lc : HY ⟶ Z) (cUK : evK ⟶ HevK) (evη : evK ⟶ evcK) (W' : evK ⟶ T8e)
    (h : evK ⟶ Y) (cUY : Y ⟶ HY) (dY : Y ⟶ HY)
    (hinj : ∀ a b : HevK ⟶ Z, cUK ≫ a = cUK ≫ b → a = b)
    (hUc : evη ≫ ec = cUK) (hX : evη ≫ EX = W') (hcU : cUK ≫ Hh = h ≫ cUY) (htw : cUY ≫ tw = dY)
    (he1 : ec ≫ eci = 𝟙 _)
    (hmain : W' ≫ cq = h ≫ dY ≫ lc) :
    EX ≫ cq = (ec ≫ Hh) ≫ tw ≫ lc := by
  have key : eci ≫ EX ≫ cq = Hh ≫ tw ≫ lc := hinj _ _ (by
    calc cUK ≫ eci ≫ EX ≫ cq = evη ≫ EX ≫ cq := by
          rw [← hUc, Category.assoc, reassoc_of% he1]
      _ = cUK ≫ Hh ≫ tw ≫ lc := by
          rw [reassoc_of% hX, hmain, reassoc_of% hcU, reassoc_of% htw])
  rw [Category.assoc, ← key, reassoc_of% he1]

/-- Abstract pasting for the level-zero comparison after unit cancellation. -/
private theorem level_paste {𝒦 𝒜 ℬ : Type*} [Category* 𝒦] [Category* 𝒜] [Category* ℬ]
    (Q' : 𝒦 ⥤ 𝒜) (ev : 𝒜 ⥤ ℬ) {X0 X1 : 𝒜} {K2 K3 K4 K5 K6 K7 : 𝒦}
    {Z M2 E0 E1 T0 T1 HT0 HT1 : ℬ}
    (e : X0 ⟶ X1) (fl : X1 ⟶ Q'.obj K2) (g1 : K2 ⟶ K3) (g2 : K3 ⟶ K4) (g3 : K4 ⟶ K5)
    (g4 : K5 ⟶ K6) (g5 : K6 ⟶ K7) (cq : ev.obj (Q'.obj K7) ⟶ Z) (m2 : ev.obj (Q'.obj K2) ⟶ M2)
    (QG : M2 ⟶ Z) (ex0 : ev.obj X0 ⟶ E0) (ex1 : ev.obj X1 ⟶ E1) (TDinvL : E0 ⟶ E1)
    (TDm1 : E1 ⟶ T1) (cmp : T1 ⟶ M2) (TD0 : E0 ⟶ T0) (TDli : T0 ⟶ T1) (dY : T0 ⟶ HT0)
    (lc : HT0 ⟶ Z) (HTli : HT0 ⟶ HT1) (fpc : HT1 ⟶ Z) (dY' : T1 ⟶ HT1)
    (hm : ev.map (Q'.map (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5)) ≫ cq = m2 ≫ QG)
    (hfl : ev.map fl ≫ m2 = ex1 ≫ TDm1 ≫ cmp) (hex : ev.map e ≫ ex1 = ex0 ≫ TDinvL)
    (hlift : TDinvL ≫ TDm1 = TD0 ≫ TDli) (hlc : lc = HTli ≫ fpc) (hd : dY ≫ HTli = TDli ≫ dY')
    (hrest : cmp ≫ QG = dY' ≫ fpc) :
    ev.map ((e ≫ (fl ≫ Q'.map g1) ≫ Q'.map g2) ≫ Q'.map g3 ≫ Q'.map g4 ≫ Q'.map g5) ≫ cq =
      (𝟭 ℬ).map (ex0 ≫ TD0) ≫ dY ≫ lc := by
  have hq : (e ≫ (fl ≫ Q'.map g1) ≫ Q'.map g2) ≫ Q'.map g3 ≫ Q'.map g4 ≫ Q'.map g5 =
      e ≫ fl ≫ Q'.map (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5) := by
    simp only [Q'.map_comp, Category.assoc]
  rw [hq, ev.map_comp, ev.map_comp, Category.assoc, Category.assoc, hm, reassoc_of% hfl,
    reassoc_of% hex, reassoc_of% hlift, hrest, Functor.id_map, Category.assoc, hlc,
    reassoc_of% hd]

/-- Abstract pasting for the lift step. -/
private theorem lift_inv_paste {𝒞 : Type*} [Category* 𝒞] {X0 X1 M0 M1 : 𝒞}
    (ai : X0 ⟶ X1) (a : X1 ⟶ X0) (m0 : X0 ⟶ M0) (m1 : X1 ⟶ M1) (lh : M1 ⟶ M0) (li : M0 ⟶ M1)
    (hL : a ≫ m0 = m1 ≫ lh) (hai : ai ≫ a = 𝟙 _) (hlh : lh ≫ li = 𝟙 _) :
    ai ≫ m1 = m0 ≫ li := by
  rw [← Category.comp_id m1, ← hlh, ← reassoc_of% hL, reassoc_of% hai]

/-- Abstract pasting for the last level-zero identity. -/
private theorem final_paste {𝒞 : Type*} [Category* 𝒞]
    {T1 M0 M1 A1 A2 A3 Z N0 N1 N2 : 𝒞} {HT1 HA1 HA2 HA3 : 𝒞}
    (cmpK : T1 ⟶ M0) (QG : M0 ⟶ Z) (dY' : T1 ⟶ HT1) (fpc : HT1 ⟶ Z)
    (a1 : T1 ⟶ A1) (a2 : A1 ⟶ A2) (a3 : A2 ⟶ A3) (Ha1 : HT1 ⟶ HA1) (Ha2 : HA1 ⟶ HA2)
    (Ha3 : HA2 ⟶ HA3) (dY1 : A1 ⟶ HA1) (dY2 : A2 ⟶ HA2) (dY3 : A3 ⟶ HA3) (dC : HA3 ⟶ Z)
    (nB : A3 ⟶ N1) (qU : N1 ⟶ N2) (qN : N2 ⟶ Z) (nB' : A2 ⟶ N0) (qP : N0 ⟶ N1)
    (nPB : T1 ⟶ M1) (qS : M1 ⟶ N0) (qM : M0 ⟶ M1)
    (hfpc : fpc = Ha1 ≫ Ha2 ≫ Ha3 ≫ dC)
    (hn1 : dY' ≫ Ha1 = a1 ≫ dY1) (hn2 : dY1 ≫ Ha2 = a2 ≫ dY2) (hn3 : dY2 ≫ Ha3 = a3 ≫ dY3)
    (hdC : dY3 ≫ dC = nB ≫ qU ≫ qN) (hnat : a3 ≫ nB = nB' ≫ qP)
    (hA5 : a1 ≫ a2 ≫ nB' = nPB ≫ qS) (hPB : nPB = cmpK ≫ qM)
    (hchain : QG = qM ≫ qS ≫ qP ≫ qU ≫ qN) :
    cmpK ≫ QG = dY' ≫ fpc := by
  rw [hfpc, reassoc_of% hn1, reassoc_of% hn2, reassoc_of% hn3, hdC, reassoc_of% hnat,
    reassoc_of% hA5, hPB, hchain]
  simp only [Category.assoc]

/-- Abstract pasting for a functor image of a five-fold composite. -/
private theorem chain_paste {𝒦 ℒ 𝒜 : Type*} [Category* 𝒦] [Category* ℒ] [Category* 𝒜]
    (E : 𝒦 ⥤ ℒ) (Q' : ℒ ⥤ 𝒜) {K0 K1 K2 K3 K4 K5 : 𝒦}
    (G1 : K0 ⟶ K1) (G2 : K1 ⟶ K2) (G3 : K2 ⟶ K3) (G4 : K3 ⟶ K4) (G5 : K4 ⟶ K5)
    (m : E.obj K0 ⟶ E.obj K1) (sp : E.obj K1 ⟶ E.obj K2) (pr : E.obj K2 ⟶ E.obj K3)
    (co : E.obj K3 ⟶ E.obj K4) (nc : E.obj K4 ⟶ E.obj K5)
    (h1 : E.map G1 = m) (h2 : E.map G2 = sp) (h3 : E.map G3 = pr) (h4 : E.map G4 = co)
    (h5 : E.map G5 = nc) :
    Q'.map (E.map (G1 ≫ G2 ≫ G3 ≫ G4 ≫ G5)) =
      Q'.map m ≫ Q'.map sp ≫ Q'.map pr ≫ Q'.map co ≫ Q'.map nc := by
  rw [E.map_comp, E.map_comp, E.map_comp, E.map_comp, h1, h2, h3, h4, h5]
  simp only [Q'.map_comp]

/-- Abstract pasting for the `taylorQ` corollary. -/
private theorem cor_paste {𝒞 : Type*} [Category* 𝒞] {A B C N1 N R1 Z T : 𝒞}
    (EUC : A ⟶ C) (Eu : A ⟶ B) (Ec : B ⟶ C) (n1 : B ⟶ N1) (n2 : N1 ⟶ N) (n2i : N ⟶ N1)
    (n1i : N1 ⟶ B) (r1 : C ⟶ R1) (r2 : R1 ⟶ Z) (td : A ⟶ T) (tw : T ⟶ T) (lc : T ⟶ N)
    (tq : T ⟶ Z) (hcomp : EUC = Eu ≫ Ec) (h1 : Eu ≫ n1 ≫ n2 = td ≫ tw ≫ lc)
    (h2 : lc ≫ n2i ≫ n1i ≫ Ec ≫ r1 ≫ r2 = tq) (hn2 : n2 ≫ n2i = 𝟙 _) (hn1 : n1 ≫ n1i = 𝟙 _) :
    EUC ≫ r1 ≫ r2 = td ≫ tw ≫ tq := by
  calc EUC ≫ r1 ≫ r2 = (Eu ≫ n1 ≫ n2) ≫ n2i ≫ n1i ≫ Ec ≫ r1 ≫ r2 := by
        rw [hcomp]
        simp only [Category.assoc, reassoc_of% hn2, reassoc_of% hn1]
    _ = td ≫ tw ≫ tq := by
        rw [h1, ← h2]
        simp only [Category.assoc]

/-- Abstract pasting for naturality of a four-step evaluation identification. -/
private theorem nat_paste {𝒟₁ 𝒟₀ 𝒟ₐ 𝒟_b : Type*} [Category* 𝒟₁] [Category* 𝒟₀]
    [Category* 𝒟ₐ] [Category* 𝒟_b]
    (G1 : 𝒟₀ ⥤ 𝒟₁) (G2 : 𝒟ₐ ⥤ 𝒟₀) (G3 : 𝒟_b ⥤ 𝒟ₐ) {S1 S1' : 𝒟₁} {A0 A0' : 𝒟₀}
    {B0 B0' : 𝒟ₐ} {C0 C0' T T' : 𝒟_b}
    (a : S1 ⟶ S1') (vS : S1 ⟶ G1.obj A0) (vS' : S1' ⟶ G1.obj A0') (b : A0 ⟶ A0')
    (ecS : A0 ⟶ G2.obj B0) (ecS' : A0' ⟶ G2.obj B0') (c' : B0 ⟶ B0')
    (exS : B0 ⟶ G3.obj C0) (exS' : B0' ⟶ G3.obj C0') (d : C0 ⟶ C0')
    (qS : C0 ⟶ T) (qS' : C0' ⟶ T') (t : T ⟶ T')
    (hv : a ≫ vS' = vS ≫ G1.map b) (hec : b ≫ ecS' = ecS ≫ G2.map c')
    (hex : c' ≫ exS' = exS ≫ G3.map d) (hq : d ≫ qS' = qS ≫ t) :
    a ≫ vS' ≫ G1.map (ecS' ≫ G2.map (exS' ≫ G3.map qS')) =
      (vS ≫ G1.map (ecS ≫ G2.map (exS ≫ G3.map qS))) ≫ G1.map (G2.map (G3.map t)) := by
  calc a ≫ vS' ≫ G1.map (ecS' ≫ G2.map (exS' ≫ G3.map qS'))
      = vS ≫ G1.map (b ≫ ecS' ≫ G2.map (exS' ≫ G3.map qS')) := by
        rw [reassoc_of% hv]
        simp only [CategoryTheory.Functor.map_comp]
    _ = vS ≫ G1.map (ecS ≫ G2.map (c' ≫ exS' ≫ G3.map qS')) := by
        rw [reassoc_of% hec]
        simp only [CategoryTheory.Functor.map_comp]
    _ = vS ≫ G1.map (ecS ≫ G2.map (exS ≫ G3.map (d ≫ qS'))) := by
        rw [reassoc_of% hex, G3.map_comp]
    _ = _ := by
        rw [hq]
        simp only [Functor.map_comp, Category.assoc]

/-- Abstract pasting for the evaluation of `taylorToQDiagramIsoAt`. -/
private theorem at_paste {𝒞 : Type*} [Category* 𝒞] {X A Z1 Z XP R AP QP QD : 𝒞}
    (tdi : X ⟶ A) (td : A ⟶ X) (eT : A ⟶ Z1) (qq1 : Z1 ⟶ Z) (qq2 : Z ⟶ QD) (eri : A ⟶ XP)
    (eU : XP ⟶ R) (rz : R ⟶ QP) (qr : QP ⟶ QD) (tdP : XP ⟶ AP) (twP : AP ⟶ AP) (tqP : AP ⟶ QP)
    (fo : X ⟶ AP) (twD : X ⟶ X) (tqD : X ⟶ QD) (fq : QD ⟶ QP)
    (hti : tdi ≫ td = 𝟙 _) (h : eT ≫ qq1 ≫ qq2 = eri ≫ eU ≫ rz ≫ qr)
    (hb : eU ≫ rz = tdP ≫ twP ≫ tqP) (hc : eri ≫ tdP = td ≫ fo)
    (htw : fo ≫ twP = twD ≫ fo) (htq : fo ≫ tqP = tqD ≫ fq) (hret : fq ≫ qr = 𝟙 _) :
    tdi ≫ eT ≫ qq1 ≫ qq2 = twD ≫ tqD := by
  rw [h, reassoc_of% hb, reassoc_of% hc, reassoc_of% hti, reassoc_of% htw, reassoc_of% htq,
    hret, Category.comp_id]

end Paste

section FlatEval

open CochainComplex.DerivedExtensionScalars

variable (I : Type) [SmallCategory I] {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

/-- The diagram-level form of the flat evaluation identity. -/
private theorem flatIso_derivedEval (hg : g.Flat) (X : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (derivedEval I (ModuleCat.{0} S)).map ((extendDiagramFlatIso I g hg).hom.app X) ≫
        (derivedEvalQ I (ModuleCat.{0} S)).hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (extendDiagramEval I g).hom.app (DerivedCategory.Q.obj X) ≫
        ((Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor).map
          ((derivedEvalQ I (ModuleCat.{0} R)).hom.app X) ≫
        ((Functor.whiskeringRight I _ _).map
          (totalDerivedExtensionScalars.{0,0,0} g).comparison).app ((cofc).obj X) := by
  have hc := extendDiagramEval_hom_app_counit I g X
  have hn := (extendDiagramEval I g).hom.naturality
    ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app X)
  simp only [Functor.comp_map] at hn
  rw [extendDiagramFlatIso_hom_app]
  simp only [Functor.map_comp, Category.assoc] at hc ⊢
  refine flat_paste _ _ _ _ _ _ _ _ _ _ _ _ _ hn hc ?_ ?_ ?_
  · exact ((extendDiagram I g ⋙ derivedEval I (ModuleCat.{0} S)).mapIso
      ((DerivedCategory.quotientCompQhIso _).app X)).inv_hom_id
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm).trans
        ((derivedEval I (ModuleCat.{0} S)).mapIso
          (((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} S)).app
            (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)).symm ≪≫
            (Qh.mapIso (((extendValues I g).mapHomotopyCategoryFactors
              (ComplexShape.up ℤ)).app X)).symm)).hom_inv_id)
  · rw [Iso.inv_hom_id_app]

/-- Paper: Complete I.3.5.3.1, p. 102 (flat coefficient change), evaluated at an index.
After derived evaluation at `i`, the flat valuewise extension comparison `extendDiagramFlatIso`
is the evaluated `extendDiagramEval` followed by the modulewise comparison of the derived
extension of scalars with degreewise extension. -/
theorem flatIso_eval (hg : g.Flat) (X : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) (i : I) :
    ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategory.map
        ((extendDiagramFlatIso I g hg).hom.app X) ≫
      ((evaluation I (ModuleCat.{0} S)).obj i).mapDerivedCategoryFactors.hom.app
        (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
    (evalCommute (extendDiagramEval I g) i).hom.app (DerivedCategory.Q.obj X) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map
        (((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategoryFactors.hom.app X) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app
        ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) := by
  have hd := congrArg (fun τ => NatTrans.app τ i) (flatIso_derivedEval I g hg X)
  simp only [NatTrans.comp_app] at hd
  have hnat := (derivedEvalApp (ModuleCat.{0} S) i).hom.naturality
    ((extendDiagramFlatIso I g hg).hom.app X)
  have haS := derivedEvalApp_hom_app_Q (ModuleCat.{0} S) i
    (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
  have haR := derivedEvalApp_hom_app_Q (ModuleCat.{0} R) i X
  rw [evalCommute_hom_app, Category.assoc, Category.assoc]
  refine eval_paste _ _ _ _ _ _ _ _ _ _ _ _ _ hnat haS (Iso.inv_hom_id_app _ _)
    (Iso.inv_hom_id_app _ _) ?_ hd
  rw [← CategoryTheory.Functor.map_comp, haR]
  exact congrArg (totalDerivedExtensionScalars.{0,0,0} g).functor.map
    ((Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id_app _ _)).trans
      (Category.comp_id _)))

end FlatEval

section CompleteEval

open DerivedCompletion

variable {I : Type} [SmallCategory I] (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The upstream `completeDiagramEval` coincides with the transparent `completeDiagramEvalIso`. -/
theorem completeDiagramEval_eq_iso : completeDiagramEval I A f = completeDiagramEvalIso I A f :=
  completeDiagramEval_eq_iso_of_app_Q I A f
    (fun M => (cechHomResolved_hom_app A f M).trans (cechHomResolvedIso_hom_app A f M).symm)
    (completeDiagramEval_hom_app_Q I A f)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
Through the evaluation identification `evalCommute (completeDiagramEval …)` used by
`taylorDiagramAt`, the canonical diagram completion unit evaluates to the explicit Čech unit. -/
theorem completeDiagramUnit_evalCommute (i : I) (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (evalCommute (completeDiagramEval I A f) i).hom.app K =
    (cechUnit A f).app (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) := by
  have h := congrArg (fun τ => NatTrans.app (NatTrans.app τ K) i)
    (completeDiagramUnit_eval_iso I A f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  have hnat := (derivedEvalApp (ModuleCat.{0} A) i).inv.naturality
    ((completeDiagramUnit I A f).app K)
  have hc := (cechUnit A f).naturality ((derivedEvalApp (ModuleCat.{0} A) i).hom.app K)
  rw [evalCommute_hom_app, completeDiagramEval_eq_iso]
  exact unit_paste _ _ _ _ _ _ _ _ _ hnat h hc (Iso.inv_hom_id_app _ _)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103. Through `evalCommute (completeDiagramEval …)`
followed by the canonical automorphism `cechUnitToDerivedCompletionUnitIso`, the canonical
diagram completion unit evaluates to `DerivedCompletion.derivedCompletionUnit`. -/
theorem completeDiagramUnit_evalCommute_derivedCompletionUnit (i : I)
    (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (evalCommute (completeDiagramEval I A f) i).hom.app K ≫
      (cechUnitToDerivedCompletionUnitIso A f).hom.app
        (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) =
    (derivedCompletionUnit A f).app
      (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K) := by
  rw [← Category.assoc, completeDiagramUnit_evalCommute]
  exact congrArg (fun τ : 𝟭 _ ⟶ derivedCompletionFunctor A f =>
    τ.app (((evaluation I (ModuleCat.{0} A)).obj i).mapDerivedCategory.obj K))
    (cechUnit_comp_toDerivedCompletionUnitIso A f)

end CompleteEval

section ExtendComp

open HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasZeroObject ℰ] [HasZeroMorphisms 𝒞] [HasZeroMorphisms 𝒟] [HasZeroMorphisms ℰ]

/-- Inverse component formula of `mapHomologicalComplexExtendIso` in a degree in the image. -/
private theorem extendIso_inv_f (F : 𝒞 ⥤ 𝒟) [F.PreservesZeroMorphisms] (K : HomologicalComplex 𝒞 c)
    (e : c.Embedding c') {i : ι} {i' : ι'} (h : e.f i = i') :
    (mapHomologicalComplexExtendIso F K e).inv.f i' =
      F.map (K.extendXIso e h).hom ≫ (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  rw [← cancel_mono ((mapHomologicalComplexExtendIso F K e).hom.f i'), ← comp_f, Iso.inv_hom_id,
    id_f, mapHomologicalComplexExtendIso_hom_f F K e h, Category.assoc, Iso.inv_hom_id_assoc,
    ← F.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

/-- `mapHomologicalComplexExtendIso` of a composite functor is the composite of the two
comparison isomorphisms. -/
theorem extendIso_comp_inv (F₁ : 𝒞 ⥤ 𝒟) (F₂ : 𝒟 ⥤ ℰ) [F₁.PreservesZeroMorphisms]
    [F₂.PreservesZeroMorphisms] (K : HomologicalComplex 𝒞 c) (e : c.Embedding c') :
    (F₂.mapHomologicalComplex c').map (mapHomologicalComplexExtendIso F₁ K e).inv ≫
        (mapHomologicalComplexExtendIso F₂ ((F₁.mapHomologicalComplex c).obj K) e).inv =
      (mapHomologicalComplexExtendIso (F₁ ⋙ F₂) K e).inv ≫
        extendMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) c).inv.app K) e := by
  ext i'
  cases hi : e.r i' with
  | none =>
    exact (isZero_extend_X' _ e i' hi).eq_of_tgt _ _
  | some a =>
    have h : e.f a = i' := e.f_eq_of_r_eq_some hi
    rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, extendIso_inv_f F₁ K e h,
      extendIso_inv_f F₂ _ e h, extendIso_inv_f (F₁ ⋙ F₂) K e h, extendMap_f _ e h,
      F₂.map_comp, Category.assoc,
      ← F₂.map_comp_assoc (((F₁.mapHomologicalComplex c).obj K).extendXIso e h).inv,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    simp only [Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.refl_inv]
    erw [NatTrans.id_app, Category.id_comp]
    rfl

/-- Extension by zero absorbs the identity comparison `mapHomologicalComplexCompIso (Iso.refl _)`. -/
theorem extend_compIsoRefl {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    [Preadditive 𝒞] [Preadditive 𝒟] [Preadditive ℰ] [HasZeroObject ℰ]
    (F₁ : 𝒞 ⥤ 𝒟) (F₂ : 𝒟 ⥤ ℰ) [F₁.Additive] [F₂.Additive]
    (Y : CochainComplex 𝒞 ℕ) {M : CochainComplex ℰ ℕ}
    (B : ((F₁ ⋙ F₂).mapHomologicalComplex (ComplexShape.up ℕ)).obj Y ⟶ M) :
    (ComplexShape.embeddingUpNat.extendFunctor ℰ).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (ComplexShape.up ℕ)).hom.app Y ≫
          B) =
      (ComplexShape.embeddingUpNat.extendFunctor ℰ).map B := by
  have h : (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂))
      (ComplexShape.up ℕ)).hom.app Y = 𝟙 _ := by
    ext n
    simp [Functor.mapHomologicalComplexCompIso]
  rw [h, Category.id_comp]

end ExtendComp

section ExtensionComp

open CochainComplex.DerivedExtensionScalars Masullo.ADII.Hab.PeriodNormalization

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

local notation "emb" => ComplexShape.embeddingUpNat

/-- The chain-level splitting of extension of scalars along a factorization `g.comp f = F`. -/
@[expose] def extendSplitIso (f : A →+* B) (g : B →+* C) {F : A →+* C} (h : g.comp f = F) :
    (ModuleCat.extendScalars.{0,0,0} F).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (ModuleCat.extendScalars.{0,0,0} f).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        (ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (ComplexShape.up ℕ) :=
  NatIso.mapHomologicalComplex (eqToIso (congrArg (fun φ => ModuleCat.extendScalars.{0,0,0} φ)
      h.symm) ≪≫ ModuleCat.extendScalarsComp f g) (ComplexShape.up ℕ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)).symm

/-- Paper: Complete I.3.5.3.1, p. 102 (iterated flat extension). The composite of two flat
nonnegative extension comparisons, through `totalDerivedExtensionScalarsComp`, is the flat
nonnegative extension comparison of the composite followed by the chain-level splitting. -/
theorem nonnegativeExtensionIso_comp (f : A →+* B) (g : B →+* C) (hf : f.Flat) (hg : g.Flat)
    {F : A →+* C} (hF : F.Flat) (h : g.comp f = F) (K : CochainComplex (ModuleCat.{0} A) ℕ) :
    eqToHom (congrArg (fun φ => (totalDerivedExtensionScalars.{0,0,0} φ).functor.obj
        (Q.obj (K.extend (emb)))) h.symm) ≫
      (totalDerivedExtensionScalarsComp.{0,0} f g).inv.app (Q.obj (K.extend (emb))) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).functor.map ((nonnegativeExtensionIso f hf).hom.app K) ≫
      (nonnegativeExtensionIso g hg).hom.app
        (((ModuleCat.extendScalars.{0,0,0} f).mapHomologicalComplex (ComplexShape.up ℕ)).obj K) =
    (nonnegativeExtensionIso F hF).hom.app K ≫
      Q.map (((emb).extendFunctor _).map ((extendSplitIso f g h).hom.app K)) := by
  subst h
  have hc := totalDerivedExtensionScalarsComp_comparison f g (K.extend (emb))
  have hn := (totalDerivedExtensionScalars.{0,0,0} g).comparison.naturality
    (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} f) K
      (emb)).inv
  have hch := extendIso_comp_inv (ModuleCat.extendScalars.{0,0,0} f)
    (ModuleCat.extendScalars.{0,0,0} g) K (emb)
  have hnf := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor
    (ModuleCat.extendScalars.{0,0,0} (g.comp f)) K (ModuleCat.extendScalarsComp.{0,0} f g).hom (emb)
  have hsplit : (extendSplitIso f g rfl).hom.app K =
      (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp.{0,0} f g).hom
        (ComplexShape.up ℕ)).app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)).inv.app K := by
    ext n
    simp [extendSplitIso]
  rw [eqToHom_refl, Category.id_comp, nonnegativeExtensionIso_hom_app,
    nonnegativeExtensionIso_hom_app, nonnegativeExtensionIso_hom_app]
  refine iterated_paste _ _ _ _ _ _ _ _ _ _ _ _ _ (CategoryTheory.Functor.map_comp _ _ _) hc
    (Iso.inv_hom_id_app (totalDerivedExtensionScalarsComp.{0,0} f g) _) hn ?_
  have hchain : ((ModuleCat.extendScalars.{0,0,0} g).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} f) K
          (emb)).inv ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} g)
        (((ModuleCat.extendScalars.{0,0,0} f).mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
          (emb)).inv =
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp.{0,0} f g)
          (ComplexShape.up ℤ)).inv.app (K.extend (emb)) ≫
        (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} (g.comp f))
          K (emb)).inv ≫
        ((emb).extendFunctor _).map ((extendSplitIso f g rfl).hom.app K) := by
    rw [hch, hsplit]
    erw [CategoryTheory.Functor.map_comp]
    exact (Iso.inv_hom_id_app_assoc (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{0,0} f g) (ComplexShape.up ℤ)) _ _).symm.trans
      (congrArg (_ ≫ ·) ((reassoc_of% hnf) _))
  exact (CategoryTheory.Functor.map_comp DerivedCategory.Q _ _).symm.trans
    ((congrArg DerivedCategory.Q.map hchain).trans
      ((CategoryTheory.Functor.map_comp DerivedCategory.Q _ _).trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp DerivedCategory.Q _ _))))

end ExtensionComp

section RealizeEval

variable {I : Type} [SmallCategory I] (R : Type) [CommRing R]

local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete I.3.5.3.2, p. 103 (realization of normalized envelopes), evaluated at an
index. The universe-lift realization step, evaluated at `i` and composed with the evaluation
identifications of `qLiftChains`, is the evaluation identification of the valuewise lift. -/
theorem realizeStep_eval (F : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (i : I) :
    ((evaluation I (ModuleCat.{1} R)).obj i).mapDerivedCategory.map
        (eqToHom (congrArg (fun G => G.obj (Q.obj (collectQ.obj (F ⋙ (emb).extendFunctor _))))
            (valuewise_eq (ModuleCat.uliftFunctor.{1,0} R))) ≫
          (((Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{1,0} R)).mapDerivedCategoryFactors).hom.app
            (collectQ.obj (F ⋙ (emb).extendFunctor _)) ≫
          Q.map ((collectWhiskerNatIso (ModuleCat.uliftFunctor.{1,0} R)).hom.app (F ⋙ (emb).extendFunctor _))) ≫
      (collectQEval (F ⋙ qLiftChains R) i).hom ≫ (qLiftChainsIso R).hom.app (F.obj i) =
    (evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} R)) i).hom.app (Q.obj (collectQ.obj (F ⋙ (emb).extendFunctor _))) ≫
      (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.map (collectQEval (F ⋙ (emb).extendFunctor _) i).hom := by
  have hv := congrArg (fun e => e.hom.app (collectQ.obj (F ⋙ (emb).extendFunctor _)))
    (valuewiseFactors_eq_of_eq (ModuleCat.uliftFunctor.{1,0} R) (I := I))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    eqToIso.hom, eqToHom_app] at hv
  rw [evalCommute_hom_app, valuewiseEval_hom_app_Q, derivedEvalApp_hom_app_Q]
  simp only [NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% hv, CategoryTheory.Functor.map_comp, Category.assoc]
  have hd := derivedEvalApp_hom_app_Q (ModuleCat.{1} R) i
    ((((Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{1,0} R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (collectQ.obj (F ⋙ (emb).extendFunctor _)))
  have hcw := ((evaluation I (ModuleCat.{1} R)).obj i).mapDerivedCategoryFactors_hom_naturality
    ((collectWhiskerNatIso (ModuleCat.uliftFunctor.{1,0} R)).hom.app (F ⋙ (emb).extendFunctor _))
  have hid : (((evaluation I (ModuleCat.{1} R)).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((collectWhiskerNatIso (ModuleCat.uliftFunctor.{1,0} R)).hom.app
        (F ⋙ (emb).extendFunctor _)) = 𝟙 _ := by
    ext n
    rfl
  replace hcw := hcw.trans ((congrArg (_ ≫ ·) ((congrArg DerivedCategory.Q.map hid).trans
    (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _))
  have e1 : ((derivedEvalQ I (ModuleCat.{0} R)).inv.app
        (collectQ.obj (F ⋙ (emb).extendFunctor _))).app i ≫
      ((derivedEvalQ I (ModuleCat.{0} R)).hom.app
        (collectQ.obj (F ⋙ (emb).extendFunctor _))).app i = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app, NatTrans.id_app]
  refine realize_paste _ _ _ _ _ _ _ _ _ _ _ _
    ?_ hd
    (Iso.inv_hom_id_app (derivedEvalApp (ModuleCat.{1} R) i) _)
    (Iso.inv_hom_id_app ((evaluation I (ModuleCat.{1} R)).obj i).mapDerivedCategoryFactors _) hcw ?_
  · exact (derivedEvalApp (ModuleCat.{1} R) i).inv.naturality ((valuewiseFactors
      (ModuleCat.uliftFunctor.{1,0} R)).hom.app (collectQ.obj (F ⋙ (emb).extendFunctor _)))
  · refine tail_paste (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory _ _
      (((derivedEvalQ I (ModuleCat.{0} R)).inv.app (collectQ.obj (F ⋙ (emb).extendFunctor _))).app i)
      _ _ ?_ ?_
    · rw [qLiftChainsIso_hom_app]
      rfl
    · have e2 : ((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategoryFactors.inv.app
            (collectQ.obj (F ⋙ (emb).extendFunctor _)) ≫
          (collectQEval (F ⋙ (emb).extendFunctor _) i).hom = 𝟙 _ :=
        Iso.inv_hom_id_app ((evaluation I (ModuleCat.{0} R)).obj i).mapDerivedCategoryFactors _
      exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans
        (Category.comp_id _)))).trans e1

end RealizeEval

end Masullo.Foundations.PrismaticSite.CoherentChange

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

open Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open Masullo.Complete.BettiLattices FiniteAffines

section TaylorCalibration

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorCalibrationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorCalibrationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102 (completed Taylor sections). The canonical natural
automorphism of the completed Taylor sections `taylorOverPeriod c` comparing the explicit Čech
completion unit with the chosen reflection unit `DerivedCompletion.derivedCompletionUnit`. -/
@[expose] def taylorCompletionTwist : taylorOverPeriod c ≅ taylorOverPeriod c :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} PB).functor)
      (cechUnitToDerivedCompletionUnitIso W PJ))
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

/-- The evaluated period step: after evaluation at `i`, the collected period comparison is the
extension by zero of `normalizedComparison` at the chart. -/
private theorem periodStep_evalHC {I : Type} [PartialOrder I] (P : System I) (i : I) :
    (((evaluation I (ModuleCat.{0} W)).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (collectQ.map (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft P.charts
            (Functor.isoWhiskerLeft (primeCochains p)
              (Functor.mapHomologicalComplexCompIso (Iso.refl
                (ModuleCat.extendScalars.{0,0,0} (periodPadicBase p.val c.C c.ε c.roots) ⋙
                  ToricNerve.complete (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots})))
                (ComplexShape.up ℕ)) ≪≫
              normalizedComparison p c.C c.ε c.roots))
          ((emb).extendFunctor (ModuleCat.{0} W))).hom) =
      ((emb).extendFunctor (ModuleCat.{0} W)).map
        ((normalizedComparison p c.C c.ε c.roots).hom.app (cech (P.B i).q)) :=
  CoherentChange.extend_compIsoRefl
    (ModuleCat.extendScalars.{0,0,0} (periodPadicBase p.val c.C c.ε c.roots))
    (ToricNerve.complete (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}))
    ((primeCochains p).obj (cech (P.B i).q))
    ((normalizedComparison p c.C c.ε c.roots).hom.app (cech (P.B i).q))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating the unconditional coherent Taylor comparison `P.unconditionalTaylorPeriodIso c` at
`i : I`, followed by the evaluation identifications of `qLiftChains`, is the evaluation
identification `taylorDiagramAt`, the completion-unit automorphism `taylorCompletionTwist`
(the explicit Čech unit versus `DerivedCompletion.derivedCompletionUnit`; not assumed to be the
identity) and the labelled comparison `labelledComparison` of the chart `P.B i`. -/
theorem System.unconditionalTaylorPeriodIso_eval {I : Type} [PartialOrder I] (P : System I)
    (i : I) :
    ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.map
          (P.unconditionalTaylorPeriodIso c).hom ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) =
      (taylorDiagramAt c P.rings i).hom ≫ (taylorCompletionTwist c).hom.app (P.rings.obj i) ≫
        (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom := by
  rw [System.unconditionalTaylorPeriodIso_def, System.taylorPeriodIsoExposed_hom, taylorDiagramAt_hom]
  refine lift_paste (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (CategoryTheory.Functor.map_comp _ _ _) (CoherentChange.realizeStep_eval W (P.normalized c) i)
    ((evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) i).hom.naturality _) rfl rfl ?_
  have hZ : IsDerivedComplete (Ideal.span (Set.range PJ))
      ((periodCochains p c.C c.ε c.roots ⋙ (emb).extendFunctor _ ⋙ DerivedCategory.Q).obj
        (cech (P.B i).q)) :=
    DerivedCompleteRecurrence.isDerivedComplete_of_iso
      ((derivedComparison p c.C c.ε c.roots).app (cech (P.B i).q))
      ((derivedCompletion_isReflection W PJ).1 _)
  have hu := (canonicalCompletionUnit I W PJ).isIso_unit _ (P.complete_values c)
  refine unit_cancel_paste _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun a b hab => CoherentChange.cech_hom_ext W PJ _ hZ hab)
    (CoherentChange.completeDiagramUnit_evalCommute W PJ i _)
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _
      (diag_paste _ (completeDiagramUnit I W PJ) _ _ _ _ _ (@IsIso.hom_inv_id _ _ _ _ _ hu))))
    ((cechUnit W PJ).naturality _).symm
    (congrArg (fun τ => NatTrans.app τ _) (cechUnit_comp_toDerivedCompletionUnitIso W PJ))
    (Iso.hom_inv_id_app (evalCommute (completeDiagramEval I W PJ) i) _) ?_
  refine level_paste DerivedCategory.Q ((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategory
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategoryFactors_hom_naturality _)
    (CoherentChange.flatIso_eval I PB (System.periodBase_flat c) _ i)
    ((evalCommute (extendDiagramEval I PB) i).hom.naturality _) ?_
    (commonPeriodComparison_hom p c.C c.ε (P.B i).q c.roots (P.B i).A (P.B i).φ)
    ((derivedCompletionUnit W PJ).naturality _).symm ?_
  · have hLiso : IsIso (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight P.liftNat
        ((emb).extendFunctor (ModuleCat.{0} (AdicCompletion (Ideal.span (Set.singleton h))
          (Polynomial ℤ))))))) :=
      (collectQ_isIso_iff _).2 fun i =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i)
    refine (CategoryTheory.Functor.map_comp (totalDerivedExtensionScalars.{0,0,0} PB).functor _ _).symm.trans
      ((congrArg (totalDerivedExtensionScalars.{0,0,0} PB).functor.map ?_).trans
        (CategoryTheory.Functor.map_comp _ _ _))
    refine lift_inv_paste _ _ _ _ _ _
      (((evaluation I _).obj i).mapDerivedCategoryFactors_hom_naturality _)
      ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg _ (@IsIso.inv_hom_id _ _ _ _ _ hLiso)).trans
          (CategoryTheory.Functor.map_id _ _)))
      ((congrArg (· ≫ (liftIso (P.B i).V (P.B i).A (P.B i).φ).inv)
        (liftIso_hom (P.B i).V (P.B i).A (P.B i).φ)).symm.trans (Iso.hom_inv_id _))
  · refine final_paste _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (finitePeriodComparison_hom p c.C c.ε (P.B i).q c.roots)
      ((derivedCompletionUnit W PJ).naturality _).symm
      ((derivedCompletionUnit W PJ).naturality _).symm
      ((derivedCompletionUnit W PJ).naturality _).symm
      (derivedComparison_unit p c.C c.ε c.roots (cech (P.B i).q))
      ((Hab.PeriodNormalization.nonnegativeExtensionIso (periodPadicBase p.val c.C c.ε c.roots)
        (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)).hom.naturality (toPrime p (P.B i).q))
      ((Category.assoc _ _ _).trans (CoherentChange.nonnegativeExtensionIso_comp
        (toPadicTaylor p.val) (periodPadicBase p.val c.C c.ε c.roots) (padic_flat p)
        (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots) (System.periodBase_flat c)
        (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots) _))
      (Hab.PeriodNormalization.nonnegativeExtensionIso_hom_app _ _ _) ?_
    refine chain_paste _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · ext n : 1
      exact (Category.id_comp _).trans (congrArg (fun φ => HomologicalComplex.Hom.f φ n)
        (extendCommIso_hom_app (ModuleCat.extendScalars.{0,0,0} PB)
          (Affine.normalize (Affine.finiteCech (P.B i).V))))
    · exact congrArg (fun τ => ((emb).extendFunctor (ModuleCat.{0} W)).map
        (NatTrans.app τ (Affine.normalize (Affine.finiteCech (P.B i).V)))) (System.splitIso_hom c)
    · ext n
      rfl
    · ext n
      rfl
    · exact periodStep_evalHC c P i

end TaylorCalibration

end Masullo.Foundations.PrismaticSite.PeriodLabels

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

open Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange

section TaylorQCalibration

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local instance taylorQCalibrationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorQCalibrationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating the choice-free coherent comparison `P.canonicalTaylorSiteIso c` at `i : I` is the
evaluation identification `taylorDiagramAt`, the completion-unit automorphism
`taylorCompletionTwist`, and the algebraic period comparison `taylorQ`. -/
theorem System.canonicalTaylorSiteIso_eval_taylorQ {I : Type} [PartialOrder I] (P : System I)
    (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalTaylorSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex (QBase.period c)) i).hom ≫
        (qLowerComplexIso (QBase.period c)).hom.app (P.rings.obj i) =
      (taylorDiagramAt c P.rings i).hom ≫ (taylorCompletionTwist c).hom.app (P.rings.obj i) ≫
        (taylorQ c).hom.app (P.rings.obj i) :=
  cor_paste _ _ _ _ _ _ _ _ _ _ _ _ _
    ((congrArg (fun e => ((evaluation I Mw).obj i).mapDerivedCategory.map e.hom)
      (P.canonicalTaylorSiteIso_def c)).trans (CategoryTheory.Functor.map_comp _ _ _))
    (P.unconditionalTaylorPeriodIso_eval c i)
    (System.canonicalPeriodSiteIso_eval_taylorQ c P i)
    (Iso.hom_inv_id_app (qLiftChainsIso W) _) (Iso.hom_inv_id _)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104. The evaluated unconditional
comparison followed by `realizationAt` is `taylorDiagramAt`, the completion-unit automorphism
and `taylorQ`. -/
theorem System.unconditionalTaylorPeriodIso_realizationAt {I : Type} [PartialOrder I]
    (P : System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.unconditionalTaylorPeriodIso c).hom ≫
        (P.realizationAt c i).hom =
      (taylorDiagramAt c P.rings i).hom ≫ (taylorCompletionTwist c).hom.app (P.rings.obj i) ≫
        (taylorQ c).hom.app (P.rings.obj i) :=
  (System.canonicalTaylorSiteIso_eval c P i).symm.trans (P.canonicalTaylorSiteIso_eval_taylorQ c i)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The evaluation identification `taylorDiagramAt`
is natural in the diagram of smooth rings. -/
theorem taylorDiagramAt_natural {I : Type} [PartialOrder I] {D D' : I ⥤ SmoothZ} (α : D ⟶ D')
    (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map ((taylorDiagramFunctor c I).map α) ≫
        (taylorDiagramAt c D' i).hom =
      (taylorDiagramAt c D i).hom ≫ (taylorOverPeriod c).map (α.app i) := by
  rw [taylorDiagramAt_hom, taylorDiagramAt_hom]
  exact nat_paste (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory
    (derivedCompletionFunctor W PJ) (totalDerivedExtensionScalars.{0,0,0} PB).functor
    _ _ _ _ _ _ _ _ _ _ _ _ _
    ((evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) i).hom.naturality _)
    ((evalCommute (completeDiagramEval I W PJ) i).hom.naturality _)
    ((evalCommute (extendDiagramEval I PB) i).hom.naturality _)
    (((evaluation I _).obj i).mapDerivedCategoryFactors_hom_naturality _)

end TaylorQCalibration

end Masullo.Foundations.PrismaticSite.PeriodLabels

namespace Masullo.Foundations.PrismaticSite

open Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural
open Masullo.Complete.BettiLattices FiniteAffines PeriodLabels

section TaylorToQTwistPaste

/-- Abstract pasting for the evaluated coherent comparison through a retract. -/
private theorem twist_paste {𝒞 : Type*} [Category* 𝒞] {X0 X1 R QP QD TD TP : 𝒞}
    (L : X0 ⟶ QD) (a : X0 ⟶ X1) (u : X1 ⟶ R) (real : R ⟶ QP) (qr : QP ⟶ QD)
    (tdD : X0 ⟶ TD) (tdP : X1 ⟶ TP) (twD : TD ⟶ TD) (twP : TP ⟶ TP) (tqD : TD ⟶ QD)
    (tqP : TP ⟶ QP) (ti : TD ⟶ TP) (qi : QD ⟶ QP)
    (hL : L = a ≫ u ≫ real ≫ qr) (h1 : u ≫ real = tdP ≫ twP ≫ tqP)
    (h2 : a ≫ tdP = tdD ≫ ti) (h3 : ti ≫ twP = twD ≫ ti) (h4 : ti ≫ tqP = tqD ≫ qi)
    (h5 : qi ≫ qr = 𝟙 QD) :
    L = tdD ≫ twD ≫ tqD := by
  rw [hL, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5, Category.comp_id]

/-- Abstract pasting transporting a natural composite along an isomorphism. -/
private theorem transport_paste {𝒞 : Type*} [Category* 𝒞] {E' R' QR QE : 𝒞}
    (x : R' ⟶ QR) (m : E' ⟶ R') (mi : R' ⟶ E') (twR : R' ⟶ R') (twE : E' ⟶ E')
    (tqR : R' ⟶ QR) (tqE : E' ⟶ QE) (qmi : QR ⟶ QE)
    (hA : x = twR ≫ tqR) (hn1 : mi ≫ tqE = tqR ≫ qmi) (hn2 : mi ≫ twE = twR ≫ mi)
    (hmi : m ≫ mi = 𝟙 E') :
    m ≫ x ≫ qmi = twE ≫ tqE := by
  rw [hA, Category.assoc, ← hn1, ← reassoc_of% hn2, reassoc_of% hmi]

end TaylorToQTwistPaste

section TaylorToQTwist

open AOmega PullbackClosure IntegralQPeriod

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (Opposite.op R)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorToQTwistNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorToQTwistComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Mw" => (ModuleCat W : Type 2)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
For every finite affine cover `U` of a smooth scheme `Y` and every intersection `i`, the
evaluated unconditional coherent comparison `taylorToQDiagramIso c Y U` followed by the
evaluation identification `qDiagramAt` is the evaluation identification `taylorDiagramAt`, the
completion-unit automorphism `taylorCompletionTwist` (not assumed to be the identity) and the
algebraic period comparison `taylorQ` at the ring `(rings Y U).obj i`. -/
theorem taylorToQDiagramIso_eval_twist (Y : SmSch) (U : FiniteAffines Y.obj)
    (i : U.intersections) :
    ((evaluation U.intersections Mw).obj i).mapDerivedCategory.map
          (taylorToQDiagramIso c Y U).hom ≫
        (qDiagramAt b Y U i).hom =
      (taylorDiagramAt c (FiniteAffines.rings Y U) i).hom ≫
        (taylorCompletionTwist c).hom.app ((FiniteAffines.rings Y U).obj i) ≫
        (taylorQ c).hom.app ((FiniteAffines.rings Y U).obj i) := by
  obtain ⟨P, r, e, he, hret⟩ := coherentTaylorToQSiteIso_exists_retract c (FiniteAffines.rings Y U)
  let E := ((evaluation U.intersections Mw).obj i).mapDerivedCategory
  have hhom : E.map (taylorToQDiagramIso c Y U).hom =
      E.map ((taylorDiagramFunctor c U.intersections).map r.i) ≫
      E.map (P.canonicalTaylorSiteIso c).hom ≫
      E.map (Q.map (collectQ.map (Functor.whiskerRight r.r (qLowerComplex b)))) :=
    (congrArg (fun iso => E.map iso.hom) hret).trans
      ((congrArg E.map (coherentTaylorToQSiteIsoOfRetract_hom c r e he)).trans
        ((E.map_comp _ _).trans (congrArg (_ ≫ ·) (E.map_comp _ _))))
  have hr : r.i.app i ≫ r.r.app i = 𝟙 _ := congrArg (fun φ => NatTrans.app φ i) r.retract
  have hL : E.map (taylorToQDiagramIso c Y U).hom ≫ (qDiagramAt b Y U i).hom =
      E.map ((taylorDiagramFunctor c U.intersections).map r.i) ≫
        E.map (P.canonicalTaylorSiteIso c).hom ≫
        ((collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i)) ≫
        (qSections b).map (r.r.app i) := by
    refine (congrArg (· ≫ _) hhom).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) (qDiagramAt_hom b Y U i)).trans ?_
    exact (collectQ_qLowerComplex_eval c r.r i).trans (Category.assoc _ _ _).symm
  exact twist_paste
    (E.map (taylorToQDiagramIso c Y U).hom ≫ (qDiagramAt b Y U i).hom)
    (E.map ((taylorDiagramFunctor c U.intersections).map r.i))
    (E.map (P.canonicalTaylorSiteIso c).hom)
    ((collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
      (qLowerComplexIso b).hom.app (P.rings.obj i))
    ((qSections b).map (r.r.app i))
    (taylorDiagramAt c (FiniteAffines.rings Y U) i).hom
    (taylorDiagramAt c P.rings i).hom
    ((taylorCompletionTwist c).hom.app ((FiniteAffines.rings Y U).obj i))
    ((taylorCompletionTwist c).hom.app (P.rings.obj i))
    ((taylorQ c).hom.app ((FiniteAffines.rings Y U).obj i))
    ((taylorQ c).hom.app (P.rings.obj i))
    ((taylorOverPeriod c).map (r.i.app i))
    ((qSections b).map (r.i.app i))
    hL
    (P.canonicalTaylorSiteIso_eval_taylorQ c i)
    (taylorDiagramAt_natural c r.i i)
    ((taylorCompletionTwist c).hom.naturality (r.i.app i))
    ((taylorQ c).hom.naturality (r.i.app i))
    (((qSections b).map_comp _ _).symm.trans
      ((congrArg (qSections b).map hr).trans ((qSections b).map_id _)))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
The value `taylorToQDiagramIsoAt c Y U i` of the unconditional coherent comparison at an
intersection is the completion-unit automorphism `taylorCompletionTwist` followed by the
algebraic period comparison `taylorQ` at `(rings Y U).obj i`. -/
theorem taylorToQDiagramIsoAt_eq_twist_taylorQ (Y : SmSch) (U : FiniteAffines Y.obj)
    (i : U.intersections) :
    (taylorToQDiagramIsoAt c Y U i).hom =
      (taylorCompletionTwist c).hom.app ((FiniteAffines.rings Y U).obj i) ≫
        (taylorQ c).hom.app ((FiniteAffines.rings Y U).obj i) :=
  (taylorToQDiagramIsoAt_hom c Y U i).trans
    ((congrArg (_ ≫ ·) (taylorToQDiagramIso_eval_twist c Y U i)).trans
      (Iso.inv_hom_id_assoc _ _))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16, p. 113.
On the one-chart cover `spectrumCover E` of a smooth `ℤ`-algebra `E` (for instance
`AOmega.Gaussian.algebra`), transporting
`taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)` along the restriction
isomorphism `periodRestriction E (spectrumCover E) (spectrumTop E)` gives the completion-unit
automorphism `taylorCompletionTwist` followed by `taylorQ` at `E`. -/
theorem taylorToQDiagramIsoAt_spectrumCover_eq_taylorQ (E : SmoothZ) :
    have := spectrumTop_restriction_iso E
    (taylorOverPeriod c).map (periodRestriction E (spectrumCover E) (spectrumTop E)) ≫
        (taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)).hom ≫
        (qSections b).map (inv (periodRestriction E (spectrumCover E) (spectrumTop E))) =
      (taylorCompletionTwist c).hom.app E ≫ (taylorQ c).hom.app E := by
  intro _
  exact transport_paste _ _ _ _ _ _ _ _
    (taylorToQDiagramIsoAt_eq_twist_taylorQ c Sp(E) (spectrumCover E) (spectrumTop E))
    ((taylorQ c).hom.naturality (inv (periodRestriction E (spectrumCover E) (spectrumTop E))))
    ((taylorCompletionTwist c).hom.naturality
      (inv (periodRestriction E (spectrumCover E) (spectrumTop E))))
    (((taylorOverPeriod c).map_comp _ _).symm.trans
      ((congrArg (taylorOverPeriod c).map (IsIso.hom_inv_id _)).trans
        ((taylorOverPeriod c).map_id _)))

end TaylorToQTwist

end Masullo.Foundations.PrismaticSite
