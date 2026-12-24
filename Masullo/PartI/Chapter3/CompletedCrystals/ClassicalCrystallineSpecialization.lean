module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison
public import Masullo.PartI.Chapter3.CompletedCrystals.GluingAndClassical
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Faces
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorIteration

/-!
# Specialization at q = 1

Complete Theorem I.3.4.2.1, pp. 92–97 and Proposition I.3.4.3.1, pp. 97–98.
The scalar extension is along the actual quotient in every simplex. On the
two presentations we follow this quotient with the identification with the
factorially completed PD envelope.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory ModuleCat Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Lifting ClassicalCech
open scoped Simplicial TensorProduct
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ

section Composition
variable {A B C : Δ ⥤ CommRingCat.{0}} (u : A ⟶ B) (v : B ⟶ C)

private def compVertex (M : ModuleCat.{0} (A.obj ⦋0⦌)) :
    (extendScalars ((u ≫ v).app ⦋0⦌).hom).obj M ≅
    (extendScalars (v.app ⦋0⦌).hom).obj ((extendScalars (u.app ⦋0⦌).hom).obj M) :=
  (extendScalarsComp (u.app ⦋0⦌).hom (v.app ⦋0⦌).hom).app M

private theorem compVertex_gen {M : ModuleCat.{0} (A.obj ⦋0⦌)} (x : M) :
    (compVertex u v M).hom (gen ((u ≫ v).app ⦋0⦌).hom x) =
      gen (v.app ⦋0⦌).hom (gen (u.app ⦋0⦌).hom x) :=
  extendScalarsComp_hom_app_one_tmul _ _ M x

private def scalarEdge {M : ModuleCat.{0} (A.obj ⦋0⦌)}
    (f : pull A (1 : Fin 2) M ⟶ pull A (0 : Fin 2) M) :=
  Step.act (u.app ⦋1⦌).hom (pullSwap u (M' := M) (1 : Fin 2)) (pullSwap u (M' := M) (0 : Fin 2)) f

private theorem edge_send {M : ModuleCat.{0} (A.obj ⦋0⦌)}
    (f : pull A (1 : Fin 2) M ⟶ pull A (0 : Fin 2) M) (x : pull A (1 : Fin 2) M) :
    scalarEdge u f (Step.send _ (pullSwap u (M' := M) (1 : Fin 2)) x) =
      Step.send _ (pullSwap u (M' := M) (0 : Fin 2)) (f x) :=
  by
    unfold scalarEdge Step.send
    apply Step.act_gen

private theorem compAt (M : ModuleCat.{0} (A.obj ⦋0⦌)) (i : Fin 2) :
    ∀ x : pull A i M,
      Step.send _ (Step.atPos (u ≫ v) (compVertex u v M) i) x =
        Step.send _ (pullSwap v (M' := ((extendScalars (u.app ⦋0⦌).hom).obj M)) i)
          (Step.send _ (pullSwap u (M' := M) i) x) := by
  let k := (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
  let e := (extendScalarsComp (u.app ⦋1⦌).hom (v.app ⦋1⦌).hom).app (pull A i M)
  let b := (extendScalars (v.app ⦋1⦌).hom).mapIso (pullSwap u (M' := M) i) ≪≫
    pullSwap v (M' := ((extendScalars (u.app ⦋0⦌).hom).obj M)) i
  have h (x : pull A i M) :
      (e ≪≫ b).hom (gen ((u ≫ v).app ⦋1⦌).hom x) =
        Step.send _ (pullSwap v (M' := ((extendScalars (u.app ⦋0⦌).hom).obj M)) i)
          (Step.send _ (pullSwap u (M' := M) i) x) :=
    (congrArg b.hom (extendScalarsComp_hom_app_one_tmul (u.app ⦋1⦌).hom (v.app ⦋1⦌).hom (pull A i M) x)).trans
      (congrArg (pullSwap v (M' := ((extendScalars (u.app ⦋0⦌).hom).obj M)) i).hom
        (Step.map_gen (v.app ⦋1⦌).hom (pullSwap u (M' := M) i).hom (gen (u.app ⦋1⦌).hom x)))
  suffices w : (Step.atPos (u ≫ v) (compVertex u v M) i).hom = (e ≪≫ b).hom by
    intro x
    exact (CategoryTheory.congr_fun w _).trans (h x)
  apply ((extendRestrictScalarsAdj ((u ≫ v).app ⦋1⦌).hom).homEquiv _ _).injective
  apply Step.gen_ext k
  intro x
  refine (Step.atPos_gen (u ≫ v) (compVertex u v M) i x).trans (Eq.trans ?_ (h (gen k x)).symm)
  simp only [Step.send, compVertex_gen, k, Step.swap_gen]
  rfl

private theorem compEdge (X : Strat A) :
    pullMap (B := C) (1 : Fin 2) (compVertex u v X.M).hom ≫ (scalarEdge v (scalarEdge u X.σ.ε.hom)) =
      scalarEdge (u ≫ v) X.σ.ε.hom ≫ pullMap (B := C) (0 : Fin 2) (compVertex u v X.M).hom := by
  apply Step.ext_gen (pullSwap (u ≫ v) (M' := X.M) (1 : Fin 2))
  intro x
  have l := congrArg (scalarEdge v (scalarEdge u X.σ.ε.hom)) (compAt u v X.M 1 x)
  have w := edge_send v (scalarEdge u X.σ.ε.hom) (Step.send _ (pullSwap u (M' := X.M) (1 : Fin 2)) x)
  have t := congrArg (Step.send _ (pullSwap v (M' := (extendScalars (u.app ⦋0⦌).hom).obj X.M) (0 : Fin 2)))
    (edge_send u X.σ.ε.hom x)
  have r := congrArg (pullMap (B := C) (0 : Fin 2) (compVertex u v X.M).hom) (edge_send (u ≫ v) X.σ.ε.hom x)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  have a := l.trans w
  have a' := a.trans t
  have b := (compAt u v X.M 0 (X.σ.ε.hom x)).symm.trans r.symm
  simp only [Step.send, Step.atPos, Iso.trans_hom, ModuleCat.comp_apply] at a' b
  have c := a'.trans b
  simp only [pullMapIso, CategoryTheory.Functor.mapIso_hom, pullMap] at c ⊢
  exact c

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The associativity
isomorphism of scalar extension intertwines the two actual edges. -/
def stratBaseChangeComp : bc (u ≫ v) ≅ bc u ⋙ bc v :=
  NatIso.ofComponents (fun X => Strat.isoMk (compVertex u v X.M) (compEdge u v X)) (by
    intro X Y f
    exact Strat.Hom.ext ((extendScalarsComp (u.app ⦋0⦌).hom (v.app ⦋0⦌).hom).hom.naturality f.hom))

theorem stratBaseChangeComp_gen (X : Strat A) (x : X.M) :
    ((stratBaseChangeComp u v).hom.app X).hom (gen ((u ≫ v).app ⦋0⦌).hom x) =
      gen (v.app ⦋0⦌).hom (gen (u.app ⦋0⦌).hom x) := compVertex_gen u v x

end Composition

section Specialization
variable {A B : Δ ⥤ CommAlgCat.{0} S}

/-- Forget the base action on an arrow of completed nerves. -/
@[expose] def underlyingMap (u : A ⟶ B) : forgetAlg A ⟶ forgetAlg B :=
  Functor.whiskerRight u (forget₂ _ _)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The quotient to first
precision, on representatives in every degree. -/
@[expose] def redProjection (B : Δ ⥤ CommAlgCat.{0} S) : forgetAlg B ⟶ redObj B 1 where
  app a := CommRingCat.ofHom (modOne (B.obj a))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => (modOne_map (B.map f) x).symm

theorem redProjection_natural (u : A ⟶ B) :
    underlyingMap u ≫ redProjection B = redProjection A ≫ red u 1 :=
  NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x => (modOne_map (u.app a) x).symm)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. Extend the vertex,
edge and horizontal maps along the quotient by h. -/
@[expose] def redStrat (B : Δ ⥤ CommAlgCat.{0} S) :
    Strat (forgetAlg B) ⥤ Strat (redObj B 1) :=
  bc (redProjection B)

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Specialization
commutes with arbitrary scalar extensions of completed diagrams. -/
def redStrat_natural (u : A ⟶ B) :
    bc (underlyingMap u) ⋙ redStrat B ≅ redStrat A ⋙ bc (red u 1) :=
  (stratBaseChangeComp _ _).symm ≪≫
    eqToIso (congrArg bc (redProjection_natural u)) ≪≫ stratBaseChangeComp _ _

variable {D E : Δ ⥤ CommRingCat.{0}}

/-- Specialize into specified classical coordinates. -/
@[expose] def specializeStrat (e : redObj A 1 ≅ D) : Strat (forgetAlg A) ⥤ Strat D :=
  bc (redProjection A ≫ e.hom)

/-- The same operation in two stages, first reducing, then transporting. -/
def specializeStrat_iso (e : redObj A 1 ≅ D) :
    specializeStrat e ≅ redStrat A ⋙ bc e.hom :=
  stratBaseChangeComp _ _

/-- The classical arrow in the specified coordinates. -/
@[expose] def specialMap (u : A ⟶ B) (e : redObj A 1 ≅ D) (d : redObj B 1 ≅ E) : D ⟶ E :=
  e.inv ≫ red u 1 ≫ d.hom

theorem specialMap_square (u : A ⟶ B) (e : redObj A 1 ≅ D) (d : redObj B 1 ≅ E) :
    underlyingMap u ≫ (redProjection B ≫ d.hom) =
      (redProjection A ≫ e.hom) ≫ specialMap u e d := by
  rw [← Category.assoc, redProjection_natural, Category.assoc, Category.assoc,
    specialMap, e.hom_inv_id_assoc]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The pullback square in
classical coordinates, natural in all horizontal morphisms. -/
def specializeStrat_natural (u : A ⟶ B) (e : redObj A 1 ≅ D) (d : redObj B 1 ≅ E) :
    bc (underlyingMap u) ⋙ specializeStrat d ≅ specializeStrat e ⋙ bc (specialMap u e d) :=
  (stratBaseChangeComp _ _).symm ≪≫
    eqToIso (congrArg bc (specialMap_square u e d)) ≪≫ stratBaseChangeComp _ _

theorem specialMap_comp {C : Δ ⥤ CommAlgCat.{0} S} {G : Δ ⥤ CommRingCat.{0}}
    (u : A ⟶ B) (v : B ⟶ C) (e : redObj A 1 ≅ D) (d : redObj B 1 ≅ E) (g : redObj C 1 ≅ G) :
    specialMap (u ≫ v) e g = specialMap u e d ≫ specialMap v d g := by
  have h : red (u ≫ v) 1 = red u 1 ≫ red v 1 := by
    exact NatTrans.ext (funext fun a => (redFunctor 1).map_comp (u.app a) (v.app a))
  simp only [specialMap, h, Category.assoc, d.hom_inv_id_assoc]

end Specialization

section Presentations

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Reduction on the polynomial presentation. -/
@[expose] def redList (U : Sm) (V : generatingSets U.obj) :
    Strat (forgetAlg (DV U V)) ⥤ Strat (PDnerve (poly V) U) :=
  specializeStrat (redListIso U V)

/-- The quotient morphism to the factorial PD diagonal. -/
@[expose] def frameProjection (F : Frame) : F.completedDiagonal ⟶ PDnerve F.R F.R :=
  redProjection (DXalg F) ≫ (redFrameIso F).hom

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Reduction on the identity presentation. -/
@[expose] def redFrame (F : Frame) : Strat F.completedDiagonal ⥤ Strat (PDnerve F.R F.R) :=
  bc (frameProjection F)

/-- The comparison with the two-step functor on the polynomial presentation. -/
def redList_iso (U : Sm) (V : generatingSets U.obj) :
    redList U V ≅ redStrat (DV U V) ⋙ bc (redListIso U V).hom :=
  specializeStrat_iso _

/-- The comparison with the two-step functor on the identity presentation. -/
def redFrame_iso (F : Frame) :
    redFrame F ≅ redStrat (DXalg F) ⋙ bc (redFrameIso F).hom :=
  specializeStrat_iso (redFrameIso F)

variable (F : Frame) (V : generatingSets F.R.obj)

/-- The arrow from the identity PD nerve to the list PD nerve. -/
@[expose] def pdFrameMap (hV : HasCoords F V) : PDnerve F.R F.R ⟶ PDnerve (poly V) F.R :=
  specialMap (frameMap F V hV) (redFrameIso F) (redListIso F.R V)

theorem pdFrameMap_apply (hV : HasCoords F V) (a : Δ)
    (x : pdCompletion (envelope F.R a.len).object) :
    (pdFrameMap F V hV).app a x = liftPD (PDFrame.extension F V a hV) x :=
  PDFrame.reduced_frame F V a hV x

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The horizontal comparison
for the chosen étale lifts, with the PD extension on the bottom edge. -/
def redStrat_frameMap (hV : HasCoords F V) :
    bc (underlyingMap (frameMap F V hV)) ⋙ redList F.R V ≅ redFrame F ⋙ bc (pdFrameMap F V hV) :=
  specializeStrat_natural _ _ _

end Presentations

section Enlargement
variable (U : Sm) {V W : generatingSets U.obj}

/-- The classical arrow for enlargement of an arbitrary generating set. -/
@[expose] def pdEnlargeMap (hVW : V ≤ W) : PDnerve (poly V) U ⟶ PDnerve (poly W) U :=
  specialMap (enlargeMap U hVW) (redListIso U V) (redListIso U W)

private theorem pdList_apply {T : Sm} {Z : generatingSets T.obj} (u : DV U V ⟶ DV T Z)
    (a : Δ) (r : stageRing U V a.len ⟶ stageRing T Z a.len)
    (he : ∀ x : (DV U V).obj a,
      listSpecialEquiv T Z a (modOne _ (u.app a x)) =
        pdCompletionFunctor.map r (listSpecialEquiv U V a (modOne _ x)))
    (x : pdCompletion (stageRing U V a.len)) :
    (specialMap u (redListIso U V) (redListIso T Z)).app a x = pdCompletionFunctor.map r x := by
  obtain ⟨z,hz⟩ := modOne_surjective ((DV U V).obj a) ((redListIso U V).inv.app a x)
  have hx : listSpecialEquiv U V a (modOne _ z) = x :=
    (congrArg (listSpecialEquiv U V a) hz).trans
      (CategoryTheory.congr_fun ((redListIso U V).inv_hom_id_app a) x)
  change listSpecialEquiv T Z a (reduction.map (u.app a)
    ((redListIso U V).inv.app a x)) = _
  rw [← hz, modOne_map, he, hx]

/-- In each degree this is the completed PD map sending each independent
symbol to the symbol with the same label in the larger presentation. -/
theorem pdEnlargeMap_spec (hVW : V ≤ W) (a : Δ) :
    ∃ r : stageRing U V a.len ⟶ stageRing U W a.len,
      (∀ j i, r (stageVariable U V j i) = stageVariable U W j (larger U hVW i)) ∧
      ∀ x : pdCompletion (stageRing U V a.len),
        (pdEnlargeMap U hVW).app a x = pdCompletionFunctor.map r x := by
  obtain ⟨r, hr, he⟩ := enlarge_special U hVW a
  exact ⟨r, hr, pdList_apply U (enlargeMap U hVW) a r he⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Enlarging before or after
specialization gives naturally isomorphic PD stratifications. -/
def redStrat_enlargeMap (hVW : V ≤ W) :
    bc (underlyingMap (enlargeMap U hVW)) ⋙ redList U W ≅ redList U V ⋙ bc (pdEnlargeMap U hVW) :=
  specializeStrat_natural _ _ _

theorem pdFrameMap_enlarge (F : Frame) {V W : generatingSets F.R.obj}
    (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    pdFrameMap F V hV ≫ pdEnlargeMap F.R hVW = pdFrameMap F W hW := by
  unfold pdFrameMap pdEnlargeMap
  rw [← specialMap_comp, frameMap_enlarge F hVW hV hW]

end Enlargement

section OperatorDescent
variable {R T : Type} [CommRing R] [CommRing T] {p : R →+* T} {r : R}
  {P : ModuleCat.{0} R}

private theorem gen_nsmul (p : R →+* T) (n : ℕ) (x : P) :
    gen p (n • x) = n • gen p x :=
  map_nsmul ((extendRestrictScalarsAdj p).unit.app P).hom n x

private theorem gen_kernel (hp : Step.Quot p r) (hP : Step.FP P) (x : P) (hx : gen p x = 0) :
    ∃ y : P, r • y = x := by
  let L := ModuleCat.of R R
  let f : L ⟶ P := ofHom ((LinearMap.id : R →ₗ[R] R).smulRight x)
  have h : Step.act p (Iso.refl _) (Iso.refl _) f = 0 := by
    apply Step.gen_ext p
    intro t
    refine (Step.act_gen (Iso.refl _) (Iso.refl _) f t).trans ?_
    change gen p ((t : R) • x) = 0
    rw [Step.gen_smul, hx, smul_zero]
  have hl : Step.FP L := ⟨inferInstanceAs (Module.Finite R R),
    inferInstanceAs (Module.Projective R R)⟩
  obtain ⟨b,hb⟩ := (Step.act_ker (Iso.refl _) (Iso.refl _) hp hl hP f).mp h
  exact ⟨b (1 : R), (CategoryTheory.congr_fun hb (1 : R)).trans (one_smul R x)⟩

private theorem descend_operator (hp : Step.Quot p r) (hP : Step.FP P) (D : P →+ P)
    (hD : ∀ x : P, D (r • x) = r • D x) :
    let Q := (extendScalars p).obj P
    ∃ d : Q →+ Q, ∀ x : P, d (gen p x) = gen p (D x) := by
  intro Q
  let q : P →+ Q := ((extendRestrictScalarsAdj p).unit.app P).hom.toAddMonoidHom
  have h : q.ker ≤ (q.comp D).ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := gen_kernel hp hP x hx
    change gen p (D (r • y)) = 0
    rw [hD, Step.gen_smul, hp.zero, zero_smul]
  have hq : Function.Surjective q := Step.gen_onto hp.onto P
  let a := (⟨q.comp D, h⟩ : {g : P →+ Q // q.ker ≤ g.ker})
  exact ⟨q.liftOfSurjective hq a, q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) a⟩

end OperatorDescent

section Ordinary
open PowerSeries
variable {F : Frame}

private theorem cc_quot (F : Frame) : Step.Quot (constantCoeff (R := ↑F.R.obj)) X :=
  ⟨fun x => ⟨C x, constantCoeff_C _⟩, fun _ => X_dvd_iff.symm⟩

/-- Each Jackson operator descends through the constant coefficient map. -/
theorem existsNabla (M : F.Connection) (i : Fin F.dim) :
    let Q := (extendScalars (constantCoeff (R := ↑F.R.obj))).obj M.M
    ∃ d : Q →+ Q, ∀ x : M.M, d (gen (constantCoeff (R := ↑F.R.obj)) x) =
      gen (constantCoeff (R := ↑F.R.obj)) (M.D i x) :=
  descend_operator (cc_quot F) ⟨M.finite, M.projective⟩ (M.D i)
    (fun v => by simpa only [PowerSeries.map_X] using M.scalar i X v)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The ordinary connection on
R ⊗_{R⟦h⟧} M. Its operators descend since each Dᵢ commutes with h. -/
@[expose] def ordinaryObj (M : F.Connection) : F.Ordinary where
  M := (extendScalars (constantCoeff (R := ↑F.R.obj))).obj M.M
  finite := (Step.FP.ext (constantCoeff (R := ↑F.R.obj)) (P := M.M) ⟨M.finite, M.projective⟩).1
  projective := (Step.FP.ext (constantCoeff (R := ↑F.R.obj)) (P := M.M) ⟨M.finite, M.projective⟩).2
  nabla i := (existsNabla M i).choose
  leibniz i r v := by
    obtain ⟨x,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M v
    have hr : r • gen (constantCoeff (R := ↑F.R.obj)) x =
        gen (constantCoeff (R := ↑F.R.obj)) (C r • x) := by rw [Step.gen_smul, constantCoeff_C]
    rw [hr, (existsNabla M i).choose_spec, M.leibniz, Step.gen_add,
      Step.gen_smul, Step.gen_smul, (F.shift_spec i).2.1, constantCoeff_C,
      (existsNabla M i).choose_spec]
  commute i j v := by
    obtain ⟨x,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M v
    simp only [(existsNabla M i).choose_spec, (existsNabla M j).choose_spec]
    exact congrArg (gen (constantCoeff (R := ↑F.R.obj))) (M.commute i j x)
  quasiNilpotent i v n := by
    obtain ⟨x,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M v
    obtain ⟨b,hb⟩ := M.quasiNilpotent x i n
    refine ⟨b, fun k hk => ?_⟩
    obtain ⟨w,z,hz⟩ := hb k hk
    have h : Function.Semiconj (gen (constantCoeff (R := ↑F.R.obj)) (M := M.M))
        (M.D i) (existsNabla M i).choose :=
      fun y => ((existsNabla M i).choose_spec y).symm
    refine ⟨gen (constantCoeff (R := ↑F.R.obj)) w, ((h.iterate_right k) x).symm.trans ?_⟩
    rw [hz, Step.gen_add, Step.gen_smul, constantCoeff_X, zero_smul, add_zero]
    exact gen_nsmul _ n.val.factorial w

theorem ordinaryObj_nabla (M : F.Connection) (i : Fin F.dim) (v : M.M) :
    (ordinaryObj M).nabla i (gen (constantCoeff (R := ↑F.R.obj)) v) =
      gen (constantCoeff (R := ↑F.R.obj)) (M.D i v) :=
  (existsNabla M i).choose_spec v

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The same scalar extension
takes a horizontal map to the induced horizontal map on special fibres. -/
@[expose] def ordinaryFunctor (F : Frame) : F.Connection ⥤ F.Ordinary where
  obj := ordinaryObj
  map {M N} f := ⟨(extendScalars (constantCoeff (R := ↑F.R.obj))).map f.linear, by
    intro i v
    obtain ⟨x,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M v
    erw [ordinaryObj_nabla, Step.map_gen, Step.map_gen, ordinaryObj_nabla, f.horizontal]⟩
  map_id M := Frame.Ordinary.Hom.ext ((extendScalars (constantCoeff (R := ↑F.R.obj))).map_id M.M)
  map_comp f g := Frame.Ordinary.Hom.ext
    ((extendScalars (constantCoeff (R := ↑F.R.obj))).map_comp f.linear g.linear)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The actual q = 1 reduction
with its specified quotient, base-change isomorphism and operator formulas. -/
@[expose] def reduce (F : Frame) : Frame.Reduction F where
  reduce := ordinaryFunctor F
  quotient M := (extendRestrictScalarsAdj (constantCoeff (R := ↑F.R.obj))).unit.app M.M
  baseChange M := by
    let p := constantCoeff (R := ↑F.R.obj)
    let adj := extendRestrictScalarsAdj p
    change IsIso ((adj.homEquiv M.M ((extendScalars p).obj M.M)).symm (adj.unit.app M.M))
    rw [← Adjunction.homEquiv_id, Equiv.symm_apply_apply]
    infer_instance
  operators := ordinaryObj_nabla
  natural f := Step.map_gen (constantCoeff (R := ↑F.R.obj)) f.linear

end Ordinary

section Substitution
open Limits Masullo.ADII.Site.ChartLabels
local notation "J" => (ℕ+)ᵒᵖ
variable {U T : Sm} (f : U ⟶ T) (V : generatingSets U.obj) (W : generatingSets T.obj)

/-- Paper: Complete (I.3.4.3.1), p. 97. Membership of the image of
every label. Distinct labels may have equal images. -/
@[expose] def CarriesLabels : Prop := ∀ x, x ∈ V.val → f.hom x ∈ W.val

private def pairBase (U T : Sm) : Bool → Sm
  | false => U
  | true => T

private def pairArrow (hf : CarriesLabels f V W) :
    (⟨false,V⟩ : Label (inducedFunctor (pairBase U T))) ⟶ ⟨true,W⟩ :=
  ⟨InducedCategory.homMk f, hf⟩

private def pairApp (hf : CarriesLabels f V W) (t : Δ × J × J) :
    ((chartLevels _).obj (listLabel U V)).obj t ⟶ ((chartLevels _).obj (listLabel T W)).obj t :=
  ((chartLevels _).map (pairArrow f V W hf)).app t

private theorem pairNatural (hf : CarriesLabels f V W) {t t' : Δ × J × J} (g : t ⟶ t') :
    ((chartLevels _).obj (listLabel U V)).map g ≫ pairApp f V W hf t' =
      pairApp f V W hf t ≫ ((chartLevels _).obj (listLabel T W)).map g :=
  ((chartLevels _).map (pairArrow f V W hf)).naturality g

private def pairLevels (hf : CarriesLabels f V W) :
    (chartLevels _).obj (listLabel U V) ⟶ (chartLevels _).obj (listLabel T W) where
  app := pairApp f V W hf
  naturality _ _ := pairNatural f V W hf

/-- The substitutions on the independent symbols at both finite precisions. -/
def substLevel (hf : CarriesLabels f V W) : atList U V ⟶ atList T W :=
  (flipFunctor _ _ _).map (Functor.curry.map (pairLevels f V W hf))

theorem substLevel_point (hf : CarriesLabels f V W) (a : Δ) (s r : ℕ+)
    (j : Fin (a.len + 1)) (x : V.val) :
    ((substLevel f V W hf).app (op s, op r)).app a
      (chartPoint (listLabel U V) (a, op s, op r) j x) =
    chartPoint (listLabel T W) (a, op s, op r) j ⟨f.hom x.val, hf _ x.property⟩ :=
  chartPoint_change (pairArrow f V W hf) (a, op s, op r) j x

private def substRing (hf : CarriesLabels f V W) : limit (diagonalTower U V) ⟶ limit (diagonalTower T W) :=
  limMap (CategoryTheory.Functor.whiskerLeft (CategoryTheory.Functor.diag J) (substLevel f V W hf))

private theorem substRing_proj (hf : CarriesLabels f V W) (s r : ℕ+) :
    substRing f V W hf ≫ listProjection T W s r =
      listProjection U V s r ≫ (substLevel f V W hf).app (op s, op r) := by
  let n := max s r
  let i : (op n, op n) ⟶ (op s, op r) :=
    ((homOfLE (le_max_left s r)).op, (homOfLE (le_max_right s r)).op)
  have h : substRing f V W hf ≫ listProjection T W n n =
      listProjection U V n n ≫ (substLevel f V W hf).app (op n, op n) := by
    rw [listProjection_diag, listProjection_diag]
    exact limMap_π (CategoryTheory.Functor.whiskerLeft (CategoryTheory.Functor.diag J)
      (substLevel f V W hf)) (op n)
  rw [← listProjection_map T W i, ← Category.assoc, h, Category.assoc,
    ← (substLevel f V W hf).naturality i, ← Category.assoc, listProjection_map U V i]

private theorem substRing_scalar (hf : CarriesLabels f V W) (a : Δ) (x : S) :
    (substRing f V W hf).app a (algebraMap S ((DV U V).obj a) x) =
      algebraMap S ((DV T W).obj a) x := by
  apply listProj_ext T W a
  intro n
  refine (CategoryTheory.congr_fun (NatTrans.congr_app (substRing_proj f V W hf n n) a)
    (algebraMap S ((DV U V).obj a) x)).trans ?_
  refine (congrArg (((substLevel f V W hf).app (op n, op n)).app a)
    (listProj_scalar U V a n n x)).trans ?_
  exact (chartScalar_change (a, op n, op n) (pairArrow f V W hf) x).trans
    (listProj_scalar T W a n n x).symm

/-- Paper: Complete (I.3.4.3.1), p. 97. The actual completed substitution
for a homomorphism of smooth affine algebras and compatible lists. -/
def affineSubstitution (hf : CarriesLabels f V W) : DV U V ⟶ DV T W where
  app a := (CommAlgCat.homEquivCommRingCat _ _).symm
    ⟨(substRing f V W hf).app a, RingHom.ext (substRing_scalar f V W hf a)⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.congr_fun ((substRing f V W hf).naturality g) x

theorem affineSubstitution_proj (hf : CarriesLabels f V W) (a : Δ) (s r : ℕ+)
    (x : (DV U V).obj a) :
    listProj T W a s r ((affineSubstitution f V W hf).app a x) =
      ((substLevel f V W hf).app (op s, op r)).app a (listProj U V a s r x) :=
  CategoryTheory.congr_fun (NatTrans.congr_app (substRing_proj f V W hf s r) a) x

/-- Enlargement is the substitution belonging to the identity ring map. -/
theorem affineSubstitution_enlarge {W' : generatingSets U.obj} (hVW : V ≤ W') :
    affineSubstitution (𝟙 U) V W' (fun _ hx => hVW hx) = enlargeMap U hVW := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext U W' a fun n => ?_)
  erw [affineSubstitution_proj, enlargeMap_proj]
  rfl

private def tripleBase (U T R : Sm) : Option Bool → Sm
  | none => U
  | some false => T
  | some true => R

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The substitution for a
composite is exactly the composite on the completed rings. -/
theorem affineSubstitution_comp {R : Sm} (g : T ⟶ R) (Z : generatingSets R.obj)
    (hf : CarriesLabels f V W) (hg : CarriesLabels g W Z) :
    affineSubstitution (f ≫ g) V Z (fun x hx => hg _ (hf x hx)) =
      affineSubstitution f V W hf ≫ affineSubstitution g W Z hg := by
  let L : Label (inducedFunctor (tripleBase U T R)) := ⟨none,V⟩
  let M : Label (inducedFunctor (tripleBase U T R)) := ⟨some false,W⟩
  let N : Label (inducedFunctor (tripleBase U T R)) := ⟨some true,Z⟩
  let u : L ⟶ M := ⟨InducedCategory.homMk f, hf⟩
  let v : M ⟶ N := ⟨InducedCategory.homMk g, hg⟩
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext R Z a fun n => ?_)
  change _ = listProj R Z a n n
    ((affineSubstitution g W Z hg).app a ((affineSubstitution f V W hf).app a x))
  erw [affineSubstitution_proj, affineSubstitution_proj, affineSubstitution_proj]
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    ((chartLevels _).map_comp u v) (a, op n, op n)) (listProj U V a n n x)

private theorem pair_labels (hf : CarriesLabels f V W) (a : Δ) (n : ℕ+) (j : Fin (a.len+1))
    (l : Fin V.val.card) :
    let t := (a, op n, op n)
    let L : Label (inducedFunctor (pairBase U T)) := ⟨false,V⟩
    let M : Label (inducedFunctor (pairBase U T)) := ⟨true,W⟩
    let i : listIndex M t ⟶ listIndex L t := ⟨⟨pairArrow f V W hf, le_rfl⟩, 𝟙 a⟩
    Index.Hom.labels i (finProdFinEquiv (j,l)) = finProdFinEquiv (j,labelMap f V W hf l) := by
  intro t L M i
  simp only [Index.Hom.labels, Equiv.symm_apply_apply]
  rfl

/-- Paper: Complete (I.3.4.3.1), pp. 97–98. The bottom map of the
specialization square is induced by the PD extension of the original
renaming in every block, including collisions of labels. -/
theorem affineSubstitution_special (hf : CarriesLabels f V W) (a : Δ) :
    ∃ r : stageRing U V a.len ⟶ stageRing T W a.len,
      (∀ j i, r (stageVariable U V j i) = stageVariable T W j (labelMap f V W hf i)) ∧
      ∀ x : (DV U V).obj a,
        listSpecialEquiv T W a (modOne _ ((affineSubstitution f V W hf).app a x)) =
          pdCompletionFunctor.map r (listSpecialEquiv U V a (modOne _ x)) := by
  let L : Label (inducedFunctor (pairBase U T)) := ⟨false,V⟩
  let M : Label (inducedFunctor (pairBase U T)) := ⟨true,W⟩
  let t (n : ℕ+) := (a, op n, op n)
  let i (n : ℕ+) : listIndex M (t n) ⟶ listIndex L (t n) :=
    ⟨⟨pairArrow f V W hf, le_rfl⟩, 𝟙 a⟩
  obtain ⟨p, hp, _⟩ := Index.ringMap_spec (i 1)
  obtain ⟨r, hr, _⟩ := specialize_natural (listPresentation L a) (listPresentation M a) p
  have hvar (j : Fin (a.len+1)) (l : Fin V.val.card) :
      r (stageVariable U V j l) = stageVariable T W j (labelMap f V W hf l) := by
    refine (hr (MvPolynomial.X (finProdFinEquiv (j,l)))).trans ?_
    have hh : p.toRingHom (MvPolynomial.X (finProdFinEquiv (j,l))) =
        MvPolynomial.X (finProdFinEquiv (j, labelMap f V W hf l)) :=
      (RingHom.congr_fun hp _).trans ((MvPolynomial.rename_X _ _).trans
        (congrArg MvPolynomial.X (pair_labels f V W hf a 1 j l)))
    erw [hh]
    rfl
  refine ⟨r, hvar, fun x => ?_⟩
  apply pdExt
  intro n
  obtain ⟨q, hq, he⟩ := Index.ringMap_spec (i n)
  obtain ⟨z, hz⟩ := chartRes_surjective L (t n) (listProj U V a n n x)
  have hx : chartRes M (t n) (ToricPresentation.fractionalMap q z) =
      listProj T W a n n ((affineSubstitution f V W hf).app a x) :=
    (congrArg (modRes (listIndex M (t n)) n) (he z).symm).trans
      ((congrArg (((substLevel f V W hf).app (op n, op n)).app a) hz).trans
        (affineSubstitution_proj f V W hf a n n x).symm)
  refine (listSpecial_residue T W a _ n _ hx).trans (Eq.trans ?_
    (pdMap_res r _ _ _ (listSpecial_residue U V a x n z hz)).symm)
  symm
  refine fractional_rename (listPresentation L a) (listPresentation M a) q _ hq r
    (fun k => ?_) z _
  obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
  erw [pair_labels f V W hf a n j l]
  exact hvar j l

/-- The induced classical pullback on PD nerves of affine presentations. -/
@[expose] def pdSubstitution (hf : CarriesLabels f V W) :
    PDnerve (poly V) U ⟶ PDnerve (poly W) T :=
  specialMap (affineSubstitution f V W hf) (redListIso U V) (redListIso T W)

theorem pdSubstitution_spec (hf : CarriesLabels f V W) (a : Δ) :
    ∃ r : stageRing U V a.len ⟶ stageRing T W a.len,
      (∀ j i, r (stageVariable U V j i) = stageVariable T W j (labelMap f V W hf i)) ∧
      ∀ x : pdCompletion (stageRing U V a.len),
        (pdSubstitution f V W hf).app a x = pdCompletionFunctor.map r x := by
  obtain ⟨r, hr, he⟩ := affineSubstitution_special f V W hf a
  exact ⟨r, hr, pdList_apply U (affineSubstitution f V W hf) a r he⟩

theorem pdSubstitution_enlarge {W' : generatingSets U.obj} (hVW : V ≤ W') :
    pdSubstitution (𝟙 U) V W' (fun _ hx => hVW hx) = pdEnlargeMap U hVW := by
  unfold pdSubstitution pdEnlargeMap
  erw [affineSubstitution_enlarge V hVW]

theorem pdSubstitution_id :
    pdSubstitution (𝟙 U) V V (fun _ hx => hx) = 𝟙 _ := by
  erw [pdSubstitution_enlarge V (le_refl V), pdEnlargeMap, enlargeMap_id, specialMap]
  have he : red (𝟙 (DV U V)) 1 = 𝟙 _ :=
    NatTrans.ext (funext fun a => (redFunctor 1).map_id ((DV U V).obj a))
  rw [he, Category.id_comp, Iso.inv_hom_id]

theorem pdSubstitution_comp {R : Sm} (g : T ⟶ R) (Z : generatingSets R.obj)
    (hf : CarriesLabels f V W) (hg : CarriesLabels g W Z) :
    pdSubstitution (f ≫ g) V Z (fun x hx => hg _ (hf x hx)) =
      pdSubstitution f V W hf ≫ pdSubstitution g W Z hg := by
  unfold pdSubstitution
  rw [affineSubstitution_comp f V W g Z hf hg]
  exact specialMap_comp _ _ _ _ _

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. On each pair of affine
charts, reduction commutes with pullback by their actual substitution. -/
def redStrat_affine (hf : CarriesLabels f V W) :
    bc (underlyingMap (affineSubstitution f V W hf)) ⋙ redList T W ≅
      redList U V ⋙ bc (pdSubstitution f V W hf) :=
  specializeStrat_natural (affineSubstitution f V W hf) (redListIso U V) (redListIso T W)

end Substitution

section Schemes
open Masullo.Complete.CrystallineSite.PairedSite
variable {X Y : Descent.smoothSchemes.FullSubcategory} (f : X ⟶ Y) (p : ChartPairs f)
local notation "U" => CategoryTheory.Functor.obj (pairTarget f ⋙ Descent.chartRings Y) p
local notation "T" => CategoryTheory.Functor.obj (pairSource f ⋙ Descent.chartRings X) p

/-- Every target list admits such a pair, for every morphism of smooth
schemes and every affine étale chart pair over that morphism. -/
theorem exists_labels_on_pair (V : generatingSets (U).obj) :
    ∃ W : generatingSets (T).obj, CarriesLabels ((pairRingMap f).app p) V W :=
  exists_targetStage ((pairRingMap f).app p) V

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Naturality on all
pairs of affine étale charts over the given morphism, in the direction
of pullback of functions. -/
def redStrat_pair (V : generatingSets (U).obj) (W : generatingSets (T).obj)
    (hf : CarriesLabels ((pairRingMap f).app p) V W) :
    let u := affineSubstitution ((pairRingMap f).app p) V W hf
    bc (underlyingMap u) ⋙ redList T W ≅
      redList U V ⋙ bc (specialMap u (redListIso U V) (redListIso T W)) :=
  redStrat_affine ((pairRingMap f).app p) V W hf

end Schemes

section Tensor
open MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal
variable {A B : Δ ⥤ CommRingCat.{0}}

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Tensor the two edges after
identifying pullbacks with tensor products of the endpoint modules. -/
@[expose] def stratTensor (X Y : Strat A) : Strat A where
  M := X.M ⊗ Y.M
  fin := by
    have := X.fin
    have := Y.fin
    exact inferInstanceAs (Module.Finite (A.obj ⦋0⦌) (X.M ⊗[A.obj ⦋0⦌] Y.M))
  proj := by
    have := X.proj
    have := Y.proj
    exact inferInstanceAs (Module.Projective (A.obj ⦋0⦌) (X.M ⊗[A.obj ⦋0⦌] Y.M))
  σ := X.σ.tensor Y.σ

private theorem tensorEdge (X Y : Strat A) :
    (stratTensor X Y).σ.ε.hom ≫ (pullTensor A X.M Y.M (0 : Fin 2)).hom =
      (pullTensor A X.M Y.M (1 : Fin 2)).hom ≫ (X.σ.ε.hom ⊗ₘ Y.σ.ε.hom) := by
  apply (Iso.eq_comp_inv (pullTensor A X.M Y.M (0 : Fin 2))).mp
  exact (Category.assoc _ _ _).symm

private theorem tensor_horizontal {D E : Type*} [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] (P Q : D ⥤ E) [P.Monoidal] [Q.Monoidal]
    {X Y X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (x' : P.obj X' ⟶ Q.obj X') (y' : P.obj Y' ⟶ Q.obj Y')
    (hx : P.map f ≫ x' = x ≫ Q.map f) (hy : P.map g ≫ y' = y ≫ Q.map g) :
    P.map (f ⊗ₘ g) ≫ δ P _ _ ≫ (x' ⊗ₘ y') ≫ CategoryTheory.Functor.LaxMonoidal.μ Q _ _ =
    (δ P _ _ ≫ (x ⊗ₘ y) ≫ CategoryTheory.Functor.LaxMonoidal.μ Q _ _) ≫ Q.map (f ⊗ₘ g) := by
  simp only [Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, hx, hy,
    ← tensorHom_comp_tensorHom_assoc, CategoryTheory.Functor.LaxMonoidal.μ_natural]

/-- Tensor of horizontal maps on the two factors. -/
@[expose] def stratTensorMap {X Y X' Y' : Strat A} (f : X ⟶ X') (g : Y ⟶ Y') :
    stratTensor X Y ⟶ stratTensor X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm := by
    exact tensor_horizontal
      (extendScalars (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom)
      (extendScalars (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom)
      f.hom g.hom X.σ.ε.hom Y.σ.ε.hom X'.σ.ε.hom Y'.σ.ε.hom f.comm g.comm

private theorem tensor_gen {R T : Type} [CommRing R] [CommRing T] (p : R →+* T)
    {M N : ModuleCat.{0} R} (x : M) (y : N) :
    δ (extendScalars p) M N (gen p (M := M ⊗ N) (x ⊗ₜ[R] y)) =
      gen p x ⊗ₜ[T] gen p y := rfl

variable (u : A ⟶ B)

private theorem swap_tensor (i : Fin 2) (M N : ModuleCat.{0} (A.obj ⦋0⦌)) :
    let F := extendScalars (u.app ⦋0⦌).hom
    let G := extendScalars (u.app ⦋1⦌).hom
    (pullSwap u (M' := M ⊗ N) i).hom ≫ pullMap (B := B) i (δ F M N) ≫
        (pullTensor B (F.obj M) (F.obj N) i).hom =
      G.map (pullTensor A M N i).hom ≫ δ G (pull A i M) (pull A i N) ≫
        ((pullSwap u (M' := M) i).hom ⊗ₘ (pullSwap u (M' := N) i).hom) := by
  intro F G
  let p := (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
  apply ((extendRestrictScalarsAdj (u.app ⦋1⦌).hom).homEquiv _ _).injective
  apply ((extendRestrictScalarsAdj p).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  have l := Step.swap_gen u i (M := M ⊗ N) (x ⊗ₜ[A.obj ⦋0⦌] y)
  have r := Step.map_gen (u.app ⦋1⦌).hom (pullTensor A M N i).hom
    (gen p (M := M ⊗ N) (x ⊗ₜ[A.obj ⦋0⦌] y))
  let q := (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
  let s := (u.app ⦋0⦌).hom
  have hl := (congrArg (pullMap (B := B) i (δ F M N)) l).trans
    ((Step.map_gen q (δ F M N) _).trans (congrArg (gen q (M := F.obj M ⊗ F.obj N))
      (tensor_gen s x y)))
  have hr := r.trans (congrArg (gen (u.app ⦋1⦌).hom (M := pull A i M ⊗ pull A i N))
    (tensor_gen p x y))
  refine (congrArg (pullTensor B (F.obj M) (F.obj N) i).hom hl).trans ?_
  refine (tensor_gen q (gen s x) (gen s y)).trans ?_
  let k := (pullSwap u (M' := M) i).hom ⊗ₘ (pullSwap u (M' := N) i).hom
  have w := (congrArg (δ G (pull A i M) (pull A i N)) hr).trans
    (tensor_gen (u.app ⦋1⦌).hom (gen p x) (gen p y))
  refine Eq.trans ?_ (congrArg k w).symm
  dsimp only [k]
  erw [ModuleCat.MonoidalCategory.tensorHom_tmul, Step.swap_gen, Step.swap_gen]
  rfl

private theorem swap_edge (X : Strat A) :
    (pullSwap u (M' := X.M) (1 : Fin 2)).hom ≫ ((bc u).obj X).σ.ε.hom =
      (extendScalars (u.app ⦋1⦌).hom).map X.σ.ε.hom ≫ (pullSwap u (M' := X.M) (0 : Fin 2)).hom :=
  (pullSwap u (M' := X.M) (1 : Fin 2)).hom_inv_id_assoc _

private theorem tensor_diagram {D E : Type*} [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] (G : D ⥤ E) [G.OplaxMonoidal]
    {L M N L' M' N' : D} {P Q X Y X' Y' : E}
    (a : L ⟶ M ⊗ N) (b : L' ⟶ M' ⊗ N')
    (t : L ⟶ L') (m : M ⟶ M') (n : N ⟶ N')
    (s : G.obj L ⟶ P) (r : G.obj L' ⟶ Q)
    (c : P ⟶ X ⊗ Y) (d : Q ⟶ X' ⊗ Y')
    (x : G.obj M ⟶ X) (y : G.obj N ⟶ Y) (x' : G.obj M' ⟶ X') (y' : G.obj N' ⟶ Y')
    (v : X ⟶ X') (w : Y ⟶ Y')
    (h : t ≫ b = a ≫ (m ⊗ₘ n))
    (hs : s ≫ c = G.map a ≫ δ G M N ≫ (x ⊗ₘ y))
    (hr : r ≫ d = G.map b ≫ δ G M' N' ≫ (x' ⊗ₘ y'))
    (hx : x ≫ v = G.map m ≫ x') (hy : y ≫ w = G.map n ≫ y') :
    s ≫ c ≫ (v ⊗ₘ w) = G.map t ≫ r ≫ d := by
  rw [← Category.assoc, hs, hr, ← Category.assoc (G.map t), ← G.map_comp, h, G.map_comp]
  simp only [Category.assoc, tensorHom_comp_tensorHom, hx, hy,
    ← δ_natural_assoc]

private theorem tensor_cancel {D : Type*} [Category* D] {K L P Q X Y Z W : D}
    (s : K ≅ L) (a : L ⟶ P) (b : P ⟶ Q) (d : Q ≅ W) (c : P ⟶ Z) (w : Z ⟶ W)
    (m : L ⟶ X) (e : X ⟶ Q) (f : K ⟶ Y) (g : Y ⟶ X)
    (h₁ : b ≫ d.hom = c ≫ w) (h₂ : s.hom ≫ m = f ≫ g)
    (h : s.hom ≫ (a ≫ c) ≫ w = f ≫ g ≫ e ≫ d.hom) :
    a ≫ b = m ≫ e := by
  apply (cancel_epi s.hom).mp
  apply (cancel_mono d.hom).mp
  simp only [Category.assoc] at h ⊢
  rw [h₁, h, ← Category.assoc f, ← h₂, Category.assoc]

private theorem tensor_comm (X Y : Strat A) :
    let d := δ (extendScalars (u.app ⦋0⦌).hom) X.M Y.M
    pullMap (B := B) (1 : Fin 2) d ≫ (stratTensor ((bc u).obj X) ((bc u).obj Y)).σ.ε.hom =
      ((bc u).obj (stratTensor X Y)).σ.ε.hom ≫ pullMap (B := B) (0 : Fin 2) d := by
  intro d
  let P := (bc u).obj X
  let Q := (bc u).obj Y
  let Z := stratTensor X Y
  let G := extendScalars (u.app ⦋1⦌).hom
  refine tensor_cancel _ _ _ _ _ _ _ _ _ _ (tensorEdge P Q) (swap_edge u Z) ?_
  exact tensor_diagram G (pullTensor A X.M Y.M 1).hom (pullTensor A X.M Y.M 0).hom
    Z.σ.ε.hom X.σ.ε.hom Y.σ.ε.hom _ _ _ _ _ _ _ _ P.σ.ε.hom Q.σ.ε.hom (tensorEdge X Y)
    (swap_tensor u 1 X.M Y.M) (swap_tensor u 0 X.M Y.M) (swap_edge u X) (swap_edge u Y)

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The canonical tensor
comparison on scalar extensions is an isomorphism of stratifications. -/
@[expose] def stratBaseChangeTensor (X Y : Strat A) :
    (bc u).obj (stratTensor X Y) ≅ stratTensor ((bc u).obj X) ((bc u).obj Y) :=
  Strat.isoMk (CategoryTheory.Functor.Monoidal.μIso
    (extendScalars (u.app ⦋0⦌).hom) X.M Y.M).symm (by exact tensor_comm u X Y)

/-- The comparison is natural in both horizontal maps. -/
theorem stratBaseChangeTensor_natural {X Y X' Y' : Strat A} (f : X ⟶ X') (g : Y ⟶ Y') :
    (bc u).map (stratTensorMap f g) ≫ (stratBaseChangeTensor u X' Y').hom =
      (stratBaseChangeTensor u X Y).hom ≫ stratTensorMap ((bc u).map f) ((bc u).map g) :=
  Strat.Hom.ext (δ_natural (extendScalars (u.app ⦋0⦌).hom) f.hom g.hom).symm

/-- In particular, the comparison at q = 1 sends a generator over a pure
tensor to the tensor of the two reduced generators. -/
theorem redStrat_tensor {D : Δ ⥤ CommAlgCat.{0} S} (X Y : Strat (forgetAlg D))
    (x : X.M) (y : Y.M) :
    (stratBaseChangeTensor (redProjection D) X Y).hom.hom
      (gen (modOne (D.obj ⦋0⦌)) (M := (stratTensor X Y).M) (x ⊗ₜ[(forgetAlg D).obj ⦋0⦌] y)) =
    (gen (modOne (D.obj ⦋0⦌)) x ⊗ₜ[reduction.obj (D.obj ⦋0⦌)] gen (modOne (D.obj ⦋0⦌)) y) :=
  tensor_gen _ x y

end Tensor

section Coefficient
variable {A B : Δ ⥤ CommRingCat.{0}}
local notation "p₀" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
local notation "p₁" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)

/-- A scalar coefficient on the double diagonal, linear at the first position. -/
structure EdgeCoefficient (A : Δ ⥤ CommRingCat.{0}) where
  read : A.obj ⦋1⦌ →+ A.obj ⦋0⦌
  anchor (r : A.obj ⦋0⦌) (x : A.obj ⦋1⦌) : read (A.map p₀ r * x) = r * read x

section
variable {R T : Type} [CommRing R] [CommRing T] (p : R →+* T)
    (c : T →+ R) (M : ModuleCat.{0} R)

private theorem scalar_coeff (h : ∀ r x, c (p r * x) = r * c x) :
    ∃ l : (extendScalars p).obj M →+ M, ∀ t : T, ∀ x : M, l (t • gen p x) = c t • x := by
  let := p.toAlgebra
  let d : T →ₗ[R] R := { c with map_smul' := fun r t => h r t }
  let f := (TensorProduct.lid R M).toLinearMap.comp (d.rTensor M)
  refine ⟨f.toAddMonoidHom, fun t x => ?_⟩
  have w : t • gen p x = (t ⊗ₜ[R] x : TensorProduct R T M) := by
    rw [gen, extendRestrictScalarsAdj_unit_app_apply]
    exact (TensorProduct.smul_tmul' t (1 : T) x).trans (by rw [smul_eq_mul, mul_one])
  rw [w]
  rfl

private theorem on_pure {V : Type} [AddCommGroup V] (f g : (extendScalars p).obj M →+ V)
    (h : ∀ t : T, ∀ x : M, f (t • gen p x) = g (t • gen p x))
    (z : (extendScalars p).obj M) : f z = g z := by
  let := p.toAlgebra
  change TensorProduct R T M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
  | tmul t x =>
    have w : t • gen p x = (t ⊗ₜ[R] x : TensorProduct R T M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' t (1 : T) x).trans (by rw [smul_eq_mul, mul_one])
    exact w ▸ h t x
end

/-- The corresponding coefficient with values in the module at position zero. -/
def EdgeCoefficient.withModule (c : EdgeCoefficient A) (M : ModuleCat.{0} (A.obj ⦋0⦌)) :
    pull A (0 : Fin 2) M →+ M :=
  (scalar_coeff (A.map p₀).hom c.read M c.anchor).choose

theorem EdgeCoefficient.withModule_pure (c : EdgeCoefficient A) {M : ModuleCat.{0} (A.obj ⦋0⦌)}
    (t : A.obj ⦋1⦌) (x : M) :
    c.withModule M (t • gen (A.map p₀).hom x) = c.read t • x :=
  (scalar_coeff (A.map p₀).hom c.read M c.anchor).choose_spec t x

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Read the coefficient of
ε₀₁(1 ⊗ v), with transport from position one to position zero. -/
def edgeOperator (c : EdgeCoefficient A) (X : Strat A) : X.M →+ X.M :=
  (c.withModule X.M).comp (X.σ.ε.hom.hom.toAddMonoidHom.comp
    ((extendRestrictScalarsAdj (A.map p₁).hom).unit.app X.M).hom.toAddMonoidHom)

theorem edgeOperator_apply (c : EdgeCoefficient A) (X : Strat A) (x : X.M) :
    edgeOperator c X x = c.withModule X.M (X.σ.ε.hom (gen (A.map p₁).hom x)) := by rfl

private theorem coefficient_change (u : A ⟶ B) (c : EdgeCoefficient A) (d : EdgeCoefficient B)
    (hc : ∀ x, d.read (u.app ⦋1⦌ x) = u.app ⦋0⦌ (c.read x))
    (M : ModuleCat.{0} (A.obj ⦋0⦌)) (z : pull A (0 : Fin 2) M) :
    d.withModule ((extendScalars (u.app ⦋0⦌).hom).obj M)
      (Step.send _ (pullSwap u (M' := M) (0 : Fin 2)) z) =
    gen (u.app ⦋0⦌).hom (c.withModule M z) := by
  let N := (extendScalars (u.app ⦋0⦌).hom).obj M
  let a := pullSwap u (M' := M) (0 : Fin 2)
  let l := (d.withModule N).comp (a.hom.hom.toAddMonoidHom.comp
    ((extendRestrictScalarsAdj (u.app ⦋1⦌).hom).unit.app (pull A (0 : Fin 2) M)).hom.toAddMonoidHom)
  let r := ((extendRestrictScalarsAdj (u.app ⦋0⦌).hom).unit.app M).hom.toAddMonoidHom.comp
    (c.withModule M)
  refine on_pure (A.map p₀).hom M l r ?_ z
  intro t x
  change d.withModule N (a.hom (gen (u.app ⦋1⦌).hom (t • gen (A.map p₀).hom x))) =
    gen (u.app ⦋0⦌).hom (c.withModule M (t • gen (A.map p₀).hom x))
  erw [Step.gen_smul, map_smul, Step.swap_gen, EdgeCoefficient.withModule_pure,
    EdgeCoefficient.withModule_pure, Step.gen_smul, hc]

/-- The image of a vertex element in the base-changed stratification. -/
@[expose] def stratGen (u : A ⟶ B) (X : Strat A) (x : X.M) : ((bc u).obj X).M :=
  gen (u.app ⦋0⦌).hom (M := X.M) x

private theorem edge_eval (u : A ⟶ B) (d : EdgeCoefficient B) (X : Strat A) (x : X.M) :
    edgeOperator d ((bc u).obj X) (stratGen u X x) =
      d.withModule ((extendScalars (u.app ⦋0⦌).hom).obj X.M)
        (scalarEdge u X.σ.ε.hom (gen (B.map p₁).hom (gen (u.app ⦋0⦌).hom x))) := by
  rw [edgeOperator_apply]
  dsimp only [stratGen, bc, bcObj]
  have e : (bcEdge u X).hom = scalarEdge u X.σ.ε.hom := rfl
  rw [e]
  rfl

/-- Reduction of coefficients commutes with evaluation of a stratification. -/
theorem edgeOperator_change (u : A ⟶ B) (c : EdgeCoefficient A) (d : EdgeCoefficient B)
    (hc : ∀ x, d.read (u.app ⦋1⦌ x) = u.app ⦋0⦌ (c.read x))
    (X : Strat A) (x : X.M) :
    edgeOperator d ((bc u).obj X) (stratGen u X x) =
      stratGen u X (edgeOperator c X x) := by
  rw [edge_eval, edgeOperator_apply]
  unfold stratGen
  have h := edge_send u X.σ.ε.hom (gen (A.map p₁).hom x)
  simp only [Step.send, Step.swap_gen] at h
  have r := coefficient_change u c d hc X.M (X.σ.ε.hom (gen (A.map p₁).hom x))
  simp only [Step.send] at r
  rw [h]
  exact r

private theorem descend_edge (q : A ⟶ B) (c : EdgeCoefficient A) (t : A.obj ⦋0⦌)
    (h₀ : Step.Quot (q.app ⦋0⦌).hom t)
    (h₁ : Step.Quot (q.app ⦋1⦌).hom (A.map p₀ t)) :
    ∃ d : EdgeCoefficient B, ∀ x, d.read (q.app ⦋1⦌ x) = q.app ⦋0⦌ (c.read x) := by
  let p := (q.app ⦋1⦌).hom.toAddMonoidHom
  let r := (q.app ⦋0⦌).hom.toAddMonoidHom.comp c.read
  have hp : Function.Surjective p := h₁.onto
  have hk : p.ker ≤ r.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (h₁.ker x).mp hx
    change (q.app ⦋0⦌).hom (c.read (A.map p₀ t * y)) = 0
    rw [c.anchor, map_mul, h₀.zero, zero_mul]
  let a := (⟨r, hk⟩ : {g : _ →+ _ // p.ker ≤ g.ker})
  let d := p.liftOfSurjective hp a
  have hd (x) : d (q.app ⦋1⦌ x) = q.app ⦋0⦌ (c.read x) :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) a x
  refine ⟨⟨d, ?_⟩, hd⟩
  intro b z
  obtain ⟨v,rfl⟩ := h₀.onto b
  obtain ⟨x,rfl⟩ := hp z
  have he : B.map p₀ (q.app ⦋0⦌ v) = q.app ⦋1⦌ (A.map p₀ v) :=
    CategoryTheory.congr_fun (q.naturality p₀).symm v
  change d (B.map p₀ (q.app ⦋0⦌ v) * q.app ⦋1⦌ x) = q.app ⦋0⦌ v * d (q.app ⦋1⦌ x)
  erw [he, ← map_mul (q.app ⦋1⦌).hom, hd, c.anchor, map_mul (q.app ⦋0⦌).hom, hd]

end Coefficient

section FirstCoefficient
open Masullo.ADII.Site.Frame PowerSeries
variable (F : Frame)
local notation "p₀" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
local notation "p₁" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
local notation "fold₀" => SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1)

private theorem modOne_quot (A : CommAlgCat.{0} S) : Step.Quot (modOne A) (algebraMap S A h) := by
  let e := RingEquiv.refl (A ⧸ Ideal.span {algebraMap S A h})
  refine ⟨modOne_surjective A, fun x => ?_⟩
  rw [← map_eq_zero_iff (modOneEquiv A e) (modOneEquiv A e).injective, modOneEquiv_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem post_quot {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
    {p : R →+* T} {r : R} (hp : Step.Quot p r) (e : T ≃+* D) :
    Step.Quot (e.toRingHom.comp p) r :=
  ⟨e.surjective.comp hp.onto, fun x => (map_eq_zero_iff e e.injective).trans (hp.ker x)⟩

theorem frameProjection_quot (a : Δ) :
    Step.Quot ((frameProjection F).app a).hom (F.completedDiagonalParameter a) := by
  have hh : algebraMap S ((DXalg F).obj a) h = F.completedDiagonalParameter a :=
    (DXalg_scalar F a h).trans (F.completedDiagonalParameter_def a).symm
  rw [← hh]
  exact post_quot (modOne_quot ((DXalg F).obj a)) (PDFrame.frameEquiv F a)

private theorem fold_endpoint (j : Fin 2) (x : F.completedDiagonal.obj ⦋0⦌) :
    F.completedDiagonal.map fold₀
      (F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) x) = x := by
  let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  have hv : v ≫ fold₀ = 𝟙 _ := Subsingleton.elim _ _
  exact CategoryTheory.congr_fun ((F.completedDiagonal.map_comp v fold₀).symm.trans
    ((congrArg F.completedDiagonal.map hv).trans (F.completedDiagonal.map_id _))) x

private theorem first_linear (i : Fin F.dim) (r : F.completedDiagonal.obj ⦋0⦌)
    (x : F.completedDiagonal.obj ⦋1⦌) :
    lastD 0 i (F.completedDiagonal.map p₀ r * x) =
      F.completedDiagonal.map p₀ r * lastD 0 i x := by
  obtain ⟨f,rfl⟩ := F.vertexIso.symm.surjective r
  rw [← powerEndpoint_vertex, powerEndpoint_zero]
  exact lastD_anchor_mul 0 i f x

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Differentiate in the last
position and then set the two positions equal. -/
@[expose] def jacksonCoefficient (i : Fin F.dim) : EdgeCoefficient F.completedDiagonal where
  read := (F.completedDiagonal.map fold₀).hom.toAddMonoidHom.comp (lastD 0 i)
  anchor r x := by
    change (F.completedDiagonal.map fold₀).hom (lastD 0 i (F.completedDiagonal.map p₀ r * x)) =
      r * (F.completedDiagonal.map fold₀).hom (lastD 0 i x)
    rw [first_linear, map_mul, fold_endpoint]

theorem jacksonCoefficient_taylor (i : Fin F.dim) (x : F.completedDiagonal.obj ⦋1⦌) :
    (jacksonCoefficient F i).read x =
      F.vertexIso.symm (F.taylorCoeff 1 x (lastSucc i 0)) := by
  rw [vertexIso_symm_apply]
  exact (RingHom.congr_fun (reindexBlocks_simplex (F := F) fold₀) (lastD 0 i x)).symm.trans
    ((taylorCoeff_zero (F := F) (n := 1) (lastD 0 i x)).trans
      (congrArg (F.powerAnchor ⦋0⦌) (taylorCoeff_lastD (a := 0) i x 0)))

private theorem descend_read (i : Fin F.dim) :
    ∃ d : EdgeCoefficient (PDnerve F.R F.R), ∀ x,
      d.read ((frameProjection F).app ⦋1⦌ x) =
        (frameProjection F).app ⦋0⦌ ((jacksonCoefficient F i).read x) := by
  refine descend_edge (frameProjection F) (jacksonCoefficient F i) _ (frameProjection_quot F ⦋0⦌) ?_
  have h0 : F.completedDiagonal.map p₀ (F.completedDiagonalParameter ⦋0⦌) =
      F.completedDiagonalParameter ⦋1⦌ := by
    rw [← F.powerAnchor_X, ← vertexIso_symm_apply, ← powerEndpoint_vertex, powerEndpoint_X]
  rw [h0]
  exact frameProjection_quot F ⦋1⦌

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–94. First coefficient on
the completed PD envelope of the identity immersion. -/
def pdCoefficient (i : Fin F.dim) : EdgeCoefficient (PDnerve F.R F.R) :=
  (descend_read F i).choose

theorem pdCoefficient_apply (i : Fin F.dim) (x : F.completedDiagonal.obj ⦋1⦌) :
    (pdCoefficient F i).read ((frameProjection F).app ⦋1⦌ x) =
      (frameProjection F).app ⦋0⦌ ((jacksonCoefficient F i).read x) :=
  (descend_read F i).choose_spec x

/-- The classical coefficient has the sign of the second coordinate
minus the first, for the actual PD generators in the two blocks. -/
theorem pdCoefficient_point (i k : Fin F.dim) (j : Fin 2) :
    (pdCoefficient F i).read
        (toPDCompletion _ (vertex F.R j (F.coord (MvPolynomial.X k)))) =
      if j = 1 ∧ k = i then 1 else 0 := by
  have h : (frameProjection F).app ⦋1⦌ (F.powerEndpoint ⦋1⦌ j (F.x k)) =
      toPDCompletion _ (vertex F.R j (F.coord (MvPolynomial.X k))) := by
    rw [x_def, powerEndpoint_C]
    exact PDFrame.frameEquiv_vertex F ⦋1⦌ j _
  erw [← h, pdCoefficient_apply]
  change ((frameProjection F).app ⦋0⦌).hom
    ((F.completedDiagonal.map fold₀).hom (lastD 0 i (F.powerEndpoint ⦋1⦌ j (F.x k)))) = _
  rw [lastD_point 0 i, show Fin.last 1 = (1 : Fin 2) from rfl]
  split <;> simp only [map_one, map_zero]

private theorem descend_product {A B : Δ ⥤ CommRingCat.{0}} (q : A ⟶ B)
    (d : EdgeCoefficient B) (δ : A.obj ⦋1⦌ →+ A.obj ⦋1⦌) (t z : A.obj ⦋1⦌)
    (hq : Step.Quot (q.app ⦋1⦌).hom t)
    (hd : ∀ x, d.read (q.app ⦋1⦌ x) = q.app ⦋0⦌ (A.map fold₀ (δ x)))
    (hδ : ∀ x y, δ (x * y) = δ x * y + (x + t * z * δ x) * δ y)
    (v w : B.obj ⦋1⦌) :
    d.read (v * w) = d.read v * B.map fold₀ w + B.map fold₀ v * d.read w := by
  let a := (q.app ⦋1⦌).hom
  let b := (B.map fold₀).hom
  have he (x) : d.read (a x) = b (a (δ x)) :=
    (hd x).trans (CategoryTheory.congr_fun (q.naturality fold₀) (δ x))
  obtain ⟨x,rfl⟩ := hq.onto v
  obtain ⟨y,rfl⟩ := hq.onto w
  change d.read (a x * a y) = d.read (a x) * b (a y) + b (a x) * d.read (a y)
  have hz : a t = 0 := hq.zero
  rw [← map_mul, he, he, he, hδ]
  simp only [map_add, map_mul, hz, zero_mul, add_zero]

/-- The scalar coefficient on the PD diagonal is an ordinary derivation
over the diagonal map. The extra Jackson product term vanishes modulo h. -/
theorem pdCoefficient_mul (i : Fin F.dim) (x y : (PDnerve F.R F.R).obj ⦋1⦌) :
    (pdCoefficient F i).read (x * y) =
      (pdCoefficient F i).read x * (PDnerve F.R F.R).map fold₀ y +
      (PDnerve F.R F.R).map fold₀ x * (pdCoefficient F i).read y := by
  refine descend_product (frameProjection F) (pdCoefficient F i) (lastD 0 i) _
    (F.pLast 0 (F.x i)) (frameProjection_quot F ⦋1⦌) (pdCoefficient_apply F i) ?_ x y
  intro a b
  rw [lastD_leibniz 0 i, lastShift_apply]

/-- On every vertex generator, taking a first coefficient commutes with reduction. -/
theorem redFrame_operator (i : Fin F.dim) (X : Strat F.completedDiagonal) (x : X.M) :
    edgeOperator (pdCoefficient F i) ((bc (frameProjection F)).obj X)
        (stratGen (frameProjection F) X x) =
      stratGen (frameProjection F) X (edgeOperator (jacksonCoefficient F i) X x) := by
  exact edgeOperator_change (frameProjection F) (jacksonCoefficient F i) (pdCoefficient F i)
    (pdCoefficient_apply F i) X x

end FirstCoefficient

section QuotientIdentification
variable {R T R' T' : Type} [CommRing R] [CommRing T] [CommRing R'] [CommRing T']
    {p : R →+* T} {p' : R' →+* T'} {t : R} {t' : R'}
    {P : ModuleCat.{0} R} {Q : ModuleCat.{0} R'}

private theorem identifyQuotients (hp : Step.Quot p t) (hq : Step.Quot p' t')
    (hP : Step.FP P) (hQ : Step.FP Q) (e : P ≃+ Q)
    (he : ∀ x, e (t • x) = t' • e x) :
    ∃ b : (extendScalars p).obj P ≃+ (extendScalars p').obj Q,
      ∀ x : P, b (gen p x) = gen p' (e x) := by
  let l : P →+ (extendScalars p).obj P :=
    ((extendRestrictScalarsAdj p).unit.app P).hom.toAddMonoidHom
  let r : P →+ (extendScalars p').obj Q :=
    ((extendRestrictScalarsAdj p').unit.app Q).hom.toAddMonoidHom.comp e.toAddMonoidHom
  have hl : Function.Surjective l := Step.gen_onto hp.onto P
  have hk : l.ker ≤ r.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := gen_kernel hp hP x hx
    change gen p' (e (t • y)) = 0
    rw [he, Step.gen_smul, hq.zero, zero_smul]
  let a := (⟨r,hk⟩ : {g : _ →+ _ // l.ker ≤ g.ker})
  let b := l.liftOfSurjective hl a
  have hb (x : P) : b (gen p x) = gen p' (e x) :=
    l.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hl) a x
  have hi : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    intro x hx
    obtain ⟨v,rfl⟩ := Step.gen_onto hp.onto P x
    rw [hb] at hx
    obtain ⟨y,hy⟩ := gen_kernel hq hQ _ hx
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [← e.injective ((he w).trans hy), Step.gen_smul, hp.zero, zero_smul]
  have hs : Function.Surjective b := by
    intro y
    obtain ⟨v,rfl⟩ := Step.gen_onto hq.onto Q y
    obtain ⟨x,rfl⟩ := e.surjective v
    exact ⟨gen p x, hb x⟩
  exact ⟨AddEquiv.ofBijective b ⟨hi,hs⟩, hb⟩

end QuotientIdentification

section FramedComparison
open Masullo.ADII.Site.Frame PowerSeries
variable {F : Frame} {M N : F.Connection} {X Y : Strat F.completedDiagonal}
/-- Paper: Complete (I.3.4.2.4), p. 94. The two pieces of the completed
Taylor identification used by specialization. Only the vertex and the
coefficients of degree one are needed. -/
structure FramedTaylorData (M : F.Connection) (X : Strat F.completedDiagonal) where
  vertex : M.M ≃+ X.M
  scalar (a : PowerSeries F.R.obj) (x : M.M) :
    vertex (a • x) = F.vertexIso.symm a • vertex x
  first (i : Fin F.dim) (x : M.M) :
    vertex (M.D i x) = edgeOperator (jacksonCoefficient F i) X (vertex x)

/-- The scalar at the vertex of the completed classical nerve. -/
@[expose] def pdVertex (F : Frame) (r : F.R.obj) : (PDnerve F.R F.R rfl).obj ⦋0⦌ :=
  toPDCompletion _ (ClassicalCech.vertex F.R (0 : Fin 1) r)

namespace FramedTaylorData

variable (d : FramedTaylorData M X)

private theorem quotient :
    ∃ b : (ordinaryObj M).M ≃+ ((redFrame F).obj X).M,
      ∀ x : M.M, b (gen (constantCoeff (R := ↑F.R.obj)) x) =
        gen ((frameProjection F).app ⦋0⦌).hom (M := X.M) (d.vertex x) := by
  refine identifyQuotients (cc_quot F) (frameProjection_quot F ⦋0⦌)
    (P := M.M) (Q := X.M) ⟨M.finite, M.projective⟩ ⟨X.fin, X.proj⟩ d.vertex ?_
  intro x
  rw [d.scalar, vertexIso_symm_apply, powerAnchor_X]

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–94. The identification of
the ordinary connection with the vertex of the classical PD stratification. -/
def special : (ordinaryObj M).M ≃+ ((redFrame F).obj X).M :=
  d.quotient.choose

theorem special_gen (x : M.M) :
    d.special (gen (constantCoeff (R := ↑F.R.obj)) x) =
      gen ((frameProjection F).app ⦋0⦌).hom (M := X.M) (d.vertex x) :=
  d.quotient.choose_spec x

theorem special_smul (r : F.R.obj) (x : (ordinaryObj M).M) :
    d.special (r • x) = pdVertex F r • d.special x := by
  obtain ⟨y,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M x
  have h : ((frameProjection F).app ⦋0⦌).hom (F.vertexIso.symm (PowerSeries.C r)) =
      pdVertex F r := by
    rw [vertexIso_symm_apply, powerAnchor_C]
    exact PDFrame.frameEquiv_vertex F ⦋0⦌ 0 r
  have hr : r • gen (constantCoeff (R := ↑F.R.obj)) y =
      gen (constantCoeff (R := ↑F.R.obj)) (PowerSeries.C r • y) := by rw [Step.gen_smul, constantCoeff_C]
  erw [hr, d.special_gen, d.scalar, Step.gen_smul, h, d.special_gen]
  rfl

/-- The ordinary operators are the actual coefficients of the reduced edge. -/
theorem special_nabla (i : Fin F.dim) (x : (ordinaryObj M).M) :
    d.special ((ordinaryObj M).nabla i x) =
      edgeOperator (pdCoefficient F i) ((redFrame F).obj X) (d.special x) := by
  obtain ⟨y,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M x
  erw [ordinaryObj_nabla, d.special_gen, d.first, d.special_gen, redFrame_operator]
  rfl

theorem special_natural (e : FramedTaylorData N Y) (f : M ⟶ N) (g : X ⟶ Y)
    (h : ∀ x : M.M, e.vertex (f.linear x) = g.hom (d.vertex x)) (x : (ordinaryObj M).M) :
    e.special (((ordinaryFunctor F).map f).linear x) =
      ((redFrame F).map g).hom (d.special x) := by
  obtain ⟨y,rfl⟩ := Step.gen_onto (cc_quot F).onto M.M x
  erw [Step.map_gen (constantCoeff (R := ↑F.R.obj)) f.linear, e.special_gen, h, d.special_gen,
    Step.map_gen ((frameProjection F).app ⦋0⦌).hom g.hom]

end FramedTaylorData
end FramedComparison

end Masullo.Complete.Crystals
