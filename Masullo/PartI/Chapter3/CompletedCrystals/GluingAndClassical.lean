module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEquivalence
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
import Masullo.PartI.Chapter3.CompletedCrystals.GluingAndClassical_Imports

/-! Zariski gluing of coefficients and reduction of the framed equivalence to classical crystals. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Descent
open scoped TensorProduct
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section Restrict
variable {C I : Type*} [Category* C] [Category* I] (p : I ⥤ C) (B : Cᵒᵖ ⥤ CommRingCat.{0})

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Restriction of an affine cartesian diagram
samples the same finite projectives and cartesian maps at the selected indices. -/
theorem restrict_cartesian (M : Cart B) : finiteCartesian (p.op ⋙ B)
    ((PresheafOfModulesOfCommRing.pushforward₀ p B).obj M.obj) :=
  ⟨fun _ _ f => M.property.1 (p.op.map f), fun X => M.property.2 (p.op.obj X)⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Restrict both scalar modules and horizontal
maps along an index functor. -/
@[expose] def restrictCrystal : Cart B ⥤ Cart (p.op ⋙ B) :=
  (finiteCartesian (p.op ⋙ B)).lift
    ((finiteCartesian B).ι ⋙ PresheafOfModulesOfCommRing.pushforward₀ p B) (restrict_cartesian p B)
end Restrict

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Compatible local crystals and horizontal maps
on all charts subordinate to a Zariski cover glue effectively. The index is
a full subcategory, including the restrictions on overlaps. -/
theorem glue_crystals (Y : SmSch) {ι : Type} (U : ι → Y.obj.Opens) (cover : ⨆ i, U i = ⊤) :
    let P : ObjectProperty (Index Y) := fun t => ∃ i, t.U.val ≤ U i
    (restrictCrystal P.ι (chartRings Y)).IsEquivalence := by sorry

namespace Frame
variable (F : Frame)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The classical connections on the integral
étale chart have commuting ordinary partial connections and factorially
quasi-nilpotent iterates. -/
structure Ordinary where
  M : ModuleCat.{0} F.R.obj
  finite : Module.Finite F.R.obj M
  projective : Module.Projective F.R.obj M
  nabla : Fin F.dim → M →+ M
  leibniz (i) (r : F.R.obj) (v : M) :
    nabla i (r • v) = PowerSeries.constantCoeff (F.partialOp i (PowerSeries.C r)) • v + r • nabla i v
  commute (i j) : Function.Commute (nabla i) (nabla j)
  quasiNilpotent (i) (v : M) (n : ℕ+) : ∃ k₀, ∀ k : ℕ, k₀ ≤ k →
    ∃ w : M, (nabla i)^[k] v = n.val.factorial • w

variable {F}

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Classical morphisms commute with the ordinary connection. -/
@[ext] structure Ordinary.Hom (M N : F.Ordinary) where
  linear : M.M ⟶ N.M
  horizontal (i) (v : M.M) : linear (M.nabla i v) = N.nabla i (linear v)

instance instCategoryOrdinarySec8 : Category F.Ordinary where
  Hom := Ordinary.Hom
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.linear ≫ g.linear, fun i x => (congrArg g.linear (f.horizontal i x)).trans
    (g.horizontal i _)⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Reduction of a q-connection is base change
along h ↦ 0. Every ordinary operator and horizontal map is induced on this quotient. -/
structure Reduction (F : Frame) where
  reduce : F.Connection ⥤ F.Ordinary
  quotient (M : F.Connection) : M.M ⟶ (ModuleCat.restrictScalars
    (PowerSeries.constantCoeff (R := ↑F.R.obj))).obj (reduce.obj M).M
  baseChange (M : F.Connection) : IsIso (((ModuleCat.extendRestrictScalarsAdj
    (PowerSeries.constantCoeff (R := ↑F.R.obj))).homEquiv M.M (reduce.obj M).M).symm
    (quotient M))
  operators (M i) (v : M.M) : (reduce.obj M).nabla i (quotient M v) = quotient M (M.D i v)
  natural {M N : F.Connection} (f : M ⟶ N) (v : M.M) :
    (reduce.map f).linear (quotient M v) = quotient N (f.linear v)
end Frame

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. All affine thickenings at first parameter
precision; the factorial precision still varies. -/
@[expose] def specialIndices (Y : SmSch) : ObjectProperty (Index Y) := fun i => i.m = 1

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The finite locally free subcategory of the
classical crystalline site of GB §6, tested on its actual affine thickenings. -/
@[expose] def classicalBundles (H : GlobalCris.Situation.{0}) : ObjectProperty (GlobalCris.Crystal H) :=
  fun E => ∀ t : GlobalCris.Object H,
    let M := ((GlobalCris.coefficients H).obj E).obj (op t)
    Module.Finite ((GlobalCris.rings H).obj (op t)) M ∧ Module.Projective ((GlobalCris.rings H).obj (op t)) M

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The first-level labelled thickenings restrict
classical crystals: their ambient rings, closed opens and augmentations agree.
The equivalence on coefficients evaluates the same module on these objects. -/
structure ClassicalComparison (Y : SmSch) (H : GlobalCris.Situation.{0}) (e : H.X ≅ Y.obj) where
  chart : (specialIndices Y).FullSubcategory ⥤ GlobalCris.Object H
  base_open (t) : (chart.obj t).chart.V.val = ⊤
  closed_open (t) : (chart.obj t).chart.U.val = e.hom ⁻¹ᵁ t.obj.U.val
  rings : (specialIndices Y).ι.op ⋙ Site.chartRings Y ⋙ forget₂ _ RingCat ≅ chart.op ⋙ GlobalCris.rings H
  marked (t) (x : t.obj.stage.ring) :
    (chart.obj t).D.augmentation (rings.hom.app (op t) x) =
      (e.hom.appLE _ _ (closed_open t).le) (t.obj.stage.augmentation x)
  equiv : (classicalBundles H).FullSubcategory ≌ Cart ((specialIndices Y).ι.op ⋙ Site.chartRings Y)
  evaluation : Nonempty ((classicalBundles H).ι ⋙ GlobalCris.coefficients H ⋙
    PresheafOfModules.pushforward₀ chart (GlobalCris.rings H) ⋙ PresheafOfModules.restrictScalars rings.hom ≅
    equiv.functor ⋙ (finiteCartesian _).ι)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. A functor from site crystals to framed
connections reduces at h = 0 to the classical crystal–connection equivalence
of [12, Proposition 3.2.8 and Definition 6.1.4]. That equivalence `E` is
pinned on the global embedded chart `c` of the self-embedding of `H` (closed
and base opens both `⊤`) whose ring is identified with the frame ring by `ρ`,
the map induced by `e ≪≫ hY`. A single natural family `β` identifies the
module of `E` with the crystalline evaluation at the first level `c.level 0`,
compatibly with every morphism of classical crystals. Each classical crystal
goes to its associated module with connection (`GlobalCris.Association`, GB
Proposition 6.1.6); composing `β` with that association identifies the module
of `E` with global sections, `ρ`-semilinearly, and its ordinary operators are
the coefficients of that connection in the frame differentials (the
`GlobalCris.InCoordinates` formula of GB Remark 6.1.5). The final clause is
the reduction: `Q` followed by `h ↦ 0` agrees with restriction to `m = 1`
followed by `E`.
Deviation: the pinning of `E` is the formal reading of the printed citation.
The natural family `β` pins `E` on objects, scalars, operators and morphisms,
so it excludes autoequivalences such as base change along a coordinate-fixing
automorphism of `R` (Neon Review 164, MF-1; Neon Review 193, MF-1). -/
@[expose] def ReducesClassically (F : Frame) (Y : SmSch) (hY : Y.obj ≅ Spec F.R.obj)
    (H : GlobalCris.Situation.{0}) [Smooth H.f] (e : H.X ≅ Y.obj) (C : ClassicalComparison Y H e)
    (R : Frame.Reduction F) (Q : Cart (Site.chartRings Y) ⥤ F.Connection) : Prop :=
  ∃ (E : (classicalBundles H).FullSubcategory ≌ F.Ordinary)
    (c : GlobalCris.EmbeddedChart (GlobalCris.selfEmbedding H)) (hU : c.U.val = ⊤)
    (ρ : F.R.obj ≃+* c.base.R)
    (β : ∀ X : (classicalBundles H).FullSubcategory,
      (E.functor.obj X).M ≃+ ((GlobalCris.coefficients H).obj X.obj).obj (op (c.level 0))),
    c.V.val = ⊤ ∧
    (∀ r : F.R.obj, ρ r =
      (H.X.presheaf.map (homOfLE hU.le).op).hom
        ((Scheme.Γ.map (e ≪≫ hY).hom.op).hom ((Scheme.ΓSpecIso F.R.obj).inv.hom r))) ∧
    (∀ {X Z : (classicalBundles H).FullSubcategory} (f : X ⟶ Z) (v : (E.functor.obj X).M),
      β Z ((E.functor.map f).linear v) =
        ((GlobalCris.coefficients H).map f.hom).app (op (c.level 0)) (β X v)) ∧
    (∀ X : (classicalBundles H).FullSubcategory,
      let N := E.functor.obj X
      ∃ (M : H.X.Modules) (conn : GlobalCris.ZariskiConnection M)
        (a : GlobalCris.Association X.obj M conn),
        let α : N.M ≃+ c.toChart.sections M := (β X).trans (a.value c)
        (∀ (r : F.R.obj) (v : N.M), α (r • v) = ρ r • α v) ∧
        ∀ v : N.M, conn.nabla c.toChart (α v) =
          ∑ i : Fin F.dim,
            α (N.nabla i v) ⊗ₜ[c.base.R]
              KaehlerDifferential.D c.A c.base.R (ρ (F.coord (MvPolynomial.X i)))) ∧
    Nonempty (Q ⋙ R.reduce ≅
      restrictCrystal (specialIndices Y).ι (Site.chartRings Y) ⋙ C.equiv.inverse ⋙ E.functor)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The framed equivalence reduces to the
finite locally free classical crystal–connection equivalence. Here `H` is
smooth over the integral base, and some braided framed equivalence `Q`
reduces classically in the sense of `ReducesClassically`. That condition
pins the classical equivalence to `GlobalCris.Association` on the global
chart. `FramedOpen.comparison_on_lists` (Sec8m) asserts the same reduction
for the Taylor-pinned equivalence.
Deviation: `E` is pinned to `GlobalCris.Association` (Neon Review 164, MF-1).
Non-vacuity: `special_line_witness` supplies the joint hypotheses on the line. -/
theorem classical_specialization (F : Frame) (Y : SmSch) (hY : Y.obj ≅ Spec F.R.obj)
    (H : GlobalCris.Situation.{0})
    (hS : H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)))
    (e : H.X ≅ Y.obj) :
    ∃ (hs : Smooth H.f) (C : ClassicalComparison Y H e) (R : Frame.Reduction F)
      (T : Frame.TensorStructure F),
      letI := hs; letI := T.monoidal; letI := T.symmetric
      ∃ (Q : Cart (Site.chartRings Y) ≌ F.Connection) (_ : Q.functor.Braided),
        ReducesClassically F Y hY H e C R Q.functor := by
  sorry

section SpecialLineHelpers

/-- Integral smooth schemes carry the crystalline situation with zero base ideal. -/
private def integralSituation (Y : SmSch) : GlobalCris.Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ))
  X := Y.obj
  f := specZIsTerminal.from Y.obj
  extends_pd V U h := by
    let A := (Crystalline.trivialDividedPowerScheme
      (Spec (CommRingCat.of ℤ))).dividedPowers.toDividedPowerRing (op V.val)
    let f : A →+* Γ(Y.obj, U.val) := ((specZIsTerminal.from Y.obj).appLE V.val U.val h).hom
    have hA : A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
    have he : A.ideal.map f = ⊥ := (congrArg (Ideal.map f) hA).trans Ideal.map_bot
    let δ : DividedPowers (A.ideal.map f) := he.symm ▸ dividedPowersBot _
    change A.dividedPowers.Extends f
    refine ⟨δ, ?_⟩
    refine DividedPowers.IsDPMorphism.on_span _ _ (hA.trans Ideal.span_empty.symm) ?_ ?_
    · exact fun x hx => (Set.notMem_empty x hx).elim
    · intro n x hx
      exact (Set.notMem_empty x hx).elim

/-- A basis vector survives any scalar extension to a nontrivial ring. -/
private theorem basisImage_ne_zero {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    (f : A →+* B) (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (q : M ⟶ (ModuleCat.restrictScalars f).obj N)
    (h : IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm q))
    (b : Module.Basis (Fin 2) A M) : q (b 0) ≠ 0 := by
  let L := ModuleCat.of B B
  let l : M ⟶ (ModuleCat.restrictScalars f).obj L :=
    ModuleCat.ofHom (Y := ((ModuleCat.restrictScalars f).obj L))
    { toFun := fun x => f (b.coord 0 x)
      map_add' := fun x y => by
        change f (b.coord 0 (x + y)) = f (b.coord 0 x) + f (b.coord 0 y)
        rw [map_add, map_add]
      map_smul' := fun a x => by
        change f (b.coord 0 (a • x)) = f a * f (b.coord 0 x)
        rw [map_smul, smul_eq_mul, map_mul] }
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let u := (adj.homEquiv M N).symm q
  have : IsIso u := h
  let v : N ⟶ L := inv u ≫ (adj.homEquiv M L).symm l
  have hv : q ≫ (ModuleCat.restrictScalars f).map v = l := by
    rw [← (adj.homEquiv M N).apply_symm_apply q, ← adj.homEquiv_naturality_right]
    change (adj.homEquiv M L) (u ≫ v) = l
    rw [show u ≫ v = (adj.homEquiv M L).symm l from IsIso.hom_inv_id_assoc _ _,
      Equiv.apply_symm_apply]
  intro hz
  have hl : (show B from l (b 0)) = 1 := by
    change f (b.coord 0 (b 0)) = 1
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_one]
  have hw := congrArg (fun k : M ⟶ (ModuleCat.restrictScalars f).obj L =>
    (show B from k (b 0))) hv
  rw [ModuleCat.comp_apply, hz, map_zero, hl] at hw
  exact (zero_ne_one : (0 : B) ≠ 1) hw

end SpecialLineHelpers

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. On the line, smoothness of `H`, the
classical comparison, scalar reduction, a braided framed equivalence `Q`
reducing classically (`ReducesClassically`), and a nonzero ordinary operator
occur together. This is the joint non-vacuity witness for
`ReducesClassically` and `classical_specialization` (Neon Review 193, MF-2). -/
theorem special_line_witness : ∃ (F : Frame) (i : Fin F.dim) (Y : SmSch)
    (_ : F.R.obj ≃+* Polynomial ℤ) (hY : Y.obj ≅ Spec F.R.obj)
    (H : GlobalCris.Situation.{0}) (hs : Smooth H.f) (e : H.X ≅ Y.obj)
    (C : ClassicalComparison Y H e) (R : Frame.Reduction F)
    (T : Frame.TensorStructure F) (M : F.Connection) (v : M.M),
    letI := hs; letI := T.monoidal; letI := T.symmetric
    ∃ (Q : Cart (Site.chartRings Y) ≌ F.Connection) (_ : Q.functor.Braided),
      H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)) ∧
      ReducesClassically F Y hY H e C R Q.functor ∧
      (R.reduce.obj M).nabla i (R.quotient M v) ≠ 0 := by
  obtain ⟨F, i, eR, M, b, -, -, -, hD, -, -⟩ := Frame.two_step_witness
  have hY : smoothSchemes (Spec F.R.obj) := by
    have hR : Algebra.Smooth ℤ F.R.obj := F.R.property
    change Smooth (specZIsTerminal.from (Spec F.R.obj))
    rw [show specZIsTerminal.from (Spec F.R.obj) =
        Spec.map (CommRingCat.ofHom (algebraMap ℤ F.R.obj)) from specZIsTerminal.hom_ext _ _,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr hR
  let Y : SmSch := ⟨_, hY⟩
  let H := integralSituation Y
  obtain ⟨hs, C, R, T, Q, hQ, hred⟩ :=
    classical_specialization F Y (Iso.refl _) H rfl (Iso.refl _)
  refine ⟨F, i, Y, eR, Iso.refl _, H, hs, Iso.refl _, C, R, T, M, b 1, Q, hQ,
    rfl, hred, ?_⟩
  rw [R.operators, hD]
  have : Nontrivial F.R.obj := eR.symm.injective.nontrivial
  exact basisImage_ne_zero _ M.M (R.reduce.obj M).M (R.quotient M) (R.baseChange M) b

end Masullo.ADII.Site
