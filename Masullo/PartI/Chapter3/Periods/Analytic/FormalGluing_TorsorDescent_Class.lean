module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback

/-!
# The class of the pullback of an étale torsor

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `f` be a morphism of schemes
from `X` to `Y`, let `T` and `T'` be torsors under the constant sheaves on `M` on the small étale
sites of `Y` and `X`, and let `α` be a map from the sections of `T` over `U` to the sections of `T'`
over `U ×_Y X`, natural in `U` and equivariant for `M`. This is a presentation of `T'` as the
pullback of `T`. The bijection `torsorIsoClassesEquivH1` between torsors and `H¹` carries it to the
pullback `finiteEtaleMap f 1` on étale cohomology.

The comparison of the extensions of the two torsors (`torsorPushoutComparison` and naturality of
extension classes) follows `TorsorClassRestriction` of the Stacks library.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.Torsors
open AlgebraicGeometry (Scheme Etale)
open Stacks.EtaleCohomology Stacks.ConstantSheaf
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Extensions
universe w t v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasSheafify J AddCommGrpCat.{t}] [HasSheafify K AddCommGrpCat.{t}]
  (G : C ⥤ D) [G.IsContinuous J K]
  {P : Sheaf J AddCommGrpCat.{t} ⥤ Sheaf K AddCommGrpCat.{t}}
  (adj : P ⊣ G.sheafPushforwardContinuous AddCommGrpCat.{t} J K)

/-- The unit of the constant sheaf `ℤ`, restricted along the functor of sites. -/
private def intUnit : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{t} ℤ)) ⟶
    ((G.sheafPushforwardContinuous AddCommGrpCat.{t} J K).obj
      ((constantSheaf K AddCommGrpCat.{t}).obj (AddCommGrpCat.of (ULift.{t} ℤ)))).obj :=
  Functor.whiskerLeft G.op (toSheafify K
    ((Functor.const Dᵒᵖ).obj (AddCommGrpCat.of (ULift.{t} ℤ))))

/-- The comparison of the pullback of the constant sheaf `ℤ` with the constant sheaf `ℤ`. -/
private def intComparison :
    P.obj ((constantSheaf J AddCommGrpCat.{t}).obj (AddCommGrpCat.of (ULift.{t} ℤ))) ⟶
      (constantSheaf K AddCommGrpCat.{t}).obj (AddCommGrpCat.of (ULift.{t} ℤ)) :=
  (adj.homEquiv _ _).symm (((sheafificationAdjunction J AddCommGrpCat.{t}).homEquiv _ _).symm
    (intUnit J K G))

private theorem intComparison_transpose {T : C} (hT : IsTerminal T) :
    ((constantSheafAdj J AddCommGrpCat.{t} hT).comp adj).homEquiv _ _ (intComparison J K G adj) =
      constantSheafSection K AddCommGrpCat.{t} (AddCommGrpCat.of (ULift.{t} ℤ)) (G.obj T) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, intComparison, Equiv.apply_symm_apply,
    Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply]
  have h := ((sheafificationAdjunction J AddCommGrpCat.{t}).homEquiv
    ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{t} ℤ)))
    ((G.sheafPushforwardContinuous AddCommGrpCat.{t} J K).obj
      ((constantSheaf K AddCommGrpCat.{t}).obj (AddCommGrpCat.of (ULift.{t} ℤ))))).apply_symm_apply
    (intUnit J K G)
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at h
  exact congrArg (fun z ↦ z.app (op T)) h

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{t})] [HasExt.{w} (Sheaf K AddCommGrpCat.{t})]
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {H : Sheaf J AddCommGrpCat.{t}} {H' : Sheaf K AddCommGrpCat.{t}}

private theorem extClass_pullback (c : P.obj H ⟶ H') (T : AbelianTorsor H) (T' : AbelianTorsor H')
    (α : T.val.presheaf ⟶ G.op ⋙ T'.val.presheaf)
    (hα : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (s : T.val.presheaf.obj U),
      α.app U (T.val.act U (Multiplicative.ofAdd h) s) = T'.val.act (G.op.obj U)
        (Multiplicative.ofAdd ((adj.homEquiv H H' c).hom.app U h)) (α.app U s)) :
    ((torsorIsoClassesEquivH1 H (Quotient.mk _ T)).mapExactFunctor P).comp
        (Abelian.Ext.mk₀ c) (add_zero 1) =
      (Abelian.Ext.mk₀ (intComparison J K G adj)).comp
        (torsorIsoClassesEquivH1 H' (Quotient.mk _ T')) (zero_add 1) := by
  let R := G.sheafPushforwardContinuous AddCommGrpCat.{t} J K
  have : R.IsRightAdjoint := adj.isRightAdjoint
  let E := torsorPushoutComplex H' T'
  let A : ShortComplex (Sheaf J AddCommGrpCat.{t}) :=
    ShortComplex.mk ((adj.homEquiv H H' c) ≫ R.map E.f) (R.map E.g) (by
      rw [Category.assoc, ← R.map_comp, E.zero, R.map_zero, comp_zero])
  let i : T.val.presheaf ⟶ A.X₂.obj ⋙ forget AddCommGrpCat.{t} :=
    α ≫ Functor.whiskerLeft G.op (torsorPushoutGenerator H' T')
  have hi (U : Cᵒᵖ) (h : H.obj.obj U) (s : T.val.presheaf.obj U) :
      let iU : T.val.presheaf.obj U → A.X₂.obj.obj U := i.app U
      iU (T.val.act U (Multiplicative.ofAdd h) s) = A.f.hom.app U h + iU s :=
    (congrArg ((torsorPushoutGenerator H' T').app _) (hα U h s)).trans
      (torsorPushoutGenerator_act H' T' _ _ _)
  have hi' (U : Cᵒᵖ) (s : T.val.presheaf.obj U) :
      A.g.hom.app U (i.app U s) = (intUnit J K G).app U ⟨1⟩ :=
    torsorPushoutGenerator_projection H' T' _ _
  let φ := torsorPushoutComparison A (intUnit J K G) T i hi hi'
  let ψ : (torsorPushoutComplex H T).map P ⟶ E :=
    { τ₁ := c
      τ₂ := (adj.homEquiv _ _).symm φ.τ₂
      τ₃ := intComparison J K G adj
      comm₁₂ := by
        apply (adj.homEquiv _ _).injective
        dsimp only [ShortComplex.map_f]
        rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
        exact (Category.id_comp A.f).symm.trans φ.comm₁₂
      comm₂₃ := by
        apply (adj.homEquiv _ _).injective
        dsimp only [ShortComplex.map_g]
        rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
        exact φ.comm₂₃.trans (congrArg ((torsorPushoutComplex H T).g ≫ ·)
          ((adj.homEquiv _ _).apply_symm_apply _).symm) }
  have hS := torsorPushoutComplex_shortExact H T
  change ((torsorPushoutClass H T).mapExactFunctor P).comp _ _ =
    (Abelian.Ext.mk₀ _).comp (torsorPushoutClass H' T') _
  refine (congrArg (fun z ↦ z.comp (Abelian.Ext.mk₀ c) (add_zero 1))
    (Abelian.Ext.mapExactFunctor_extClass P hS)).trans ?_
  exact ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact P)
    (torsorPushoutComplex_shortExact H' T') ψ

end Extensions

section Etale
variable {X Y Z : Scheme.{0}} {M : AddCommGrpCat.{1}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Torsors under the constant sheaf on `M` on the small
étale site of a scheme. -/
@[expose] def EtaleTorsor (X : Scheme.{0}) (M : AddCommGrpCat.{1}) :=
  AbelianTorsor ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj M)

/-- The isomorphism class of a torsor. -/
@[expose] def isoClass (T : EtaleTorsor X M) :
    torsorIsoClasses ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj M) :=
  Quotient.mk (torsorSetoid _) T

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A presentation of the torsor `T'` on `X` as the
pullback of the torsor `T` on `Y`: maps from the sections of `T` over `U` to the sections of `T'`
over `U ×_Y X`, natural in `U` and equivariant for the elements of `M`. -/
structure Pullback (f : X ⟶ Y) (T : EtaleTorsor Y M) (T' : EtaleTorsor X M) where
  /-- The map on sections. -/
  map : T.val.presheaf ⟶ (smallEtaleBaseChange f).op ⋙ T'.val.presheaf
  equivariant (U : (Y.Etale)ᵒᵖ) (m : M) (s : T.val.presheaf.obj U) :
    map.app U (constAct T U m s) =
      constAct T' ((smallEtaleBaseChange f).op.obj U) m (map.app U s)

private theorem constantIso_transpose (f : X ⟶ Y) (U : (Y.Etale)ᵒᵖ) (m : M) :
    ((etaleAbelianInverseImageDirectImageAdj.{0, 0} f).homEquiv _ _
        ((etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app M)).hom.app U
          (constSection Y.smallEtaleTopology M U m) =
      constSection X.smallEtaleTopology M ((smallEtaleBaseChange f).op.obj U) m := by
  let τ := (etaleAbelianInverseImageDirectImageAdj.{0, 0} f).homEquiv _ _
    ((etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app M)
  let h : U.unop ⟶ etaleSiteTerminal Y := (etaleSiteTerminalIsTerminal Y).from _
  have h₁ := homEquiv_etaleAbelianInverseImageConstantIso.{0, 0} f M
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, constantSheafAdj_homEquiv_apply_eq] at h₁
  have h₂ := constantSheafSection_comp Y.smallEtaleTopology AddCommGrpCat.{1} M τ h
  rw [h₁] at h₂
  exact (ConcreteCategory.congr_hom h₂ m).trans
    (constSection_map X.smallEtaleTopology M ((smallEtaleBaseChange f).map h).op m)

namespace Pullback
variable {f : X ⟶ Y} {T : EtaleTorsor Y M} {T' : EtaleTorsor X M}

private theorem equivariant_sheaf (α : Pullback f T T') (U : (Y.Etale)ᵒᵖ)
    (h : ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj M).obj.obj U)
    (s : T.val.presheaf.obj U) :
    α.map.app U (T.val.act U (Multiplicative.ofAdd h) s) =
      T'.val.act ((smallEtaleBaseChange f).op.obj U) (Multiplicative.ofAdd
        (((etaleAbelianInverseImageDirectImageAdj.{0, 0} f).homEquiv _ _
          ((etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app M)).hom.app U h))
        (α.map.app U s) := by
  let τ := (etaleAbelianInverseImageDirectImageAdj.{0, 0} f).homEquiv _ _
    ((etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app M)
  have hF : Presheaf.IsSheaf Y.smallEtaleTopology
      ((smallEtaleBaseChange f).op ⋙ T'.val.presheaf) :=
    Functor.op_comp_isSheaf (smallEtaleBaseChange f) Y.smallEtaleTopology X.smallEtaleTopology
      ⟨T'.val.presheaf, T'.val.isSheaf⟩
  refine constant_ext (F := (smallEtaleBaseChange f).op ⋙ T'.val.presheaf) hF
    (fun U h s ↦ α.map.app U (T.val.act U (Multiplicative.ofAdd h) s))
    (fun U h s ↦ T'.val.act ((smallEtaleBaseChange f).op.obj U)
      (Multiplicative.ofAdd (τ.hom.app U h)) (α.map.app U s)) ?_ ?_ ?_ U h s
  · exact fun g h s ↦ (α.map.naturality_apply g _).symm.trans
      (congrArg (α.map.app _) (T.val.naturality g (Multiplicative.ofAdd h) s))
  · intro U V g h s
    refine (T'.val.naturality ((smallEtaleBaseChange f).op.map g) _ _).trans ?_
    exact congrArg₂ (T'.val.act _)
      (congrArg Multiplicative.ofAdd (NatTrans.naturality_apply τ.hom g h).symm)
      (α.map.naturality_apply g s).symm
  · intro U m s
    refine (α.equivariant U m s).trans ?_
    exact congrArg (fun h ↦ T'.val.act _ (Multiplicative.ofAdd h) (α.map.app U s))
      (constantIso_transpose f U m).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The class of the pullback.** If
`T'` is the pullback of `T` along `f`, then `torsorIsoClassesEquivH1` carries `T'` to the pullback
under `EtaleComparison.finiteEtaleMap f 1` of the class of `T`. -/
theorem class_comparison (α : Pullback f T T') :
    (EtaleComparison.finiteEtaleMap f 1).app M (torsorIsoClassesEquivH1.{2} _ (isoClass T)) =
      torsorIsoClassesEquivH1.{2} _ (isoClass T') := by
  have h : intComparison Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleBaseChange f)
      (etaleAbelianInverseImageDirectImageAdj.{0, 0} f) =
      (etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app (AddCommGrpCat.of (ULift.{1} ℤ)) := by
    apply (((constantSheafAdj _ _ (etaleSiteTerminalIsTerminal Y)).comp
      (etaleAbelianInverseImageDirectImageAdj.{0, 0} f)).homEquiv _ _).injective
    exact (intComparison_transpose _ _ _ _ (etaleSiteTerminalIsTerminal Y)).trans
      (homEquiv_etaleAbelianInverseImageConstantIso.{0, 0} f _).symm
  have key := extClass_pullback.{2} Y.smallEtaleTopology X.smallEtaleTopology
    (smallEtaleBaseChange f) (etaleAbelianInverseImageDirectImageAdj.{0, 0} f)
    ((etaleAbelianInverseImageConstantIso.{0, 0} f).hom.app M) T T' α.map α.equivariant_sheaf
  refine (EtaleComparison.finiteEtaleMap_apply f 1 M _).trans ?_
  rw [Sheaf.H.map_apply, etaleCohomologyRestrictionMap_apply,
    Abelian.Ext.comp_assoc_of_third_deg_zero]
  refine (congrArg (fun z ↦ (Abelian.Ext.mk₀.{2} ((etaleAbelianInverseImageConstantIso.{0, 0} f).app
    (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp z (zero_add 1)) key).trans ?_
  refine (Abelian.Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  rw [h, Iso.app_inv, Iso.inv_hom_id_app]
  exact Abelian.Ext.mk₀_id_comp _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The class of the pullback.** If
`T'` is the pullback of `T` along `f`, then `torsorIsoClassesEquivH1` carries `T'` to the pullback
under `IntegralEtale.finiteEtaleMap f 1` of the class of `T`. -/
theorem class_eq (α : Pullback f T T') :
    (IntegralEtale.finiteEtaleMap f 1).app M (torsorIsoClassesEquivH1.{2} _ (isoClass T)) =
      torsorIsoClassesEquivH1.{2} _ (isoClass T') :=
  (KummerCircle.finiteEtaleMap_eq_constantPullback f 1 M _).trans
    ((EtaleComparison.finiteEtaleMap_apply f 1 M _).symm.trans α.class_comparison)

/-- A pullback followed by a map of torsors. -/
@[expose] def trans (α : Pullback f T T') {T'' : EtaleTorsor X M} (φ : T'.val.Hom T''.val) :
    Pullback f T T'' where
  map := α.map ≫ Functor.whiskerLeft (smallEtaleBaseChange f).op φ.hom
  equivariant U m s := (congrArg (φ.hom.app _) (α.equivariant U m s)).trans (φ.map_act _ _ _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pullback of a torsor is unique up to
isomorphism. -/
theorem isIsomorphic (α : Pullback f T T') {T'' : EtaleTorsor X M} (β : Pullback f T T'') :
    AbelianTorsor.IsIsomorphic T' T'' :=
  Quotient.exact ((torsorIsoClassesEquivH1.{2} _).injective (α.class_eq.symm.trans β.class_eq))

end Pullback

end Etale

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
