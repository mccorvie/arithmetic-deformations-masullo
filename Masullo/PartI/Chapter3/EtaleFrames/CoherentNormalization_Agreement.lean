module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Unit
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Test
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Row
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Indexed
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Assembly

/-!
# Coherent normalization under scalar extension

Paper: Complete II.3.8.2.1, p. 208. The two maps compared in
`agreement_toOrdinary` live in the derived category at the new base.
First compare them as arrows of diagrams over all simplex endofunctors.
On constant reindexings, `left_factor` and `right_factor` separate the
common projection and insertion from the level comparison. The ordinal
limit test then gives the equality at the identity endofunctor.
`Realizes.unique` identifies this evaluation with the prescribed map on
the original cones, and `assemble` reads the result after localization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)
local notation "U" T:max => TotalLoc.underlying T
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "Q" T:max => toSingleton T
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)
local notation "modφ" => AlgebraScalar.modules φ

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W
local notation "p" => nerveMap (AlgebraScalar.reindex Z) ≫ t R ≫ extend φ ≫ U S
local notation "q" => nerveMap (AlgebraScalar.reindex W) ≫ nerveMap (AC S) ≫ Q S

local notation "d" T:max => toCAlg (CommRingCat.of T)
local notation "Zdg" => nerveMap (Z₀) ≫ d R ≫ extend φ
local notation "Wdg" => nerveMap (W₀) ≫ d S
local notation "X₀" => TotalLoc.derivedAlgebras S

local notation "r" Z:max => nerveMap (AlgebraScalar.reindex Z)
local notation "tot" Z:max T:max => (r Z) ≫ t T
local notation "C" T:max => nerveMap (Functor.const Δ :
    (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "ct" => nerveMap constants
local notation "L" => nerveMap (Z₀) ≫ C R ≫ t R
local notation "N" => nerveMap (W₀) ≫ C S ≫ t S
local notation "zleg" => preArrow (nerveMap (Z₀)) (homMk (projection R))
local notation "wleg" => preArrow (nerveMap (W₀)) (homMk (projection S))
local notation "cc" T:max => TotalFamily.cone (RelativeTower.universal T)

local notation "mu" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ :
    (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "lin" => Z ⋙ mu R ⋙ Ex

local notation "κ" T:max => (Functor.const Δ : (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "und" T:max => mu T ⋙ degreeZero (CommRingCat.of T)
local notation "coord" T:max => Iso.hom (coordinate T)
local notation "mark" T:max => Iso.hom (pinned T)
local notation "ins" T:max => M (Q T) (insertConstants T)
local notation "ci" T:max => preArrow (C T) (mark T)
local notation "zco" => preArrow (nerveMap (Z₀)) (coord R)
local notation "wco" => preArrow (nerveMap (W₀)) (coord S)
local notation "zi" => M (Q R) (Functor.whiskerLeft (Z₀) (insertConstants R))
local notation "wi" => M (Q S) (Functor.whiskerLeft (W₀) (insertConstants S))
local notation "zm" => preArrow (r Z) (mark R)
local notation "wm" => preArrow (r W) (mark S)
local notation "zr" => postArrow (U R) (zleg) ≫ (zco) ≫ (zi)
local notation "wr" => postArrow (U S) (wleg) ≫ (wco) ≫ (wi)

local notation "rz" => AlgebraScalar.reindex Z ⋙ AC R
local notation "rw₁" => AlgebraScalar.reindex W ⋙ AC S
local notation "src" => (Z₀) ⋙ κ R ⋙ AC R
local notation "atZ" => preArrow (nerveMap ((Z₀) ⋙ und R)) (onComplexes φ)
local notation "atR" => preArrow (nerveMap (rz)) (onComplexes φ)
local notation "atC" => preArrow (nerveMap (src)) (onComplexes φ)
local notation "rt" e:max => postArrow (modφ) (zm) ≫ (atR) ≫ M (Q S) (Iso.hom (reindexIso φ Z W e))
local notation "rc" e:max => postArrow (modφ) (zr) ≫ (atC) ≫ M (Q S) (rowMap φ Z W e)
local notation "rz₀" e:max => postArrow (modφ) (zco) ≫ (atZ) ≫ M (Q S) (zeroLinear φ Z W e)
local notation "lt" u:max => postArrow (U S) u ≫ wm
local notation "lc" v:max => postArrow (U S) v ≫ wr
local notation "lz₀" b:max => postArrow (U S) (homMk b) ≫ wco
local notation "ut" => H((tot Z R) ≫ extend φ) ⟶ H(tot W S)
local notation "vt" => H((L) ≫ extend φ) ⟶ H(N)

/-! ## Restriction of the prescribed marking as a composite of arrows -/

section Constant

theorem constant_mark (T : Type) [CommRing T] :
    Arrow.mk (ci T) =
      Arrow.mk (postArrow (U T) (homMk (projection T)) ≫ (coord T) ≫ (ins T)) := by
  have := TotalLoc.quasicategory_singleton T
  have := (TotalLoc.derivedAlgebras T).property
  rw [pre_mk, pinned_restriction]
  have h : Arrow.mk (homMk (projected T)) =
      Arrow.mk (postArrow (U T) (homMk (projection T))) := by
    rw [post_mk, mapHomotopyCategory_map_homMk]
    exact arrow_of_edge _ _ rfl
  have k : Arrow.mk (homMk (toAlternating T)) = Arrow.mk (ins T) :=
    arrow_of_edge _ _ rfl
  refine comp_mk h ?_
  dsimp only [pin, coordinate, Iso.trans_hom, Iso.symm_hom]
  erw [Category.assoc (edgeIsoOf (toUnderlying T) (toUnderlying_equiv T)).inv]
  exact comp_mk rfl (comp_mk rfl k)

theorem pre_along_eq {X Y B : SSet.{1}} {f g : X ⟶ Y} {l r₁ : B ⟶ X} (h : l = r₁)
    (a : H(f) ⟶ H(g)) : Arrow.mk (preArrow l a) = Arrow.mk (preArrow r₁ a) := by
  subst r₁
  rfl

theorem mark_on_rows :
    Arrow.mk (preArrow (ct) (zm)) = Arrow.mk (zr) := by
  have := TotalLoc.quasicategory_singleton R
  have := (TotalLoc.derivedAlgebras R).property
  rw [pre_pre]
  refine (pre_along_eq (reindex_constants Z) _).trans ?_
  erw [← pre_pre]
  refine (pre_congr (nerveMap (Z₀)) (constant_mark R)).trans ?_
  erw [preArrow_comp, preArrow_comp, ← post_pre, pre_stage]
  rfl

end Constant

/-! ## The constant rows of the algebra comparison -/

section Left

theorem post_along_eq {X Y B : SSet.{1}} {f g : X ⟶ Y} {l r₁ : Y ⟶ B} (h : l = r₁)
    (a : H(f) ⟶ H(g)) : Arrow.mk (postArrow l a) = Arrow.mk (postArrow r₁ a) := by
  subst r₁
  rfl

theorem left_rows (u : ut) (v : vt) (h : Arrow.mk (preArrow (ct) u) = Arrow.mk v) :
    Arrow.mk (preArrow (ct) (lt u)) = Arrow.mk (lc v) := by
  have := (X₀).property
  rw [preArrow_comp, ← post_pre]
  exact comp_mk (post_congr _ h) (mark_on_rows W)

theorem left_factor (b : Edge pt(Zdg) pt(Wdg)) (v : vt)
    (h : v ≫ wleg = postArrow (extend φ) (zleg) ≫ homMk b) :
    (lc v) = postArrow (U S) (postArrow (extend φ) (zleg)) ≫ (lz₀ b) ≫ wi := by
  erw [← Category.assoc (postArrow (U S) v), ← postArrow_comp, h, postArrow_comp,
    Category.assoc (postArrow (U S) (postArrow (extend φ) (zleg))),
    Category.assoc (postArrow (U S) (homMk b))]

theorem post_compat :
    Arrow.mk (postArrow (U S) (postArrow (extend φ) (zleg))) =
      Arrow.mk (postArrow (modφ) (postArrow (U R) (zleg))) := by
  have := (TotalLoc.derivedAlgebras R).property
  rw [post_post, post_post]
  exact post_along_eq (extend_underlying φ) _

end Left

/-! ## The constant rows of the ordinary tensor map -/

section Right

theorem stage_mk {A B : Type 1} [Category.{0} A] [Category.{0} B]
    {X : SSet.{1}} (l : nerve B ⟶ X) {F G F' G' : A ⥤ B}
    {a : F ⟶ G} {b : F' ⟶ G'} (h : Arrow.mk a = Arrow.mk b) :
    Arrow.mk (M l a) = Arrow.mk (M l b) := by
  obtain ⟨rfl,rfl,_⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [Arrow.mk_injective _ _ h]

theorem restrict_comparison :
    Arrow.mk (preArrow (ct) (atR)) = Arrow.mk (atC) := by
  have := TotalLoc.quasicategory_singleton S
  rw [pre_pre]
  exact pre_along_eq (congrArg nerveMap (row_ac Z)) _

theorem right_rows (e : lin ≅ W ⋙ mu S) :
    Arrow.mk (preArrow (ct) (rt e)) = Arrow.mk (rc e) := by
  have := TotalLoc.quasicategory_singleton R
  have := TotalLoc.quasicategory_singleton S
  erw [preArrow_comp, preArrow_comp, ← post_pre, pre_stage]
  refine comp_mk (post_congr _ (mark_on_rows Z)) (comp_mk (restrict_comparison φ Z) ?_)
  apply stage_mk
  exact (row_exists φ Z W e).choose_spec.1.symm

theorem row_interchange (e : lin ≅ W ⋙ mu S) :
    postArrow (modφ) (zi) ≫ (atC) ≫ M (Q S) (rowMap φ Z W e) =
      (atZ) ≫ M (Q S) (zeroLinear φ Z W e) ≫ (wi) := by
  have := TotalLoc.quasicategory_singleton S
  have h := stage_interchange (Functor.whiskerLeft (Z₀) (insertConstants R)) (onComplexes φ)
  erw [stage_right] at h
  erw [post_stage, ← Category.assoc (M _ (Functor.whiskerLeft (Z₀) (insertConstants R))),
    h, Category.assoc (preArrow _ (onComplexes φ))]
  exact congrArg ((atZ) ≫ ·) (stage_square (Q S) _ _ _ _ (row_insertion φ Z W e))

theorem right_factor (e : lin ≅ W ⋙ mu S) :
    (rc e) = postArrow (modφ) (postArrow (U R) (zleg)) ≫ (rz₀ e) ≫ (wi) := by
  have h := row_interchange φ Z W e
  erw [postArrow_comp, postArrow_comp, Category.assoc (postArrow (modφ) (postArrow _ _)),
    Category.assoc (postArrow (modφ) (zco)), h, Category.assoc (postArrow (modφ) (zco)),
    Category.assoc (atZ)]

end Right

/-! ## Scalar compatibility detected on all constant rows -/

section Coherence

theorem rows (e : lin ≅ W ⋙ mu S) (b : Edge pt(Zdg) pt(Wdg)) (u : ut) (v : vt)
    (hv : Arrow.mk (preArrow (ct) u) = Arrow.mk v)
    (h : v ≫ wleg = postArrow (extend φ) (zleg) ≫ homMk b)
    (hb : Arrow.mk (lz₀ b) = Arrow.mk (rz₀ e)) :
    Arrow.mk (preArrow (ct) (lt u)) = Arrow.mk (preArrow (ct) (rt e)) := by
  rw [left_rows φ Z W u v hv, right_rows, left_factor φ Z W b v h, right_factor]
  exact comp_mk (post_compat φ Z) (comp_mk hb rfl)

theorem coherent_read (e : lin ≅ W ⋙ mu S) (u : ut)
    (h : Arrow.mk (preArrow (ct) (lt u)) = Arrow.mk (preArrow (ct) (rt e))) :
    Arrow.mk (readPoint (lt u) indexCone.pt) = Arrow.mk (readPoint (rt e) indexCone.pt) := by
  have := TotalLoc.quasicategory_singleton S
  have hφ : ((tot Z R) ≫ U R) ≫ modφ = p := by
    rw [Category.assoc, ← extend_underlying, Category.assoc]
  obtain ⟨w, hw⟩ := move_endpoints hφ (show nerveMap (rw₁) ≫ Q S = q from rfl) (rt e)
  refine Eq.trans ?_ (read_eq hw _).symm
  rw [read_mk, read_mk]
  exact congrArg Arrow.mk (coefficient_test φ Z W (lt u) w (h.trans (pre_congr _ hw)))

end Coherence

/-! ## Agreement with ordinary scalar extension on alternating cochains -/

section Agreement

local notation "B" T:max F:max => Functor.obj (diagram (t T)) F
local notation "H₀" T:max => mapHomotopyCategory (U T)
local notation "Alg" T:max => algebraToDerived (CommRingCat.of T)
local notation "D" => mapHomotopyCategory (extend φ)
local notation "z₀" => B R Z
local notation "w₀" => B S W
local notation "X" => Functor.obj (AC R) Z
local notation "wtype" => Functor.obj (D) (z₀) ⟶ w₀
local notation "coeff" e:max => NatTrans.app (Iso.hom (reindexIso φ Z W e)) indexCone.pt
local notation "left" w:max => CategoryTheory.Functor.map (H₀ S) w ≫ pinComponent S W
local notation "right" e:max => CategoryTheory.Functor.map (mapHomotopyCategory (modφ)) (pinComponent R Z) ≫
  complexComponent φ (X) ≫ CategoryTheory.Functor.map (diagram (Q S)) (coeff e)
local notation "sourceCone" => ((cc R) ≫ evalAt (nerveEquiv.symm Z) _) ≫ extend φ
local notation "targetCone" => (cc S) ≫ evalAt (nerveEquiv.symm W) _

theorem left_read (u : ut) (w : wtype)
    (h : Arrow.mk (readPoint u indexCone.pt) = Arrow.mk w) :
    Arrow.mk (readPoint (lt u) indexCone.pt) = Arrow.mk (left w) := by
  have := (TotalLoc.derivedAlgebras S).property
  have := TotalLoc.quasicategory_singleton S
  erw [read_mul]
  exact comp_mk ((read_post _ _ _).trans (map_mk _ h))
    ((read_pre _ _ _).trans (pin_mk S W).symm)

theorem right_read (e : lin ≅ W ⋙ mu S) :
    Arrow.mk (readPoint (rt e) indexCone.pt) = Arrow.mk (right e) := by
  have := TotalLoc.quasicategory_singleton R
  have := TotalLoc.quasicategory_singleton S
  erw [read_mul, read_mul]
  refine comp_mk ((read_post _ _ _).trans (map_mk _ ?_)) (comp_mk ?_ (read_stage _ _ _))
  · exact (read_pre _ _ _).trans (pin_mk R Z).symm
  · exact (read_pre _ _ _).trans (complex_mk φ (X)).symm

/-- Paper: Complete II.3.8.2.1, p. 208. The coherent normalization identifies a
map of totalizations with the canonical scalar map on the alternating complexes.
The hypotheses describe the level comparison, its derived tensor computation on
all reindexings, and the cone that induces the given algebra arrow. -/
theorem agreement (e : lin ≅ W ⋙ mu S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((AlgebraScalar.reindex Z).obj i))))
    (b : Edge pt(Zdg) pt(Wdg)) (hb : b.IsEquivalence)
    (h₀ : Arrow.mk (lz₀ b) = Arrow.mk (rz₀ e))
    (w : wtype) (hs : IsLimitCone (sourceCone)) (ht : IsLimitCone (targetCone))
    (hw : Realizes (sourceCone) (targetCone) (Arrow.mk (homMk b)) (Arrow.mk w)) :
    (AlgebraScalar.underlyingIso φ).hom.app (z₀) ≫ (Alg S).map w ≫ (output S).hom.app W =
      (derived φ).functor.map ((output R).hom.app Z) ≫
        (derived φ).comparison.app (X) ≫ DerivedCategory.Q.map (coeff e) := by
  have := (TotalLoc.derivedAlgebras S).property
  obtain ⟨u, v, hu, hv, k⟩ := indexed φ Z W e h b hb
  have hr := Realizes.unique hs ht (indexed_point φ Z W b u hu) hw
  have ha := coherent_read φ Z W e u (rows φ Z W e b u v hv k h₀)
  exact assemble φ Z W w (coeff e)
    ((left_read φ Z W u w hr).symm.trans (ha.trans (right_read φ Z W e)))

/-- Paper: Complete II.3.8.2.1, p. 208. If ordinary extension computes the
derived tensor on each reindexing, the arrow of algebras induced by a level
comparison acts by `toOrdinary` followed by its map of alternating cochains. -/
theorem agreement_toOrdinary (e : lin ≅ W ⋙ mu S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((AlgebraScalar.reindex Z).obj i))))
    (b : Edge pt(Zdg) pt(Wdg)) (hb : b.IsEquivalence)
    (h₀ : Arrow.mk (lz₀ b) = Arrow.mk (rz₀ e)) (w : wtype)
    (hw : Realizes (sourceCone) (targetCone) (Arrow.mk (homMk b)) (Arrow.mk w)) :
    (Alg S).map w ≫ (output S).hom.app W =
      toOrdinary φ (a := z₀) («X» := X) ((output R).app Z) ≫ DerivedCategory.Q.map (coeff e) := by
  have hs : IsLimitCone (sourceCone) :=
    preserves_totalization φ Z W e h _ (over_at (RelativeTower.universal R).over Z)
      ((RelativeTower.universal R).isLimit_at Z)
  have ht : IsLimitCone (targetCone) := (RelativeTower.universal S).isLimit_at W
  apply (cancel_epi ((AlgebraScalar.underlyingIso φ).hom.app (z₀))).mp
  erw [toOrdinary, Category.assoc ((AlgebraScalar.underlyingIso φ).inv.app (z₀)),
    Iso.hom_inv_id_app_assoc, Category.assoc ((derived φ).functor.map _)]
  exact agreement φ Z W e h b hb h₀ w hs ht hw

end Agreement

/-! ## The discrete scalar formula at a single parameter -/

section Specialize

variable {D : Type 1} [Category.{0} D] (k : J ⥤ D)
  {F : D ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} S}
local notation "input" => nerveMap F ≫ d R ≫ extend φ
local notation "target" => nerveMap G ≫ d S
local notation "zC" => preArrow (nerveMap F) (coord R)
local notation "wC" => preArrow (nerveMap G) (coord S)
local notation "fC" => preArrow (nerveMap (F ⋙ und R)) (onComplexes φ)
local notation "fl" b:max => postArrow (U S) (homMk b) ≫ (wC)
local notation "fr" a:max => postArrow (modφ) (zC) ≫ (fC) ≫ M (Q S) (zeroMap a)

theorem specialize_left (jG : k ⋙ G = W₀)
    (b : Edge pt(input) pt(target)) (s₀ : Edge pt(Zdg) pt(Wdg))
    (h : Arrow.mk (homMk s₀) = Arrow.mk (preArrow (nerveMap k) (homMk b))) :
    Arrow.mk (preArrow (nerveMap k) (fl b)) = Arrow.mk (lz₀ s₀) := by
  have := (X₀).property
  have := TotalLoc.quasicategory_singleton S
  erw [preArrow_comp, ← post_pre, pre_pre]
  exact comp_mk (post_congr _ h.symm) (pre_along_eq (congrArg nerveMap jG) _)

theorem specialize_right (jF : k ⋙ F = Z₀)
    (a : Ordinary (R := CommRingCat.of R) («S» := CommRingCat.of S) φ F G)
    (e : lin ≅ W ⋙ mu S)
    (h : Arrow.mk (Functor.whiskerLeft k (zeroMap a)) = Arrow.mk (zeroLinear φ Z W e)) :
    Arrow.mk (preArrow (nerveMap k) (fr a)) = Arrow.mk (rz₀ e) := by
  have := TotalLoc.quasicategory_singleton R
  have := TotalLoc.quasicategory_singleton S
  have h' : (k ⋙ F) ⋙ und R = (Z₀) ⋙ und R := congrArg (· ⋙ und R) jF
  erw [preArrow_comp, preArrow_comp (nerveMap k) (fC) _]
  refine comp_mk ?_ (comp_mk ?_ ?_)
  · erw [← post_pre, pre_pre]
    exact post_congr _ (pre_along_eq (congrArg nerveMap jF) _)
  · erw [pre_pre]
    exact pre_along_eq (congrArg nerveMap h') _
  · exact (congrArg Arrow.mk (pre_stage (Q S) k (zeroMap a))).trans (stage_mk _ h)

end Specialize

end Masullo.Complete.EInfinity.CoherentNormalization
