module

public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Precision
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Towers
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Totals_Imports

/-!
# Comparing totalizations across restriction of scalars

Use the two inclusions into the ordinal sum to compare the algebra totals.
The comparison of simplex cochains detects weak equivalences of the maps
in the resulting zigzag. It is only needed for this additive test.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Totals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Higher Higher.IAlgebra Higher.Weighted
  Masullo.ADII.Scholze Masullo.ADII.Hab
open scoped Simplicial

local notation "Δ" => SimplexCategory
local notation "Ch(" R ")" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "S(" R ")" => total (simplexChains R)
local notation "rwF(" F ")" => Functor.obj (Functor.whiskeringRight Δ _ _) F
local notation "weak(" U ")" => MorphismProperty.inverseImage (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) U

section
variable {R R' : Type} [CommRing R] [CommRing R'] (r : R →+* R')
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars r) (ComplexShape.up ℤ)
variable (X : Δ ⥤ Ch(R'))

private def project (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q) :
    (((L).obj ((S(R')).obj X)).X n) →ₗ[R] ((X ⋙ L).obj ⦋p⦌).X q :=
  ((ModuleCat.restrictScalars r).map (ModuleCat.ofHom (singletonComponent X n p q h))).hom

private def changeAt (n : ℤ) :
    ((L).obj ((S(R')).obj X)).X n ⟶ ((S(R)).obj (X ⋙ L)).X n :=
  ModuleCat.homEquiv.symm (singletonLift (M := ((L).obj ((S(R')).obj X)).X n) (X ⋙ L) n (project r X n))

private theorem component (n : ℤ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q)
    (z : ((L).obj ((S(R')).obj X)).X n) :
    singletonComponent (X ⋙ L) n p q h (changeAt r X n z) =
      singletonComponent X n p q h z :=
  singletonComponent_lift (M := ((L).obj ((S(R')).obj X)).X n) (X ⋙ L) n (project r X n) p q h z

private theorem coface (p : ℕ) (q : ℤ) (x : ((X ⋙ L).obj ⦋p⦌).X q) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (X ⋙ L) p).f q x =
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD X p).f q x :=
  (alternatingCoface_d_apply (X ⋙ L) p q x).trans (alternatingCoface_d_apply X p q x).symm

private theorem point_d (n m : ℤ) (hnm : n + 1 = m) (p : ℕ) (q : ℤ)
    (h : -(p : ℤ) + m = q) (z : ((L).obj ((S(R')).obj X)).X n) :
    singletonComponent (X ⋙ L) m p q h (((S(R)).obj (X ⋙ L)).d n m (changeAt r X n z)) =
      singletonComponent X m p q h (((S(R')).obj X).d n m z) := by
  cases p with
  | zero =>
    obtain rfl : q = m := by omega
    erw [singletonComponent_d_zero _ _ _ hnm, singletonComponent_d_zero X _ _ hnm]
    exact congrArg ((X.obj ⦋0⦌).d n q) (component r X n 0 n (by omega) z)
  | succ p =>
    erw [singletonComponent_d_succ _ n m hnm p (q-1) q (by omega) (by omega),
      singletonComponent_d_succ X n m hnm p (q-1) q (by omega) (by omega),
      coface r X p q]
    have e := component r X n (p+1) (q-1) (by omega) z
    have e' := component r X n p q (by omega) z
    exact congrArg₂ (· + ·) (congrArg ((X.obj ⦋p+1⦌).d (q-1) q) e)
      (congrArg (fun x => m.negOnePow •
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD X p).f q x) e')

private def changeMap : (L).obj ((S(R')).obj X) ⟶ (S(R)).obj (X ⋙ L) where
  f := changeAt r X
  comm' n m hnm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply singleton_ext
    intro p
    exact (point_d r X n m hnm p (m-p) (by omega) z).trans
      (component r X m p (m-p) (by omega) _).symm

private theorem at_iso (n : ℤ) : IsIso ((changeMap r X).f n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro z w h
    apply singleton_ext X
    intro p
    exact (component r X n p (n-p) (by omega) z).symm.trans
      ((congrArg (singletonComponent (X ⋙ L) n p (n-p) (by omega)) h).trans
        (component r X n p (n-p) (by omega) w))
  · intro z
    let u (p : ℕ) : (X.obj ⦋p⦌).X (n-p) := singletonComponent (X ⋙ L) n p (n-p) (by omega) z
    refine ⟨(singletonFamilyEquiv X n).symm u, ?_⟩
    apply singleton_ext
    intro p
    exact (component r X n p (n-p) (by omega) _).trans (singletonComponent_family_symm X n u p)

private theorem restrict_weak {Y : Δ ⥤ Ch(R')} (f : X ⟶ Y) (hf : QuasiIso ((S(R')).map f)) :
    QuasiIso ((S(R)).map (Functor.whiskerRight f (L))) := by
  have h : (L).map ((S(R')).map f) ≫ changeMap r Y =
      changeMap r X ≫ (S(R)).map (Functor.whiskerRight f (L)) := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply singleton_ext
    intro p
    let q := n - (p : ℤ)
    have a := component r X n p q (by omega) z
    have b := component r Y n p q (by omega) (((S(R')).map f).f n z)
    refine b.trans ((singletonComponent_map f n p q (by omega) z).trans ?_)
    refine Eq.trans ?_ (singletonComponent_map (Functor.whiskerRight f (L))
      n p q (by omega) (changeAt r X n z)).symm
    exact congrArg ((f.app ⦋p⦌).f q) a.symm
  have := at_iso r X
  have := at_iso r Y
  have := HomologicalComplex.Hom.isIso_of_components (changeMap r X)
  have := HomologicalComplex.Hom.isIso_of_components (changeMap r Y)
  rw [← quasiIso_iff_comp_left (changeMap r X), ← h, quasiIso_iff_comp_right]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

end

section
variable {C : Type 1} [Category.{1} C] {R : Type} [CommRing R] {U : C ⥤ Ch(R)}

private structure Model (U : C ⥤ Ch(R)) where
  T : (Δ ⥤ C) ⥤ C
  η : 𝟭 C ⟶ Functor.const Δ ⋙ T
  unit : ∀ A, QuasiIso (U.map (η.app A))
  cmp : T ⋙ U ⟶ rwF(U) ⋙ S(R)
  weak : ∀ X, QuasiIso (cmp.app X)

variable (M : Model U)

private theorem detect {X Y : Δ ⥤ C} (f : X ⟶ Y) :
    QuasiIso (U.map (M.T.map f)) ↔ QuasiIso ((S(R)).map (Functor.whiskerRight f U)) := by
  have := M.weak X
  have := M.weak Y
  rw [← quasiIso_iff_comp_right _ (M.cmp.app Y)]
  erw [M.cmp.naturality f, quasiIso_iff_comp_left]
  rfl

private theorem invariant {X Y : Δ ⥤ C} (f : X ⟶ Y) (hf : ∀ i, QuasiIso (U.map (f.app i))) :
    QuasiIso (U.map (M.T.map f)) :=
  (detect M f).mpr (quasiIso_total_map _ _ hf)

private theorem front (X : Δ ⥤ C) (m : Δ) : QuasiIso (U.map (M.T.map (frontRow X m))) := by
  rw [detect]
  have e : Functor.whiskerRight (frontRow X m) U =
      (Functor.constComp Δ (X.obj m) U).hom ≫ frontRow (X ⋙ U) m := by
    apply NatTrans.ext
    funext n
    erw [Functor.whiskerRight_app, frontRow_app, NatTrans.comp_app, frontRow_app]
    exact (Category.id_comp (U.map (X.map (firstBlock m n)))).symm
  rw [e, Functor.map_comp, quasiIso_iff_comp_left]
  refine quasiIso_total_map_of_alternatingHomotopy (frontRow (X ⋙ U) m) (frontRowRetraction (X ⋙ U) m) ?_
    (frontRowHomotopy (X ⋙ U) m)
  rw [frontRow_retraction_alternating]

private theorem back (X : Δ ⥤ C) (m : Δ) : QuasiIso (U.map (M.T.map (backColumn X m))) := by
  rw [detect]
  have e : Functor.whiskerRight (backColumn X m) U =
      (Functor.constComp Δ (X.obj m) U).hom ≫ backColumn (X ⋙ U) m := by
    apply NatTrans.ext
    funext n
    erw [Functor.whiskerRight_app, backColumn_app, NatTrans.comp_app, backColumn_app]
    exact (Category.id_comp (U.map (X.map (secondBlock n m)))).symm
  rw [e, Functor.map_comp, quasiIso_iff_comp_left]
  refine quasiIso_total_map_of_alternatingHomotopy (backColumn (X ⋙ U) m) (backColumnRetraction (X ⋙ U) m) ?_
    (backColumnHomotopy (X ⋙ U) m)
  rw [backColumn_retraction_alternating]

private theorem iterated {X Y : Δ ⥤ Δ ⥤ C} (f : X ⟶ Y) :
    QuasiIso (U.map (M.T.map (Functor.whiskerRight f M.T))) ↔
    QuasiIso ((S(R)).map (Functor.whiskerRight (Functor.whiskerRight f rwF(U)) S(R))) := by
  let w := (Functor.whiskeringRight Δ _ _).map M.cmp
  have h (Z : Δ ⥤ Δ ⥤ C) : QuasiIso ((S(R)).map (w.app Z)) :=
    quasiIso_total_map _ _ fun _ => M.weak _
  have := h X
  have := h Y
  rw [detect, ← quasiIso_iff_comp_right _ ((S(R)).map (w.app Y))]
  erw [← (S(R)).map_comp, w.naturality, (S(R)).map_comp, quasiIso_iff_comp_left]
  rfl

private theorem swap {X Y : Δ ⥤ Δ ⥤ C} (f : X ⟶ Y)
    (h : QuasiIso (U.map (M.T.map (Functor.whiskerRight ((flipFunctor _ _ _).map f) M.T)))) :
    QuasiIso (U.map (M.T.map (Functor.whiskerRight f M.T))) :=
  (iterated M f).mpr (quasiIso_total_of_flip _ _ ((iterated M _).mp h))

private theorem computes {J : Type 1} [Category.{0} J] (X : J ⥤ Δ ⥤ C) :
    IsHomotopyLimit (diagramEquivalences weak(U) J) X.flip (X ⋙ M.T) :=
  limit_family_of_ordinalSum M.T weak(U) (fun f hf => invariant M f hf)
    M.η M.unit (front M) (back M) (fun f h => swap M f h) X

end

-- The ordinal-sum cospan from Totalization.Core, keeping its two legs
-- available for the change of coefficients.
section
variable {C : Type 1} [Category.{1} C]
variable (T : (Δ ⥤ C) ⥤ C)

/-- Resolve a diagram X at m by totalizing n ↦ X([m] + [n]), with ordinal sum. -/
private def sumResolution : (Δ ⥤ C) ⥤ Δ ⥤ C :=
  Functor.whiskeringRight Δ Δ C ⋙ (Functor.whiskeringLeft _ _ _).obj ordinalSum ⋙
    (Functor.whiskeringRight Δ _ _).obj T

private def fromDiagram (η : 𝟭 C ⟶ Functor.const Δ ⋙ T) :
    𝟭 _ ⟶ sumResolution T where
  app X := {
    app := fun m => η.app (X.obj m) ≫ T.map (frontRow X m)
    naturality := fun m n f => by
      let g := (Functor.whiskeringRight Δ _ _).obj X
      have h : (Functor.const Δ).map (X.map f) ≫ frontRow X n =
          frontRow X m ≫ g.map (ordinalSum.map f) := by
        apply NatTrans.ext
        funext k
        rw [NatTrans.comp_app, NatTrans.comp_app, frontRow_app, frontRow_app]
        change X.map f ≫ X.map (firstBlock n k) = X.map (firstBlock m k) ≫ X.map ((ordinalSum.map f).app k)
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (by simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
          (firstBlock_map f (𝟙 k)).symm)
      change X.map f ≫ η.app _ ≫ _ = (_ ≫ _) ≫ T.map (g.map (ordinalSum.map f))
      have hη := η.naturality (X.map f)
      rw [Functor.id_map, Functor.comp_map] at hη
      rw [← Category.assoc, hη, Category.assoc, ← T.map_comp, h,
        T.map_comp, Category.assoc] }
  naturality X Y f := by
    apply NatTrans.ext
    funext m
    let g := Functor.whiskerLeft (ordinalSum.obj m) f
    have h : (Functor.const Δ).map (f.app m) ≫ frontRow Y m =
        frontRow X m ≫ g := by
      apply NatTrans.ext
      funext n
      rw [NatTrans.comp_app, NatTrans.comp_app, frontRow_app, frontRow_app]
      exact (f.naturality (firstBlock m n)).symm
    change f.app m ≫ η.app _ ≫ _ = (_ ≫ _) ≫ T.map g
    have hη := η.naturality (f.app m)
    rw [Functor.id_map, Functor.comp_map] at hη
    rw [← Category.assoc, hη, Category.assoc, ← T.map_comp, h,
      T.map_comp, Category.assoc]

private def secondInclusion (X : Δ ⥤ C) :
    (Functor.const Δ).obj X ⟶ ordinalSum ⋙ (Functor.whiskeringRight _ _ _).obj X where
  app m := {
    app := fun n => X.map (secondBlock m n)
    naturality := fun n n' f => by
      change X.map f ≫ X.map (secondBlock m n') = X.map (secondBlock m n) ≫ X.map ((ordinalSum.obj m).map f)
      rw [← X.map_comp, ← X.map_comp]
      exact congrArg X.map (by simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
        (secondBlock_map (𝟙 m) f).symm) }
  naturality m m' f := by
    apply NatTrans.ext
    funext n
    change 𝟙 (X.obj n) ≫ X.map (secondBlock m' n) = X.map (secondBlock m n) ≫ X.map ((ordinalSum.map f).app n)
    rw [Category.id_comp, ← X.map_comp]
    exact congrArg X.map (by simpa only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] using
      (secondBlock_map f (𝟙 n)).symm)

private def fromTotal : T ⋙ Functor.const Δ ⟶ sumResolution T where
  app X := (Functor.constComp Δ X T).inv ≫ Functor.whiskerRight (secondInclusion X) T
  naturality X Y f := by
    apply NatTrans.ext
    funext m
    change T.map f ≫ 𝟙 _ ≫ T.map ((secondInclusion Y).app m) =
      (𝟙 _ ≫ T.map ((secondInclusion X).app m)) ≫ T.map (Functor.whiskerLeft (ordinalSum.obj m) f)
    rw [Category.id_comp, Category.id_comp]
    rw [← T.map_comp, ← T.map_comp]
    apply congrArg T.map
    apply NatTrans.ext
    funext n
    exact (f.naturality (secondBlock m n)).symm

end

section
variable {C : Type 1} [Category.{1} C] {R : Type} [CommRing R] {U : C ⥤ Ch(R)}
  (M : Model U)

private theorem left_weak (X : Δ ⥤ C) :
    QuasiIso (U.map (M.T.map ((fromTotal M.T).app X))) := by
  change QuasiIso (U.map (M.T.map ((Functor.constComp Δ X M.T).inv ≫
    Functor.whiskerRight (secondInclusion X) M.T)))
  rw [M.T.map_comp, U.map_comp, quasiIso_iff_comp_left]
  apply swap M
  apply invariant M
  intro n
  have e : ((flipFunctor _ _ _).map (secondInclusion X)).app n = backColumn X n := by
    apply NatTrans.ext
    funext m
    exact (backColumn_app X m n).symm
  rw [Functor.whiskerRight_app, e]
  exact back M X n

private theorem right_weak (X : Δ ⥤ C) (m : Δ) :
    QuasiIso (U.map (((fromDiagram M.T M.η).app X).app m)) := by
  change QuasiIso (U.map (M.η.app _ ≫ M.T.map (frontRow X m)))
  rw [U.map_comp]
  exact quasiIso_comp _ _ (hφ := M.unit _) (hφ' := front M X m)

private theorem unique {D : Type*} [Category* D] {J : Type*} [Category* J]
    (W : MorphismProperty D) {H : J ⥤ D} {X Y : D}
    (hX : IsHomotopyLimit W H X) (hY : IsHomotopyLimit W H Y) :
    Nonempty (W.Q.obj X ≅ W.Q.obj Y) := by
  obtain ⟨c, hc⟩ := hX
  obtain ⟨d, hd⟩ := hY
  obtain ⟨f, hf⟩ := (hd X).surjective c
  obtain ⟨g, hg⟩ := (hc Y).surjective d
  refine ⟨⟨f, g, (hc X).injective ?_, (hd Y).injective ?_⟩⟩
  · dsimp only at hf hg ⊢
    rw [Functor.map_comp, Category.assoc, hg, hf, CategoryTheory.Functor.map_id, Category.id_comp]
  · dsimp only at hf hg ⊢
    rw [Functor.map_comp, Category.assoc, hf, hg, CategoryTheory.Functor.map_id, Category.id_comp]

private def pushIso {D E : Type*} [Category* D] [Category* E] {W : MorphismProperty D}
    {V : MorphismProperty E} (F : D ⥤ E) (h : W ≤ V.inverseImage F) {X Y : D}
    (i : W.Q.obj X ≅ W.Q.obj Y) : V.Q.obj (F.obj X) ≅ V.Q.obj (F.obj Y) :=
  let hF : W.IsInvertedBy (F ⋙ V.Q) := fun _ _ g hg => V.Q_inverts _ (h g hg)
  let e := eqToIso (Localization.Construction.fac _ hF)
  (e.app X).symm ≪≫ (Localization.Construction.lift _ hF).mapIso i ≪≫ e.app Y

end

section
variable {R R' : Type} [CommRing R] [CommRing R'] {C D : Type 1} [Category.{1} C] [Category.{1} D]
  {U : C ⥤ Ch(R')} {V : D ⥤ Ch(R)} (M : Model U) (N : Model V)
  (r : R →+* R') (F : C ⥤ D)
local notation "L" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars r) (ComplexShape.up ℤ)

private theorem whisker_weak (h : F ⋙ V = U ⋙ L) {X Y : Δ ⥤ C} (f : X ⟶ Y)
    (hf : QuasiIso (U.map (M.T.map f))) :
    QuasiIso (V.map (N.T.map (Functor.whiskerRight f F))) := by
  rw [detect]
  change QuasiIso ((S(R)).map (Functor.whiskerRight f (F ⋙ V)))
  rw [h]
  exact restrict_weak r _ _ ((detect M _).mp hf)

private theorem weak_F (h : F ⋙ V = U ⋙ L) {X Y : C} (f : X ⟶ Y) (hf : QuasiIso (U.map f)) :
    QuasiIso (V.map (F.map f)) := by
  let e := eqToIso h
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).mpr
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

variable {J : Type 1} [Category.{0} J]
local notation "W" => diagramEquivalences weak(V) J

private theorem compare (h : F ⋙ V = U ⋙ L) (X : J ⥤ Δ ⥤ C) :
    Nonempty ((W).Q.obj (X ⋙ rwF(F) ⋙ N.T) ≅ (W).Q.obj (X ⋙ M.T ⋙ F)) := by
  let G := rwF(F) ⋙ N.T
  let a := Functor.whiskerLeft X (Functor.whiskerRight (fromDiagram M.T M.η) G)
  let b := Functor.whiskerLeft X (Functor.whiskerRight (fromTotal M.T) G)
  let c := Functor.whiskerLeft (X ⋙ M.T ⋙ F) N.η
  have ha : W a := fun j => invariant N (Functor.whiskerRight _ F) (fun m =>
    weak_F r F h _ (right_weak M (X.obj j) m))
  have hb : W b := fun j => whisker_weak M N r F h _ (left_weak M (X.obj j))
  have hc : W c := fun j => N.unit _
  have := (W).Q_inverts a ha
  have := (W).Q_inverts b hb
  have := (W).Q_inverts c hc
  refine ⟨asIso ((W).Q.map a) ≪≫ (asIso ((W).Q.map b)).symm ≪≫ ?_⟩
  let i : (X ⋙ (M.T ⋙ Functor.const Δ) ⋙ rwF(F)) ≅
      ((X ⋙ M.T ⋙ F) ⋙ Functor.const Δ) := NatIso.ofComponents
    (fun j => Functor.constComp Δ (M.T.obj (X.obj j)) F) (by
      intro i j g
      apply NatTrans.ext
      funext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact (W).Q.mapIso (Functor.isoWhiskerRight i N.T) ≪≫ (asIso ((W).Q.map c)).symm

end

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro

private def integral (E : Comparison.Resolution Sh) : Model underlying := by
  let e₀ : presentation.functor ⋙ Functor.const Δ ≅
      Functor.const Δ ⋙ rwF(presentation.functor) :=
    NatIso.ofComponents (fun A => (Functor.constComp Δ A presentation.functor).symm)
      (by
        intro A B f
        apply NatTrans.ext
        funext a
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let T := rwF(presentation.functor) ⋙ E.S ⋙ presentation.inverse
  let e₁ := Functor.isoWhiskerRight e₀ (E.S ⋙ presentation.inverse)
  let η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ T :=
    presentation.unitIso.hom ≫ Functor.whiskerRight
      (Functor.whiskerLeft presentation.functor E.η) presentation.inverse ≫ e₁.hom
  let e := Functor.isoWhiskerRight presentation.counitIso (ChainAlgebra.evaluation (CommRingCat.of Sh))
  let cmp : T ⋙ underlying ⟶ rwF(underlying) ⋙ S(Sh) :=
    (Functor.isoWhiskerLeft (rwF(presentation.functor) ⋙ E.S) e).hom ≫
      Functor.whiskerLeft rwF(presentation.functor) E.compare
  refine ⟨T, η, ?_, cmp, ?_⟩
  · intro A
    let f := E.η.app (presentation.functor.obj A)
    change QuasiIso (underlying.map (presentation.unitIso.hom.app A ≫
      presentation.inverse.map f ≫ e₁.hom.app A))
    rw [Functor.map_comp, quasiIso_iff_comp_left, Functor.map_comp, quasiIso_iff_comp_right]
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
      (e.hom.naturality f).symm)).mpr (E.weak_unit _)
  · intro X
    exact quasiIso_comp (e.hom.app _) _ (hφ' := E.weak_compare _)

private def habiro (E : Comparison.Resolution Habiro) : Model (Ev) :=
  ⟨E.S, E.η, E.weak_unit, E.compare, E.weak_compare⟩

section
variable {J : Type 1} [Category.{0} J]
local notation "W" => diagramEquivalences (WH) J
local notation "Coeff" => RelativeTotal.restrictAlgebras taylor

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Restricting an integral
algebra totalization and totalizing the restricted algebras give isomorphic
objects in the localization of the category of families. -/
public theorem family {P : DiscreteModel} (T : Totalization P) (F : IAlgebra ⥤ CA)
    (h : F ⋙ (Ev) = underlying ⋙ (ModuleCat.restrictScalars taylor).mapHomologicalComplex
      (ComplexShape.up ℤ))
    (e : (Coeff) ⋙ (RelativeAlgebra.discrete Habiro).embed ≅ P.embed ⋙ F)
    (X : J ⥤ Δ ⥤ CommAlgCat.{0} Sh) :
    Nonempty ((W).Q.obj ((X ⋙ rwF(Coeff)) ⋙ RelativeAlgebra.functor Habiro) ≅
      (W).Q.obj ((X ⋙ T.total) ⋙ F)) := by
  obtain ⟨A⟩ := Comparison.resolution_exists Sh
  obtain ⟨B⟩ := Comparison.resolution_exists Habiro
  let M := integral A
  let N := habiro B
  let Y := X ⋙ rwF(P.embed)
  let Z := X ⋙ rwF(Coeff) ⋙ rwF((RelativeAlgebra.discrete Habiro).embed)
  obtain ⟨i⟩ := unique (diagramEquivalences weakEquivalences J) (computes M Y) (T.limit_family J X)
  obtain ⟨j⟩ := unique (W) (RelativeAlgebra.limit_family Habiro (X ⋙ rwF(Coeff))) (computes N Z)
  obtain ⟨k⟩ := compare M N taylor F h Y
  let t : Z ≅ Y ⋙ rwF(F) :=
    Functor.isoWhiskerLeft X ((Functor.whiskeringRight Δ _ _).mapIso e)
  let r := (Functor.whiskeringRight J _ _).obj F
  have hr : diagramEquivalences weakEquivalences J ≤ (W).inverseImage r :=
    fun _ _ f hf x => weak_F taylor F h _ (hf x)
  exact ⟨j ≪≫ (W).Q.mapIso (Functor.isoWhiskerRight t N.T) ≪≫ k ≪≫ pushIso r hr i⟩

end
end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Totals
