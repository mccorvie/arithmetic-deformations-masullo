module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Descent_Imports

/-! The faithfully flat descent in the proof of Complete III.4.4.1.1, p. 337.
A cosimplicial algebra obtained by adjoining a cover independently at every vertex
has the same cohomology as the algebra before adjoining the cover. The comparison
is the inclusion, so the normalized bar representatives retain their images. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Simplicial SSet
open Masullo.ADII.Scholze
open scoped TensorProduct Simplicial ChangeOfRings

section SplitCover
variable {T : Type} [CommRing T]
variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} T}
variable (i : X ⟶ Y) (V : CommAlgCat.{0} T)

/-- The cofan expressing a simplex as the chart algebra and one copy of the vertex
algebra for every vertex. Its colimit property says that the algebra is the corresponding
tensor product over the chart. -/
@[expose] def htVertexCofan
    (vertex : ∀ n : SimplexCategory, Fin (n.len + 1) → (V ⟶ Y.obj n))
    (n : SimplexCategory) :
    Cofan (fun j : Option (Fin (n.len + 1)) => j.elim (X.obj n) (fun _ => V)) :=
  Cofan.mk (Y.obj n) (fun j => match j with
    | none => i.app n
    | some k => vertex n k)

-- Each degree is a coproduct of the bar algebra and one copy of the vertex algebra per vertex.
private theorem htSplitCover
    (vertex : ∀ n : SimplexCategory, Fin (n.len + 1) → (V ⟶ Y.obj n))
    (hc : ∀ n, IsColimit (htVertexCofan i V vertex n))
    (hn : ∀ {n m : SimplexCategory} (f : n ⟶ m) (j : Fin (n.len + 1)),
      vertex n j ≫ Y.map f = vertex m (f.toOrderHom j))
    (s : V ⟶ CommAlgCat.of T T) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{0} T)).map
      (Functor.whiskerRight i (forget₂ (CommAlgCat.{0} T) (AlgCat.{0} T) ⋙
        forget₂ (AlgCat.{0} T) (ModuleCat.{0} T)))) := by
  let r₀ (n : SimplexCategory) : V ⟶ X.obj n :=
    s ≫ CommAlgCat.ofHom (Algebra.ofId T (X.obj n))
  have hr₀ {n m : SimplexCategory} (f : n ⟶ m) :
      r₀ n ≫ X.map f = r₀ m := by
    apply CommAlgCat.hom_ext
    ext a
    exact (X.map f).hom.commutes _
  let rApp (n : SimplexCategory) : Y.obj n ⟶ X.obj n :=
    Cofan.IsColimit.desc (hc n) (fun j => match j with
      | none => 𝟙 _
      | some _ => r₀ n)
  have hi (n : SimplexCategory) : i.app n ≫ rApp n = 𝟙 _ := Cofan.IsColimit.fac (hc n) _ none
  have hv (n : SimplexCategory) (j : Fin (n.len + 1)) :
      vertex n j ≫ rApp n = r₀ n := Cofan.IsColimit.fac (hc n) _ (some j)
  let r : Y ⟶ X :=
    { app := rApp
      naturality := by
        intro n m f
        apply Cofan.IsColimit.hom_ext (hc n) _ _
        intro j
        cases j with
        | none =>
          change i.app n ≫ Y.map f ≫ rApp m = i.app n ≫ rApp n ≫ X.map f
          rw [← i.naturality_assoc, hi, ← Category.assoc, hi, Category.id_comp, Category.comp_id]
        | some j =>
          change vertex n j ≫ Y.map f ≫ rApp m = vertex n j ≫ rApp n ≫ X.map f
          rw [← Category.assoc, hn, hv, ← Category.assoc, hv, hr₀] }
  let H (n : SimplexCategory) (α : (Δ[1] : SSet.{0}).obj (op n)) : Y.obj n ⟶ Y.obj n :=
    Cofan.IsColimit.desc (hc n) (fun j => match j with
      | none => i.app n
      | some k => ![r₀ n ≫ i.app n, vertex n k] ((stdSimplex.objEquiv α).toOrderHom k))
  have hI (n : SimplexCategory) (α : (Δ[1] : SSet.{0}).obj (op n)) :
      i.app n ≫ H n α = i.app n := Cofan.IsColimit.fac (hc n) _ none
  have hV (n : SimplexCategory) (α : (Δ[1] : SSet.{0}).obj (op n)) (k : Fin (n.len+1)) :
      vertex n k ≫ H n α = ![r₀ n ≫ i.app n, vertex n k]
        ((stdSimplex.objEquiv α).toOrderHom k) := Cofan.IsColimit.fac (hc n) _ (some k)
  have hnat {n m : SimplexCategory} (f : n ⟶ m) (α : (Δ[1] : SSet.{0}).obj (op m)) :
      Y.map f ≫ H m α = H n ((Δ[1] : SSet.{0}).map f.op α) ≫ Y.map f := by
    apply Cofan.IsColimit.hom_ext (hc n) _ _
    intro j
    cases j with
    | none =>
      change i.app n ≫ Y.map f ≫ H m α = i.app n ≫ H n _ ≫ Y.map f
      rw [← i.naturality_assoc, hI, ← Category.assoc, hI, i.naturality]
    | some k =>
      change vertex n k ≫ Y.map f ≫ H m α = vertex n k ≫ H n _ ≫ Y.map f
      rw [← Category.assoc, hn, hV, ← Category.assoc, hV]
      change ![r₀ m ≫ i.app m, vertex m (f.toOrderHom k)]
          ((stdSimplex.objEquiv α).toOrderHom (f.toOrderHom k)) =
        ![r₀ n ≫ i.app n, vertex n k]
          ((stdSimplex.objEquiv α).toOrderHom (f.toOrderHom k)) ≫ Y.map f
      generalize (stdSimplex.objEquiv α).toOrderHom (f.toOrderHom k) = a
      fin_cases a
      · change r₀ m ≫ i.app m = (r₀ n ≫ i.app n) ≫ Y.map f
        calc
          r₀ m ≫ i.app m = (r₀ n ≫ X.map f) ≫ i.app m :=
            congrArg (· ≫ i.app m) (hr₀ f).symm
          _ = r₀ n ≫ (X.map f ≫ i.app m) := Category.assoc _ _ _
          _ = r₀ n ≫ (i.app n ≫ Y.map f) := congrArg (r₀ n ≫ ·) (i.naturality f)
          _ = _ := (Category.assoc _ _ _).symm
      · exact (hn f k).symm
  have hzero (n : SimplexCategory) :
      H n (stdSimplex.const 1 0 (op n)) = (r ≫ i).app n := by
    apply Cofan.IsColimit.hom_ext (hc n) _ _
    intro j
    cases j with
    | none =>
      change i.app n ≫ H n _ = i.app n ≫ rApp n ≫ i.app n
      rw [hI, ← Category.assoc, hi, Category.id_comp]
    | some k =>
      change vertex n k ≫ H n _ = vertex n k ≫ rApp n ≫ i.app n
      rw [hV, ← Category.assoc, hv]
      rfl
  have hone (n : SimplexCategory) :
      H n (stdSimplex.const 1 1 (op n)) = 𝟙 (Y.obj n) := by
    apply Cofan.IsColimit.hom_ext (hc n) _ _
    intro j
    cases j with
    | none => exact (hI n _).trans (Category.comp_id _).symm
    | some k => exact (hV n _ k).trans (Category.comp_id _).symm
  let G := forget₂ (CommAlgCat.{0} T) (AlgCat.{0} T) ⋙ forget₂ (AlgCat.{0} T) (ModuleCat.{0} T)
  let I := Functor.whiskerRight i G
  let R := Functor.whiskerRight r G
  have hIR : I ≫ R = 𝟙 _ := by
    apply NatTrans.ext
    funext n
    exact (G.map_comp _ _).symm.trans ((congrArg G.map (hi n)).trans (G.map_id _))
  have hEquiv := homotopyEquivalences_alternatingCofaceMapComplex_map (a := I)
    ⟨R, hIR ▸ Relation.EqvGen.refl _, Relation.EqvGen.rel _ _ ?_⟩
  · obtain ⟨e, he⟩ := hEquiv
    exact he ▸ e.quasiIso_hom
  · refine ⟨fun n α => G.map (H n α), fun ⦃n m⦄ f α => ?_, fun n => ?_, fun n => ?_⟩
    · exact (G.map_comp _ _).symm.trans ((congrArg G.map (hnat f α)).trans (G.map_comp _ _))
    · change G.map (H n _) = G.map (r.app n) ≫ G.map (i.app n)
      rw [hzero, NatTrans.comp_app, G.map_comp]
    · change G.map (H n _) = 𝟙 _
      rw [hone, G.map_id]
end SplitCover

section BaseChangeAlgebras
variable (T S : Type) [CommRing T] [CommRing S] [Algebra T S]

/-- Extension of commutative algebras by tensor product. The local functor avoids
the conflicting scalar-restriction declarations in the pinned dependency graph. -/
@[expose] def htAlgebraBaseChange : CommAlgCat.{0} T ⥤ CommAlgCat.{0} S where
  obj A := CommAlgCat.of S (S ⊗[T] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f.hom)
  map_id A := by ext; simp
  map_comp f g := by ext; simp

-- The Hom equivalence of tensor base change, specialized to a target S-algebra.
private def htExtendHomEquiv (A : CommAlgCat.{0} T) (Z : CommAlgCat.{0} S) :
    letI : Algebra T Z := Algebra.compHom Z (algebraMap T S)
    ((htAlgebraBaseChange T S).obj A ⟶ Z) ≃ (A ⟶ CommAlgCat.of T Z) :=
  let : Algebra T Z := Algebra.compHom Z (algebraMap T S)
  have : IsScalarTower T S Z := .of_algebraMap_eq' rfl
  (ConcreteCategory.homEquiv (C := CommAlgCat S)
    (X := (htAlgebraBaseChange T S).obj A) (Y := Z)).trans
    ((Algebra.TensorProduct.liftEquivRight T S A Z).symm.trans
      (ConcreteCategory.homEquiv (C := CommAlgCat T)
        (X := A) (Y := CommAlgCat.of T Z)).symm)

private theorem htExtendHomEquiv_naturality {A B : CommAlgCat.{0} T} {Z : CommAlgCat.{0} S}
    (f : A ⟶ B) (g : (htAlgebraBaseChange T S).obj B ⟶ Z) :
    htExtendHomEquiv T S A Z ((htAlgebraBaseChange T S).map f ≫ g) =
      f ≫ htExtendHomEquiv T S B Z g := by
  apply CommAlgCat.hom_ext
  ext a
  change g.hom ((Algebra.TensorProduct.map (AlgHom.id S S) f.hom) (1 ⊗ₜ[T] a)) =
    g.hom (1 ⊗ₜ[T] f.hom a)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

private theorem htExtendCofan {J : Type} {P : J → CommAlgCat.{0} T}
    (c : Cofan P) (hc : IsColimit c) :
    Nonempty (IsColimit (Cofan.mk ((htAlgebraBaseChange T S).obj c.pt)
      (fun j => (htAlgebraBaseChange T S).map (c.inj j)))) := by
  let F := htAlgebraBaseChange T S
  refine ⟨Cofan.IsColimit.mk _ (fun s => (htExtendHomEquiv T S c.pt s.pt).symm
    (Cofan.IsColimit.desc hc (fun j => htExtendHomEquiv T S (P j) s.pt (s.inj j)))) ?_ ?_⟩
  · intro s j
    apply (htExtendHomEquiv T S (P j) s.pt).injective
    change htExtendHomEquiv T S (P j) s.pt (F.map (c.inj j) ≫ _) = _
    rw [htExtendHomEquiv_naturality, Equiv.apply_symm_apply]
    exact Cofan.IsColimit.fac hc _ _
  · intro s m hm
    apply (htExtendHomEquiv T S c.pt s.pt).injective
    rw [Equiv.apply_symm_apply]
    apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [← htExtendHomEquiv_naturality, Cofan.IsColimit.fac]
    exact congrArg (htExtendHomEquiv T S (P j) s.pt) (hm j)

-- The scalar-structure comparison follows TauCeti.Algebra.Category.ModuleCat.ChangeOfRings,
-- extendScalarsAlgebraMapIso. Its local proof avoids importing the colliding module.
private def htModuleTensorIso (M : ModuleCat.{0} T) :
    (ModuleCat.extendScalars (algebraMap T S)).obj M ≅ ModuleCat.of S (S ⊗[T] M) :=
  let E := (ModuleCat.restrictScalars (algebraMap T S)).obj (ModuleCat.of S S)
  have : IsScalarTower T S E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : E ≃ₗ[S] S := LinearEquiv.refl S S
  let e := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl T M)
  e.toModuleIso

private theorem htModuleTensorIso_inv_naturality {M N : ModuleCat.{0} T} (f : M ⟶ N) :
    ModuleCat.ofHom (f.hom.baseChange S) ≫ (htModuleTensorIso T S N).inv =
      (htModuleTensorIso T S M).inv ≫ (ModuleCat.extendScalars (algebraMap T S)).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private def htExtendUnderlying :
    RelativeAlgebra.underlying T ⋙ ModuleCat.extendScalars (algebraMap T S) ≅
      htAlgebraBaseChange T S ⋙ RelativeAlgebra.underlying S :=
  (NatIso.ofComponents (fun A => (htModuleTensorIso T S ((RelativeAlgebra.underlying T).obj A)).symm)
    (fun f => htModuleTensorIso_inv_naturality T S ((RelativeAlgebra.underlying T).map f))).symm

end BaseChangeAlgebras

section MapAlternating

-- Degreewise identity, as in the private mapAlt of PartII/Chapter2/Globalisation/Normalization.
private def htAlternatingMapIso {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
    (F : V ⥤ W) [F.Additive] (L : SimplexCategory ⥤ V) :
    (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex V).obj L) ≅
      (alternatingCofaceMapComplex W).obj (L ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    obtain rfl : i+1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ((alternatingCofaceMapComplex W).obj (L ⋙ F)).d _ _ =
      F.map (((alternatingCofaceMapComplex V).obj L).d _ _)
    refine (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (L ⋙ F)) i).trans ?_
    refine Eq.trans ?_ (congrArg F.map (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD L) i)).symm
    simp only [AlternatingCofaceMapComplex.objD, F.map_sum, F.map_zsmul]
    rfl)

end MapAlternating

section FaithfullyFlatCover

private def htCofanCongr {C J : Type*} [Category* C] {P Q : J → C}
    (e : P = Q) (c : Cofan P) (d : Cofan Q) (he : c.pt = d.pt)
    (h : ∀ j, c.inj j ≫ eqToHom he = eqToHom (congrFun e j) ≫ d.inj j)
    (hc : IsColimit c) : IsColimit d := by
  subst Q
  exact IsColimit.ofIsoColimit hc (Cofan.ext (eqToIso he) fun j => by
    rw [eqToIso.hom, h, eqToHom_refl, Category.id_comp])


variable {T : Type} [CommRing T]
variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} T}

-- Base change to the vertex algebra splits the cover.
/-- Paper: Complete Theorem III.4.4.1.1 (proof), p. 337. For a cosimplicial algebra
obtained by adjoining a faithfully flat vertex algebra independently at every vertex,
the inclusion of the original cosimplicial algebra is a quasi-isomorphism on alternating
cochains. After base change to the vertex algebra the cover splits. -/
theorem htVertexCoproduct_quasiIso
    (i : X ⟶ Y) (V : CommAlgCat.{0} T)
    (vertex : ∀ n : SimplexCategory, Fin (n.len + 1) → (V ⟶ Y.obj n))
    (hf : Module.FaithfullyFlat T V)
    (hc : ∀ n, Nonempty (IsColimit (htVertexCofan i V vertex n)))
    (hn : ∀ {n m : SimplexCategory} (f : n ⟶ m) (j : Fin (n.len + 1)),
      vertex n j ≫ Y.map f = vertex m (f.toOrderHom j)) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{0} T)).map
      (Functor.whiskerRight i (RelativeAlgebra.underlying T))) := by
  let F := htAlgebraBaseChange T V
  let G := ModuleCat.extendScalars (algebraMap T V)
  let i' := Functor.whiskerRight i F
  let vertex' (n : SimplexCategory) (j : Fin (n.len + 1)) := F.map (vertex n j)
  have hc' (n : SimplexCategory) :
      IsColimit (htVertexCofan i' (F.obj V) vertex' n) := by
    let h := (htExtendCofan T V _ (hc n).some).some
    let e : (fun j : Option (Fin (n.len+1)) => F.obj
      (j.elim (X.obj n) (fun _ => V))) = (fun j => j.elim ((X ⋙ F).obj n) (fun _ => F.obj V)) := by
      funext j
      cases j <;> rfl
    refine htCofanCongr e _ _ rfl (fun j => ?_) h
    cases j with
    | none =>
      change F.map (i.app n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (i.app n)
      rw [Category.comp_id, Category.id_comp]
    | some k =>
      change F.map (vertex n k) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (vertex n k)
      rw [Category.comp_id, Category.id_comp]
  have hn' {n m : SimplexCategory} (f : n ⟶ m) (j : Fin (n.len+1)) :
      vertex' n j ≫ (Y ⋙ F).map f = vertex' m (f.toOrderHom j) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (hn f j))
  let s : F.obj V ⟶ CommAlgCat.of V V := CommAlgCat.ofHom
    (Algebra.TensorProduct.lift (AlgHom.id V V) (AlgHom.id T V) fun _ _ => mul_comm _ _)
  have hq := htSplitCover i' (F.obj V) vertex' hc' hn' s
  have hG : G.ReflectsIsomorphisms :=
    ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat
      ((RingHom.faithfullyFlat_algebraMap_iff).mpr hf)
  have hGlim : PreservesFiniteLimits G :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.faithfullyFlat_algebraMap_iff.mpr hf).flat
  have hGadd : G.Additive := Functor.additive_of_preserves_binary_products G
  have hGhom : G.PreservesHomology := by
    dsimp only [G]
    infer_instance
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G).mp
  let k := Functor.whiskerRight i (RelativeAlgebra.underlying T)
  let Alt := alternatingCofaceMapComplex (ModuleCat.{0} V)
  let eX := htAlternatingMapIso G (X ⋙ RelativeAlgebra.underlying T) ≪≫
    Alt.mapIso (Functor.isoWhiskerLeft X (htExtendUnderlying T V))
  let eY := htAlternatingMapIso G (Y ⋙ RelativeAlgebra.underlying T) ≪≫
    Alt.mapIso (Functor.isoWhiskerLeft Y (htExtendUnderlying T V))
  have hcomm : (G.mapHomologicalComplex (.up ℕ)).map ((alternatingCofaceMapComplex _).map k) ≫ eY.hom =
      eX.hom ≫ Alt.map (Functor.whiskerRight i' (RelativeAlgebra.underlying V)) := by
    apply HomologicalComplex.hom_ext
    intro n
    change G.map ((RelativeAlgebra.underlying T).map (i.app ⦋n⦌)) ≫
      (𝟙 _ ≫ (htExtendUnderlying T V).hom.app (Y.obj ⦋n⦌)) =
      (𝟙 _ ≫ (htExtendUnderlying T V).hom.app (X.obj ⦋n⦌)) ≫
        (RelativeAlgebra.underlying V).map (F.map (i.app ⦋n⦌))
    rw [Category.id_comp, Category.id_comp]
    exact (htExtendUnderlying T V).hom.naturality (i.app _)
  have hXi : IsIso eX.hom := eX.isIso_hom
  have hYi : IsIso eY.hom := eY.isIso_hom
  have hXq : QuasiIso eX.hom := quasiIso_of_isIso _
  have hYq : QuasiIso eY.hom := quasiIso_of_isIso _
  have h : QuasiIso (eX.hom ≫ Alt.map (Functor.whiskerRight i' (RelativeAlgebra.underlying V))) :=
    quasiIso_comp _ _ (hφ := hXq) (hφ' := hq)
  rw [← hcomm] at h
  exact (quasiIso_iff_comp_right _ eY.hom).mp h

end FaithfullyFlatCover

section ChartMaps
open HomologicalComplex
variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]
variable (X : SimplexCategory ⥤ CommAlgCat.{0} O)
variable {Y : SimplexCategory ⥤ CommAlgCat.{0} T}
variable (η : X ⋙ htAlgebraBaseChange O T ⟶ Y)

/-- The alternating complex of a cosimplicial chart algebra, extended by zero and
viewed as a complex over the base. -/
@[expose] def htChartAlternatingComplex (Y : SimplexCategory ⥤ CommAlgCat.{0} T) :
    CochainComplex (ModuleCat.{0} O) ℤ :=
  ((ModuleCat.restrictScalars (algebraMap O T)).mapHomologicalComplex (.up ℤ)).obj
    (((alternatingCofaceMapComplex (ModuleCat T)).obj (Y ⋙ RelativeAlgebra.underlying T)).extend
      ComplexShape.embeddingUpNat)

private def htChartAlternatingMapOverT :
    ((ModuleCat.extendScalars (algebraMap O T)).mapHomologicalComplex (.up ℤ)).obj
      (((RelativeAlgebra.cochains O).obj X).extend ComplexShape.embeddingUpNat) ⟶
    ((alternatingCofaceMapComplex (ModuleCat T)).obj (Y ⋙ RelativeAlgebra.underlying T)).extend
      ComplexShape.embeddingUpNat := by
  let G := ModuleCat.extendScalars (algebraMap O T)
  have : G.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap O T)).isLeftAdjoint
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let emb := ComplexShape.embeddingUpNat
  let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj X)
  let A := alternatingCofaceMapComplex (ModuleCat T)
  let e := htAlternatingMapIso G (X ⋙ RelativeAlgebra.underlying O) ≪≫
    A.mapIso (Functor.isoWhiskerLeft X (htExtendUnderlying O T))
  exact (mapHomologicalComplexExtendIso G ((RelativeAlgebra.cochains O).obj X) emb).inv ≫
    extendMap ((G.mapHomologicalComplex (.up ℕ)).map inc ≫ e.hom ≫
      A.map (Functor.whiskerRight η (RelativeAlgebra.underlying T))) emb

/-- From the normalized cochains of a bar algebra, pass to the alternating complex
of a chart algebra via a cosimplicial algebra map over the chart. -/
def htChartAlternatingMap :
    ((ModuleCat.restrictScalars (algebraMap O T)).mapHomologicalComplex (.up ℤ)).obj
    (((ModuleCat.extendScalars (algebraMap O T)).mapHomologicalComplex (.up ℤ)).obj
      (((RelativeAlgebra.cochains O).obj X).extend ComplexShape.embeddingUpNat)) ⟶
    htChartAlternatingComplex (O := O) Y :=
  ((ModuleCat.restrictScalars (algebraMap O T)).mapHomologicalComplex (.up ℤ)).map
    (htChartAlternatingMapOverT X η)

/-- Normalization, flat scalar extension, and restriction of scalars preserve
the quasi-isomorphism supplied by the chart comparison. -/
theorem htChartAlternatingMap_quasiIso
    (hflat : Module.Flat O T) (hq : QuasiIso ((alternatingCofaceMapComplex (ModuleCat T)).map
      (Functor.whiskerRight η (RelativeAlgebra.underlying T)))) :
    QuasiIso (htChartAlternatingMap X η) := by
  let G := ModuleCat.extendScalars (algebraMap O T)
  have : G.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap O T)).isLeftAdjoint
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let emb := ComplexShape.embeddingUpNat
  let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj X)
  let A := alternatingCofaceMapComplex (ModuleCat T)
  let e := htAlternatingMapIso G (X ⋙ RelativeAlgebra.underlying O) ≪≫
    A.mapIso (Functor.isoWhiskerLeft X (htExtendUnderlying O T))
  let E := G.mapHomologicalComplex (.up ℕ)
  let f := E.map inc
  have : PreservesFiniteLimits G :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr hflat)
  have hinc : QuasiIso inc := RelativeTotal.inclusion_quasiIso _
  have hf : QuasiIso f := quasiIso_map_of_preservesHomology inc G
  have he : IsIso e.hom := e.isIso_hom
  have h₀ : QuasiIso e.hom := quasiIso_of_isIso _
  have h₁ : QuasiIso (f ≫ e.hom ≫ A.map (Functor.whiskerRight η (RelativeAlgebra.underlying T))) :=
    quasiIso_comp _ _ (hφ := hf) (hφ' := quasiIso_comp _ _ (hφ := h₀) (hφ' := hq))
  let e' := mapHomologicalComplexExtendIso G ((RelativeAlgebra.cochains O).obj X) emb
  have he' : IsIso e'.inv := e'.isIso_inv
  have he'q : QuasiIso e'.inv := quasiIso_of_isIso _
  have h : QuasiIso (htChartAlternatingMapOverT X η) := by
    change QuasiIso (e'.inv ≫ extendMap (f ≫ e.hom ≫ A.map (Functor.whiskerRight η (RelativeAlgebra.underlying T))) emb)
    exact quasiIso_comp _ _ (hφ := he'q) (hφ' := (quasiIso_extendMap_iff _ _).mpr h₁)
  exact quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars (algebraMap O T))

-- The component of the inverse comparison at a nonnegative index is the
-- inverse of the composition in mapHomologicalComplexExtendIso_hom_f.
private theorem htExtendIso_inv_f {V W : Type*} [Category* V] [Category* W]
    [HasZeroObject V] [HasZeroObject W] [HasZeroMorphisms V] [HasZeroMorphisms W]
    (G : V ⥤ W) [G.PreservesZeroMorphisms] (L : CochainComplex V ℕ) (n : ℕ) :
    (mapHomologicalComplexExtendIso G L ComplexShape.embeddingUpNat).inv.f (n : ℤ) =
      G.map (L.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).hom ≫
        (((G.mapHomologicalComplex (.up ℕ)).obj L).extendXIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f n)).inv := by
  let emb := ComplexShape.embeddingUpNat
  let d := mapHomologicalComplexExtendIso G L emb
  have : IsIso (d.hom.f (n : ℤ)) := inferInstanceAs
    (IsIso ((HomologicalComplex.eval W (.up ℤ) (n : ℤ)).map d.hom))
  apply (cancel_mono (d.hom.f (n : ℤ))).mp
  rw [← comp_f, d.inv_hom_id, id_f]
  rw [mapHomologicalComplexExtendIso_hom_f G L emb (ComplexShape.embeddingUpNat_f n)]
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id]
  rfl

/-- On a nonnegative cochain term the comparison applies the chart algebra map
to the scalar multiple of the included normalized cochain. -/
theorem htChartAlternatingMap_apply (n : ℕ)
    (a : T) (u : ((RelativeAlgebra.cochains O).obj X).X n) :
    let N := (RelativeAlgebra.cochains O).obj X
    let K := (alternatingCofaceMapComplex (ModuleCat T)).obj (Y ⋙ RelativeAlgebra.underlying T)
    let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj X)
    let emb := ComplexShape.embeddingUpNat
    (htChartAlternatingMap X η).f (n : ℤ)
      (a ⊗ₜ[O, algebraMap O T] (N.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv u) =
      (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv
        ((η.app ⦋n⦌).hom (a ⊗ₜ[O] (inc.f n u))) := by
  intro N K inc emb
  let G := ModuleCat.extendScalars (algebraMap O T)
  have : G.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap O T)).isLeftAdjoint
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let A := alternatingCofaceMapComplex (ModuleCat T)
  let e := htAlternatingMapIso G (X ⋙ RelativeAlgebra.underlying O) ≪≫
    A.mapIso (Functor.isoWhiskerLeft X (htExtendUnderlying O T))
  let f : (G.mapHomologicalComplex (.up ℕ)).obj N ⟶ K :=
    (G.mapHomologicalComplex (.up ℕ)).map inc ≫ e.hom ≫
      A.map (Functor.whiskerRight η (RelativeAlgebra.underlying T))
  have hcomp : ((mapHomologicalComplexExtendIso G N emb).inv ≫ extendMap f emb).f (n : ℤ) =
      G.map (N.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ f.f n ≫
        (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv := by
    rw [comp_f, htExtendIso_inv_f, extendMap_f _ _ (ComplexShape.embeddingUpNat_f n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  change ((mapHomologicalComplexExtendIso G N emb).inv ≫ extendMap f emb).f (n : ℤ) _ = _
  rw [hcomp]
  change (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv (f.f n
    ((ModuleCat.extendScalars (algebraMap O T)).map
      (N.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
        (a ⊗ₜ[O, algebraMap O T] (N.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv u))) = _
  rw [ModuleCat.ExtendScalars.map_tmul, Iso.inv_hom_id_apply]
  congr 1

end ChartMaps

section AlternatingComparison

open HomologicalComplex

variable {S O T : Type} [CommRing S] [CommRing O] [CommRing T] [Algebra O T]

/-- A term of the alternating complex extended by zero, read in its original
cosimplicial module. -/
@[expose] def htAlternatingTermIso (L : SimplexCategory ⥤ ModuleCat.{0} S)
    (E : CochainComplex (ModuleCat.{0} S) ℕ)
    (hE : E = (alternatingCofaceMapComplex (ModuleCat S)).obj L) (n : ℕ) :
    (E.extend ComplexShape.embeddingUpNat).X (n : ℤ) ≅ L.obj ⦋n⦌ :=
  E.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n) ≪≫
    eqToIso (congrArg (fun K => K.X n) hE)

variable (f : S →+* O) (L : SimplexCategory ⥤ ModuleCat.{0} S)
  (E : CochainComplex (ModuleCat.{0} S) ℕ)
  (Y : SimplexCategory ⥤ CommAlgCat.{0} T)
  (e : Y ⋙ RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars (algebraMap O T) ≅
    L ⋙ ModuleCat.extendScalars f)

/-- A cosimplicial module identification induces an isomorphism of the
alternating complexes after scalar extension and restriction. -/
def htChartAlternatingIso
    (hE : E = (alternatingCofaceMapComplex (ModuleCat S)).obj L) :
    htChartAlternatingComplex (O := O) Y ≅
      ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj
        (E.extend ComplexShape.embeddingUpNat) := by
  let G := ModuleCat.restrictScalars (algebraMap O T)
  let F := ModuleCat.extendScalars f
  have : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let emb := ComplexShape.embeddingUpNat
  let K := (alternatingCofaceMapComplex (ModuleCat T)).obj (Y ⋙ RelativeAlgebra.underlying T)
  let A := alternatingCofaceMapComplex (ModuleCat O)
  let d := htAlternatingMapIso G (Y ⋙ RelativeAlgebra.underlying T) ≪≫ A.mapIso e ≪≫
    (htAlternatingMapIso F L).symm ≪≫ (F.mapHomologicalComplex (.up ℕ)).mapIso (eqToIso hE.symm)
  exact (mapHomologicalComplexExtendIso G K emb).symm ≪≫
    (emb.extendFunctor _).mapIso d ≪≫ mapHomologicalComplexExtendIso F E emb

/-- In each nonnegative degree the cochain comparison of alternating complexes
is the given isomorphism of cosimplicial modules. -/
theorem htChartAlternatingIso_read
    (hE : E = (alternatingCofaceMapComplex (ModuleCat S)).obj L) (n : ℕ) (y : Y.obj ⦋n⦌) :
    let K := (alternatingCofaceMapComplex (ModuleCat T)).obj (Y ⋙ RelativeAlgebra.underlying T)
    (ModuleCat.extendScalars f).map (htAlternatingTermIso L E hE n).hom
      ((htChartAlternatingIso f L E Y e hE).hom.f (n : ℤ)
        ((K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv y)) =
      e.hom.app ⦋n⦌ y := by
  intro K
  let G := ModuleCat.restrictScalars (algebraMap O T)
  let F := ModuleCat.extendScalars f
  have : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let emb := ComplexShape.embeddingUpNat
  let A := alternatingCofaceMapComplex (ModuleCat O)
  let d := htAlternatingMapIso G (Y ⋙ RelativeAlgebra.underlying T) ≪≫ A.mapIso e ≪≫
    (htAlternatingMapIso F L).symm ≪≫ (F.mapHomologicalComplex (.up ℕ)).mapIso (eqToIso hE.symm)
  let hterm : E.X n = L.obj ⦋n⦌ := congrArg (fun K => K.X n) hE
  have hcomp : (htChartAlternatingIso f L E Y e hE).hom.f (n : ℤ) =
      G.map (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ d.hom.f n ≫
        F.map (E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv := by
    change ((mapHomologicalComplexExtendIso G K emb).inv ≫
      extendMap d.hom emb ≫ (mapHomologicalComplexExtendIso F E emb).hom).f (n : ℤ) = _
    rw [comp_f, extendMap_mapHomologicalComplexExtendIso_f F E d.hom emb
      (ComplexShape.embeddingUpNat_f n), htExtendIso_inv_f]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
  have hd : d.hom.f n = e.hom.app ⦋n⦌ ≫ F.map (eqToHom hterm.symm) := by
    change (𝟙 _ ≫ e.hom.app ⦋n⦌ ≫ 𝟙 _ ≫ F.map ((eqToHom hE.symm).f n)) = _
    rw [Category.id_comp, Category.id_comp, eqToHom_f]
    rfl
  have hread : (htChartAlternatingIso f L E Y e hE).hom.f (n : ℤ) ≫
      F.map (htAlternatingTermIso L E hE n).hom =
        G.map (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ e.hom.app ⦋n⦌ := by
    rw [hcomp, hd]
    change _ ≫ F.map ((E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ eqToHom hterm) = _
    have hunit : F.map (E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv ≫
        F.map ((E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ eqToHom hterm) =
        F.map (eqToHom hterm) := by
      rw [← F.map_comp, Iso.inv_hom_id_assoc]
    have hcancel : F.map (eqToHom hterm.symm) ≫ F.map (eqToHom hterm) = 𝟙 _ := by
      rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
    let ee : G.obj (K.X n) ⟶ F.obj (L.obj ⦋n⦌) := e.hom.app ⦋n⦌
    change (G.map (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫
        (ee ≫ F.map (eqToHom hterm.symm)) ≫
        F.map (E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv) ≫
      F.map ((E.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ eqToHom hterm) =
        G.map (K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ≫ ee
    simp only [Category.assoc, hunit, hcancel, Category.comp_id]
  let yy : K.X n := y
  have he := ConcreteCategory.congr_hom hread ((K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv yy)
  change _ = e.hom.app ⦋n⦌
    ((K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      ((K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).inv yy)) at he
  erw [Iso.inv_hom_id_apply] at he
  exact he

end AlternatingComparison

section TensorCycles
open HomologicalComplex
variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]

/-- Scalar extension followed by restriction and extension by zero takes a
cocycle to a cocycle on a simple tensor. -/
theorem htTensorCycle (N : CochainComplex (ModuleCat.{0} O) ℕ)
    (n : ℕ) (z : N.X n) (hz : N.d n (n+1) z = 0) (a : T) :
    let j := algebraMap O T
    let K := ((ModuleCat.restrictScalars j).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars j).mapHomologicalComplex (.up ℤ)).obj
        (N.extend ComplexShape.embeddingUpNat))
    K.d (n : ℤ) ((n : ℤ)+1) (a ⊗ₜ[O,j]
      (N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv z) = 0 := by
  intro j K
  let e := ComplexShape.embeddingUpNat
  change (ModuleCat.extendScalars j).map ((N.extend e).d (n : ℤ) ((n : ℤ)+1))
    (a ⊗ₜ[O,j] (N.extendXIso e (ComplexShape.embeddingUpNat_f n)).inv z) = 0
  rw [ModuleCat.ExtendScalars.map_tmul]
  rw [N.extend_d_eq e (i := n) (j := n + 1) (i' := (n : ℤ))
    (j' := (n : ℤ) + 1) rfl rfl]
  rw [ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.comp_apply, hz, map_zero, TensorProduct.tmul_zero]
  rfl

end TensorCycles


section FirstBoundary

open SimplexCategory

private theorem htFirstDifferential {V : Type*} [Category* V] [Preadditive V]
    (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  have h : ((alternatingCofaceMapComplex V).obj L).d 0 1 =
      AlternatingCofaceMapComplex.objD L 0 := CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ 0
  erw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- The first alternating differential is the difference of the two
cofaces, transported through the given term identifications. -/
theorem htTwoFaces {S : Type} [CommRing S]
    (A : SimplexCategory ⥤ CommAlgCat.{0} S) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : K = (alternatingCofaceMapComplex (ModuleCat.{0} S)).obj
      (A ⋙ forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)))
    {X Y : CommAlgCat.{0} S} (hx : A.obj ⦋0⦌ = X) (hy : A.obj ⦋1⦌ = Y)
    (h₀ : K.X 0 = ModuleCat.of S X) (h₁ : K.X 1 = ModuleCat.of S Y) (x : X) :
    (eqToHom h₁) (K.d 0 1 ((eqToHom h₀.symm) x)) =
      (eqToHom hx.symm ≫ A.map (δ (0 : Fin 2)) ≫ eqToHom hy).hom x -
      (eqToHom hx.symm ≫ A.map (δ (1 : Fin 2)) ≫ eqToHom hy).hom x := by
  subst K X Y
  rw [htFirstDifferential]
  rfl

/-- Transport a scalar-divisible boundary through a map of nonnegative
complexes and then extend it to integer degrees. -/
theorem htPushBoundary {S : Type} [CommRing S]
    {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L)
    {Y : ModuleCat.{0} S} (h : K.X 1 = Y) (t : S) (x : K.X 0) (z : Y)
    (hz : eqToHom h (K.d 0 1 x) = t • z) :
    ∃ b : (L.extend ComplexShape.embeddingUpNat).X 1,
      (L.extend ComplexShape.embeddingUpNat).d 0 1
        ((L.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).inv
          (f.f 0 x)) = t • b := by
  subst Y
  have hd : K.d 0 1 x = t • z := hz
  let e₁ := L.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 1)
  refine ⟨e₁.inv (f.f 1 z), ?_⟩
  rw [L.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
    ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.comp_apply]
  have hc : L.d 0 1 (f.f 0 x) = f.f 1 (K.d 0 1 x) := ConcreteCategory.congr_hom (f.comm 0 1) x
  rw [hc, hd]
  exact (congrArg e₁.inv (map_smul (f.f 1).hom t z)).trans (map_smul e₁.inv.hom t _)

end FirstBoundary

end Masullo.ADIII
