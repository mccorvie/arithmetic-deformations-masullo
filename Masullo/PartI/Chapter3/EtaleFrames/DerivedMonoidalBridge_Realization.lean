module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement
import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Realization_Imports

/-!
# Realization of simplicial complexes

The direct sum total is a filtered colimit of finite strips. No
boundedness assumption on the internal cochain degree is needed.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂ AlgebraicTopology DoldKan
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "c" => ComplexShape.up ℤ
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Tot" => totalFunctor (ModuleCat R : Type 1) c c c

section Assembly
open StacksDraft.StupidTruncation StacksDraft.TotalComplexQuasiIso
local notation "B" => HomologicalComplex₂ (ModuleCat R : Type 1) c c
local notation "cut" n => ComplexShape.embeddingUpIntGE (-(n : ℤ))

private def strips (K : B) : ℕ ⥤ B :=
  (show Monotone (fun n : ℕ => (n : ℤ)) from fun _ _ h => Int.ofNat_le.mpr h).functor ⋙
    stupidTruncTower K

private def exhaust (K : B) : Cocone (strips K) where
  pt := K
  ι := {
    app n := K.ιStupidTrunc (cut n)
    naturality n m f := by
      change stupidTruncGEMapLE K (neg_le_neg (Int.ofNat_le.mpr (leOfHom f))) ≫ _ = _ ≫ 𝟙 K
      rw [stupidTruncGEMapLE_ι, Category.comp_id] }

private def exhaustive (K : B) : IsColimit (exhaust K) :=
  isColimitOfEval _ _ fun i ↦ by
    have h (n : ℕ) (hn : i.natAbs ≤ n) : IsIso (((exhaust K).ι.app n).f i) := by
      change IsIso ((K.ιStupidTrunc (cut n)).f i)
      rw [ιStupidTruncGE_f _ _ _ (by omega)]
      infer_instance
    have he : (strips K ⋙ eval Ch c i).IsEventuallyConstantFrom i.natAbs := by
      intro m g
      have := h _ le_rfl
      have := h m (leOfHom g)
      have w := congrArg (fun u ↦ HomologicalComplex.Hom.f u i) ((exhaust K).w g)
      rw [comp_f] at w
      exact IsIso.of_isIso_fac_right w
    have : IsIso (((eval Ch c i).mapCocone (exhaust K)).ι.app i.natAbs) := h _ le_rfl
    exact he.isColimitOfIsIso _

private def stripMap {K L : B} (f : K ⟶ L) : strips K ⟶ strips L where
  app n := stupidTruncMap f (cut n)
  naturality n m g := by
    apply (cancel_mono (L.ιStupidTrunc (cut m))).mp
    erw [Category.assoc, Category.assoc, ιStupidTrunc_naturality, ← Category.assoc,
      (exhaust K).w, (exhaust L).w, ← ιStupidTrunc_naturality]
    rfl

private def totalColimit {G : ℕ ⥤ B} {s : Cocone G} (hs : IsColimit s) :
    IsColimit ((Tot).mapCocone s) :=
  isColimitOfEval _ _ fun n ↦ by
    let l (i j : ℤ) := isColimitOfPreserves (eval Ch c i ⋙ eval (ModuleCat R) c j) hs
    let leg (t : Cocone ((G ⋙ Tot) ⋙ eval (ModuleCat R) c n)) (i j : ℤ) (h : i+j = n) :
        Cocone (G ⋙ eval Ch c i ⋙ eval (ModuleCat R) c j) :=
      { pt := t.pt
        ι := {
          app m := (G.obj m).ιTotal c i j n h ≫ t.ι.app m
          naturality a b f := by
            have w : (total.map (G.map f) c).f n ≫ t.ι.app b = t.ι.app a := t.w f
            dsimp
            erw [Category.comp_id, ← w, ιTotal_map_assoc] } }
    refine { desc := fun t ↦ s.pt.totalDesc (fun i j h ↦ (l i j).desc (leg t i j h))
             fac := ?_, uniq := ?_ }
    · intro t m
      apply total.hom_ext c
      intro i j h
      change _ ≫ (total.map (s.ι.app m) c).f n ≫ _ = _
      erw [ιTotal_map_assoc, ι_totalDesc]
      exact (l i j).fac _ m
    · intro t f hf
      apply total.hom_ext c
      intro i j h
      apply (l i j).hom_ext
      intro m
      rw [ι_totalDesc, (l i j).fac]
      change _ = (G.obj m).ιTotal c i j n h ≫ t.ι.app m
      rw [← hf m]
      symm
      apply ιTotal_map_assoc

private theorem assembly {K L : B} (f : K ⟶ L)
    (hK : ∀ p, 0 < p → IsZero (K.X p)) (hL : ∀ p, 0 < p → IsZero (L.X p))
    (hf : ∀ p, QuasiIso (f.f p)) : QuasiIso ((Tot).map f) := by
  have (n : ℕ) : QuasiIso ((Functor.whiskerRight (stripMap f) (Tot)).app n) :=
    quasiIso_total_map_of_columnBounds (n+1) (stupidTruncMap f (cut n)) (-↑n) 0 (by omega)
      (isZero_stupidTrunc_embeddingUpIntGE_X K 0 _ hK)
      (isZero_stupidTrunc_embeddingUpIntGE_X L 0 _ hL) (quasiIso_stupidTruncMap_f f _ hf)
  refine TauCeti.quasiIso_of_isColimit (totalColimit (exhaustive K))
    (totalColimit (exhaustive L)) (Functor.whiskerRight (stripMap f) (Tot)) _ (fun n ↦ ?_)
  exact ((Tot).map_comp ((exhaust K).ι.app n) f).symm.trans
    ((congrArg (Tot).map (ιStupidTrunc_naturality f (cut n)).symm).trans ((Tot).map_comp _ _))

end Assembly

variable {X Y : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)}
local notation "N" => normalizedMooreComplex Ch
local notation "down" => ComplexShape.embeddingDownNat

section Moore

private theorem split (X : SimplicialObject Ch) :
    inclusionOfMooreComplexMap X ≫ PInftyToNormalizedMooreComplex X = 𝟙 _ :=
  (splitMonoInclusionOfMooreComplexMap X).id

private theorem normal_quasi (f : X ⟶ Y) (hf : ∀ s, QuasiIso (f.app s)) (p : ℕ) :
    QuasiIso (((N).map f).f p) := by
  have hr : RetractArrow ((N).map f) ((alternatingFaceMapComplex Ch).map f) :=
    { i := Arrow.homMk _ _ ((inclusionOfMooreComplex Ch).naturality f).symm
      r := Arrow.homMk _ _ (PInftyToNormalizedMooreComplex_naturality f).symm
      retract := by
        apply Arrow.hom_ext
        · exact split X
        · exact split Y }
  exact MorphismProperty.of_retract (P := HomologicalComplex.quasiIso (ModuleCat R) c)
    (hr.map (eval Ch _ p)) (hf _)

private theorem outside (X : SimplicialObject Ch) (i : ℤ) (hi : 0 < i) :
    IsZero (((mooreRows R).obj X).X i) :=
  isZero_extend_X _ down _ (fun n ↦ by rw [ComplexShape.embeddingDownNat_f]; omega)

/-- Direct-sum normalized realization preserves termwise quasi-isomorphisms. -/
theorem simplicialTotal_quasiIso (f : X ⟶ Y) (hf : ∀ s, QuasiIso (f.app s)) :
    QuasiIso ((simplicialTotal R).map f) := by
  apply assembly ((mooreRows R).map f) (outside X) (outside Y)
  intro i
  by_cases h : 0 < i
  · have : IsIso (((mooreRows R).map f).f i) :=
      ⟨0, (outside X i h).eq_of_src _ _, (outside Y i h).eq_of_src _ _⟩
    infer_instance
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨i.natAbs, by omega⟩
  change QuasiIso ((extendMap ((N).map f) down).f _)
  rw [extendMap_f _ _ (ComplexShape.embeddingDownNat_f p)]
  have := normal_quasi f hf p
  infer_instance

private theorem retract_normal (f : X ⟶ Y) :
    (inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex Ch).map f) ≫
      PInftyToNormalizedMooreComplex Y = (N).map f := by
  erw [← (inclusionOfMooreComplex Ch).naturality f, Category.assoc, split, Category.comp_id]

/-- A simplicial homotopy induces equality on the homology of the total. -/
theorem simplicialTotal_homotopy {f g : X ⟶ Y} (h : SimplicialObject.Homotopy f g) (p : ℤ) :
    homologyMap ((simplicialTotal R).map f) p = homologyMap ((simplicialTotal R).map g) p := by
  have k := (h.toChainHomotopy.compLeft (inclusionOfMooreComplexMap X)).compRight
    (PInftyToNormalizedMooreComplex Y)
  rw [retract_normal, retract_normal] at k
  exact ((k.extend down).totalMap c).homologyMap_eq p

end Moore

section Vertices

private def rowZero (X : SimplicialObject Ch) :
    ((mooreRows R).obj X).X 0 ≅ X _⦋0⦌ :=
  (((N).obj X).extendXIso down (i := 0) (by simp)) ≪≫
    Subobject.underlyingIso (𝟙 (X _⦋0⦌))

private def bottom (X : SimplicialObject Ch) :
    ((mooreRows R).obj X).X 0 ⟶ (simplicialTotal R).obj X where
  f n := ιTotal ((mooreRows R).obj X) c 0 n n (zero_add n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hz := (outside X 1 (by decide)).eq_of_tgt (((mooreRows R).obj X).d 0 (0+1)) 0
    have h := EInfinity.total_d X 0 i i (zero_add i)
    simp only [hz, zero_f, zero_comp, zero_add, Int.negOnePow_zero, one_smul] at h
    exact h

/-- Inclusion of the vertices in normalized realization. -/
def vertices (X : SimplicialObject Ch) : X _⦋0⦌ ⟶ (simplicialTotal R).obj X :=
  (rowZero X).inv ≫ bottom X

theorem vertices_natural (f : X ⟶ Y) :
    vertices X ≫ (simplicialTotal R).map f = f.app _ ≫ vertices Y := by
  have h : ((mooreRows R).map f).f 0 ≫ (rowZero Y).hom =
      (rowZero X).hom ≫ f.app (Opposite.op ⦋0⦌) := by
    change (extendMap ((N).map f) down).f 0 ≫ _ = _
    rw [extendMap_f _ down (i := 0) (i' := 0) (by simp)]
    unfold rowZero
    erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, Subobject.underlyingIso_top_hom, Subobject.underlyingIso_top_hom]
    apply congrArg
    exact congrArg (fun u ↦ HomologicalComplex.Hom.f u 0) ((inclusionOfMooreComplex Ch).naturality f)
  have he : (rowZero X).inv ≫ ((mooreRows R).map f).f 0 = f.app _ ≫ (rowZero Y).inv := by
    apply (cancel_mono (rowZero Y).hom).mp
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ht : bottom X ≫ (simplicialTotal R).map f =
      ((mooreRows R).map f).f 0 ≫ bottom Y := by
    ext1 n
    exact ιTotal_map _ _ ((mooreRows R).map f) c 0 n n (zero_add n)
  rw [vertices, vertices, Category.assoc, ht, ← Category.assoc, he, Category.assoc]

private theorem vanishing (Z : Ch) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((mooreRows R).obj ((Functor.const _).obj Z)).X i) := by
  by_cases h : 0 < i
  · exact outside _ i h
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -((n+1 : ℕ) : ℤ) := ⟨i.natAbs - 1, by omega⟩
  let X : SimplicialObject Ch := (Functor.const _).obj Z
  apply IsZero.of_iso _ (rowIso X (n+1))
  have he := HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n 0 (by simp)
  change (inclusionOfMooreComplexMap X).f (n+1) ≫ 𝟙 _ = 0 at he
  rw [Category.comp_id] at he
  apply (IsZero.iff_id_eq_zero _).mpr
  have hs := congrArg (fun f ↦ HomologicalComplex.Hom.f f (n+1)) (split X)
  rw [comp_f, he, zero_comp, id_f] at hs
  exact hs.symm

private theorem onlyColumn (K : HomologicalComplex₂ (ModuleCat.{0} R) c c)
    (hK : ∀ i, i ≠ 0 → IsZero (K.X i)) (n : ℤ) :
    IsIso (ιTotal K c 0 n n (zero_add n)) := by
  let f (i j : ℤ) (h : i + j = n) : (K.X i).X j ⟶ (K.X 0).X n :=
    if e : i = 0 then eqToHom (by subst i; rw [zero_add] at h; subst j; rfl) else 0
  refine ⟨K.totalDesc (c₁₂ := c) (i₁₂ := n) f, ?_, ?_⟩
  · rw [ι_totalDesc]
    simp only [f, dite_eq_left rfl, eqToHom_refl]
  · apply total.hom_ext c
    intro i j h
    by_cases hi : i = 0
    · subst i
      obtain rfl : j = n := (zero_add j).symm.trans h
      rw [ι_totalDesc_assoc, Category.comp_id]
      simp only [f, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
    · exact ((eval _ _ j).map_isZero (hK i hi)).eq_of_src _ _

/-- The realization of a constant simplicial complex is concentrated in Moore row zero. -/
theorem vertices_constant (Z : Ch) :
    IsIso (vertices ((Functor.const _).obj Z)) := by
  let X : SimplicialObject Ch := (Functor.const _).obj Z
  have (n : ℤ) : IsIso ((bottom X).f n) := onlyColumn _ (vanishing Z) n
  have := HomologicalComplex.Hom.isIso_of_components (bottom X)
  exact inferInstanceAs (IsIso ((rowZero X).inv ≫ bottom X))

/-- Degreewise coordinate of the vertex inclusion in the Moore total. -/
theorem vertices_f (X : SimplicialObject Ch) (p : ℤ) :
    (vertices X).f p =
      (Subobject.underlyingIso (𝟙 (X _⦋0⦌))).inv.f p ≫
        summand X 0 p p (by simp) := by rfl

end Vertices
end Masullo.Complete.EInfinity
