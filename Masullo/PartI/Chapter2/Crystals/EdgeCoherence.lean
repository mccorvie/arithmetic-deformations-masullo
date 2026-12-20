module
public import Masullo.PartI.Chapter2.Crystals.Systems
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
/-! The inverse of a normalized edge cocycle, using all block substitutions on
finite precision chart rings (Complete Theorem I.2.2.3.3, p. 62). -/

noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
open scoped Simplicial
section
open Masullo.PartII.Chapter2
variable {A B D E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
variable {p₀ p₁ : A →+* B} {q₀ q₁ q₂ : A →+* D} {s₀ s₁ : A →+* E}
variable {N : ModuleCat.{0} A}

private theorem pullBase_comp_eval (t : B →+* D) (u : D →+* E)
    (hp : t.comp p₀ = q₀) (hq : u.comp q₀ = s₀) (x : Pull p₀ N) :
    pullBase u hq N (pullBase t hp N x) =
      pullBase (u.comp t) (show (u.comp t).comp p₀ = s₀ from ((congrArg (u.comp ·) hp).trans hq)) N x := by
  let h := ((congrArg (u.comp ·) hp).trans hq)
  let f := pullBase t hp N
  let g := pullBase u hq N
  let k := pullBase (u.comp t) h N
  let F := g.toAddMonoidHom.comp f.toAddMonoidHom
  let G := k.toAddMonoidHom
  change F x = G x
  refine pull_induction p₀ N (P := fun x => F x = G x) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) x
  have e₁ := (congrArg g (f.map_smulₛₗ b (pullGen p₀ N v))).trans (g.map_smulₛₗ (t b) (f (pullGen p₀ N v)))
  have e₂ := (congrArg g (pullBase_gen t hp N v)).trans (pullBase_gen u hq N v)
  have e₃ := (k.map_smulₛₗ b (pullGen p₀ N v)).trans (congrArg (u (t b) • ·)
    (pullBase_gen (u.comp t) h N v))
  exact e₁.trans ((congrArg (u (t b) • ·) e₂).trans e₃.symm)

private theorem pullBase_same (p : A →+* B) (x : Pull p N) :
    pullBase (RingHom.id B) (RingHom.id_comp p) N x = x := by
  let f := pullBase (RingHom.id B) (RingHom.id_comp p) N
  refine pull_induction p N (P := fun x => f x = x) (fun b v => ?_)
    (fun x y hx hy => (f.map_add x y).trans (congrArg₂ (· + ·) hx hy)) x
  exact (f.map_smulₛₗ b (pullGen p N v)).trans (congrArg (b • ·) (pullBase_gen _ _ _ v))

private theorem edgePull_comp_map (t : B →+* D) (u : D →+* E)
    (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁) (k₀ : u.comp q₀ = s₀) (k₁ : u.comp q₁ = s₁)
    (ε : Pull p₁ N ⟶ Pull p₀ N) :
    edgePull u k₀ k₁ (edgePull t h₀ h₁ ε) =
      edgePull (u.comp t) (((congrArg (u.comp ·) h₀).trans k₀))
        (((congrArg (u.comp ·) h₁).trans k₁)) ε := by
  apply pull_hom_ext
  intro v
  exact (edgePull_gen u k₀ k₁ (edgePull t h₀ h₁ ε) v).trans
    ((congrArg (pullBase u k₀ N) (edgePull_gen t h₀ h₁ ε v)).trans
      ((pullBase_comp_eval t u h₀ k₀ _).trans (edgePull_gen _ _ _ ε v).symm))

private theorem edgePull_id_map (ε : Pull p₁ N ⟶ Pull p₀ N) :
    edgePull (RingHom.id B) (RingHom.id_comp p₀) (RingHom.id_comp p₁) ε = ε := by
  apply pull_hom_ext
  intro v
  exact (edgePull_gen _ _ _ ε v).trans (pullBase_same p₀ _)

private theorem edgePull_comp_hom (u : D →+* E) {q₀ q₁ q₂ : A →+* D}
    {s₀ s₁ s₂ : A →+* E} (h₀ : u.comp q₀ = s₀) (h₁ : u.comp q₁ = s₁) (h₂ : u.comp q₂ = s₂)
    (f : Pull q₂ N ⟶ Pull q₁ N) (g : Pull q₁ N ⟶ Pull q₀ N) :
    edgePull u h₀ h₂ (f ≫ g) = edgePull u h₁ h₂ f ≫ edgePull u h₀ h₁ g := by
  apply pull_hom_ext
  intro v
  have h := edgePull_base u h₀ h₁ g (f.hom (pullGen q₂ N v))
  exact (edgePull_gen u h₀ h₂ (f ≫ g) v).trans (h.symm.trans
    (congrArg (edgePull u h₀ h₁ g).hom (edgePull_gen u h₁ h₂ f v).symm))

private theorem edgePull_id_hom (u : D →+* E) (h : u.comp q₀ = s₀) :
    edgePull u h h (𝟙 (Pull q₀ N)) = 𝟙 (Pull s₀ N) := by
  apply pull_hom_ext
  intro v
  exact (edgePull_gen u h h (𝟙 (Pull q₀ N)) v).trans (pullBase_gen u h N v)
end
section
open Masullo.Complete.Globalisation Masullo.ADII.Site
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R)

private theorem presMap_eq {n m : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    {U : ToricPresentation n A} {V : ToricPresentation m B}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J} (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have e : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun h)
      subst g
      rfl

private def blockPres {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    PresentationMap ((labelPresentation ℓ).blocks a).toAmbient ((labelPresentation ℓ).blocks a).J
      ((labelPresentation ℓ).blocks b).toAmbient ((labelPresentation ℓ).blocks b).J :=
  (ToricPresentation.exists_rename ((labelPresentation ℓ).blocks b) (ToricPresentation.blockIndex f)
    ((labelPresentation ℓ).blockIndex_eval f)).choose

private theorem blockPres_ring {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (blockPres ℓ f).toRingHom = (MvPolynomial.rename (ToricPresentation.blockIndex f) (R := S)).toRingHom :=
  (ToricPresentation.exists_rename ((labelPresentation ℓ).blocks b) (ToricPresentation.blockIndex f)
    ((labelPresentation ℓ).blockIndex_eval f)).choose_spec

private theorem blockIndex_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) :
    ToricPresentation.blockIndex (e := ℓ.generators.val.card) (g ∘ f) =
      ToricPresentation.blockIndex g ∘ ToricPresentation.blockIndex f := by
  funext x
  simp only [ToricPresentation.blockIndex, Function.comp_apply, Equiv.symm_apply_apply]

private theorem blockPres_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) :
    blockPres ℓ (g ∘ f) = (blockPres ℓ g).comp (blockPres ℓ f) := by
  apply presMap_eq
  apply RingHom.ext
  intro x
  have h : ((blockPres ℓ g).comp (blockPres ℓ f)).toRingHom x =
      (blockPres ℓ g).toRingHom ((blockPres ℓ f).toRingHom x) := by
    change (((blockPres ℓ g).toPreLambdaHom.comp (blockPres ℓ f).toPreLambdaHom).toRingHom) x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [h, blockPres_ring, blockPres_ring, blockPres_ring, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_rename, blockIndex_comp]

private theorem blockPres_id (a : ℕ) :
    blockPres ℓ (id : Fin (a + 1) → _) = PresentationMap.id ((labelPresentation ℓ).blocks a).toAmbient
      ((labelPresentation ℓ).blocks a).J := by
  apply presMap_eq
  have hi : ToricPresentation.blockIndex (e := ℓ.generators.val.card) (id : Fin (a + 1) → _) = id := by
    funext t
    simp only [ToricPresentation.blockIndex, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [blockPres_ring, hi, MvPolynomial.rename_id]
  apply RingHom.ext
  intro x
  change x = TauCeti.PreLambdaHom.id ((labelPresentation ℓ).blocks a).toAmbient.lambda x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

private theorem blockFrac_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) (x : BV (labelPresentation ℓ) a) :
    ToricPresentation.fractionalMap (blockPres ℓ (g ∘ f)) x =
      ToricPresentation.fractionalMap (blockPres ℓ g) (ToricPresentation.fractionalMap (blockPres ℓ f) x) := by
  apply (toF_bijective ((labelPresentation ℓ).blocks c)).1
  let z := toF ((labelPresentation ℓ).blocks a) x
  exact (toF_natural (blockPres ℓ (g ∘ f)) x).trans
    ((congrArg (fun k => mapF k z) (blockPres_comp ℓ f g)).trans
      ((mapF_comp (blockPres ℓ f) (blockPres ℓ g) z).trans
        ((congrArg (mapF (blockPres ℓ g)) (toF_natural (blockPres ℓ f) x).symm).trans
          (toF_natural (blockPres ℓ g) (ToricPresentation.fractionalMap (blockPres ℓ f) x)).symm)))

private theorem blockFrac_id (a : ℕ) (x : BV (labelPresentation ℓ) a) :
    ToricPresentation.fractionalMap (blockPres ℓ (id : Fin (a + 1) → _)) x = x := by
  apply (toF_bijective ((labelPresentation ℓ).blocks a)).1
  let z := toF ((labelPresentation ℓ).blocks a) x
  exact (toF_natural (blockPres ℓ (id : Fin (a + 1) → _)) x).trans
    ((congrArg (fun k => mapF k z) (blockPres_id ℓ a)).trans (mapF_id ((labelPresentation ℓ).blocks a) z))

private def blockMapR {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (r : ℕ+) :
    (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋a⦌ →+* (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋b⦌ :=
  Ideal.quotientMap (((labelPresentation ℓ).blocks b).fractional.G r.val)
    (ToricPresentation.fractionalMap (blockPres ℓ f)) ((change_quotients (blockPres ℓ f) (le_refl r.val)).choose)

private theorem blockMapR_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) (r : ℕ+) :
    blockMapR ℓ (g ∘ f) r = (blockMapR ℓ g r).comp (blockMapR ℓ f r) := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) z
  exact congrArg (Index.res (⟨⟨ℓ, r⟩, ⦋c⦌⟩ : Index R)) (blockFrac_comp ℓ f g x)

private theorem blockMapR_id (a : ℕ) (r : ℕ+) :
    blockMapR ℓ (id : Fin (a + 1) → _) r = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) z
  exact congrArg (Index.res (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R)) (blockFrac_id ℓ a x)

private theorem blockMapR_cosimp {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (r : ℕ+) :
    blockMapR ℓ f.toOrderHom r = ((cosimp R (⟨ℓ, r⟩ : Chart R)).map f).hom := by
  let X := (⟨⟨ℓ, r⟩, ⦋b⦌⟩ : Index R)
  let Y := (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R)
  obtain ⟨g, hg, he⟩ := Index.ringMap_spec (Index.degMap R (⟨ℓ, r⟩ : Chart R) f)
  have hl : Index.Hom.labels (Index.degMap R (⟨ℓ, r⟩ : Chart R) f) = ToricPresentation.blockIndex f.toOrderHom := by
    funext t
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
    let V := ℓ.generators
    have he : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm v).val,
      (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm v).2⟩ : V.val) = V.val.equivFin.symm v := by
      apply Subtype.ext
      change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm v).val = _
      rw [R.map_id]
      rfl
    simp only [Index.Hom.labels, Index.degMap, labelMap,
      ToricPresentation.blockIndex, Equiv.symm_apply_apply]
    exact congrArg (fun i => finProdFinEquiv (f.toOrderHom j, i)) ((congrArg V.val.equivFin he).trans (Equiv.apply_symm_apply _ _))
  have hh : g = blockPres ℓ f.toOrderHom := presMap_eq
    (hg.trans ((congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) hl).trans
      (blockPres_ring ℓ f.toOrderHom).symm))
  subst g
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective Y z
  exact (he x).symm
end

section
open Masullo.PartII.Chapter2
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {N : ModuleCat.{0} (B.obj ⦋0⦌)}

private structure BlockMaps (B : SimplexCategory ⥤ CommRingCat.{0}) where
  map : ∀ {a b : ℕ}, (Fin (a + 1) → Fin (b + 1)) → B.obj ⦋a⦌ →+* B.obj ⦋b⦌
  map_id : ∀ a, map (id : Fin (a + 1) → _) = RingHom.id _
  map_comp : ∀ {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (g : Fin (b + 1) → Fin (c + 1)),
    map (g ∘ f) = (map g).comp (map f)
  map_simplicial : ∀ {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌), map θ.toOrderHom = (B.map θ).hom

variable (D : BlockMaps B)

private theorem blockMapR_pos {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (i : Fin (a + 1)) (j : Fin (b + 1)) (h : f i = j) :
    (D.map f).comp (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom =
      (B.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ j)).hom := by
  subst j
  let p := SimplexCategory.const ⦋0⦌ ⦋a⦌ i
  let q := SimplexCategory.const ⦋0⦌ ⦋b⦌ (f i)
  have h : f ∘ p.toOrderHom = q.toOrderHom := rfl
  exact (congrArg ((D.map f).comp ·) (D.map_simplicial p).symm).trans
    ((D.map_comp p.toOrderHom f).symm.trans
      ((congrArg (fun k : Fin 1 → Fin (b + 1) => D.map k) h).trans (D.map_simplicial q)))

private def liftAlong {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (i j : Fin (a + 1)) (k l : Fin (b + 1)) (hi : f i = k) (hj : f j = l)
    (e : pull B j N ⟶ pull B i N) : pull B l N ⟶ pull B k N :=
  edgePull (D.map f) (blockMapR_pos D f i k hi) (blockMapR_pos D f j l hj) e

private theorem hom_congr_along {a b : ℕ} (f f' : Fin (a + 1) → Fin (b + 1)) (h : f = f')
    (i j : Fin (a + 1)) (k l : Fin (b + 1))
    (hi : f i = k) (hj : f j = l) (hi' : f' i = k) (hj' : f' j = l) (e : pull B j N ⟶ pull B i N) :
    liftAlong D f i j k l hi hj e = liftAlong D f' i j k l hi' hj' e := by
  subst f'
  rfl

private theorem hom_along_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (g : Fin (b + 1) → Fin (c + 1))
    (i j : Fin (a + 1)) (k l : Fin (b + 1)) (m n : Fin (c + 1))
    (hi : f i = k) (hj : f j = l) (hk : g k = m) (hl : g l = n) (e : pull B j N ⟶ pull B i N) :
    liftAlong D g k l m n hk hl (liftAlong D f i j k l hi hj e) =
      liftAlong D (g ∘ f) i j m n ((congrArg g hi).trans hk) ((congrArg g hj).trans hl) e := by
  let t := D.map f
  let u := D.map g
  let v := D.map (g ∘ f)
  have h : u.comp t = v := (D.map_comp f g).symm
  let p₀ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom
  let p₁ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j)).hom
  let s₀ := (B.map (SimplexCategory.const ⦋0⦌ ⦋c⦌ m)).hom
  let s₁ := (B.map (SimplexCategory.const ⦋0⦌ ⦋c⦌ n)).hom
  have ht₀ := blockMapR_pos D f i k hi
  have ht₁ := blockMapR_pos D f j l hj
  have hu₀ := blockMapR_pos D g k m hk
  have hu₁ := blockMapR_pos D g l n hl
  have he := edgePull_comp_map t u ht₀ ht₁ hu₀ hu₁ e
  have hf : ∀ (x y : (B.obj ⦋a⦌) →+* (B.obj ⦋c⦌)), x = y →
      ∀ (hx₀ : x.comp p₀ = s₀) (hx₁ : x.comp p₁ = s₁) (hy₀ : y.comp p₀ = s₀) (hy₁ : y.comp p₁ = s₁),
        edgePull x hx₀ hx₁ e = edgePull y hy₀ hy₁ e := by
    rintro x _ rfl _ _ _ _
    rfl
  exact he.trans (hf (u.comp t) v h _ _ (blockMapR_pos D (g ∘ f) i m ((congrArg g hi).trans hk)) (blockMapR_pos D (g ∘ f) j n ((congrArg g hj).trans hl)))

private theorem hom_along_id {a : ℕ} (i j : Fin (a + 1)) (e : pull B j N ⟶ pull B i N) :
    liftAlong D id i j i j rfl rfl e = e := by
  let p₀ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom
  let p₁ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j)).hom
  have h (t : B.obj ⦋a⦌ →+* B.obj ⦋a⦌) (ht : t = RingHom.id _)
      (h₀ : t.comp p₀ = p₀) (h₁ : t.comp p₁ = p₁) : edgePull t h₀ h₁ e = e := by
    subst t
    exact edgePull_id_map e
  exact h (D.map id) (D.map_id a) _ _

private theorem hom_along_comp_hom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (i j k : Fin (a + 1)) (l m n : Fin (b + 1)) (hi : f i = l) (hj : f j = m) (hk : f k = n)
    (e : pull B k N ⟶ pull B j N) (e' : pull B j N ⟶ pull B i N) :
    liftAlong D f i k l n hi hk (e ≫ e') =
      liftAlong D f j k m n hj hk e ≫ liftAlong D f i j l m hi hj e' :=
  edgePull_comp_hom (D.map f) (blockMapR_pos D f i l hi) (blockMapR_pos D f j m hj)
    (blockMapR_pos D f k n hk) e e'

private theorem hom_along_id_hom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (i : Fin (a + 1)) (j : Fin (b + 1)) (h : f i = j) :
    liftAlong D f i i j j h h (𝟙 (pull B i N)) = 𝟙 (pull B j N) :=
  edgePull_id_hom (D.map f) (blockMapR_pos D f i j h)

private def edge01 := (SimplexCategory.δ (2 : Fin 3)).toOrderHom
private def edge12 := (SimplexCategory.δ (0 : Fin 3)).toOrderHom
private def edge02 := (SimplexCategory.δ (1 : Fin 3)).toOrderHom

private def raw01 (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) :
    pull B (1 : Fin 3) N ⟶ pull B (0 : Fin 3) N :=
  liftAlong D edge01 0 1 0 1 (by decide) (by decide) e

private def raw12 (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) :
    pull B (2 : Fin 3) N ⟶ pull B (1 : Fin 3) N :=
  liftAlong D edge12 0 1 1 2 (by decide) (by decide) e

private def raw02 (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) :
    pull B (2 : Fin 3) N ⟶ pull B (0 : Fin 3) N :=
  liftAlong D edge02 0 1 0 2 (by decide) (by decide) e

private def mergePos : Fin 2 → Fin 1 := fun _ => 0
private def swapPos : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
private def foldPos (i : Fin 2) : Fin 3 → Fin 2 := fun j => if j = 1 then (if i = 0 then 1 else 0) else i

private theorem constant_along (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (h : liftAlong D mergePos 0 1 0 0 rfl rfl e = 𝟙 (pull B (0 : Fin 1) N)) (i : Fin 2) :
    liftAlong D (fun _ : Fin 2 => i) 0 1 i i rfl rfl e = 𝟙 (pull B i N) := by
  let t : Fin 1 → Fin 2 := fun _ => i
  have hc : t ∘ mergePos = fun _ => i := rfl
  exact (hom_congr_along D (fun _ : Fin 2 => i) (t ∘ mergePos) hc.symm 0 1 i i rfl rfl rfl rfl e).trans
    ((hom_along_comp D mergePos t 0 1 0 0 i i rfl rfl rfl rfl e).symm.trans
      ((congrArg (liftAlong D t 0 0 i i rfl rfl) h).trans (hom_along_id_hom D t 0 i rfl)))

private theorem fold_cocycle_right (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (hn : liftAlong D mergePos 0 1 0 0 rfl rfl e = 𝟙 (pull B (0 : Fin 1) N))
    (hc : raw12 D e ≫ raw01 D e = raw02 D e) :
    liftAlong D swapPos 0 1 1 0 (by decide) (by decide) e ≫ e = 𝟙 (pull B (0 : Fin 2) N) := by
  let f := foldPos 0
  have h := congrArg (liftAlong D f 0 2 0 0 (by decide) (by decide)) hc
  have h₁ := hom_along_comp_hom D f 0 1 2 0 1 0 (by decide) (by decide) (by decide) (raw12 D e) (raw01 D e)
  have h₂ := hom_along_comp D edge12 f 0 1 1 2 1 0 (by decide) (by decide) (by decide) (by decide) e
  have h₃ := hom_along_comp D edge01 f 0 1 0 1 0 1 (by decide) (by decide) (by decide) (by decide) e
  have h₄ := hom_along_comp D edge02 f 0 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) e
  have h₂' := h₂.trans (hom_congr_along D (f ∘ edge12) swapPos (by decide) 0 1 1 0 (by decide) (by decide) (by decide) (by decide) e)
  have h₃' := h₃.trans ((hom_congr_along D (f ∘ edge01) id (by decide) 0 1 0 1 (by decide) (by decide) (by decide) (by decide) e).trans
    (hom_along_id D 0 1 e))
  have h₄' := h₄.trans ((hom_congr_along D (f ∘ edge02) (fun _ => 0) (by decide) 0 1 0 0 (by decide) (by decide) (by decide) (by decide) e).trans
    (constant_along D e hn 0))
  exact (congrArg₂ (· ≫ ·) h₂' h₃').symm.trans (h₁.symm.trans (h.trans h₄'))

private theorem fold_cocycle_left (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (hn : liftAlong D mergePos 0 1 0 0 rfl rfl e = 𝟙 (pull B (0 : Fin 1) N))
    (hc : raw12 D e ≫ raw01 D e = raw02 D e) :
    e ≫ liftAlong D swapPos 0 1 1 0 (by decide) (by decide) e = 𝟙 (pull B (1 : Fin 2) N) := by
  let f := foldPos 1
  have h := congrArg (liftAlong D f 0 2 1 1 (by decide) (by decide)) hc
  have h₁ := hom_along_comp_hom D f 0 1 2 1 0 1 (by decide) (by decide) (by decide) (raw12 D e) (raw01 D e)
  have h₂ := hom_along_comp D edge12 f 0 1 1 2 0 1 (by decide) (by decide) (by decide) (by decide) e
  have h₃ := hom_along_comp D edge01 f 0 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide) e
  have h₄ := hom_along_comp D edge02 f 0 1 0 2 1 1 (by decide) (by decide) (by decide) (by decide) e
  have h₂' := h₂.trans ((hom_congr_along D (f ∘ edge12) id (by decide) 0 1 0 1 (by decide) (by decide) (by decide) (by decide) e).trans
    (hom_along_id D 0 1 e))
  have h₃' := h₃.trans (hom_congr_along D (f ∘ edge01) swapPos (by decide) 0 1 1 0 (by decide) (by decide) (by decide) (by decide) e)
  have h₄' := h₄.trans ((hom_congr_along D (f ∘ edge02) (fun _ => 1) (by decide) 0 1 1 1 (by decide) (by decide) (by decide) (by decide) e).trans
    (constant_along D e hn 1))
  exact (congrArg₂ (· ≫ ·) h₂' h₃').symm.trans (h₁.symm.trans (h.trans h₄'))
end

section
open Masullo.PartII.Chapter2
variable {A B D : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (h : f ≫ g = k) (M : ModuleCat.{0} A)

private theorem inverse_pullComp_gen (x : M) :
    (pullComp f g k h M).inv (pullGen k.hom M x) =
      pullGen g.hom (Pull f.hom M) (pullGen f.hom M x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem hom_pullComp_gen (x : M) :
    (pullComp f g k h M).hom (pullGen g.hom (Pull f.hom M) (pullGen f.hom M x)) =
      pullGen k.hom M x := by
  rw [← inverse_pullComp_gen f g k h M x]
  exact congrArg (fun a => a (pullGen k.hom M x)) (pullComp f g k h M).inv_hom_id

private theorem pullBase_pullComp (x : Pull f.hom M) :
    pullBase g.hom (congrArg CommRingCat.Hom.hom h) M x =
      (pullComp f g k h M).hom (pullGen g.hom (Pull f.hom M) x) := by
  let u : Pull f.hom M →ₛₗ[g.hom] Pull k.hom M :=
    (pullComp f g k h M).hom.hom.comp (pullGen g.hom (Pull f.hom M))
  have he : pullBase g.hom (congrArg CommRingCat.Hom.hom h) M = u := by
    apply pull_semilinear_ext
    intro y
    exact (pullBase_gen _ _ _ y).trans (hom_pullComp_gen f g k h M y).symm
  exact congrArg (fun t => t x) he
end
public section
section
open Masullo.PartII.Chapter2
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {N : ModuleCat.{0} (B.obj ⦋0⦌)}

/-- Pullback of a linear edge map along a simplex operator, with the endpoint identifications. -/
@[expose] def edgeHomAlong {a : ℕ} (θ : ⦋1⦌ ⟶ ⦋a⦌) (i j : Fin (a + 1))
    (hi : θ.toOrderHom 0 = i) (hj : θ.toOrderHom 1 = j)
    (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) : pull B j N ⟶ pull B i N :=
  (pullCongr B hj.symm N).hom ≫ (pullTrans B θ 1 N).inv ≫
    (extendScalars (B.map θ).hom).map e ≫ (pullTrans B θ 0 N).hom ≫ (pullCongr B hi N).hom

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The triple-diagonal cocycle for an edge map
before its invertibility is established. -/
@[expose] def EdgeHomCocycle (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) : Prop :=
  edgeHomAlong (SimplexCategory.δ (0 : Fin 3)) 1 2 (by decide) (by decide) e ≫
    edgeHomAlong (SimplexCategory.δ (2 : Fin 3)) 0 1 (by decide) (by decide) e =
      edgeHomAlong (SimplexCategory.δ (1 : Fin 3)) 0 2 (by decide) (by decide) e

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The restriction of an edge map to the diagonal. -/
@[expose] def EdgeHomNormalized (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) : Prop :=
  edgeHomAlong (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide) (by decide) e =
    𝟙 (pull B (0 : Fin 1) N)

private theorem simp_pos_comp {a : ℕ} (θ : ⦋1⦌ ⟶ ⦋a⦌) (i : Fin 2)
    (j : Fin (a + 1)) (h : θ.toOrderHom i = j) :
    B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ B.map θ =
      B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j) := by
  subst j
  rw [← B.map_comp]
  rfl

private theorem edgeHomAlong_eq {a : ℕ} (θ : ⦋1⦌ ⟶ ⦋a⦌) (i j : Fin (a + 1))
    (hi : θ.toOrderHom 0 = i) (hj : θ.toOrderHom 1 = j)
    (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) :
    edgeHomAlong θ i j hi hj e = edgePull (B.map θ).hom
      (congrArg CommRingCat.Hom.hom (simp_pos_comp θ 0 i hi))
      (congrArg CommRingCat.Hom.hom (simp_pos_comp θ 1 j hj)) e := by
  subst i j
  apply pull_hom_ext
  intro v
  let p := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  let q := B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (θ.toOrderHom 1))
  let t := B.map θ
  let u := pullComp p t q (simp_pos_comp θ 1 _ rfl) N
  have hinv : u.inv (pullGen q.hom N v) = pullGen t.hom (Pull p.hom N) (pullGen p.hom N v) :=
    inverse_pullComp_gen p t q (simp_pos_comp θ 1 _ rfl) N v
  let v' := pullGen p.hom N v
  have hmap := pullMap_gen t.hom e v'
  let p₀ := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let q₀ := B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (θ.toOrderHom 0))
  let c := pullComp p₀ t q₀ (simp_pos_comp θ 0 _ rfl) N
  exact (congrArg (fun z => c.hom.hom (((extendScalars t.hom).map e).hom z)) hinv).trans
    ((congrArg c.hom.hom hmap).trans ((pullBase_pullComp p₀ t q₀ (simp_pos_comp θ 0 _ rfl) N _).symm.trans
      (edgePull_gen t.hom _ _ e v).symm))
end
end

section
open Masullo.PartII.Chapter2
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {N : ModuleCat.{0} (B.obj ⦋0⦌)}
variable (D : BlockMaps B)

private theorem liftAlong_cosimp {a : ℕ} (θ : ⦋1⦌ ⟶ ⦋a⦌) (i j : Fin (a + 1))
    (hi : θ.toOrderHom 0 = i) (hj : θ.toOrderHom 1 = j)
    (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N) :
    liftAlong D θ.toOrderHom 0 1 i j hi hj e = edgeHomAlong θ i j hi hj e := by
  let t := D.map θ.toOrderHom
  let t' := (B.map θ).hom
  let p₀ := (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
  let p₁ := (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let q₀ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom
  let q₁ := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j)).hom
  have h : ∀ (s s' : (B.obj ⦋1⦌) →+* (B.obj ⦋a⦌)), s = s' →
      ∀ (h₀ : s.comp p₀ = q₀) (h₁ : s.comp p₁ = q₁) (h₀' : s'.comp p₀ = q₀) (h₁' : s'.comp p₁ = q₁),
      edgePull s h₀ h₁ e = edgePull s' h₀' h₁' e := by
    rintro s _ rfl _ _ _ _
    rfl
  exact (h t t' (D.map_simplicial θ) _ _ (congrArg CommRingCat.Hom.hom (simp_pos_comp θ 0 i hi))
    (congrArg CommRingCat.Hom.hom (simp_pos_comp θ 1 j hj))).trans
      (edgeHomAlong_eq θ i j hi hj e).symm

private theorem edge_iso_of_block_maps (D : BlockMaps B) (e : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (hn : EdgeHomNormalized e) (hc : EdgeHomCocycle e) :
    ∃ ε : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N, ε.hom = e ∧ StratCocycle B ε := by
  have hn' : liftAlong D mergePos 0 1 0 0 rfl rfl e = 𝟙 (pull B (0 : Fin 1) N) :=
    ((hom_congr_along D mergePos (SimplexCategory.σ (0 : Fin 1)).toOrderHom (by decide)
      0 1 0 0 rfl rfl (by decide) (by decide) e).trans
        (liftAlong_cosimp D (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide) (by decide) e)).trans hn
  have h₁ := liftAlong_cosimp D (SimplexCategory.δ (0 : Fin 3)) 1 2 (by decide) (by decide) e
  have h₂ := liftAlong_cosimp D (SimplexCategory.δ (2 : Fin 3)) 0 1 (by decide) (by decide) e
  have h₃ := liftAlong_cosimp D (SimplexCategory.δ (1 : Fin 3)) 0 2 (by decide) (by decide) e
  have hc' : raw12 D e ≫ raw01 D e = raw02 D e :=
    (congrArg₂ (· ≫ ·) h₁ h₂).trans (hc.trans h₃.symm)
  let ε : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N :=
    ⟨e, liftAlong D swapPos 0 1 1 0 (by decide) (by decide) e,
      fold_cocycle_left D e hn' hc', fold_cocycle_right D e hn' hc'⟩
  exact ⟨ε, rfl, hc⟩
end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R) (r : ℕ+)
local notation "B₀" => (cosimp R (Chart.mk ℓ r))

private def chartBlockMaps : BlockMaps B₀ where
  map := fun f => blockMapR ℓ f r
  map_id := fun a => blockMapR_id ℓ a r
  map_comp := fun f g => blockMapR_comp ℓ f g r
  map_simplicial := fun θ => blockMapR_cosimp ℓ θ r

public section
/-- Paper: Complete Theorem I.2.2.3.3, p. 62. Substitution of the first position for the
last, and interchange of the two positions, turn a normalized cocycle of maps into
an isomorphism of the two scalar extensions. -/
theorem edge_iso_of_cocycle {N : ModuleCat.{0} ((B₀).obj ⦋0⦌)}
    (e : pull B₀ (1 : Fin 2) N ⟶ pull B₀ (0 : Fin 2) N)
    (hn : EdgeHomNormalized e) (hc : EdgeHomCocycle e) :
    ∃ ε : pull B₀ (1 : Fin 2) N ≅ pull B₀ (0 : Fin 2) N, ε.hom = e ∧ StratCocycle B₀ ε :=
  edge_iso_of_block_maps (chartBlockMaps ℓ r) e hn hc
end
end
end Masullo.Complete.Crystals
