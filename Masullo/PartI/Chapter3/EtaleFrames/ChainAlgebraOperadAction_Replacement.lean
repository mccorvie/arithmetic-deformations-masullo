module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_External
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Simplicial replacement for the diagram on finite sets and injections

In the homotopy colimit construction we use the skeleton consisting of
the finite ordinals. The coefficient of a string of injections is the
complex at its initial object. A simplicial operator need only transport
that coefficient along the initial part of the string. Totalization
normalizes in the simplicial direction and takes direct sums.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂ AlgebraicTopology
open Masullo.ADII.Higher
open scoped Simplicial

section Total

local notation "c" => ComplexShape.up ℤ
local notation "down" => ComplexShape.embeddingDownNat

/-- Normalize a simplicial object of arbitrary cochain complexes in the
simplicial direction, placing Moore degree p in cochain degree -p. -/
@[expose] def mooreRows (R : Type) [CommRing R] :
    SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) ⥤ CochainComplex (CochainComplex (ModuleCat.{0} R) ℤ) ℤ :=
  normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ) ⋙ (down).extendFunctor _

/-- Direct-sum totalization for simplicial unbounded cochain complexes. -/
@[expose] def simplicialTotal (R : Type) [CommRing R] :
    SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  mooreRows R ⋙ totalFunctor _ c c c

variable {R : Type} [CommRing R] (X : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))

/-- Identification of simplicial Moore degree p with row -p. -/
@[expose] def rowIso (p : ℕ) : ((mooreRows R).obj X).X (-↑p) ≅
    ((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).obj X).X p :=
  ((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).obj X).extendXIso down
    (ComplexShape.embeddingDownNat_f p)

/-- The summand with simplicial degree p and internal degree q. -/
@[expose] def summand (p : ℕ) (q n : ℤ) (e : q - p = n) :
    (((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).obj X).X p).X q ⟶ ((simplicialTotal R).obj X).X n :=
  (rowIso X p).inv.f q ≫
    ιTotal ((mooreRows R).obj X) c (-(p : ℤ)) q n (show -(p:ℤ)+q = n by omega)

theorem summand_natural {Y : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)} (f : X ⟶ Y)
    (p : ℕ) (q n : ℤ) (e : q - p = n) :
    summand X p q n e ≫ ((simplicialTotal R).map f).f n =
      (((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).map f).f p).f q ≫ summand Y p q n e := by
  let g := (normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).map f
  have h : (((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).obj X).extendXIso down
      (ComplexShape.embeddingDownNat_f p)).inv ≫ (extendMap g down).f (-↑p) =
      g.f p ≫ (((normalizedMooreComplex (CochainComplex (ModuleCat.{0} R) ℤ)).obj Y).extendXIso down
        (ComplexShape.embeddingDownNat_f p)).inv := by
    rw [extendMap_f g down (ComplexShape.embeddingDownNat_f p), Iso.inv_hom_id_assoc]
  have hq := congrArg (fun u ↦ HomologicalComplex.Hom.f u q) h
  simp only [comp_f] at hq
  unfold summand rowIso
  change _ ≫ (total.map (extendMap g down) c).f n = _
  erw [Category.assoc, ιTotal_map, ← Category.assoc, hq, Category.assoc]

/-- Differential on every summand of the reindexed Moore bicomplex.
The internal differential has the sign of the horizontal degree. -/
theorem total_d (i q n : ℤ) (e : i + q = n) :
    let K := (mooreRows R).obj X
    ιTotal K c i q n e ≫ ((simplicialTotal R).obj X).d n (n+1) =
      (K.d i (i+1)).f q ≫ ιTotal K c (i+1) q (n+1) (show i+1+q = n+1 by omega) +
        i.negOnePow • ((K.X i).d q (q+1) ≫
          ιTotal K c i (q+1) (n+1) (show i+(q+1) = n+1 by omega)) := by
  let K := (mooreRows R).obj X
  change ιTotal K c i q n e ≫ (D₁ K c n (n+1) + D₂ K c n (n+1)) = _
  rw [Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq K c (show (c).Rel i (i+1) by rfl) q _ (show i+1+q = n+1 by omega),
    d₂_eq K c i (show (c).Rel q (q+1) by rfl) _ (show i+(q+1) = n+1 by omega)]
  simp
  rfl

end Total

namespace InjectionBar

/-- A simplex in the nerve of the category of finite ordinals and injections. -/
structure Flag (s : SimplexCategory) where
  size : Fin (s.len + 1) → ℕ
  arrow {i j : Fin (s.len + 1)} : i ≤ j → Fin (size i) ↪ Fin (size j)
  refl (i) : arrow (le_refl i) = Function.Embedding.refl _
  trans {i j k} (h : i ≤ j) (g : j ≤ k) : arrow (h.trans g) = (arrow h).trans (arrow g)

variable {s t u : SimplexCategory}

/-- Precompose a string of injections with a monotone map. -/
@[expose] def Flag.pull (F : Flag t) (f : s ⟶ t) : Flag s where
  size i := F.size (f.toOrderHom i)
  arrow h := F.arrow (f.toOrderHom.monotone h)
  refl i := F.refl (f.toOrderHom i)
  trans h g := F.trans (f.toOrderHom.monotone h) (f.toOrderHom.monotone g)

/-- The initial ordinal of a string. -/
@[expose] def Flag.start (F : Flag s) := FintypeCat.of (Fin (F.size 0))

variable {R : CommRingCat.{0}} (A : ChainAlgebra R)

/-- Transport coefficients when the initial vertex changes. -/
@[expose] def transport (F : Flag t) (f : s ⟶ t) :
    A.level F.start ⟶ A.level (F.pull f).start :=
  A.rename (I := F.start) (J := (F.pull f).start) (F.arrow (Fin.zero_le (f.toOrderHom 0)))

theorem transport_id (F : Flag s) : transport A F (𝟙 s) = 𝟙 (A.level F.start) := by
  unfold transport
  erw [F.refl, A.rename_id]

theorem transport_comp (F : Flag u) (f : s ⟶ t) (g : t ⟶ u) :
    transport A F (f ≫ g) = transport A F g ≫ transport A (F.pull g) f := by
  unfold transport
  erw [← A.rename_comp]
  exact congrArg (fun v ↦ A.rename (I := F.start) (J := (F.pull (f ≫ g)).start) v)
    (F.trans (Fin.zero_le (g.toOrderHom 0)) (g.toOrderHom.monotone (Fin.zero_le (f.toOrderHom 0))))

/-- Direct sum with one copy of each initial coefficient complex. -/
@[expose] def row (s : SimplexCategory) : CochainComplex (ModuleCat.{0} R) ℤ :=
  ∐ fun F : Flag s ↦ A.level F.start

@[expose] def ι (F : Flag s) : A.level F.start ⟶ row A s :=
  Sigma.ι (fun F : Flag s ↦ A.level F.start) F

@[expose] def restrict (f : s ⟶ t) : row A t ⟶ row A s :=
  Sigma.desc fun F : Flag t ↦ transport A F f ≫ ι A (F.pull f)

theorem ι_restrict (F : Flag t) (f : s ⟶ t) :
    ι A F ≫ restrict A f = transport A F f ≫ ι A (F.pull f) :=
  Sigma.ι_comp_desc _ _

theorem row_ext {Y : CochainComplex (ModuleCat.{0} R) ℤ} {f g : row A s ⟶ Y}
    (h : ∀ F : Flag s, ι A F ≫ f = ι A F ≫ g) : f = g :=
  Sigma.hom_ext f g h

/-- The simplicial replacement of the underlying diagram of complexes. -/
@[expose] def replacement : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) where
  obj s := row A s.unop
  map f := restrict A f.unop
  map_id s := by
    apply row_ext
    intro F
    rw [ι_restrict, Category.comp_id]
    erw [transport_id, Category.id_comp]
    rfl
  map_comp f g := by
    apply row_ext
    intro F
    rw [ι_restrict, ← Category.assoc, ι_restrict, Category.assoc, ι_restrict,
      show (f ≫ g).unop = g.unop ≫ f.unop by rfl, transport_comp]
    exact Category.assoc _ _ _

variable {A} {B D : ChainAlgebra R} (f : A ⟶ B)

/-- Apply the map of coefficients at the first object of each string. -/
@[expose] def rowMap (s : SimplexCategory) : row A s ⟶ row B s :=
  Sigma.desc fun F : Flag s ↦ f.app F.start ≫ ι B F

theorem ι_rowMap (F : Flag s) : ι A F ≫ rowMap f s = f.app F.start ≫ ι B F :=
  Sigma.ι_comp_desc _ _

theorem restrict_rowMap (g : s ⟶ t) :
    restrict A g ≫ rowMap f s = rowMap f t ≫ restrict B g := by
  apply row_ext
  intro F
  rw [← Category.assoc, ← Category.assoc, ι_restrict, ι_rowMap, Category.assoc,
    ι_rowMap, Category.assoc, ι_restrict, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun u ↦ u ≫ ι B (F.pull g))
    (f.natural (I := F.start) (J := (F.pull g).start) (F.arrow (Fin.zero_le (g.toOrderHom 0))))

/-- Strict functoriality before taking the total complex. -/
@[expose] def simplicial (R : CommRingCat.{0}) :
    ChainAlgebra R ⥤ SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) where
  obj := replacement
  map f := { app := fun s ↦ rowMap f s.unop, naturality := fun _ _ g ↦ restrict_rowMap f g.unop }
  map_id A := by
    ext1 s
    change rowMap (𝟙 A) s.unop = 𝟙 _
    apply row_ext
    intro F
    rw [ι_rowMap, Category.comp_id]
    exact Category.id_comp _
  map_comp f g := by
    ext1 s
    change rowMap (f ≫ g) s.unop = rowMap f s.unop ≫ rowMap g s.unop
    apply row_ext
    intro F
    rw [ι_rowMap, ← Category.assoc, ι_rowMap, Category.assoc, ι_rowMap]
    exact Category.assoc _ _ _

/-- Normalized direct-sum realization of the simplicial replacement. -/
@[expose] def realization (R : CommRingCat.{0}) :
    ChainAlgebra R ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  simplicial R ⋙ simplicialTotal R

section OrderedSum

open BarrattEccles Equiv

/-- The two enumerations of the disjoint union in arity two. -/
@[expose] def enumerate (σ : Perm (Fin 2)) (m n : ℕ) :
    Fin m ⊕ Fin n ≃ Fin (m+n) :=
  if σ = 1 then finSumFinEquiv else
    (sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))

variable (F G : Flag s) (w : Fin (s.len+1) → Perm (Fin 2))

/-- Number the union at each vertex using the permutation at that vertex. -/
@[expose] def number (i : Fin (s.len+1)) := enumerate (w i) (F.size i) (G.size i)

/-- Transport the block sum of two arrows through the enumerations at
both ends. The word may change order along any arrow. -/
@[expose] def joinArrow {i j : Fin (s.len+1)} (h : i ≤ j) :
    Fin (F.size i + G.size i) ↪ Fin (F.size j + G.size j) :=
  (number F G w i).symm.toEmbedding.trans
    (((F.arrow h).sumMap (G.arrow h)).trans (number F G w j).toEmbedding)

theorem joinArrow_apply {i j : Fin (s.len+1)} (h : i ≤ j) (x : Fin (F.size i) ⊕ Fin (G.size i)) :
    joinArrow F G w h (number F G w i x) =
      number F G w j (Sum.map (F.arrow h) (G.arrow h) x) := by
  change number F G w j (Sum.map _ _ ((number F G w i).symm (number F G w i x))) = _
  rw [Equiv.symm_apply_apply]

/-- Ordered block sum on strings, indexed by an arbitrary simplex of EΣ₂. -/
@[expose] def join : Flag s where
  size i := F.size i + G.size i
  arrow h := joinArrow F G w h
  refl i := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨x,rfl⟩ := (number F G w i).surjective x
    rw [joinArrow_apply, F.refl, G.refl]
    cases x <;> rfl
  trans {i j k} h g := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨x,rfl⟩ := (number F G w i).surjective x
    rw [Function.Embedding.trans_apply, joinArrow_apply, joinArrow_apply, joinArrow_apply,
      F.trans h g, G.trans h g]
    cases x <;> rfl

theorem join_pull (g : t ⟶ s) :
    (join F G w).pull g = join (F.pull g) (G.pull g) (w ∘ g.toOrderHom) := rfl

local notation "FG" => FintypeCat.of (Sum F.start G.start)

/-- The ordered union of the initial sets identifies the target of the
external product with the initial coefficient of the output flag. -/
@[expose] def sortMap (A : ChainAlgebra R) :
    A.level FG ⟶ A.level (join F G w).start :=
  A.rename (I := FG) (J := (join F G w).start) (number F G w 0).toEmbedding

theorem sortMap_transport (A : ChainAlgebra R) (g : t ⟶ s) :
    sortMap F G w A ≫ transport A (join F G w) g =
      A.rename (I := FG) (J := FintypeCat.of (Sum (F.pull g).start (G.pull g).start))
        ((F.arrow (Fin.zero_le (g.toOrderHom 0))).sumMap (G.arrow (Fin.zero_le (g.toOrderHom 0)))) ≫
        sortMap (F.pull g) (G.pull g) (w ∘ g.toOrderHom) A := by
  unfold sortMap transport
  erw [← A.rename_comp, ← A.rename_comp]
  apply congrArg (fun u ↦ A.rename (I := FG) (J := ((join F G w).pull g).start) u)
  exact Function.Embedding.ext (joinArrow_apply F G w (Fin.zero_le (g.toOrderHom 0)))

/-- The binary simplicial operation on coefficients, before applying
the normalized shuffle. -/
@[expose] def pair (A : ChainAlgebra R) (p q : ℤ) :
    (A.level F.start).X p →ₗ[R] (A.level G.start).X q →ₗ[R]
      (A.level (join F G w).start).X (p+q) :=
  (A.mul F.start G.start p q).compr₂ ((sortMap F G w A).f (p+q)).hom

theorem pair_natural (p q : ℤ) (x : (A.level F.start).X p) (y : (A.level G.start).X q) :
    (f.app (join F G w).start).f (p+q) (pair F G w A p q x y) =
      pair F G w B p q ((f.app F.start).f p x) ((f.app G.start).f q y) := by
  have h : sortMap F G w A ≫ f.app (join F G w).start = f.app FG ≫ sortMap F G w B :=
    f.natural (I := FG) (J := (join F G w).start) (number F G w 0).toEmbedding
  have hx := ConcreteCategory.congr_hom (congrArg (fun u ↦ HomologicalComplex.Hom.f u (p+q)) h)
    (A.mul F.start G.start p q x y)
  simp only [comp_f, ConcreteCategory.comp_apply, f.mul] at hx
  exact hx

theorem pair_transport (A : ChainAlgebra R) (g : t ⟶ s) (p q : ℤ)
    (x : (A.level F.start).X p) (y : (A.level G.start).X q) :
    (transport A (join F G w) g).f (p+q) (pair F G w A p q x y) =
      pair (F.pull g) (G.pull g) (w ∘ g.toOrderHom) A p q
        ((transport A F g).f p x) ((transport A G g).f q y) := by
  have h := sortMap_transport F G w A g
  have hx := ConcreteCategory.congr_hom (congrArg (fun u ↦ HomologicalComplex.Hom.f u (p+q)) h)
    (A.mul F.start G.start p q x y)
  simp only [comp_f, ConcreteCategory.comp_apply] at hx
  refine hx.trans ?_
  exact congrArg ((sortMap (F.pull g) (G.pull g) (w ∘ g.toOrderHom) A).f (p+q))
    (A.laws.natural (I := F.start) (J := G.start) (K := (F.pull g).start)
      (L := (G.pull g).start) (F.arrow (Fin.zero_le (g.toOrderHom 0)))
      (G.arrow (Fin.zero_le (g.toOrderHom 0))) p q x y)

/-- Evaluation of the simplicial binary operation in the indicated
coproduct summand. The simplex can have arbitrary dimension. -/
@[expose] def entry (A : ChainAlgebra R) (a : («EΣ» 2).obj (Opposite.op s)) (p q : ℤ) :
    (A.level F.start).X p →ₗ[R] (A.level G.start).X q →ₗ[R] (row A s).X (p+q) :=
  (pair F G (word _ _ a) A p q).compr₂ ((ι A (join F G (word _ _ a))).f (p+q)).hom

theorem entry_natural (a : («EΣ» 2).obj (Opposite.op s)) (p q : ℤ)
    (x : (A.level F.start).X p) (y : (A.level G.start).X q) :
    (rowMap f s).f (p+q) (entry F G A a p q x y) =
      entry F G B a p q ((f.app F.start).f p x) ((f.app G.start).f q y) := by
  let k := word _ _ a
  have h := congrArg (fun u ↦ HomologicalComplex.Hom.f u (p+q)) (ι_rowMap f (join F G k))
  refine (ConcreteCategory.congr_hom h (pair F G k A p q x y)).trans ?_
  exact congrArg ((ι B (join F G k)).f (p+q)) (pair_natural f F G k p q x y)

theorem entry_restrict (A : ChainAlgebra R) (a : («EΣ» 2).obj (Opposite.op s)) (g : t ⟶ s)
    (p q : ℤ) (x : (A.level F.start).X p) (y : (A.level G.start).X q) :
    (restrict A g).f (p+q) (entry F G A a p q x y) =
      entry (F.pull g) (G.pull g) A ((«EΣ» 2).map g.op a) p q
        ((transport A F g).f p x) ((transport A G g).f q y) := by
  let k := word _ _ a
  have h := congrArg (fun u ↦ HomologicalComplex.Hom.f u (p+q)) (ι_restrict A (join F G k) g)
  refine (ConcreteCategory.congr_hom h (pair F G k A p q x y)).trans ?_
  exact congrArg ((ι A ((join F G k).pull g)).f (p+q)) (pair_transport F G k A g p q x y)

end OrderedSum

end InjectionBar

end Masullo.Complete.EInfinity
