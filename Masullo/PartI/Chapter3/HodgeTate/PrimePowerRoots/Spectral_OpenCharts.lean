module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmoothSite
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_OpenCharts_Imports

/-! Complete Proposition I.3.1.4.2, p. 81. Restriction of smooth affine chart
presheaves to the affine opens of a scheme. -/

noncomputable section

namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.OpenCharts

open CategoryTheory Limits AlgebraicGeometry Opposite Descent.SmallCharts

section

variable {Y : Scheme.{0}}
local notation "B" => OrderDual (Set.Elem (Scheme.affineOpens Y))
local notation "O" i:arg =>
  (@Subtype.val (Scheme.Opens Y) (fun W => W ∈ Scheme.affineOpens Y) (OrderDual.ofDual (i : B)))

/-- Only intersections inside a common affine are needed. -/
private theorem affine_inf {i j k : B} (a : i ⟶ j) (b : i ⟶ k) :
    IsAffineOpen (O j ⊓ O k) := by
  have hi : IsAffineOpen (O i) := (OrderDual.ofDual i).property
  have hj : IsAffineOpen (O j) := (OrderDual.ofDual j).property
  have hk : IsAffineOpen (O k) := (OrderDual.ofDual k).property
  have hj' := hj.preimage_of_isOpenImmersion hi.fromSpec (by rw [hi.opensRange_fromSpec]; exact leOfHom a)
  have hk' := hk.preimage_of_isOpenImmersion hi.fromSpec (by rw [hi.opensRange_fromSpec]; exact leOfHom b)
  have H : IsAffineOpen (hi.fromSpec ⁻¹ᵁ (O j ⊓ O k)) := hj'.inf hk'
  have H' := H.image_of_isOpenImmersion hi.fromSpec
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, hi.opensRange_fromSpec,
    inf_eq_right.mpr (inf_le_left.trans (show O j ≤ O i from leOfHom a))] at H'

variable (V : (↥Y.affineOpens)ᵒᵈ ⥤ Cᵒᵖ) (m : (i : (↥Y.affineOpens)ᵒᵈ) → U.obj (V.obj i).unop ⟶ Y)

private theorem lift_map
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    {T : C} (f : U.obj T ⟶ Y) (i : B) (hf : Set.range f ⊆ O i) :
    ∃ a : T ⟶ (V.obj i).unop, U.map a ≫ m i = f := by
  have := ho i
  have h : Set.range f ⊆ Set.range (m i) := by rwa [hr]
  refine ⟨U.preimage (IsOpenImmersion.lift (m i) f h), ?_⟩
  rw [U.map_preimage, IsOpenImmersion.lift_fac]

private theorem factor_eq
    (ho : ∀ i, IsOpenImmersion (m i))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j) {T : C} {i j : B} (a : i ⟶ j)
    (u : T ⟶ (V.obj i).unop) (v : T ⟶ (V.obj j).unop)
    (h : U.map u ≫ m i = U.map v ≫ m j) : V.map a ≫ v.op = u.op := by
  have := ho i
  apply Quiver.Hom.unop_inj
  apply U.map_injective
  rw [unop_comp, U.map_comp, ← cancel_mono (m i), Category.assoc, hn]
  exact h.symm

private theorem exact_comma
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j) (R : Type) [CommRing R] (T : Cᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow V T) (ModuleCat.{0} R) := by
  apply hasExactColimitsOfShape_of_isPseudofiltered
  · intro x y z a b
    let w : B := OrderDual.toDual ⟨O y.left ⊓ O z.left, affine_inf a.left b.left⟩
    have h (k : CostructuredArrow V T) (u : x ⟶ k) :
        U.map x.hom.unop ≫ m x.left = U.map k.hom.unop ≫ m k.left := by
      rw [← CostructuredArrow.w u, unop_comp, U.map_comp, Category.assoc, hn]
    let f := U.map x.hom.unop ≫ m x.left
    have sub (k : CostructuredArrow V T) (u : x ⟶ k) : Set.range f ⊆ O k.left := by
      rw [← hr, show f = _ from h k u]
      exact fun _ ⟨t, e⟩ => ⟨U.map k.hom.unop t, e⟩
    obtain ⟨l, hl⟩ := lift_map V m ho hr f w (fun _ ht => ⟨sub y a ht, sub z b ht⟩)
    let c : y.left ⟶ w := homOfLE (show O w ≤ O y.left from inf_le_left)
    let d : z.left ⟶ w := homOfLE (show O w ≤ O z.left from inf_le_right)
    refine ⟨CostructuredArrow.mk l.op,
      CostructuredArrow.homMk c (factor_eq V m ho @hn c y.hom.unop l ((h y a).symm.trans hl.symm)),
      CostructuredArrow.homMk d (factor_eq V m ho @hn d z.hom.unop l ((h z b).symm.trans hl.symm)),
      CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  · intro x y a b
    exact ⟨y, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

private theorem injective_of_exact_comma {A : Type} [SmallCategory A] {D : Type*} [Category.{0} D]
    (L : A ⥤ D) {R : Type} [CommRing R] (I : D ⥤ ModuleCat.{0} R) (hI : Injective I)
    (h : ∀ T, HasExactColimitsOfShape (CostructuredArrow L T) (ModuleCat.{0} R)) :
    Injective (L ⋙ I) := by
  let E := ModuleCat.{0} R
  have : (L.lan (H := E)).PreservesMonomorphisms := by
    constructor
    intro F G f hf
    have hw (w : D) : Mono ((L.lan.map f).app w) := by
      have := h w
      let P := L.lan ⋙ (evaluation D E).obj w
      have : P.PreservesMonomorphisms :=
        Functor.PreservesMonomorphisms.of_iso (lanEvaluationIsoColimit E L w).symm
      exact P.map_mono f
    exact NatTrans.mono_of_mono_app _
  exact (L.lanAdjunction E).map_injective _ hI

/-- Restriction to affine opens in a slice site preserves injectives when maps
to opens are uniquely determined by containment of the image. -/
public theorem slice_injective {D : Type*} [Category.{0} D] (L : B ⥤ D)
    (image : D → Set Y)
    (hsub : ∀ T i, Subsingleton (L.obj i ⟶ T))
    (hmap : ∀ T i, Nonempty (L.obj i ⟶ T) ↔ image T ⊆ O i)
    {R : Type} [CommRing R] (I : D ⥤ ModuleCat.{0} R) (hI : Injective I) :
    Injective (L ⋙ I) := by
  apply injective_of_exact_comma L I hI
  intro T
  apply hasExactColimitsOfShape_of_isPseudofiltered
  · intro x y z a b
    let w : B := OrderDual.toDual ⟨O y.left ⊓ O z.left, affine_inf a.left b.left⟩
    obtain ⟨l⟩ := (hmap T w).mpr (fun _ ht =>
      ⟨(hmap T y.left).mp ⟨y.hom⟩ ht, (hmap T z.left).mp ⟨z.hom⟩ ht⟩)
    let c : y.left ⟶ w := homOfLE (show O w ≤ O y.left from inf_le_left)
    let d : z.left ⟶ w := homOfLE (show O w ≤ O z.left from inf_le_right)
    refine ⟨CostructuredArrow.mk l, CostructuredArrow.homMk c ?_,
      CostructuredArrow.homMk d ?_, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    · exact (hsub T y.left).elim _ _
    · exact (hsub T z.left).elim _ _
  · intro x y a b
    exact ⟨y, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

/-- Restricting to the affine opens preserves injectives. The left Kan extension
is exact since every span in a pointwise indexing category has a cocone. -/
public theorem restrict_injective
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j)
    {R : Type} [CommRing R] (I : Cᵒᵖ ⥤ ModuleCat.{0} R)
    (hI : Injective I) : Injective (V ⋙ I) := by
  exact injective_of_exact_comma V I hI (exact_comma V m ho hr @hn R)

/-- A test arrow over an affine open contained in the prescribed open. -/
private structure Piece {T : C} (f : U.obj T ⟶ Y) (W : Y.Opens) where
  src : C
  arrow : src ⟶ T
  i : B
  le : O i ≤ W
  leg : src ⟶ (V.obj i).unop
  eq : U.map arrow ≫ f = U.map leg ≫ m i

private theorem pieces_cover
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    {T : C} (f : U.obj T ⟶ Y) (W : Y.Opens) (hf : Set.range f ⊆ W) :
    Sieve.ofArrows (fun d : Piece V m f W => d.src) (fun d => d.arrow) ∈ etaleTopology T := by
  apply mem_etaleTopology_iff.mpr
  intro x
  obtain ⟨_, ⟨L, hL, rfl⟩, hx, hl⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := f x) (hf ⟨x, rfl⟩) W.isOpen
  let i : B := OrderDual.toDual ⟨L, hL⟩
  have := ho i
  have hxi : f x ∈ Set.range (m i) := by rw [hr]; exact hx
  obtain ⟨y, hy⟩ := hxi
  obtain ⟨D, g, l, hg, e, z, hz, _⟩ := exists_etale_chart_lift f (m i) inferInstance hy.symm
  let d : Piece V m f W := ⟨D, g, i, hl, U.preimage l, by rwa [U.map_preimage]⟩
  exact ⟨D, g, Sieve.ofArrows_mk _ _ d, hg, z, hz⟩

variable {R : Type} [CommRing R]

private theorem restrict_leg
    (ho : ∀ i, IsOpenImmersion (m i))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j)
    (I : Sheaf etaleTopology (ModuleCat.{0} R)) (s : Cone (V ⋙ I.obj)) {T : C} {i j : B} (a : i ⟶ j)
    (u : T ⟶ (V.obj i).unop) (v : T ⟶ (V.obj j).unop)
    (h : U.map u ≫ m i = U.map v ≫ m j) :
    s.π.app i ≫ I.obj.map u.op = s.π.app j ≫ I.obj.map v.op := by
  rw [← factor_eq V m ho @hn a u v h, I.obj.map_comp, ← Category.assoc]
  exact congrArg (· ≫ I.obj.map v.op) (s.w a)

private theorem agree
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j)
    (I : Sheaf etaleTopology (ModuleCat.{0} R)) (s : Cone (V ⋙ I.obj)) {T : C} {i j : B}
    (u : T ⟶ (V.obj i).unop) (v : T ⟶ (V.obj j).unop)
    (h : U.map u ≫ m i = U.map v ≫ m j) :
    s.π.app i ≫ I.obj.map u.op = s.π.app j ≫ I.obj.map v.op := by
  let f := U.map u ≫ m i
  have hf : Set.range f ⊆ (O i ⊓ O j : Y.Opens) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    constructor
    · have he : f x ∈ Set.range (m i) := ⟨U.map u x, rfl⟩
      rwa [hr] at he
    · have he : f x ∈ Set.range (m j) := by
        rw [show f = _ from h]
        exact ⟨U.map v x, rfl⟩
      rwa [hr] at he
  apply I.property.hom_ext_ofArrows _ (pieces_cover V m ho hr f _ hf)
  intro d
  rw [Category.assoc, Category.assoc, ← I.obj.map_comp, ← I.obj.map_comp, ← op_comp, ← op_comp]
  refine (restrict_leg V m ho @hn I s (homOfLE (show i ≤ d.i from d.le.trans inf_le_left))
    (d.arrow ≫ u) d.leg ?_).trans
      (restrict_leg V m ho @hn I s (homOfLE (show j ≤ d.i from d.le.trans inf_le_right))
        (d.arrow ≫ v) d.leg ?_).symm
  · rw [U.map_comp, Category.assoc]
    exact d.eq
  · rw [U.map_comp, Category.assoc, ← h]
    exact d.eq

private theorem glue
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j)
    (I : Sheaf etaleTopology (ModuleCat.{0} R)) (s : Cone (V ⋙ I.obj)) {T : C} (f : U.obj T ⟶ Y) :
    ∃! g : s.pt ⟶ I.obj.obj (op T), ∀ d : Piece V m f ⊤,
      g ≫ I.obj.map d.arrow.op = s.π.app d.i ≫ I.obj.map d.leg.op := by
  refine I.property.existsUnique_amalgamation_ofArrows _ (pieces_cover V m ho hr f ⊤
    (fun _ _ => trivial)) (fun d => s.π.app d.i ≫ I.obj.map d.leg.op) ?_
  intro W d e a b hab
  rw [Category.assoc, Category.assoc, ← I.obj.map_comp, ← I.obj.map_comp, ← op_comp, ← op_comp]
  apply agree V m ho hr @hn I s
  rw [U.map_comp, U.map_comp, Category.assoc, Category.assoc, ← d.eq, ← e.eq,
    ← Category.assoc, ← Category.assoc, ← U.map_comp, ← U.map_comp, hab]

/-- A cone on the affine opens extends uniquely to a compatible family on
all smooth affine test schemes mapping to the scheme. -/
public theorem extend_cone
    (ho : ∀ i, IsOpenImmersion (m i))
    (hr : ∀ i, Set.range (m i) = (O i : Set Y))
    (hn : ∀ {i j} (a : i ⟶ j), U.map (V.map a).unop ≫ m i = m j)
    (I : Sheaf etaleTopology (ModuleCat.{0} R)) (s : Cone (V ⋙ I.obj)) :
    ∃! t : ∀ (T : C) (_ : U.obj T ⟶ Y), s.pt ⟶ I.obj.obj (op T),
      (∀ (T D : C) (f : U.obj T ⟶ Y) (g : U.obj D ⟶ Y) (a : D ⟶ T),
        U.map a ≫ f = g → t T f ≫ I.obj.map a.op = t D g) ∧
      ∀ i, t _ (m i) = s.π.app i := by
  have hex := fun T (f : U.obj T ⟶ Y) => glue V m ho hr @hn I s f
  unfold ExistsUnique at hex
  choose t ht hu using hex
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · intro T D f g a h
    apply hu
    intro d
    rw [Category.assoc, ← I.obj.map_comp, ← op_comp]
    exact ht T f ⟨d.src, d.arrow ≫ a, d.i, d.le, d.leg, by
      rw [U.map_comp, Category.assoc, h, d.eq]⟩
  · intro i
    have h := ht _ (m i) ⟨_, 𝟙 _, i, le_top, 𝟙 _, rfl⟩
    exact (cancel_mono (I.obj.map (𝟙 (V.obj i).unop).op)).mp h
  · rintro r ⟨hr₁, hr₂⟩
    funext T f
    apply hu
    intro d
    rw [hr₁ _ _ _ _ _ d.eq, ← hr₂, hr₁ _ _ _ _ _ rfl]

section FiniteCover
open TopologicalSpace

private theorem finite_refinement [NoetherianSpace Y] (U : Y.Opens) :
    ∃ S : Set Y.affineOpens, S.Finite ∧
      ∀ x ∈ U, ∃ i ∈ S, x ∈ i.val ∧ i.val ≤ U := by
  obtain ⟨S, hS, he⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (NoetherianSpace.isCompact (U : Set Y))
  refine ⟨S, hS, fun x hx => ?_⟩
  rw [he] at hx ⊢
  obtain ⟨i, h⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨hi, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨i, hi, hxi, le_iSup_of_le i (le_iSup_of_le hi le_rfl)⟩

/-- Refine the original pairwise overlaps by finitely many affine opens and
retain all affine intersections of the resulting family. For two members
through a point, intersect both with a refinement of the overlap of their
original opens. These intersections lie inside a common affine. -/
private theorem finite_family [NoetherianSpace Y] :
    ∃ P : Set B, P.Finite ∧ (∀ x : Y, ∃ i ∈ P, x ∈ O i) ∧
      (∀ i ∈ P, ∀ j ∈ P, ∀ x ∈ O i ⊓ O j, ∃ k ∈ P, x ∈ O k ∧ i ≤ k ∧ j ≤ k) ∧
      (∀ i ∈ P, ∀ j ∈ P, IsAffineOpen (O i ⊓ O j) → ∃ k ∈ P, O k = O i ⊓ O j) := by
  obtain ⟨S, hS, htop⟩ := finite_refinement (Y := Y) ⊤
  choose D hD hcov using fun i j : Y.affineOpens => finite_refinement (i.val ⊓ j.val)
  let E := S ∪ ⋃ i ∈ S, ⋃ j ∈ S, D i j
  have hE : E.Finite := hS.union (hS.biUnion fun i _ => hS.biUnion fun j _ => hD i j)
  let L := Subtype.val '' E
  let H := sInf '' (𝒫 L)
  have hH : H.Finite := ((hE.image _).powerset).image _
  have hs (i : Y.affineOpens) (hi : i ∈ E) : i.val ∈ H :=
    ⟨{i.val}, Set.singleton_subset_iff.mpr ⟨i, hi, rfl⟩, sInf_singleton⟩
  have hm {A B' : Y.Opens} (ha : A ∈ H) (hb : B' ∈ H) : A ⊓ B' ∈ H := by
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨a ∪ b, Set.union_subset ha hb, sInf_union⟩
  let P : Set B := {i | O i ∈ H ∧ ∃ a ∈ S, O i ≤ a.val}
  have hP : P.Finite :=
    Set.Finite.of_injOn (f := fun i : B => O i) (fun _ h => h.1)
      (fun i _ j _ e => OrderDual.ofDual.injective (Subtype.ext e)) hH
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi, hxi, _⟩ := htop x trivial
    exact ⟨OrderDual.toDual i, ⟨hs i (Or.inl hi), i, hi, le_rfl⟩, hxi⟩
  · rintro i ⟨hi, a, ha, hia⟩ j ⟨hj, b, hb, hjb⟩ x ⟨hxi, hxj⟩
    obtain ⟨c, hc, hxc, hle⟩ := hcov a b x ⟨hia hxi, hjb hxj⟩
    have hce : c ∈ E := Or.inr (Set.mem_biUnion ha (Set.mem_biUnion hb hc))
    have hc' := hs c hce
    let W := OrderDual.toDual c
    let A : B := OrderDual.toDual ⟨O i ⊓ O W, affine_inf (Y := Y) (i := OrderDual.toDual a)
      (j := i) (k := W) (homOfLE hia) (homOfLE (hle.trans inf_le_left))⟩
    let D' : B := OrderDual.toDual ⟨O j ⊓ O W, affine_inf (Y := Y) (i := OrderDual.toDual b)
      (j := j) (k := W) (homOfLE hjb) (homOfLE (hle.trans inf_le_right))⟩
    have h := affine_inf (Y := Y) (i := W) (j := A) (k := D')
      (homOfLE (show O A ≤ O W from inf_le_right)) (homOfLE (show O D' ≤ O W from inf_le_right))
    refine ⟨OrderDual.toDual ⟨O A ⊓ O D', h⟩, ⟨hm (hm hi hc') (hm hj hc'), a, ha,
      inf_le_left.trans (inf_le_left.trans hia)⟩, ⟨⟨hxi, hxc⟩, hxj, hxc⟩,
      (show O A ⊓ O D' ≤ O i from inf_le_left.trans inf_le_left),
      (show O A ⊓ O D' ≤ O j from inf_le_right.trans inf_le_left)⟩
  · rintro i ⟨hi, a, ha, hia⟩ j hj h
    exact ⟨OrderDual.toDual ⟨_, h⟩, ⟨hm hi hj.1, a, ha, inf_le_left.trans hia⟩, rfl⟩

/-- On a noetherian scheme a finite cover can be chosen with filtered
refinements at every point, closed under affine pairwise intersections.
Restriction to that finite diagram preserves injectives. -/
public theorem exists_finite [NoetherianSpace Y] :
    ∃ (P : Set (↥Y.affineOpens)ᵒᵈ) (_ : Finite P) (r : P ⥤ (↥Y.affineOpens)ᵒᵈ),
      (∀ x : Y, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val}) ∧
      ∀ (R : Type) [CommRing R] (M : (↥Y.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R),
        Injective M → Injective (r ⋙ M) := by
  obtain ⟨P, hp, hc, hr, hi⟩ := finite_family (Y := Y)
  let r : P ⥤ (↥Y.affineOpens)ᵒᵈ :=
    (show Monotone (fun i : P => i.val) from fun _ _ h => h).functor
  refine ⟨P, hp, r, ?_, ?_⟩
  · intro x
    refine { cocone_objs := ?_, cocone_maps := ?_, nonempty := ?_ }
    · intro i j
      obtain ⟨k, hk, hx, a, b⟩ := hr _ i.val.property _ j.val.property x ⟨i.property, j.property⟩
      exact ⟨⟨⟨k, hk⟩, hx⟩, homOfLE a, homOfLE b, trivial⟩
    · exact fun _ _ _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
    · obtain ⟨i, hi, hx⟩ := hc x
      exact ⟨⟨⟨i, hi⟩, hx⟩⟩
  · intro R _ M hM
    apply injective_of_exact_comma r M hM
    intro T
    apply hasExactColimitsOfShape_of_isPseudofiltered
    · intro a b c f g
      obtain ⟨k, hk, he⟩ := hi _ b.left.property _ c.left.property
        (affine_inf (Y := Y) (i := a.left.val) (j := b.left.val) (k := c.left.val)
          (r.map f.left) (r.map g.left))
      have h : O T ≤ O k := by rw [he]; exact le_inf (leOfHom b.hom) (leOfHom c.hom)
      let z : CostructuredArrow r T := CostructuredArrow.mk (Y := (⟨k, hk⟩ : P)) (homOfLE h)
      have u : O k ≤ O b.left.val := he.le.trans inf_le_left
      have v : O k ≤ O c.left.val := he.le.trans inf_le_right
      exact ⟨z, CostructuredArrow.homMk (homOfLE u) (Subsingleton.elim _ _),
        CostructuredArrow.homMk (homOfLE v) (Subsingleton.elim _ _),
        CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    · intro a b f g
      exact ⟨b, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

end FiniteCover

end

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.OpenCharts
