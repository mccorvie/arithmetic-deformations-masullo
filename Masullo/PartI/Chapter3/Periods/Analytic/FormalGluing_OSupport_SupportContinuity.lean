module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_SupportContinuity_Imports

/-!
# Continuity of cohomology with support in the special fibre

Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cohomology with support in the
special fibre commutes with directed colimits of rings. This follows from the same statement
for étale cohomology and the long exact sequence of the support complex.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
universe u

section Chase
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {F : I ⥤ CommRingCat.{u}} (c : Cocone F)

/-- Directed colimits of abelian groups are computed on sets. -/
private theorem forget_preserves : PreservesColimitsOfShape I (forget AddCommGrpCat.{u+1}) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u+1, u, u+1} _
  exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits I

private theorem forget_reflects : ReflectsColimitsOfShape I (forget AddCommGrpCat.{u+1}) := by
  have := forget_preserves (I := I)
  have : HasColimitsOfSize.{u, u} AddCommGrpCat.{u+1} := inferInstance
  exact reflectsColimitsOfShape_of_reflectsIsomorphisms

attribute [local instance] forget_preserves forget_reflects

/-- The map of a stage to the colimit, with the colimit itself as its target. -/
private def leg (i : I) : F.obj i ⟶ c.pt := c.ι.app i

/-- Classes at the colimit come from a stage and relations are seen at a stage. -/
private structure Germs (G : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}) : Prop where
  onto : ∀ x : G.obj c.pt, ∃ (i : I) (y : G.obj (F.obj i)), G.map (leg c i) y = x
  sep : ∀ (i : I) (y : G.obj (F.obj i)), G.map (leg c i) y = 0 →
    ∃ (j : I) (h : i ≤ j), G.map (F.map (homOfLE h)) y = 0

variable {c}
private theorem germs_iff (G : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}) :
    Germs c G ↔ Nonempty (IsColimit (G.mapCocone c)) := by
  constructor
  · intro h
    refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u+1}) ?_⟩
    refine Types.FilteredColimit.isColimitOf _ _ (fun x ↦ ?_) (fun i j x y e ↦ ?_)
    · obtain ⟨i, y, hy⟩ := h.onto x
      exact ⟨i, y, hy.symm⟩
    · obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
      have e1 (l : I) (hl : l ≤ k) (z : G.obj (F.obj l)) :
          G.map (leg c k) (G.map (F.map (homOfLE hl)) z) = G.map (leg c l) z := by
        rw [← ConcreteCategory.comp_apply, ← G.map_comp, leg, leg, c.w]
      obtain ⟨q, hq, hz⟩ := h.sep k
        (G.map (F.map (homOfLE hi)) x - G.map (F.map (homOfLE hj)) y) (by
          rw [map_sub, e1, e1]; exact sub_eq_zero.mpr e)
      rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← G.map_comp, ← G.map_comp, ← F.map_comp, ← F.map_comp] at hz
      exact ⟨q, homOfLE (hi.trans hq), homOfLE (hj.trans hq), hz⟩
  · rintro ⟨h⟩
    have h' := isColimitOfPreserves (forget AddCommGrpCat.{u+1}) h
    constructor
    · intro x
      exact Types.jointly_surjective_of_isColimit h' x
    · intro i y hy
      obtain ⟨j, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h' (i := i) (j := i)
        (xi := y) (xj := (0 : G.obj (F.obj i)))).mp (Eq.trans (show G.map (leg c i) y = 0 from hy)
          (map_zero (G.map (leg c i)).hom).symm)
      exact ⟨j, leOfHom f, Eq.trans (show G.map (F.map f) y = G.map (F.map g) 0 from e)
        (map_zero (G.map (F.map g)).hom)⟩

variable {P : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}}

private theorem nat_apply {P Q : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}} (a : P ⟶ Q)
    {A B : CommRingCat.{u}} (f : A ⟶ B) (x : P.obj A) :
    a.app B (P.map f x) = Q.map f (a.app A x) :=
  ConcreteCategory.congr_hom (a.naturality f) x

private theorem two {i j k : I} (h : i ≤ j) (h' : j ≤ k) (x : P.obj (F.obj i)) :
    P.map (F.map (homOfLE h')) (P.map (F.map (homOfLE h)) x) =
      P.map (F.map (homOfLE (h.trans h'))) x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← F.map_comp]; rfl

private theorem fin {i j : I} (h : i ≤ j) (x : P.obj (F.obj i)) :
    P.map (leg c j) (P.map (F.map (homOfLE h)) x) = P.map (leg c i) x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, leg, leg, c.w]

/-- the five lemma for germs: `X → Y → K → Q → R` exact at `Y, K, Q` -/
private theorem five {X Y K Q R : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}}
    (r : X ⟶ Y) (d : Y ⟶ K) (a : K ⟶ Q) (b : Q ⟶ R)
    (hrd : ∀ A (y : Y.obj A), d.app A y = 0 ↔ ∃ x, r.app A x = y)
    (hda : ∀ A (y : K.obj A), a.app A y = 0 ↔ ∃ x, d.app A x = y)
    (hab : ∀ A (y : Q.obj A), b.app A y = 0 ↔ ∃ x, a.app A x = y)
    (hX : Germs c X) (hY : Germs c Y) (hQ : Germs c Q) (hR : Germs c R) : Germs c K := by
  constructor
  · intro x
    obtain ⟨i, e, he⟩ := hQ.onto (a.app _ x)
    obtain ⟨j, hj, hz⟩ := hR.sep i (b.app _ e) (by
      rw [← nat_apply, he]; exact (hab _ _).mpr ⟨x, rfl⟩)
    rw [← nat_apply, hab] at hz
    obtain ⟨k, hk⟩ := hz
    have h0 : a.app _ (x - K.map (leg c j) k) = 0 := by
      rw [map_sub, nat_apply, hk, fin, he, sub_self]
    obtain ⟨y, hy⟩ := (hda _ _).mp h0
    obtain ⟨l, y', rfl⟩ := hY.onto y
    obtain ⟨m, hjm, hlm⟩ := exists_ge_ge j l
    refine ⟨m, K.map (F.map (homOfLE hjm)) k + K.map (F.map (homOfLE hlm)) (d.app _ y'), ?_⟩
    rw [map_add, fin, fin, ← nat_apply, hy, add_sub_cancel]
  · intro i k hk
    obtain ⟨j, hj, hz⟩ := hQ.sep i (a.app _ k) (by rw [← nat_apply, hk, map_zero])
    rw [← nat_apply, hda] at hz
    obtain ⟨y, hy⟩ := hz
    have h0 : d.app _ (Y.map (leg c j) y) = 0 := by rw [nat_apply, hy, fin, hk]
    obtain ⟨x, hx⟩ := (hrd _ _).mp h0
    obtain ⟨l, x', rfl⟩ := hX.onto x
    obtain ⟨m, hjm, hlm⟩ := exists_ge_ge j l
    obtain ⟨q, hq, hz⟩ := hY.sep m
      (Y.map (F.map (homOfLE hjm)) y - r.app _ (X.map (F.map (homOfLE hlm)) x')) (by
        rw [map_sub, fin, ← nat_apply r, fin, hx, sub_self])
    refine ⟨q, (hj.trans hjm).trans hq, ?_⟩
    rw [map_sub, sub_eq_zero, ← nat_apply] at hz
    have := congrArg (d.app _) hz
    rw [(hrd _ _).mpr ⟨_, rfl⟩, nat_apply, nat_apply, hy, two, two] at this
    exact this

/-- colimit of localizations -/
private theorem away_colimit (p : ℕ) (hc : IsColimit c) :
    Nonempty (IsColimit ((away.{u} p).mapCocone c)) := by
  have hu (A : CommRingCat.{u}) : IsUnit (p : (away p).obj A) := by
    have : IsUnit (algebraMap A (Localization.Away (p : A)) p) :=
      IsLocalization.Away.algebraMap_isUnit _
    rwa [map_natCast] at this
  have hext {A B : CommRingCat.{u}} (f g : (away p).obj A ⟶ B)
      (h : (toAway p).app A ≫ f = (toAway p).app A ≫ g) : f = g :=
    CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := Localization.Away (p : A))
      (Submonoid.powers (p : A)) (congrArg CommRingCat.Hom.hom h))
  let e (s : Cocone (F ⋙ away p)) : c.pt ⟶ s.pt :=
    hc.desc (Cocone.mk s.pt (Functor.whiskerLeft F (toAway p) ≫ s.ι))
  have he (s : Cocone (F ⋙ away p)) (i : I) :
      c.ι.app i ≫ e s = (toAway p).app (F.obj i) ≫ s.ι.app i := hc.fac _ i
  have hue (s : Cocone (F ⋙ away p)) : IsUnit ((e s).hom (p : c.pt)) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [map_natCast, ← map_natCast (s.ι.app i).hom p]
    exact (hu _).map _
  let d (s : Cocone (F ⋙ away p)) : (away p).obj c.pt ⟶ s.pt :=
    CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away (p : c.pt)) (p : c.pt)
      (g := (e s).hom) (hue s))
  have hd (s : Cocone (F ⋙ away p)) : (toAway p).app c.pt ≫ d s = e s :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ IsLocalization.Away.lift_eq (R := c.pt) (S := Localization.Away (p : c.pt)) _ (hue s) x)
  refine ⟨{ desc := d, fac := fun s i ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
  · apply hext
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (he s i)
    refine (congrArg (· ≫ d s) ((toAway p).naturality (c.ι.app i)).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (c.ι.app i ≫ ·) (hd s))
  · apply hext
    rw [hd]
    refine hc.hom_ext fun i ↦ ?_
    rw [he]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ m) ((toAway p).naturality (c.ι.app i))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg ((toAway p).app (F.obj i) ≫ ·) (hm i))

end Chase

section Sequence
variable (S : ShortComplex (CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ))

/-- The connecting map as a natural transformation. -/
private def conn (hs : ∀ A, (S.map ((evaluation _ _).obj A)).ShortExact) (n : ℕ) : S.X₃ ⋙ homologyFunctor _ (.up ℕ) n ⟶
    S.X₁ ⋙ homologyFunctor _ (.up ℕ) (n+1) where
  app A := (hs A).δ n (n+1) rfl
  naturality A B f := (HomologySequence.δ_naturality (S.mapNatTrans ((evaluation _ _).map f))
    (hs A) (hs B) n (n+1) rfl).symm
end Sequence

/-- An injection of nonnegative complexes is injective on cohomology in degree zero. -/
private theorem mono_zero {K L : CochainComplex AddCommGrpCat.{u+1} ℕ} (f : K ⟶ L) [Mono f] :
    Mono (homologyMap f 0) := by
  have h : Mono (homologyMap f 0 ≫ L.isoHomologyπ₀.inv) := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality]
    infer_instance
  exact mono_of_mono (homologyMap f 0) L.isoHomologyπ₀.inv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cohomology with support in the special fibre
commutes with directed colimits of rings. -/
public theorem supported_continuity {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {F : I ⥤ CommRingCat.{u}} (c : Cocone F) (hc : IsColimit c)
    (p m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((supported p (etale.{u} m) ⋙
      homologyFunctor _ (.up ℕ) n).mapCocone c)) := by
  let S := sequence p (etale.{u} m)
  have hs (A : CommRingCat.{u}) : (S.map ((evaluation _ _).obj A)).ShortExact :=
    (supported_exact p _ (etale_epi p m)).map_of_exact _
  let a (n : ℕ) := Functor.whiskerRight S.f (homologyFunctor AddCommGrpCat (.up ℕ) n)
  let b (n : ℕ) := Functor.whiskerRight S.g (homologyFunctor AddCommGrpCat (.up ℕ) n)
  have hE (n : ℕ) : Germs c (S.X₂ ⋙ homologyFunctor _ (.up ℕ) n) :=
    (germs_iff _).mpr (etale_continuity c hc m n)
  have hE' (n : ℕ) : Germs c (S.X₃ ⋙ homologyFunctor _ (.up ℕ) n) := by
    obtain ⟨hl⟩ := away_colimit p hc
    have := (germs_iff _).mpr (etale_continuity _ hl m n)
    exact ⟨this.1, this.2⟩
  have hx {T : ShortComplex AddCommGrpCat.{u+1}} (h : T.Exact) (y : T.X₂) :
      T.g y = 0 ↔ ∃ x, T.f x = y :=
    ⟨(ShortComplex.ab_exact_iff _).mp h y, by
      rintro ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom T.zero x⟩
  have hab (n : ℕ) (A) (y : (S.X₂ ⋙ homologyFunctor _ (.up ℕ) n).obj A) :
      (b n).app A y = 0 ↔ ∃ x, (a n).app A x = y := hx ((hs A).homology_exact₂ n) y
  apply (germs_iff _).mp
  cases n with
  | zero =>
    let Z : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
      (Functor.const _).obj (AddCommGrpCat.of PUnit)
    have hZ : Germs c Z := by
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨fun x ↦ ⟨i, x, rfl⟩, fun i y _ ↦ ⟨i, le_rfl, rfl⟩⟩
    refine five (𝟙 Z) (0 : Z ⟶ _) (a 0) (b 0) (fun A y ↦ ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ rfl⟩)
      (fun A y ↦ ?_) (hab 0) hZ hZ (hE 0) (hE' 0)
    have hm := (hs A).mono_f
    have : Mono (homologyMap (S.f.app A) 0) := by
      exact @mono_zero _ _ (S.f.app A) hm
    constructor
    · intro hy
      exact ⟨PUnit.unit, ((AddCommGrpCat.mono_iff_injective _).mp this
        (hy.trans (map_zero _).symm)).symm⟩
    · rintro ⟨x, rfl⟩
      exact map_zero ((a 0).app A).hom
  | succ n =>
    refine five (b n) (conn S hs n) (a (n+1)) (b (n+1)) ?_ ?_ (hab (n+1)) (hE n) (hE' n) (hE _) (hE' _)
    · exact fun A y ↦ hx ((hs A).homology_exact₃ n (n+1) rfl) y
    · exact fun A y ↦ hx ((hs A).homology_exact₁ n (n+1) rfl) y

/-- A map into a directed colimit is a quasi-isomorphism if all maps into its stages are
isomorphisms on cochains. -/
private theorem through (P : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {F : I ⥤ CommRingCat.{u}} (c : Cocone F)
    (hP : ∀ n, Germs c (P ⋙ homologyFunctor _ (.up ℕ) n)) {R : CommRingCat.{u}}
    (v : (Functor.const I).obj R ⟶ F) (hv : ∀ i, IsIso (P.map (v.app i)))
    (w : R ⟶ c.pt) (hw : ∀ i, v.app i ≫ c.ι.app i = w) : QuasiIso (P.map w) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let G := P ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
  have hG (i : I) : Function.Bijective (G.map (v.app i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs (IsIso ((homologyFunctor AddCommGrpCat (.up ℕ) n).map (P.map (v.app i)))))
  have hc (i : I) (x : G.obj R) : G.map (leg c i) (G.map (v.app i) x) = G.map w x := by
    rw [← ConcreteCategory.comp_apply, ← G.map_comp]
    exact congrArg (fun k ↦ G.map k x) (hw i)
  have hF {i j : I} (h : i ≤ j) (x : G.obj R) :
      G.map (F.map (homOfLE h)) (G.map (v.app i) x) = G.map (v.app j) x := by
    rw [← ConcreteCategory.comp_apply, ← G.map_comp]
    refine congrArg (fun k ↦ G.map k x) ?_
    exact (v.naturality (homOfLE h)).symm.trans (Category.id_comp _)
  refine (ConcreteCategory.isIso_iff_bijective (G.map w)).mpr ⟨?_, fun x ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (G.map w).hom).mpr fun x hx ↦ ?_
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j, h, hz⟩ := (hP n).sep i (G.map (v.app i) x) ((hc i x).trans hx)
    refine (hG j).1 (((hF h x).symm.trans hz).trans (map_zero (G.map (v.app j)).hom).symm)
  · obtain ⟨i, y, rfl⟩ := (hP n).onto x
    obtain ⟨z, rfl⟩ := (hG i).2 y
    exact ⟨z, (hc i z).symm⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If `R` maps to a directed diagram of rings, and each of
these maps is an isomorphism on cochains with support in the special fibre, then the map of
`R` to the colimit is a quasi-isomorphism on these cochains. -/
public theorem supported_quasi_colimit (p m : ℕ) [NeZero m] {R : CommRingCat.{u}} {I : Type u}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] {F : I ⥤ CommRingCat.{u}} (c : Cocone F) (hc : IsColimit c)
    (v : (Functor.const I).obj R ⟶ F) (hv : ∀ i, IsIso ((supported p (etale.{u} m)).map (v.app i)))
    (w : R ⟶ c.pt) (hw : ∀ i, v.app i ≫ c.ι.app i = w) :
    QuasiIso ((supported p (etale.{u} m)).map w) :=
  through _ c (fun n ↦ (germs_iff _).mpr (supported_continuity c hc p m n)) v hv w hw
end Masullo.Complete.BettiLattices.FormalGluing.Support
