module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Bockstein

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (f : A)

section Split

variable (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))

private def etaSeq : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk ((etaComplex f).map S.f) ((etaComplex f).map S.g) (by
    rw [← CategoryTheory.Functor.map_comp, S.zero]
    ext i x
    rfl)

private theorem eta_left (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) :
    (etaSeq f S).Exact ∧ Mono ((etaComplex f).map S.f) := by
  have hi (i : ℤ) : Function.Injective (S.f.f i) :=
    (ModuleCat.mono_iff_injective _).mp (σ i).shortExact.mono_f
  have he (i : ℤ) (x : S.X₂.X i) (hx : S.g.f i x = 0) : ∃ a, S.f.f i a = x :=
    (ShortComplex.moduleCat_exact_iff _).mp (σ i).shortExact.exact x hx
  constructor
  · apply HomologicalComplex.exact_of_degreewise_exact
    intro i
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    change ∀ x, etaMap f S.g i x = 0 → ∃ a, etaMap f S.f i a = x
    intro x hx
    obtain ⟨a,ha⟩ := he i x.val.1 (congrArg (fun z => z.val.1) hx)
    obtain ⟨b,hb⟩ := he (i+1) x.val.2 (congrArg (fun z => z.val.2) hx)
    refine ⟨⟨(a,b), ?_, ?_⟩, Subtype.ext (Prod.ext ha hb)⟩
    · apply hi (i+1)
      change S.f.f (i+1) (S.X₁.d i (i+1) a) = S.f.f (i+1) (f • b)
      rw [← ModuleCat.comp_apply, ← S.f.comm, ModuleCat.comp_apply, ha, map_smul, hb]
      exact x.property.1
    · apply hi (i+1+1)
      change S.f.f (i+1+1) (S.X₁.d (i+1) (i+1+1) b) = S.f.f (i+1+1) 0
      rw [← ModuleCat.comp_apply, ← S.f.comm, ModuleCat.comp_apply, hb, map_zero]
      exact x.property.2
  · apply HomologicalComplex.mono_of_mono_f
    intro i
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    exact Subtype.ext (Prod.ext (hi _ (congrArg (fun z => z.val.1) h))
      (hi _ (congrArg (fun z => z.val.2) h)))

/-- Multiplication by f already lifts degreewise, independently of the connecting map. -/
private theorem lift_smul (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (i : ℤ) (x : etaTerm f S.X₃ i) :
    ∃ w, etaMap f S.g i w = f • x := by
  let y : S.X₂.X i := (σ i).s x.val.1
  have hy : S.g.f i y = x.val.1 := ConcreteCategory.congr_hom (σ i).s_g _
  refine ⟨⟨(f • y,S.X₂.d i (i+1) y),map_smul _ _ _,S.X₂.d_comp_d_apply _ _ _ y⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (map_smul (S.g.f i).hom f y).trans (congrArg (f • ·) hy)
  · change S.g.f (i+1) (S.X₂.d i (i+1) y) = f • x.val.2
    rw [← ModuleCat.comp_apply, ← S.g.comm, ModuleCat.comp_apply, hy]
    exact x.property.1

/-- The cone is killed by f, hence vanishes on inverting f. -/
private theorem cone_killed (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    {L : (CochainComplex (ModuleCat.{u} A) ℤ)} (a : (etaComplex f).obj S.X₂ ⟶ L)
    (b : L ⟶ (etaComplex f).obj S.X₃) (hab : a ≫ b = (etaComplex f).map S.g) :
    f • 𝟙 (Q.obj (cokernel b)) = 0 := by
  have hz : (etaComplex f).map S.g ≫ cokernel.π b = 0 := by
    rw [← hab, Category.assoc, cokernel.condition, comp_zero]
  have he : f • 𝟙 (cokernel b) = 0 := by
    rw [← cancel_epi (cokernel.π b), Linear.comp_smul, Category.comp_id, comp_zero]
    apply HomologicalComplex.hom_ext
    intro i
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨w,hw⟩ := lift_smul f S σ i x
    change f • ((cokernel.π b).f i x) = 0
    rw [← map_smul, show f • x = ((etaComplex f).map S.g).f i w from hw.symm]
    have heq : ((etaComplex f).map S.g).f i ≫ (cokernel.π b).f i = 0 := by
      rw [← HomologicalComplex.comp_f, hz, HomologicalComplex.zero_f]
    exact ConcreteCategory.congr_hom heq (show ((etaComplex f).obj S.X₂).X i from w)
  simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    using congrArg (fun u => Q.map u) he

end Split

section Detection

/-- Detection of vanishing for an f-annihilated cone. Inverting f
kills the cone by the first hypothesis. The second makes multiplication
by f invertible, with no completeness or boundedness conditions. -/
public theorem isZero_of_killed_of_mod (X : (DerivedCategory (ModuleCat.{u} A))) (hk : f • 𝟙 X = 0)
    (hm : IsZero ((koszulMod f).obj X)) : IsZero X := by
  obtain ⟨a,b,ht⟩ := koszulMod_triangle f X
  have hi : IsIso (f • 𝟙 X) := (Triangle.isZero₃_iff_isIso₁ _ ht).mp hm
  apply (IsZero.iff_id_eq_zero X).mpr
  rw [← cancel_mono (f • 𝟙 X), Category.id_comp, zero_comp]
  exact hk

private theorem comparison_iso (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (hz : ∀ i, HomologicalComplex.homologyMap
      ((koszulModComplex f).map (homOfDegreewiseSplit S σ)) i = 0) :
    ∃ d, Triangle.mk (Q.map ((etaComplex f).map S.f)) (Q.map ((etaComplex f).map S.g)) d ∈
      distTriang _ := by
  let u := (etaComplex f).map S.f
  let v := (etaComplex f).map S.g
  have h : u ≫ v = 0 := (etaSeq f S).zero
  obtain ⟨he,hi⟩ := eta_left f S σ
  let a := cokernel.π u
  let b := cokernel.desc u v h
  have hab : a ≫ b = v := cokernel.π_desc _ _ _
  have hb : Mono b := he.mono_cokernelDesc
  have ha : (ShortComplex.mk _ _ (cokernel.condition u)).ShortExact :=
    {exact := ShortComplex.exact_cokernel u, mono_f := hi}
  have hc := isZero_of_killed_of_mod f _ (cone_killed f S σ a b hab)
    (comparison_cone_mod_zero f S σ hz a b (cokernel.condition u) ha hab hb)
  have hs : (ShortComplex.mk _ _ (cokernel.condition b)).ShortExact :=
    {exact := ShortComplex.exact_cokernel b}
  have hq : IsIso (Q.map b) :=
    (Triangle.isZero₃_iff_isIso₁ _ (triangleOfSES_distinguished hs)).mp hc
  let e := asIso (Q.map b)
  refine ⟨e.inv ≫ triangleOfSESδ ha, isomorphic_distinguished _
    (triangleOfSES_distinguished ha) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm
      (by simp [u]) ?_ ?_)⟩
  · change Q.map v ≫ e.inv = 𝟙 _ ≫ Q.map a
    rw [← hab, Functor.map_comp, Category.id_comp, Category.assoc]
    exact (congrArg (Q.map a ≫ ·) e.hom_inv_id).trans (Category.comp_id _)
  · change (e.inv ≫ triangleOfSESδ ha) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.inv ≫ triangleOfSESδ ha
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

end Detection

section Descent

private theorem split_model (T : Triangle (DerivedCategory (ModuleCat.{u} A))) (hT : T ∈ distTriang _) :
    ∃ (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))
      (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting),
      Nonempty (T ≅ Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ)) := by
  obtain ⟨K,L,g,⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff _).mp (inv_rot_of_distTriang _ hT)
  exact ⟨mappingCone.triangleRotateShortComplex g,
    mappingCone.triangleRotateShortComplexSplitting g,
    ⟨(triangleRotation _).counitIso.symm.app _ ≪≫ (rotate _).mapIso e ≪≫
      Q.mapTriangleRotateIso.app _ ≪≫
      Q.mapTriangle.mapIso (mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit g)⟩⟩

private theorem strict_zero (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (e : T ≅ Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ))
    (i : ℤ) (hz : (modHomology f i).map T.mor₃ = 0) :
    HomologicalComplex.homologyMap
      ((koszulModComplex f).map (homOfDegreewiseSplit S σ)) i = 0 := by
  let F := modHomology f i
  let d := homOfDegreewiseSplit S σ
  have ec : T.mor₃ ≫ e.hom.hom₁⟦(1 : ℤ)⟧' =
      e.hom.hom₃ ≫ Q.map d ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁ := e.hom.comm₃
  have h : F.map (Q.map d) = 0 := by
    rw [← cancel_epi (F.map e.hom.hom₃),
      ← cancel_mono (F.map ((Q.commShiftIso (1 : ℤ)).hom.app S.X₁)),
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← ec, Functor.map_comp,
      show F.map T.mor₃ = 0 from hz, zero_comp, comp_zero, zero_comp]
  have hn := (modHomologyFactors f i).hom.naturality d
  rw [Functor.comp_map, show (modHomology f i).map (Q.map d) = 0 from h, zero_comp] at hn
  rw [← cancel_epi ((modHomologyFactors f i).hom.app S.X₃), comp_zero]
  exact hn.symm

private def transported {X : (DerivedCategory (ModuleCat.{u} A))}
    {K : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (e : X ≅ Q.obj K) :
    (moduleLEta f).obj X ≅ Q.obj ((etaComplex f).obj K) :=
  (moduleLEta f).mapIso e ≪≫ (moduleLEtaFactors f).app K

private theorem transport_comm {X Y : (DerivedCategory (ModuleCat.{u} A))}
    {K L : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (e : X ≅ Q.obj K) (e' : Y ≅ Q.obj L)
    (g : X ⟶ Y) (a : K ⟶ L) (he : g ≫ e'.hom = e.hom ≫ Q.map a) :
    (moduleLEta f).map g ≫ (transported f e').hom =
      (transported f e).hom ≫ Q.map ((etaComplex f).map a) := by
  dsimp only [transported, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg ((moduleLEta f).map e.hom ≫ ·) ((moduleLEtaFactors f).hom.naturality a)

end Descent

/-- Paper: BhattBMS Lemma 5.14, p. 25. A triangle whose last arrow acts by zero
on cohomology after Koszul reduction gives a distinguished triangle after décalage.
For regular f, Koszul reduction computes derived tensor with A/f. -/
public theorem moduleLEta_triangle (T : Triangle (DerivedCategory (ModuleCat.{u} A))) (hT : T ∈ distTriang _)
    (hz : ∀ i, (modHomology f i).map T.mor₃ = 0) :
    ∃ d, Triangle.mk ((moduleLEta f).map T.mor₁) ((moduleLEta f).map T.mor₂) d ∈
      distTriang _ := by
  obtain ⟨S,σ,⟨e⟩⟩ := split_model T hT
  obtain ⟨δ,hs⟩ := comparison_iso f S σ (fun i => strict_zero f T S σ e i (hz i))
  let a : T.obj₁ ≅ Q.obj S.X₁ := asIso e.hom.hom₁
  let b : T.obj₂ ≅ Q.obj S.X₂ := asIso e.hom.hom₂
  let c : T.obj₃ ≅ Q.obj S.X₃ := asIso e.hom.hom₃
  refine ⟨(transported f c).hom ≫ δ ≫ (transported f a).inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hs _
      (Triangle.isoMk _ _ (transported f a) (transported f b) (transported f c)
        (transport_comm f a b T.mor₁ S.f e.hom.comm₁)
        (transport_comm f b c T.mor₂ S.g e.hom.comm₂) ?_)⟩
  change ((transported f c).hom ≫ δ ≫ (transported f a).inv⟦(1 : ℤ)⟧') ≫
      (transported f a).hom⟦(1 : ℤ)⟧' = (transported f c).hom ≫ δ
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega
