module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Reduction

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (f : A)

section Projection

variable (K : (CochainComplex (ModuleCat.{u} A) ℤ)) (i : ℤ)

private theorem betaKer : LinearMap.ker (reductionClass f K i) ≤
    LinearMap.ker ((reductionClass f K (i+1)).comp (etaDiff f K i)) := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  intro z hz
  obtain ⟨a,b,_,hb⟩ := (reductionClass_zero f K n z).mp hz
  apply (reductionClass_zero f K (n+1) _).mpr
  exact ⟨-b,0,by rw [map_neg, smul_zero, sub_zero]; exact hb,
    by rw [map_zero, neg_zero]; rfl⟩

private def beta : (koszulModObj f K).homology i →ₗ[A] (koszulModObj f K).homology (i+1) :=
  LinearMap.liftOfSurjective (reductionClass_surj f K i)
    ⟨_,betaKer f K i⟩

private theorem beta_class (z : etaTerm f K i) :
    beta f K i (reductionClass f K i z) = reductionClass f K (i+1) (etaDiff f K i z) :=
  LinearMap.equivOfSurjective_apply (reductionClass_surj f K i) (betaKer f K i)

private theorem beta_sq :
    ModuleCat.ofHom (beta f K i) ≫ ModuleCat.ofHom (beta f K (i+1)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := reductionClass_surj f K i x
  change beta f K (i+1) (beta f K i _) = 0
  rw [beta_class, beta_class]
  exact map_zero (reductionClass f K _)

/-- Paper: BhattBMS Construction 5.6, p. 23. The Bockstein complex on
the cohomology of the derived reduction. -/
public def bocksteinModel : (CochainComplex (ModuleCat.{u} A) ℤ) :=
  CochainComplex.of (fun j => (koszulModObj f K).homology j)
    (fun j => ModuleCat.ofHom (beta f K j)) (beta_sq f K)

public theorem bocksteinModel_X :
    (bocksteinModel f K).X i = (koszulModObj f K).homology i := by rfl

private theorem bockstein_d :
    (bocksteinModel f K).d i (i+1) = ModuleCat.ofHom (beta f K i) :=
  CochainComplex.of_d (fun j => (koszulModObj f K).homology j)
    (fun j => ModuleCat.ofHom (beta f K j)) i

private def bockMap {L : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (g : K ⟶ L) : bocksteinModel f K ⟶ bocksteinModel f L where
  f j := HomologicalComplex.homologyMap ((koszulModComplex f).map g) j
  comm' := by
    rintro j _ rfl
    rw [bockstein_d, bockstein_d]
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨z,rfl⟩ := reductionClass_surj f K j x
    change beta f L j (HomologicalComplex.homologyMap ((koszulModComplex f).map g) j
        (reductionClass f K j z)) =
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) (j+1)
        (beta f K j (reductionClass f K j z))
    rw [reductionClass_map, beta_class, beta_class, reductionClass_map]
    exact congrArg _ (Subtype.ext (Prod.ext rfl (map_zero (g.f (j+1+1)).hom).symm))

/-- The Bockstein differential sends the class of (x,y) to that of (y,0). -/
public theorem bocksteinModel_formula (z : etaTerm f K i) :
    ((bocksteinModel f K).d i (i+1)).hom
      ((eqToHom (bocksteinModel_X f K i).symm) (reductionClass f K i z)) =
    (eqToHom (bocksteinModel_X f K (i+1)).symm)
      (reductionClass f K (i+1) (etaDiff f K i z)) := by
  rw [bockstein_d]
  exact beta_class f K i z

private theorem f_class (z : etaTerm f K i) :
    f • reductionClass f K i z = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  rw [← map_smul, reductionClass_zero]
  refine ⟨0,-z.val.1, ?_, ?_⟩
  · rw [map_zero, smul_neg, zero_sub, neg_neg]
    rfl
  · rw [map_neg, neg_neg, z.property.1]
    rfl

private def projection : koszulModObj f (etaObj f K) ⟶ bocksteinModel f K where
  f j := ModuleCat.ofHom ((reductionClass f K j).comp (LinearMap.fst A (etaTerm f K j) (etaTerm f K (j+1))))
  comm' := by
    rintro j _ rfl
    rw [bockstein_d]
    apply ConcreteCategory.hom_ext
    intro w
    change beta f K j (reductionClass f K j w.1) =
      reductionClass f K (j+1) (((koszulModObj f (etaObj f K)).d j (j+1) w).1)
    have h := congrArg Prod.fst (koszulMod_d f (etaObj f K) j w)
    rw [etaObj_d] at h
    rw [h]
    change _ = reductionClass f K (j+1) (etaDiff f K j w.1 - f • (show etaTerm f K (j+1) from w.2))
    rw [map_sub, map_smul, f_class, sub_zero]
    exact beta_class f K j w.1

private theorem qi_of_kernel {C D : CochainComplex (ModuleCat.{u} A) ℤ}
    (p : C ⟶ D) (hs : ∀ i, Function.Surjective (p.f i).hom)
    (hk : ∀ (i : ℤ) (x : C.X (i + 1)), (p.f (i + 1)).hom x = 0 →
      (C.d (i + 1) (i + 1 + 1)).hom x = 0 →
      ∃ y : C.X i, (p.f i).hom y = 0 ∧ (C.d i (i + 1)).hom y = x) :
    QuasiIso p := by
  have hepi : Epi p := HomologicalComplex.epi_of_epi_f p
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (hs i))
  let S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := (inferInstance : Mono (kernel.ι p))
      epi_g := hepi }
  have hdeg : ∀ j (x : C.X j), (p.f j).hom x = 0 →
      ∃ n : (kernel p).X j, ((kernel.ι p).f j).hom n = x := by
    intro j x hx
    have hj := (HomologicalComplex.exact_iff_degreewise_exact S).mp hS.exact j
    rw [ShortComplex.moduleCat_exact_iff] at hj
    exact hj x hx
  have hinj : ∀ j, Function.Injective ((kernel.ι p).f j).hom := fun j => by
    have h1 : Mono ((HomologicalComplex.eval _ _ j).map (kernel.ι p)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h1
  have hzero : ∀ j (n : (kernel p).X j), (p.f j).hom (((kernel.ι p).f j).hom n) = 0 :=
    fun j n => by
      have h0 : (kernel.ι p).f j ≫ p.f j = 0 := by
        rw [← HomologicalComplex.comp_f, kernel.condition]
        rfl
      exact congrArg (fun f => f.hom n) h0
  have hacyc : ∀ j, (kernel p).ExactAt j := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro n hn
    have hn' : ((kernel p).d (i + 1) (i + 1 + 1)).hom n = 0 := hn
    obtain ⟨y, hy0, hy⟩ := hk i (((kernel.ι p).f (i + 1)).hom n) (hzero _ n) (by
      rw [← ModuleCat.comp_apply, (kernel.ι p).comm, ModuleCat.comp_apply, hn', map_zero])
    obtain ⟨m, rfl⟩ := hdeg i y hy0
    refine ⟨m, hinj (i + 1) ?_⟩
    have h3 : ((kernel.ι p).f (i + 1)).hom (((kernel p).d i (i + 1)).hom m) =
        (C.d i (i + 1)).hom (((kernel.ι p).f i).hom m) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (kernel.ι p).comm]
    exact h3.trans hy
  have hz : ∀ j, IsZero ((kernel p).homology j) := fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hacyc j)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have hepi' : Epi (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₃ i (i + 1) (by simp)).epi_f ((hz (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private theorem exactPairClass (a : K.X i) (z : etaTerm f K i)
    (hz : z.val = (f • a, K.d i (i+1) a)) : reductionClass f K i z = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  rw [reductionClass_zero, hz]
  exact ⟨0,-a,by rw [map_zero,smul_neg,zero_sub,neg_neg],by rw [map_neg, neg_neg]⟩

private theorem projection_kernel (w : (koszulModObj f (etaObj f K)).X (i+1))
    (hw : ((projection f K).f (i+1)).hom w = 0)
    (hd : ((koszulModObj f (etaObj f K)).d (i+1) (i+1+1)).hom w = 0) :
    ∃ z, ((projection f K).f i).hom z = 0 ∧
      ((koszulModObj f (etaObj f K)).d i (i+1)).hom z = w := by
  let x : etaTerm f K (i+1) := w.1
  let y : etaTerm f K (i+1+1) := w.2
  obtain ⟨a,b,ha,hb⟩ := (reductionClass_zero f K i x).mp hw
  have e := (koszulMod_d f (etaObj f K) (i+1) w).symm.trans hd
  rw [etaObj_d, etaObj_d] at e
  have ex : etaDiff f K (i+1) x = f • y := sub_eq_zero.mp (congrArg Prod.fst e)
  have ey : etaDiff f K (i+1+1) y = 0 := neg_eq_zero.mp (congrArg Prod.snd e)
  have hy : y.val.2 = 0 := congrArg (fun z : etaTerm f K (i+1+1+1) => z.val.1) ey
  have hx : x.val.2 = f • y.val.1 := congrArg (fun z : etaTerm f K (i+1+1) => z.val.1) ex
  let s : etaTerm f K i := ⟨(f • a,K.d i (i+1) a), map_smul _ _ _, K.d_comp_d_apply _ _ _ a⟩
  let t : etaTerm f K (i+1) := ⟨(b,-y.val.1), by
    rw [smul_neg, ← hx, ← hb, neg_neg], by rw [map_neg, y.property.1, hy, smul_zero, neg_zero]⟩
  refine ⟨(s,t), exactPairClass f K i a s rfl, ?_⟩
  · refine (koszulMod_d f (etaObj f K) i (s,t)).trans ?_
    rw [etaObj_d, etaObj_d]
    refine Prod.ext (Subtype.ext (Prod.ext ha ?_)) (Subtype.ext (Prod.ext ?_ ?_))
    · change 0 - f • (-y.val.1) = x.val.2
      rw [smul_neg, zero_sub, neg_neg, hx]
    · exact neg_neg _
    · exact neg_zero.trans hy.symm

private theorem projection_qi : QuasiIso (projection f K) := by
  apply qi_of_kernel _ _ (projection_kernel f K)
  intro j x
  obtain ⟨z,rfl⟩ := reductionClass_surj f K j x
  exact ⟨(z,0),rfl⟩

end Projection

/-- Bockstein as a strict functor before passage to the derived category. -/
public def bocksteinComplexFunctor :
    (CochainComplex (ModuleCat.{u} A) ℤ) ⥤ (CochainComplex (ModuleCat.{u} A) ℤ) where
  obj := bocksteinModel f
  map {X} := bockMap f X
  map_id K := by
    apply HomologicalComplex.hom_ext
    intro j
    exact (congrArg (fun g => HomologicalComplex.homologyMap g j)
      ((koszulModComplex f).map_id K)).trans (HomologicalComplex.homologyMap_id _ _)
  map_comp g h := by
    apply HomologicalComplex.hom_ext
    intro j
    exact (congrArg (fun g => HomologicalComplex.homologyMap g j)
      ((koszulModComplex f).map_comp g h)).trans (HomologicalComplex.homologyMap_comp _ _ _)

/-- Evaluation of the strict Bockstein functor. -/
public theorem bocksteinComplexFunctor_obj (K : (CochainComplex (ModuleCat.{u} A) ℤ)) :
    (bocksteinComplexFunctor f).obj K = bocksteinModel f K := by rfl

/-- The natural map of Bockstein complexes is induced degreewise by
cohomology after reduction. -/
public theorem bocksteinComplexFunctor_map {K L : (CochainComplex (ModuleCat.{u} A) ℤ)} (g : K ⟶ L) (i : ℤ) :
    ((bocksteinComplexFunctor f).map g).f i ≫
      eqToHom (congrArg (fun X : (CochainComplex (ModuleCat.{u} A) ℤ) => X.X i)
        (bocksteinComplexFunctor_obj f L) |>.trans
        (bocksteinModel_X f L i)) =
    eqToHom (congrArg (fun X : (CochainComplex (ModuleCat.{u} A) ℤ) => X.X i)
        (bocksteinComplexFunctor_obj f K) |>.trans
        (bocksteinModel_X f K i)) ≫
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) i := by
  change HomologicalComplex.homologyMap ((koszulModComplex f).map g) i ≫ 𝟙 _ =
    𝟙 _ ≫ HomologicalComplex.homologyMap ((koszulModComplex f).map g) i
  rw [Category.comp_id, Category.id_comp]

private def strictProjection :
    etaComplex f ⋙ koszulModComplex f ⟶ bocksteinComplexFunctor f where
  app K := projection f K
  naturality K L g := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro z
    exact (reductionClass_map f K j g z.1).symm

private def projectionIso :
    Q ⋙ moduleLEta f ⋙ koszulMod f ≅ bocksteinComplexFunctor f ⋙ Q := by
  let v := Functor.whiskerRight (strictProjection f) Q
  have : ∀ K, IsIso (v.app K) := fun K =>
    (isIso_Q_map_iff_quasiIso _ (projection f K)).mpr (projection_qi f K)
  have : IsIso v := NatIso.isIso_of_isIso_app v
  exact Functor.isoWhiskerRight (moduleLEtaFactors f) (koszulMod f) ≪≫
    Functor.isoWhiskerLeft (etaComplex f) (koszulModFactors f) ≪≫ asIso v

private theorem bockInverts :
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy (bocksteinComplexFunctor f ⋙ Q) := by
  intro K L g hg
  change QuasiIso g at hg
  rw [← NatIso.isIso_map_iff (projectionIso f)]
  exact (moduleLEta f ⋙ koszulMod f).map_isIso (Q.map g)

/-- Paper: BhattBMS Remark 5.10, p. 24. The Bockstein functor on D(A). -/
public def derivedBockstein : (DerivedCategory (ModuleCat.{u} A)) ⥤ (DerivedCategory (ModuleCat.{u} A)) :=
  Localization.lift _ (bockInverts f) Q

/-- Evaluation of the Bockstein functor on a representative. -/
public def derivedBocksteinFactors :
    Q ⋙ derivedBockstein f ≅ bocksteinComplexFunctor f ⋙ Q :=
  Localization.fac _ (bockInverts f) Q

/-- Paper: BMS Proposition 6.12 and BhattBMS Lemma 5.9, p. 24.
The natural isomorphism from the derived reduction of décalage to
the complex with terms Hⁱ(K/f) and Bockstein differential. The reduction
is Koszul, so for regular f it computes tensoring with A/f. -/
public def bmsDecalageQuotientNatIso :
    moduleLEta f ⋙ koszulMod f ≅ derivedBockstein f :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ))
    (Q ⋙ moduleLEta f ⋙ koszulMod f) (Q ⋙ derivedBockstein f)
    (moduleLEta f ⋙ koszulMod f) (derivedBockstein f)
    (projectionIso f ≪≫ (derivedBocksteinFactors f).symm)

section Exactness

open HomologicalComplex

private def reduceSeq (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)) :
    ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk ((koszulModComplex f).map S.f) ((koszulModComplex f).map S.g) (by
    rw [← Functor.map_comp, S.zero]
    ext; rfl)

private theorem reduceExact (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)) (h : S.ShortExact) :
    (reduceSeq f S).ShortExact := by
  have hS := (shortExact_iff_degreewise_shortExact _).mp h
  have hi (i : ℤ) : Function.Injective (S.f.f i) :=
    (ModuleCat.mono_iff_injective _).mp (hS i).mono_f
  have he (i : ℤ) : Function.Surjective (S.g.f i) :=
    (ModuleCat.epi_iff_surjective _).mp (hS i).epi_g
  have hk (i : ℤ) (x : S.X₂.X i) (hx : S.g.f i x = 0) : ∃ a, S.f.f i a = x :=
    (ShortComplex.moduleCat_exact_iff _).mp (hS i).exact x hx
  apply shortExact_of_degreewise_shortExact
  intro i
  refine { exact := ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := hk i x.1 (congrArg Prod.fst hx)
    obtain ⟨b,hb⟩ := hk (i+1) x.2 (congrArg Prod.snd hx)
    exact ⟨(a,b),Prod.ext ha hb⟩
  · exact fun x y h => Prod.ext (hi i (congrArg Prod.fst h)) (hi (i+1) (congrArg Prod.snd h))
  · intro x
    obtain ⟨a,ha⟩ := he i x.1
    obtain ⟨b,hb⟩ := he (i+1) x.2
    exact ⟨(a,b),Prod.ext ha hb⟩

private def reduceShift (K : (CochainComplex (ModuleCat.{u} A) ℤ)) :
    koszulModObj f (K⟦(1 : ℤ)⟧) ⟶ (koszulModObj f K)⟦(1 : ℤ)⟧ where
  f i := ModuleCat.ofHom ((LinearMap.id : Module.End A (K.X (i+1))).prodMap
    (-LinearMap.id : Module.End A (K.X (i+1+1))))
  comm' := by
    rintro i _ rfl
    simp only [koszulModObj, CochainComplex.of_d, shiftFunctor_obj_d',
      Int.negOnePow_one, Units.neg_smul, one_smul]
    apply ConcreteCategory.hom_ext
    intro z
    let x : K.X (i+1) := z.1
    let y : K.X (i+1+1) := z.2
    have negd (j : ℤ) (u : K.X (j+1)) :
        (K⟦(1 : ℤ)⟧).d j (j+1) u = -K.d (j+1) (j+1+1) u := by
      rw [shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
      rfl
    apply Prod.ext
    · let v : K.X (i+1+1) := (K⟦(1 : ℤ)⟧).d i (i+1) x
      change -(K.d _ (i+1+1) x - f • (-y)) = v - f • y
      rw [show v = _ from negd i x, smul_neg, sub_neg_eq_add, neg_add, sub_eq_add_neg]
    · change -(-K.d _ (i+1+1+1) (-y)) = -(-(K⟦(1 : ℤ)⟧).d (i+1) (i+1+1) y)
      rw [negd, map_neg]

variable (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))

private def reduceSplitting (σ : ∀ i, (S.map (eval _ _ i)).Splitting) (i : ℤ) :
    ((reduceSeq f S).map (eval _ _ i)).Splitting where
  r := ModuleCat.ofHom ((σ i).r.hom.prodMap (σ (i+1)).r.hom)
  s := ModuleCat.ofHom ((σ i).s.hom.prodMap (σ (i+1)).s.hom)
  f_r := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom (σ i).f_r x.1)
      (ConcreteCategory.congr_hom (σ (i+1)).f_r x.2)
  s_g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom (σ i).s_g x.1)
      (ConcreteCategory.congr_hom (σ (i+1)).s_g x.2)
  id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom (σ i).id x.1)
      (ConcreteCategory.congr_hom (σ (i+1)).id x.2)

private theorem reduceConnecting (σ : ∀ i, (S.map (eval _ _ i)).Splitting) :
    homOfDegreewiseSplit (reduceSeq f S) (reduceSplitting f S σ) =
    (koszulModComplex f).map (homOfDegreewiseSplit S σ) ≫ reduceShift f S.X₁ := by
  apply HomologicalComplex.hom_ext
  intro i
  erw [homOfDegreewiseSplit_f, comp_f]
  apply ConcreteCategory.hom_ext
  intro x
  let s (j : ℤ) : S.X₃.X j ⟶ S.X₂.X j := (σ j).s
  let r (j : ℤ) : S.X₂.X j ⟶ S.X₁.X j := (σ j).r
  change ((r (i+1)) (((koszulModObj f S.X₂).d i (i+1) (s i x.1, s (i+1) x.2)).1),
    (r (i+1+1)) (((koszulModObj f S.X₂).d i (i+1) (s i x.1, s (i+1) x.2)).2)) =
    (((homOfDegreewiseSplit S σ).f i x.1 : S.X₁.X (i+1)),
      -((homOfDegreewiseSplit S σ).f (i+1) x.2 : S.X₁.X (i+1+1)))
  have h : r (i+1) (s (i+1) x.2) = 0 :=
    ConcreteCategory.congr_hom (σ (i+1)).s_r _
  rw [koszulMod_d, homOfDegreewiseSplit_f, homOfDegreewiseSplit_f]
  simp only [map_sub, map_smul, h, smul_zero, sub_zero, map_neg]
  rfl

private theorem split_dist (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))
      (σ : ∀ i, (S.map (eval _ _ i)).Splitting) :
    Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ) ∈ distTriang _ := by
  rw [rotate_distinguished_triangle, rotate_distinguished_triangle]
  exact isomorphic_distinguished _ (mappingCone_triangle_distinguished
    (homOfDegreewiseSplit S σ)) _
    ((rotate _).mapIso (Q.mapTriangleRotateIso.app _) ≪≫ Q.mapTriangleRotateIso.app _ ≪≫
      Q.mapTriangle.mapIso (triangleOfDegreewiseSplitRotateRotateIso S σ))

private def bockSeq : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk ((bocksteinComplexFunctor f).map S.f) ((bocksteinComplexFunctor f).map S.g) (by
    rw [← Functor.map_comp, S.zero]
    apply HomologicalComplex.hom_ext
    intro i
    change homologyMap ((koszulModComplex f).map (0 : S.X₁ ⟶ S.X₃)) i = 0
    rw [show (koszulModComplex f).map (0 : S.X₁ ⟶ S.X₃) = 0 by ext; rfl, homologyMap_zero])

private theorem bockExact (σ : ∀ i, (S.map (eval _ _ i)).Splitting)
    (hz : ∀ i, homologyMap ((koszulModComplex f).map (homOfDegreewiseSplit S σ)) i = 0) :
    (bockSeq f S).ShortExact := by
  let T := triangleOfDegreewiseSplit (reduceSeq f S) (reduceSplitting f S σ)
  have hT := split_dist (reduceSeq f S) (reduceSplitting f S σ)
  have h (i j : ℤ) (e : i+1=j) : homologyδOfTriangle T i j e = 0 := by
    erw [homologyδOfTriangle, show T.mor₃ = _ from reduceConnecting f S σ,
      homologyMap_comp, hz, zero_comp, zero_comp]
  apply shortExact_of_degreewise_shortExact
  intro i
  exact {exact := homologyMap_exact₂_of_distTriang T hT i
         mono_f := (homologyMap_exact₁_of_distTriang T hT (i-1) i).mono_g (h (i-1) i (by omega))
         epi_g := (homologyMap_exact₃_of_distTriang T hT i (i+1)).epi_f (h i (i+1) rfl)}

/-- Paper: BhattBMS Lemma 5.14, p. 25. For a degreewise split model,
the comparison from the cone of the first décalaged arrow to the third
object has zero cone after derived reduction. The two projections on
the left of the map of triangles are the natural Bockstein isomorphisms. -/
public theorem comparison_cone_mod_zero
    (σ : ∀ i, (S.map (eval _ _ i)).Splitting)
    (hz : ∀ i, homologyMap ((koszulModComplex f).map (homOfDegreewiseSplit S σ)) i = 0)
    {L : (CochainComplex (ModuleCat.{u} A) ℤ)}
    (a : (etaComplex f).obj S.X₂ ⟶ L) (b : L ⟶ (etaComplex f).obj S.X₃)
    (e : (etaComplex f).map S.f ≫ a = 0)
    (ha : (ShortComplex.mk _ _ e).ShortExact) (hab : a ≫ b = (etaComplex f).map S.g)
    (hb : Mono b) : IsZero ((koszulMod f).obj (Q.obj (cokernel b))) := by
  let R := koszulModComplex f
  let π := strictProjection f
  let d : reduceSeq f (ShortComplex.mk _ _ e) ⟶ bockSeq f S :=
    { τ₁ := π.app S.X₁
      τ₂ := π.app S.X₂
      τ₃ := R.map b ≫ π.app S.X₃
      comm₁₂ := (π.naturality S.f).symm
      comm₂₃ := by
        change π.app S.X₂ ≫ (bocksteinComplexFunctor f).map S.g =
          R.map a ≫ R.map b ≫ π.app S.X₃
        rw [← Category.assoc, ← Functor.map_comp, hab]
        exact (π.naturality S.g).symm }
  have hπ (K : (CochainComplex (ModuleCat.{u} A) ℤ)) : IsIso (Q.map (π.app K)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (projection_qi f K)
  have hr : IsIso (Q.map (R.map b ≫ π.app S.X₃)) :=
    isIso₃_of_isIso₁₂ (triangleOfSES.map (reduceExact f _ ha) (bockExact f S σ hz) d)
      (triangleOfSES_distinguished _) (triangleOfSES_distinguished _) (hπ _) (hπ _)
  rw [Functor.map_comp] at hr
  have := hπ S.X₃
  have hR : IsIso (Q.map (R.map b)) := IsIso.of_isIso_comp_right _ (Q.map (π.app S.X₃))
  have hs : (ShortComplex.mk _ _ (cokernel.condition b)).ShortExact :=
    {exact := ShortComplex.exact_cokernel b}
  exact IsZero.of_iso (Triangle.isZero₃_of_isIso₁ _ (triangleOfSES_distinguished
    (reduceExact f _ hs)) hR) ((koszulModFactors f).app (cokernel b))

end Exactness

end Masullo.Foundations.PrismaticSite.AOmega
