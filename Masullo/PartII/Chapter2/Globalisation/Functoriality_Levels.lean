module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_PD
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre

/-! # Specialization on every diagonal

Complete II.2.3.2.1, p. 167. Match the positive precision index of the
presentation with the shifted natural index in II.1.5.3.2. The comparison
is simultaneous in the simplex and the choice of generators.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve
open CategoryTheory CategoryTheory.Limits
open ADIV.AllOrders (Normalized)
open scoped TensorProduct Simplicial CategoryTheory.Prod

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : Normalized G) (k : ADIV.AllOrders.Choice)
variable {V W : Presentation (A ⧸ G.I)} {a b : SimplexCategory}

local notation "B" => A ⧸ G.I
local notation "F" => Presentation.completedAlgebras N k
local notation "J" => Functor.curry.obj (Presentation.levels N k)

private theorem levelTransition (V : Presentation (A ⧸ G.I)) (a : SimplexCategory)
    {r s : ℕ+} (h : s ≤ r) (z : ADIV.AllOrders.adams N (V.Variables a.len) k (V.kernel a.len)) :
    (Presentation.levelMap N k (𝟙 V) (𝟙 a) h).hom (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ z := by
  rw [Presentation.levelMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  exact RingHom.congr_fun (Normalized.renameLocalization_id (N := N)
    (σ := V.Variables a.len)) z.val

/-- Coordinates in the shifted factorial tower. -/
def completion (V : Presentation (A ⧸ G.I)) (a : SimplexCategory) :
    let P := chart V a.len
    letI := ADIV.FactorialLimit.limitAlgebra (P.system N k) A
    (((Presentation.completedAlgebras N k).obj V).obj a) ≃ₐ[A] (P.system N k).limit := by
  let P := chart V a.len
  let S := P.system N k
  let D := (Functor.curry.obj (Presentation.levels N k)).obj (V, a)
  let r (n : ℕ) := OrderDual.toDual n.succPNat
  let := ADIV.FactorialLimit.limitAlgebra S A
  have : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))
  let e (n : ℕ) : D.obj (r n) ≃ₐ[A] (_ ⧸ S.level n) :=
    (Ideal.quotientEquivAlgOfEq A (P.weighted_eq_factorialLevel N k n.succPNat)).symm
  have hmap (m n : ℕ) (g : r m ⟶ r n) (x : D.obj (r m)) :
      e n ((D.map g).hom x) = Ideal.Quotient.factor (S.anti (Nat.le_of_succ_le_succ (leOfHom g)))
        (e m x) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show (D.map g).hom (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z from
      levelTransition N k V a (leOfHom g) z]
    rfl
  let π (n : ℕ) := (e n).toAlgHom.comp (limit.π D (r n)).hom
  let f : ↑(limit D) →ₐ[A] S.limit :=
    { toFun := fun x => ⟨fun n => π n x, TauCeti.mem_ringTowerLimit.mpr fun n => by
        let g : r (n + 1) ⟶ r n := homOfLE (show r (n + 1) ≤ r n from Nat.le_succ _)
        refine (hmap (n + 1) n g _).symm.trans (congrArg (e n) ?_)
        exact ConcreteCategory.congr_hom (limit.w D g) x⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (π n))
      map_one' := Subtype.ext (funext fun n => map_one (π n))
      map_add' x y := Subtype.ext (funext fun n => map_add (π n) x y)
      map_mul' x y := Subtype.ext (funext fun n => map_mul (π n) x y)
      commutes' c := Subtype.ext (funext fun n => (π n).commutes c) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    refine Concrete.limit_ext D x y ?_
    rintro ⟨_ | n, hn⟩
    · exact False.elim (Nat.lt_irrefl _ hn)
    · exact (e n).injective (congrArg (fun z : S.limit => z.val n) hxy)
  · intro x
    let w : ∀ j, (D ⋙ forget (CommAlgCat.{u} A)).obj j := by
      rintro ⟨_ | n, hn⟩
      · exact False.elim (Nat.lt_irrefl _ hn)
      · exact (e n).symm (x.val n)
    have hw : w ∈ (D ⋙ forget (CommAlgCat.{u} A)).sections := by
      rintro ⟨_ | m, hm⟩ ⟨_ | n, hn⟩ g
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hm)
      · exact False.elim (Nat.lt_irrefl _ hn)
      · apply (e n).injective
        let g' : r m ⟶ r n := g
        change e n ((D.map g').hom ((e m).symm (x.val m))) = e n ((e n).symm (x.val n))
        refine (hmap m n g' _).trans ?_
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        exact S.compat x (Nat.le_of_succ_le_succ (leOfHom g'))
    let t := isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit D)
    let y := (Types.isLimitEquivSections t).symm ⟨w, hw⟩
    refine ⟨y, Subtype.ext (funext fun n => ?_)⟩
    have hy : (limit.π D (r n)).hom y = (e n).symm (x.val n) :=
      Types.isLimitEquivSections_symm_apply t ⟨w, hw⟩ (r n)
    change e n ((limit.π D (r n)).hom y) = x.val n
    rw [hy, AlgEquiv.apply_symm_apply]

private theorem completion_val (x : ((F).obj V).obj a) (n : ℕ) :
    let P := chart V a.len
    letI := ADIV.FactorialLimit.limitAlgebra (P.system N k) A
    (completion N k V a x).val n =
      (Ideal.quotientEquivAlgOfEq A (P.weighted_eq_factorialLevel N k n.succPNat)).symm
        ((limit.π ((J).obj (V,a)) (OrderDual.toDual n.succPNat)).hom x) := by rfl

private theorem projection_map (g : V ⟶ W) (θ : a ⟶ b) (r : ℕ+) :
    ((F).map g).app a ≫ ((F).obj W).map θ ≫
      limit.π ((J).obj (W,b)) (OrderDual.toDual r) =
      limit.π ((J).obj (V,a)) (OrderDual.toDual r) ≫ Presentation.levelMap N k g θ le_rfl := by
  let D := (J) ⋙ lim
  have h := D.map_comp (g ×ₘ 𝟙 a) (𝟙 W ×ₘ θ)
  change D.map (g ×ₘ 𝟙 a) ≫ D.map (𝟙 W ×ₘ θ) ≫ _ = _
  rw [← Category.assoc, ← h]
  have e : (g ×ₘ 𝟙 a) ≫ (𝟙 W ×ₘ θ) = (g ×ₘ θ) := by
    simp
  rw [e]
  exact limMap_π ((J).map (g ×ₘ θ)) _

private theorem completion_map (g : V ⟶ W) (θ : a ⟶ b) (x : ((F).obj V).obj a) :
    letI := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
    letI := ADIV.FactorialLimit.limitAlgebra ((chart W b.len).system N k) A
    completion N k W b ((((F).map g).app a ≫ ((F).obj W).map θ).hom x) =
      (substitution g θ).completedMap N k (completion N k V a x) := by
  let := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
  let := ADIV.FactorialLimit.limitAlgebra ((chart W b.len).system N k) A
  apply Subtype.ext
  funext n
  rw [ADIV.AllOrders.Substitution.completedMap_val, completion_val, completion_val]
  have h := ConcreteCategory.congr_hom (projection_map N k g θ n.succPNat) x
  let r := OrderDual.toDual n.succPNat
  let π := limit.π ((J).obj (V,a)) r
  change (limit.π ((J).obj (W,b)) r).hom ((((F).map g).app a ≫ ((F).obj W).map θ).hom x) =
    (Presentation.levelMap N k g θ le_rfl).hom (π.hom x) at h
  erw [h]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π.hom x)
  erw [← hz]
  rfl

private def reduction (V : Presentation B) (a : SimplexCategory) :=
  ((chart V a.len).exists_reduction N k).some

/-- The multiplicative specialization map before tensoring. -/
def specialize (V : Presentation B) (a : SimplexCategory) :
    ((F).obj V).obj a →+* ((diagram G).obj V).obj a :=
  letI := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
  (coord V a).inv.hom.toRingHom.comp
    ((reduction N k V a).factorialToPD.comp (completion N k V a).toAlgHom.toRingHom)

/-- At level one the specialization of a function and its Adams representative
have the same image modulo the divided power ideal. The representative is chosen
one step farther up the shifted factorial tower. -/
theorem specialize_first (V : Presentation (A ⧸ G.I)) :
    ∃ ρ : (chart V 0).Reduction N k, ∀ x : ((F).obj V).obj ⦋0⦌,
      ∃ z : ADIV.AllOrders.adams N (V.Variables 0) k (V.kernel 0),
        (limit.π ((J).obj (V,⦋0⦌)) (OrderDual.toDual 1)).hom x = Ideal.Quotient.mk _ z ∧
        (show (chart V 0).pdLevels.limit from
          (coord V ⦋0⦌).hom.hom (specialize N k V ⦋0⦌ x)).val 1 =
            Ideal.Quotient.mk _ (ρ.hom z) := by
  let P := chart V 0
  let S := P.system N k
  let := ADIV.FactorialLimit.limitAlgebra S A
  let ρ := reduction N k V ⦋0⦌
  refine ⟨ρ, fun x => ?_⟩
  let y : S.limit := completion N k V ⦋0⦌ x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (y.val 1)
  refine ⟨z, ?_, ?_⟩
  · apply (Ideal.quotientEquivAlgOfEq A (P.weighted_eq_factorialLevel N k 1)).symm.injective
    refine (completion_val N k x 0).symm.trans ?_
    change y.val 0 = Ideal.Quotient.mk _ z
    rw [← S.compat y (Nat.zero_le 1), ← hz, Ideal.Quotient.factor_mk]
  · have h : (coord V ⦋0⦌).hom.hom (specialize N k V ⦋0⦌ x) = ρ.factorialToPD y :=
      ConcreteCategory.congr_hom (coord V ⦋0⦌).inv_hom_id (ρ.factorialToPD y)
    erw [h, ρ.factorialToPD_val, ← hz, Ideal.quotientMap_mk]

private theorem specialize_map (g : V ⟶ W) (θ : a ⟶ b) (x : ((F).obj V).obj a) :
    specialize N k W b ((((F).map g).app a ≫ ((F).obj W).map θ).hom x) =
      (((diagram G).map g).app a ≫ ((diagram G).obj W).map θ).hom (specialize N k V a x) := by
  let := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
  let := ADIV.FactorialLimit.limitAlgebra ((chart W b.len).system N k) A
  let := (chart V a.len).pdLimitAlgebra
  let := (chart W b.len).pdLimitAlgebra
  have h := (substitution g θ).factorialToPD_natural N k (reduction N k V a)
    (reduction N k W b) (completion N k V a x)
  have e : (coord V a).inv ≫ ((diagram G).map g).app a ≫ ((diagram G).obj W).map θ =
      CommAlgCat.ofHom (substitution g θ).pdLimitMap ≫ (coord W b).inv := by
    apply (cancel_mono (coord W b).hom).mp
    erw [Category.assoc, Category.assoc, coord_map,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h' := congrArg (reduction N k W b).factorialToPD (completion_map N k g θ x)
  exact (congrArg (coord W b).inv.hom (h'.trans h)).trans
    (ConcreteCategory.congr_hom e ((reduction N k V a).factorialToPD
      (completion N k V a x))).symm

/-- Specialization commutes with all simplex operators. -/
theorem specialize_simplex (V : Presentation B) (θ : a ⟶ b) (x : ((F).obj V).obj a) :
    specialize N k V b ((((F).obj V).map θ).hom x) =
      (((diagram G).obj V).map θ).hom (specialize N k V a x) := by
  have h := specialize_map N k (𝟙 V) θ x
  rw [(F).map_id, (diagram G).map_id, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, Category.id_comp] at h
  exact h

/-- Specialization commutes with all changes of labels. -/
theorem specialize_labels (g : V ⟶ W) (a : SimplexCategory) (x : ((F).obj V).obj a) :
    specialize N k W a ((((F).map g).app a).hom x) =
      (((diagram G).map g).app a).hom (specialize N k V a x) := by
  have h := specialize_map N k g (𝟙 a) x
  rw [((F).obj W).map_id, ((diagram G).obj W).map_id, Category.comp_id, Category.comp_id] at h
  exact h

private def liftedExtension (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj
      ((ModuleCat.uliftFunctor.{u+1,u} A).obj M) ≅
    (ModuleCat.uliftFunctor.{u+1,u} B).obj (ModuleCat.of B (B ⊗[A] M)) :=
  LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (ULift.moduleEquiv (R := A) (M := M))).trans
      (ULift.moduleEquiv (R := B) (M := TensorProduct A B M)).symm)

/-- The comparison in the universe of the crystalline cochains. -/
def levelIso (hc : G.IsICrystalline) (V : Presentation B) (a : SimplexCategory) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj
      ((ModuleCat.uliftFunctor.{u+1,u} A).obj ((algebraModule A).obj (((F).obj V).obj a))) ≅
    (ModuleCat.uliftFunctor.{u+1,u} B).obj ((algebraModule B).obj (((diagram G).obj V).obj a)) :=
  letI := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
  letI := (chart V a.len).pdLimitAlgebra
  let f := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (completion N k V a).toLinearEquiv
  let l := f.trans ((reduction N k V a).tensorComparison hc).toLinearEquiv
  liftedExtension (G := G) _ ≪≫ (ModuleCat.uliftFunctor.{u+1,u} B).mapIso
    (l.toModuleIso ≪≫ (algebraModule B).mapIso (coord V a).symm)


/-- At the unit tensor the isomorphism is the ring specialization. -/
theorem levelIso_one (hc : G.IsICrystalline) (V : Presentation B) (a : SimplexCategory)
    (x : ((F).obj V).obj a) :
    (levelIso N k hc V a).hom (extendOne (Ideal.Quotient.mk G.I)
      ((ModuleCat.uliftFunctor.{u+1,u} A).obj ((algebraModule A).obj (((F).obj V).obj a)))
      (ULift.up x)) = ULift.up (specialize N k V a x) := by
  let := ADIV.FactorialLimit.limitAlgebra ((chart V a.len).system N k) A
  let := (chart V a.len).pdLimitAlgebra
  exact congrArg ULift.up (congrArg (coord V a).inv.hom
    ((reduction N k V a).tensorComparison_one_tmul hc (completion N k V a x)))

end Masullo.PartII.Chapter2.FactorialNerve
