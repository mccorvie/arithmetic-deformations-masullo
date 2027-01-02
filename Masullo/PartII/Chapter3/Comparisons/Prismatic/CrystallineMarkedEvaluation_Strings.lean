module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonModels
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Lift
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Evaluating large Roos cochains on small diagrams

Paper: Complete Theorem II.3.8.2.1, p. 208. The restriction uses the final
vertex of a string for the coefficient map. Lift the indexing category only
during the homotopy, so that the output uses the original small derived row.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory DerivedCategory HomologicalComplex AlgebraicTopology Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral SiteSquare
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ E) (H : D ⥤ E) [F.Additive] [H.Additive]
  {X : CosimplicialObject C} {Y : CosimplicialObject D}

private theorem coface_comm (a : X ⋙ F ⟶ Y ⋙ H) (n : ℕ) :
    a.app ⦋n⦌ ≫ H.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      F.map ((AlternatingCofaceMapComplex.obj X).d n (n+1)) ≫ a.app ⦋n+1⦌ := by
  symm
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg ((-1 : ℤ) ^ i.val • ·) (a.naturality (SimplexCategory.δ i))

end

variable {I : Type u} [SmallCategory I] {J : Type (u+1)} [SmallCategory J]
  {R : Type u} [CommRing R] {V W : I ⥤ ModuleCat.{u} R}
variable (G : J ⥤ ModuleCat.{u} R) (F : I ⥤ J) (e : F ⋙ G ⟶ V)

/-- On the cosimplicial objects, restrict to the given strings and convert
the lifted coefficient at the final vertex to a lift of the whole cochain. -/
@[expose] def smallStrings :
    cosimp (G ⋙ FibreEval.raiseModules R) ⋙ low R ⟶ cosimp V ⋙ ModuleCat.uliftFunctor.{u+1,u} R where
  app a := ModuleCat.ofHom
    (X := (low R).obj ((cosimp (G ⋙ FibreEval.raiseModules R)).obj a))
    (Y := (ModuleCat.uliftFunctor.{u+1,u} R).obj ((cosimp V).obj a))
    { toFun := fun x => ULift.up fun s =>
        (e.app (s.obj (Fin.last a.len))).hom (x (s ⋙ F)).down
      map_add' := fun _ _ => congrArg ULift.up (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => congrArg ULift.up (funext fun _ => map_smul _ _ _) }
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up (funext fun s => ?_))
    exact ConcreteCategory.congr_hom
      (e.naturality (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
      (x (θ.toOrderHom.monotone.functor ⋙ s ⋙ F)).down

/-- Evaluation of the alternating Roos complex on a small test diagram. -/
@[expose] def restrictStrings :
    (mc (low R)).obj (complexFunctor.obj (G ⋙ FibreEval.raiseModules R)) ⟶
      (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj V) where
  f n := (smallStrings G F e).app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact coface_comm _ _ (smallStrings G F e) n

/-- The restriction formula before localization. -/
theorem restrictStrings_apply (n : ℕ) (x : Cochains (G ⋙ FibreEval.raiseModules R) n) (s : Fin (n+1) ⥤ I) :
    (((restrictStrings G F e).f n).hom x).down s =
      (e.app (s.obj (Fin.last n))).hom (x (s ⋙ F)).down := rfl

/-- Slide the test functor along a natural transformation, retaining the
specified map on coefficients in the source endpoint. -/
theorem restrictStrings_homotopy {H : I ⥤ J} (t : F ⟶ H)
    (b : H ⋙ G ⟶ W) (a : V ⟶ W) (h : e ≫ a = Functor.whiskerRight t G ≫ b) :
    Nonempty (Homotopy (restrictStrings G F e ≫ (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map (complexFunctor.map a))
      (restrictStrings G H b)) := by
  let d : AsSmall.{u+1} I ⥤ I := AsSmall.down
  let r : AsSmall.{u+1} I ⥤ ModuleCat.{u} R := d ⋙ H ⋙ G
  let c : AsSmall.up ⋙ r ⟶ W := b
  obtain ⟨k⟩ := FibreEval.pullComplex_homotopy (G ⋙ FibreEval.raiseModules R) (Functor.whiskerLeft d t)
  let m := ((low R).mapHomotopy k).compRight (restrictStrings r AsSmall.up c)
  refine ⟨(Homotopy.ofEq ?_).trans (m.trans (Homotopy.ofEq ?_))⟩
  · apply HomologicalComplex.hom_ext
    intro n
    refine ModuleCat.hom_ext
      (LinearMap.ext fun x => congrArg ULift.up (funext fun s => ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (s.obj (Fin.last n)))
      (x (s ⋙ F)).down
  · rfl

section
variable {S : Type (u+1)} [SmallCategory S] (q : S ⥤ I)
  (W : S ⥤ ModuleCat.{u} R) (k : q ⋙ V ⟶ W)

/-- Pull small cochains back to a large diagram, changing coefficients at
the endpoint of each string. -/
@[expose] def expandStrings :
    cosimp V ⋙ ModuleCat.uliftFunctor.{u+1,u} R ⟶
      cosimp (W ⋙ FibreEval.raiseModules R) ⋙ low R where
  app a := ModuleCat.ofHom
    (X := (ModuleCat.uliftFunctor.{u+1,u} R).obj ((cosimp V).obj a))
    (Y := (low R).obj ((cosimp (W ⋙ FibreEval.raiseModules R)).obj a))
    { toFun := fun x s => ULift.up ((k.app (s.obj (Fin.last a.len))).hom (x.down (s ⋙ q)))
      map_add' := fun _ _ => funext fun _ => congrArg ULift.up (map_add _ _ _)
      map_smul' := fun _ _ => funext fun _ => congrArg ULift.up (map_smul _ _ _) }
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => congrArg ULift.up ?_)
    exact ConcreteCategory.congr_hom
      (k.naturality (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
      (x.down (θ.toOrderHom.monotone.functor ⋙ s ⋙ q))

/-- The comparison from a small Roos complex on pairs to strings of
simplices with a specified map to an endpoint test. -/
@[expose] def expandComplex :
    (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj V) ⟶
      (mc (low R)).obj (complexFunctor.obj (W ⋙ FibreEval.raiseModules R)) where
  f n := (expandStrings q W k).app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact coface_comm _ _ (expandStrings q W k) n

/-- Factor evaluation at endpoints through evaluation on pairs whenever
the chosen arrows are natural on the indexing category. -/
theorem restrictStrings_expand (b : F ⋙ G ≅ V) (E : S ⥤ J) (t : q ⋙ F ⟶ E) :
    Nonempty (Homotopy
      (restrictStrings G F b.hom ≫ expandComplex q (E ⋙ G)
        (Functor.whiskerLeft q b.inv ≫ Functor.whiskerRight t G))
      ((mc (low R)).map (FibreEval.pullComplex (G := G ⋙ FibreEval.raiseModules R)
        E (𝟙 _)))) := by
  obtain ⟨h⟩ := FibreEval.pullComplex_homotopy (G ⋙ FibreEval.raiseModules R) t
  refine ⟨(Homotopy.ofEq ?_).trans ((low R).mapHomotopy h)⟩
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => congrArg ULift.up ?_)
  exact ConcreteCategory.congr_hom (Iso.hom_inv_id_app_assoc b (q.obj (s.obj (Fin.last n)))
    (G.map (t.app (s.obj (Fin.last n))))) (x (s ⋙ q ⋙ F)).down

end

/-- The actual derived row computed by the raised small Roos complex. -/
@[expose] def raisedRoosIso (V : I ⥤ ModuleCat.{u} R) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj (derivedRow V) ≅
      Q.obj (((mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj V)).extend emb) :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.mapIso (Fibre.roosIso V) ≪≫
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.app ((complexFunctor.obj V).extend emb) ≪≫
      Q.mapIso (mapHomologicalComplexExtendIso (ModuleCat.uliftFunctor.{u+1,u} R) (complexFunctor.obj V) emb).symm

/-- Naturality includes the exchange of lifting and extension by zero. -/
theorem raisedRoosIso_natural (a : V ⟶ W) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map ((Fibre.row I R).map a) ≫ (raisedRoosIso W).hom =
      (raisedRoosIso V).hom ≫
        Q.map (extendMap ((mc (ModuleCat.uliftFunctor.{u+1,u} R)).map (complexFunctor.map a)) emb) := by
  have s := (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map_commSq (CommSq.mk (Fibre.roosIso_natural a))
  have t := CommSq.mk ((ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.hom.naturality
    (extendMap (complexFunctor.map a) emb))
  have v := Q.map_commSq (CommSq.mk
    (mapHomologicalComplexExtendIso_inv_naturality (ModuleCat.uliftFunctor.{u+1,u} R) _ (complexFunctor.map a) emb))
  exact (s.vert_comp (t.vert_comp v)).w

end Masullo.ADIV.PrimeComparison.MarkedDescent
