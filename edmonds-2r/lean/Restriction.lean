import Normalize

/-! # Restricting the resolvent to its active coordinates -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type*} [Field F] [DecidableEq I]
    {T S : I → Prop} [Fintype (Subtype T)]

def insertSub (v : Subtype T → V F) : Space I F := ∑ i, ins i.val (v i)

@[simp] theorem insertSub_in (v : Subtype T → V F) (i : Subtype T) :
    insertSub v i.val = v i := by
  rw [insertSub,Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [ins_apply]
    exact if_neg (show i.val ≠ j.val from fun e => ne (Subtype.ext e.symm))
  · simp

theorem insertSub_out (v : Subtype T → V F) (i : I) (ni : ¬ T i) :
    insertSub v i = 0 := by
  rw [insertSub,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [ins_apply]
  exact if_neg (show i ≠ j.val from fun e => ni (e.symm ▸ j.property))

theorem decompose (T : I → Prop) [Fintype (Subtype T)] (v : Space I F)
    (out : ∀ i, ¬ T i → v i = 0) :
    v = ∑ j : Subtype T, ins j.val (v j.val) := by
  change v = insertSub (fun j : Subtype T => v j.val)
  funext i
  by_cases hi : T i
  · exact (insertSub_in (fun j : Subtype T => v j.val) ⟨i,hi⟩).symm
  · rw [out i hi,insertSub_out _ _ hi]

namespace Net
variable {p : Net I F} {z : I → F} {i j : I}

def subBlock (p : Net I F) (T : I → Prop) (i j : Subtype T) := p.block i.val j.val

theorem sub_regular (op : p.OK z) (on : On T z) :
    BlockRegular (p.subBlock T) (fun i => z i.val) := by
  intro w hw
  have e : insertSub w = X z (0 + p.C (insertSub w)) := by
    funext i
    rw [zero_add,X_apply]
    by_cases hi : T i
    · let a : Subtype T := ⟨i,hi⟩
      change insertSub w a.val = z a.val • p.C (insertSub w) a.val
      rw [insertSub_in,hw]
      simp only [insertSub,map_sum,Finset.sum_apply,subBlock,block_apply]
    · rw [insertSub_out w i hi,on i hi,zero_smul]
  have h := (R_unique op e).symm
  rw [map_zero] at h
  funext i
  rw [← insertSub_in w i, h]
  rfl

theorem C_R (op : p.OK z) (on : On T z) (u : Space I F) (i : I) :
    p.C (p.R z u) i = ∑ k : Subtype T, p.block i k.val (p.R z u k.val) := by
  conv_lhs => rw [decompose T (p.R z u) (fun k hk => R_support op u (on k hk))]
  rw [map_sum,Finset.sum_apply]
  rfl

theorem R_sub (op : p.OK z) (on : On T z) (u : Space I F) (i : I) :
    p.R z u i = z i • (u i + ∑ k : Subtype T, p.block i k.val (p.R z u k.val)) := by
  conv_lhs => rw [R_solve op,X_apply,Pi.add_apply,C_R op on]

theorem Frame.solves (fr : p.Frame S) (sub : ∀ ⦃k⦄, T k → S k)
    (op : p.OK z) (on : On T z) :
    Solves (p.subBlock T) (fun i => z i.val) (fun i => p.R z p.b i.val) := by
  intro k
  have h := R_sub op on p.b k.val
  rw [(fr k.val (sub k.property)).1] at h
  exact h

theorem Frame.a_R (fr : p.Frame S) (sub : ∀ ⦃k⦄, T k → S k)
    (op : p.OK z) (on : On T z) (u : Space I F) :
    p.a (p.R z u) = ∑ k : Subtype T, (p.R z u k.val).2 := by
  conv_lhs => rw [decompose T (p.R z u) (fun k hk => R_support op u (on k hk))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => (fr k.val (sub k.property)).2.1 _

theorem move_b (op : p.OK z) (on : On T z) (i : I) :
    (p.move z).b i = p.b i +
      ∑ k : Subtype T, p.block i k.val (p.R z p.b k.val) := by
  change p.b i + _ = _
  rw [C_R op on]

theorem move_block (op : p.OK z) (on : On T z) (i j : I) (u : V F) :
    (p.move z).block i j u = p.block i j u +
      ∑ k : Subtype T, p.block i k.val (p.R z (p.C (ins j u)) k.val) := by
  change p.C (p.K z (ins j u)) i = _
  rw [K_eq op,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    map_add,Pi.add_apply,C_R op on]
  rfl

omit [Fintype (Subtype T)] in
theorem move_row (op : p.OK z) (i : I) (u : V F) :
    (p.move z).row i u = p.row i u + p.a (p.R z (p.C (ins i u))) := by
  change p.a (p.K z (ins i u)) = _
  rw [K_eq op,LinearMap.add_apply,map_add]
  rfl

theorem Frame.move_b (fr : p.Frame S) (hi : S i) (op : p.OK z) (on : On T z) :
    (p.move z).b i = e F +
      ∑ k : Subtype T, p.block i k.val (p.R z p.b k.val) := by
  rw [Net.move_b op on,(fr i hi).1]

theorem Frame.move_row (fr : p.Frame S) (sub : ∀ ⦃k⦄, T k → S k) (hi : S i)
    (op : p.OK z) (on : On T z) (u : V F) :
    (p.move z).row i u = u.2 +
      ∑ k : Subtype T, (p.R z (p.C (ins i u)) k.val).2 := by
  rw [Net.move_row op,(fr i hi).2.1,fr.a_R sub op on]

theorem Frame.complete_zero (fr : p.Frame T)
    (tested : ∀ i, T i → ∀ j, T j → i ≠ j → WordTests (p.block i j) (p.block j i))
    (edges : ∀ i, T i → ∀ j, T j → i ≠ j → p.H i j ≠ 0) : ¬ p.N T := by
  rintro ⟨z,on,op,ne⟩
  apply ne
  rw [h,fr.a_R (fun _ a => a) op on]
  have sol := fr.solves (fun _ a => a) op on
  refine complete (p.subBlock T) _ _ sol (fun i => (fr i.val i.property).2.2) ?_ ?_
  · exact fun i j nij => tested _ i.property _ j.property (fun e => nij (Subtype.ext e))
  · intro i j nij
    have ne := edges _ i.property _ j.property (fun e => nij (Subtype.ext e))
    rwa [fr.H_eq i.property j.property] at ne

theorem Frame.empty_zero (fr : p.Frame T)
    (edges : ∀ i, T i → ∀ j, T j → p.H i j = 0) : ¬ p.N T := by
  rintro ⟨z,on,op,ne⟩
  apply ne
  rw [h,fr.a_R (fun _ a => a) op on]
  refine empty (sub_regular op on) (fr.solves (fun _ a => a) op on) ?_
  intro i j
  have h := edges _ i.property _ j.property
  rwa [fr.H_eq i.property j.property] at h

end Net
end SymbolicRank

