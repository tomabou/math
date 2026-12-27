import GeneralMatching.Visit.Neighbours

/-! 辺の分類に同じ辺表の入力を二回使い、各葉の列だけを連結する。 -/
namespace GM.Visit.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm
noncomputable section

def lhs : Code ℝ Visit.lhs := arg.snd.fst
def rhs : Code ℝ Visit.rhs := arg.snd.snd.fst
def divide : Code ℝ (fun x : ℕ × GM.Edges => Visit.divide x.1 x.2) :=
  (Trie.P.group lhs).pair (Trie.P.group rhs)
def arcs : Code ℝ (fun x : ℕ × Neighbours × ℕ => Visit.arcs x.1 x.2.1 x.2.2) :=
  let l := (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Trie.P.bucket
  let r := (arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.bucket
  (l.append r).map arg.snd.fst
def gather : Code ℝ (fun x : ℕ × Neighbours × List ℕ => Visit.gather x.1 x.2.1 x.2.2) :=
  arg.snd.snd.flatMap ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq arcs)

theorem divide_time (n : ℕ) (l : GM.Edges) :
    divide.time (n,l) ≤ (764*n+440)*l.length+20 := by
  have := Trie.P.group_time lhs (c:=5) (by intros; unfold lhs; scalar_time; omega) n l
  have := Trie.P.group_time rhs (c:=7) (by intros; unfold rhs; scalar_time; omega) n l
  unfold divide; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem arcs_time (n : ℕ) (b : Neighbours) (i : ℕ) :
    arcs.time (n,b,i) ≤ 302*n+175+90*(Visit.arcs n b i).length := by
  have := Trie.P.bucket_time n b.1 i
  have := Trie.P.bucket_time n b.2 i
  unfold arcs
  apply le_trans (map_le _ _ _ 5 ?_)
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (append_le _ _ _) _) _)
    scalar_time
    simp only [Visit.arcs,List.length_map,List.length_append,Nat.mul_add]; omega
  · intro _ _; scalar_time; omega

theorem gather_time (n : ℕ) (b : Neighbours) (l : List ℕ) :
    gather.time (n,b,l) ≤ (302*n+260)*l.length+128*(Visit.gather n b l).length+20 := by
  unfold gather
  apply le_trans (flatMap_pay _ _ _ (302*n+210) 90 ?_)
  · scalar_time
    rw [show 50 + (302*n+210) = 302*n+260 by omega]; simp only [Visit.gather,List.length_flatMap]; omega
  · intro i _; have := arcs_time n b i; scalar_time; omega

end
end GM.Visit.P

