import GMP.Time.Search.Scans

/-!
# Listing every active slot exactly once
-/

namespace GMP.Search.Frozen.Scans

open GMP.Graphic GMP.Cost Names Ordered.Input UMP.HI

variable {n m k : ℕ} {t : State (Node n m) Bit} {z : Timeline.Table}
  {v : VL (Node n m)} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

theorem whole (a : Timeline.Stores z v) (N p : ℕ) :
    let u := Cost.loop p (fun i w => level (i,w)) ((N,z),#[])
    u.1.1 = (N,z) ∧ u.1.2.toList = (order v p).map num ∧
      u.2 = 1+8*p+12*(order v p).length := by
  induction p with
  | zero => simp [order]
  | succ p ih =>
    let prev := Cost.loop p (fun i w => level (i,w)) ((N,z),#[])
    obtain ⟨eq,vals,price⟩ := ih
    obtain ⟨same,more,time⟩ := level_eq a N p prev.1.2
    have keep : prev.1.1 = (N,z) := eq
    have state : prev.1 = ((N,z),prev.1.2) := Prod.ext keep rfl
    dsimp only
    rw [Cost.loop_succ]
    change (level (p,prev.1)).1.1 = _ ∧ (level (p,prev.1)).1.2.toList = _ ∧
      prev.2+(level (p,prev.1)).2+2 = _
    rw [state,same,more,time,order_succ,List.map_append,List.length_append]
    change prev.1.2.toList = _ at vals
    change prev.2 = _ at price
    rw [vals,price,VL.size]
    exact ⟨rfl,rfl,by omega⟩

def output (v : VL (Node n m)) :=
  ((order v (Tree.capacity n m)).map num).toArray

theorem compile_spec (a : Timeline.Stores z t.vl) (ok : valid A s t) :
    (compile z).1 = (z,output t.vl) ∧ (compile z).2 ≤ 7+20*Tree.capacity n m := by
  let N := Tree.capacity n m
  have len := (once ok.1.1.good N).length_le_card
  rw [width] at len
  have lim : (order t.vl N).length ≤ N := by
    refine len.trans ?_
    unfold N Tree.capacity
    omega
  obtain ⟨eq,vals,cost⟩ := whole a N N
  have out := congrArg List.toArray vals
  rw [Array.toArray_toList] at out
  simp only [compile,Cost.bind,Cost.size,a.size,Cost.extend,Cost.alloc,
    Array.replicate_zero,ret]
  refine ⟨Prod.ext (congrArg Prod.snd eq) out,?_⟩
  change 1 + (0 + (1 + 3*0 + ((Cost.loop N (fun i w => level (i,w)) ((N,z),#[])).2 + 0 + 1)
    + 1) + 1) + 1 ≤ 7+20*N
  rw [cost]
  omega

theorem output_iff (ok : valid A s t) (x : Node n m) :
    num x ∈ (output t.vl).toList ↔ t.Listed x := by
  simp [output,Names.injective.eq_iff,covers ok]

theorem output_once (ok : valid A s t) : (output t.vl).toList.Nodup := by
  unfold output
  rw [List.toList_toArray]
  exact (once ok.1.1.good _).map Names.injective

end GMP.Search.Frozen.Scans
