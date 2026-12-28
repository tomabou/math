import GMP.Strict.Reader
import GMP.Strict.Route

/-! # Four in-range loads and their four checks -/

namespace GMP.Execution.Strict

open List GMP.Screen

def access : List Event := [.load,.assign,.compare,.guard,.load]

def edgeBlock : List Event :=
  access ++ [.assign,.arithmetic,.assign] ++ access ++ [.assign]

def block : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign] ++
  edgeBlock ++ [.assign,.arithmetic,.assign,.arithmetic,.assign] ++
  edgeBlock ++ [.assign]

theorem edge_events (a : Array ℕ) (i : ℕ) (room : i+1 < a.size) :
    (Screen.edge.protect.eval (a,i)).2 = edgeBlock := by
  have left : i < a.size := by omega
  simp only [Screen.edge,ScalarTerm.protect,ScalarTerm.guardIndex,ScalarTerm.guardRead,
    ScalarTerm.eval,ReadView.run,Index.run,number,join,choose,pureVal,op,left,room,
    decide_true,ite_true]
  rfl

theorem reader_events (a : Array ℕ) (i : ℕ) (room : 4*i+3 < a.size) :
    (reader.protect.eval (a,i)).2 = block := by
  have left : (Screen.edge.protect.eval (a,(1+1+(1+1))*i)).2 = edgeBlock :=
    edge_events a (4*i) (by omega)
  have right : (Screen.edge.protect.eval (a,(1+1+(1+1))*i+(1+1))).2 = edgeBlock :=
    edge_events a (4*i+2) room
  simp only [reader,base,second,ScalarTerm.protect,ScalarTerm.guardIndex,ScalarTerm.eval,
    ReadView.run,Index.run,number,join,pureVal,op]
  rw [left,right]
  rfl

theorem direct_reader : Direct.term reader.protect = true := by
  with_unfolding_all rfl

def blocks : ℕ → List Event
  | 0 => []
  | m+1 => block ++ blocks m

theorem measure (m : ℕ) : (blocks m).length = 40*m ∧ (blocks m).count .load = 8*m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [blocks,List.length_append,List.count_append,ih.1,ih.2]
    change 40 + 40*m = _ ∧ 8 + 8*m = _
    omega

end GMP.Execution.Strict
