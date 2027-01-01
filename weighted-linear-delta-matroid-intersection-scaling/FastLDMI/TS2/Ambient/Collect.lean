import FastLDMI.TS2.Ambient.Layout

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ambient

open Small Isle Pulse Compress
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {A : Type} {n : ℕ} {m : V → V} {e : U → V} {l : List V}

def collect (v : Layout V) (C : Finset V) :=
  roll (List.finRange (Fintype.card V)) (loop v fun i => do
    let b ← bit C i
    join b i) [] fun x l => do
      let b ← Pulse.fst x
      let i ← Pulse.snd x
      test b (fun _ => Pulse.cons i l) (fun _ => ref l)

theorem collect_val (v : Layout V) (C : Finset V) :
    (collect v C).val =
      ((List.finRange (Fintype.card V)).map v.pos.symm).filter (fun i => decide (i ∈ C)) := by
  rw [collect,roll_val]
  simp only [loop,bind_val,test_val,Pulse.join,bit,Pulse.read,Pulse.fst,Pulse.snd,Pulse.cons,ref_val]
  generalize List.finRange (Fintype.card V) = t
  induction t with
  | nil => rfl
  | cons i t ih => simp only [List.foldr_cons,List.map_cons,List.filter_cons,ih]

theorem collect_le (v : Layout V) (C : Finset V) :
    (collect v C).time ≤ 3 + v.len*31 := by
  unfold collect
  apply le_trans (roll_le (n:=12) (m:=13) _ _ _ (fun _ => le_rfl) ?_)
  · rw [List.length_finRange,length_eq]
  intro a b
  simp only [bind_time,Pulse.fst,Pulse.snd,test_time,ref_time,Pulse.cons]
  split <;> decide

theorem collected (v : Layout V) (C : Finset V) :
    (collect v C).Ensures (fun l => l.Nodup ∧ l.toFinset = C) (3+v.len*31) := by
  refine ⟨?_,collect_le _ _⟩
  rw [collect_val]
  refine ⟨((List.nodup_finRange _).map v.pos.symm.injective).filter _,?_⟩
  ext i
  simp [Equiv.symm_apply_eq]

end Ambient

end
end FastLDMI.TS2
