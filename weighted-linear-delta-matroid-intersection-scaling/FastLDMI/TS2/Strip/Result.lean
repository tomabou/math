import FastLDMI.TS2.Strip.Blocks

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Pulse (fill fill_time fill_val cell cell_val cell_time invoke invoke_val invoke_time)
variable {π : K × K → Pulse K} {u : Axis V}
    {α : V ≃ Fin n} {δ : I ≃ Fin k} {β : MM.Bank}
variable [Fintype I] [DecidableEq I]
variable {d : Axis I} {T m : ℕ}

theorem blocks_val (g : β.Good) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (p : 0 < T) (w : ∀ q, Whole h (U q)) (z : Chain h B U s L ∅) (c : Clean h B s)
    (b : L.length ≤ m) : Solved B U s (blocks β d u α δ T B m L).val := by
  induction m generalizing s L with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)] at z
    rw [z.last,blocks]
    exact nil_solved B U d
  | succ m ih =>
    rw [blocks]
    simp only [bind_val,ref_val,Pulse.fst,Pulse.snd,split_val,test_val,List.isEmpty_iff]
    obtain ⟨t,y,r⟩ := chunk z T
    split
    · rename_i e
      rw [e] at r
      rw [r.last] at y
      rw [ending,bind_val]
      exact batch_val d y c w (nil_table B d) (nil_solved B U d)
    have t' := c.restrict y.march.sub (y.march.whole c.whole)
    have o := ih r t' (by rw [List.length_drop];omega)
    rw [stage,bind_val]
    exact batch_val d y c w (prepares g d u α δ B _) o

theorem ending_time (d : Axis I) (z : Chain h B U s L ∅) :
    (ending d B L).time ≤ 5+d.len*5+(d.len+1)*(60+L.length*(255+120*s.card)) := by
  have a := batch_time d z (nil_table B d) (nil_solved B U d)
  have b := tab_le d (p:=fun _ => ref ([] : Rope V K)) (n:=1) (fun _ => le_rfl)
  rw [card_empty,Nat.sub_zero] at a
  rw [ending,bind_time]
  unfold nilbank at *
  norm_num at a b
  omega

theorem stage_time (g : β.Good) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (z : Chain h B U s L t) (a : Solved B U t A) :
    (stage β d u α δ B L A).time ≤ cap β K k n+1+
      (d.len+1)*(60*(t.card+1)+L.length*(255+120*(s.card-t.card))) := by
  rw [stage,bind_time]
  exact Nat.add_le_add (Nat.add_le_add_right (prepare_time g d u α δ a) 1)
    (batch_time d z (prepares g d u α δ B A) a)

end Strip

end
end FastLDMI.TS2
