import FastLDMI.TS2.Strip.Budget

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

theorem step_time (β : MM.Bank) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (T : ℕ) (B : Matrix V V K) (m : ℕ) (L : Work I V K) :
    (blocks β d u α δ T B (m+1) L).time ≤ 40+38*T +
      if L.drop T = [] then (ending d B (L.take T)).time else
        (blocks β d u α δ T B m (L.drop T)).time +
        (stage β d u α δ B (L.take T) (blocks β d u α δ T B m (L.drop T)).val).time := by
  rw [blocks]
  have h := split_time T L
  simp only [bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,test_time,
    split_val,List.isEmpty_iff]
  split <;> omega

theorem tail_size (b : L.drop T ≠ []) : T < L.length := by
  have n := List.length_pos_of_ne_nil b
  rw [List.length_drop] at n;omega

theorem blocks_time (g : β.Good) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (p : 0 < T) (v : n ≤ T*T) (w : ∀ q, Whole h (U q)) (z : Chain h B U s L ∅)
    (c : Clean h B s) (x : L ≠ []) (b : L.length ≤ m) :
    T*(blocks β d u α δ T B m L).time ≤ budget β K k n T*s.card := by
  induction m generalizing s L with
  | zero => exact (x (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b))).elim
  | succ m ih =>
    refine (Nat.mul_le_mul_left T (step_time β d u α δ T B m L)).trans ?_
    obtain ⟨t,y,r⟩ := chunk z T
    split
    · rename_i e
      rw [e] at r
      rw [r.last] at y
      have f := ending_time d y
      rw [axis d δ] at f
      have l := z.length
      have j := List.length_pos_of_ne_nil x
      have e1 : 0 < s.card := by omega
      apply debit
      refine le_trans ?_ (common e1 (show (L.take T).length ≤ T by simp)
        (r:=0) (by exact Nat.mul_pos p e1) k)
      rw [show 60*(0+1) = 60 by decide]
      omega
    rename_i a
    have cs := c.restrict y.march.sub (y.march.whole c.whole)
    have e : (L.drop T).length ≤ m := by rw [List.length_drop];omega
    have q := ih r cs a e
    have f := stage_time g d u α δ y (blocks_val g d u α δ p w r cs e)
    rw [axis d δ] at f
    have l := y.length
    rw [List.length_take,min_eq_left (tail_size a).le] at l
    have j : T ≤ s.card-t.card := by omega
    have h : t.card+1 ≤ T*(s.card-t.card) :=
      le_trans (by have h := card_le_univ s; rw [dimension α] at h;omega :
        t.card + 1 ≤ T*T) (Nat.mul_le_mul_left T j)
    have m := common (p.trans_le j) (show (L.take T).length ≤ T by simp) h k
    rw [show s.card = (s.card-t.card)+t.card from (Nat.sub_add_cancel (by omega)).symm,
      Nat.mul_add (budget β K k n T)]
    rw [add_left_comm,Nat.mul_add]
    refine Nat.add_le_add q (debitMore ?_ j) |>.trans (Nat.add_comm ..).le
    omega

end Strip

end
end FastLDMI.TS2
