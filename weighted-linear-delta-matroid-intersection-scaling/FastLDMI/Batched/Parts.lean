import FastLDMI.Batched.Chunks

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}

structure Valid (d : ℕ) (l : List α) (z : Parts α) : Prop where
  count : z.1 = z.2.1.length
  bound : z.1 ≤ d
  full : ∀ s ∈ z.2.2, s.length = d
  total : l.length = z.1 + d*z.2.2.length
  same : z.2.1 ++ z.2.2.flatten = l

theorem split_valid (l : List α) (h : 0 < d) : Valid d l (split d l).val := by
  induction l with
  | nil => constructor <;> simp [split,Pulse.join]
  | cons i l ih =>
    rw [split]
    simp only [bind_val,ref_val,Pulse.join,Pulse.cons,plus,fst,snd,Pulse.lt,test_val,decide_eq_true_eq]
    obtain ⟨e,u,t,m,s⟩ := ih
    split
    · constructor
      · simp [e]
      · simpa using (show (split d l).val.1 < d from by assumption)
      · exact t
      · simp only [List.length_cons];omega
      · simp [s]
    have v : (split d l).val.1 = d := by omega
    constructor
    · rfl
    · exact h
    · simpa only [List.forall_mem_cons] using And.intro (e.symm.trans v) t
    · simp only [List.length_cons,Nat.mul_succ];omega
    · simp [s]

structure Chunked (d : ℕ) (l : List α) (z : List (List α)) : Prop where
  bound : ∀ s ∈ z, s.length ≤ d
  cost : d*z.length ≤ l.length+d
  flat : z.flatten = l

theorem groups (l : List α) (h : 0 < d) : Chunked d l (chunks d l).val := by
  obtain ⟨e,u,t,m,s⟩ := split_valid l h
  rw [chunks_val]
  constructor
  · exact List.forall_mem_cons.mpr ⟨e.symm.le.trans u,fun i k => (t i k).le⟩
  · rw [List.length_cons,Nat.mul_succ];omega
  · exact s

theorem roll_on (l : List α) (x : β) (f : α → β → Pulse β)
    (h : ∀ i ∈ l, ∀ a, (f i a).time ≤ t) :
    (roll l ref x f).time ≤ 3+l.length*(7+t) := by
  induction l with
  | nil => exact le_of_eq (by simp [roll])
  | cons i l ih =>
    have u := ih (fun i b => h i (.tail _ b))
    have e := h i (.head _) (roll l ref x f).val
    rw [roll]
    simp only [ref_val,ref_time,List.length_cons,Nat.succ_mul]
    omega


end
end FastLDMI.Batched
