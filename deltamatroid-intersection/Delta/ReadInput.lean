module

public import Delta.Gate

/-! Compilation of the sign, twist and fair-bit part to read/compare nodes.
For each public cap there is one finite tree for every input below it.
Its path bound depends on the actual weights. -/
@[expose] public section

namespace Delta
namespace Gate
open Finset
noncomputable section

variable {E J : Type*} [DecidableEq E] [Fintype E] [Fintype J] [DecidableEq J]

abbrev Entry := ℤ × Bool × Bool

def entry (B : ℕ) (i : E) : Gate E J Entry :=
  (locate i 0 (B+1)).bind fun w => (read (.left i)).bind fun s =>
    (read (.right i)).bind fun t => .done (w,s,t)

def row (b : Board E) (i : E) : Entry := (b.w i,decide (i ∈ b.S),decide (i ∈ b.T))

def board (a : E → Entry) : Board E :=
  ⟨univ.filter fun i => (a i).2.1, univ.filter fun i => (a i).2.2, fun i => (a i).1⟩

theorem board_row (b : Board E) : board (row b) = b := by
  have h (s : Finset E) : (univ.filter fun i => decide (i ∈ s)) = s := by ext; simp
  exact congrArg₂ (fun s t => (⟨s,t,b.w⟩ : Board E)) (h b.S) (h b.T)

omit [DecidableEq J] [Fintype J] in
theorem entry_run (b : Board E) (x : J → Bool) (i : E) {B : ℕ} (h : b.size ≤ B) :
    ((entry B i).run b x).value = row b i ∧ ((entry B i).run b x).cost ≤ 8+4*b.rho i := by
  have hu : (b.w i).natAbs ≤ B := (mass_le b.rho i).trans ((Nat.le_add_left _ _).trans h)
  have z := locate_run b x i 0 (B+1) (Nat.zero_le _) (by omega)
  simp only [entry,bind_run,Timed.bind,read_run,run,Timed.ret,Question.get,row,Board.rho,z.1,true_and]
  have hh := z.2
  omega

omit [DecidableEq J] [Fintype J] in
theorem read_board (E J : Type*) [Fintype E] [DecidableEq E] (B : ℕ) :
    ∃ q : Gate E J (Board E), ∀ b x, b.size ≤ B →
      (q.run b x).value = b ∧ (q.run b x).cost ≤ 8*b.size := by
  obtain ⟨q,hq⟩ := gather (entry (J := J) (E := E) B) (fun b _ => row b)
    (fun b i => 8+4*b.rho i) (fun b => b.size ≤ B) (fun b x i => entry_run b x i)
  refine ⟨q.bind fun a => .done (board a),?_⟩
  intro b x h
  have hh := hq b x h
  rw [bind_run]
  simp only [Timed.bind,run,Timed.ret,hh.1,board_row,Nat.add_zero,true_and]
  refine hh.2.trans ?_
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← Finset.mul_sum]
  simp only [Board.size,mass]
  omega

theorem read_tape (E J : Type*) [DecidableEq E] [Fintype J] [DecidableEq J] :
    ∃ q : Gate E J (J → Bool), ∀ b x,
      (q.run b x).value = x ∧ (q.run b x).cost ≤ 2*Fintype.card J := by
  obtain ⟨q,hq⟩ := gather (fun j : J => read (E := E) (.coin j)) (fun _ x => x)
    (fun _ _ => 2) (fun _ => True) (by intros; simp [read_run,Question.get])
  exact ⟨q,fun b x => by simpa [mul_comm] using hq b x trivial⟩

theorem load {Y : Type*} (B : ℕ) (f : Board E → (J → Bool) → Y) :
    ∃ q : Gate E J Y, ∀ b x, b.size ≤ B →
      (q.run b x).value = f b x ∧ (q.run b x).cost ≤ 8*b.size + 2*Fintype.card J := by
  obtain ⟨a,ha⟩ := read_board E J B
  obtain ⟨c,hc⟩ := read_tape E J
  refine ⟨a.bind fun b => c.bind fun x => .done (f b x),?_⟩
  intro b x h
  simp only [bind_run,Timed.bind,run,Timed.ret,(ha b x h).1,(hc b x).1,Nat.add_zero]
  exact ⟨trivial,Nat.add_le_add (ha b x h).2 (hc b x).2⟩

end
end Gate
end Delta
