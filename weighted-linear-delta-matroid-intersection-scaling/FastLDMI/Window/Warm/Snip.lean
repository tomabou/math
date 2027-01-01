import FastLDMI.Window.Warm.Advance

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

/-! # The newly confirmed part of the tape -/

def popAfter (r : V → ℕ) (n : ℕ) : List V → Result (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i::l =>
    if n < r i then
      let y := popAfter r n l
      ⟨i::y.value,y.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,
        .read,.read,.read,.jump,.read,.read,.write,.write]⟩
    else ⟨[],steps [.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem pop_ok (g : V → ℕ) (n : ℕ) {l : List V}
    (v : l.Pairwise fun i j => g j < g i) :
    (popAfter g n l).value = l.filter (fun i => decide (n < g i)) ∧
    (popAfter g n l).cost ≤ 8+15*(popAfter g n l).value.length := by
  induction l with
  | nil => exact ⟨rfl,by simp [popAfter,steps]⟩
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp v
    by_cases h : n < g i
    · obtain ⟨x,y⟩ := ih b
      simp only [popAfter,h,if_true,List.filter_cons,decide_true,steps,List.length_cons,
        List.length_nil]
      exact ⟨congrArg (List.cons i) x,by omega⟩
    have x : l.filter (fun j => decide (n < g j)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j m
      simp [not_lt.mpr (le_trans (a _ m).le (not_lt.mp h))]
    simp [popAfter,h,steps,x]

def size (s : State V K) := ((univ : Finset V).filter fun i => 0 < s.stamp i).card

structure Strip (s t : State V K) (l : List V) : Prop where
  sorted : l.Pairwise fun i j => t.stamp j < t.stamp i
  mem : ∀ j, j ∈ l ↔ s.last < t.stamp j
  len : l.length + size s = size t

theorem Desk.Plays.strip (u : d.Plays D t R p) (v : Persists s t) (b : s.Valid M) :
    let x := popAfter d.stamp s.last d.tape.log
    Strip s t x.value ∧ x.cost ≤ 8+15*x.value.length := by
  rw [u.stamp]
  dsimp only
  obtain ⟨w,r⟩ := pop_ok _ s.last u.tape.order
  refine ⟨?_,r⟩
  rw [w]
  refine ⟨u.tape.order.filter _,?_,?_⟩
  · intro j
    simp only [List.mem_filter,u.tape.mem,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun x => Nat.lt_of_le_of_lt (Nat.zero_le _) x)
  let l := d.tape.log
  have x : l.length = size t := by
    rw [← List.toFinset_card_of_nodup u.tape.nodup]
    exact congrArg Finset.card (by ext i; simp [l,u.tape.mem])
  have y : (l.filter (fun j => !(decide (s.last < t.stamp j)))).length = size s := by
    rw [← List.toFinset_card_of_nodup (u.tape.nodup.filter _)]
    apply congrArg Finset.card
    ext i; simp only [l,List.mem_toFinset,List.mem_filter,u.tape.mem,mem_filter,mem_univ,
      true_and,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
    exact ⟨fun e => (v.cutoff b (a := some i) e.1).mp e.2, fun e =>
      ⟨v.grow e,(v.cutoff b (a := some i) (v.grow e)).mpr e⟩⟩
  rw [← x,← y]
  suffices h : ∀ w : List V, (w.filter (fun j => decide (s.last < t.stamp j))).length +
      (w.filter (fun j => !(decide (s.last < t.stamp j)))).length = w.length from h l
  intro w
  induction w with
  | nil => rfl
  | cons i l ih =>
    by_cases e : s.last < t.stamp i <;> simp [e] <;> omega

end
end FastLDMI.Gliding
