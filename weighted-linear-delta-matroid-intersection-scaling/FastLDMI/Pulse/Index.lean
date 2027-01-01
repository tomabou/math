import FastLDMI.Pulse.Core

/-! # Branching with an array bound available for the selected branch -/
namespace FastLDMI.Pulse
variable {A : Type} {P : Prop} {n m : ℕ}

def branch (p : Pulse Bool) (ok : p.val ↔ P) (l : P → Pulse A) (r : ¬P → Pulse A) :=
  verified (P:=fun b : Bool => b ↔ P) p ok fun b h => do
    let _ ← ref b
    if e : b then l (h.mp e) else r (mt h.mpr e)

theorem branch_yes {p : Pulse Bool} {ok : p.val ↔ P} {l : P → Pulse A} {r : ¬P → Pulse A}
    (h : P) : (branch p ok l r).val = (l h).val ∧
    (branch p ok l r).time = p.time+3+(l h).time := by
  simp only [branch,verified_val,verified_time,bind_val,bind_time,ref_time,dif_pos (ok.mpr h)]
  exact ⟨trivial,by omega⟩

theorem branch_no {p : Pulse Bool} {ok : p.val ↔ P} {l : P → Pulse A} {r : ¬P → Pulse A}
    (h : ¬P) : (branch p ok l r).val = (r h).val ∧
    (branch p ok l r).time = p.time+3+(r h).time := by
  simp only [branch,verified_val,verified_time,bind_val,bind_time,ref_time,dif_neg (mt ok.mp h)]
  exact ⟨trivial,by omega⟩

def restrict (m i : ℕ) : Pulse (Option (Fin m)) :=
  branch (lt i m) (P:=i<m) (by simp [lt])
    (fun h => ref (some ⟨i,h⟩)) (fun _ => ref none)

theorem restrict_val (m i : ℕ) :
    (restrict m i).val = if h : i < m then some ⟨i,h⟩ else none := by
  unfold restrict
  by_cases b : i<m
  · rw [dif_pos b]; exact (branch_yes b).1
  rw [dif_neg b]; exact (branch_no b).1

theorem restrict_time (m i : ℕ) : (restrict m i).time = 7 := by
  unfold restrict
  by_cases b : i<m
  · exact (branch_yes b).2
  exact (branch_no b).2

def both (x y : Bool) := test x (fun _ => ref y) (fun _ => ref false)
def either (x y : Bool) := test x (fun _ => ref true) (fun _ => ref y)
def neg (x : Bool) := test x (fun _ => ref false) (fun _ => ref true)

theorem both_val (x y : Bool) : (both x y).val ↔ x ∧ y := by
  cases x <;> cases y <;> decide

theorem either_val (x y : Bool) : (either x y).val ↔ x ∨ y := by
  cases x <;> cases y <;> decide

theorem neg_val (x : Bool) : (neg x).val ↔ ¬x := by cases x <;> decide

end FastLDMI.Pulse
