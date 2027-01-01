import FastLDMI.TS2.Cross.Labels

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

variable {g : Fin n → Fin n} {D : Finset (Fin l)} {L : List (Fin l)}

def fillMap (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) (L : List (Fin l)) :=
  roll L ref (fun _ => none) (insert t π g D)

theorem found (b : (fillMap t π g D L).val u = some r) :
    r ∈ D ∧ addr t π g r = u := by
  induction L with
  | nil => simp [fillMap,roll] at b
  | cons j L ih =>
    change (insert t π g D j (fillMap t π g D L).val).val u = some r at b
    rw [insert_val] at b
    split at b
    · rename_i v
      by_cases p : u = addr t π g j
      · rw [p,Function.update_self,Option.some.injEq] at b
        subst j
        exact ⟨v,p.symm⟩
      rw [Function.update_of_ne p] at b
      exact ih b
    exact ih b

theorem discover (v : ∀ j ∈ D, addr t π g j = addr t π g r → j = r)
    (a : r ∈ D) (b : r ∈ L) :
    (fillMap t π g D L).val (addr t π g r) = some r := by
  induction L with
  | nil => simp at b
  | cons j L ih =>
    change (insert t π g D j (fillMap t π g D L).val).val _ = _
    rw [insert_val]
    split
    · rename_i k
      by_cases p : j = r
      · rw [p,Function.update_self]
      rw [Function.update_of_ne (fun q => p (v _ k q.symm))]
      exact ih ((List.mem_cons.mp b).resolve_left (Ne.symm p))
    rename_i h
    exact ih ((List.mem_cons.mp b).resolve_left (fun y => h (y ▸ a)))

def setup (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) := do
  let q ← tab (Strip.fin l) fun _ => ref (none : Option (Fin l))
  roll (List.finRange l) ref q (insert t π g D)

theorem setup_ok (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) :
    (setup t π g D).Ensures (· = (fillMap t π g D (List.finRange l)).val) (8+l*36) := by
  let x := tab (Strip.fin l) fun _ => ref (none : Option (Fin l))
  have b : x.time ≤ 4+l*5 := by
    refine (tab_le _ (n:=1) (fun _ => le_rfl)).trans ?_
    rw [Strip.fin_len]
  have y := roll_le (List.finRange l) (p:=ref) x.val (insert t π g D) (n:=1)
    (fun _ => le_rfl) (insert_time t π g D)
  rw [List.length_finRange] at y
  refine ⟨rfl,?_⟩
  rw [setup,bind_time]
  unfold x at b y
  linarith only [b,y]

end Cross

end
end FastLDMI.TS2
