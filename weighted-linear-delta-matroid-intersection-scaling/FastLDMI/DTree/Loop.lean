import FastLDMI.DTree.Single

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Amortization of a whole light-child pass

Only the patch-stack length is carried between calls. The proof
counts completed refreshes explicitly. The fees for recursive calls
are evaluated on exactly the answers stored in the final buffer.
-/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]


theorem Stage.run_ok (h : MM.Realizes g₀ ε S T' C D)
    (t : Alt E) (q : Alt B) (m : b ≤ p.slots.len+1)
    (a₀ : Stage a E F B b d w c x)
    (nd : l.Nodup)
    (all : ∀ j ∈ l, Offered c j (p.lookup j) ∧ j ∈ d ∧ j ∉ w ∧ Pays post fee ask j (x.replies j)) :
    let u := run p g₀ b ask x l
    (∀ j ∈ l, post j (u.value.replies j)) ∧
    (∀ j ∉ l, u.value.replies j = x.replies j) ∧
    (∃ c', Stage a E F B b d (l.toFinset ∪ w) c' u.value) ∧
    ∃ f : ℕ, f*b+u.value.table.patches.length = x.table.patches.length+l.length ∧
      (u.cost : ℝ) ≤ 4 +
        (∑ j ∈ l.toFinset, fee j (u.value.replies j)) +
        (∑ j ∈ l.toFinset, (localFee p.slots.len b (p.rows j).len:ℝ)) +
        f*refresh C D ε p.slots.len b := by
  induction l generalizing x c w with
  | nil =>
    refine ⟨by simp,fun _ _ => rfl,⟨c,by simpa [run] using a₀⟩,0,by simp [run],?_⟩
    simp [run,steps]
  | cons j l ih =>
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨o,k,n,r⟩ := all j (List.mem_cons_self ..)
    let v := step p g₀ b ask x j
    obtain ⟨e,f,s,d₁,h₁,p₁⟩ := a₀.step_ok h o t q k n r m
    have nxt : ∀ i ∈ l, Offered (Slots.set c j (v.value.replies j).ray) i (p.lookup i) ∧
        i ∈ d ∧ i ∉ insert j w ∧ Pays post fee ask i (v.value.replies i) := by
      intro i h
      obtain ⟨o,k,n,r⟩ := all i (List.mem_cons_of_mem _ h)
      have ne : i ≠ j := by rintro rfl; contradiction
      exact ⟨o.set _,k,by simp [ne,n],by rw [show v.value.replies i = _ from f i ne]; exact r⟩
    let y := run p g₀ b ask v.value l
    obtain ⟨es,fs,⟨c',ss⟩,d₂,h₂,p₂⟩ := ih s nd nxt
    have j₁ : y.value.replies j = v.value.replies j := fs j nj
    intro u
    have z : u.value = y.value := rfl
    rw [z]
    refine ⟨?_,?_,⟨c',?_⟩,d₁+d₂,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with a|a
      · subst i; rw [j₁]; exact e
      exact es i a
    · intro i hi
      have w := not_or.mp (mt List.mem_cons.mpr hi)
      exact (fs i w.2).trans (f i w.1)
    · rw [List.toFinset_cons,insert_union,← union_insert]
      exact ss
    · change d₁*b+v.value.table.patches.length = _ at h₁
      change d₂*b+y.value.table.patches.length = v.value.table.patches.length+_ at h₂
      rw [List.length_cons,add_mul]
      omega
    rw [List.toFinset_cons,sum_insert (by simpa using nj),sum_insert (by simpa using nj),j₁]
    change ((v.cost+y.cost+18:ℕ):ℝ) ≤ _
    change (v.cost:ℝ)+18 ≤ fee j (v.value.replies j) + _ + _ at p₁
    change (y.cost:ℝ) ≤ 4 + (∑ j ∈ l.toFinset, fee j (y.value.replies j)) + _ + _ at p₂
    push_cast
    rw [add_mul]
    linarith only [p₁,p₂]

end Online

end
end FastLDMI.DTree
