import FastLDMI.Global.Spoke.Mark

/-! # Time of a union of selected supporting sets -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {D₀ : Finset U} {b₀ : V → Finset V} {r₀ : V → Writer V} {n₀ : U → ℕ}

variable (claim : ∀ i ∈ D₀, ∀ y, (r₀ (m (e i)) (e i) y).Ensures
    (Union y (· ∈ b₀ (e i))) (n₀ i))
include claim

theorem enlist_one (i : U) (x : V → Bool) :
    (enlist e m r₀ D₀ i x).Ensures (Union x (fun j => i ∈ D₀ ∧ j ∈ b₀ (e i)))
      (18+if i ∈ D₀ then n₀ i else 0) := by
  by_cases h : i ∈ D₀
  · have y := claim i h x
    simpa only [enlist,Ensures,bind_val,bind_time,test_val,test_time,bit,
      decide_true,if_true,Pulse.read,h,true_and,← add_assoc,Nat.reduceAdd] using
      (show Union x (· ∈ b₀ (e i)) (r₀ (m (e i)) (e i) x).val ∧
        18+(r₀ (m (e i)) (e i) x).time ≤ 18+n₀ i from
          ⟨y.1,Nat.add_le_add_left y.2 _⟩)
  simp [enlist,Ensures,test_val,test_time,bit,h,Union]

theorem group_cost (a : Axis U) (x : V → Bool) :
    (enlistAll a e m r₀ D₀ x).Ensures (Union x (fun j => ∃ i ∈ D₀, j ∈ b₀ (e i)))
      (3+a.len*25+∑ i ∈ D₀, n₀ i) := by
  have p (l : List U) (q : l.Nodup) :
      (roll l ref x (enlist e m r₀ D₀)).Ensures
        (Union x (fun j => ∃ i ∈ l, i ∈ D₀ ∧ j ∈ b₀ (e i)))
        (3+l.length*25+∑ i ∈ l.toFinset, if i ∈ D₀ then n₀ i else 0) := by
    induction l with
    | nil => exact ⟨by simp [roll,Union],le_rfl⟩
    | cons i l ih =>
      obtain ⟨h,r⟩ := List.nodup_cons.mp q
      let u := roll l ref x (enlist e m r₀ D₀)
      have t := enlist_one claim i u.val
      have v := ih r
      constructor
      · intro j
        change (enlist e m r₀ D₀ i u.val).val j ↔ _
        rw [t.1 j,show u.val j ↔ _ from v.1 j]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
        rw [or_assoc]
        exact or_congr Iff.rfl or_comm
      rw [List.length_cons,List.toFinset_cons,sum_insert (by simpa)]
      change 4+1+1+u.time+1+(enlist e m r₀ D₀ i u.val).time ≤ _
      have v₀ : u.time ≤ _ := v.2
      have := t.2
      omega
  have b : a.indices.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (a.contains _)
  simpa only [enlistAll,← sum_filter,b,filter_mem_eq_inter,univ_inter,a.contains,true_and] using
    p a.indices a.nodup

end
end FastLDMI.Global.Spoke
