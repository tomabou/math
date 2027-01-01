import FastLDMI.Tier.Stream.Certificate

/-! # Visiting only the members of different children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}


section
variable {I W : Type} {α : ℕ}

def build (l : List I) (f : I → List W → Pulse (List W)) (tail : List W) :=
  roll l ref tail f

theorem build_time (l : List I) (f : I → List W → Pulse (List W))
    (tail : List W) (size : I → ℕ) {b : ℕ}
    (u : ∀ i ∈ l, ∀ t, (f i t).time ≤ b+α*size i) :
    (build l f tail).time ≤ 3+l.length*(7+b)+α*(l.map size).sum := by
  unfold build
  induction l with
  | nil => simp [roll]
  | cons i l ih =>
    have a := u i List.mem_cons_self (roll l ref tail f).val
    have x := ih (fun j p => u j (List.mem_cons_of_mem i p))
    rw [roll,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add α (size i)]
    simp only [ref_time,ref_val]; omega

theorem build_val (l : List I) (f : I → List W → Pulse (List W))
    (tail : List W) (y : I → List W)
    (u : ∀ i ∈ l, ∀ t, (f i t).val = y i ++ t) :
    (build l f tail).val = l.flatMap y ++ tail := by
  unfold build
  rw [roll_val]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,ref_val,u i List.mem_cons_self,
      ih (fun j p => u j (List.mem_cons_of_mem i p)),List.flatMap_cons,List.append_assoc]

theorem length_flat (l : List I) (y : I → List W) :
    (l.flatMap y).length = (l.map fun i => (y i).length).sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.map_cons,List.length_append,List.sum_cons,ih]

theorem length_flat_le (l : List I) (y : I → List W) {a : I}
    (d : l.Nodup) (q : ∀ i ∈ l, i ≠ a → y i ≠ []) :
    l.length ≤ 1+(l.flatMap y).length := by
  classical
  have g (l : List I) (d : l.Nodup)
      (q : ∀ i ∈ l, i ≠ a → y i ≠ []) :
      l.length ≤ (if a ∈ l then 1 else 0)+(l.flatMap y).length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp d
      have j := ih v (fun k t => q k (List.mem_cons_of_mem i t))
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      by_cases e : i = a
      · subst i
        rw [if_neg u] at j
        rw [if_pos List.mem_cons_self]
        omega
      have p := List.length_pos_iff.mpr (q i List.mem_cons_self e)
      simp only [List.mem_cons,Ne.symm e,false_or]
      omega
  have h := g l d q
  split at h <;> omega

end

end
end FastLDMI.Tier.Stream
