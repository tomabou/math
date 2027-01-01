import FastLDMI.Tier.Rectangular.Pair

/-! # In-place scalar edits on an arbitrary rectangular submatrix -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


variable {d₀ : I → I → K → Pulse K}

def editAt (d : I → I → K → Pulse K) (i j : I) (A : Matrix I I K) := do
  let a ← cell A i j
  let b ← d i j a
  write A i j b

def editLine (d : I → I → K → Pulse K) (t : List I) (i : I) (A : Matrix I I K) :=
  roll t ref A (editAt d i)

def edit (d : I → I → K → Pulse K) (s t : List I) (A : Matrix I I K) :=
  roll s ref A (editLine d t)

omit [Field K]

theorem edit_val (d : I → I → K → Pulse K) (A : Matrix I I K)
    (u : s.Nodup) (v : t.Nodup) (x y : I) :
    (edit d s t A).val x y =
      if x ∈ s ∧ y ∈ t then (d x y (A x y)).val else A x y := by
  have line (B : Matrix I I K) (i : I) (x y : I) :
      (editLine d t i B).val x y =
        if x = i ∧ y ∈ t then (d x y (B x y)).val else B x y := by
    simp only [editLine,roll_val,ref_val]
    clear u
    induction t with
    | nil => simp
    | cons j t ih =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp v
      rw [List.foldr_cons,editAt,bind_val,bind_val,write_val]
      by_cases e : x = i ∧ y = j
      · obtain ⟨rfl,rfl⟩ := e
        simp [ih q,p]
      rw [if_neg e,ih q]
      simp only [List.mem_cons,and_or_left,or_iff_right e]
  simp only [edit,roll_val,ref_val]
  induction s generalizing x with
  | nil => simp
  | cons i s ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp u
    rw [List.foldr_cons,line,ih q]
    by_cases z : x = i
    · subst x; simp [p]
    simp [z]

theorem editAt_time (v : ∀ i j a, (d₀ i j a).time ≤ n) (i j : I) (A : Matrix I I K) :
    (editAt d₀ i j A).time ≤ n+24 := by
  simp only [editAt,bind_time,cell_time,cell_val,write,Pulse.read,Pulse.put,ref_time]
  have := v i j (A i j)
  omega

theorem edit_time (v : ∀ i j a, (d₀ i j a).time ≤ n) (s t : List I) (A : Matrix I I K) :
    (edit d₀ s t A).time ≤ 3+s.length*(10+t.length*(n+31)) := by
  have z (i : I) (B : Matrix I I K) :
      (editLine d₀ t i B).time ≤ 3+t.length*(n+31) := by
    refine (roll_le t B _ (n:=1) (m:=n+24) (fun _ => le_rfl) (editAt_time v i)).trans_eq ?_
    rw [show 1+(n+24)+6 = n+31 by omega]
  refine (roll_le s A _ (n:=1) (fun _ => le_rfl) z).trans_eq ?_
  congr 2
  omega

end
end FastLDMI.Tier.Rectangular
