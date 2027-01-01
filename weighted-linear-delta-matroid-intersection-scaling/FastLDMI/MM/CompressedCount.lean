import FastLDMI.MM.Compressed

/-!
Exact cost of a compressed pivot. The quadratic term also includes
enumerating the selected coordinates and gathering the operands.
-/

namespace FastLDMI.MM.Schur
open Expr

variable {F : Type} [Field F] [DecidableEq F] {m k : ℕ} {s : Seed} {d : Bank}

def innerWork (s : Seed) (d : Bank) (F : Type) [Field F] (m k : ℕ) :=
  75 + (13 + 27*depth k k + reportTime s F k k (depth k k)) +
    plan k k 35 + plan m k 56 + plan k m 56 + plan m m 38 + loopCost k 9 +
    d.time F (m+1) k m k + d.time F (m+1) m m k

theorem selected_work (s : Seed) (d : Bank) (hk : k ≤ m) :
    (selected (F := F) hk).work s d = innerWork s d F m k := by
  simp only [selected,extend,finish,Pipeline.work,left,right,pipe_work,fst_work,
    snd_work,prepare_work,all_work,plus_work,innerWork]
  omega

theorem compressed_cost (hs : Good s) (hd : d.Good) (b : Flags m) (A : Sq F m) :
    (compressed s d b A).cost = (compact b).cost + 6 + innerWork s d F m (mask b).card := by
  simp only [compressed,Pipeline.run_eq hs hd,selected_work,(compact_chosen b).card]

def compactBudget (s : Seed) (d : Bank) (F : Type) [Field F] (m k : ℕ) :=
  500*(m+1)^2 + budget s F k k (depth k k) +
    d.time F (m+1) k m k + d.time F (m+1) m m k

theorem innerWork_bound (s : Seed) (d : Bank) (F : Type) [Field F] (hk : k ≤ m) :
    20*(m+1)^2 + 6 + innerWork s d F m k ≤ compactBudget s d F m k := by
  have rep := reportTime_le s F (fits k k).1 (fits k k).2.1
  have h1 : k^2 ≤ m^2 := Nat.pow_le_pow_left hk _
  have h2 : k*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
  have h3 : m*k ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hk
  unfold innerWork compactBudget plan loopCost
  ring_nf
  omega

theorem compressed_le (hs : Good s) (hd : d.Good) (b : Flags m) (A : Sq F m) :
    (compressed s d b A).cost ≤ compactBudget s d F m (mask b).card := by
  have hk := (compact_chosen b).le
  rw [(compact_chosen b).card] at hk
  rw [compressed_cost hs hd]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (compact_cost b) _) _)
    (innerWork_bound s d F hk)

theorem compressed_total (hs : Good s) (hd : d.Good) (A : Sq F m) (b : Flags m) :
    ∃ z t, compressedTask s d (A,b) z t ∧ PivotResult A b z ∧
      t ≤ compactBudget s d F m (mask b).card :=
  ⟨(compressed s d b A).value,(compressed s d b A).cost,rfl,
    compressed_valid hs hd b A, compressed_le hs hd b A⟩

end FastLDMI.MM.Schur
