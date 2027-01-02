import NR15.Buckets.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}
variable {x : Box} {α : Mem (ℕ × ℕ)}
open Root.Bands (count count_pos)
variable {kr : Batch.Kernel F X} {dr : Batch.Driver X} {sl : Span} {J : ListId}
  {η θ ρ W : ℝ} {dims : Batch.Dims}
variable {v₀ : Recipe X}

def chunk (b r t : ℕ) := if t = 0 then (0,0) else ((r-t)/b,r/b-(r-t)/b+1)
theorem inside_chunk (y : r-t ≤ k) (z : k < r) :
    (chunk b r t).1 ≤ k/b ∧ k/b < (chunk b r t).1 + (chunk b r t).2 := by
  rw [chunk,ite_eq_right (by omega : t ≠ 0)];dsimp only
  exact ⟨Nat.div_le_div_right y,by have : k/b ≤ r/b := Nat.div_le_div_right z.le;omega⟩

theorem chunk_bound (u : 0 < b) :
    b * (chunk b r t).2 ≤ t + 2*b := by
  unfold chunk;split
  · simp
  dsimp only
  rw [mul_add,mul_one,Nat.mul_sub]
  have y := Nat.mod_add_div (r-t) b
  have z := Nat.mod_lt (r-t) u
  have f := Nat.mul_div_le r b
  omega

def ask (dr : Batch.Driver X) (sl : Span) (b n : ℕ) (α : Mem (ℕ × ℕ)) : Sheet X :=
  ((dr,sl.2),(sl.1,b),n,α)

def Supports (α : Mem (ℕ × ℕ)) (n : ℕ) (S : Finset ℕ) (f g : Mem ℕ) (b : ℕ) :=
  (∀ i ∈ S, i < n ∧ α i = chunk b (f i) (g i)) ∧
    ∀ i < n, i ∉ S → (α i).2 = 0

theorem Supports.size (z : Supports α n S f g b) (u : 0 < b) :
    b * amount α n ≤ (∑ i ∈ S, g i) + S.card*(2*b) := by
  rw [amount,← sum_subset (show S ⊆ range n from fun i y => mem_range.mpr (z.1 i y).1)
    (show ∀ i ∈ range n, i ∉ S → (α i).2 = 0 from fun i y => z.2 i (mem_range.mp y)),
    mul_sum,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum (fun _ y => by rw [(z.1 _ y).2];exact chunk_bound u)

theorem Supports.cells (z : Supports α n S f g b) (u : 0 < b) :
    Buckets.cells (ask dr sl b n α) ≤ (∑ i ∈ S, g i) + S.card*(2*b) +
      (sl.1+b)*Batch.colTile dr.1 := by
  refine Nat.add_le_add (z.size u) (Nat.mul_le_mul_right _ ?_)
  change count sl.1 b * b ≤ _
  rw [count,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Supports.hit (z : Supports α n S f g b) (u : 0 < b) (kr : Batch.Kernel F X)
    (m : j ∈ S) (y : f j-g j ≤ k) (l : k < f j) (r : k < sl.1) :
    vec (run kr (send (ask dr sl b n α)) (k/b) j) (sl.2 k) = kr.raw dr j (sl.2 k) := by
  obtain ⟨a₀,b₀⟩ := inside_chunk (b:=b) y l
  exact read kr (ask dr sl b n α) u r (z.1 j m).1 (by dsimp [ask];rw [(z.1 j m).2];exact a₀)
    (by dsimp [ask];rw [(z.1 j m).2];exact b₀)


end NR15.Buckets
