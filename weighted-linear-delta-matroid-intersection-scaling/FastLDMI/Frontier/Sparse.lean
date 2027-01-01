import FastLDMI.Frontier.Billing

/-!
# Sparse rows of the pending linear map

Only absorption changes the linear matrix. One issued receipt per
absorption is enough to cover its exceptional rows at restoration.
Rows read in one half of a congruence refer to a common input table.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

def Sparse (s : Finset V) (L : Matrix V V K) :=
  ∀ i ∉ s, ∀ j, L i j = (1 : Matrix V V K) i j

def mixing (L : Matrix V V K) (i j : V) := L i j - (1 : Matrix V V K) i j

variable {s : Finset V}

omit [Fintype V] in
theorem Sparse.blank : Sparse (∅ : Finset V) (1 : Matrix V V K) := fun _ _ _ => rfl

omit [Fintype V] in
theorem Sparse.away (e : Sparse s L) {i : V} (h : i ∉ s) (j : V) : mixing L i j = 0 := by
  rw [mixing,e _ h,sub_self]

theorem Sparse.fork (e : Sparse s L) (r : V → K) (b : V) :
    Sparse (insert b s) (fork b r * L) := by
  intro i out j
  have a : b ≠ i := by rintro rfl; exact out (mem_insert_self ..)
  rw [fork_row,if_neg a,add_zero]
  exact e _ (fun x => out (mem_insert_of_mem x)) _

theorem Sparse.left {U : Type} (e : Sparse s L) (D : Matrix V U K) (i : V) (j : U) :
    (Lᵀ * D) i j = D i j + ∑ k ∈ s, mixing L k i * D k j := by
  rw [sum_subset (subset_univ s) (by
    intro k _ h
    rw [e.away h,zero_mul])]
  simp only [mixing,sub_mul,sum_sub_distrib]
  have z : ∑ k, (1 : Matrix V V K) k i * D k j = D i j := by
    simp [one_apply,ite_mul]
  rw [z,Matrix.mul_apply]
  simp only [transpose_apply]
  ring

theorem Sparse.right {U : Type} (e : Sparse s L) (D : Matrix U V K) (i : U) (j : V) :
    (D * L) i j = D i j + ∑ k ∈ s, D i k * mixing L k j := by
  have a := e.left Dᵀ j i
  rw [← transpose_mul,transpose_apply] at a
  simpa only [transpose_apply,mul_comm] using a

inductive Updates : Packet V K → List V → Prop
  | start (a : V) : Updates (Packet.start K a) []
  | add {B : Packet V K} {hs} (u : Updates B hs) (r : V → K) : Updates (B.add r) hs
  | choose {B : Packet V K} {hs} (u : Updates B hs) (i : V) : Updates (B.choose i) hs
  | absorb {B : Packet V K} {hs} (u : Updates B hs) (W : Matrix V V K) :
      Updates (B.absorb W) (B.hub::hs)

theorem Updates.rows {B : Packet V K} {hs : List V} (h : Updates B hs) :
    Sparse hs.toFinset B.linear ∧ hs.toFinset.card ≤ hs.length := by
  refine ⟨?_,List.toFinset_card_le _⟩
  induction h with
  | start => exact Sparse.blank
  | add _ _ ih | choose _ _ ih => exact ih
  | @absorb B hs u W ih =>
    rw [List.toFinset_cons]
    exact ih.fork (W B.hub) B.hub

end
end FastLDMI.Polar.Frontier
