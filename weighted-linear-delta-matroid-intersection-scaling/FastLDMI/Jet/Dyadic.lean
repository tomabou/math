import FastLDMI.Jet.Count
import FastLDMI.Pulse.Scalar

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


open Pulse

/-- Allocate a power of two. The counter in this simple implementation
takes at most the length of the list, and is admissible for setup. -/
def bucket : ℕ → Pulse ℕ
  | 0 => ref 1
  | n+1 => do
    let _ ← minus (n+1) 1
    let k ← bucket n
    let l ← plus k k
    let b ← le l (n+1)
    test b (fun _ => ref l) (fun _ => ref k)

def size (m : ℕ) := (bucket m).val

theorem size_step (m : ℕ) :
    size (m+1) = if size m + size m ≤ m+1 then size m + size m else size m := by
  simp [size,bucket,plus,le,test_val]

@[simp] theorem size_zero : size 0 = 1 := by simp [size,bucket]

theorem size_ok (m : ℕ) :
    0 < size m ∧ size m ≤ max 1 m ∧ m < 2*size m ∧ ∃ d : ℕ, size m = 2^d := by
  induction m with
  | zero => simp;exact ⟨0,rfl⟩
  | succ m ih =>
    rw [size_step]
    obtain ⟨b,d,y,r,hr⟩ := ih
    split
    · refine ⟨by omega,by omega,by omega,r+1,?_⟩
      rw [pow_succ,hr];omega
    · exact ⟨b,by omega,by omega,r,hr⟩

theorem bucket_le (m : ℕ) : (bucket m).time ≤ 1+20*m := by
  induction m with
  | zero => simp [bucket]
  | succ m ih =>
    rw [bucket]
    simp only [bind_time,minus,plus,le,test_time,ref_time,ite_self]
    omega


end
end FastLDMI.Jet
