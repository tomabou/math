import Rank2.UniformDense.Empty
import Rank2.UniformDense.Batch

/-! Optional input staging for the abstract Buffers interface. The
native interface already has physical vectors. If a side is empty, all
matrices have the same contents and can use a shared array structure. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {h h' : K → ℕ}
variable {a : Buffers n p m K}

/-- Three index/load pairs and the returned scalar. -/
def copyBlock (h : K → ℕ) (a : Buffers n p m K) (k : Fin (m+1)) : Run (Grid K n p) :=
  fill fun i => fill fun j =>
    let x := a k i j
    .step x 7 (h x)

def materialize (h : K → ℕ) (a : Buffers n p m K) : Run (Input K n p m) :=
  tick 7 <| if n=0 ∨ p=0 then
    pass (zeroGrid h n p) fun v => fill fun _ => .step v 2
  else fill (copyBlock h a)

def copyW (n p m : ℕ) := 100*((m+1)*n*p) + 120*extent n p m

theorem copyBlock_ok (ha : Low g b a) (k : Fin (m+1)) :
    Post (copyBlock (height g) a k) (fillW n (fillW p 7)) b
      (fun v => block v=Matrix.of (a k)) := by
  have he (i : Fin n) (j : Fin p) :
      Post (.step (a k i j) 7 (height g (a k i j))) 7 b (fun x => x=a k i j) :=
    ⟨rfl,le_rfl,ha k i j⟩
  exact (fill_ok fun i => fill_ok (he i)).imp fun _ hx => Matrix.ext hx

theorem materialize_ok (ha : Low g b a) :
    Post (materialize (height g) a) (copyW n p m) (b+2)
      (fun x => buffers x=a) := by
  unfold materialize copyW
  split
  next h₀ =>
    apply Post.mono (w:=7+(fillW n (fillW p 2)+4+fillW (m+1) 2))
      (b:=max 2 0) _ _ (by omega)
    · apply Post.tick
      apply (zeroGrid_ok g n p).pass
      intro v _
      have hs : Post (.step v 2) 2 0 (fun _ => True) := ⟨trivial,le_rfl,le_rfl⟩
      apply (fill_ok fun _ : Fin (m+1) => hs).imp
      intro x _
      funext k i j
      have := i.isLt
      have := j.isLt
      omega
    rcases h₀ with rfl|rfl <;> simp only [fillW,extent,Nat.mul_zero,Nat.zero_mul] <;> omega
  next h₀ =>
    apply ((fill_ok (copyBlock_ok ha)).tick 7).imp (Q:=fun v => buffers v=a)
      (fun _ hv => funext hv) |>.mono _ (by omega)
    have h₁ : (m+1)*n ≤ (m+1)*n*p := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : m+1 ≤ (m+1)*n := Nat.le_mul_of_pos_right _ (by omega)
    unfold fillW extent
    ring_nf at h₁ h₂ ⊢
    omega

theorem materialize_same (a : Buffers n p m K) :
    Same (materialize h a) (materialize h' a) := by
  unfold materialize
  apply Same.tick
  split
  · apply Same.pass _ (fun _ => Same.refl _)
    exact fill_same fun _ => fill_same fun _ => ⟨rfl,rfl⟩
  exact fill_same fun _ => fill_same fun _ => fill_same fun _ => ⟨rfl,rfl⟩

end Rank2.UniformDense
