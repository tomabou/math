import GMP.Queries.Channels.Produce
import GMP.Queries.Supply.Open

/-!
# What a threshold array establishes at an opening

There are no requirements here on entries of the history not
selected by the lookups in the generator.
-/

namespace GMP.Queries.Channels

open GMP.Cost GMP.Structures.Generation
open Anchor (Threshold Guide)
open Keys (Bit)

variable {Z R : Type} {p : One Z} {m : Shape Z} {s : Supply.Dimensions Z}
  {z : Z} {d b : ℕ} {g : ℕ → ℕ → ℕ} {v : Guide R d} {E : Bridge.Config}

def rate (b : ℕ) := 2*b+20

structure Previous (v : Guide R d) (g : ℕ → ℕ → ℕ) (h : ℕ) : Prop where
  size : v.C*v.K+1 ≤ 2^h
  token : v.C*v.L ≤ 2^h
  range : ∀ c < v.C, ∀ k < v.K, g c k < v.L
  prior : ∀ c i, v.cuts c i → c < v.C ∧ ∃ k < v.K, g c k = i

theorem allocated (a : Emits m p z v.C v.K b g)
    (w : Previous v g E.h) (size : (s z).1 = (z,E.h,v.scale)) (work : (s z).2 ≤ b) :
    Supply.Allocated s (produce m p) z E v ((v.C*v.K+1)*rate b) (v.C*v.K) := by
  obtain ⟨back,u,t⟩ := a.produce
  refine ⟨size,back,u.length.le,?_,?_,w.token,u.range w.range,u.fits,?_⟩
  · have h : b ≤ (v.C*v.K+1)*b := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold rate
    rw [Nat.mul_add] at t
    rw [Nat.mul_add,Nat.mul_left_comm _ 2]
    omega
  · rw [u.length]
    exact w.size
  · intro c i h
    obtain ⟨l,k,hk,rfl⟩ := w.prior _ _ h
    exact u.mem l hk

end GMP.Queries.Channels
