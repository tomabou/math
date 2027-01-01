import FastLDMI.Ridge.Pack
import FastLDMI.Ridge.Normal
import FastLDMI.Ridge.Window

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def fee (M a m β R p z : ℕ) := 23000*β*R*allowance M a m z R p

theorem budget (F : Frame T K v w C M a m β R) (p z : ℕ) :
    100*(z+1)*(v.len+1)+1+(2+1+(2+1+Spool.charge M a m β R p z)) ≤ fee M a m β R p z := by
  have s := F.shape.side
  have t : 0 < R := by have := F.bits;omega
  have x : 1 ≤ M^2 := one_le_pow₀ s
  have e : 100*(z+1)*(v.len+1)+7 ≤ 1000*allowance M a m z R p := by
    unfold allowance
    have b := Nat.mul_le_mul_left (z+1) F.base
    have c := Nat.mul_le_mul_left z x
    linarith only [b,c,x,Nat.zero_le (M^2*R*min a m),Nat.zero_le (M^2*M*p),Nat.zero_le (M^2*z)]
  have e' := e.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos F.fuel.pos t))
  unfold Spool.charge fee
  linarith only [e']

def execute (T : MM.Seed) (v : Axis V) (w : Axis W) (C : Finset V) (M a m : ℕ)
    (b : Bool) (r : List (Event V K)) (q : V → ℤ) (A : Matrix V W K) := do
  let t ← pack v b r q
  let l ← fst t
  let y ← snd t
  Spool.run T v w C M a m y A l

theorem execute_ok (F : Frame T K v w C M a m β R) (z : r.length ≤ R*M)
    (e : Stack C r q f) (d : ∀ i, f i ≤ R+p) (b : Bool) (A : Matrix V W K) :
    (execute T v w C M a m b r q A).Ensures (fun B => Bᵀ = Aᵀ * action b r)
      (fee M a m β R p r.length) := by
  obtain ⟨k,y⟩ := pack_ok v b r q
  have u := Spool.run_ok F ((pieces_length (b:=b)).le.trans z) (packed e b) d A
  rw [pieces_length,product_pieces e.ok] at u
  unfold execute
  refine Ensures.mono (Pulse.fixed k y ?_) (budget F p r.length)
  exact Pulse.fixed rfl (show (fst (pieces b r,prices b r q)).time ≤ 2 from le_rfl)
    (Pulse.fixed rfl (show (snd (pieces b r,prices b r q)).time ≤ 2 from le_rfl) u)

theorem on_window (F : Frame T K v w C M a m β R) (y : 4 ≤ R)
    (L : Unroll.Path P U s) (t : Short s) (u : Width s D c)
    (sl : l ≤ h) (sh : h ≤ k) (v₀ : J = window s i l h)
    (z : J.card ≤ R*M) (sub : ∀ a ∈ J, (s a).scope ⊆ C)
    (marked : ∀ a ∈ J, Mark s D a)
    (b : Bool) (A : Matrix V W K) :
    (execute T v w C M a m b (tape s J) (L.x h).q A).Ensures
      (fun B => Bᵀ = Aᵀ * action b (tape s J))
      (fee M a m β R (5 * ∑ a ∈ J, c a) J.card) := by
  subst J
  have e := window_stack t sl sh (top L i h) sub
  rw [← tape_length (s:=s) (J:=window s i l h)]
  exact execute_ok F (by rwa [tape_length]) e
    (fun j => (u i _ l h sl sh marked).trans (Nat.add_le_add_right y _)) b A

end
end FastLDMI.Ridge
