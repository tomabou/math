import FastLDMI.Shear.Time

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

theorem pass_time (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : ListOK C r)
    (q : s.length ≤ C.card) (k t : ℕ) (b : Bool) (A : Matrix V W K) :
    (pass v w C D s k t b r A).time ≤
      700*extent v C*(r.length+1) + 20*w.len*light D (Shade.guard D s k) t r := by
  induction r generalizing A with
  | nil =>
    rw [pass,run]
    apply le_trans (first_le ..)
    simp [light];omega
  | cons o r ih =>
    have v₀ := g _ (.head _)
    have h := ih (fun _ a => g _ (.tail _ a))
    have e : light D (Shade.guard D s k) t (o::r) = massKeep D (Shade.guard D s k) t o +
        light D (Shade.guard D s k) t r := rfl
    rw [List.length_cons,e,Nat.mul_succ (700*extent v C) (r.length+1),Nat.mul_add (20*w.len)]
    cases y : Shade.guard D s k o.scope with
    | true =>
      apply le_trans (skip_time v w d v₀ q y t b r A)
      have := h A;omega
    | false =>
      apply le_trans (active_time v w d v₀ q y t b r A)
      have := h (initial v w C D b t o A).val
      omega

theorem max_extent (v : Axis V) (a : v.len ≤ n) (r : C.card ≤ v.len)
    (t : C.card^2 ≤ 4*n) (b : C.Nonempty) :
    extent v C ≤ 6*n := by have := card_pos.mpr b; unfold extent;omega

theorem charge {a k n c e m q t : ℕ} (ak : 0 < k) (aa : 0 < a)
    (d : e ≤ 6*n) (w : m ≤ 3*n) (z : q ≤ a) (p : t ≤ (40+19*c)*a*k) :
    700*e*(q+1) + 20*m*t ≤ 15000*(c+1)*n*a*k := by
  apply le_trans (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 700 d) (show q+1 ≤ 2*a by omega))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 20 w) p))
  nlinarith [Nat.le_mul_of_pos_right (n*a) ak,Nat.zero_le (c*n*a*k)]


end
end FastLDMI.Shear
