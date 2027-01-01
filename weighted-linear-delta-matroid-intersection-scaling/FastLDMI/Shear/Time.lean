import FastLDMI.Shear.Correct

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

theorem skip_time (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : Legal C o)
    (q : s.length ≤ C.card) (e : Shade.guard D s k o.scope = true)
    (t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) :
    (pass v w C D s k t b (o::r) A).time ≤
      110*extent v C + (pass v w C D s k t b r A).time := by
  have y := buried_le v C D s k o.scope q
  unfold pass
  rw [run]
  simp only [bind_time,ref_val,ref_time,test_time,buried_val v d g.scope,e,if_true]
  unfold extent at *
  omega

theorem initial_le (v : Axis V) (w : Axis W) (D : Finset V) (g : Legal C o)
    (e : φ o.scope = false) (t : ℕ) (b : Bool) (A : Matrix V W K) :
    (initial v w C D b t o A).time ≤
      70*extent v C + 20*w.len*massKeep D φ t o := by
  have y := sparse_limit v w g b A
  have : C.card ≤ C.card^2 := Nat.le_self_pow (by decide) _
  simp only [initial,test_time,ref_time,massKeep,e,Bool.false_or,extent]
  split <;> omega

theorem active_time (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : Legal C o)
    (q : s.length ≤ C.card) (e : Shade.guard D s k o.scope = false)
    (t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) :
    (pass v w C D s k t b (o::r) A).time ≤
      700*extent v C + 20*w.len*massKeep D (Shade.guard D s k) t o +
        (pass v w C D s k t b r (initial v w C D b t o A).val).time := by
  have y := buried_le v C D s k o.scope q
  have n := news_le v C D t o
  have a := delta_time v b o
  have p := initial_le v w D g e t b A
  have z := deliver_le v C o.hub (dir b o) (heavy D t o) A
    (pass v w C D s k t b r (initial v w C D b t o A).val).val
  simp only [initial,test_val,test_time,ref_val,ref_time] at p z
  unfold pass at *
  rw [run]
  simp only [initial,bind_time,bind_val,ref_val,ref_time,test_time,test_val,
    buried_val v d g.scope,e,Bool.false_eq_true,if_false,delta_val,news_val v d]
  unfold extent at *
  omega


end
end FastLDMI.Shear
