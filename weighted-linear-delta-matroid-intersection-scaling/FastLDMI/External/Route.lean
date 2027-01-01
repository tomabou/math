import FastLDMI.External.Short

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def size (v : Axis V) (C : Finset V) := countOn v C (fun _ => ref true)

theorem size_val (v : Axis V) (C : Finset V) : (size v C).val = C.card := by
  simp [size,countOn_val]

theorem size_le (v : Axis V) (C : Finset V) : (size v C).time ≤ 3+v.len*21 :=
  countOn_le _ _ (n:=1) fun _ => le_rfl

def fourth (k : ℕ) := invoke (MM.Bank.repeated k 4)

theorem fourth_val (k : ℕ) : (fourth k).val = k^4 := by rw [fourth,MM.Bank.repeated_eq];rfl

theorem fourth_le (k : ℕ) : (fourth k).time ≤ 28 := le_rfl

def route (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (c : ℕ)
    (m : V → V) (x : Store V K) (z : Answer V K) (E : Matrix W V K) := do
  let a ← size v C
  let k ← size v D
  let t ← fourth k
  let b ← le t a
  test b (fun _ => short G v w C D a k c m x z.out z.rotation E)
    (fun _ => dense G v w C a z.rotation E)

theorem dispatch {Y : Type} {J : Y → Prop} {r s : Unit → Pulse Y} {i j n : ℕ}
    (f : i ≤ j → (r ()).Ensures J n) (g : j ≤ i → (s ()).Ensures J n) :
    (test (le i j).val r s).Ensures J (2+n) := by
  simp only [Ensures,test_val,test_time,Pulse.le,decide_eq_true_eq,Nat.add_le_add_iff_left]
  split_ifs with h
  · exact f h
  · exact g (le_of_not_ge h)

theorem route_ok (u : Rate v w G K C D n β) (p : Given t c P Q C D h x L)
    (y : Correct t (c*D.card) P Q C D h x.q L (x.nodes h) z) (E : Matrix W V K) :
    (route G v w C D c P.mate x z E).Ensures (Acts C E z.rotation)
      (253000*unit c β n C D) := by
  obtain ⟨M,f,b⟩ := y
  unfold route
  apply Ensures.mono (n:=3+v.len*21+1+(3+v.len*21+1+(28+1+(3+1+
    (2+252000*unit c β n C D)))))
  · apply Pulse.fixed (size_val v C) (size_le ..)
    apply Pulse.fixed (size_val v D) (size_le ..)
    apply Pulse.fixed (fourth_val D.card) (fourth_le _)
    apply after_time (show (le (D.card^4) C.card).time ≤ 3 from le_rfl)
    apply dispatch
    · exact fun d => short_ok u d p f b E
    · exact fun d => (dense_ok u d c z.rotation E).mono (Nat.mul_le_mul_right _ (by decide))
  have := u.pos c
  have := u.wide c
  have := u.size.ground
  omega


end
end FastLDMI.External
