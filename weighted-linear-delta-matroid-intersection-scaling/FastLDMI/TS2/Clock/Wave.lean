import FastLDMI.TS2.Clock.Packed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

structure Budget (δ : MM.Bank) (K : Type) [Field K] (a D E : ℕ) : Prop where
  good : δ.Good
  room : a+1 ≤ E
  across : ∀ b r, b ≤ D → r ≤ D → TimeSplit.time δ K a b r ≤ E*(b+r+1)
  inside : ∀ b r, b ≤ D → r ≤ D → 0 < r → TimeSplit.panelCost δ K b a r ≤ E*(b+r+1)

def wave (δ : MM.Bank) (U : Edits a K) (Q : Msg a K) := do
  let e ← vector U
  let q ← vector Q
  let A ← left e
  let R ← middle e
  let B ← right q
  let Y ← invoke (TimeSplit.panel δ (Matrix.of R) B)
  let H ← invoke (TimeSplit.run δ A (Matrix.of Y))
  send H

theorem wave_val (u : δ.Good) (U : Edits a K) (Q : Msg a K)
    (z : 0 < Q.length) : (wave δ U Q).val = replies (delta U) Q := by
  simp only [wave,bind_val,vector_val,left_val,right_val,middle_val,invoke_val,
    TimeSplit.panel_eq u z,TimeSplit.run_eq u,send_val]
  exact reply_eq U Q

theorem wave_time (y : Budget δ K a D E) (b : U.length ≤ D)
    (p : Q.length ≤ D) (z : 0 < Q.length) :
    (wave δ U Q).time ≤ 100*E*(U.length+Q.length+1) := by
  have c := left_time U.get
  have d := middle_time U.get
  have f := right_time Q.get
  have g := send_time (cols U.get * Matrix.of (rows U.get * questions Q.get))
  simp only [wave,bind_time,bind_val,vector_time,vector_val,left_val,right_val,middle_val,
    invoke_time,invoke_val,TimeSplit.panel_eq y.good z,TimeSplit.run_eq y.good]
  have t := Nat.mul_le_mul_right U.length y.room
  have w := Nat.mul_le_mul_right Q.length y.room
  have u := y.across _ _ b p
  have i := y.inside _ _ b p z
  linarith only [y.room,Nat.zero_le a,c,d,f,g,t,w,u,i,Nat.zero_le (a*U.length),
    Nat.zero_le (a*Q.length),Nat.zero_le U.length,Nat.zero_le Q.length]

end Clock

end
end FastLDMI.TS2
