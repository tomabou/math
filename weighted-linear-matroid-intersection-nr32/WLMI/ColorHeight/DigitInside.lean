import WLMI.ColorHeight.DigitClock

/-! # Reduction to the actual warm and sparse one-digit engines

Each earlier digit returns its input packet unchanged. It follows that a
single clock and safety statement for each original packet, uniformly in
the rounded and warm-start prices, suffices for all digits and the price
readout. This applies even on an unsuccessful tape.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV
open Twin (tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l b a t i j d fee err : ℕ} {O : Origin K l r}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def span (n t j : ℕ) := (j+1)*(t+(50+n*30)+4000*(n+1)*(Ordering.levels n+1)+200)

section
variable (E : Copanel.Engine K n r l fee err)
    (eE : Twin.Records.WLMI.Copanel.Engine C.link E E)

theorem warm_packet (j : ℕ) (x : Copanel.Seed K n r) (u : (Copanel.digits E j).Space) :
    (out (Copanel.digits E j) x u).1.1 = x.1 := by
  induction j with
  | zero =>
    change (out ((Copanel.oneDigit E).input Copanel.initialCode) x u).1.1 = _
    erw [Flow.input]
    rfl
  | succ j ih =>
    change (out ((Copanel.digits E j).link ((Copanel.oneDigit E).input (Copanel.furtherCode E.pos))) x u).1.1 = _
    erw [Flow.link,Flow.input]
    exact ih _

theorem warm_clock_one (x : Copanel.Query K n r)
    (h : ∀ y z, Clocked C k t (warm C n r) E.jet (x.1,y,z)) :
    Clocked C k (t+40+3+2) (query C n r) (Copanel.oneDigit E) x :=
  (Clocked.input Copanel.queryCode x (Twin.Proofs.WLMI.Copanel.queryCode C.link)
    (C.free rfl) (h _ _)).carry

include eE in
theorem warm_clock (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (j : ℕ) (x : Copanel.Seed K n r)
    (h : ∀ y z, Clocked C k t (warm C n r) E.jet (x.1,y,z)) :
    Clocked C k (span n t j) (opening C n r) (Copanel.digits E j) x := by
  induction j with
  | zero =>
    apply (Clocked.input Copanel.initialCode x (Twin.Proofs.WLMI.Copanel.initialCode C.link)
      (C.free rfl) (warm_clock_one E _ h)).more
    unfold span; rw [Nat.one_mul]; omega
  | succ j ih =>
    have left := (warm_digits L P D E eE j).paired
    have right (u : (Copanel.digits E j).Space) :
        Clocked C k (t+40+3+2+4000*(n+1)*(Ordering.levels n+1)+3)
          (answer C n r) ((Copanel.oneDigit E).input (Copanel.furtherCode E.pos))
          (out (Copanel.digits E j) x u) := by
      apply Clocked.input (Copanel.furtherCode E.pos) _
        (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos) (C.free (further E.pos))
      apply warm_clock_one
      dsimp only
      erw [warm_packet E j x u]
      exact h
    apply (Clocked.link L left ih right).more
    unfold span; rw [Nat.succ_mul (j+1)]; omega

end

section
variable (E : Far.Refiner K n r l fee err)
    (eE : Twin.Records.WLMI.Far.Refiner C.link E E)

theorem far_packet (j : ℕ) (x : Far.Start K n r l) (u : (Far.digits E j).Space) :
    (out (Far.digits E j) x u).1 = x.1 ∧ (out (Far.digits E j) x u).2.1.1 = x.2.1 := by
  induction j with
  | zero =>
    change (out ((Far.one E).input (Far.keep Copanel.initialCode)) x u).1 = x.1 ∧
      (out ((Far.one E).input (Far.keep Copanel.initialCode)) x u).2.1.1 = x.2.1
    erw [Flow.input]
    unfold Far.one
    erw [Flow.post,Flow.carry]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    change (out ((Far.digits E j).link ((Far.one E).input (Far.keep (Copanel.furtherCode E.pos)))) x u).1 = x.1 ∧
      (out ((Far.digits E j).link ((Far.one E).input (Far.keep (Copanel.furtherCode E.pos)))) x u).2.1.1 = x.2.1
    erw [Flow.link,Flow.input]
    unfold Far.one
    erw [Flow.post,Flow.carry]
    exact ih _

theorem far_clock_one (x : Far.Ask K n r l)
    (h : ∀ y z, Clocked C k t (far_request C n r l) E.jet (x.1,x.2.1,y,z)) :
    Clocked C k (t+(40+5)+3+2+40) (far_query C n r l) (Far.one E) x := by
  apply Clocked.post Far.distribute rfl
  apply Clocked.carry
  exact Clocked.input (Far.keep Copanel.queryCode) x
    (Twin.Proofs.WLMI.Far.keep C.link (query C n r) (warm C n r) _ _
      (Twin.Proofs.WLMI.Copanel.queryCode C.link))
    (C.free rfl) (h _ _)

include eE in
theorem far_clock (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (j : ℕ) (x : Far.Start K n r l)
    (h : ∀ y z, Clocked C k t (far_request C n r l) E.jet (x.1,x.2.1,y,z)) :
    Clocked C k (span n t j) (far_opening C n r l) (Far.digits E j) x := by
  induction j with
  | zero =>
    apply (Clocked.input (Far.keep Copanel.initialCode) x
      (Twin.Proofs.WLMI.Far.keep C.link (opening C n r) (query C n r) _ _
        (Twin.Proofs.WLMI.Copanel.initialCode C.link))
      (C.free rfl) (far_clock_one E _ h)).more
    unfold span; rw [Nat.one_mul]; omega
  | succ j ih =>
    have left := (far_digits L P D E eE j).paired
    have right (u : (Far.digits E j).Space) :
        Clocked C k (t+(40+5)+3+2+40+(4000*(n+1)*(Ordering.levels n+1)+5)+3)
          (far_answer C n r l) ((Far.one E).input (Far.keep (Copanel.furtherCode E.pos)))
          (out (Far.digits E j) x u) := by
      apply Clocked.input (Far.keep (Copanel.furtherCode E.pos)) _
        (Twin.Proofs.WLMI.Far.keep C.link (answer C n r) (query C n r) _ _
          (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos))
        (C.free (keep _ (further E.pos)))
      apply far_clock_one
      dsimp only
      erw [(far_packet E j x u).1,(far_packet E j x u).2]
      exact h
    apply (Clocked.link L left ih right).more
    unfold span; rw [Nat.succ_mul (j+1)]; omega

end
end WLMI.ThreadBits.Digits
