import FastLDMI.Arms.DNS.Halves
import FastLDMI.TS2.Clock.Locate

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

variable {T S : Type} {op : Machine T S a K} {view : S → Surface a K}
    {L M : Queue T a K} {x y z : S} {j : Job T a K}

def halves (L : Queue T a K) :=
  let z := DNS.bisect L L
  invoke (MM.Result.mk z.result z.time)

theorem halves_ok (t : 1 < L.length) (h : L.length ≤ 2^(n+1)) :
    (halves L).Ensures (DNS.Halves L n) (8+10*mass L) := by
  have w := DNS.bisect_time L L
  have b := size L
  simp only [halves,Pulse.Ensures,invoke_val,invoke_time]
  exact ⟨DNS.halves t h,by omega⟩

abbrev Solver (T S : Type) (a : ℕ) (K : Type) :=
  Queue T a K → Msg a K → S → Pulse (Result S a K)

def bill (n E m : ℕ) := (n+1)*1000*E*m

def Runs (go : Solver T S a K) (op : Machine T S a K) (view : S → Surface a K)
    (n D E : ℕ) := ∀ {L x y c}, Trace op view L x y c → 0 < L.length →
      L.length ≤ 2^n → mass L ≤ D → (go L (replies (view x) (raw L)) x).Ensures
        (changes view x y (mass L)) (bill n E (mass L)+c)

theorem payment (p : 1 ≤ E) (t : 1 ≤ a+b) (n c d : ℕ) :
    100+80*(a+b) + bill n E a + c + 150*E*(a+b+1) + bill n E b + d ≤
      bill (n+1) E (a+b) + (c+d) := by
  have h := Nat.mul_le_mul_right (a+b) p
  have j := Nat.mul_le_mul_left E t
  unfold bill
  linarith

end Clock

end
end FastLDMI.TS2
