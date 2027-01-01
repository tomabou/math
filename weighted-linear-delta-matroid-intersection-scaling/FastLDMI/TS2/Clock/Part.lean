import FastLDMI.TS2.Clock.Break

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

variable {go : Solver T S a K}
def divide (δ : MM.Bank) (go : Solver T S a K) (L : Queue T a K) (Y : Msg a K) (x : S) := do
  let q ← halves L
  let A ← Pulse.fst q
  let B ← Pulse.snd q
  partition δ go A B Y x

theorem opened {P : Queue T a K × Queue T a K}
    (h : Runs go op view n D E) (b : Budget δ K a D E)
    (t : Trace op view L x z c) (m : mass L ≤ D) (p : DNS.Halves L n P) :
    let u := partition δ go P.1 P.2 (replies (view x) (raw L)) x
    10+(8+10*mass L+1+(2+1+(2+1+u.time))) ≤ bill (n+1) E (mass L)+c ∧
      changes view x z (mass L) u.val := by
  obtain ⟨rfl,a,w,i,j⟩ := p
  exact partition_ok h b t a w i j m


end Clock

end
end FastLDMI.TS2
