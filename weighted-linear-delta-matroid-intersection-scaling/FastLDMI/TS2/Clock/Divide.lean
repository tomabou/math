import FastLDMI.TS2.Clock.Check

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
theorem divide_ok (h : Runs go op view n D E) (b : Budget δ K a D E)
    (t : Trace op view L x z c) (l : 1 < L.length)
    (i : L.length ≤ 2^(n+1)) (m : mass L ≤ D) :
    let u := divideQ δ go (halves L) (replies (view x) (raw L)) x
    changes view x z (mass L) u.val ∧ 10+u.time ≤ bill (n+1) E (mass L)+c := by
  exact check h b t m (halves_ok l i)

def router (op : Machine T S a K) (L : Queue T a K) (Y : Msg a K) (x : S)
    (n : ℕ) (u : Unit → Pulse (Result S a K)) :=
    Pulse.inspect L (fun _ => Pulse.join x []) fun j Q =>
      Pulse.inspect Q (fun _ => do let y ← Pulse.fst j;op y Y x) fun _ _ => do
        let _ ← ref n
        u ()

def walk (δ : MM.Bank) (op : Machine T S a K) : ℕ → Solver T S a K
  | 0 => fun L Y x =>
    Pulse.inspect L (fun _ => Pulse.join x []) fun j _ => do
      let y ← Pulse.fst j
      op y Y x
  | n+1 => fun L Y x =>
    router op L Y x n (fun _ => divideQ δ (walk δ op n) (halves L) Y x)


end Clock

end
end FastLDMI.TS2
