import Rank2.Online.Address
import Rank2.Internal.DeltaList

/-! Explicit arrays for both live flags and the current skip list.
Each empty array is initialized by a tabulation and filled by
one primitive write per element, in any order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

abbrev Mask (m : ℕ) := Table (Line m) Flag

def bits (E : Finset (Line m)) : Line m → Bool := fun e => decide (e ∈ E)

def paint : List (Line m) → Code W (Mask m)
  | [] => .tab fun _ => .flag false
  | e::r => .write (paint r) (.addr e) (.flag true)

theorem paint_ok (g : Gauge K) (x : W K) (r : List (Line m)) :
    Cost g (paint r) x (bits r.toFinset) (6*m+3*r.length) 0 := by
  induction r with
  | nil =>
    have h := Cost.table (fun _ : Line m => Cost.flag g x false)
    have hu : bits (([] : List (Line m)).toFinset) = fun _ => false := by
      ext; simp [bits]
    rw [hu]
    exact h.weaken (by simp [Line];omega) le_rfl
  | cons e r ih =>
    have hu : bits (e::r).toFinset = Function.update (bits r.toFinset) e true := by
      funext j
      by_cases h : j = e
      · simp [h,bits]
      simp [bits,h]
    rw [hu,List.length_cons]
    exact (ih.set (Cost.addr g x e) (Cost.flag g x true)).weaken (by omega) le_rfl

def mask (E : Finset (Line m)) : Code W (Mask m) := paint (Online.ordered E)

theorem mask_ok (g : Gauge K) (x : W K) (E : Finset (Line m)) :
    Cost g (mask E) x (bits E) (12*m) 0 := by
  have hp := paint_ok g x (Online.ordered E)
  rw [Online.ordered_toFinset,Online.length_ordered] at hp
  have hh := E.card_le_univ
  simp [Line] at hh
  exact hp.weaken (by omega) le_rfl

theorem read_ok {p : Code W (Mask m)} (hp : Cost g p x (bits E) 0 0) (e : Line m) :
    Tests g (.atIdx p e) x (e ∈ E) 2 0 :=
  Tests.make (hp.get e) (by simp [bits])

end Rank2.Local.Delta
