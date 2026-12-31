import Rank2.UniformForest.Drawing

/-! The complete preparation pass with executable and metered strip
display, pair recovery, activation, joining, orientation and pivots. -/
set_option maxRecDepth 4096
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}

def factor (c : ℕ) := max (c+32) 2049
def overhead (m b w : ℕ) := 328*m + w + 3*b + 1162

@[macro_inline] def shape (a : Activation.Machine G c) (t : Activation.Desk T c b)
    (q : Display T.depot c w) (z : Activation.Inlet f r c b)
    (hd : Describes D Y) (hx : x.Model s) (law : Law J) (hu : Holds J u)
    (hc : 256 ≤ c) :
    FF' (Rebuild.shape G J T s f r)
      (Packet.shape (law:=law) (s:=s) (f:=f)) (factor c) (overhead m b w) := by
  have hc' : c ≤ factor c := (Nat.le_add_right _ 32).trans (le_max_left ..)
  rw [Rebuild.shape,dite_eq_left law.proper]
  apply FF'.pad
  apply ((service q hu.requests hc).mono hc' le_rfl).bind
    (b':=1+(98*m+3*b+680)+2+(50*m+285)+1)
  · intro v
    apply ((Activation.wakeRun a t z hd hx).retain.mono hc' le_rfl).bind
      (b':=50*m+285)
    exact fun l => processPosted t hd law hu v l
  · unfold overhead
    omega

end Exterior
end Rank2.UniformForest
