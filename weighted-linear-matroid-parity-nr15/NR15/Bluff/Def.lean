import NR15.Ledge.Bound
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 700000

def peak (x : Cabinet F) (r : ℕ) (s : Ids) :=
  scan 0 (fun j t => max t (boundary x r (s.2 j))) s.1

def base (x : Cabinet F) (r b d : ℕ) :=
  scan (depth x r)
    (fun j t => if b < boundary x r j then min t (boundary x r j) else t) d

end NR15.Bluff
