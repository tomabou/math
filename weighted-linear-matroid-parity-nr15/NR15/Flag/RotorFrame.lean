import NR15.Flag.RotorPresent
import NR15.Flag.PipeCompact

/-! A numerical period contains the ordinary order, signed
correction metadata and a clipped circuit for residual outputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}


abbrev Frame (F : Type) := Act F × Lane.Stage F × Query F
def rate (x : Frame F) (i : ℕ) := Roster.rate x.2.1.1.1 (x.2.1.2.1 i)

structure Law (x : Frame F) (U V : Bundle.Packet) (e : Bool) (n w : ℕ) : Prop where
  pass : Flow U V e n x.1
  bill : Charge V e n x.1 w
  fresh : Set.InjOn (name V) (range (Bundle.count V))
  effort : Query.charge x.2.2 ≤ w
  old : ∀ i j, Script.marked x.1 i → located U e i j → rate x i = Bundle.price U j
  output : ∃ d : ℤ, ∀ i j, Script.marked x.1 i → located V e i j →
    rate x i = Bundle.price V j + d
  sorted : ∀ m (f : ℕ → ℕ), (∀ i < m, Script.marked x.1 (f i)) →
    (∀ i j, i < j → j < m → Script.ahead x.1 (f i) (f j) ∨ f i = f j) →
    Lane.ordered x.2.1.1 m (x.2.1.2.1 ∘ f)

abbrev Reel (F : Type) := ℕ × Mem (Frame F)
def actions (x : Reel F) : Track F := (x.1,Prod.fst ∘ x.2)
abbrev Params := Ids × ℕ × ℕ
def book (x : Reel F) (z : Params) : Journal.Book F :=
  (((x.1,Script.flags (actions x)),Script.names (actions x)),z,tab (x.2 0).2.1 x.1 (fun t => (x.2 t).2.1))

def trial (x : Reel F) (z : Params) : Trial F :=
  (actions x,z.1,fun _ _ => 0)

variable {x : Reel F} {z : Params}

theorem live : Journal.live (book x z) i t ↔ t < x.1 ∧ Script.marked (x.2 t).1 i :=
  Script.alive (X:=trial x z)

theorem listed (p : t < x.1) :
    Journal.listAt (book x z) t = Script.list (x.2 t).1 :=
  Script.enumerated (X:=trial x z) p

theorem recorded (p : t < x.1) :
    Journal.record (book x z) t = (x.2 t).2.1 := tab_in (x.2 0).2.1 (fun t => (x.2 t).2.1) p

theorem grade (p : t < x.1) :
    Journal.wage (book x z) t i = rate (x.2 t) i := by
  rw [Journal.wage,Journal.key,recorded p]
  rfl

end NR15.Flag.Rotor

