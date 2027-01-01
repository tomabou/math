import FastLDMI.Audit.Outside.Stream
import FastLDMI.Audit.Epoch.PhysicalReplay

/-!
# Pull semantics of the second, compressed-catalog replay

Here the saved item is an event record, as required by the epoch
decoder, rather than a list of marks. Each receive or send writes one
such record under the `logEvent` charge of its real instruction.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
open Finset LDMI Micro Arms.Dag Spool Control
open Lite.Hardware.Once.Pull
open MM (Result)
noncomputable section
variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K}
    {p : Driver I P Q R} {t : R} {g : P → R} {e : Spool.Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R}
    {W : ℕ} {xs : List P} {ys : List Q} {win : Bool}
    {r : LocalData I K} {M : I → I → K} {c : Lite.Hardware.Once.Pull.Stream P}

abbrev Events (I P Q R : Type) := List (StageEvent I P Q R) × Option R

def mark {A : Type} (f : A → A) (e : StageEvent I P Q R)
    (v : A × Events I P Q R) : A × Events I P Q R :=
  (f v.1,e::v.2.1,v.2.2)

def finishAt {A : Type} (f : A → A) (t : R) (v : A × Events I P Q R) :
    A × Events I P Q R := (f v.1,[],some t)

inductive One (r : LocalData I K) (M : I → I → K) (k : Controller w p) (c : Lite.Hardware.Once.Pull.Stream P) :
    c.State × R → Option (Q × (c.State × R)) →
    (c.Trace × Events I P Q R → c.Trace × Events I P Q R) → ℕ → Prop
  | wait {s t a f i} :
      poll r M k t = ⟨none,a⟩ → c.Step s none f i →
      One r M k c (s,t) none (finishAt f t) (i+(a+finalWait))
  | take {s t a x s' f i t' b o g m} :
      poll r M k t = ⟨none,a⟩ → c.Step s (some (x,s')) f i →
      EpochAudit.load r M k t x = ⟨t',b⟩ →
      One r M k c (s',t') o g m →
      One r M k c (s,t) o (mark f (.receive t x) ∘ g)
        (i+(a+b+inputThen)+m)
  | skip {s t e t' a o g m} :
      poll r M k t = ⟨some (e,t'),a⟩ → e.message = none →
      One r M k c (s,t') o g m →
      One r M k c (s,t) o (mark id (.send t e) ∘ g)
        (a+outputThen+pass1+m)
  | give {s t e t' y a} :
      poll r M k t = ⟨some (e,t'),a⟩ → e.message = some y →
      One r M k c (s,t) (some (y,(s,t'))) (mark id (.send t e)) (a+outputThen+returnArgs 1)

def channel (r : LocalData I K) (M : I → I → K) (k : Controller w p) (c : Lite.Hardware.Once.Pull.Stream P) :
    Lite.Hardware.Once.Pull.Stream Q := ⟨c.State × R,c.Trace × Events I P Q R,One r M k c⟩

theorem fixed (d : Lite.Hardware.Once.Pull.Fixed c) : Lite.Hardware.Once.Pull.Fixed (channel r M k c) := by
  unfold Lite.Hardware.Once.Pull.Fixed channel
  dsimp only
  intro s x y f g k m h j
  induction h generalizing y g m with
  | wait a b =>
    cases j with
    | wait p q =>
      rw [a] at p
      cases p
      obtain ⟨_,rfl,rfl⟩ := d b q
      exact ⟨rfl,rfl,rfl⟩
    | take p q => cases (d b q).1
    | skip p | give p => rw [a] at p;cases p
  | take a b v h ih =>
    cases j with
    | wait p q => cases (d b q).1
    | take p q e k =>
      rw [a] at p
      cases p
      obtain ⟨j,rfl,rfl⟩ := d b q
      cases j
      rw [v] at e
      cases e
      obtain ⟨rfl,rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl,rfl⟩
    | skip p | give p => rw [a] at p;cases p
  | skip a b h ih =>
    cases j with
    | wait p | take p => rw [a] at p;cases p
    | skip p q e =>
      rw [a] at p
      cases p
      obtain ⟨rfl,rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl,rfl⟩
    | give p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
  | give a b =>
    cases j with
    | wait p | take p => rw [a] at p;cases p
    | skip p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
    | give p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
      exact ⟨rfl,rfl,rfl⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
