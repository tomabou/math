import FastLDMI.Blocking.Centre
import FastLDMI.Blocking.Flush
import FastLDMI.Blocking.CompareProof

/-!
Group counters, pending outer-product tables, live cursors and labels.
The completed groups have lengths 1 through `groups`. The counter
`twice` is used only in the proof to express the number of extensions.
-/

namespace FastLDMI.Blocking.Root
open MM

structure Machine (K : Type) {n : ℕ} (s : Shape n) where
  groups : ℕ
  pending : ℕ
  deck : Deck K (2*pending) s
  central : Buffer K n n (2*pending)
  labels : s.Labels
  top : Colours n

namespace Machine
variable {K : Type} [Field K] {n : ℕ} {s : Shape n}

def board (u : Machine K s) : Board K s := (u.deck.web,Buffer.value u.central)
def twice (u : Machine K s) := u.groups*(u.groups+1) + 2*u.pending

structure Safe (u : Machine K s) : Prop where
  group : u.pending ≤ u.groups
  deck : u.deck.Valid
  skew : Skew (Buffer.value u.central)
  lower : u.deck.Sound u.labels
  upper : u.deck.reach.Sound u.top
  bound : 2*s.mass K u.deck.web + u.twice*s.height ≤ 2*s.size

def Enough (g : Seed) (K : Type) [Field K] (s : Shape n) (M : ℕ) : Prop :=
  ∀ k : ℕ, k^2*s.height ≤ 8*s.size →
    Deck.bill g K k s + Buffer.fee g K n n k + 32 ≤ M

noncomputable def potential (u : Machine K s) (P : ℕ) :=
  P * u.deck.reserve + P * s.size *
    (2*s.lights u.labels + 2*colours (List.finRange n) u.top + 16*s.mass K u.deck.web)

theorem potential_le (u : Machine K s) (v : u.Safe) (P : ℕ) :
    u.potential P ≤ 21*P*s.size^2 := by
  have a := v.deck.reserve_le
  have b := s.lights_le u.labels
  have c := colours_le (List.finRange n) u.top
  rw [List.length_finRange] at c
  have d := Shape.mass_le (K := K) u.deck.web
  have g : 2*s.lights u.labels + 2*colours (List.finRange n) u.top +
      16*s.mass K u.deck.web ≤ 20*s.size := by omega
  apply (Nat.add_le_add (Nat.mul_le_mul_left P a) (Nat.mul_le_mul_left (P*s.size) g)).trans
  exact le_of_eq (by ring)

variable [DecidableEq K]

/-- Finish the current extension. Flushing occurs exactly when the
current group reaches its target length. -/
def close (g : Seed) (u : Machine K s) (c : s.Labels)
    (d : Deck K (2*u.pending+2) s) (q : Buffer K n n (2*u.pending+2)) :
    Result (Machine K s) :=
  if u.pending = u.groups then
    let x := d.flush g
    let y := Buffer.flush g q
    ⟨⟨u.groups+1,0,x.value,y.value,c,u.top⟩,2+1+1+x.cost+1+y.cost+1+1+6⟩
  else
    ⟨⟨u.groups,u.pending+1,d,q,c,u.top⟩,2+1+1+1+6⟩

def commit (g : Seed) (u : Machine K s) (c : s.Labels) (i : Duo n) (a : s.Path) :
    Result (Machine K s) :=
  let x := u.deck.advance i a
  let y := Buffer.insert.run (u.central,i,i)
  let z := close g u c x.value y.value
  ⟨z.value,3+2+x.cost+1+4+y.cost+1+5+z.cost⟩

end Machine
end FastLDMI.Blocking.Root
