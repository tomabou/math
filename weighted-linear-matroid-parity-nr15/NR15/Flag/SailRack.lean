import NR15.Flag.SailMap
import NR15.Flag.FoamPortPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

variable {M : Fold.Panel F} {z : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y : Fin N → Fin N → F} {b : ℕ}

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)


local notation "chart₀" => (((Ridge.index x),σ,τ,code) : Chart F)


/-- Probes are committed before processing a chain, using only earlier cards. -/
abbrev Agenda (F : Type) := Chart F × Fold.Panel F × Mem Card × Mem ℕ × ℕ
abbrev Survey (F : Type) := Agenda F × Table
def route (u : Agenda F) (j : ℕ) := ship u.2.1 u.1 u.2.2.1 j
def ticket (u : Agenda F) (j : ℕ) : Foam.Request F := (route u j,u.2.2.2)
def edge (u : Agenda F) (j : ℕ) := Fold.fringe (Fold.Panel.lists u.2.1 j)
def bleached (u : Agenda F) (j : ℕ) :=
  Foam.seats u.2.2.2.1 u.2.2.2.2 (edge u j)
def shelf (u : Agenda F) (t : Stamp) :=
  if t.2 then bleached u t.1 else Foam.projected (ticket u t.1)
def seats (v : Survey F) (i : ℕ) := shelf v.1 (v.2.2.2 i)
def base₀ : Ids := (0,fun _ => 0)
def listing (v : Survey F) : Ramp.Rack.ListAt :=
  tabBoth (base₀,base₀) 0 v.2.1 (seats v)

variable {v : Survey F} {u : Agenda F}

theorem offered (h : i < v.2.1) :
    Ramp.Rack.atIds (listing v) i = seats v i := by
  simp [listing,Ramp.Rack.atIds,tabBoth,tabFrom,h]

def printed (u : Agenda F) (q : Fold.Slot x) (d : Bool) :=
  shelf u (q.val,d)

theorem printed_at (u : Agenda F) (g : Beat p q q₀ d i) :
    Ramp.Rack.atIds (listing (u,plan work₀)) i = printed u q₀ d := by
  have y : i < (plan work₀).1 := by rw [last (p:=p)]; exact g.bound
  rw [offered (v:=(u,plan work₀)) y]
  simp only [seats,(locate g).2,printed]

def load (u : Agenda F) (j : ℕ) (b : ℕ) :=
  (edge u j).1 ≤ b ∧
  (Fold.core (Bottom.lists (ticket u j).1.1.1)).1 ≤ b ∧
  Foam.amount (ticket u j).1 ≤ b

def suited (v : Survey F) (b : ℕ) :=
  ∀ i < v.2.1, load v.1 (v.2.2.2 i).1 b

theorem suit (u : Agenda F) (h : ∀ r, under p q r → load u r.val b) :
    suited (u,plan work₀) b := by
  intro i y
  have m : i < finish p q := y.trans_eq (last (p:=p) (q:=q))
  obtain ⟨r,d,g⟩ := exists_beat m
  simp only [(locate g).2,h _ g.sub]

end NR15.Flag.Aux.Sail
