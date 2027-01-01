import FastLDMI.Global.Pack
import FastLDMI.Global.Pressure
import FastLDMI.Global.Legal.Access
import FastLDMI.Tier.Maximum.Profile
import FastLDMI.Distance.Clip

/-! # The stored state and the interpretation of the numerical interface -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

/-- Fixed choices for a single dimension, shared by all digits. -/
structure Driver (T I K W : Type) where
  data : Data T I
  cfg : Panel.Solver T I K
  pricer : Tail.Pricer T I K
  high : Rack T I K
  motion : Motion T I K W
  n : ℕ
  scale : ℕ
  base : ℕ
  power : ℕ
  rootFactor : ℕ

def Driver.cut (p : Driver T I K W) :=
  Margin.threshold p.base p.rootFactor p.scale

/-- Bounds and prices used only by the analysis. -/
structure Vouchers where
  cap : ℕ
  energy : ℕ
  exchange : ℕ
  localFee : ℕ

/-- The widths and the approximate component sizes may use the same
scratch array. A tag records whether the array has been filled. -/
structure Runtime (T I K W : Type) where
  seed : Mat (Axes T I) K
  digits : I → ℤ
  grid : SiteGrid T I W
  mem : Memory T I K
  phase : Option Zone
  extra : Option (Extra T I K)
  scratch : Option (W → ℕ)

/-- The label is proof-only. Dispatch, arithmetic and memory operations
act on the first field. -/
structure Labeled (T I K W : Type) where
  raw : Runtime T I K W
  label : Face T I K

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}

structure Stored (B : Numeric.Tree T W) (s : Labeled T I K W) : Prop where
  mounted : Mounted s.raw.seed s.raw.digits s.label s.raw.mem
  signs : s.label.chart.Signed (Tier.weight s.raw.digits s.label.marks) s.label.origin
  ground : Ground B s.raw.grid s.label s.raw.mem.snap.tree

def views (T I K W : Type) [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] :
    Views T W I K (Labeled T I K W) :=
  ⟨Labeled.label,fun s => s.raw.scratch.getD 0,fun s => s.raw.scratch.getD 0,Stored⟩

structure Clear (M : ℕ) (s : Labeled T I K W) : Prop where
  vacant : s.raw.phase = none
  clean : Clean s.raw.mem.snap
  normal : Tier.Normal (limitRows M s.label.chart.live I) .empty All s.raw.mem.snap.tree

def Strict (y : Face T I K) := ∀ e, y.chart.tight ∅ e → e = ∅

def Fresh (y : Face T I K) := ∀ i, (y.marks i).seen = none

structure Upper (p : Driver T I K W) (s : Labeled T I K W) : Prop where
  exposed : s.raw.mem = display s.label (Panel.ordinary s.label s.raw.mem.snap.tree)
  table : ∃ G w, s.raw.extra = some ((G,s.label.chart.mat),w) ∧
    FullTable s.label s.raw.mem.snap.tree G ∧ p.high.ready s.label s.raw.mem.snap.tree w
  normal : Tier.Normal (allRows T I) .empty All s.raw.mem.snap.tree
  marked : Fresh s.label ∨ Strict s.label

structure Lowered (p : Driver T I K W) (v : Vouchers) (z : Zone) (s : Labeled T I K W) :
    Prop where
  active : Lower.Active p.cfg p.n v.exchange p.base p.rootFactor z s.raw.mem.snap
  small : s.label.chart.live.card ≤ 128*p.data.M
  normal : Tier.Normal p.data.M s.raw.mem.snap.bank All s.raw.mem.snap.tree

structure Active (p : Driver T I K W) (v : Vouchers) (z : Zone) (s : Labeled T I K W) :
    Prop where
  phase : s.raw.phase = some z
  high : z.high = true → Upper p s
  low : z.high = false → Lowered p v z s

def reserve (p : Driver T I K W) (v : Vouchers) (z : Zone) (s : Labeled T I K W) :=
  if z.high then charge p.data.M v.cap v.energy s.raw.mem.snap.tree +
    p.high.accrued s.raw.extra
  else Lower.credit p.cfg p.n v.exchange v.localFee z s.raw.mem

def height (M : ℕ) (s : Labeled T I K W) :=
  pressure M s.label.chart.live s.raw.mem.snap.tree

theorem Stored.actual (a : Stored B s) :
    Actual s.raw.seed s.raw.digits s.label s.raw.mem.snap := a.mounted.2

theorem Stored.live (a : Stored B s) : s.raw.mem.active = s.label.chart.live :=
  congrArg Memory.active a.mounted.1

theorem Stored.digits (a : Stored B s) (b : Numeric.Valid A α B s.label) :
    s.raw.digits = α := unique_digits a.signs b.signs

theorem Stored.valid (a : Stored B s) (b : Numeric.Valid A α B s.label) :
    Numeric.Valid s.raw.seed s.raw.digits B s.label :=
  a.actual.exact.change (a.digits b ▸ b)

theorem Stored.align [DecidableEq W] (a : Stored B s) (b : Numeric.Valid A α B s.label)
    {order : List W} (h : ∀ i, i ∈ order) :
    Stored (B.normalize s.label.chart.live order) s := by
  have w := (Restriction.normalize b.shape b.odd h).doubled
  exact ⟨a.mounted,a.signs,w.grid a.ground.grid,w.placed a.ground.located⟩

theorem Clear.plain (q : Clear M s) (a : Stored B s) (b : Numeric.Valid A α B s.label) :
    Plain M B s.raw.grid s.label s.raw.mem.snap.tree :=
  ⟨a.ground,a.actual.finish q.clean (a.valid b),q.normal⟩

theorem Upper.clean (q : Upper p s) : Clean s.raw.mem.snap := by
  rw [congrArg Memory.snap q.exposed]
  exact fun _ _ => rfl

theorem Upper.base (q : Upper p s) (a : Stored B s) (b : Numeric.Valid A α B s.label) :
    Base B s.raw.grid s.label s.raw.mem.snap.tree :=
  ⟨a.actual.finish q.clean (a.valid b),q.normal,a.ground.grid,a.ground.located⟩

theorem Active.trial (c : Active p v z s) (h : z.high = false) (a : Stored B s)
    (b : z.marked = true → Lower.Prepared z s.raw.mem.snap) :
    Low p.data.M B s.raw.grid s.label z s.raw.mem.snap := by
  have l := c.low h
  exact ⟨a.ground,h,l.small,l.normal,fun j e => b (by simp [Zone.marked,e]) j e,l.active.clean⟩

abbrev Machine (t m : ℕ) (I K : Type) := Driver (Fin t) I K (Fin m)
abbrev State (t m : ℕ) (I K : Type) := Labeled (Fin t) I K (Fin m)
abbrev Frame (t m : ℕ) (I K : Type) := Node t m (State t m I K)

variable {t m : ℕ}

def cache (p : Machine t m I K) (v : Vouchers) : Dynamic.Cache t m (State t m I K) where
  clear x := Clear p.data.M x.raw
  active z x := Active p v z x.raw
  prepared z x := Lower.Prepared z x.raw.raw.mem.snap
  picked x P := picked p.data.M x.tree x.raw.raw.grid x.raw.label.chart.live P
  reserve z x := reserve p v z x.raw
  height x := height p.data.M x.raw

end
end FastLDMI.Global
