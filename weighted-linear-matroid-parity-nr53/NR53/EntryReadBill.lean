import NR53.RecordWireStop
import NR53.RecordWirePay
import NR53.AlarmMap
import NR53.HeldStop

/-! Descriptions of the state at an event by constant velocities, a scalar clock, and an implicit rectangle. The definitions of the arrays below are specifications. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse.Journal.Stream
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Alarm
variable {B : Grid F} {r : Alarm.Record} {z : Cabinet F}

abbrev Stamp := (ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Motion × ℤ × Mem ℤ × ℕ

def pins (p : Stamp) := p.2.1.1
def group (p : Stamp) := p.2.1.2
def speed (p : Stamp) := p.2.2.1
def origin (p : Stamp) := p.2.2.2.1-(p.2.2.2.2.2:ℤ)
def price (p : Stamp) (i : ℕ) :=
  p.2.2.2.2.1 i + (p.2.2.2.2.2:ℤ)*(speed p i).2

def gate (p : Stamp) (B : Grid F) (j i : ℕ) :=
  if group p j = group p i then 0 else B (j+1) (i+1)

def chart (p : Stamp) (B : Grid F) : Data F :=
  (p.1,pins p,rectangle p.1.2 p.1.1 (gate p B),tab 0 p.1.1 (fun i => B 0 (i+1)))

def snapshot (p : Stamp) (B : Grid F) : Drive F :=
  ((chart p B,tab 0 p.1.1 (price p)),origin p,0,fun _ => 0)

def erase (y : Drive F) : Drive F := (y.1,y.2.1,0,fun _ => 0)

theorem ignore_limit (y : Drive F) (v : Motion) (d : Alarm.Record) :
    outcome (erase y) v d = outcome y v d := rfl

def before (z : Cabinet F) : Stamp :=
  (z.1.1.1.1.1,((nextData z.1.1.1.1 (contact z)).2.1,markAt (contact z)),
    tap (contact z) z.1.1.1.1.1.1,z.1.1.2.1,z.1.1.1.2,elapsed z)

theorem chart_eq (v : Between (armed z) B) :
    chart (before z) B = nextData z.1.1.1.1 (contact z) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext j i
    change rectangle z.1.1.1.1.1.2 z.1.1.1.1.1.1 (gate (before z) B) j i =
      rectangle z.1.1.1.1.1.2 z.1.1.1.1.1.1 (turned z.1.1.1.1 (contact z)) j i
    by_cases a : j < z.1.1.1.1.1.2
    · by_cases h : i < z.1.1.1.1.1.1
      · rw [rectangle_in _ a h,rectangle_in _ a h]
        simp only [gate,before,group,turned]
        by_cases g : markAt (contact z) j = markAt (contact z) i
        · simp [g]
        simp [g]
        exact v.2 j a i h g
      simp [rectangle,tab,h,a]
    simp [rectangle,tab,a]
  funext i
  simp only [chart,before,nextData,tab]
  split
  · exact v.1 _ ‹_›
  rfl

theorem snap_eq (v : Between (armed z) B) :
    snapshot (before z) B = erase (climb z).1.1 := by
  refine Prod.ext (Prod.ext (chart_eq v) ?_) rfl
  change tab 0 z.1.1.1.1.1.1 (price (before z)) = newPrice z.1.1 (contact z) (elapsed z)
  funext i
  unfold newPrice
  by_cases l : i < z.1.1.1.1.1.1
  · rw [tab_in _ _ l,tab_in _ _ l]
    simp only [price,before,speed,tap,tab_in _ _ l]
  rw [tab_out _ _ (le_of_not_gt l),tab_out _ _ (le_of_not_gt l)]

/-! A bounded reader of the unmasked physical rectangle, with local price arithmetic and checked scalar addresses. -/
section
variable {x : I → X} {p : X → Stamp} {i j : X → ℕ} {A : I → Grid F}
  {d : X → Alarm.Record} {e : X → Token} {cap : I → ℕ}

section

def Visible (x : I → X) (p : X → Stamp) (A : I → Grid F) (T : I → ℝ) :=
  Held.Cells x (fun k => (p (x k)).1.2+1) (fun k => (p (x k)).1.1+1) A T

theorem select {Y : Type} {q : I → Prop} [DecidablePred q] {a b : I → Y}
    (h : Budget T) (t : Paid F x (fun k => decide (q k)) T)
    (l : Paid F x a T) (r : Paid F x b T) :
    Paid F x (fun k => if q k then a k else b k) T := by
  exact (Paid.choose (b:=a) (d:=b) h t (l.pull Subtype.val) (r.pull Subtype.val)).congr
    (fun _ => by simp)

variable (u : Visible x p A T)
include u

end

/-! Clip a live frame to the physical dimensions. No padding or copying of the underlying board is necessary. -/
theorem frame {f : X → Held.Frame F} (l : Fixed F f)
    (q : ∀ k, Held.Stored (f (x k)) (cap k))
    (a : ∀ k, (p (x k)).1.2 < (f (x k)).1.1)
    (b : ∀ k, (p (x k)).1.1 < (f (x k)).1.2)
    (ord : ∀ k, (p (x k)).1.2 ≤ (p (x k)).1.1)
    (h : Budget T) (w : ∀ k, (cap k:ℝ) ≤ T k) :
    Visible x p (fun k => Held.view (f (x k))) T := by
  let J := Held.Address (fun k => (p (x k)).1.2+1) (fun k => (p (x k)).1.1+1)
  have g := Held.frame_cells (x:=x) l q h w
  have r (j : J) : j.2.1.val < (f (x j.1)).1.1 :=
    j.2.1.isLt.trans_le (a j.1)
  have c (j : J) : j.2.2.val < (f (x j.1)).1.2 :=
    j.2.2.isLt.trans_le (b j.1)
  have d (j : J) : j.2.1.val < (f (x j.1)).1.2 :=
    j.2.1.isLt.trans_le ((Nat.succ_le_succ (ord j.1)).trans (b j.1))
  exact ⟨h,(g.lookup.pull (fun j : J => ⟨j.1,⟨_,d j⟩,⟨_,c j⟩⟩)).congr
    (fun j => by simp [Held.now,Held.signed,Held.view,r j])⟩

/-! At most a constant number of physical cell lookups and scalar tests are needed per emitted equation. -/

end

/-! Recover the exact sparse correction test from the physical matrix at a stop, prior to any opening. -/
def inspect (p : Stamp) (B : Grid F) (r : Alarm.Record) :=
  outcome (snapshot p B) (speed p) r

theorem inspect_eq (v : Between (armed z) B)
    (l : z.1.1.1.1.1.2 ≤ z.1.1.1.1.1.1)
    (g : EchoCheck.closed (climb z) = true) :
    inspect (before z) B r = Look.corrections z r := by
  unfold inspect Look.corrections
  rw [snap_eq v,ignore_limit]
  have h : erase (armed (hopBack z)) = erase (climb z).1.1 := by
    rw [EchoCheck.no_open l g];rfl
  rw [← ignore_limit (armed (hopBack z)),h,ignore_limit];rfl

theorem from_frame {f : Held.Frame F} (v : Between (armed z) B)
    (l : z.1.1.1.1.1.2 < f.1.1)
    (b : z.1.1.1.1.1.1 < f.1.2)
    (g : Held.Online.Picture f B) : Between (armed z) (Held.view f) := by
  refine ⟨fun i h => (g 0 (Nat.zero_lt_of_lt l) (i+1)
    ((Nat.succ_le_of_lt h).trans_lt b)).trans (v.1 i h),fun j a i h d => ?_⟩
  exact (g (j+1) ((Nat.succ_le_of_lt a).trans_lt l) (i+1)
    ((Nat.succ_le_of_lt h).trans_lt b)).trans (v.2 j a i h d)

/-! A uniform tabulation loop followed by the sparse solution procedure, both fed the same recorded addresses. -/
section
variable {x : I → X} {p : X → Stamp} {i j : X → ℕ} {A : I → Grid F}
  {d : X → Alarm.Record} {e : X → Token} {cap : I → ℕ}

section

def count (d : Alarm.Record) := d.1+(d.1+d.1)

variable {U : I → ℝ}

end

/-! Read directly from the live delayed frame. The bound is linear in the records with an additive allowance for the frame depth and the solver height per record. -/
def bill (n depth : ℕ) (d : Alarm.Record) := (count d+1)*(depth+1+logFactor n)

theorem bill_one (n depth : ℕ) (d : Alarm.Record) : 1 ≤ bill n depth d :=
  Nat.mul_pos (Nat.succ_pos _) (by omega)

abbrev Args (F : Type) := Stamp × Held.Frame F × Alarm.Record

end

end NR53.Front.Pulse.Journal.Stream
