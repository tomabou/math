import NR53.AvocetSupport
import NR53.SiskinGather

/-! Filter by changed class, and choose the outgoing or incoming key by argument order. The output is the specified slice, including padding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}

abbrev PinLists := Mem ℕ × Mem ℕ

def keyMoves (p : PinLists) (i : ℕ) := !decide (p.1 i = p.2 i)
def newKey (p : PinLists) (i : ℕ) := p.2 i + 1

def pinEdits := packSites 0 keyMoves newKey

theorem pinEdits_in (p : Uncut.Labels fine l₁) (q : Uncut.Labels coarse l₂)
    (a : ∀ i : Fin n, p₁ i.val = (fine i).val)
    (b : ∀ i : Fin n, p₂ i.val = (coarse i).val)
    (h : ∀ i : Fin n, fine i ≠ coarse i → occurs d₉ i.val) :
    let e := Timeline.Track.addresses (alteredAt (n+1) l₁ l₂)
    pinEdits ((n,d₉),p₁,p₂) = (e,contents 0 e l₂) := by
  refine packSites_exact (test₉:=keyMoves) (read₉:=newKey) (a₉:=(p₁,p₂))
    h ?_ (changed_at p q) ?_
  · intro i _
    simp [keyMoves,a,b,Fin.val_inj]
  intro i _
  simp [newKey,b,q.axis]

theorem pinEdits_out (p : Uncut.Labels fine l₁) (q : Uncut.Labels coarse l₂)
    (a : ∀ i : Fin n, p₁ i.val = (fine i).val)
    (b : ∀ i : Fin n, p₂ i.val = (coarse i).val)
    (h : ∀ i : Fin n, fine i ≠ coarse i → occurs d₉ i.val) :
    let e := Timeline.Track.addresses (alteredAt (n+1) l₁ l₂)
    pinEdits ((n,d₉),p₂,p₁) = (e,contents 0 e l₁) := by
  refine packSites_exact (test₉:=keyMoves) (read₉:=newKey) (a₉:=(p₂,p₁))
    h ?_ (changed_at p q) ?_
  · intro i _
    simp [keyMoves,a,b,Fin.val_inj,ne_comm]
  intro i _
  simp [newKey,a,p.axis]

theorem pay_pinEdits (x : I → Stubs PinLists) (h : Budget T)
    (l : ∀ i, (sortCost ((x i).1.1+1) (x i).1.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => pinEdits (x i)) T :=
  paid_packSites (zero₉:=0) (test₉:=keyMoves) (read₉:=newKey) x (.num 0)
    (((Fixed.left.fst.get Fixed.right).eq (Fixed.left.snd.get Fixed.right)).neg)
    ((Fixed.left.snd.get Fixed.right).inc (.num 1)) h l

end NR53.Front.Look.ScanEnv
