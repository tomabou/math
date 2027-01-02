import NR53.PloverFlashCost
import NR53.IbisInput
import NR53.ArchiveInstall

/-! Maintain the exact projected data and the lit auxiliary vector, without writing the whole price vector on any internal step. -/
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
variable {q₅ : Pocket F} {t₉ : Mem (ℕ × F)} {r₆ : Held.Frame F}
  {j₁ : Ids}
variable {r₉ : Mem F} {θ₁ : Mem (Pile F)}
  {w₉ : Mem ℕ × Mem F} {c₉ : ℤ} {a₈ : Front.Data F}

section

abbrev Brief (F : Type) := (Front.Data F × Mem F) × ℤ × ℕ

def brief (x : Cabinet F) : Brief F :=
  ((Front.Archive.now x,(litData x.1.1).2.2.2),x.1.1.2.1,leftTime x)

def renewBrief (b : Brief F) (t : ℕ) (r : (Mem ℕ × Mem F) × Mem F) : Brief F :=
  (((b.1.1.1,r.1.1,(fun _ _ => 0),r.1.2),r.2),b.2.1-(t:ℤ),b.2.2-t)

def repaired (x : Cabinet F) :=
  ((x.1.1.1.1.2.1,x.1.1.1.1.2.2.2),(litData x.1.1).2.2.2)

theorem fixed_renewBrief {u : X → Brief F} {t : X → ℕ}
    {r : X → (Mem ℕ × Mem F) × Mem F} (q : Fixed F u) (l : Fixed F t) (a : Fixed F r) :
    Fixed F (fun x => renewBrief (u x) (t x) (r x)) := by
  have d := q.fst.fst.fst.pair (a.fst.fst.pair ((Fixed.lit 0).empty.empty.pair a.fst.snd))
  exact (d.pair a.snd).pair ((q.snd.fst.minus l.asInt).pair (q.snd.snd.dec l))

include y in
theorem Standby.renew (h : Standby w θ₁) (a : Filed y.guide.stage.pin γ₁)
    (e : Reports w y b₅) : Standby y (replacePins θ₁ γ₁.1 b₅.1) := by
  intro i
  rw [replacePins,overWrite_read]
  split
  · rw [a.key i]
  next g => rw [h i,e.pin i g]

end

/-! Reconstruct the entire last price vector once. The declared zero padding also agrees outside the valid input interval. -/
def lastPrices (v : Continuation F) (t n : ℕ) :=
  tab 0 n (assessed (atTime v t) v.2.2.2.2.1.2.2)

theorem lastPrices_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    lastPrices v₇ (elapsed x) n = (hopBack x).1.1.1.2 := by
  funext i
  by_cases h : i < n
  · exact (tab_in _ _ h).trans (a.at_price ⟨i,h⟩)
  rw [lastPrices,tab_out _ _ (le_of_not_gt h)]
  change 0 = newPrice x.1.1 (contact x) (elapsed x) i
  rw [newPrice,w.state.root.data.length,tab_out _ _ (le_of_not_gt h)]

def endPacket (z : Brief F) (p : Mem ℤ) : Front.Packet F :=
  (((z.1.1,p),z.2.1,z.2.2,fun _ => 0),0,fun _ _ => 0)

theorem packet_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    endPacket (brief (hopBack x)) (lastPrices v₇ (elapsed x) n) = (thin (hopBack x)).1 := by
  rw [lastPrices_eq a]
  rfl

theorem fixed_endPacket {z : X → Brief F} {p : X → Mem ℤ}
    (a : Fixed F z) (b : Fixed F p) :
    Fixed F (fun x => endPacket (z x) (p x)) :=
  ((a.fst.fst.pair b).pair (a.snd.fst.pair
    (a.snd.snd.pair (Fixed.num 0).empty))).pair
    ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)

/-! A single linear pass is sufficient to materialize all final prices and form the projected packet. -/
abbrev LastPrices (F : Type) := (Continuation F × ℕ) × Brief F

def sealPacket (q : LastPrices F) :=
  endPacket q.2 (lastPrices q.1.1 q.1.2 q.2.1.1.1.1)

theorem packet_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LastPrices F) (Front.Packet F)) (C : ℕ), ∀ v,
      (p.run v).1 = sealPacket v ∧ (p.run v).2 ≤ C*(v.2.1.1.1.1+1) := by
  let T := fun v : LastPrices F => ((v.2.1.1.1.1+1:ℕ):ℝ)
  have h : Budget T := Budget.of_nat (fun _ => Nat.succ_pos _)
  have z := Fixed.var (F:=F) (X:=LastPrices F × ℕ)
  have a := z.fst.fst.fst
  have v := fixed_assessed (fixed_atTime a z.fst.fst.snd)
    a.snd.snd.snd.snd.fst.snd.snd z.snd
  have g := Fixed.right.fst.fst.fst.fst.payTab (.int 0) v id h
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  have t : Paid F id sealPacket T :=
    (Paid.input.snd.pair g).thenFixed (fixed_endPacket Fixed.left Fixed.right) h
  obtain ⟨p,C,b⟩ := t
  refine ⟨p,C,fun v => ⟨(b v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((v.2.1.1.1.1+1:ℕ):ℝ) from (b v).2)

theorem seal_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    sealPacket ((v₇,elapsed x),brief (hopBack x)) = (thin (hopBack x)).1 := by
  change endPacket _ (lastPrices _ _ x.1.1.1.1.1.1) = _
  rw [w.state.root.data.length]
  exact packet_eq a

end NR53.Front.Look.ScanEnv
