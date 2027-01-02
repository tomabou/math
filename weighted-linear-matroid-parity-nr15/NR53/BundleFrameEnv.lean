import NR53.BundleBinCall
import NR53.BundleCloseBranch
import NR53.BundlePriorStamps
import NR53.BundleReachScale
import NR53.BundleOutlineShort
import NR53.BundleBinLedger
import NR53.GannetSupply
import NR53.JayManual
import NR53.BundleChecksSpan

/-! Same physical interface for the surviving branch, with no enrollment cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime

section
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {top₀ : Mem ℕ} {lit₀ : Reserve.Index}

theorem shut_code (p : Code F (PriorInput F × Bundle.Directory) (Pause F)) :
    ∃ (q : Code F (Bundle.RankInput F) (Pause F × Head.Pointers)) (K : ℕ),
    ∀ z, let u := p.run z.1
         (q.run z).1 = (u.1,pullBack z.1.1.2.1.2 u.1.2 z.2.2.2) ∧
         (q.run z).2 ≤ u.2 + K := by
  obtain ⟨D,b,r⟩ := fixed_pull_out (F:=F)
  let side : Code F (Bundle.RankInput F) Sides :=
    Code.fst.seq (Code.fst.seq (Code.snd.seq (Code.fst.seq Code.snd)))
  let back : Code F (Bundle.RankInput F) Head.Pointers := Code.snd.seq (Code.snd.seq Code.snd)
  refine ⟨((Code.fst.seq p).pair (side.pair back)).seq b,D,?_⟩
  intro z
  have f := r ((p.run z.1).1,z.1.1.2.1.2,z.2.2.2)
  simp only [Code.run,side,back,Nat.add_zero,Nat.zero_add]
  exact ⟨f.1,Nat.add_le_add_left f.2 _⟩

/-! Local charge for all adjacency lists, temporary fans and returning the two cursors on one expiring rank. -/
def bucketFee (x : Cabinet F) (n β : ℕ) (r : Mem ℕ) (q : Reserve.Index) (j : ℕ) :=
  partialFee q (setup x n β) (flagsAt x n) (rankBin x n β r j)

def prefixFee (x : Cabinet F) (n β : ℕ) (r : Mem ℕ) (q : Reserve.Index) (j : ℕ) :=
  frontFee q (setup x n β) (flagsAt x n) r j

theorem Outline.len (d : w.Outline base top₀ lit₀)
    (a : w.guide.active i₁) (o : w.opening (w.parts.ofAxis i₁))
    (pins : Mem ℕ) (β : ℕ) :
    let ds := shortList top₀ pins lit₀ i₁.val
    ds.1 ≤ NR53.Tape.expense ds (localCost (setup x n β) (flagsAt x n)) + 3 := by
  let ds := shortList top₀ pins lit₀ i₁.val
  have e := d.exacts i₁
  have z : Simple (lit₀ i₁.val).1 := e.1
  have u : ∀ i, occurs (lit₀ i₁.val).1 i → occurs ds i := fun i h =>
    (short_hit e i).mpr (.inl (.inl (.inl h)))
  have s : ∀ i, occurs (lit₀ i₁.val).1 i → flagsAt x n i = true := by
    intro i m
    obtain ⟨j,rfl,_,y⟩ := (d.lights i₁ a o i).mp m
    exact y
  exact (short_len ..).trans (Nat.add_le_add_right
    ((count_lit (setup x n β) _ s).trans (z.expense_le u _)) _)

theorem Outline.charge (d : w.Outline base top₀ lit₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (o : w.opening (w.parts.ofAxis i₁))
    (r : w.Ranks ρ rₐ)
    (s : w.Brief i₁ base old (shortList top₀ pins lit₀ i₁.val))
    (q : Reserve.Index) (m : Splice.Settings F) (eq : m.1.2 = setup x n β) :
    let ds := shortList top₀ pins lit₀ i₁.val
    let u := bucketFee x n β rₐ q (ρ i₁)
    2*ds.1+1 ≤ 2*u+7 ∧
      Bundle.volume q m (flagsAt x n) ds + (ds.1+1) ≤ 8*(u+1)*(β+1) := by
  let ds := shortList top₀ pins lit₀ i₁.val
  let u := bucketFee x n β rₐ q (ρ i₁)
  let f₀ := NR53.Tape.expense ds (localCost (setup x n β) (flagsAt x n))
  let g₀ := NR53.Tape.expense ds (fun j => Reserve.degree q (j+1))
  have a₀ : g₀+f₀ ≤ u := by
    rw [show g₀+f₀ = partialFee q (setup x n β) (flagsAt x n) ds from (partialFee_sum ..).symm]
    exact (short_simple (pins:=pins) (top₀:=top₀) (d.exacts i₁)).expense_le
      (s.sub w f a o r β) _
  have h : ds.1 ≤ f₀+3 := d.len w a o pins β
  refine ⟨show 2*ds.1+1 ≤ 2*u+7 by omega,?_⟩
  rw [volume_split,eq]
  change g₀ + ds.1*(β+1) + 2*f₀ + (ds.1+1) ≤ 8*(u+1)*(β+1)
  have y := Nat.le_mul_of_pos_right (g₀ + 2*f₀ + ds.1 + 1) (show 0 < β+1 by omega)
  have v := Nat.mul_le_mul_right (β+1) (show g₀ + 2*f₀ + ds.1 + 1 + ds.1 ≤ 8*(u+1) by omega)
  rw [Nat.add_mul (g₀ + 2*f₀ + ds.1 + 1)] at v
  omega

/-! The expiring branch builds its own short list and computes the new cursors on return. -/
set_option maxHeartbeats 2000000 in
theorem expiry_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (Bundle.RankInput F) (Pause F × Head.Pointers)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P) (packetFiles : w.Docket)
      {π₀ : Alarm.Plan} {d : Alarm.Record} {β J b : ℕ} {names base rₐ : Mem ℕ}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {S S' : Finset ℕ}
      {G : Log.Book} {σ : Fin n → Bool} {a : Front.Data F} {s : Pause F} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution} {u : Delayed.Desk F w.peel.Tops (Fin n)}
      {A : Scope.Plate F} {ℓ : ℕ} {i : Fin n} {top : Mem ℕ} {lit : Reserve.Index} {ptr : Head.Pointers} {supply : ScanSupply F},
      FitsSupply supply x n β → Ranked w.guide ρ → w.Timetable ρ Z → Function.Injective ρ →
      w.guide.active i → w.opening (w.parts.ofAxis i) → w.Ranks ρ rₐ →
      Output π₀ x d → Log.Shows J S' G σ w.ranksIn ρ →
      InputOK w.afterHubs a → a.2.2.1 = shine ℓ A → 1 ≤ β →
      w.Roster h → Organized h s.2 → Bundle.Indexed s.2 → w.Stamps u s.2 ptr →
      w.Conforms base → w.Memorized ρ base (oldRead s.1.1.2.1.1.1) →
      w.PeakPins base (oldRead s.1.1.2.1.1.1) s.1.1.2.1.1.2 → w.Outline base top lit →
      w.AtRest d β ρ Z (ρ i) u b V S names a J G (shown h s) → spaceLeft n b s →
      let m := packetFiles.manualAt β J G base
      let v₀ := priorMap m s i.val
      let y := prog.run (rankInput a (switchManual m (provision x n β supply)) A ℓ d.1 s i.val h top lit (flagsAt x n) ptr)
      let H₀ := pauseHeight s
      let u₀ := bucketFee x n β rₐ s.1.2.1 (ρ i)
      ∃ v T names' k t c e,
        w.Process (w.eligible ρ Z (ρ i+1)) (priorityOf a v₀) u v k c ∧
        w.Amortized β ρ (ρ i) u s (ρ i+1) v y.1.1 t e c ∧ e ≤ 2*u₀+7 ∧
        w.AtRest d β ρ Z (ρ i+1) v (b+k) V T names' a J G (shown h y.1.1) ∧
        Organized h y.1.1.2 ∧ Bundle.Indexed y.1.1.2 ∧ sameCatalog s y.1.1 ∧ spaceLeft n (b+k) y.1.1 ∧
        y.1.1.1.1.1.1.2.1.2 ≤ s.1.1.1.1.2.1.2 + k ∧
        Evolves s.1.2.1 y.1.1.1.2.1 ∧
        w.Stamps v y.1.1.2 y.1.2 ∧ Head.credit y.1.1.2 y.1.2 ≤ Head.credit s.2 ptr + e ∧
        Notes s.1.1 y.1.1.1.1 t ∧
        y.2 + C*prepay H₀ T ≤ C*((t+2+8*(u₀+1)*(β+1))*
          explicitRate β J H₀ ℓ + prepay H₀ S) := by
  obtain ⟨p,C,pos,out⟩ := opening_program F
  obtain ⟨z,K,y⟩ := call_code p
  refine ⟨z,C+K,by omega,?_⟩
  intro n U H _ D R x P w packetFiles π₀ d β J b names base rₐ ρ Z S S' G σ a s h V u A ℓ i top lit ptr
    supply ok₀ g tm inj act op ranks ev file valid grid high roster org idx st cf memo pk outline q cap
  let m := packetFiles.manualAt β J G base
  let v₀ := priorMap m s i.val
  let src := rankInput a (switchManual m (provision x n β supply)) A ℓ d.1 s i.val h top lit (flagsAt x n) ptr
  let ds := shortList top s.1.1.2.1.1.2 lit i.val
  have brief := outline.brief w pk g memo act op
  have a₁ := out w packetFiles (s:=s) (ds:=ds) ok₀ g tm inj act op ranks ev file valid grid high
    roster org idx st cf memo brief (short_simple (outline.exacts i)) q cap
  obtain ⟨v,T,nm,k,t,c,pr,bill,done,d₀,k₀,fixed,space,slots,reach,s₀,p₀,ns,time⟩ := a₁
  obtain ⟨a₂,cost⟩ := outline.charge w inj act op ranks brief s.1.2.1 v₀ (β:=β) rfl
  have eq := (y src).1
  have bd : (z.run src).2 ≤ K*(ds.1+1) + (p.run (asRequest src)).2 :=
    (y src).2.trans_eq (Nat.add_comm ..)
  dsimp only
  rw [eq]
  refine ⟨v,T,nm,k,t,c,2*ds.1+1,pr,bill,a₂,done,d₀,k₀,fixed,space,slots,reach,s₀,
    p₀.trans (Nat.add_le_add_left (Nat.le_succ _) _),ns,?_⟩
  apply (Nat.add_le_add_right bd _).trans
  exact Bundle.prepend pos (by unfold explicitRate;omega) time le_rfl cost

end

/-! Separate the public inputs of one rank scan from the logical witnesses validating their interpretation. -/
section
variable {pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {top₀ : Mem ℕ} {lit₀ : Reserve.Index}
variable {a₃ t₄ k₄ : ℕ} {r₄ : Mem ℕ} {v₅ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {ℓ₁ : ℕ}

structure ScanEnv where
  plan : Alarm.Plan
  events : Alarm.Record
  β : ℕ
  J : ℕ
  tree : Log.Book
  allocated : Finset ℕ
  height : ℕ
  chart : Front.Data F
  plate : Scope.Plate F
  dim : ℕ
  directory : Bundle.Directory
  top : Mem ℕ
  lit : Reserve.Index
  flip : Mem Bool
  base : Mem ℕ
  saved : MemoRef
  pins : Mem ℕ
  ranks : Mem ℕ
  ρ : Fin n → ℕ
  Z : Fin n → Finset w.peel.Free
  V : w.afterHubs.Resolution
  ranked : Ranked w.guide ρ
  schedule : w.Timetable ρ Z
  inj : Function.Injective ρ
  timed : w.Ranks ρ ranks
  notices : Output plan x events
  file : Log.Shows J allocated tree w.dye w.ranksIn ρ
  valid : InputOK w.afterHubs chart
  grid : chart.2.2.1 = shine dim plate
  high : 1 ≤ β
  roster : w.Roster directory
  rule : w.Conforms base
  memo : w.Memorized ρ base (oldRead saved)
  peak : w.PeakPins base (oldRead saved) pins
  outline : w.Outline base top lit
  opens : ∀ i : Fin n, w.guide.active i → (flip i.val = true ↔ w.opening (w.parts.ofAxis i))
  docket : w.Docket
  supply : ScanSupply F
  supply_ok : FitsSupply supply x n β

namespace ScanEnv
variable {w} (c : w.ScanEnv)

def old := oldRead c.saved

def book := switchManual (c.docket.manualAt c.β c.J c.tree c.base) (provision x n c.β c.supply)
def award := priorityOf c.chart (settings x n c.β c.J c.tree (badgeAll c.tree) c.base)
def rate := explicitRate c.β c.J c.height c.dim
def tally (q : Reserve.Index) (N : ℕ) := prefixFee x n c.β c.ranks q N
def atRank (s : Pause F) (ptr : Head.Pointers) (i : ℕ) :=
  rankInput c.chart c.book c.plate c.dim c.events.1 s i c.directory c.top c.lit (flagsAt x n) ptr

theorem rate_pos : 0 < c.rate := by unfold rate explicitRate;omega

theorem cutoff (i : Fin n) (a : w.guide.active i) : c.ρ i < n :=
  (c.timed i a).2

structure Place where
  N : ℕ
  u : Delayed.Desk F w.peel.Tops (Fin n)
  b : ℕ
  slots : Finset ℕ
  names : Mem ℕ
  s : Pause F
  ptr : Head.Pointers
  le : N ≤ n
  rest : w.AtRest c.events c.β c.ρ c.Z N u b c.V slots names c.chart c.J c.tree (shown c.directory s)
  height : pauseHeight s = c.height
  labels : s.1.1.2.1.1 = (c.saved,c.pins)
  space : spaceLeft n b s
  organized : Organized c.directory s.2
  indexed : Bundle.Indexed s.2
  stamps : w.Stamps u s.2 ptr
  allocated_le : s.1.1.1.1.2.1.2 ≤ c.tree.1.2+b
  support : Evolves (Reserve.seed x.1.1.1.1.1.2 c.events) s.1.2.1

variable {c} (u : c.Place)

def Place.fee := c.tally u.s.1.2.1 u.N
def Place.credit := Head.credit u.s.2 u.ptr
def Place.treeCost := prepay c.height u.slots

theorem Place.memo : w.Memorized c.ρ c.base (oldRead u.s.1.1.2.1.1.1) := by
  rw [u.labels]
  exact c.memo
theorem Place.peak : w.PeakPins c.base (oldRead u.s.1.1.2.1.1.1) u.s.1.1.2.1.1.2 := by
  rw [u.labels]
  exact c.peak

end ScanEnv

end

end NR53.Front.Look
