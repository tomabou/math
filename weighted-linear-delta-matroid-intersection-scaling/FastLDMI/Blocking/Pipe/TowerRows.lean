import FastLDMI.Blocking.Pipe.ShipmentRows

/-! All slab drivers use the fixed in-order row partition. The aggregate ideal tick count is linear in the recorded mailbox and comparison loads, plus a single source test per bottom message. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor


variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {d : Link X I K} {p : Ports X} {width : ℕ}
    {result : Journal X (Receiver X I K d.Queue) I K}
    {rs' : List (Arrival X I K d.Queue)} {ans₀ : Arrival X I K d.Queue}

variable {cap : ℕ} {hs : List (Finset I)} {loads : List Census}
    {qend : d.Queue} {lower : Assembly I (Mail X I K)}

def OrderedBlocks (A : I → I → K) (S : Finset I) (φ : I → I) (L : Finset I) :
    List (Finset I) → Prop
  | [] => True
  | H::hs => Scheme (L \ S) H φ A ∧ OrderedBlocks A S φ (L \ H) hs

theorem ordered_blocks (h : Cascade A S c μ p cap L hs d) :
    OrderedBlocks A S c.base L hs := by
  induction h with
  | bottom => trivial
  | push l _ _ ih => exact ⟨l.scheme,ih⟩

def rowLoad (v : Census) := loadB v + 2*v.sent

theorem terminal_rows
    {q : (Link.bottom (K:=K) (X:=X) c.row S).Queue}
    (h : Transcript (Link.bottom c.row S).child Journal.serial
      (Link.bottom c.row S).first q.log q R hit) :
    Test (sourceTest c.row S) q.log hit (sourceBill q.serial) := by
  rw [←Bill.join_empty (sourceBill q.serial)]
  refine mount_test (finish_scan (u:=(Link.bottom c.row S).first) (v:=q) h) ?_
  cases hit with
  | true => exact EndTrace.hot
  | false => exact EndTrace.cold

theorem tower_rows
    (h : Traversed A S c μ p cap L U width hs d qend R hit loads)
    (g : OrderedBlocks A S c.base L hs) (f : Covered c.base (L \ S) U R)
    (mode : Bool) :
    ∃ a, Test (machineB mode A S c μ p L hs) qend.log hit a ∧
      Moderated mode U a ((loads.map rowLoad).sum + 2*qend.serial)
        (loads.map Census.retained).sum := by
  induction h with
  | bottom k =>
    exact ⟨_,terminal_rows k,empty_subset _,by simp [sourceBill,Journal.serial],by simp [sourceBill]⟩
  | @push L U width H hs d b R win ys a loads z t ih =>
    obtain ⟨r,y,v⟩ := shipment_rows z g.1 f mode
    have u : Covered c.base ((L \ H) \ S) (U \ H) a.paid := by
      rw [sdiff_right_comm]
      exact f.earlier g.1 z.charged
    obtain ⟨w,d₀,k⟩ := ih g.2 u
    have m := y.add k sdiff_subset
    refine ⟨_,v d₀,m.known,?_,m.full⟩
    have l := m.ticks
    simp only [List.map_cons,List.sum_cons,rowLoad,measured] at l ⊢
    omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
