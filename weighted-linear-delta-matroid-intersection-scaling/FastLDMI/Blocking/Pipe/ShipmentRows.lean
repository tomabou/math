import FastLDMI.Blocking.Pipe.Coupled

/-! One slab contributes three rows. The normalization row is charged for every inbox record, including blank ones. -/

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

def loadB (v : Census) := 26*v.received + 15*v.retained + 3*v.visits

theorem Moderated.add (u : Moderated mode U da n₀ f₀)
    (v : Moderated mode V db n₁ f₁) (s : V ⊆ U) :
    Moderated mode U (da.join db) (n₀+n₁) (f₀+f₁) := by
  refine ⟨union_subset u.known (v.known.trans s),Nat.add_le_add u.ticks v.ticks,?_⟩
  have h := u.full
  have g := v.full
  cases mode <;> simp [Bill.join] at h g ⊢ <;> omega

theorem shipment_rows
    (z : Shipment A S L U c μ p width d result R hit rs' ans₀)
    (g : Scheme (L \ S) c.H c.base A)
    (f : Covered c.base (L \ S) U R) (mode : Bool) :
    ∃ a, Moderated mode U a (loadB (measured (d:=d) result.serial ans₀))
        ans₀.retained ∧
      ∀ ⦃lower : Assembly I (Mail X I K)⦄ ⦃b⦄, Test lower ans₀.final.tape.child.log hit b →
        Test (unitB mode A S L c μ p lower) result.log hit (a.join b) := by
  have v := f.mono z.charged
  have u := duet (A:=A) (c:=c) (b:=startAt c A S L d μ) (sink:=d.sink)
    ⟨g,fun _ _ m => m⟩ z.ran v mode
  have r : ordinary c ans₀.paid ⊆ U := by
    refine image_subset_iff.mpr ?_
    intro i m
    exact v _ (mem_inter.mp m).1 (g.later (mem_inter.mp m).2)
  obtain ⟨sz,x,y,h,k,j⟩ := u.rows rfl z.ended r
  have w := unpack_scan (d:=d) (c:=c) (p:=p) (μ:=μ)
      (A:=A) (S:=S) (L:=L) (u:=(d.push A S L c μ p).first) (v:=result) z.trace
  refine ⟨(sourceBill result.log.length).join (x.join y),?_,?_⟩
  · refine ⟨union_subset (empty_subset _) j.known,?_,?_⟩
    · have n : (readMail p c S L result.log).length ≤ result.log.length := by
        rw [readMail,List.length_map];exact List.length_filter_le _ _
      have m := j.ticks
      simp only [loadB,measured,Journal.serial,Bill.join,sourceBill] at m ⊢
      omega
    simpa only [sourceBill,Bill.join,Nat.zero_add] using j.full
  intro lower b t
  simp only [Bill.assoc]
  exact mount_test w (mount_test h (mount_test k t))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
