import FastLDMI.Blocking.Pipe.Scalar.Digest

/-! Only the filter marks and the guarded desk annotations enter the reconstructed certificate. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
variable {raw msg msgs : List (Mail X I K)} {payload : List (Shipment I X K)}
    {stamp : ℕ → X} {bids : List (Bid D I K)}
theorem strip_segment (w : Zone I X K) (μ : List X)
    {s : Sheet h₀.stack}
    {packets : List (Packet I X K)} {es : List (DeskEvent I X K)} {t : Option (Physical I X K)}
    (input : Row (unpack w.ports w.plan w.sources w.live) none msgs packets win bill)
    (req : Row (front w) (frontStart w.plan) packets payload win bill₁)
    (desklog : Log (desk w) (prepared w μ) payload raw win bill₂ es t)
    (a : raw.map (resolve w.H) = msg) (l : Roll h₀ msg win s) :
    ∃ r, Roll (segment w μ h₀) msgs win r ∧
      (stripLayer w μ h₀ r).2 = s ∧
      (stripLayer w μ h₀ r).1.1.filterMap present = msgs.map (liveBit w.plan w.live) ∧
      (stripLayer w μ h₀ r).1.2 = es := by
  have g : win = true → payload ≠ [] := by intro h;subst win;exact req.out
  have u : win = true → msg ≠ [] := by
    intro h;subst win;rw [←a]
    exact fun e => desklog.row.out (List.map_eq_nil_iff.mp e)
  obtain ⟨_,_,_,j,m⟩ := handover_rows w a u
  obtain ⟨_,_,x⟩ := row_roll m l
  obtain ⟨_,_,y⟩ := row_roll j x
  have z := mount_roll desklog y
  obtain ⟨_,_,p⟩ := row_roll (prefetch_row (preB w.plan w.T) g) z
  obtain ⟨_,_,q⟩ := row_roll (prefetch_row (preA w.plan w.T) g) p
  obtain ⟨_,_,k⟩ := row_roll req q
  obtain ⟨_,_,b⟩ := logExists input
  exact ⟨_,mount_roll b k,rfl,b.flags (live_rule ..),rfl⟩

theorem segment_from_log (w : Zone I X K) (μ : List X)
    {s : Sheet h₀.stack}
    {packets : List (Packet I X K)} {es : List (CreditEvent I X K)}
    {t : Option (Finset I × Cursor I X K)}
    (g : Scheme w.T w.H w.plan.base w.matrix) (o : StrictAnti w.plan.ord)
    (input : Row (unpack w.ports w.plan w.sources w.live) none msgs packets win bill)
    (req : Row (front w) (frontStart w.plan) packets payload win bill₁)
    (desklog : Log (credit w) (∅,rearStart w.plan w.matrix w.T μ) payload msg win bill₂ es t)
    (l : Roll h₀ msg win s) :
    ∃ r, Roll (segment w μ h₀) msgs win r ∧
      (stripLayer w μ h₀ r).2 = s ∧
      (stripLayer w μ h₀ r).1.1.filterMap present = msgs.map (liveBit w.plan w.live) ∧
      (stripLayer w μ h₀ r).1.2.flatMap (paidMark w) =
        es.flatMap (creditMark w.matrix w.live w.plan) := by
  have e : enough w (∅,rearStart w.plan w.matrix w.T μ) (prepared w μ) :=
    ⟨rfl,∅,.initial g o⟩
  obtain ⟨_,_,_,h,q,v⟩ := (desk_sim w).log (marked_desk w) desklog e
  obtain ⟨_,u,y,p,r⟩ := strip_segment w μ input req h q l
  exact ⟨_,u,y,p,by rw [r,v]⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
