import FastLDMI.Blocking.Pipe.Scalar.Presence

/-! The filters request no new input while an output bit is pending. -/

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
def openBit (o : Arms.Dag.Order I) (L : Finset I) (b : Bid D I K) :=
  decide (spot o L b.y ≠ none)

theorem live_rule (c : Machine I X) (L S : Finset I) (p : Ports X) :
    FilterRule (unpack p c S L) (liveBit (K:=K) c L)
      (fun s => s.toList.map (liveBit c L)) where
  need := by
    rintro (_|s) u h
    · cases h;exact ⟨rfl,fun _ => rfl⟩
    simp only [unpack] at h
    split at h <;> contradiction
  send := by
    rintro (_|s) e t h
    · contradiction
    simp only [unpack] at h
    split at h <;> rename_i d <;> cases h <;> simp [liveBit,d,pause]

theorem open_rule (o : Arms.Dag.Order I) (L : Finset I) (stamp : ℕ → X) :
    FilterRule (openPair o L stamp) (openBit (D:=D) (K:=K) o L)
      (fun s => s.2.toList.map (openBit o L)) where
  need := by
    rintro ⟨n,_|s⟩ u h
    · cases h;exact ⟨rfl,fun _ => rfl⟩
    simp only [openPair] at h
    split at h <;> contradiction
  send := by
    rintro ⟨n,_|s⟩ e t h
    · contradiction
    simp only [openPair] at h
    split at h <;> rename_i d <;> cases h <;> simp [openBit,d,pause]

theorem handover_rows {raw msg : List (Mail X I K)}
    (w : Zone I X K) (a : raw.map (resolve w.H) = msg) (h : win = true → msg ≠ []) :
    ∃ ds u v, Row (atLeft w) none raw ds win u ∧ Row (handOver w) none ds msg win v := by
  obtain ⟨ds,b,q⟩ := (left_sim w).trace (prefetch_row _ h)
    (show shifted w none none from rfl) a
  obtain ⟨ys,y,r⟩ := (right_sim w).trace (prefetch_row _ h)
    (show (none : Option (Mail X I K)) = none from rfl) b
  simp only [List.map_id_fun,id_eq] at y
  subst ys
  exact ⟨ds,_,_,q,r⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
