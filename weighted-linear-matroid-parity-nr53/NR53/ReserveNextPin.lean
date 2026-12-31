import NR53.ReserveDeliverCost

/-! A stale entry is harmless. Taking a real one removes coverage only for the part that has just been activated. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}

def firstPin (u : Inbox) := u.2 (peek u.1)
def later (u : Inbox) : Inbox := (pop u.1,u.2)

def ringAt (w : Queue F) (k : ℕ) (u : Inbox) : Queue F :=
  if dormant w k (peek u.1) then arouse w (firstPin u).1 (firstPin u).2 else w

theorem peek_mem (e : 0 < d.1) : occurs d (peek d) := (pop_iff e).mpr (.inr rfl)

theorem Verified.later (u : Verified R A P v u₀) (l : 0 < u₀.1.1) :
    Verified R A P v (Reserve.later u₀) :=
  ⟨u.sound,fun j g => u.present j ((pop_iff l).mpr (.inl g))⟩

theorem CompleteAt.discard (c : CompleteAt R A P r v u₀) (l : 0 < u₀.1.1)
    (s : Implements R w₀.1.1 k v) (g : dormant w₀ k (peek u₀.1) ≠ true) :
    CompleteAt R A P r v (later u₀) := by
  intro a x h d t y o e
  have z := c a x h d t y o e
  refine ⟨((pop_iff l).mp z.1).resolve_right ?_,z.2⟩
  intro m
  apply g
  rw [m]
  exact (s.dormant_iff (R.hub (R.ofAxis a))).mpr (by rwa [R.own])

theorem CompleteAt.wake (c : CompleteAt R A P r v u₀) (l : 0 < u₀.1.1)
    (m : addr R (R.ofAxis a) = peek u₀.1) (h : ¬(v.M (R.ofAxis a)).live) (u : 0 < t) :
    CompleteAt R A P r (v.wakeAt R a t z) (later u₀) := by
  intro b x q d j y p e
  have b' := c b x q (mt (wake_mono h _) d) j y p e
  refine ⟨((pop_iff l).mp b'.1).resolve_right ?_,b'.2⟩
  intro l'
  have k := addr_inj R (m.trans l')
  apply d
  rw [← k,Desk.wakeAt]
  dsimp only
  rw [wake_here]
  exact u

end

/-! The top pending address determines the next action. An active part is skipped with one directory query. -/
section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}

theorem fixed_pin (u : Fixed F h₂) : Fixed F (fun i => firstPin (h₂ i)) :=
  u.snd.get (fixed_peek u.fst)

theorem fixed_later (u : Fixed F h₂) : Fixed F (fun i => later (h₂ i)) :=
  (fixed_pop u.fst).pair u.snd

theorem paid_ring (w : Paid F x W T) (k : Paid F x K T) (u : Paid F x H₁ T)
    (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => ringAt (W i) (K i) (H₁ i)) T := by
  have d := paid_dormant w k (u.fst.thenFixed (fixed_peek Fixed.var) h) h b
  have p := (w.pair (u.thenFixed (fixed_pin Fixed.var) h)).thenFixed
    (fixed_arouse Fixed.left Fixed.right.fst Fixed.right.snd) h
  exact (d.pair (p.pair w)).thenFixed (Fixed.left.branch Fixed.right.fst Fixed.right.snd) h

end

end NR53.Reserve
