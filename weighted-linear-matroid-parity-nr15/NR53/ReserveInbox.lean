import NR53.ReserveGrants
import NR53.TapeCharge

/-! Per-part maximum by the axis order and then minimum by parent time. A zero time stands for absence, including when index zero is a real axis. -/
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

section

abbrev Pin := ℕ × ℕ
abbrev Event := ℕ × Pin
abbrev Inbox := Ids × Mem Pin
def silent : Inbox := (nil,fun _ => (0,0))

def Better (r : Mem ℕ) (a b : Pin) :=
  b.2 = 0 ∨ (a.2 ≠ 0 ∧ (r b.1 < r a.1 ∨ r b.1 = r a.1 ∧ a.2 ≤ b.2))

def prefer (r : Mem ℕ) (a b : Pin) : Bool :=
  decide (b.2 = 0) || (!(decide (a.2 = 0)) &&
    (decide (r b.1 < r a.1) || (decide (r b.1 = r a.1) && !(decide (b.2 < a.2)))))

def best (r : Mem ℕ) (a b : Pin) := if prefer r a b then a else b

def offer (r : Mem ℕ) (b : Inbox) (e : Reserve.Event) : Inbox :=
  if e.2.2 = 0 then b else
    (pushId e.1 b.1,store b.2 e.1 (best r e.2 (b.2 e.1)))

variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ : Inbox} {e₀ : Reserve.Event}

theorem prefer_iff : prefer r x₁ x₂ = true ↔ Better r x₁ x₂ := by
  simp [prefer,Better,not_lt]

theorem Better.refl (r : Mem ℕ) (x : Pin) : Better r x x := by unfold Better;omega

theorem Better.trans (a : Better r x₁ x₂) (b : Better r x₂ x₃) :
    Better r x₁ x₃ := by unfold Better at *;omega

theorem Better.nonzero (a : Better r x₁ x₂) (b : x₂.2 ≠ 0) : x₁.2 ≠ 0 :=
  (a.resolve_left b).1

theorem best_of : best r x₁ x₂ = x₁ ∨ best r x₁ x₂ = x₂ := by
  unfold best;split <;> simp

theorem best_above (r : Mem ℕ) (x₁ x₂ : Pin) :
    Better r (best r x₁ x₂) x₁ ∧ Better r (best r x₁ x₂) x₂ := by
  simp only [best,prefer_iff]
  split
  next t => exact ⟨.refl ..,t⟩
  next t =>
    refine ⟨?_,.refl ..⟩
    unfold Better at *;omega

end

/-! The record at a slot comes from an actual positive offer and dominates every offer processed so far. Each positive offer appends exactly one address. -/
section
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}

structure Mail (r : Mem ℕ) (x y : Inbox) (E : Reserve.Event → Prop) : Prop where
  higher : ∀ j, Better r (y.2 j) (x.2 j)
  each : ∀ e, E e → Better r (y.2 e.1) e.2
  picked : ∀ j, y.2 j = x.2 j ∨ E (j,y.2 j)
  slots : ∀ j, occurs y.1 j ↔ occurs x.1 j ∨ ∃ p, E (j,p) ∧ p.2 ≠ 0

theorem Mail.none : Mail r u₀ u₀ (fun _ => False) :=
  ⟨fun _ => .refl ..,fun _ h => h.elim,fun _ => .inl rfl,fun _ => by simp⟩

theorem Mail.trans (a : Mail r u₀ u₁ E₁) (b : Mail r u₁ u₂ E₂) :
    Mail r u₀ u₂ (fun e => E₁ e ∨ E₂ e) := by
  refine ⟨fun j => (b.higher j).trans (a.higher j),?_,?_,?_⟩
  · exact fun e h => h.elim (fun l => (b.higher _).trans (a.each e l)) (b.each e)
  · intro j
    rcases b.picked j with h|h
    · rw [h];exact (a.picked j).imp_right Or.inl
    exact .inr (.inr h)
  intro j
  rw [b.slots,a.slots]
  simp only [or_and_right,exists_or,or_assoc]

theorem Mail.congr (a : Mail r u₀ u₁ E₁) (e : ∀ x, E₁ x ↔ E₂ x) : Mail r u₀ u₁ E₂ :=
  funext (fun x => propext (e x)) ▸ a

theorem one_mail (r : Mem ℕ) (x : Inbox) (a : Reserve.Event) :
    Mail r x (offer r x a) (fun e => a = e) := by
  unfold offer
  split
  next h =>
    refine ⟨fun _ => .refl ..,?_,fun _ => .inl rfl,?_⟩
    · rintro e rfl;exact .inl h
    intro j
    exact ⟨Or.inl,fun l => l.resolve_right (by rintro ⟨p,rfl,q⟩; exact q h)⟩
  next h =>
    refine ⟨?_,?_,?_,?_⟩
    all_goals dsimp only
    · intro j
      by_cases l : j = a.1
      · subst j;rw [store_same];exact (best_above ..).2
      rw [store_other _ _ l];exact .refl ..
    · rintro e rfl;rw [store_same];exact (best_above ..).1
    · intro j
      by_cases l : j = a.1
      · subst j;rw [store_same]
        rcases best_of (r:=r) (x₁:=a.2) (x₂:=x.2 a.1) with e|e
        · exact .inr (by rw [e])
        exact .inl e
      exact .inl (store_other _ _ l)
    intro j
    rw [occurs_push]
    constructor
    · exact fun l => l.imp_right (fun q => ⟨a.2,by rw [← q],h⟩)
    exact fun l => l.imp_right (by rintro ⟨p,e,_⟩;exact congrArg Prod.fst e)

/-! Folding a possibly empty, non-distinct list of notices. Only the charged iterations can add entries. -/
def deliver (r : Mem ℕ) (x : Inbox) (d : Ids) (f : ℕ → Reserve.Event) :=
  NR53.Tape.fold (fun y i => offer r y (f i)) x d

def sends (d : Ids) (f : ℕ → Reserve.Event) (e : Reserve.Event) :=
  ∃ j, occurs d j ∧ f j = e

theorem delivered (r : Mem ℕ) (x : Inbox) (d : Ids) (f : ℕ → Reserve.Event) :
    Mail r x (deliver r x d f) (sends d f) ∧ (deliver r x d f).1.1 ≤ x.1.1+d.1 := by
  obtain ⟨m,l⟩ := d
  induction m with
  | zero =>
    refine ⟨Mail.none.congr ?_,le_rfl⟩
    simp [sends,occurs]
  | succ m ih =>
    change Mail r x (offer r (deliver r x (m,l) f) (f (l m))) _ ∧
      (offer r (deliver r x (m,l) f) (f (l m))).1.1 ≤ x.1.1+(m+1)
    refine ⟨(ih.1.trans (one_mail ..)).congr ?_,?_⟩
    · intro e
      simp only [sends,occurs,Nat.exists_lt_succ_right]
      grind
    · have a := ih.2
      dsimp only at a
      simp only [offer]
      split
      · omega
      exact Nat.succ_le_succ a

theorem Mail.has (m : Mail r u₀ u₁ E₁) (e : E₁ e₀) (b : e₀.2.2 ≠ 0) :
    occurs u₁.1 e₀.1 ∧ Better r (u₁.2 e₀.1) e₀.2 :=
  ⟨(m.slots _).mpr (.inr ⟨_,e,b⟩),m.each _ e⟩

theorem Mail.included (m : Mail r u₀ u₁ E₁) : Includes u₀.1 u₁.1 :=
  fun j h => (m.slots j).mpr (.inl h)

end

end

/-! Each comparison inspects one priority and one scalar timestamp per candidate. -/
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

theorem fixed_silent : Fixed F (fun _ : X => silent) :=
  fixed_nil.pair ((Fixed.num 0).pair (.num 0)).empty

theorem fixed_prefer (r : Fixed F r₂) (a : Fixed F v₂) (b : Fixed F v₃) :
    Fixed F (fun i => prefer (r₂ i) (v₂ i) (v₃ i)) := by
  have u := r.get a.fst
  have v := r.get b.fst
  exact (b.snd.eq (.num 0)).either ((a.snd.eq (.num 0)).neg.both
    ((v.lt u).either ((v.eq u).both (b.snd.lt a.snd).neg)))

theorem fixed_best (r : Fixed F r₂) (a : Fixed F v₂) (b : Fixed F v₃) :
    Fixed F (fun i => best (r₂ i) (v₂ i) (v₃ i)) := (fixed_prefer r a b).branch a b

theorem fixed_offer (r : Fixed F r₂) (b : Fixed F h₂) (e : Fixed F e₂) :
    Fixed F (fun i => offer (r₂ i) (h₂ i) (e₂ i)) :=
  Fixed.by_test (e.snd.snd.eq (.num 0)) b
    ((e.fst.pushId b.fst).pair (b.snd.put e.fst (fixed_best r e.snd (b.snd.get e.fst))))

end

end NR53.Reserve
