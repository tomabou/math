import NR53.ReserveHitEvent
import NR53.ReserveGatherCost

/-! Constant scalar work and cell accesses for every tested pair, including a rejected pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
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
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}

theorem fixed_allowed (p : Fixed F p₂) (i : Fixed F i₁) :
    Fixed F (fun x => allowed (p₂ x) (i₁ x)) :=
  ((i.lt p.fst.snd.snd.fst).both (p.snd.snd.get i)).both
    ((wide_at_cost p.fst.fst i).both (fixed_oldAt p.fst.fst i)).neg

theorem fixed_contact (w : Fixed F w₂) (p : Fixed F p₂) (j : Fixed F j₁) (i : Fixed F i₁) :
    Fixed F (fun x => contactAt (w₂ x) (p₂ x) (j₁ x) (i₁ x)) :=
  (fixed_room w.fst.fst i).pair (i.pair ((fixed_allowed p i).branch
    (fixed_score w.fst.fst.fst.fst (fixed_unit i) (j.inc (.num 1))) (.num 0)))

theorem paid_contactList (w : Paid F x W T) (p : Paid F x P T) (r : Paid F x A₁ T)
    (j : Paid F x J T) (l : Paid F x L T) (a : Paid F x H₁ T) (d : Paid F x D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => contactList (W i) (P i) (A₁ i) (J i) (L i) (H₁ i) (D i)) T := by
  let f := fun i s y => offer (A₁ i) s (contactAt (W i) (P i) (J i) (y-L i))
  let u := fun i => (W i,P i,A₁ i,J i,L i,H₁ i,D i)
  apply (w.pair (p.pair (r.pair (j.pair (l.pair (a.pair d)))))).seq
  refine NR53.Tape.paid_fold (a:=u) (ids:=D) (z:=H₁) (f:=f) (U:=fun _ => 1) h
    (fun _ => le_rfl) Paid.input.snd.snd.snd.snd.snd.snd
    Paid.input.snd.snd.snd.snd.snd.fst (by simpa using b) ?_
  let X₀ := Queue F × Policy F × Mem ℕ × ℕ × ℕ × Inbox × Ids
  have v := Fixed.var (F:=F) (X:=X₀ × Inbox × ℕ)
  have t := v.fst.snd.snd.snd
  have e := fixed_contact v.fst.fst v.fst.snd.fst t.fst (v.snd.snd.dec t.snd.fst)
  exact (fixed_offer v.fst.snd.snd.fst v.snd.fst e).paid _ (fun _ => le_rfl)

end NR53.Reserve
