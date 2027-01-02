import NR53.ReserveInvite
import NR53.ReserveBeat
import NR53.ReserveCollected

/-! Probe previously posted contacts on admission. Only axes separated into light children require a temporary full list. Existing reservations suffice for old active and stationary axes. -/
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
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}

def indirect (c : Config F) (b : Mem Bool) (j : ℕ) :=
  decide (1 ≤ rateAt c.1 j) && !(b j)

def localQueue (w : Queue F) (c : Config F) (b : Mem Bool) (j : ℕ) : Queue F :=
  if b j then ((w.1.1,fan c.2.1 c.2.2.1 j w.1.2),w.2) else w

def localCost (c : Config F) (b : Mem Bool) (j : ℕ) :=
  if b j then count c.2.1 c.2.2.1 j else 0

def queryCharge (w : Queue F) (c : Config F) (b : Mem Bool) (j : ℕ) :=
  queryFee w c.2.2.2 j + 2 * localCost c b j

def entryAt (w : Queue F) (p : Policy F) (b : Mem Bool) (j : ℕ) : Reserve.Event :=
  if allowed p j && !(indirect p.1 b j) then
    heardEvent (localQueue w p.1 b j) p.1.2.2.2 j else (0,0,0)

def directPass (w : Queue F) (p : Policy F) (r : Mem ℕ) (b : Mem Bool) (d : Ids) :=
  deliver r silent d (entryAt w p b)

theorem local_data (w : Queue F) (c : Config F) (b : Mem Bool) (j : ℕ) :
    (localQueue w c b j).1.1 = w.1.1 := by
  unfold localQueue
  split <;> rfl

theorem local_growth (w : Queue F) (c : Config F) (b : Mem Bool) (j : ℕ) :
    More w.1.2 (localQueue w c b j).1.2 (2*localCost c b j) := by
  unfold localQueue localCost
  split
  · exact fan_more ..
  rw [mul_zero]
  exact .refl _

theorem local_bill (w : Queue F) (c : Config F) (b : Mem Bool) (j : ℕ) :
    queryFee (localQueue w c b j) c.2.2.2 j ≤ queryCharge w c b j := by
  have h := (local_growth w c b j).total {j+1}
  rw [sum_singleton,sum_singleton] at h
  unfold queryCharge queryFee
  omega

end

/-! The full-list test for a light child is paid from individual additions to a temporary index and individual reads of that index. -/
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
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}

theorem fixed_indirect (p : Fixed F c₂) (b : Fixed F b₁) (i : Fixed F i₁) :
    Fixed F (fun x => indirect (c₂ x) (b₁ x) (i₁ x)) :=
  ((Fixed.int 1).le (rate_cost p.fst i)).both (b.get i).neg

theorem paid_localQueue (w : Paid F x W T) (c : Paid F x C T) (b : Paid F x M₁ T)
    (a : Paid F x N T) (h : Budget T) (u : ∀ i, (localCost (C i) (M₁ i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => localQueue (W i) (C i) (M₁ i) (N i)) T := by
  have e := (b.pair a).thenFixed (Fixed.left.get Fixed.right) h
  apply Paid.split h e
  · let S := {i // M₁ i (N i) = true}
    let f := fun j : S => j.val
    have p := Fixed.var (F:=F) (X:=Config F × ℕ × Index)
    have q := ((c.pair (a.pair w.fst.snd)).pull f).seq
      (paid_fan p.fst.snd.fst p.fst.snd.snd.fst p.snd.fst p.snd.snd
        (fun i => h i) (fun i => by
          simpa only [localCost,ite_eq_left i.property] using u i.val))
    exact (((w.fst.fst.pull f).pair q).pair (w.snd.pull f)).congr fun i =>
      (ite_eq_left i.property).symm
  exact (w.pull Subtype.val).congr fun i => (ite_eq_right i.property).symm

theorem paid_entryAt (w : Paid F x W T) (p : Paid F x P T) (b : Paid F x M₁ T)
    (a : Paid F x N T) (u : ∀ i, (queryCharge (W i) (P i).1 (M₁ i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => entryAt (W i) (P i) (M₁ i) (N i)) T := by
  have h : Budget T := fun i => le_trans
    (by exact_mod_cast (show 1 ≤ queryCharge (W i) (P i).1 (M₁ i) (N i) by
      unfold queryCharge queryFee;omega)) (u i)
  have l := paid_localQueue w p.fst b a h (fun i =>
    le_trans (Nat.cast_le.mpr (show localCost (P i).1 (M₁ i) (N i) ≤
      queryCharge (W i) (P i).1 (M₁ i) (N i) by unfold queryCharge;omega)) (u i))
  have f := paid_heardEvent l p.fst.snd.snd.snd a
    (fun i => le_trans (Nat.cast_le.mpr (local_bill ..)) (u i))
  have y := (p.pair (b.pair a)).thenFixed ((fixed_allowed Fixed.left Fixed.right.snd).both
    (fixed_indirect Fixed.left.fst Fixed.right.fst Fixed.right.snd).neg) h
  exact (y.pair f).thenFixed (Fixed.left.branch Fixed.right
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)))) h

end

end NR53.Reserve
