import NR53.ReserveExpand
import NR53.ReserveReportCost

/-! An exact accounting identity for a pop. One unit pays for each item and two units are reserved for each member of an unscanned bucket. -/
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

def unscanned (B : Bins) (n : ℕ) (y : Mem Bool) :=
  ∑ j ∈ range n, if y j then 0 else (B j).1

def backlog (B : Bins) (n : ℕ) (a : Agenda) :=
  a.1.1 + 2*unscanned B n a.2

theorem unscanned_le (y : Mem Bool) (X₀ : Data F) :
    unscanned (groups X₀) X₀.1.1 y ≤ X₀.1.1 := by
  apply le_trans _ (bins_volume X₀.2.1 X₀.1.1 (range X₀.1.1))
  exact sum_le_sum fun _ _ => by split <;> [exact Nat.zero_le _;exact le_rfl]

theorem unscanned_update (m : j < n) (e : Y₀ j = false) :
    unscanned B₀ n (store Y₀ j true) + (B₀ j).1 = unscanned B₀ n Y₀ := by
  have v : (B₀ j).1 = ∑ i ∈ range n, if i = j then (B₀ j).1 else 0 := by simp [m]
  unfold unscanned
  rw [v,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases b : i = j
  · subst i; simp only [store_same,e,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
  simp [store_other _ _ b,b]

theorem balance (m : Implements R z₀ k v) :
    unscanned B₀ n (expand B₀ z₀ k a₀).2 + added B₀ z₀ k a₀ = unscanned B₀ n a₀.2 := by
  unfold expand added
  split
  next l =>
    obtain ⟨i,u,_,e⟩ := (grow_iff m).mp l
    rw [u,room,m.writes.data.hub]
    exact unscanned_update (R.hub _).isLt e
  rfl

theorem backlog_step (m : Implements R z₀ k v) (h : 0 < a₀.1.1) :
    backlog B₀ n (expand B₀ z₀ k a₀) + (added B₀ z₀ k a₀ + 1) =
    backlog B₀ n a₀ := by
  have u := balance (B₀:=B₀) (a₀:=a₀) m
  have t := expand_size (B₀:=B₀) (z₀:=z₀) (k:=k) h
  unfold backlog
  omega

/-! One iteration tests the top name, expands its original part when due, and either processes the candidate or discards the stale item. -/
section
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}

abbrev Queue (F : Type) := Station F × Agenda
abbrev Policy (F : Type) := Config F × Bins × Mem Bool

def target (w : Queue F) := peek w.2.1
def permit (w : Queue F) (p : Policy F) :=
  let i := target w
  decide (i < axisCount w.1.1) && p.2.2 i && candidate w.1.1 p.1.2.2.2 i

def rest (w : Queue F) (p : Policy F) :=
  expand p.2.1 w.1.1 p.1.2.2.2 w.2

def popFee (w : Queue F) (p : Policy F) :=
  (added p.2.1 w.1.1 p.1.2.2.2 w.2 + 1)*(p.1.2.2.2+1)

def Replied (c : Config F) (s : Station F) (i : ℕ) (d : Ids)
    (s' : Station F) (e : Ids) (t : ℕ) : Prop :=
  s'.2 = allowEntry c s.2 i ∧ Broadcast s'.2 c.2.2.2 i s.1 s'.1 t d e

inductive Choose (p : Policy F) (w : Queue F) : Queue F → ℕ → Prop where
  | discard : permit w p = false → Choose p w (w.1,rest w p) (popFee w p)
  | send {s : Station F} {e : Ids} {t : ℕ} : permit w p = true →
      Replied p.1 w.1 (target w) (rest w p).1 s e t →
      Choose p w (s,e,(rest w p).2) (popFee w p + receipt p.1 s (target w) t)

variable {w₀ w₁ : Queue F} {p₀ : Policy F}

theorem Choose.lower (e : Choose p₀ w₀ w₁ t) : popFee w₀ p₀ ≤ t := by
  cases e
  · exact le_rfl
  · exact Nat.le_add_right ..

theorem Choose.positive (e : Choose p₀ w₀ w₁ t) : 1 ≤ t :=
  le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) e.lower

theorem Replied.size (e : Replied c₀ s₁ i d₁ s₂ d₂ t) :
    d₂.1 ≤ d₁.1 + 4*receipt c₀ s₂ i t :=
  e.2.bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_left ..)) _)

end

end

/-! A stale candidate is rejected with a single lookup, a few scalar tests and one read from the grant table. -/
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

theorem paid_candidate (z : Paid F x Z T) (u : Paid F x K T)
    (a : Paid F x N T) (t₀ : Budget T) (e : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => candidate (Z i) (K i) (N i)) T := by
  have h := paid_card z u a t₀ e
  have v := Fixed.var (F:=F) (X:=Office F × ℕ × Header)
  have r := v.snd.snd
  have i := v.snd.fst
  have q := (r.snd.fst.eq (.num 0)).neg.both (r.snd.snd.branch
    (i.eq r.fst).neg (i.eq (fixed_room v.fst i)))
  exact (z.pair (a.pair h)).thenFixed (q.both
    (v.fst.fst.fst.snd.fst.get i).fst.neg) t₀

theorem fixed_target (d : Fixed F w₂) : Fixed F (fun i => target (w₂ i)) :=
  fixed_peek d.snd.fst

theorem paid_permit (p : Paid F x P T) (w : Paid F x W T)
    (b : ∀ i, (popFee (W i) (P i):ℝ) ≤ T i) :
    Paid F x (fun i => permit (W i) (P i)) T := by
  have g (i) : (P i).1.2.2.2 + 1 ≤ popFee (W i) (P i) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have t₀ : Budget T := fun i => le_trans
    (by exact_mod_cast Nat.le_trans (Nat.succ_pos _) (g i)) (b i)
  have j := w.thenFixed (fixed_target Fixed.var) t₀
  have c := paid_candidate w.fst.fst p.fst.snd.snd.snd j t₀
    (fun i => (Nat.cast_le.mpr ((Nat.le_succ _).trans (g i))).trans (b i))
  have v := Fixed.var (F:=F) (X:=Office F × Mem Bool × ℕ × Bool)
  have d := v.snd.snd.fst
  exact (w.fst.fst.pair (p.snd.snd.pair (j.pair c))).thenFixed
    (((d.lt v.fst.fst.fst.fst.fst.fst).both (v.snd.fst.get d)).both v.snd.snd.snd) t₀

end

end NR53.Reserve
