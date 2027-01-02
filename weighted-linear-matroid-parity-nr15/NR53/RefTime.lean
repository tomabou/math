import NR53.ReserveRegroup
import NR53.ReserveOrdinal

/-! Read only the stored secondary index and coefficient per direction. Both the group minimum and the insertion set are computed with a single pass each. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
section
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
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}
variable {Cₐ : I → Rulebook F} {G₁ G₂ : I → Cursor F} {g₁ : X → Cursor F}
  {b₃ : X → Rulebook F}
variable {G₀ : I → Pane F}

theorem paid_groupStarts (c : Paid F x C T) (p : Paid F x G₀ T) (h : Budget T)
    (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => groupStarts (C i) (G₀ i) (C i).2.2.1) T := by
  apply (c.pair p).seq
  let Y := Config F × Pane F
  have a := (Fixed.var (F:=F) (X:=Y)).fst.snd.snd.fst
  have u := Fixed.var (F:=F) (X:=(Y × ℕ) × Mem ℕ)
  have j := mark_cost u.fst.fst.fst.fst u.fst.snd
  have r := u.fst.fst.snd.snd.snd.get u.fst.snd
  have y := (u.fst.fst.snd.snd.fst.get u.fst.snd).fst
  exact a.payScan (a.inc (.num 2)).empty
    ((y.both (r.lt (u.snd.get j))).branch (u.snd.put j r) u.snd) _ h e

theorem paid_otherUsed (n : Paid F x N T) (p : Paid F x G₀ T) (h : Budget T)
    (e : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => otherUsed (G₀ i) (N i)) T := by
  apply (n.pair p).seq
  have u := Fixed.var (F:=F) (X:=((ℕ × Pane F) × ℕ) × Mem Bool)
  have k := u.fst.fst.snd.snd.fst.get u.fst.snd
  have y := (k.fst.both (k.snd.fst.eq u.fst.snd).neg).both k.snd.snd.isZero.neg
  exact Fixed.left.payScan (Fixed.bit false).empty
    (y.branch (u.snd.put k.snd.fst (.bit true)) u.snd) _ h e

end

/-! Find the earliest primary or nonzero secondary use of each coordinate. The initial age ranking still uses the separate group table. -/
section
open Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {x : I → X} {p : Pane F} {c₀ : Config F} {C : I → Config F}
  {G₀ : I → Pane F}

def earlyPut (a : Mem ℕ) (j t : ℕ) :=
  if t < a j then store a j t else a

def touch (p : Pane F) (i : ℕ) (a : Mem ℕ) :=
  let e := p.2.1 i
  let r := p.2.2 i
  if e.1 then
    let b := earlyPut a i r
    if e.2.2 = 0 then b else earlyPut b e.2.1 r
  else a

def references (c : Config F) (p : Pane F) :=
  scan (fun _ => c.2.2.1 + 2) (touch p)

def refers (p : Pane F) (i j : ℕ) :=
  i = j ∨ ((p.2.1 i).2.2 ≠ 0 ∧ (p.2.1 i).2.1 = j)

theorem earlyPut_lt (a : Mem ℕ) :
    earlyPut a i t j < k ↔ a j < k ∨ t < k ∧ i = j := by
  by_cases h : i = j
  · subst j
    unfold earlyPut
    split
    · rw [store_same];omega
    · omega
  unfold earlyPut
  split
  · rw [store_other _ _ (Ne.symm h)];simp [h]
  simp [h]

theorem touch_lt (a : Mem ℕ) :
    touch p i a j < k ↔ a j < k ∨ (p.2.1 i).1 = true ∧ p.2.2 i < k ∧ refers p i j := by
  simp only [touch,refers]
  split_ifs <;> (try simp only [earlyPut_lt]) <;> tauto

theorem references_lt (h : k ≤ c₀.2.2.1+2) :
    references c₀ p m j < k ↔
      ∃ i < m, (p.2.1 i).1 = true ∧ p.2.2 i < k ∧ refers p i j := by
  induction m with
  | zero => simp [references,scan,Nat.not_lt.mpr h]
  | succ m ih =>
    change touch p m (references c₀ p m) j < k ↔ _
    rw [touch_lt,ih,Nat.exists_lt_succ_right]

end

end NR53.Reserve
