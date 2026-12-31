import NR53.ReserveEntryQuery

/-! An active axis in a bin is represented by the first new direction with nonzero projected coefficient. The search reads exactly the newly written portion of the log. -/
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
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}

abbrev Shifts (F : Type) := Mem (ℕ × F)

def axisAt (F : Type) [Field F] (j i : ℕ) : F := if i = j then 1 else 0

def liftedAt (s : Shifts F) (j i : ℕ) :=
  axisAt F j i + (s j).2 * axisAt F (s j).1 i

def effect (s : Shifts F) (o : Log F) (i j : ℕ) :=
  let p := (o.1.2.1 j).2
  liftedAt s j i - p.2 * liftedAt s p.1 i

def reaches (s : Shifts F) (o : Log F) (i t : ℕ) :=
  let j := o.2.1 t
  decide (stamp o.1 j = t) && !(decide (effect s o i (j-1) = 0))

def firstAfter (f : ℕ → Bool) (l : ℕ) :=
  scan 0 (fun k a => if decide (a = 0) && f (l+k) then l+k else a)

def keyFrom (c : Config F) (d : Ids) :=
  NR53.Tape.fold (fun a j => if oldAt c.1 j then j+1 else a) 0 d

def rename (c : Config F) (s : Shifts F) (o : Log F) (l : ℕ) (d : Ids) (r : Mem ℕ) :=
  let j := keyFrom c d
  if j = 0 then r else store r (j+1)
    (firstAfter (reaches s o (j-1)) l (o.2.2-l))

def emptyNames : Mem ℕ := store (fun _ => 0) 1 1

theorem first_after (f : ℕ → Bool) (a : 0 < l) (v : l ≤ t) (h : t < l+k)
    (e : f t = true) (r : ∀ j, l ≤ j → j < t → f j ≠ true) :
    firstAfter f l k = t := by
  have y (m : ℕ) (p : l+m ≤ t) : firstAfter f l m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (if decide (firstAfter f l m = 0) && f (l+m) then _ else firstAfter f l m) = 0
      simp [r (l+m) (by omega) (by omega),ih (by omega)]
  induction k with
  | zero => omega
  | succ k ih =>
    change (if decide (firstAfter f l k = 0) && f (l+k) then l+k else firstAfter f l k) = t
    rcases lt_or_eq_of_le (show t ≤ l+k by omega) with b|b
    · simp [ih b,show t ≠ 0 by omega]
    rw [y k b.ge,← b,e]
    simp

theorem key_spec (c : Config F) (d : Ids) :
    (keyFrom c d = 0 ∧ ∀ j, occurs d j → oldAt c.1 j ≠ true) ∨
    (∃ j, occurs d j ∧ oldAt c.1 j = true ∧ keyFrom c d = j+1) := by
  obtain ⟨m,v⟩ := d
  induction m with
  | zero => left;exact ⟨rfl,by simp [occurs]⟩
  | succ m ih =>
    have u : keyFrom c (m+1,v) = if oldAt c.1 (v m) then v m+1 else keyFrom c (m,v) := rfl
    rw [u]
    split
    next e => exact .inr ⟨v m,⟨m,Nat.lt_succ_self _,rfl⟩,e,rfl⟩
    next e =>
      rcases ih with ⟨y,p⟩|⟨j,⟨i,k,f⟩,h,a⟩
      · left
        refine ⟨y,?_⟩
        rintro _ ⟨i,k,rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ k) with b|rfl
        · exact p _ ⟨_,b,rfl⟩
        exact e
      exact .inr ⟨j,⟨i,Nat.lt_succ_of_lt k,f⟩,h,a⟩

end

/-! A projected coefficient is obtained from the two stored entries and their shifted contributions. The first nonzero time is found by scanning scalar tests in increasing order. -/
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
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}

theorem fixed_emptyNames : Fixed F (fun _ : X => emptyNames) :=
  (Fixed.num 0).empty.put (.num 1) (.num 1)

theorem fixed_axisAt (j : Fixed F j₁) (i : Fixed F i₁) :
    Fixed F (fun x => axisAt F (j₁ x) (i₁ x)) :=
  .by_test (i.eq j) (.lit 1) (.lit 0)

theorem fixed_lifted (s : Fixed F sₐ) (j : Fixed F j₁) (i : Fixed F i₁) :
    Fixed F (fun x => liftedAt (sₐ x) (j₁ x) (i₁ x)) :=
  (fixed_axisAt j i).add ((s.get j).snd.mul (fixed_axisAt (s.get j).fst i))

theorem fixed_reaches (s : Fixed F sₐ) (o : Fixed F o₁) (i : Fixed F i₁) (t : Fixed F k₁) :
    Fixed F (fun x => reaches (sₐ x) (o₁ x) (i₁ x) (k₁ x)) := by
  have v := o.snd.fst.get t
  have j := v.dec (.num 1)
  have b := (o.fst.snd.fst.get j).snd
  have e := (fixed_lifted s j i).sub (b.snd.mul (fixed_lifted s b.fst i))
  exact ((fixed_stamp o.fst v).eq t).both e.isZero.neg

theorem paid_firstAfter (s : Paid F x Sₐ T) (o : Paid F x O T)
    (i : Paid F x J T) (l : Paid F x L T) (h : Budget T)
    (b : ∀ j, (((O j).2.2-L j:ℕ):ℝ) ≤ T j) :
    Paid F x (fun j => firstAfter (reaches (Sₐ j) (O j) (J j)) (L j) ((O j).2.2-L j)) T := by
  apply (s.pair (o.pair (i.pair l))).seq
  let X₀ := Shifts F × Log F × ℕ × ℕ
  have v := Fixed.var (F:=F) (X:=X₀)
  have u := Fixed.var (F:=F) (X:=(X₀ × ℕ) × ℕ)
  have z := u.fst.fst
  have t := z.snd.snd.snd.inc u.fst.snd
  have d := (u.snd.eq (.num 0)).both
    (fixed_reaches z.fst z.snd.fst z.snd.snd.fst t)
  exact (v.snd.fst.snd.snd.dec v.snd.snd.snd).payScan (.num 0)
    (d.branch t u.snd) _ h b

theorem paid_keyFrom (c : Paid F x C T) (d : Paid F x D T) (h : Budget T)
    (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => keyFrom (C i) (D i)) T := by
  apply (c.pair d).seq
  let X₀ := Config F × Ids
  have v := Fixed.var (F:=F) (X:=X₀)
  have a := Fixed.var (F:=F) (X:=(X₀ × ℕ) × ℕ)
  have j := a.fst.fst.snd.snd.get a.fst.snd
  exact v.snd.fst.payScan (.num 0)
    ((fixed_oldAt a.fst.fst.fst.fst j).branch (j.inc (.num 1)) a.snd) _ h b

theorem paid_rename (c : Paid F x C T) (s : Paid F x Sₐ T) (o : Paid F x O T)
    (l : Paid F x L T) (d : Paid F x D T) (r : Paid F x A₁ T) (h : Budget T)
    (b : ∀ i, ((D i).1:ℝ) ≤ T i) (f : ∀ i, (((O i).2.2-L i:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => rename (C i) (Sₐ i) (O i) (L i) (D i) (A₁ i)) T := by
  have j := paid_keyFrom c d h b
  have z := paid_firstAfter s o (j.thenFixed (Fixed.var.dec (.num 1)) h) l h f
  exact (j.pair (r.pair z)).thenFixed
    (.by_test (Fixed.left.eq (.num 0)) Fixed.right.fst
      (Fixed.right.fst.put (Fixed.left.inc (.num 1)) Fixed.right.snd)) h

end

end NR53.Reserve
