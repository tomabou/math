import FastLDMI.Blocking.Pipe.FlushCount

/-! A lower invocation either detects the true first success or consumes an exact prefix and returns a smaller certified continuation. During an idle return the bill splits without any leakage. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

abbrev slack (L cap depth : ℕ) := depth * (cap + 2 * L)

def Detected (d : Engine I A S) (L cap depth : ℕ) (s : S) (xs us : List A)
    (win : Bool) (a : Bill I) (C : Finset I) :=
  win = true ∧ (∃ tail, us = xs ++ tail) ∧ ∃ t b n, d s us C t true b n ∧ a.columns ⊆ b.columns ∧
    b.gas L C ≤ a.gas L C + slack L cap depth

def Pending (tr : Pure I A S) (d : Engine I A S) (s : S) (xs us : List A)
    (win : Bool) (a : Bill I) (C : Finset I) :=
  ∃ t b n rem e, d s us C t false b n ∧
    xs = us ++ rem ∧ a = b.join e ∧ tr t rem win e ∧ (win = true → rem ≠ []) ∧ (rem = [] → e = .empty)

def Result (tr : Pure I A S) (d : Engine I A S) (L cap depth : ℕ)
    (s : S) (xs us : List A) (win : Bool) (a : Bill I) (C : Finset I) :=
  Detected d L cap depth s xs us win a C ∨ Pending tr d s xs us win a C

def Covers (tr : Pure I A S) (d : Engine I A S) (L cap depth : ℕ) :=
  ∀ ⦃s xs win a us⦄, tr s xs win a → Fits win xs us →
    ∀ C, Result tr d L cap depth s xs us win a C

theorem Covers.endpoint (L cap : ℕ) :
    Covers (EndTrace (I:=I)) EndDrive L cap 0 := by
  intro s xs win a us z q C
  cases z with
  | cold =>
    obtain rfl := q.empty rfl
    exact .inr ⟨_,_,_,[],_,.empty,rfl,(Bill.empty_join _).symm,.cold,by simp,by simp⟩
  | hot =>
    cases us with
    | nil => exact .inr ⟨_,_,_,[()],_,.empty,rfl,(Bill.empty_join _).symm,.hot,by simp,by simp⟩
    | cons _ ys => exact .inl ⟨rfl,⟨ys,rfl⟩,_,_,_,.report,Subset.refl _,by simp⟩

end FastLDMI.Blocking.Route.Pipe.Spool
