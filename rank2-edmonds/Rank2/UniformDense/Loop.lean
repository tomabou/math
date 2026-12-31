import Rank2.UniformDense.Tick

/-! Short-circuit search over a contiguous range. As in Fill the
current index advances by one while a countdown decrements. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}

/-- A step pays for test and branch (2), body call (4), tag read and
branch (2), and either the two counters and jump (3), or the return of
a found tag and its payload (3). An empty range pays for a final test,
branch, tag and return (4). -/
def looking (f : Fin n → Run (Option α)) (k r : ℕ) (h : k+r=n) (s z : ℕ) :
    Run (Option α) :=
  match r with
  | 0 => ⟨none,s+4,z⟩
  | r+1 =>
    let t := f ⟨k,by omega⟩
    let time := s+t.work+(2+4+2+3)
    let peak := max z t.peak
    match t.val with
    | some a => ⟨some a,time,peak⟩
    | none => looking f (k+1) r (by omega) time peak
termination_by structural r

/-- Two counter initializations and first jump. -/
def look (f : Fin n → Run (Option α)) : Run (Option α) :=
  looking f 0 n (Nat.zero_add n) 3 0

def lookW (n w : ℕ) := n*(w+11)+7

def Saw (P : α → Prop) (Q : Prop) : Option α → Prop
  | some y => P y
  | none => Q

variable {f f' : Fin n → Run (Option α)} {P : α → Prop} {Q : Fin n → Prop}

private theorem looking_ok (hf : ∀ i, Post (f i) w b (Saw P (Q i)))
    (k r : ℕ) (h : k+r=n) (s z : ℕ) (hz : z ≤ b) :
    Post (looking f k r h s z) (s+r*(w+11)+4) b (Saw P (∀ i : Fin n, k ≤ i.val → Q i)) := by
  induction r generalizing k s z with
  | zero =>
    rw [looking]
    exact ⟨fun i hi => False.elim (by omega),by simp,hz⟩
  | succ r ih =>
    let i : Fin n := ⟨k,by omega⟩
    have hv := (hf i).val
    have hw := (hf i).work
    have hp := max_le hz (hf i).peak
    rw [looking,Nat.succ_mul]
    cases e : (f i).val with
    | some a =>
      rw [e] at hv
      exact ⟨hv,by dsimp [i] at hw ⊢;omega,hp⟩
    | none =>
      rw [e] at hv
      have ht := ih (k+1) (by omega) (s+(f i).work+11) _ hp
      apply (ht.mono (by omega) le_rfl).imp
      rintro (_|a) ha
      · intro j hj
        by_cases he : j.val=k
        · have : j=i := Fin.ext he
          exact this.symm ▸ (show Q i from hv)
        exact ha j (by omega)
      exact ha

theorem look_ok (hf : ∀ i, Post (f i) w b (Saw P (Q i))) :
    Post (look f) (lookW n w) b (Saw P (∀ i, Q i)) := by
  apply ((looking_ok hf 0 n _ 3 0 (Nat.zero_le _)).mono (by unfold lookW;omega) le_rfl).imp
  rintro (_|a) ha
  · exact fun i => ha i (Nat.zero_le _)
  exact ha

private theorem looking_same (hf : ∀ i, Same (f i) (f' i))
    (k r : ℕ) (h : k+r=n) (s z z' : ℕ) :
    Same (looking f k r h s z) (looking f' k r h s z') := by
  induction r generalizing k s z z' with
  | zero =>
    rw [looking,looking]
    exact ⟨rfl,rfl⟩
  | succ r ih =>
    let i : Fin n := ⟨k,by omega⟩
    rw [looking,looking,(hf i).val,(hf i).work]
    cases (f' i).val with
    | none => exact ih (k+1) (by omega) _ _ _
    | some => exact ⟨rfl,rfl⟩

theorem look_same (hf : ∀ i, Same (f i) (f' i)) : Same (look f) (look f') :=
  looking_same hf 0 n _ _ _ _

end Rank2.UniformDense
