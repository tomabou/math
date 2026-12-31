import Rank2.Internal.PeelMove

/-! The cursor initially enumerates all columns and then all rows.
The cursor pauses only at an immediate removal. -/
set_option autoImplicit false
namespace Rank2.Peel.State
variable {n : ℕ} {G : Graph n} {x : State n} {σ : Map n} {i j r o : Fin n} {b : ℕ}

def addr (o : Fin n) (k : ℕ) := if hk : k < n then ⟨k,hk⟩ else o

theorem addr_eq {k : ℕ} (h : k = i.val) (o : Fin n) : addr o k = i := by
  subst k; simp [addr]

def skip (x : State n) : State n := {x with time := x.time+1}

def force (G : Graph n) (o : Fin n) (x : State n) (i : Fin n) (b : ℕ) :=
  commit G x i (addr o (x.lane.total G i)) b

def column (G : Graph n) (o : Fin n) (x : State n) :=
  let i := addr o x.time
  if x.lane.Forced G i then force G o x i (x.time+1) else skip x

def row (G : Graph n) (o : Fin n) (x : State n) :=
  let r := addr o (x.time-n)
  if x.lane.rows r then commit G x (G.left r) r (x.time+1) else skip x

def advance (G : Graph n) (o : Fin n) (x : State n) :=
  if x.busy then force G o x x.pos x.time
  else if n ≤ x.time then row G o x else column G o x

def Progress (G : Graph n) (x y : State n) :=
  Valid G y ∧ (x.time + y.lane.size) + 1 ≤ y.time + x.lane.size

theorem progress_commit (h : x.lane.Extends G σ) (hi : x.lane.cols i = true)
    (hb : x.time ≤ b) (hc : ∀ j : Fin n, j.val < b → x.lane.Forced G j → j = i)
    (hr : ∀ a : Fin n, n+a.val < b → a ≠ σ i → x.lane.rows a = false) :
    Progress G x (commit G x i (σ i) b) := by
  refine ⟨commit_ok h hc hr,?_⟩
  have ht := Lane.size_drop ((h.alive i).trans hi) i
  change x.time+(x.lane.drop i (σ i)).size+1 ≤ b+x.lane.size
  omega

theorem Valid.progress_force (h : Valid G x) (o : Fin n) (hi : x.lane.Forced G i)
    (hb : x.time ≤ b) (hc : ∀ j : Fin n, j.val < b → x.lane.Forced G j → j = i)
    (hr : ∀ a : Fin n, n+a.val < b → x.lane.rows a = false) :
    Progress G x (force G o x i b) := by
  obtain ⟨σ,hs⟩ := h.possible
  rw [force,addr_eq (hs.unique hi.1 hi.2)]
  exact progress_commit hs hi.1 hb hc (fun a ha _ => hr a ha)

theorem Valid.idle (h : Valid G x) (he : x.busy ≠ true) {j : Fin n}
    (hj : j.val < x.time) : ¬x.lane.Forced G j :=
  fun hf => he (h.scanned j hj hf).1

theorem Valid.progress_skip (h : Valid G x) (he : x.busy ≠ true)
    (hc : ∀ a : Fin n, x.time = a.val → ¬x.lane.Forced G a)
    (hr : ∀ a : Fin n, x.time = n+a.val → x.lane.rows a = false) :
    Progress G x (skip x) := by
  refine ⟨⟨h.possible,?_,h.forced,?_⟩,by simp [skip];omega⟩
  · intro j hj hf
    change j.val < x.time+1 at hj
    exact False.elim (if hk : j.val < x.time then h.idle he hk hf else hc j (by omega) hf)
  intro a ha
  change n+a.val < x.time+1 at ha
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hk|hk
  · exact h.closed a hk
  · exact hr a hk.symm

theorem Valid.progress_column (h : Valid G x) (o : Fin n) (he : x.busy ≠ true)
    (hn : x.time < n) : Progress G x (column G o x) := by
  unfold column
  dsimp only
  split
  · next hi =>
    apply h.progress_force o hi (by omega)
    · intro j hj hf
      have hne : ¬ j.val < x.time := fun hk => h.idle he hk hf
      exact (addr_eq (by omega : x.time = j.val) o).symm
    intro a ha
    omega
  next hi =>
    refine h.progress_skip he (fun a ha => ?_) (by intros;omega)
    rwa [addr_eq ha] at hi

theorem Valid.progress_row (h : Valid G x) (o : Fin n) (he : x.busy ≠ true)
    (hn : n ≤ x.time) : Progress G x (row G o x) := by
  let r := addr o (x.time-n)
  have ready : x.lane.Ready G := fun i hi hd =>
    h.idle he (i.isLt.trans_le hn) ⟨hi,hd⟩
  have here {i : Fin n} (hi : x.time = n+i.val) : r = i :=
    addr_eq (by omega) _
  change Progress _ _ (if x.lane.rows r then _ else _)
  split
  · next hr =>
    obtain ⟨σ,hs,hσ⟩ := h.possible.free ready hr
    have ht : x.lane.cols (G.left r) = true := by rw [← hs.alive,hσ,hr]
    have hc : ∀ i : Fin n, i.val < x.time+1 → x.lane.Forced G i → i = G.left r :=
      fun i _ hi => False.elim (ready i hi.1 hi.2)
    have hk : ∀ a : Fin n, n+a.val < x.time+1 → a ≠ σ (G.left r) →
        x.lane.rows a = false := by
      intro a ha hne
      exact h.closed _ (lt_of_le_of_ne (Nat.le_of_lt_succ ha)
        (fun h₀ => hne ((here h₀.symm).symm.trans hσ.symm)))
    simpa only [hσ] using progress_commit hs ht (Nat.le_succ _) hc hk
  next hr =>
    refine h.progress_skip he (by intros;omega) ?_
    intro a ha
    rw [← here ha]
    exact Bool.not_eq_true _ ▸ hr

theorem Valid.progress (h : Valid G x) (o : Fin n) : Progress G x (advance G o x) := by
  rw [advance]
  split
  · next e =>
    exact h.progress_force o (h.forced e) le_rfl (fun j hj hf => (h.scanned j hj hf).2) h.closed
  next e =>
    split
    · next ht => exact h.progress_row o e ht
    next ht => exact h.progress_column o e (by omega)

end Rank2.Peel.State
