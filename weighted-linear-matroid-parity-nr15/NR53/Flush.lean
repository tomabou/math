import NR53.SingleStep

/-! Prefix of one pass over the real pairs, with a running limit
on the number of successes. An exhausted limit stops further work. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
open scoped symmDiff
variable [DecidableEq F] {x : Input F} {u v : Answer}
variable {H P j : ℕ}

section

abbrev Batch (F : Type) := ℕ × Answer × Local F

def pending (d : Batch F) := subtotal d.2.2.2
def current (d : Batch F) := d.2.2.1
def saved (d : Batch F) := d.2.1

def addOne (r : ℕ) (d : Batch F) (j : ℕ) : Batch F :=
  let z := test r d.2.2 j
  (d.1+bump d.2.2 z,saved d,z)

def attempt (r H : ℕ) (d : Batch F) (j : ℕ) :=
  if d.1 < H then addOne r d j else d

def Done (x : Input F) (u : Answer) (j : ℕ) :=
  ∀ i : Fin x.pairs, i.val < j → Blocked x.matrix (pairsAt x u) i

structure Prefix (x : Input F) (u : Answer) (H j : ℕ) (d : Batch F) : Prop where
  valid : TrueAt x d.2.2
  chain : ∃ q, Path x.matrix (pairsAt x u) (unitsAt x u) (pairsAt x (current d))
    (unitsAt x (current d)) q ∧ (∀ w ∈ q, w.card = 1) ∧ q.length = d.1
  budget : d.1 ≤ H
  closed : d.1 < H → Done x (current d) j
  anchor : Valid (x,saved d)
  chosen : pairsAt x (saved d) ⊆ pairsAt x (current d)
  units : unitsAt x (current d) ⊆ unitsAt x (saved d)
  tally : 2*((pairsAt x (current d)).card - (pairsAt x (saved d)).card) = pending d

variable {d : Batch F}

omit [DecidableEq F] in
theorem Prefix.passage (a : Prefix x u H j d) : Swap.Passage x (saved d) (current d) (pending d) := by
  refine ⟨a.anchor,a.valid.valid,a.units,?_⟩
  rw [card_sdiff_of_subset a.chosen]; exact a.tally

theorem Prefix.accepts (a : Prefix x u H j d) (h : d.1 < H) (q : j < x.pairs) :
    Prefix x u H (j+1) (addOne x.rows d j) := by
  let i : Fin x.pairs := ⟨j,q⟩
  let z := test x.rows d.2.2 j
  have w : Single x d.2.2 z i := single a.valid i
  obtain ⟨g,l,k⟩ := w.facts a.valid
  have r : bump d.2.2 z ≤ 1 := by unfold bump;split <;> omega
  refine ⟨w.valid,?_,?_,?_,a.anchor,a.chosen.trans g,l.trans a.units,?_⟩
  · obtain ⟨Q,t,s,b⟩ := a.chain
    change ∃ R, Path x.matrix _ _ (pairsAt x z.1) (unitsAt x z.1) R ∧
      (∀ m ∈ R, m.card = 1) ∧ R.length = d.1 + bump d.2.2 z
    rcases w.update with e|⟨m,_,y⟩
    · rw [e];exact ⟨Q,t,s,by simp [bump,b]⟩
    · refine ⟨_,t.step y,?_,by simp [m,b]⟩
      intro U e
      rcases List.mem_cons.mp e with rfl|e
      · have b0 : Completed x.matrix (pairsAt x d.2.2.1) (unitsAt x d.2.2.1) := a.valid.valid
        rw [card_diff,current,(y.length b0).1,sdiff_eq_empty_iff_subset.mpr g,card_empty]
      exact s U e
  · change d.1 + bump d.2.2 z ≤ H;omega
  · intro _ y e
    by_cases n : y.val = j
    · have f : y = i := Fin.ext n
      rw [f];exact w.blocked
    exact (a.closed h y (by omega)).inherited g
  · have t : 2*((pairsAt x d.2.2.1).card - (pairsAt x d.2.1).card) = subtotal d.2.2.2 := a.tally
    have f : (pairsAt x d.2.1).card ≤ (pairsAt x d.2.2.1).card := card_le_card a.chosen
    change 2*((pairsAt x z.1).card - (pairsAt x d.2.1).card) = subtotal z.2
    rw [w.diff,k];omega

theorem Prefix.attempted (a : Prefix x u H j d) (q : j < x.pairs) :
    Prefix x u H (j+1) (attempt x.rows H d j) := by
  unfold attempt
  split
  · exact a.accepts ‹_› q
  · exact {a with closed := fun e => (‹¬d.1 < H› e).elim}

end

/-! Accumulate at most P pairs before writing a new full chart.
A flush consumes exactly 2P pending pivots and the uncharged final
fragment stays in the log. -/
section
variable {d : Batch F}

def freshBatch (x : Input F) (u : Answer) (m : ℕ) : Batch F :=
  (m,u,u,start x u)

def flush (x : Input F) (P : ℕ) (d : Batch F) : Batch F :=
  if 2*P ≤ pending d then freshBatch x (current d) d.1 else d

def round (x : Input F) (P H j : ℕ) (d : Batch F) :=
  flush x P (attempt x.rows H d j)

def sweep (x : Input F) (u : Answer) (P H : ℕ) := scan (freshBatch x u 0) (round x P H)

def reserve (H : ℕ) (d : Batch F) := 2*(H-d.1) + pending d

structure Running (x : Input F) (u : Answer) (P H j : ℕ) (d : Batch F) : Prop
    extends Prefix x u H j d where
  short : pending d < 2*P

theorem init (v : Valid (x,u)) (p : 0 < P) (H : ℕ) :
    Running x u P H 0 (freshBatch x u 0) := by
  refine ⟨⟨start_ok v,⟨[],.start v,by simp,rfl⟩,Nat.zero_le _,?_,v,subset_rfl,subset_rfl,?_⟩,?_⟩
  · intro _ _ h;omega
  · change 2*((pairsAt x u).card - (pairsAt x u).card) = 0
    simp
  · change 0 < 2*P;omega

theorem Prefix.flushed (a : Prefix x u H j d) (p : 0 < P) :
    Running x u P H j (flush x P d) := by
  unfold flush
  split
  · have h := a.valid.valid
    refine ⟨⟨start_ok h,a.chain,a.budget,a.closed,h,subset_rfl,subset_rfl,?_⟩,?_⟩
    · change 2*((pairsAt x (current d)).card - (pairsAt x (current d)).card) = 0
      simp
    · change 0 < 2*P;omega
  · exact ⟨a,Nat.lt_of_not_ge ‹_›⟩

theorem pass (v : Valid (x,u)) (p : 0 < P) (H : ℕ) (h : j ≤ x.pairs) :
    Running x u P H j (sweep x u P H j) := by
  induction j with
  | zero => exact init v p H
  | succ j ih =>
    exact ((ih (by omega)).toPrefix.attempted h).flushed p

theorem Running.diff (a : Running x u P H j d) (h : j < x.pairs) :
    let b := attempt x.rows H d j
    pending b ≤ 2*P ∧ reserve H b = reserve H d := by
  have k := a.budget
  have l : 2*((pairsAt x (current d)).card - (pairsAt x (saved d)).card) = pending d := a.tally
  have f := a.short
  unfold attempt at *
  split
  · rename_i q
    have e := single a.valid (⟨j,h⟩ : Fin x.pairs)
    let z := test x.rows d.2.2 j
    have t : bump d.2.2 z ≤ 1 := by unfold bump;split <;> omega
    have y : pending (addOne x.rows d j) = pending d + 2*bump d.2.2 z := e.diff
    have m : d.1 + bump d.2.2 z ≤ H := by omega
    dsimp only [reserve]
    rw [y]
    change _ ∧ 2*(H-(d.1+bump d.2.2 z)) + _ = _
    omega
  · dsimp only;exact ⟨f.le,rfl⟩

theorem Running.charge (a : Running x u P H j d) (h : j < x.pairs) :
    (if 2*P ≤ pending (attempt x.rows H d j) then 2*P else 0) +
        reserve H (round x P H j d) = reserve H d := by
  obtain ⟨t,z⟩ := a.diff h
  rw [← z,round,flush]
  split
  · change 2*P + (2*(H - (attempt x.rows H d j).1)+0) =
      2*(H - (attempt x.rows H d j).1)+pending (attempt x.rows H d j)
    omega
  · simp

end

end NR53.Ordinary.Greedy
