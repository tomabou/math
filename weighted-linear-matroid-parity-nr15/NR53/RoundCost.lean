import NR53.HIStay
import NR53.WallOpen
import NR53.HIShortest

/-! Before the first successful round, every recorded prefix ends at
a genuine round boundary of the prescribed search. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}

section

def Clear (M : Three.Data J S F) (N k : ℕ) :=
  full M N k = .done (full M N k).state

theorem Clear.next (e : Clear M N k) :
    (cfg J S N).model.round k (full M N k).state = full M N (k+1) := by
  have eq : full M N (k+1) =
      (full M N k).next ((cfg J S N).model.round k) := rfl
  rw [eq]
  conv => rhs; rw [show full M N k = _ from e]
  rfl

theorem Clear.ready_at (cap : 2*p ≤ N) (e : Clear M N k) :
    (cfg J S N).model.Ready (workset M N) k (full M N k).state := by
  have q : Ensures ((cfg J S N).model.Ready (workset M N) k)
      ((cfg J S N).model.Hit (workset M N)) (full M N k) :=
    (stay M cap).paths.updates.law.rounds_spec (begins M N) (ready M cap).fits _
  rw [show full M N k = _ from e] at q
  exact q

variable {z : Ordinary.State F} {d : ℕ}
abbrev reserve (z : Ordinary.State F) := 2*z.1.pairs+z.1.rows
abbrev frameAt (z : Ordinary.State F) (k : ℕ) :=
  (full (initial z) (reserve z) k).state

theorem clear_at (h : Tall z d) (hk : k ≤ d/2) :
    Clear (initial z) (reserve z) k := by
  have cap := Nat.le_add_right (2*z.1.pairs) z.1.rows
  have g := (UMP.Stored.unpack_pack (initial z)).trans (initial_eq h.valid)
  have b := completed.mp h.valid
  have rd := Ladder.Bands.ready (a := d/2) h.valid (by rw [h.odd];exact h.low)
  unfold Clear
  rw [← equal_schedule (initial z) cap]
  cases eq : (schedule (UMP.Stored.pack (initial z)) (2*z.1.pairs+z.1.rows) k).1 with
  | done => rfl
  | hit t j x y =>
    obtain ⟨sh,_⟩ := Carry.schedule_hit b g cap eq
    rw [schedule_normal b g] at eq
    have hs := (Coord.independent b _).mpr b.independent
    have len : UMP.distance (z.1.decode z.2.1) (project (z.1.decode z.2.1) t x y) =
      2*j+1 := (hit_shape hs cap eq).2
    have lt := (hit_ready hs cap eq).1
    have l := rd.2 _ sh.1
    rw [len] at l
    omega

omit [DecidableEq F] in
theorem cutoff (h : Tall z d) : d/2+1 ≤ z.1.rows/2 := by
  obtain ⟨_,_,g,len⟩ := h.hit
  have l := UMP.Gain.le_rank (independent.mp h.valid.free) (gain h.valid g)
  change distance _ _ + 1 ≤ _ at l
  rw [len] at l
  have := h.odd
  omega

end

/-! Keep one handle per round, including the successful round. The
last handle refers to the very chart and disjoint sets on which the hit occurred. -/
section
variable {z : Ordinary.State F} {d : ℕ}

section

abbrev Panel (F : Type) := Desk (Frame F)
abbrev Reels (F : Type) := Panel F × Mem (Panel F)

structure Simulation (F : Type) [Field F] [DecidableEq F] where
  cells : Cells F (ExtraData (Frame F))
  ok : ∀ z, Valid z → drives cells z (viewer z)

theorem simulated (F : Type) [Field F] [DecidableEq F] : Nonempty (Simulation F) := by
  obtain ⟨c,w⟩ := engine F
  exact ⟨c,fun z h => w (initial z) (Nat.le_add_right _ _) h.2⟩

namespace Simulation
variable (c : Simulation F)

def settings (r p : ℕ) := dims p r (r/2)

def update (r p k : ℕ) (w : Panel F) :=
  c.cells.round.code.run ((settings r p,k),w)

def viewAt (z : Ordinary.State F) :=
  scan (loadDesk z) (fun j w => (c.update z.1.rows z.1.pairs j w).1)

def saved (z : Ordinary.State F) (k : ℕ) : Reels F :=
  (c.viewAt z k,tab (loadDesk z) k fun j => c.viewAt z (j+1))

def reflects (z : Ordinary.State F) (k : ℕ) :=
  (viewer z).task.Represents (full (initial z) (reserve z) k) (c.viewAt z k)

def rate (z : Ordinary.State F) (k : ℕ) :=
  (viewer z).task.cost (frameAt z k) (frameAt z (k+1))
    (across (2*z.1.pairs) z.1.rows (frameAt z (k+1)).vl.size k)

theorem charged_step (h : Tall z d) (q : k < d/2+1) (ok : c.reflects z k) :
    c.reflects z (k+1) ∧
    (viewer z).task.After (frameAt z k) (frameAt z (k+1)) ∧
    (c.update z.1.rows z.1.pairs k (c.viewAt z k)).2 ≤ c.cells.round.factor * rate z k := by
  have a := clear_at h (Nat.le_of_lt_succ q)
  have pre : (viewer z).task.current (frameAt z k) (c.viewAt z k) := by
    unfold reflects at ok
    rw [show full _ _ _ = _ from a] at ok
    exact ok
  have r := (c.ok z h.valid).round (a.ready_at (Nat.le_add_right _ _))
    (q.trans_le (cutoff h)) _ pre
  have u : ((cfg (z.1.decode z.2.1) (singles z) (reserve z)).model (F := F)).inputs =
      2*z.1.pairs := input_size
  rw [a.next,header_eq,u] at r
  exact r

theorem views (h : Tall z d) (q : k ≤ d/2+1) : c.reflects z k := by
  induction k with
  | zero => exact loaded h.valid
  | succ k ih =>
    exact (c.charged_step h q (ih (by omega))).1

theorem displays (h : Tall z d) (q : k ≤ d/2+1) :
    Displays (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z)
      (frameAt z k) (c.viewAt z k).2.2.2.2 :=
  (viewer z).state (c.views h q)

theorem stored (h : Tall z d) (q : k ≤ d/2) :
    Displays (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z)
      (frameAt z (k+1)) ((c.saved z (d/2+1)).2 k).2.2.2.2 := by
  simp only [saved,tab_in _ _ (Nat.lt_succ_of_le q)]
  exact c.displays h (by omega)

end Simulation

end

/-! Summing the actual round charges at the final bucket lengths.
Both the slot sizes and the accumulated account are monotone. -/
namespace Simulation
variable (c : Simulation F)

section

theorem prefix_bill (x : Ordinary.State F) (v : Valid x) (j : ℕ) :
    (viewer x).rate*(9*x.1.rows*(x.1.rows+2*x.1.pairs)) +
      (viewer x).account (frameAt x j) ≤ 15*prepTime x.1 := by
  let r := x.1.rows
  let p := x.1.pairs
  let N := room x.1
  let d := depth p r N
  let J := x.1.decode x.2.1
  let S := singles x
  let t := (full (initial x) N j).state
  have h : spent r (span p r N) (cfg J S N) t ≤
      (r+1)*span p r N + (span p r N+1)*r :=
    final_spent (initial x) (Nat.le_add_right _ _) v.2 _
  have k : span p r N = 3*(r+2*p)+2 := by
    change 2*p+r+2*(2*p+r+1) = _
    ring
  change d*(9*r*(r+2*p)) + d*spent r (span p r N) (cfg J S N) t ≤
    15*((r+1)*(r+2*p+1)*d)
  rw [← mul_add,show 15*((r+1)*(r+2*p+1)*d) = d*(15*((r+1)*(r+2*p+1))) by ring]
  apply Nat.mul_le_mul_left
  refine le_trans (Nat.add_le_add_left h _) ?_
  rw [k]
  nlinarith

theorem rate_pos (z : Ordinary.State F) (k : ℕ) : 1 ≤ rate z k :=
  Task.positive _ _ _ (by unfold across;omega)

include c in
theorem aggregate (h : Tall z d) (q : k ≤ d/2+1) :
    (∑ j ∈ range k, rate z j) ≤
      (viewer z).rate*(∑ j ∈ range k,
        across (2*z.1.pairs) z.1.rows (frameAt z k).vl.size j) +
        (viewer z).account (frameAt z k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨_,⟨s,u⟩,_⟩ := c.charged_step h q (c.views h (by omega))
    have m : (∑ j ∈ range k,across (2*z.1.pairs) z.1.rows (frameAt z k).vl.size j) ≤
        ∑ j ∈ range k,across (2*z.1.pairs) z.1.rows (frameAt z (k+1)).vl.size j :=
      sum_le_sum (fun _ _ => across_mono s _ _ _)
    specialize ih (by omega)
    rw [sum_range_succ,sum_range_succ,Nat.mul_add]
    have b := Nat.mul_le_mul_left (viewer z).rate m
    unfold rate Task.cost at *
    change (viewer z).account _ ≤ (viewer z).account _ at u
    simp only [View.task] at *
    omega

include c in
theorem sum_bound (h : Tall z d) :
    (∑ j ∈ range (d/2+1),rate z j) ≤ 15*prepTime z.1 := by
  have b := scan_budget (initial z) (Nat.le_add_right _ z.1.rows) (d/2+1) h.valid.2 h.pos
    ((cutoff h).trans (Nat.div_le_self _ _))
  unfold effort at b
  exact (c.aggregate h le_rfl).trans
    ((Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans b)) le_rfl).trans (prefix_bill z h.valid (d/2+1)))

end

/-! Compile the snapshot array by writing one handle on each charged
iteration. Every entry is a prefix of the very same search. -/
section
variable {I : Type*}

theorem paid_next (x : I → Ordinary.State F) (k : I → ℕ)
    (pr : ∀ i, ∃ d, Tall (x i) d ∧ k i < d/2+1) :
    Paid F (fun i => (((Route.entry (x i), k i), c.saved (x i) (k i))))
      (fun i => c.saved (x i) (k i+1)) (fun i => rate (x i) (k i)) := by
  let T : I → ℝ := fun i => rate (x i) (k i)
  have ht : Budget T := fun i => by unfold T;exact_mod_cast rate_pos (x i) (k i)
  have v := Paid.input (F := F) (T := T)
    (a := fun i => ((Route.entry (x i), k i), c.saved (x i) (k i)))
  have q := Fixed.var (F := F) (X := ℕ × ℕ)
  have a := v.fst.fst.fst.fst.fst.thenFixed
    ((q.pair (q.fst.quot (.num 2))).seq dims_fixed) ht
  have m := (a.pair v.fst.snd).pair v.snd.fst
  have paid : Paid F (fun i => ((Route.entry (x i), k i), c.saved (x i) (k i)))
      (fun i => c.viewAt (x i) (k i+1)) T := by
    apply m.seq
    refine ⟨c.cells.round.code,c.cells.round.factor,fun i => ⟨rfl,?_⟩⟩
    obtain ⟨d,h,w⟩ := pr i
    have u := (c.charged_step h w (c.views h (Nat.le_of_lt w))).2.2
    unfold T
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr u
  have b := Fixed.var (F := F) (X := (Mem (Panel F) × ℕ) × Panel F)
  have r := ((v.snd.snd.pair v.fst.snd).pair paid).thenFixed
    (b.fst.fst.put b.fst.snd b.snd) ht
  apply (paid.pair r).congr
  intro i
  simp only [saved,tab_succ]

theorem paid_saved (x : I → Ordinary.State F) (d : I → ℕ)
    (h : ∀ i, Tall (x i) (d i)) :
    Paid F (fun i => (Route.entry (x i),d i)) (fun i => c.saved (x i) (d i/2+1))
      (fun i => runTime (x i).1) := by
  let n := fun i => d i/2+1
  let U : I → ℕ → ℝ := fun i k => rate (x i) k
  let state := fun i => c.saved (x i)
  have ht := (load_bound x).budget
  have u := Paid.input (F := F) (T := fun i => runTime (x i).1)
    (a := fun i => (Route.entry (x i),d i))
  have l := u.fst.seq (paid_load x)
  have b := Fixed.var (F := F) (X := ℕ)
  have m := Fixed.var (F := F) (X := Panel F)
  have ini := l.thenFixed (m.pair m.empty) ht
  apply Paid.amortized (s := state) (n := n) (U := U) ht
    (fun i j _ => by unfold U;exact_mod_cast rate_pos (x i) j) 15 ?_
    (u.snd.thenFixed ((b.quot (.num 2)).inc (.num 1)) ht) ini
  · exact (Paid.input.fst.fst.fst.pair Paid.input.fst.snd |>.pair Paid.input.snd).seq
      (c.paid_next (I := Tick n) (fun j => x j.1) (fun j => j.2.val)
        (fun j => ⟨_,h j.1,j.2.isLt⟩))
  · intro i
    unfold U runTime n
    exact_mod_cast c.sum_bound (h i)

end

end Simulation

end

end NR53.Ordinary.HI
