import NR53.BlockService
import NR53.SumCode

/-! The cursor retains the last reflected answer so a crossing
step needs no new matrix. Its chart is an explicit part of the
compiled state. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}

section
variable [DecidableEq F] {I : Type*} {Z : I → ℝ}

def delta (x : Input F) (b v : Answer) := distance (pairsAt x b) (pairsAt x v)

theorem paid_delta (x : I → Input F) (b v : I → Answer)
    (h : Budget Z) (l : ∀ i, ((x i).pairs:ℝ) ≤ Z i) :
    Paid F (fun i => ((x i).pairs,(b i).1,(v i).1)) (fun i => delta (x i) (b i) (v i)) Z := by
  let W := ℕ × Mem Bool × Mem Bool
  have a := Fixed.var (F := F) (X := W)
  have t := Fixed.var (F := F) (X := W × ℕ)
  have w := ((t.fst.snd.fst.get t.snd).xor (t.fst.snd.snd.get t.snd)).ofBool
  apply (a.fst.sumN w _ h l).congr
  intro i
  rw [delta,← card_diff,← ind_card,totalN]
  apply sum_congr rfl
  intro j _
  dsimp only
  by_cases m : (b i).1 j.val <;> by_cases n : (v i).1 j.val <;>
    simp [ind,mem_symmDiff,pairsAt,Input.decode,m,n]

abbrev Cursor := Bool × Answer × Answer

def halt (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) :=
  decide (y.1 = 0) || decide (L ≤ delta x b y.2.2)

def offer (x : Input F) (b : Answer) (L : ℕ) (u : Answer) (y : Fragment) : Cursor :=
  if halt x b L y then (true,u,y.2.2) else (false,y.2.2,y.2.2)

def step (f : Service F) (x : Input F) (b : Answer) (L : ℕ) (z : Cursor) : Cursor :=
  if z.1 then z else offer x b L z.2.1 (f.run (x,z.2.1))

def path (f : Service F) (x : Input F) (b : Answer) (L : ℕ) :=
  scan (false,b,b) (fun _ => step f x b L)

def output (f : Service F) (x : Input F) (b : Answer) (L : ℕ) :=
  (path f x b L x.rows).2.2

def encode (x : Input F) (z : Cursor) := (z,Swap.data x z.2.1)

omit [DecidableEq F] in
theorem continues (a : Offers P x u y) (g : halt x b L y ≠ true) :
    Window x.matrix (pairsAt x u) (unitsAt x u) (pairsAt x y.2.2) (unitsAt x y.2.2)
      y.1 y.2.1 ∧
    (size P y.1 ^ 2 ≤ y.2.1 ∨
      Lower x.matrix (pairsAt x y.2.2) (unitsAt x y.2.2) (y.1+1)) ∧ delta x b y.2.2 < L := by
  simp [halt] at g
  obtain ⟨e,_⟩|⟨w,t⟩ := a
  · exact (g.1 e).elim
  exact ⟨w,t,g.2⟩

omit [DecidableEq F] in
theorem passage (a : Offers P x u y) (g : halt x b L y ≠ true) :
    Swap.Passage x u y.2.2 (width y) ∧ 0 < width y := by
  have w := (continues a g).1
  exact ⟨Swap.of_window w,Nat.mul_pos w.count (Nat.succ_pos _)⟩

end

/-! An active visit increases cardinality, a terminal visit returns
a maximal or distant solution, and all later visits are inert. -/
section
variable {j : ℕ} {z : Cursor}

structure Stage (P : ℕ) (x : Input F) (b : Answer) (L j : ℕ) (z : Cursor) (q t : ℕ) : Prop where
  tour : Tour x.matrix (pairsAt x b) L P (pairsAt x b) (unitsAt x b)
    (pairsAt x z.2.1) (unitsAt x z.2.1) q t
  unchanged : (pairsAt x z.2.1).card = (pairsAt x b).card → z.2.1 = b
  terminal : z.1 → Exit x b L z.2.2
  gain : z.1 ≠ true → (pairsAt x b).card+j ≤ (pairsAt x z.2.1).card

theorem begin_stage (v : Valid (x,b)) (L) :
    Stage P x b L 0 (false,b,b) 0 0 :=
  ⟨.done v (by rw [distance_self];omega),fun _ => rfl,by simp,fun _ => le_rfl⟩

theorem Stage.valid (a : Stage P x b L j z q t) : Valid (x,z.2.1) := a.tour.ends.2.1

theorem Stage.complete (a : Stage P x b L x.rows z q t) (h : 0 < x.rows) :
    Exit x b L z.2.2 := by
  apply a.terminal
  by_contra e
  have := a.gain e
  have := a.tour.ends.2.1.free.card_le
  omega

theorem Stage.done (a : Stage P x b L j z q t) (u : z.1 = true) :
    Stage P x b L (j+1) z q t :=
  ⟨a.tour,a.unchanged,a.terminal,fun e => (e u).elim⟩

theorem Stage.stop (a : Stage P x b L j z q t) (c : Offers P x z.2.1 y)
    (e : halt x b L y = true) : Stage P x b L (j+1) (true,z.2.1,y.2.2) q t := by
  refine ⟨a.tour,a.unchanged,fun _ => ?_,by simp⟩
  change Exit x b L y.2.2
  obtain ⟨_,_,gain,sub,_⟩ := a.tour.ends
  obtain ⟨_,id,h⟩|⟨w,_⟩ := c
  · rw [id];exact ⟨a.valid,sub,Or.inl h,gain,a.unchanged⟩
  · obtain ⟨_,v,s,m,_⟩ := w.ends
    have t := w.count
    refine ⟨v,m.trans sub,Or.inr ?_,by omega,by intro h;omega⟩
    have l := w.pos
    simp only [halt,Bool.or_eq_true,decide_eq_true_eq] at e
    exact e.resolve_left l.ne'

theorem Stage.more (a : Stage P x b L j z q t) (u : z.1 ≠ true)
    (c : Offers P x z.2.1 y) (e : halt x b L y ≠ true) :
    Stage P x b L (j+1) (false,y.2.2,y.2.2)
      (q+size P y.1) (t+width y) := by
  obtain ⟨w,s,m⟩ := continues c e
  have l := w.count
  have g := a.gain u
  have k := w.ends.2.2.1
  exact ⟨a.tour.snoc w s m.le,by dsimp;intro h;omega,by simp,by dsimp;intro;omega⟩

/-! The ledger contains only reflected widths and at most one
non-reflected block. A bounded loop pays a constant at every visit
even after it has finished. -/
section

def usage (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) : ℝ :=
  (size P y.1:ℝ) +
    if halt x b L y then 0 else 1 + (width y:ℝ) / Real.sqrt x.rows

def spend (f : Service F) (x : Input F) (b : Answer) (L : ℕ) (z : Cursor) : ℝ :=
  if z.1 then 0 else usage (f.capacity x.rows) x b L (f.run (x,z.2.1))

def ledger (P r : ℕ) (z : Cursor) (q t : ℕ) : ℝ :=
  2*q + t / Real.sqrt r + if z.1 then (P:ℝ) else 0

omit [Field F] in
theorem use_ge (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) :
    (size P y.1:ℝ) ≤ usage P x b L y := by
  unfold usage
  apply le_add_of_nonneg_right
  split <;> positivity

omit [Field F] in
theorem use_pos (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) :
    1 ≤ usage P x b L y :=
  (show (1:ℝ) ≤ size P y.1 from by exact_mod_cast size_pos _ _).trans
    (use_ge _ _ _ _ _)

theorem Stage.advance (a : Stage (f.capacity x.rows) x b L j z q t) (p : 0 < x.rows) :
    ∃ i k, Stage (f.capacity x.rows) x b L (j+1) (step f x b L z) i k ∧
      ledger (f.capacity x.rows) x.rows z q t + spend f x b L z ≤ ledger (f.capacity x.rows) x.rows (step f x b L z) i k := by
  by_cases g : z.1 = true
  · rw [step,ite_eq_left g,spend,ite_eq_left g,add_zero]
    exact ⟨q,t,a.done g,le_rfl⟩
  let y := f.run (x,z.2.1)
  have c := f.gives x z.2.1 p a.valid
  rw [step,ite_eq_right g,offer,spend,ite_eq_right g,usage]
  by_cases e : halt x b L y = true
  · rw [ite_eq_left e,ite_eq_left e]
    refine ⟨_,_,a.stop c e,?_⟩
    have s : (size (f.capacity x.rows) y.1:ℝ) ≤ f.capacity x.rows :=
      Nat.cast_le.mpr (size_le (f.pos p) _)
    simp only [ledger,g,ite_true,ite_false,Bool.false_eq_true,add_zero]
    exact add_le_add le_rfl s
  · rw [ite_eq_right e,ite_eq_right e]
    refine ⟨_,_,a.more g c e,?_⟩
    simp only [ledger,g,ite_false,Bool.false_eq_true,add_zero,Nat.cast_add,add_div]
    have v : (1:ℝ) ≤ size (f.capacity x.rows) (f.run (x,z.2.1)).1 :=
      by exact_mod_cast size_pos _ _
    linarith

theorem travelled (h : Valid (x,b)) (p : 0 < x.rows) (f : Service F) (L j : ℕ) :
    ∃ i k, Stage (f.capacity x.rows) x b L j (path f x b L j) i k ∧
      ∑ n ∈ range j, spend f x b L (path f x b L n) ≤ ledger (f.capacity x.rows) x.rows (path f x b L j) i k := by
  induction j with
  | zero => exact ⟨0,0,begin_stage h L,by simp [ledger,path,scan]⟩
  | succ j ih =>
    obtain ⟨i,k,a,t⟩ := ih
    obtain ⟨u,v,e,l⟩ := a.advance p
    rw [sum_range_succ]
    exact ⟨u,v,e,(add_le_add t le_rfl).trans l⟩

theorem finishes (h : Valid (x,b)) (p : 0 < x.rows) (f : Service F) (L : ℕ) :
    Exit x b L (output f x b L) :=
  let v := travelled h p f L x.rows
  v.choose_spec.choose_spec.1.complete p

end

end

end Route

end NR53.Ordinary
