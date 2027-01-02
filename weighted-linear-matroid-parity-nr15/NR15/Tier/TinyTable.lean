import NR15.Tier.TinyPay
import NR15.Tier.TinyProfile
import NR15.Tier.WireCuts

/-! Realize the replay of all paired changes on a given test
column. Both tracks are traversed by their common number of
two-coordinate resets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

abbrev Task (F : Type) := Print.File F × Mem ℕ × Mem F
variable (x : Task F)
abbrev home := x.1.2.1
abbrev peer := x.2.1
def length (i : ℕ) := Level.depth (home x) i - Print.limit x.1 i
def initial (i : ℕ) : State F :=
  ((lane (home x) i,lane (home x) (peer x i)),length x i,1,0)
def entry (i : ℕ) := dot (result (initial x i)) (x.2.2 i) (x.2.2 (peer x i))
def table := tab 0 (width (home x)) (entry x)

structure Ready (X : Cabinet F) (T : Board F (Fin n) E V) (D : Trail V)
    (g : E → Key n) (root : Fin n → Fin n) : Prop where
  sound : Sound n X
  cached : Cached n X
  trace : Evolution F (row X n) root (Front.paint n X.1.1) (piles n X) (currentPin n X)
    (evalAt n X.1.1.1.2) T D g
  memo : ∀ i : Fin n, Print.limit (Print.file X) i.val = extent X i.val

theorem Effective (c : Print.Effective X T D g root M) : Ready X T D g root :=
  ⟨c.sound,c.cached,c.trace,fun i => congrArg (fun p => p.2.1) (c.memos i)⟩

theorem Exact (c : Print.Exact X T D g root M) : Ready X T D g root :=
  ⟨c.sound,c.cached,c.trace,fun i => congrArg (fun p => p.2.1) (c.memos i)⟩

variable {d : Mem ℕ} {a : Mem F}
  (c : Ready X T D g root) (w : Mates root mate)
  (z : ∀ i : Fin n, TrueBelow (X.2 i.val))
  (k : ∀ i, d i.val = (mate i).val)
include c w z k

theorem both (i : Fin n) :
    Paired (lane X i.val) (lane X (mate i).val) (countAt X (fun _ => 0) i) := by
  have t := (profile c.sound w c.trace (slice_zero c.sound) i).2
  refine ⟨?_,⟨c.cached i,z i⟩,fun e => w.paired i (Fin.ext e.symm),t.same,t.pair,t.base⟩
  exact Nat.sub_le _ _

theorem start (i : Fin n) :
    initial (Print.file X,d,a) i.val =
      ((lane X i.val,lane X (mate i).val),countAt X (fun _ => 0) i,1,0) := by
  simp only [initial,length,peer,k i,home,c.memo i,countAt,Nat.zero_max]
  rfl

theorem ok (i : Fin n) : Fit (initial (Print.file X,d,a) i.val) := by
  rw [start c w z k]
  have y := both c w z k (mate i)
  rw [w.invol i,← (profile c.sound w c.trace (slice_zero c.sound) i).1] at y
  exact ⟨both c w z k i,y⟩

theorem restored (i : Fin n) : table (Print.file X,d,a) i.val =
    NR15.Trace.replay X mate (fun _ => 0) (fun i => a i.val) i := by
  let y := fun i : Fin n => a i.val
  let h := applyCov X mate y
  let f := fun l => h l i
  let b := fun l => h l (mate i)
  let r := countAt X (fun _ => 0) i
  have e : Rec (lane X i.val) f b r := ⟨fun _ _ => rfl⟩
  have j : Rec (lane X (mate i).val) b f r := by
    constructor
    intro l _
    change h l (mate i) - h l (mate (mate i)) * _ = _
    rw [w.invol]
    rfl
  have p := ok (a:=a) c w z k i
  rw [start c w z k i] at p
  have m := p.evaluate e j
  rw [table,tab_in _ _ (show i.val < width (home (Print.file X,d,a)) from i.isLt.trans_eq c.sound.dim.symm)]
  simp only [entry,start c w z k i,peer,k i]
  change dot _ (f 0) (b 0) = f r
  rw [m]
  simp [dot,r]

end NR15.Tier.Tiny
