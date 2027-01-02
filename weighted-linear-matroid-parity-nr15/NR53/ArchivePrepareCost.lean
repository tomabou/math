import NR53.ArchiveLayout
import NR53.ArchiveSlotCost
import NR53.Magnitude

/-! The initial piles are copied through their live prefixes only. This pass charges every axis and every copied frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut
variable {x y : Cabinet F}
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

theorem paths_count (n : ℕ) (s : Book F) : (paths n s).1.1 = volume n s.2.2 :=
  (joined _ _ _).1.trans (Nat.zero_add _)

/-! Build the scalar backing, the references, the extent and the logarithmic reserve, explicitly charging the loops and halvings. -/
abbrev Prep (F : Type) := (ℕ × ℕ) × (Book F × Mem (Data F)) × Bases F × Paths F × Mem (Pile F)
def extent (x : Prep F) := total x.1.1 x.1.2 x.2.1.1 x.2.2.1 x.2.2.2.1
def submit (x : Prep F) := prepare x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem fixed_extent : Fixed F (fun x : Prep F => extent x) := by
  have v := Fixed.var (F:=F) (X:=Prep F)
  have y := v.snd.fst.fst.snd.fst
  exact (((v.fst.fst.inc v.fst.snd).inc (y.fst.fst.inc y.snd.fst)).inc
    v.snd.snd.fst.fst.fst).inc v.snd.snd.snd.fst.fst.fst

theorem fixed_save {x : X → FrameAt F} {k : X → ℕ} (b : Fixed F x) (i : Fixed F k) :
    Fixed F (fun y => save (x y) (k y)) :=
  b.fst.pair (b.snd.fst.pair (b.snd.snd.fst.pair (i.pair b.snd.snd.snd.snd)))

theorem fixed_unused : Fixed F (fun _ : X => unused F) :=
  (blank_cost.snd.snd.get (.num 0)).snd.snd.snd.fst

theorem pay_prepare (x : I → Prep F) (h : Budget T)
    (l : ∀ i, ((extent (x i)+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => submit (x i)) T := by
  have u := Fixed.var (F:=F) (X:=Prep F)
  have v := Fixed.var (F:=F) (X:=Prep F × ℕ)
  have a := u.snd.snd
  have j := v.fst.snd.snd
  have p := v.fst.fst.snd
  have g := j.snd.snd.get v.snd
  have z := Fixed.num (X:=Prep F) (F:=F) 0
  have w := z.pair z
  have m := (g.fst.pair g.snd.fst).pair
    ((j.snd.fst.snd.get v.snd).pair (j.fst.snd.get v.snd))
  have b := u.fst.fst.payTab (w.pair (w.pair w)) m x h (fun i =>
    (Nat.cast_le.mpr (show (x i).1.1 ≤ extent (x i)+1 by unfold extent total;omega)).trans (l i))
  have t := a.fst.fst.fst.payTab (fixed_clear z)
    (fixed_save (j.fst.fst.snd.get v.snd) (p.inc v.snd)) x h (fun i =>
      (Nat.cast_le.mpr (show (x i).2.2.1.1.1 ≤ extent (x i)+1 by unfold extent total;omega)).trans (l i))
  have f := Fixed.by_test (v.snd.lt p) (v.fst.snd.fst.snd.get v.snd)
    (j.fst.fst.snd.get (v.snd.dec p)).snd.snd.snd.fst
  have d := (u.fst.snd.inc a.fst.fst.fst).payTab fixed_unused f x h (fun i =>
    (Nat.cast_le.mpr (show (x i).1.2+(x i).2.2.1.1.1 ≤ extent (x i)+1 by
      unfold extent total;omega)).trans (l i))
  have e := fixed_extent (F:=F)
  have r := (e.asInt.paid x h).seq (NR53.paid_log F (fun i => extent (x i)) h (fun i =>
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (show logFactor (extent (x i)) < extent (x i)+2 from
      Nat.log_lt_self _ (by omega)))).trans (l i)))
  have o := ((u.fst.fst.pair e).paid x h).pair ((u.snd.fst.fst.snd.fst.paid x h).pair
    ((a.snd.fst.fst.paid x h).pair (t.pair b)))
  exact (o.pair d).pair ((fixed_unused.paid x h).pair ((e.paid x h).pair r))

end NR53.Front.Archive
