import NR15.Flag.Cache

/-! Runtime of filling the right factor from constant-time scalar
access. The sparse builder charges one output-width per hit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly.Cache
open NR53 Finset Numerical
variable {F X : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {m n i j k l : ℕ}
    {x : Frame F} {b : Task F} {y : X}
    (f : (X × ℕ) × ℕ → F)

variable (h : Fixed F f)
include h

abbrev Block (X F : Type) := (ℕ × X) × Ids × Grid F
abbrev Iter (X F : Type) := (Block X F × ℕ) × Grid F

theorem paid_write {a : ι → Block X F} (t : Budget T)
    (u : ∀ i, 0 < (a i).1.1) (w : ∀ i, ((a i).2.1.1:ℝ) * (a i).1.1 ≤ T i) :
    Paid F a (fun i => write f (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let n := fun i => (a i).2.1.1
  let s := fun i => scan (a i).2.2 (fun k g => store g ((a i).2.1.2 k)
    (vector f (a i).1.1 (a i).1.2 ((a i).2.1.2 k)))
  let D := fun i => ((a i).1.1:ℝ)
  have d : Budget D := fun i => Nat.one_le_cast.mpr (u i)
  refine Paid.loop (n:=n) (s:=s) t d 1 (by simpa using w)
    (Fixed.var.snd.fst.fst.paid a t) (Fixed.var.snd.snd.paid a t) ?_
  let z := fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)
  let U := fun j : Tick n => D j.1
  have du : Budget U := fun j => d _
  have b := Fixed.var (F:=F) (X:=Iter X F)
  have idx := (b.fst.fst.snd.fst.snd.get b.fst.snd)
  have g := Fixed.var (F:=F) (X:=Iter X F × ℕ)
  have step := ((g.fst.fst.fst.fst.snd.pair (g.fst.seq idx)).pair g.snd).seq h
  have chunk := b.fst.fst.fst.fst.payTab (Fixed.lit 0) step z du (fun _ => le_rfl)
  exact ((Paid.input.pair chunk).thenFixed
    (Fixed.var.fst.snd.put (Fixed.var.fst.seq idx) Fixed.var.snd) du)

theorem paid_dense {a : ι → Frame F × X} (t : Budget T)
    (u : ∀ i, 0 < cols (a i).1)
    (w : ∀ i, (rank (a i).1:ℝ) * cols (a i).1 ≤ T i) :
    Paid F a (fun i => dense f (a i).1 (a i).2) T := by
  let n := fun i => rank (a i).1
  let D := fun i => (cols (a i).1:ℝ)
  have d : Budget D := fun i => Nat.one_le_cast.mpr (u i)
  refine Paid.tabulate (n:=n) (f:=fun i => vector f (cols (a i).1) (a i).2)
    t d 1 (by simpa using w) (Fixed.var.fst.fst.snd.snd.paid a t)
    ((Fixed.lit 0).empty.paid a t) ?_
  have v := Fixed.var (F:=F) (X:=(Frame F × X) × ℕ)
  have q := Fixed.var (F:=F) (X:=((Frame F × X) × ℕ) × ℕ)
  have r := ((q.fst.fst.snd.pair q.fst.snd).pair q.snd).seq h
  exact v.fst.fst.fst.fst.snd.payTab (Fixed.lit 0) r _ (fun j => d _) (fun _ => le_rfl)

end NR15.Flag.Assembly.Cache
