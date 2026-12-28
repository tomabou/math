import GMP.Shell.Tape

/-!
# Evaluating a family of projected paths by one backward sweep

Only Boolean flags are propagated. There is one loop over the seeds, one
over the gates in reverse topological order, and one over the input labels.
No operation materializes a path or copies a set of labels.
-/

namespace GMP.Shell.Tape

open GMP.Cost GMP.Reduction.ArrayCode
open scoped symmDiff

abbrev Flags := Array Bool
abbrev In := (Array Gate × Array Seed) × Flags

def flag (a : Flags) (i : ℕ) := a[i]?.getD false

def flip (i : ℕ) (a : Flags) :=
  Cost.bind (Cost.read a i false) fun b =>
  Cost.bind (Cost.neg b) fun c =>
  Cost.write a i c

def two (p : Seed) (a : Flags) :=
  Cost.bind (flip p.1 a) (flip p.2)

def three (p : Gate) (a : Flags) :=
  Cost.bind (flip p.1 a) (two p.2)

def feed (s : Array Seed) (i : ℕ) (a : Flags) :=
  Cost.bind (Cost.read s i (0,0)) fun p => two p a

def back (g : Array Gate) (low count i : ℕ) (a : Flags) :=
  Cost.bind (Cost.add i 1) fun k =>
  Cost.bind (Cost.sub count k) fun j =>
  Cost.bind (Cost.add low j) fun r =>
  branch (Cost.read a r false)
    (fun _ => Cost.bind (Cost.read g j (0,0,0)) fun p => three p a)
    (fun _ => ret a)

def finalCell (a : Flags) (i : ℕ) (b : Flags) :=
  Cost.bind (Cost.add i 1) fun r =>
  branch (Cost.read a r false)
    (fun _ => flip i b)
    (fun _ => ret b)

def sweeps (z : In) (m count low len n : ℕ) :=
  Cost.bind (alloc len false) fun a =>
  Cost.bind (loop n (feed z.1.2) a) fun a =>
  Cost.bind (loop count (back z.1.1 low count) a) fun a =>
  loop m (finalCell a) z.2

def decode (z : In) :=
  Cost.bind (size z.2) fun m =>
  Cost.bind (size z.1.1) fun count =>
  Cost.bind (Cost.add m 1) fun low =>
  Cost.bind (Cost.add low count) fun len =>
  Cost.bind (size z.1.2) fun n =>
  sweeps z m count low len n

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem checkedFlip {i : E → ℕ} (h : View F i) :
    Checked F (fun z : E × Flags => keep z.1 (flip (i z.1) z.2)) := by
  unfold flip
  apply letKeep
  · exact .read .bit (.snd .arg) (.comp (.fst .arg) h) (.lit .bit false)
  apply letKeep
  · exact .neg (.snd .arg)
  exact .update .bit (.comp .fst .fst) (.comp (.fst (.fst (.fst .arg))) h) (.snd .arg)

theorem checkedTwo {p : E → Seed} (h : View F p) :
    Checked F (fun z : E × Flags => keep z.1 (two (p z.1) z.2)) :=
  .pipe (checkedFlip (.fst h)) (checkedFlip (.snd h))

theorem checkedThree {p : E → Gate} (h : View F p) :
    Checked F (fun z : E × Flags => keep z.1 (three (p z.1) z.2)) :=
  .pipe (checkedFlip (.fst h)) (checkedTwo (.snd h))

theorem checkedFeed {s : E → Array Seed} (h : View F s) :
    Checked F (fun z : ℕ × E × Flags => keep z.2.1 (feed (s z.2.1) z.1 z.2.2)) := by
  unfold feed
  apply letKeep
  · exact .read (.pair .index .index) (.comp (.fst (.snd .arg)) h)
      (.fst .arg) (.lit (.pair .index .index) (0,0))
  have mv : Move F (fun z : (ℕ × E × Flags) × Seed => ((z.1.2.1,z.2),z.1.2.2)) := by
    certify_cost
  exact .input mv (.output (checkedTwo (.snd .arg)) (.split .fst .arg))

theorem checkedBack {g : E → Array Gate} {low count : E → ℕ}
    (hg : View F g) (hl : View F low) (hc : View F count) :
    Checked F (fun z : ℕ × E × Flags =>
      keep z.2.1 (back (g z.2.1) (low z.2.1) (count z.2.1) z.1 z.2.2)) := by
  unfold back
  apply letKeep
  · certify_cost
  apply letKeep
  · exact .idx .sub (.comp (.fst (.snd (.fst .arg))) hc) (.snd .arg)
  apply letKeep
  · exact .idx .add (.comp (.fst (.snd (.fst (.fst .arg)))) hl) (.snd .arg)
  apply branchKeep
  · certify_cost
  · apply letKeep
    · exact .read (.pair .index (.pair .index .index))
        (.comp (.fst (.snd (.fst (.fst (.fst .arg))))) hg)
        (.snd (.fst .arg)) (.lit (.pair .index (.pair .index .index)) (0,0,0))
    have mv : Move F (fun z : ((((ℕ × E × Flags) × ℕ) × ℕ) × ℕ) × Gate =>
        ((z.1.1.1.1.2.1,z.2),z.1.1.1.1.2.2)) := by certify_cost
    exact .input mv (.output (checkedThree (.snd .arg)) (.split .fst .arg))
  · exact .value (.comp .fst (.comp .fst (.comp .fst .snd)))

theorem checkedFinal :
    Checked F (fun z : ℕ × (ℕ × Flags) × Flags =>
      keep z.2.1 (finalCell z.2.1.2 z.1 z.2.2)) := by
  unfold finalCell
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · have mv : Move F (fun z : (ℕ × (ℕ × Flags) × Flags) × ℕ =>
        ((z.1.2.1,z.1.1),z.1.2.2)) := by certify_cost
    exact .input mv (.output (checkedFlip (.snd .arg)) (.split .fst .arg))
  · exact .value (.comp .fst .snd)

abbrev Work := ((((In × ℕ) × ℕ) × ℕ) × ℕ) × ℕ

theorem checkedSweeps : Checked F (fun z : Work =>
    sweeps z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by
  have first := checkedLoop (S := Flags) (F := F) (E := Work) (n := fun z => z.2)
    (body := fun i z => feed z.1.1.1.1.1.1.2 i) (.snd .arg)
    (checkedFeed (E := Work) (F := F) (s := fun z => z.1.1.1.1.1.1.2) (by certify_cost))
  have second := checkedLoop (S := Flags) (F := F) (E := Work) (n := fun z => z.1.1.1.2)
    (body := fun i z => back z.1.1.1.1.1.1.1 z.1.1.2 z.1.1.1.2 i) (by certify_cost)
    (checkedBack (E := Work) (F := F) (g := fun z => z.1.1.1.1.1.1.1) (low := fun z => z.1.1.2)
      (count := fun z => z.1.1.1.2) (by certify_cost) (by certify_cost) (by certify_cost))
  have third := checkedLoop (S := Flags) (E := ℕ × Flags) (n := Prod.fst)
    (body := fun i z => finalCell z.2 i) (.fst .arg) (checkedFinal (F := F))
  have mv : Move F (fun z : Work × Flags =>
      ((z.1.1.1.1.1.2,z.2),z.1.1.1.1.1.1.2)) := by certify_cost
  exact .pipe (.extend .bit (.snd (.fst .arg)) (.lit .bit false)) (.pipe first
    (.pipe second (.input mv (.output third .snd))))

theorem checkedDecode : Checked F decode := by
  unfold decode
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  apply letChecked
  · certify_cost
  exact checkedSweeps

end Syntax

end GMP.Shell.Tape
