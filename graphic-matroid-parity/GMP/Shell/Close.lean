import GMP.Panels.Terminal
import GMP.Shell.Decode
import GMP.Shell.Fill

/-!
# Decoding the realized maximal-shell prefixes

Only the last realized exit of a shell contributes. Its first global
record name is twice its raw exit name. Its path and the tip path
stored at the bud give the two references to toggle. All references
share one backward sweep, so repeated gates and even repeated references
are allowed. The closure flag need not be inspected.
-/

namespace GMP.Shell.Close

open GMP.Cost GMP.Reduction.ArrayCode GMP.Panels.Commit
open scoped symmDiff

abbrev Source := Array Position × Ledger
abbrev Input := Source × Array Gate × Array Bool

def cell (z : Source) (H : ℕ) :=
  Cost.bind (Cost.read z.2 H vacant) fun t =>
  branch (Cost.lt 0 t.1) (fun _ =>
    Cost.bind (Cost.div t.2.1 2) fun x =>
    Cost.bind (Cost.read z.1 x Position.blank) fun exit =>
    Cost.bind (Cost.read z.1 H Position.blank) fun bud =>
    ret (exit.path,bud.path)) fun _ =>
  ret (0,0)

def build (z : Source) :=
  Cost.bind (size z.2) fun n =>
  fill (0,0) n (cell z)

def pipeline (p : Source → Run (Array Seed)) (q : Tape.In → Run (Array Bool)) (z : Input) :=
  Cost.bind (p z.1) fun seeds =>
  q ((z.2.1,seeds),z.2.2)

def run := pipeline build Tape.decode

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsCell : Reads F cell := by
  unfold Reads
  certify_cost

theorem checkedBuild : Checked F build := by
  have h := checkedFill (E := Source × ℕ) (n := Prod.snd)
    (d := fun _ => (0,0)) (.snd .arg) (.lit (.pair .index .index) (0,0))
    ((readsCell (F := F)).focus (.fst .arg))
  exact .bind (.size (.snd .arg)) (.output h .snd)

theorem checkedPipeline {p : Source → Run (Array Seed)} {q : Tape.In → Run (Array Bool)}
    (hp : Checked F p) (hq : Checked F q) : Checked F (pipeline p q) := by
  have mv : Move F (fun z : (Array Gate × Array Bool) × Array Seed =>
      ((z.1.1,z.2),z.1.2)) := by certify_cost
  have proof := Checked.input (Move.swap (X := Source) (Y := Array Gate × Array Bool))
    (Checked.pipe (Checked.frame hp) (Checked.input mv hq))
  exact proof

theorem checkedRun : Checked F run :=
  checkedPipeline checkedBuild Tape.checkedDecode

end Syntax

def routine : Routine (ZMod 2) Input (Array Bool) := ⟨run,checkedRun⟩

variable {m : ℕ} {V : ℕ → Finset (Fin m)} {a : Array Position} {g : Array Gate} {b : Ledger}

def refs (a : Array Position) (b : Ledger) (H : ℕ) : Seed :=
  ((Position.readAt a ((terminal b H).2.1/2)).path,(Position.readAt a H).path)

def Ready (a : Array Position) (b : Ledger) (g : Array Gate) (m : ℕ) :=
  ∀ H < b.size, 0 < (terminal b H).1 →
    (refs a b H).1 < m+1+g.size ∧ (refs a b H).2 < m+1+g.size

def contribution (V : ℕ → Finset (Fin m)) (a : Array Position) (b : Ledger) (H : ℕ) :=
  if 0 < (terminal b H).1 then V (refs a b H).1 ∆ V (refs a b H).2 else ∅

def combine (X : ℕ → Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => ∅
  | i+1 => combine X i ∆ X i

def effects (V : ℕ → Finset (Fin m)) (a : Array Position) (b : Ledger) :=
  combine (contribution V a b)

theorem cell_spec (a : Array Position) (b : Ledger) (i : ℕ) :
    (cell (a,b) i).1 = (if 0 < (terminal b i).1 then refs a b i else (0,0)) ∧
    (cell (a,b) i).2 ≤ 10 := by
  by_cases h : 0 < (b[i]?.getD vacant).1 <;>
    simp [cell,Cost.bind,branch,Cost.lt,Cost.read,Cost.div,ret,
      Position.readAt,terminal,refs,h]

theorem build_spec (ok : Tape.Valid g V) (safe : Ready a b g m) :
    let z := build (a,b)
    Tape.Ready m g z.1 ∧ Tape.effects V z.1 z.1.size = effects V a b b.size ∧
    z.1.size = b.size ∧ z.2 ≤ 5 + 17*b.size := by
  let z := build (a,b)
  obtain ⟨sz,at_i,c⟩ := fill_spec (n := b.size) (g := cell (a,b)) (0,0)
    (fun i _ => (cell_spec a b i).2)
  change z.1.size = b.size at sz
  have readAt (i : ℕ) (hi : i < b.size) : Tape.seed z.1 i =
      if 0 < (terminal b i).1 then refs a b i else (0,0) := by
    change (fill (0,0) b.size (cell (a,b))).1[i]?.getD _ = _
    rw [at_i _ hi,Option.getD_some,(cell_spec a b i).1]
  have eff (i : ℕ) (hi : i ≤ b.size) : Tape.effects V z.1 i = effects V a b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < b.size := hi
      rw [Tape.effects,ih lt.le,readAt _ lt]
      simp only [effects,combine,contribution,symmDiff_assoc]
      split <;> simp [ok.empty]
  refine ⟨?_,by rw [sz]; exact eff _ le_rfl,sz,?_⟩
  · intro i hi
    change i < z.1.size at hi
    rw [sz] at hi
    change (Tape.seed z.1 i).1 < _ ∧ (Tape.seed z.1 i).2 < _
    rw [readAt i hi]
    split
    · exact safe _ hi ‹_›
    simp
  simp only [build,Cost.bind,size]
  omega

theorem pipeline_spec (p : Source → Run (Array Seed)) (q : Tape.In → Run (Array Bool))
    (g : Array Gate) (x : Source) (J Y : Array Bool) (m : ℕ)
    (a : (p x).2 ≤ 5 + 17*x.2.size)
    (b : (q ((g,(p x).1),J)).1 = Y)
    (c : (q ((g,(p x).1),J)).2 ≤ 20 + 14*m + 32*g.size + 15*(p x).1.size)
    (d : (p x).1.size = x.2.size) :
    let z := pipeline p q (x,g,J)
    z.1 = Y ∧ z.2 ≤ 26 + 14*m + 32*g.size + 32*x.2.size := by
  simp only [pipeline,Cost.bind,b,true_and]
  omega

theorem run_spec (ok : Tape.Valid g V) (safe : Ready a b g m) (J : Finset (Fin m)) :
    let z := run ((a,b),g,GMP.mask J)
    z.1 = GMP.mask (J ∆ effects V a b b.size) ∧
    z.2 ≤ 26 + 14*m + 32*g.size + 32*b.size := by
  obtain ⟨ready,eff,sz,c₁⟩ := build_spec ok safe
  obtain ⟨out,c₂⟩ := Tape.decode_spec ok ready J
  have val := out.trans (congrArg (fun X => GMP.mask (J ∆ X)) eff)
  exact pipeline_spec build Tape.decode g (a,b) (GMP.mask J) _ m c₁ val c₂ sz

theorem realizes (ok : Tape.Valid g V) (safe : Ready a b g m) (J : Finset (Fin m))
    (X : ℕ → Finset (Fin m)) (hx : ∀ i < b.size, contribution V a b i = X i) :
    (run ((a,b),g,GMP.mask J)).1 = GMP.mask (J ∆ combine X b.size) := by
  have eq (i : ℕ) (hi : i ≤ b.size) : effects V a b i = combine X i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold effects at *
      simp only [combine,ih (by omega),hx i hi]
  exact (run_spec ok safe J).1.trans (congrArg (fun Y => GMP.mask (J ∆ Y)) (eq _ le_rfl))

end GMP.Shell.Close
