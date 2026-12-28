import GMP.Near.Partition.Header

/-!
# First-coordinate layer
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev First (k : ℕ) := Base k × Layer k

def left {k : ℕ} (r : Row k) : Payload k := (r.2.1,r.2.2.2)
def right {k : ℕ} (r : Row k) : Payload k := r.2.2

def firstClip {k : ℕ} (s : Near.Source k) (i : ℕ) : Clip k :=
  let r := row s i
  (r.1,left r)

def emitFirst (k : ℕ) (v : Base k × ℕ) := firstClip v.1.1 v.2

def firstInput {k : ℕ} (v : Base k × Sheet k) : Archive.Input k := (v.1.config,v.1.R,v.2)

def First.x {k : ℕ} (z : First k) := z.2.frame z.1.config
def First.L {k : ℕ} (z : First k) := stations k z.1.config.H
def First.columns {k : ℕ} (z : First k) := z.x.a.size*160

structure Primary {k : ℕ} (f : Bool) (z : First k) : Prop where
  setup : Near.Ready z.1.1
  header : z.1.2 = Partition.header z.1.1
  built : Prepared z.1.config z.1.R f z.2
  sheet : Exact z.1.M (firstClip z.1.1) z.2.1

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def firstSize (k : ℕ) : Formula F (fun b : Base k => b.M) :=
  Formula.length (.snd (.snd (.fst .arg)))

def firstFormula (k : ℕ) : Formula F (emitFirst k) :=
  Formula.comp (h := fun r : Row k => (r.1,left r)) (Formula.focus (.pair (.fst (.fst .arg)) (.snd .arg)) (rowFormula k))
    (Formula.pure (clipScalar k) (.pair (.fst .arg)
      (.pair (.fst (.snd .arg)) (.snd (.snd (.snd .arg))))))

variable (F) in
def firstSheet (k : ℕ) := table (firstSize (F := F) k) (firstFormula k) (dummy k)

def firstStage {k : ℕ} (p : Base k → Run (Sheet k)) (q : Archive.Input k → Run Output) :=
  stage p (fun z => q (firstInput z))

variable (F) in
def first (f : Bool) (k : ℕ) := firstStage (firstSheet F k) (prepare F f k)

theorem checkedFirstStage {k : ℕ} {p : Base k → Run (Sheet k)} {q : Archive.Input k → Run Output}
    (a : Checked F (fun z => keep z (p z))) (b : Checked F (fun z => keep z (q z))) :
    Checked F (fun z => keep z (firstStage p q z)) := by
  have move : Move F (fun z : Base k × Sheet k => ((z.1.1.1,z.1.1.2.2),firstInput z)) := by
    simp only [firstInput,Base.config,Base.R]
    certify_cost
  have back : Move F (fun z : ((ℕ × ℕ × ℕ × ℕ) × Array (Row k)) × Archive.Input k =>
      (((z.1.1,z.2.1.2,z.1.2),z.2.1.1),z.2.2.2)) := by
    certify_cost
  exact checkedStage a (checkedFocus (p := q) move back (fun _ => rfl) b)

theorem checkedFirst (f : Bool) (k : ℕ) : Checked F (fun z => keep z (first F f k z)) :=
  checkedFirstStage (p := firstSheet F k) (q := prepare F f k)
    (checkedTable (firstSize k) (firstFormula k) _) (checkedPrepare f k)

end Syntax

variable {k i n R : ℕ} {s : Near.Source k} {r : Row k} {z : First k} {f : Bool}

theorem legal_left (h : Legal n R r) : ValidPayload (2*n+1) (left r) := ⟨h.2.1,h.2.2.2⟩
theorem legal_right (h : Legal n R r) : ValidPayload (2*n+1) (right r) := ⟨h.2.2.1,h.2.2.2⟩

theorem validFirst {t : Sheet k} (h : Near.Ready s)
    (out : Exact s.2.2.size (firstClip s) t) :
    ValidInput (firstInput ((s,header s),t)) := by
  refine ⟨setup h,?_⟩
  intro i hi
  have lt : i < s.2.2.size := hi.trans_eq out.size
  have a := h.rows i lt
  simp only [clip,firstInput,get_at out lt]
  exact ⟨a.1,legal_left a⟩

theorem Primary.clip (h : Primary f z) (hi : i < z.1.M) :
    (z.2.owner i,z.2.payload i) = firstClip z.1.1 i := get_at h.sheet hi

theorem Primary.owner (h : Primary f z) (hi : i < z.1.M) : (z.2.entry i).1.1 = (row z.1.1 i).1 :=
  congrArg Prod.fst (h.clip hi)

theorem Primary.payload (h : Primary f z) (hi : i < z.1.M) :
    (z.2.entry i).2 = left (row z.1.1 i) := congrArg Prod.snd (h.clip hi)

theorem Primary.loaded (h : Primary f z) (hi : i < z.1.M) :
    Loaded z.x z.1.R f (z.2.entry i) := h.built.loaded (hi.trans_eq h.sheet.size.symm)

theorem Primary.columns (h : Primary f z) : 0 < z.columns :=
  Nat.mul_pos (Nat.zero_le _ |>.trans_lt h.built.occupied) (by decide)

theorem Primary.config (h : Primary f z) : z.1.config = Partition.config z.1.1 := by
  rw [Base.config,h.header]
  rfl

end GMP.Near.Partition
