import GMP.Time.Search.Wing

/-!
# One grouped visit of an arriving terminal

Every visit records a single scalar row. It gives the site,
a registration bit and the two compact indices. One index
is relevant according to the side of the terminal.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cost GMP.Cluster GMP.Queries.Digit

abbrev Row := ℕ × Bool × TypeId × Pattern
abbrev Task := (ℕ × ℕ) × Signed
abbrev Stage := Task × Site

def blank : Row := (0,false,(0,0),(0,0,0,0),0)

def legal (N : ℕ) (w : Signed) := validPoints N (points w.2) ∧ validInk N (brush w.2)

def track (s : Store) (w : Signed) (k : ℕ) :=
  direction w.1 (points w.2).1 (marks s (brush w.2)) k

def record (s : Store) (N d i k : ℕ) (w : Signed) : Row :=
  (i,enabled N i k w.1 (tokens s d i (brush w.2)),kind s d i (points w.2).1,
    pattern s d i (brush w.2))

def path (s : Store) (N K d : ℕ) (w : Signed) (k h : ℕ) :=
  record s N d (position s K d (track s w k) h) k w

def start (x : Stage) : Run ℕ :=
  Cost.bind (marksRead (x.2.1,brush x.1.2.2)) fun a =>
  selectRank ((x.1.2.1,(points x.1.2.2).1),a,x.1.1.2)

def annotate (x : Stage) : Run (Site × Row) :=
  Cost.bind (Cost.frame readKind (x.1,x.2,(points x.1.2.2).1)) fun t =>
  Cost.bind (Cost.frame readPattern ((t.1,t.2.2),brush t.1.2.2,t.2.1)) fun r =>
  Cost.bind (enable ((r.1.1.1.1,r.2.1.2.2,r.1.1.1.2),r.1.1.2.1,r.2.2.1)) fun v =>
  ret (r.2.1,r.2.1.2.2,v,r.1.2,r.2.2)

def glide (x : Stage) : Run (Stage × Row) :=
  Cost.bind (start x) fun e =>
  Cost.bind (Cost.frame annotate ((x.1,e),x.1,x.2)) fun r =>
  Cost.bind (Cost.frame toSlot ((r.1.1,r.2.2),r.2.1,r.1.2)) fun z =>
  ret ((z.1.1,z.2.1.1,z.2.1.2.1,z.2.2.2),z.1.2)

theorem start_expr : Expr Bit start := by
  unfold start brush points
  certify_cost [marksRead_checked,selectRank_expr]

theorem annotate_checked : Checked Bit annotate := by
  unfold annotate brush points
  certify_cost [readKind_checked,readPattern_checked,enable_expr]

theorem glide_checked : Checked Bit glide := by
  unfold glide
  certify_cost [start_expr,annotate_checked,toSlot_checked]

theorem row_scalar : Scalar Bit Row := by certify_cost

variable {s : Store} {N K H d i j e f h k : ℕ} {p : Ink} {w : Signed}

theorem track_valid (g : Incidence s N) (hw : legal N w) (k : ℕ) :
    Valid N (track s w k) := by
  unfold track direction
  split
  · exact hw.1.1
  exact mark_valid g hw.2 (ticket_listed _ _)

theorem start_spec (s : Store) (N k d i : ℕ) (w : Signed) :
    let z := start (((N,k),w),s,d,i)
    z.1 = track s w k ∧ z.2 ≤ 20 := by
  obtain ⟨eq,price⟩ := selectRank_spec w.1 (points w.2).1 k (marks s (brush w.2))
  simp only [start,Cost.bind,marksRead_eq,track,eq]
  exact ⟨trivial,by omega⟩

variable (L : Layout s N K H) (g : Incidence s N)
include L g

theorem annotate_spec (hw : legal N w) (hi : i ≤ K) (k d : ℕ) :
    let z := annotate (((N,k),w),s,d,i)
    z.1 = ((s,d,i),record s N d i k w) ∧ z.2 ≤ 4266+252*d := by
  obtain ⟨kindOut,kindPrice⟩ := readKind_spec s d i hw.1.1.1
  obtain ⟨pOut,pPrice⟩ := readPattern_spec L g hw.2 hi d
  obtain ⟨bitOut,bitPrice⟩ := enable_spec N i k w.1 (pattern s d i (brush w.2)).1
  simp only [annotate,Cost.bind,Cost.frame,ret,kindOut,pOut,bitOut,record]
  exact ⟨rfl,by omega⟩

theorem glide_spec (hw : legal N w) (hi : i ≤ K) (k d : ℕ) (mem : owns s i (track s w k)) :
    let z := glide (((N,k),w),s,d,i)
    z.1 = ((((N,k),w),s,d,Stride.landing s d i (track s w k)),record s N d i k w) ∧
      z.2 ≤ 4302+280*d := by
  obtain ⟨rank,firstCost⟩ := start_spec s N k d i w
  obtain ⟨row,rowPrice⟩ := annotate_spec L g hw hi k d
  obtain ⟨next,nextPrice⟩ := toSlot_spec s d i (track_valid g hw k).1
  simp only [glide,Cost.bind,Cost.frame,ret,rank,row,next,next_eq s mem]
  exact ⟨trivial,by omega⟩

end GMP.Search.Geometry.Flight

