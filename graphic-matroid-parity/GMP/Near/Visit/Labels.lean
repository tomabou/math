import GMP.Near.Visit.Events

/-!
# Locally testable cells

A terminal piece that contains a mark gives a small list. A marked
retained leaf instead has a direct bit. Any other cell may be used
provided that it contains no mark.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed

def Touched (x : Frame) (m : Marks) (b : ℕ) (q : Code) :=
  ∃ i < b, zone x q (atRank m i)

def Allowed (x : Frame) (m : Marks) (b : ℕ) (q : Code) :=
  Base x q ∨ ¬Touched x m b q

def Fragile (x : Frame) (m : Marks) (b : ℕ) (q : Code) :=
  q.2.1 = 1 ∧ Touched x m b q

def Heavy (x : Frame) (q : Code) :=
  q.2.1 = 0 ∧ x.id q.1 ≤ x.N

def indicator (s : Store) (i e : ℕ) :=
  decide ((node s i).first ≤ e) && decide (e < (node s i).past)

def inside (z : Frame × Code × ℕ) :=
  let p := piece z.1 z.2.1
  indicator z.1.s p.1 z.2.2 && !indicator z.1.s p.2 z.2.2

abbrev Test := Frame × Marks × Code

def localHit (i : ℕ) (z : Test) :=
  let e := atRank z.2.1 i
  inside (z.1,z.2.2,e)

def touched : ℕ → Test → Bool
  | 0 => fun _ => false
  | b+1 => fun z => localHit b z || touched b z

def heavy (x : Frame) (q : Code) :=
  decide (q.2.1 = 0) && decide (x.id q.1 ≤ x.N)

def allowed (b : ℕ) (z : Test) :=
  decide (z.2.2.2.1 = 1) || heavy z.1 z.2.2 || !touched b z

def fragile (b : ℕ) (z : Test) :=
  decide (z.2.2.2.1 = 1) && touched b z

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def insideFormula : Formula F inside := by fixed_formula

def localFormula (i : ℕ) : Formula F (localHit i) := by
  fixed_formula [insideFormula (F := F)]

def touchedFormula : (b : ℕ) → Formula F (touched b)
  | 0 => .pure .bit (.lit .bit false)
  | b+1 => .or (localFormula b) (touchedFormula b)

def allowedFormula (b : ℕ) : Formula F (allowed b) := by
  fixed_formula [touchedFormula (F := F) b]

def fragileFormula (b : ℕ) : Formula F (fragile b) := by
  fixed_formula [touchedFormula (F := F) b]

end Syntax

variable {x : Frame} {R K b i j : ℕ} {m : Marks} {q : Code}

theorem indicator_iff (s : Store) (i e : ℕ) :
    indicator s i e = true ↔ owns s i e := by
  simp only [indicator,Bool.and_eq_true,decide_eq_true_eq,owns,Node.owns]

theorem inside_iff (x : Frame) (q : Code) (i : ℕ) :
    inside (x,q,i) = true ↔ zone x q i := by
  simp only [inside,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,indicator_iff]
  rfl

theorem touched_iff (x : Frame) (m : Marks) (b : ℕ) (q : Code) :
    touched b (x,m,q) = true ↔ Touched x m b q := by
  induction b with
  | zero => simp [touched,Touched]
  | succ b ih =>
    rw [touched,Bool.or_eq_true,localHit,inside_iff,ih]
    constructor
    · rintro (hit|⟨i,hi,hit⟩)
      · exact ⟨b,Nat.lt_succ_self b,hit⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,hit⟩
    rintro ⟨i,hi,hit⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · exact .inl hit
    exact .inr ⟨i,lt,hit⟩

theorem heavy_iff (x : Frame) (q : Code) : heavy x q = true ↔ Heavy x q := by
  simp only [heavy,Bool.and_eq_true,decide_eq_true_eq,Heavy]

theorem allowed_iff (x : Frame) (m : Marks) (b : ℕ) (q : Code) :
    allowed b (x,m,q) = true ↔ Allowed x m b q := by
  simp only [allowed,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,
    heavy_iff,touched_iff]
  rfl

theorem fragile_iff (x : Frame) (m : Marks) (b : ℕ) (q : Code) :
    fragile b (x,m,q) = true ↔ Fragile x m b q := by
  simp only [fragile,Bool.and_eq_true,decide_eq_true_eq,touched_iff,Fragile]

theorem Allowed.ordinary (a : Allowed x m b q) (big : ¬Fragile x m b q)
    (notLeaf : ¬Heavy x q) : ¬Touched x m b q := by
  rintro hit
  exact (a.resolve_right (not_not.mpr hit)).elim (fun term => big ⟨term,hit⟩) notLeaf

theorem Heavy.leaf (a : Heavy x q) (h : Route.Ready x R K) (g : Good x q)
    (hit : zone x q i) : (node x.s (x.id q.1)).first = i := by
  have valid := h.tree.reg.valid g.live
  have eq := (h.tree.reg.tree.leaf _ ⟨valid.2.1,a.2⟩).2.2
  have own : ownsAt x.s x.a q.1 i := (g.location h (.inr a) hit).1.owns
  change (node x.s (idAt x.a q.1)).first = i
  unfold ownsAt owns Node.owns at own
  omega

end GMP.Near.Visit
