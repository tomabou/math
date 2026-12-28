import GMP.Tour.Search

/-!
# Looking up a rank translation and generating a table of answers

A lookup keeps the complete caller state in place. In particular a
second lookup in the opposite direction does not copy either table.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

section Generation

variable {F E A : Type} [Field F] [DecidableEq F]

theorem checkedKeepValue {f : E → Run A} (h : Expr F f) :
    Checked F (fun z => keep z (Cost.bind (f z) ret)) :=
  .bind h (.value .arg)

/-- The generator may itself contain loops, as long as it returns
the input environment and one scalar. -/
theorem checkedGenerate {g : E → Generator A} {n : E → ℕ} {d : E → A}
    (sc : Scalar F A) (hn : View F n) (hd : View F d)
    (hg : Checked F (fun z : E × ℕ => keep z (g z.1 z.2))) :
    Checked F (fun z => keep z (fill (d z) (n z) (g z))) := by
  have mv : Move F (fun z : ℕ × E × Array A => (z.2.2,z.2.1,z.1)) :=
    .comp .unassoc (.comp .swap (.split .arg .swap))
  have update : Checked F (fun z : Array A × (E × ℕ) × A =>
      Cost.edit (z.2.1.1,z.1) z.2.1.2 z.2.2) :=
    .update sc (.comp .swap (.split (.comp .fst .fst) .arg))
      (.snd (.fst (.snd .arg))) (.snd (.snd .arg))
  have body : Checked F (fun z : ℕ × E × Array A =>
      keep z.2.1 (fillCell (g z.2.1) z.1 z.2.2)) :=
    .pipe (.input mv (.frame hg)) update
  have run := checkedLoop (S := Array A) (body := fun i e => fillCell (g e) i) hn body
  exact .pipe (.extend sc hn hd) run

end Generation

def originAt (p : Table) (i : ℕ) :=
  Cost.bind (Cost.read p i (0,0,0)) fun t => ret t.1

def shift (p : Table) (x i : ℕ) :=
  Cost.bind (Cost.read p i (0,0,0)) fun t =>
  Cost.bind (Cost.sub x t.1) fun d =>
  Cost.add t.2.1 d

def travel (p : Table) (bits x : ℕ) :=
  Cost.bind (size p) fun n =>
  Cost.bind (Seek.index (originAt p) n bits x) fun i =>
  Cost.bind (shift p x i) ret

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {p : E → Table} {bits x : E → ℕ}

theorem readOrigin : ReadDigit F originAt := by
  dsimp only [ReadDigit]
  certify_cost

theorem checkedTravel (hp : View F p) (hb : View F bits) (hx : View F x) :
    Checked F (fun z => keep z (travel (p z) (bits z) (x z))) := by
  unfold travel
  apply letKeep
  · exact .size hp
  have first := Seek.checkedIndex (E := E × ℕ) (readOrigin.focus (.comp (.fst .arg) hp))
    (.snd .arg) (.comp (.fst .arg) hb) (.comp (.fst .arg) hx)
  have expr : Expr F (fun z : Table × ℕ × ℕ => shift z.1 z.2.1 z.2.2) := by certify_cost
  have last := checkedKeepValue (E := (E × ℕ) × ℕ) (Expr.input
    (.pair (.comp (.fst (.fst .arg)) hp) (.pair (.comp (.fst (.fst .arg)) hx) (.snd .arg))) expr)
  exact .pipe first (.output last (.split (.comp .fst .fst) .arg))

end Syntax

theorem originAt_eq (p : Table) (i : ℕ) : originAt p i = (start p i,2) := rfl

theorem shift_eq (p : Table) (x i : ℕ) :
    shift p x i = (target p i+(x-start p i),5) := rfl

theorem travel_spec {L bits x : ℕ} {p : Table} {f : ℕ → ℕ} (t : Translates L f p)
    (size : p.size ≤ 2^bits) (lt : x < L) :
    (travel p bits x).1 = f x ∧ (travel p bits x).2 ≤ 11+12*bits := by
  let q := Seek.index (originAt p) p.size bits x
  have seek := Seek.index_spec (key := originAt p) (q := x) (c := 2) t.nonempty size
    (by simp [originAt_eq,t.origin]) (fun _ _ => le_rfl)
  obtain ⟨hi,low,high,cost⟩ := seek
  change q.1 < p.size at hi
  change start p q.1 ≤ x at low
  change q.1+1 < p.size → x < start p (q.1+1) at high
  change q.2 ≤ _ at cost
  have right : x < limit L p q.1 := by
    unfold limit
    split
    · exact high (by assumption)
    exact lt
  change (shift p x q.1).1 = _ ∧ 1+(q.2+((shift p x q.1).2+0+1)+1)+1 ≤ _
  rw [shift_eq]
  exact ⟨(t.translate hi low right).symm,by dsimp; omega⟩

end GMP.Tour
