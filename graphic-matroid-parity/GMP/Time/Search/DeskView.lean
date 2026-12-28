import GMP.Time.Search.OrbitPrice

/-!
# A physical local graph and one orientation of its clocks
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

abbrev Panel := Kit × Array ℕ × Values3
abbrev Face := Lamps × Turn.Parts × ℕ × ℕ
abbrev Query := Panel × Bool × ℕ × Face
abbrev Mix := Bool × ℕ × Face
abbrev Stack := Face × Face
abbrev Data := Stack × ℕ
abbrev Events := Array Signal

def ledger (f : Face) : Ledger := (f.2.1.1,f.2.2)

def clear (s : Phase) : Phase := ⟨s.equiv,s.issued,fun _ _ => False⟩

structure Ready (b : System) (p : Panel) : Prop where
  table : Kit.Valid b.k p.1
  entries : Records b.k b.n b.z p.2.2
  levels : ∀ i < b.n, p.2.1[i]? = some (level (b.z i))

structure Stored (b : System) (s : Phase) (C : Mini.Rel) (f : Face) : Prop where
  active : Lights b.k b.high b.low f.1
  shown : s.Shows b.k (ledger f)
  copy : Represents b.k f.2.1.2 C
  valid : Equivalence C
  funds : Paid b s.equiv s.issued

theorem kit_cell : Cost.Cell Bit Kit := .pair (.scalar (.pair .index .index)) (.ref (.scalar sheet_scalar))

theorem panel_cell : Cost.Cell Bit Panel := by
  exact .pair kit_cell (.pair (.ref (.scalar .index)) (.scalar (by repeat' constructor)))

theorem face_scalar : Scalar Bit Face := by repeat' constructor
theorem data_scalar : Scalar Bit Data := by repeat' constructor

def empty (t : Kit) : Run Face :=
  Cost.bind (diag t) fun r => ret ((0,0),(r,r),0,0)

def plain : Phase := ⟨Eq,fun _ _ => False,fun _ _ => False⟩

theorem empty_expr : Expr Bit empty := by certify_cost [diag_expr]
theorem empty_cost (t : Kit) : (empty t).2 = 7 := rfl

variable {b : System} {p : Panel} {s : Phase} {C : Mini.Rel} {f : Face}

theorem empty_spec (g : Ready b p) (h : Good b)
    (hi : ∀ i, ¬b.high i) (lo : ∀ i, ¬b.low i) :
    Stored b plain Eq (empty p.1).1 := by
  have a := Lights.dark b.k
  have E := g.table.diag
  generalize z : (diag p.1).1 = q at E
  simp only [empty,Cost.bind,ret,z]
  refine ⟨⟨a.high.congr ?_,a.low.congr ?_⟩,
    ⟨eq_equivalence,E,Represents.zero _,Represents.zero _⟩,
    E,eq_equivalence,.initial h⟩
  · simp [square,hi]
  simp [square,lo]

end GMP.Search.Desk

