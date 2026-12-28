import GMP.Near.Prefix.Table

/-!
# Lifting a child backend to lists of children

Only one cursor is fetched and replaced per call. The backend of
the next layer has the same type of contract. In particular its
answer remains usable by any number of different parent lists.
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit

abbrev Request (E : Type) := (E × Table) × ℕ

variable {E : Type}

def lookup (b : Backend E) (z : Request E) : Run ((E × Table) × Pair) :=
  Cost.bind (Cost.read z.1.2 z.2 (0,0,0)) fun c =>
  Cost.bind (inspect b (z.1.1,c)) fun s =>
  let t := Cost.write z.1.2 z.2 s.2.1
  (((s.1,t.1),s.2.2),t.2)

theorem scalar (F : Type) : Scalar F Cursor := .pair .index (.pair .index .index)

theorem checkedLookup (b : Backend E) : Checked Bit (lookup b) := by
  have first : Move Bit (fun v : Request E × Cursor =>
      ((v.1.1.2,v.1.2),v.1.1.1,v.2)) := by certify_cost
  have pre : Move Bit (fun v : (Table × ℕ) × State E =>
      ((v.2.1,v.2.2.2),v.1.1)) := by certify_cost
  have post : Move Bit (fun v : (E × Pair) × Table =>
      ((v.1.1,v.2),v.1.2)) := by certify_cost
  have store := Checked.update (scalar Bit) pre
    (.snd (.fst .arg)) (.fst (.snd (.snd .arg)))
  exact .bind (.read (scalar Bit) (.snd (.fst .arg)) (.snd .arg)
      (.lit (scalar Bit) (0,0,0)))
    (.pipe (.input first (.frame (checkedInspect b))) (.output store post))

def Backend.layer (b : Backend E) : Backend (E × Table) where
  same z := b.same (z.1.1,z.2)
  get := lookup b
  checkedSame := .input (.pair (.fst (.fst .arg)) (.snd .arg)) b.checkedSame
  checkedGet := checkedLookup b

def rate (M N C : ℕ) := M+N+C+8

variable {b : Backend E} {W : World E} {d : Directory} {M N C A : ℕ} {t : Table}

theorem replace_charge (A i : ℕ) (hi : i < t.size) (c : Cursor)
    {cost start final : ℕ}
    (h : cost+final+A*credit c ≤ start+A*credit (cursor t i)+2*A+8) :
    1+(cost+1+1)+1 + (final+A*total (t.setIfInBounds i c)) ≤
      2*A+12+(start+A*total t) := by
  have eq := congrArg (fun x => A*x) (total_set hi c)
  simp only [Nat.mul_add] at eq
  omega

theorem Laws.layer (bd : Bound b M N) (h : Laws b W C) (d : Directory) :
    Laws b.layer (W.layer d (rate M N C)) (2*rate M N C+12) := by
  constructor
  · intro s ok i j hi hj
    exact h.same _ ok.1 i j (ok.2.listed.known hi) (ok.2.listed.known hj)
  intro s ok i hi
  obtain ⟨e,t⟩ := s
  change W.valid e ∧ Stored W d t at ok
  change i < d.size at hi
  have here := ok.2.saved i hi
  obtain ⟨valid,saved,answer,pay⟩ := inspect_spec bd h ok.1 here
  change let z := lookup b ((e,t),i)
         (W.valid z.1.1.1 ∧ Stored W d z.1.1.2) ∧
           Describes W.color (W.Inside (span d i)) z.1.2 ∧
           z.2 + (W.bank z.1.1.1 + rate M N C*total z.1.1.2) ≤
             2*rate M N C+12+(W.bank e + rate M N C*total t)
  simp only [lookup,Cost.bind,Cost.read,Cost.write]
  refine ⟨⟨valid,ok.2.set hi saved⟩,answer,?_⟩
  exact replace_charge (rate M N C) i (hi.trans_eq ok.2.size.symm) _ pay

end GMP.Near.Prefix
