import GMP.Panels.ShortRun

/-!
# Carrying the commitment data through stack searches

The frozen book, sibling table, ledger, and dynamic cuts are never
passed to the numerical search code. They are retained by a frame.
-/

namespace GMP.Panels.Commit.Frame

open GMP.Cost Colors Dispatch Stack

variable (W : Type) {S X Y : Type}

def editRun (r : Routine Bit (S × X) S) (x : (W × S) × X) : Run (W × S) :=
  frame r.run (x.1.1,x.1.2,x.2)

def queryRun (r : Routine Bit (S × X) (S × Y)) (x : (W × S) × X) :
    Run ((W × S) × Y) :=
  let t := frame r.run (x.1.1,x.1.2,x.2)
  (((t.1.1,t.1.2.1),t.1.2.2),t.2)

theorem editRun_checked (r : Routine Bit (S × X) S) : Checked Bit (editRun W r) := by
  certify_cost [Checked.frame (W := W) r.checked]

theorem queryRun_checked (r : Routine Bit (S × X) (S × Y)) : Checked Bit (queryRun W r) := by
  certify_cost [Checked.frame (W := W) r.checked]

def carry (r : Routine Bit (S × X) S) : Routine Bit ((W × S) × X) (W × S) :=
  ⟨editRun W r,editRun_checked W r⟩

def query (r : Routine Bit (S × X) (S × Y)) : Routine Bit ((W × S) × X) ((W × S) × Y) :=
  ⟨queryRun W r,queryRun_checked W r⟩

def directory (q : Directory S) : Directory (W × S) :=
  ⟨query W q.seek,carry W q.erase,carry W q.merge,carry W q.insert,
    carry W q.advance,carry W q.dispose⟩

def service (D : Service S) : Service (W × S) :=
  ⟨directory W D.directory,query W D.classify⟩

def tools (H : Short.Tools S) : Short.Tools (W × S) :=
  ⟨query W H.cross,carry W H.repair,query W H.kind⟩

variable {W} {n : ℕ} {q : Directory S} {B : Board (Fin n)}

theorem add_credit {x y z k : ℕ} (h : x + y ≤ z + k) (extra : ℕ) :
    x + (extra + y) ≤ extra + z + k := by omega

def catalog (C : Catalog q n) (seed : Front (Fin n)) (ok : W → Prop) (credit : W → ℕ) :
    Catalog (directory W q) n where
  level := C.level
  valid u z := (ok z.1 ∧ seed.Refines u) ∧ C.valid u z.2
  credit u z := credit z.1 + C.credit u z.2
  price := C.price
  remove := by
    intro u z valid i active
    obtain ⟨next,paid⟩ := C.remove u _ valid.2 i active
    exact ⟨⟨⟨valid.1.1,valid.1.2.trans (u.refines_erase i)⟩,next⟩,add_credit paid _⟩
  combine := by
    intro u z valid i j req loc
    obtain ⟨next,paid⟩ := C.combine u _ valid.2 i j req loc
    exact ⟨⟨⟨valid.1.1,valid.1.2.trans (u.refines_join i j)⟩,next⟩,add_credit paid _⟩

theorem fits {C : Catalog q n} {seed : Front (Fin n)} {ok : W → Prop} {credit : W → ℕ}
    {u : Front (Fin n)} {w : W} {s : S} {r : Store} :
    Fits (catalog C seed ok credit) u ((w,s),r) ↔ (ok w ∧ seed.Refines u) ∧ Fits C u (s,r) :=
  ⟨fun h => ⟨h.service.1,h.roster,h.service.2,h.same⟩,
    fun h => ⟨h.2.roster,⟨h.1,h.2.service⟩,h.2.same⟩⟩

theorem fund_eq (C : Catalog q n) (seed : Front (Fin n)) (ok : W → Prop) (credit : W → ℕ)
    (u : Front (Fin n)) (w : W) (s : S) (r : Store) :
    fund (catalog C seed ok credit) u ((w,s),r) = credit w + fund C u (s,r) := by
  simp only [fund,potential,reserve,rate,catalog,Nat.add_assoc]

end GMP.Panels.Commit.Frame
