import GMP.Panels.Disable

/-!
# Reusing the same interval loop on shell-owner lists

Only the two array references for the interval lists are exchanged.
There is no duplication of the metadata, row or permission arrays.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n H shift : ℕ} (q : Directory S)

abbrev Collection (S : Type) := Groups × Ticket S

def Book.index (b : Book) : Groups := (b.1.2,b.2.1)
def Book.rekey (b : Book) (r : Groups) : Book := ((b.1.1,r.1),r.2,b.2.2)

def groupBan (p : Collection S × ℕ × ℕ) : Run (Collection S) :=
  let b := p.1.2.1
  let t := frame (deny q) (b.index,(b.rekey p.1.1,p.1.2.2),p.2)
  ((t.1.2.1.index,t.1.2.1.rekey t.1.1,t.1.2.2),t.2)

theorem groupBan_checked : Checked Bit (groupBan q) := by
  unfold groupBan Book.index Book.rekey
  certify_cost [Checked.frame (W := Groups) (deny_checked q)]

variable {q} {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {x : Fin n} {xs : List (Fin n)} {r : Groups}
  {X : Finset (Fin n)}

def Interval (r : Groups) (H shift : ℕ) (xs : List (Fin n)) : Prop :=
  ∀ b : Book, Bucket (b.rekey r) H shift xs

def Cleared (C : Catalog q n) (u : Front (Fin n)) (w : Collection S)
    (X : Finset (Fin n)) (z : Run (Collection S)) (cap : ℕ) : Prop :=
  z.1.1 = w.1 ∧ RemovedAll C u w.2 X (z.1.2,z.2) cap

theorem Restricted.original (h : Restricted u v (b.rekey r) c X) :
    c.index = r ∧ Restricted u v b (c.rekey b.index) X := by
  have e := congrArg Prod.fst h.layout
  refine ⟨Prod.ext (congrArg Prod.snd h.layout) h.siblings,
    h.colors,h.pending,Prod.ext e rfl,rfl,h.access⟩

theorem Interval.groupBan (list : Interval r H shift xs) (fit : Fits C u s)
    (loc : Located C b) :
    Cleared C u (r,b,s) xs.toFinset (Commit.groupBan q ((r,b,s),H,shift)) (15*xs.length+9) := by
  obtain ⟨v,ok,t,pay⟩ := (list b).deny fit loc
  exact ⟨t.original.1,v,ok,t.original.2,pay⟩

theorem interval_of_closures {a : Array Meta} (ok : Closures.Listed a r)
    (pos : 0 < H) (bound : H+1 < a.size)
    (record : xs.map Fin.val = (Closures.members a H).map (· + shift)) :
    Interval r H shift xs := by
  have e := congrArg List.length record
  simp only [List.length_map] at e
  intro b
  refine ⟨(ok.length pos bound).symm.trans e.symm,?_⟩
  intro i y hy
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hy).choose
  have eq := ok.item pos bound i (hi.trans_eq e)
  have look := congrArg (fun l : List ℕ => l[i]?) record
  simp only [List.getElem?_map,hy,Option.map_some,eq] at look
  rw [Nat.zero_add]
  exact (Option.some.inj look).symm

end GMP.Panels.Commit
