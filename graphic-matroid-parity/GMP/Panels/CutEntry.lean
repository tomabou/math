import GMP.Panels.Deny
import GMP.Panels.CutErase

/-!
# Removing the two addresses belonging to one forbidden unit

A zero entry in the inverse rank table denotes an Euler time not
assigned to any scanned unit. The second address can be inactive
already if the unit lies off center.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch Stack Commit

abbrev Cell (n : ℕ) := Option (Fin n × Fin n)
abbrev Map (n : ℕ) := ℕ → Cell n

def encode {n : ℕ} : Cell n → ℕ
  | none => 0
  | some (x,_) => x.val

def ids {n : ℕ} : Cell n → Finset (Fin n)
  | none => ∅
  | some (x,y) => {x,y}

def Pairwise {n : ℕ} (a : Cell n) :=
  ∀ x y, a = some (x,y) → 0 < x.val ∧ y.val = x.val+1

def Named {n : ℕ} (r : Array ℕ) (f : Map n) :=
  ∀ i, read r i = encode (f i) ∧ Pairwise (f i)

variable {S : Type} {n : ℕ} (q : Directory S)

def remove (z : Ticket S × ℕ) : Run (Ticket S) :=
  branch (Cost.eq z.2 0) (fun _ => ret z.1) fun _ =>
  Cost.bind (Cost.add z.2 1) fun y =>
  Cost.bind (frame (ban q) (y,z)) fun t =>
  ban q (t.2,t.1)

theorem remove_checked : Checked Bit (remove q) := by
  certify_cost [Checked.frame (W := ℕ) (ban_checked q),ban_checked q]

variable {q} {u : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b : Book} {x y : Fin n} {g : Cell n}

theorem remove_spec (fit : Fits C u s) (loc : Located C b) (ok : Pairwise g) :
    RemovedAll C u (b,s) (ids g) (remove q ((b,s),encode g)) 19 := by
  cases g with
  | none =>
    simp only [remove,encode,ids,branch,ret,Cost.eq,decide_true,ite_true]
    exact ⟨u,fit,.refl _ _,by dsimp only; omega⟩
  | some p =>
    obtain ⟨x,y⟩ := p
    obtain ⟨pos,next⟩ := ok _ _ rfl
    obtain ⟨v,good,h,cost⟩ := ban_spec fit loc x
    obtain ⟨w,final,k,pay⟩ := ban_spec good (h.located loc) y
    simp only [remove,encode,ids,branch,Cost.eq,pos.ne',decide_false,Bool.false_eq_true,
      ite_false,Cost.bind,Cost.add,frame,← next]
    refine ⟨w,final,?_,?_⟩
    · simpa only [Finset.singleton_union,Prod.mk.eta] using h.chain k
    · simp only [Prod.mk.eta] at pay
      dsimp only
      omega

end GMP.Panels.Cuts
