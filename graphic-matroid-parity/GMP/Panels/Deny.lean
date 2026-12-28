import GMP.Panels.Ban

/-!
# Excluding all positions of an indexed interval

The interval shift can be zero or one, so the code applies equally
to either slot without constructing a second copy of the lists.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n i base shift len : ℕ} (q : Directory S)

abbrev Filter (S : Type) := (ℕ × ℕ) × Ticket S

def reject (z : ℕ × Filter S) : Run (Filter S) :=
  let b := z.2.2.1.2
  Cost.bind (Cost.add z.2.1.1 z.1) fun j =>
  Cost.bind (Cost.read b.1 j 0) fun first =>
  Cost.bind (Cost.add first z.2.1.2) fun x =>
  frame (ban q) (z.2.1,z.2.2,x)

def deny (z : Ticket S × ℕ × ℕ) : Run (Ticket S) :=
  let g := z.2.1
  Cost.bind (Cost.read z.1.1.1.2 g 0) fun start =>
  Cost.bind (Cost.add g 1) fun next =>
  Cost.bind (Cost.read z.1.1.1.2 next 0) fun stop =>
  Cost.bind (Cost.sub stop start) fun len =>
  let p := bounded (reject q) (len,(start,z.2.2),z.1)
  (p.1.2,p.2)

theorem reject_checked : Checked Bit (reject q) := by
  certify_cost [Checked.frame (W := ℕ × ℕ) (ban_checked q)]

theorem deny_checked : Checked Bit (deny q) := by
  certify_cost [bounded_checked (reject_checked q)]

def denials (len i base shift : ℕ) (w : Ticket S) :=
  loopFrom (fun j z => reject q (j,z)) len i ((base,shift),w)

variable {q} {u : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b : Book} {x : Fin n} {xs : List (Fin n)}

theorem denials_step (q : Directory S) (s : Desk S) (len : ℕ)
    (look : item b.2 (base+i) + shift = x.val) :
    let t := ban q ((b,s),x.val)
    let v := denials q len (i+1) base shift t.1
    denials q (len+1) i base shift (b,s) = (v.1,t.2+8+v.2) := by
  unfold item at look
  simp only [denials,loopFrom,reject,Cost.bind,Cost.add,Cost.read,look,frame,Prod.mk.injEq,
    true_and]
  omega

theorem denials_spec (fit : Fits C u s) (loc : Located C b)
    (look : Listed b.2 base shift i xs) :
    let t := denials q xs.length i base shift (b,s)
    ∃ v, Fits C v t.1.2.2 ∧ Restricted u v b t.1.2.1 xs.toFinset ∧
      t.2 + fund C v t.1.2.2 ≤ fund C u s + (15*xs.length+1) := by
  induction xs generalizing i s b u with
  | nil => exact ⟨u,fit,by simpa [denials,loopFrom] using Restricted.refl u b,
      by simp [denials,loopFrom,add_comm]⟩
  | cons x xs ih =>
    obtain ⟨v,good,r,cost⟩ := ban_spec fit loc x
    have tail : Listed (ban q ((b,s),x.val)).1.1.2 base shift (i+1) xs := by
      intro j a eq
      unfold item
      rw [r.siblings]
      exact look.tail j _ eq
    obtain ⟨w,final,both,pay⟩ := ih good (r.located loc) tail
    rw [List.length_cons,denials_step q s xs.length look.head]
    refine ⟨w,final,?_,?_⟩
    · simpa only [List.toFinset_cons,Finset.singleton_union] using r.chain both
    · dsimp only
      rw [Nat.mul_succ]
      simp only [Prod.mk.eta] at pay
      omega

def RemovedAll (C : Catalog q n) (u : Front (Fin n)) (w : Ticket S)
    (X : Finset (Fin n)) (z : Run (Ticket S)) (cap : ℕ) : Prop :=
  ∃ v, Fits C v z.1.2 ∧ Restricted u v w.1 z.1.1 X ∧
    z.2 + fund C v z.1.2 ≤ fund C u w.2 + cap

def offset (b : Book) (k : ℕ) := b.1.2[k]?.getD 0

structure Bucket (b : Book) (k shift : ℕ) (xs : List (Fin n)) : Prop where
  len : offset b (k+1) - offset b k = xs.length
  listed : Listed b.2 (offset b k) shift 0 xs

theorem Bucket.deny {k : ℕ} (list : Bucket b k shift xs)
    (fit : Fits C u s) (loc : Located C b) :
    RemovedAll C u (b,s) xs.toFinset (Commit.deny q ((b,s),k,shift)) (15*xs.length+9) := by
  obtain ⟨v,good,r,pay⟩ := denials_spec fit loc list.listed
  have eq := list.len
  unfold offset at eq
  simp only [RemovedAll,Commit.deny,Cost.bind,Cost.read,Cost.add,Cost.sub,bounded,Cost.loop,
    eq]
  simp only [denials,offset] at good pay r
  exact ⟨v,good,r,by omega⟩

end GMP.Panels.Commit
