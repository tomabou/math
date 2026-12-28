import GMP.Panels.CutEntry

/-!
# Draining the newly inactive Euler ranks into the two registries
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch Stack Commit

abbrev Row (S : Type) := Array ℕ × Ticket S
abbrev Schedule (S : Type) := Array ℕ × Row S

variable {S : Type} {n i : ℕ} (q : Directory S)

def dropOne (z : ℕ × Schedule S) : Run (Schedule S) :=
  Cost.bind (Cost.read z.2.1 z.1 0) fun k =>
  Cost.bind (Cost.read z.2.2.1 k 0) fun id =>
  let w := frame (remove q) ((z.2.1,z.2.2.1),z.2.2.2,id)
  ((w.1.1.1,w.1.1.2,w.1.2),w.2)

def drain (z : Schedule S) : Run (Row S) :=
  Cost.bind (Cost.size z.1) fun n =>
  let t := Commit.bounded (dropOne q) (n,z)
  (t.1.2,t.2)

theorem dropOne_checked : Checked Bit (dropOne q) := by
  certify_cost [Checked.frame (W := Array ℕ × Array ℕ) (remove_checked q)]

theorem drain_checked : Checked Bit (drain q) := by
  certify_cost [Commit.bounded_checked (dropOne_checked q)]

def drops (n i : ℕ) (s : Schedule S) := loopFrom (fun j z => dropOne q (j,z)) n i s

variable {q} {u : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b : Book} {a r : Array ℕ} {k : ℕ} {xs : List ℕ} {f : Map n}

def collect (f : Map n) (xs : List ℕ) : Finset (Fin n) :=
  xs.toFinset.biUnion fun x => ids (f x)

def At (a : Array ℕ) (i : ℕ) (xs : List ℕ) :=
  ∀ j x, xs[j]? = some x → a[i+j]? = some x

theorem At.tail (h : At a i (k::xs)) : At a (i+1) xs := by
  intro j x eq
  rw [show i+1+j=i+(j+1) by omega]
  exact h (j+1) _ eq

theorem drops_step (q : Directory S) (b : Book) (s : Desk S) (m : ℕ)
    (named : Named r f) (look : a[i]? = some k) :
    let h := remove q ((b,s),encode (f k))
    let t := drops q m (i+1) (a,r,h.1)
    drops q (m+1) i (a,r,b,s) = (t.1,h.2+6+t.2) := by
  have e := (named k).1
  unfold read at e
  simp only [drops,loopFrom,dropOne,Cost.bind,Cost.read,look,Option.getD_some,e,frame,
    Prod.mk.injEq,true_and]
  omega

theorem At.drops (listed : At a i xs) (named : Named r f) (fit : Fits C u s)
    (loc : Located C b) :
    let z := Cuts.drops q xs.length i (a,r,b,s)
    z.1.2.1 = r ∧ RemovedAll C u (b,s) (collect f xs) (z.1.2.2,z.2) (25*xs.length+1) := by
  induction xs generalizing b s u i with
  | nil =>
    exact ⟨rfl,u,fit,by simpa [collect,Cuts.drops,loopFrom] using Restricted.refl u b,
      by simp [Cuts.drops,loopFrom,add_comm]⟩
  | cons k xs ih =>
    obtain ⟨v,ok,h,cost⟩ := remove_spec fit loc (named k).2
    obtain ⟨same,w,good,l,pay⟩ := ih listed.tail ok (h.located loc)
    rw [List.length_cons,drops_step q (i := i) b s xs.length named (listed 0 k rfl)]
    refine ⟨same,w,good,?_,?_⟩
    · simpa only [collect,List.toFinset_cons,Finset.biUnion_insert,Prod.mk.eta] using h.chain l
    · simp only [Prod.mk.eta] at cost pay ⊢
      rw [Nat.mul_succ]
      omega

theorem drain_spec (a : Array ℕ) (named : Named r f) (fit : Fits C u s)
    (loc : Located C b) :
    let z := drain q (a,r,b,s)
    z.1.1 = r ∧ RemovedAll C u (b,s) (collect f a.toList) (z.1.2,z.2) (25*a.size+3) := by
  have atZero : At a 0 a.toList := by intro j x h; simpa using h
  obtain ⟨same,w,good,l,pay⟩ := atZero.drops named fit loc
  rw [Array.length_toList] at same good l pay
  refine ⟨same,w,good,l,?_⟩
  simp only [drain,Cost.bind,Cost.size,Commit.bounded,Cost.loop,drops] at pay ⊢
  omega

end GMP.Panels.Cuts
