import GMP.Trail.Stride

/-!
# Correctness of each successive scalar write
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas}

def Filled (a : Atlas) (r : ℕ) :=
  ∀ {k i l}, Track (link a.1) a.1.size i l → k*a.1.size+i < r → jumpAt a k i = jump k l

theorem Filled.next (h : Filled d (k*d.1.size+i)) (t : Track (link d.1) d.1.size i l) :
    assemble (k*d.1.size+i,d) = jump k l := by
  cases k with
  | zero => simpa only [zero_mul,zero_add] using base d t
  | succ k =>
    rw [double _ _ _ t.bound]
    have tail := t.drop (2^k)
    have a := tail.bound
    have b := t.bound
    have x := h (k := k) t (by rw [Nat.succ_mul]; omega)
    rw [x]
    exact (congrArg (stitch (jump k l)) (h tail (by rw [Nat.succ_mul]; omega))).trans (twice k l)

theorem Filled.more (h : Filled d N) (lt : N < d.2.size) :
    Filled (place (N,d)).1 (N+1) := by
  rw [place_eq]
  intro k i l t before
  change k*d.1.size+i < N+1 at before
  change Track (link d.1) d.1.size i l at t
  change (d.2.setIfInBounds N (assemble (N,d)))[k*d.1.size+i]?.getD _ = _
  rcases (Nat.lt_succ_iff.mp before).eq_or_lt with eq|prev
  · subst N
    rw [Array.getElem?_setIfInBounds_self,ite_eq_left lt]
    exact h.next t
  · rw [Array.getElem?_setIfInBounds_ne prev.ne']
    exact h t prev

structure Ready (d : Atlas) (j : ℕ) : Prop where
  limit : d.1.size ≤ 2^j
  read : ∀ {k i l}, k ≤ j → Track (link d.1) d.1.size i l → jumpAt d k i = jump k l

theorem Filled.ready (h : Filled d ((j+1)*d.1.size)) (high : d.1.size ≤ 2^j) :
    Ready d j := by
  refine ⟨high,?_⟩
  intro k i l le t
  apply h t
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_right d.1.size le
  have := t.bound
  omega

abbrev Phase := ℕ × Atlas

def insert (z : ℕ × Phase) : Run Phase :=
  Cost.frame place (z.2.1,(z.1,z.2.2))

theorem insert_checked : Checked Bit insert := by certify_cost [place_checked]

def fill (z : Phase) : Run Phase := Cost.loop z.1 (fun i s => insert (i,s)) z

theorem fill_checked : Checked Bit fill := .loop (.fst .arg) insert_checked

theorem progress (rate : ∀ z, (assembler.run z).2 ≤ b) (a : Phase) (n : ℕ) (le : n ≤ a.2.2.size) :
    let z := Cost.loop n (fun i s => insert (i,s)) a
    z.1.1 = a.1 ∧ z.1.2.1 = a.2.1 ∧ z.1.2.2.size = a.2.2.size ∧
      Filled z.1.2 n ∧ z.2 ≤ 1+n*(b+4) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,fun _ lt => by omega,by simp [Cost.loop,Cost.loopFrom]⟩
  | succ n ih =>
    let w := Cost.loop n (fun i s => insert (i,s)) a
    obtain ⟨eq,x,y,h,c⟩ := ih (Nat.le_of_succ_le le)
    have lt : n < w.1.2.2.size := by rw [show w.1.2.2.size = _ from y]; exact le
    rw [Cost.loop_succ]
    refine ⟨eq,?_,?_,h.more lt,?_⟩
    · change (place (n,w.1.2)).1.1 = _
      rw [place_eq]; exact x
    · change (place (n,w.1.2)).1.2.size = _
      rw [place_eq,Array.size_setIfInBounds]; exact y
    · change w.2 + (place (n,w.1.2)).2 + 2 ≤ _
      rw [place_eq,Nat.succ_mul]
      have := rate (n,w.1.2)
      change w.2 ≤ _ at c
      omega

end GMP.Trail
