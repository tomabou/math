import GMP.Panels.Compared
import GMP.Panels.Forced
import GMP.Structures.Auto

/-!
# Restricted, scalar two-search comparison

If the second position is a private entrance with one possible lower
color, first ask about that entrance only. A hit allows an inquiry into
the first column *excluding* the discovered color. Neither query requires
access to the other numerical bit of a returned witness.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost UMP.Root

variable {S R J : Type} (q : Routine Bit (S × Request) (S × Reply))

def readPrivate (k : Keys) : Request := (k,3,free)
def readOuter (u : One) : Request := (u.1,4,exclude u.2)

def privatePair (s : S × Two) : Run (S × Signal) :=
  let a := s.2.1.2
  let b := s.2.2
  branch (ret b.1)
    (fun _ => ret (s.1,4,b.2.1,a.2.1))
    (fun _ => ret (s.1,3,a.2.2.1,a.2.1))

def privateNext (s : S × One) : Run (S × Signal) :=
  branch (ret s.2.2.1)
    (fun _ => Cost.bind (step q readOuter s) privatePair)
    (fun _ => ret (s.1,1,0,0))

def privateCompare (s : S × Keys) : Run (S × Signal) :=
  Cost.bind (step q readPrivate s) (privateNext q)

theorem privatePair_checked : Checked Bit (privatePair (S := S)) := by certify_cost

theorem privateNext_checked : Checked Bit (privateNext q) := by
  certify_cost [step_checked q (req := readOuter) (by certify_cost),privatePair_checked (S := S)]

theorem privateCompare_checked : Checked Bit (privateCompare q) := by
  certify_cost [step_checked q (req := readPrivate) (by certify_cost),privateNext_checked q]

/-- The payload of a merger is immaterial after the signal is generated. -/
def Indicates (addr : R → ℕ) (e : Event R) (code : Signal) : Prop :=
  match e with
  | .eraseLeft => code.1 = 0
  | .eraseRight => code.1 = 1
  | .equal => code.1 = 2
  | .mono _ => code.1 = 3
  | .down a b => code = (4,addr a,addr b)

namespace Lookup

variable (L : Lookup R)

/-- Only the three initial fields can be used by a restricted inquiry. -/
def Partial (j : ℕ) (ban : Bool × ℕ) (z : Reply) : Prop :=
  ∃ t, L.Answers j ban t ∧ z.1 = t.1 ∧ z.2.1 = t.2.1 ∧ z.2.2.1 = t.2.2.1

def Explains (u : Front J) (i : J) (z : Signal) : Prop :=
  ∃ e, Indicates L.address e z ∧ (Correct L.front L.c L.d e ∨
    ∃ D, e = .mono D ∧ u.Singleton i ∧ L.front.Hit L.d ∧
      L.front.On L.c D ∧ L.front.On L.d D)

variable {L} {u : Front J} {i j : J} {z : Signal} {A : Table R J}

theorem Explains.event (h : L.Explains u i z) (l : L.c = A i) (r : L.d = A j) :
    ∃ e, Answered A L.front u i j e ∧ Indicates L.address e z := by
  obtain ⟨e,code,law⟩ := h
  exact ⟨e,by rw [l,r] at law; exact law,code⟩

theorem Sound.explains (h : L.Sound z) (u : Front J) (i : J) : L.Explains u i z := by
  obtain ⟨e,valid,code⟩ := h
  refine ⟨e,?_,.inl valid⟩
  cases e with
  | mono D =>
    obtain ⟨_,_,_,_,hz⟩ := code
    rw [hz]
    rfl
  | eraseLeft | eraseRight | equal | down =>
    dsimp only at code
    rw [code]
    rfl

end Lookup

/-- The contract is required at exactly the two types of inquiries that
can occur. A failure of the first inquiry bypasses the second. -/
structure PrivateSpec (keys : Keys) (L : Lookup R) (rep : S → Prop)
    (bank : S → ℕ) (price : ℕ) : Prop where
  confined : ∃ D, L.front.On L.d D
  inside : ∀ s, rep s →
    let a := q.run (s,keys,3,free)
    rep a.1.1 ∧ L.Partial 1 free a.1.2 ∧ a.2 + bank a.1.1 ≤ bank s + price
  outside : ∀ s, rep s → ∀ i, L.front.keep i = true → L.d i ≠ 0 →
    let b := q.run (s,keys,4,exclude (L.report i))
    rep b.1.1 ∧ L.Partial 0 (exclude (L.report i)) b.1.2 ∧ b.2 + bank b.1.1 ≤ bank s + price

theorem privateCompare_eq (s : S) (k : Keys) :
    let a := q.run (s,k,3,free)
    let b := q.run (a.1.1,k,4,exclude a.1.2)
    privateCompare q (s,k) =
      if a.1.2.1 then
        ((b.1.1, if b.1.2.1 then (4,b.1.2.2.1,a.1.2.2.1)
          else (3,a.1.2.2.2.1,a.1.2.2.1)), a.2 + (0+(b.2+1+1)+1)+1)
      else ((a.1.1,1,0,0),a.2+1+1) := by
  simp only [privateCompare,privateNext,step,readPrivate,readOuter,privatePair,
    Cost.bind,branch,ret]
  by_cases ha : (q.run (s,k,3,free)).1.2.1 = true <;>
    by_cases hb : (q.run ((q.run (s,k,3,free)).1.1,k,4,exclude (q.run (s,k,3,free)).1.2)).1.2.1 = true <;>
    simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true]

variable {q} {k : Keys} {L : Lookup R} {rep : S → Prop}
  {bank : S → ℕ} {price : ℕ} {u : Front J} {i : J}

theorem PrivateSpec.run (h : PrivateSpec q k L rep bank price)
    (single : u.Singleton i) (s : S) (hs : rep s) :
    let z := privateCompare q (s,k)
    rep z.1.1 ∧ L.Explains u i z.1.2 ∧ z.2 + bank z.1.1 ≤ bank s + 2*price + 4 := by
  obtain ⟨D,onD⟩ := h.confined
  let a := q.run (s,k,3,free)
  obtain ⟨ha,⟨t,ht,fa,ra,ca⟩,cost⟩ := h.inside s hs
  dsimp only
  rw [privateCompare_eq]
  rcases ht.free_cases with ⟨miss,empty⟩ | ⟨x,hx,nx,rfl⟩
  · rw [fa,miss,ite_eq_right_of_eq_false _ _ (by decide)]
    exact ⟨ha,⟨.eraseRight,rfl,.inl empty⟩,by dsimp only; omega⟩
  change L.d x ≠ 0 at nx
  have eq := onD x hx nx
  have ban : exclude a.1.2 = exclude (L.report x) := congrArg (Prod.mk true) ca
  unfold a at ban
  rw [fa,ite_eq_left (show (L.report x).1 = true by rfl),ban]
  obtain ⟨hb,⟨w,hw,fb,rb,_⟩,spent⟩ := h.outside _ ha x hx nx
  refine ⟨hb,?_,by dsimp only; omega⟩
  rcases hw.except_cases with ⟨miss,cover⟩ | ⟨y,hy,ny,ne,rfl⟩
  · rw [fb,miss,ite_eq_right_of_eq_false _ _ (by decide)]
    exact ⟨.mono (L.front.tint x),rfl,.inr ⟨_,rfl,single,⟨x,hx,nx⟩,cover,eq.symm ▸ onD⟩⟩
  · change L.c y ≠ 0 at ny
    have zero : L.d y = 0 := by
      by_contra bad
      exact ne (eq.trans (onD y hy bad).symm)
    rw [fb,ite_eq_left (show (L.report y).1 = true by rfl),rb,ra]
    refine ⟨.down y x,rfl,.inl ⟨⟨hy,hx,ne.symm⟩,?_⟩⟩
    unfold Cross
    rw [zero,mul_zero]
    exact mul_ne_zero ny nx

end GMP.Panels.Dispatch
