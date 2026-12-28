import GMP.Queries.Classes.Cell

/-!
# Public addresses of a slot with two records

A row may represent two auxiliary edges. For a single exact
test the second registration may simply be a duplicate. There
are two physical addresses, even for equal records.
-/

namespace GMP.Queries.Classes

open GMP.Structures.GroupBy Keys.Index
open Anchor (Item)

abbrev Duo (R : Type) := ℕ × R × R
abbrev Table (R : Type) := ℕ → Duo R

variable {R : Type} {M b i j : ℕ} {x y : Row ℕ} {d : Duo R} {g g' : Table R}
  {v w : Multiset (Row ℕ)} {r : Row (Item R)} {p : Item R}

def side (d : Duo R) (i : ℕ) := if i%2 = 0 then d.2.1 else d.2.2

def send (b : ℕ) (d : Duo R) (x : Row ℕ) (i : ℕ) : Row (Item R) :=
  (x.1*(2*b)+i,number b d.1 x.2 (i/2),side d i)

def batch (b : ℕ) (d : Duo R) (x : Row ℕ) (n : ℕ) :=
  all n fun i => ({send b d x i} : Multiset _)

def stock (b : ℕ) (g : Table R) (v : Multiset (Row ℕ)) :=
  v.bind fun x => batch b (g x.1) x (2*b)

theorem batch_mem : r ∈ batch b d x j ↔ ∃ i < j, send b d x i = r := by
  simp only [batch,all_mem,Multiset.mem_singleton,eq_comm]

theorem batch_succ (b : ℕ) (d : Duo R) (x : Row ℕ) (n : ℕ) :
    batch b d x (n+1) = batch b d x n + {send b d x n} := all_succ _ _

theorem stock_mem : r ∈ stock b g v ↔
    ∃ x ∈ v, ∃ i < 2*b, send b (g x.1) x i = r := by
  simp only [stock,Multiset.mem_bind,batch_mem]

theorem stock_item : p ∈ (stock b g v).map Prod.snd ↔
    ∃ x ∈ v, ∃ i < b, (p.1 = number b (g x.1).1 x.2 i ∧
      (p.2 = (g x.1).2.1 ∨ p.2 = (g x.1).2.2)) := by
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨x,hx,i,hi,rfl⟩ := stock_mem.mp h
    refine ⟨x,hx,i/2,by omega,rfl,?_⟩
    simp only [send,side]
    split <;> simp
  · rintro ⟨x,hx,i,hi,c,q⟩
    rcases q with h|h
    · refine ⟨_,stock_mem.mpr ⟨x,hx,i*2,by omega,rfl⟩,Prod.ext ?_ ?_⟩
      · simpa [send] using c.symm
      · simpa [send,side] using h.symm
    · refine ⟨_,stock_mem.mpr ⟨x,hx,i*2+1,by omega,rfl⟩,Prod.ext ?_ ?_⟩
      · have e : (i*2+1)/2 = i := by omega
        simpa [send,e] using c.symm
      · have e : (i*2+1)%2 = 1 := by omega
        simpa [send,side,e] using h.symm

theorem stock_congr (b : ℕ) (eq : ∀ x ∈ v, g x.1 = g' x.1) :
    stock b g v = stock b g' v := by
  apply Multiset.bind_congr
  exact fun x h => by rw [eq x h]

theorem stock_cons (g : Table R) (b : ℕ) (x : Row ℕ) (v : Multiset (Row ℕ)) :
    stock b g (x ::ₘ v) = batch b (g x.1) x (2*b) + stock b g v := Multiset.cons_bind _ _ _

theorem batch_unique (d : Duo R) (b : ℕ) (x : Row ℕ) (j : ℕ) :
    ((batch b d x j).map Prod.fst).Nodup := by
  induction j with
  | zero => simp [batch]
  | succ j ih =>
    rw [batch_succ,Multiset.map_add,Multiset.map_singleton,Multiset.nodup_add]
    refine ⟨ih,by simp,Multiset.disjoint_left.mpr ?_⟩
    intro a ha hb
    obtain ⟨r,h,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := batch_mem.mp h
    have e := Multiset.mem_singleton.mp hb
    exact hi.ne (Nat.add_left_cancel e)

theorem stock_legal (h : Legal M v) (b : ℕ) (g : Table R) :
    Legal (M*(2*b)) (stock b g v) := by
  constructor
  · induction v using Multiset.induction_on with
    | empty => simp [stock]
    | cons x s ih =>
      rw [stock_cons,Multiset.map_add,Multiset.nodup_add]
      refine ⟨batch_unique _ _ _ _,ih (h.shrink (Multiset.le_cons_self _ _)),
        Multiset.disjoint_left.mpr ?_⟩
      intro a ha hb
      obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨r,hr,eq⟩ := Multiset.mem_map.mp hb
      obtain ⟨i,hi,rfl⟩ := batch_mem.mp hl
      obtain ⟨y,hy,j,hj,rfl⟩ := stock_mem.mp hr
      have e : y.1 = x.1 := (addr_unique hj hi eq).1
      have nd := h.distinct
      rw [Multiset.map_cons,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_map.mpr ⟨y,hy,e⟩)
  · intro a ha
    obtain ⟨x,hx,i,hi,rfl⟩ := stock_mem.mp ha
    exact (addr_limit hi _).trans_le (Nat.mul_le_mul_right _ (h.good x hx))

end GMP.Queries.Classes
