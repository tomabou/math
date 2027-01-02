import NR15.Flag.Short
import NR53.GridCost

/-! Online assembly of the factors. One stage gives either no action
or a source index and a coefficient for the current target. The number
of stages can be much smaller than the number of sources. Repeated
source indices and cancellations are allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open Finset NR53

abbrev Event (F : Type) := Bool × ℕ × F
abbrev Line (F : Type) := Mem Bool × Mem F × Ids

variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {T : I → ℝ} {m n i j k : ℕ}

def start : Line F := (fun _ => false,fun _ => 0,0,fun _ => 0)

def add (e : Event F) (x : Line F) : Line F :=
  if e.1 then
    let k := e.2.1
    (store x.1 k true,store x.2.1 k (x.2.1 k + e.2.2),
      if x.1 k then x.2.2 else pushId k x.2.2)
  else x

def build (z : Mem (Event F)) := scan start (fun i x => add (z i) x)

def hits (z : Mem (Event F)) (n : ℕ) := (range n).filter (fun i => (z i).1)

def reached (z : Mem (Event F)) (n k : ℕ) := ∃ i < n, (z i).1 ∧ (z i).2.1 = k

def Legal (z : Mem (Event F)) (n m : ℕ) :=
  ∀ i < n, (z i).1 → (z i).2.1 < m

structure Good (m : ℕ) (x : Line F) : Prop where
  listed : Lists x.1 m x.2.2
  support : ∀ k, x.2.1 k ≠ 0 → x.1 k = true

variable {x : Line F} {e : Event F} {z : Mem (Event F)}

theorem start_ok : Good m (start : Line F) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> simp [start]

theorem list_new {u : Mem Bool} {d : Ids} (h : Lists u m d) (a : i < m) (b : ¬ u i) :
    Lists (store u i true) m (pushId i d) := by
  have v (j : ℕ) (hj : j < d.1) : d.2 j ≠ i := by
    intro eq
    exact b (eq ▸ (h.valid j hj).2)
  constructor
  · intro j hj
    change j < d.1+1 at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with l|l
    · simp [l,pushId,a]
    · simp only [pushId,store_other _ _ l.ne,store_other _ _ (v _ l)]
      exact h.valid _ l
  · intro j hj hj'
    by_cases t : j = i
    · exact ⟨d.1,Nat.lt_succ_self _,(store_same _ _ _).trans t.symm⟩
    rw [store_other _ _ t] at hj'
    obtain ⟨k,hk,eq⟩ := h.all j hj hj'
    exact ⟨k,Nat.lt_succ_of_lt hk,(store_other _ _ hk.ne).trans eq⟩
  · intro j hj k hk eq
    simp only [pushId,store] at hj hk eq
    split_ifs at eq
    · omega
    · exact (v k (by omega) eq.symm).elim
    · exact (v j (by omega) eq).elim
    · exact h.inject j (by omega) k (by omega) eq

theorem Good.add (h : Good m x) (a : e.1 → e.2.1 < m) : Good m (add e x) := by
  by_cases b : e.1
  · simp only [Assembly.add,b,ite_true]
    constructor
    · split
      next c =>
        have v : store x.1 e.2.1 true = x.1 := by
          funext t
          by_cases eq : t = e.2.1
          · rw [eq,store_same,c]
          · rw [store_other _ _ eq]
        rw [v]
        exact h.listed
      next c => exact list_new h.listed (a b) c
    · intro j hj
      dsimp only at hj ⊢
      by_cases t : j = e.2.1
      · rw [t,store_same]
      · rw [store_other _ _ t] at hj ⊢
        exact h.support j hj
  · simpa [Assembly.add,b,ite_false] using h

theorem legal_build (h : Legal z n m) : Good m (build z n) := by
  induction n with
  | zero => exact start_ok
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem selected (z : Mem (Event F)) (n k : ℕ) :
    (build z n).1 k = true ↔ reached z n k := by
  induction n with
  | zero => simp [build,scan,start,reached]
  | succ n ih =>
    have u : reached z (n+1) k ↔ reached z n k ∨ (z n).1 ∧ (z n).2.1 = k := by
      unfold reached
      simp only [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq]
      constructor
      · rintro ⟨i,hi,g⟩
        rcases hi with v|rfl
        · exact .inl ⟨_,v,g⟩
        · exact .inr g
      · rintro (⟨i,hi,g⟩|g)
        · exact ⟨_,.inl hi,g⟩
        · exact ⟨_,.inr rfl,g⟩
    rw [u,← ih]
    change (add (z n) (build z n)).1 k = true ↔ _
    by_cases a : (z n).1
    · by_cases v : (z n).2.1 = k
      · simp [add,a,v]
      · simp [add,a,v,store_other _ _ (Ne.symm v)]
    · simp [add,a]

theorem length (z : Mem (Event F)) (n : ℕ) : (build z n).2.2.1 ≤ #(hits z n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (add (z n) (build z n)).2.2.1 ≤ _
    unfold hits at *
    by_cases a : (z n).1
    · rw [range_add_one,filter_insert,ite_eq_left a,card_insert_of_notMem]
      · simp only [add,a,ite_true]
        split
        · exact ih.trans (Nat.le_succ _)
        · exact Nat.succ_le_succ ih
      · simp
    · rw [range_add_one,filter_insert,ite_eq_right a]
      simpa [add,a] using ih

def term (e : Event F) (Y : Grid F) (j : ℕ) := if e.1 then e.2.2 * Y e.2.1 j else 0
def eval (x : Line F) (Y : Grid F) (m j : ℕ) :=
  ∑ k : Fin m, x.2.1 k.val * Y k.val j

theorem eval_add (Y : Grid F) (h : e.1 → e.2.1 < m) :
    eval (add e x) Y m j = eval x Y m j + term e Y j := by
  by_cases a : e.1
  · let u : Fin m := ⟨_,h a⟩
    have l (k : Fin m) : (add e x).2.1 k.val * Y k.val j =
        x.2.1 k.val * Y k.val j + if k = u then term e Y j else 0 := by
      by_cases v : k = u
      · simp [v,u,add,term,a,add_mul]
      · have ne : k.val ≠ e.2.1 := fun q => v (Fin.ext q)
        simp [add,a,store_other _ _ ne,v]
    simp [eval,l,sum_add_distrib]
  · simp [add,term,a]

theorem eval_build (Y : Grid F) (h : Legal z n m) :
    eval (build z n) Y m j = ∑ t ∈ range n, term (z t) Y j := by
  induction n with
  | zero => simp [eval,build,scan,start]
  | succ n ih =>
    change eval (add (z n) (build z n)) Y m j = _
    rw [eval_add Y (h n (by omega)),ih (fun i hi => h i (by omega)),sum_range_succ]

end NR15.Flag.Assembly
