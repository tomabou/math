import NR53.ForceHeavy
import NR53.GateProgram
import NR53.PairCoverage
import NR53.GateActual

/-! The two input strips contain every potentially nonzero contact of a heavy variable. The general fan layout is retained on the two prefixes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
section
open Matrix Finset Skew Skew.Fan Rack Ordinary
namespace Heavy
variable {F : Type} [Field F]
variable {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}

section

def lft (x : Heavy F) (i : Fin x.a) : Fin x.count :=
  ⟨x.q+i.val,by unfold count; omega⟩
def rgt (x : Heavy F) (i : Fin x.b) : Fin x.count :=
  ⟨x.q+x.a+i.val,by unfold count; omega⟩

def Low (x : Heavy F) (r : Bool) (n : ℕ) := n < if r then x.c else x.d

structure Fringe (x : Heavy F) (D : Fan I (Fin x.count) (Fin x.h))
    (f : Fin x.p × Bool → I) (row : Bool ⊕ I → Bool) (num : Bool ⊕ I → ℕ)
    (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F) : Prop extends Panel.Layout x.base D f row num B where
  gates : ∀ i, x.Low (row (.inl i)) (num (.inl i))
  singles : ∀ j, num (.inr (f j)) < x.d
  small : ∀ j : Fin x.count, j.val < x.q → x.Low (D.row j) (num (.inr (D.pos j)))
  rowAt : ∀ i, D.row (x.lft i) = true ∧ num (.inr (D.pos (x.lft i))) = x.c+i.val
  colAt : ∀ i, D.row (x.rgt i) = false ∧ num (.inr (D.pos (x.rgt i))) = x.d+i.val
  ltag : ∀ i j, D.side (x.lft i) = D.side (x.lft j)
  rtag : ∀ i j, D.side (x.rgt i) = D.side (x.rgt j)
  void : ∀ i < x.a, ∀ j < x.b, x.data (x.c+i) (x.d+j) = 0

omit [Field F] in
theorem parts (j : Fin x.count) :
    j.val < x.q ∨ (∃ i, j = x.lft i) ∨ ∃ i, j = x.rgt i := by
  have p := j.isLt
  unfold count at p
  by_cases v : j.val < x.q
  · exact .inl v
  by_cases s : j.val < x.q+x.a
  · exact .inr (.inl ⟨⟨j.val-x.q,by omega⟩,Fin.ext (by simp only [lft]; omega)⟩)
  exact .inr (.inr ⟨⟨j.val-(x.q+x.a),by omega⟩,Fin.ext (by simp only [rgt]; omega)⟩)

omit [Field F] in
theorem slots (j : Fin (x.nr y)) :
    j.val < x.q ∨ (∃ i < y.1.1, j.val = x.q+i) ∨
    ∃ i < y.2.1, j.val = x.q+y.1.1+i := by
  have p := j.isLt
  unfold nr at p
  by_cases v : j.val < x.q
  · exact .inl v
  by_cases s : j.val < x.q+y.1.1
  · exact .inr (.inl ⟨j.val-x.q,by omega,by omega⟩)
  exact .inr (.inr ⟨j.val-(x.q+y.1.1),by omega,by omega⟩)

end

/-! Every queried compressed position decodes to the old number. Unused ambient coordinates need no allocation. -/
section

def whereAt (x : Heavy F) (y : Ids × Ids) (r : Bool) (n i : ℕ) : Prop :=
  if r then i < x.c+y.1.1 ∧ expandId x.c y.1 i = n
  else i < x.d+y.2.1 ∧ expandId x.d y.2 i = n

def index (x : Heavy F) (y : Ids × Ids) (r : Bool) (n : ℕ) : ℕ :=
  if r then contractId x.c y.1 n else contractId x.d y.2 n

variable {r : Bool} {n i : ℕ}
omit [Field F] in
theorem Low.whereAt (v : x.Low r n) (y : Ids × Ids) : x.whereAt y r n n := by
  cases r <;> simp [Low] at v <;> simp [Heavy.whereAt,expandId,v] <;> omega

omit [Field F] in
theorem Ranges.loc (a : Ranges x y) (v : x.whereAt y r n i) : x.index y r n = i := by
  cases r
  · change i < x.d+y.2.1 ∧ expandId x.d y.2 i = n at v
    exact v.2 ▸ a.right.contract v.1
  · change i < x.c+y.1.1 ∧ expandId x.c y.1 i = n at v
    exact v.2 ▸ a.left.contract v.1

theorem Fringe.shared (g : Fringe x D f row num B) (a : Ranges x y)
    (j : Fin (x.nr y)) :
    let k := a.embed j
    let n := num (.inr (D.pos k))
    x.whereAt y (D.row k) n (x.update y j.val).1 ∧
      (x.update y j.val).2 = (D.row k,2*(D.side k).1.val+leg (D.side k).2) := by
  dsimp only
  have h := g.recs (a.embed j)
  change x.base.shared (x.toOld y j.val) = _ at h
  unfold update
  rcases slots j with u|⟨i,v,e⟩|⟨i,v,e⟩
  · have m : x.toOld y j.val = j.val := splice_zero _ _ _ u
    rw [m] at h
    rw [ite_eq_left u,h]
    exact ⟨(g.small _ (m.trans_lt u)).whereAt y,rfl⟩
  · have z : a.embed j = x.lft ⟨y.1.2 i,a.left.1 i v⟩ := by
      apply Fin.ext
      change splice x.q x.a y.1 y.2 j.val = x.q+y.1.2 i
      rw [e,splice_left _ _ _ v]
    have b := g.rowAt ⟨y.1.2 i,a.left.1 i v⟩
    rw [ite_eq_right (by omega),h]
    simp only [z,b.1,b.2,e,Nat.add_sub_cancel_left]
    simp [whereAt,expandId,v]
  · have z : a.embed j = x.rgt ⟨y.2.2 i,a.right.1 i v⟩ := by
      apply Fin.ext
      change splice x.q x.a y.1 y.2 j.val = x.q+x.a+y.2.2 i
      rw [e,splice_right]
    have b := g.colAt ⟨y.2.2 i,a.right.1 i v⟩
    rw [ite_eq_right (by omega),h]
    simp only [z,b.1,b.2,e,Nat.add_sub_cancel_left]
    simp [whereAt,expandId,v]

end

/-! A smaller rectangular panel can be interpreted on the same ambient type by assigning unused coordinates to one terminal. This assignment is proof-only. -/
section
variable (g : Fringe x D f row num B)

section

include g

theorem Fringe.place (r : Ranges x y) :
    ∃ w : Bool ⊕ I → Bool ⊕ I, Keeps (subfan D r.embed) f w ∧
      ∀ i, ∃ n, x.whereAt y (row (w i)) (num (w i)) n := by
  classical
  let P := fun i => ∃ n, x.whereAt y (row i) (num i) n
  let w := fun i => if P i then i else Sum.inl false
  have fixed (i) (n) (h : x.whereAt y (row i) (num i) n) : w i = i :=
    ite_eq_left (show P i from ⟨n,h⟩)
  refine ⟨w,⟨fun i => fixed _ _ ((g.gates i).whereAt y),?_,?_⟩,?_⟩
  · rintro ⟨i,b⟩
    refine fixed _ _ (Low.whereAt ?_ y)
    erw [(g.direct i b).1]
    exact g.singles _
  · intro j
    apply fixed _ (x.update y j.val).1
    erw [g.side]
    exact (g.shared r j).1
  · intro i
    unfold w
    split
    · assumption
    · exact ⟨_,(g.gates false).whereAt y⟩

theorem Fringe.layout (r : Ranges x y) :
    ∃ (w : Bool ⊕ I → Bool ⊕ I) (m : Bool ⊕ I → ℕ), Keeps (subfan D r.embed) f w ∧
      Panel.Layout (x.tiny y) (subfan D r.embed) f (row ∘ w) m (B.submatrix w w) := by
  obtain ⟨w,k,l⟩ := g.place r
  choose m t using l
  have atPoint (i) {j} (a : w i = i) (v : x.whereAt y (row i) (num i) j) : m i = j := by
    have b := t i
    erw [a] at b
    exact (r.loc b).symm.trans (r.loc v)
  refine ⟨w,m,k,g.pure_inj,fun j => g.separate _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    erw [Function.comp_apply,k.axes]
    exact g.side _
  · intro j
    have z := g.shared r j
    have v := atPoint (.inr ((subfan D r.embed).pos j)) (k.axes j)
      (show x.whereAt y _ _ (x.update y j.val).1 by erw [g.side]; exact z.1)
    change tab (0,false,0) (x.nr y) (x.update y) j.val = _
    erw [tab_in _ _ j.isLt,v]
    exact Prod.ext rfl z.2
  · intro i b
    have u := g.direct i b
    have l' : x.Low (row (.inr (f (i,b)))) (num (.inr (f (i,b)))) := by
      erw [u.1]
      exact g.singles _
    erw [Function.comp_apply,k.direct,atPoint _ (k.direct (i,b)) (l'.whereAt y)]
    exact u
  · intro i
    erw [Function.comp_apply,k.gates,atPoint _ (k.gates i) ((g.gates i).whereAt y)]
    exact g.test _
  · intro i h
    have f := t i
    change row (w i) = true at h
    erw [h] at f
    exact f.1
  · intro i h
    have f := t i
    change row (w i) = false at h
    erw [h] at f
    exact f.1
  · exact fun i j h => g.zero _ _ h
  · intro i j hi hj
    have vi := t i
    have vj := t j
    change row (w i) = true at hi
    change row (w j) = false at hj
    erw [hi] at vi
    erw [hj] at vj
    unfold whereAt at vi vj
    simp only [Bool.false_eq_true,↓reduceIte] at vi vj
    change rectangle (x.c+y.1.1) (x.d+y.2.1)
      (fun i j => x.data (expandId x.c y.1 i) (expandId x.d y.2 j)) (m i) (m j) =
        B (w i) (w j)
    erw [rectangle_in _ vi.1 vj.1,vi.2,vj.2]
    exact g.grid _ _ hi hj

end

/-! Two ordinary eliminations suffice for the entire alternating matrix. The second strip uses the minus sign from transposition. -/
section

include g

variable [Fintype I] [DecidableEq I] [DecidableEq F]

omit [DecidableEq I] in
theorem Fringe.right_gen {M : Submodule F (Bool ⊕ I → F)}
    (a : Alt B) (i : Fin x.b)
    (ok : ∀ k : Fin x.b, (∃ j < x.selected.2.1, x.selected.2.2 j = k.val) →
      B (.inr (D.pos (x.rgt k))) ∈ M) : B (.inr (D.pos (x.rgt i))) ∈ M := by
  refine generate_rows (X:=x.cols) (n:=x.c) M (fun k => B (.inr (D.pos (x.rgt k)))) ?_ ok i
  intro j
  have r (k) := (g.side (x.rgt k)).trans (g.colAt k).1
  cases h : row j
  · exact Or.inl fun k => g.zero _ _ ((r k).trans h.symm)
  · have e (k) : B (.inr (D.pos (x.rgt k))) j = -x.data (num j) (x.d+k.val) := by
      rw [a.entry,← g.grid _ _ h (r k),(g.colAt k).2]
      rfl
    by_cases u : num j < x.c
    · refine Or.inr ⟨num j,u,-1,fun k => ?_⟩
      rw [e,neg_one_mul,cols,rectangle_in _ u k.isLt]
    · have m : num j < x.c+x.a := g.toLayout.left j h
      refine Or.inl fun k => ?_
      rw [e,← Nat.add_sub_of_le (le_of_not_gt u),g.void _ (by omega) k.val k.isLt,neg_zero]

end

end

end Heavy
end

/-! Scatter only the successful candidate entries. The result is exactly the image of the compact mask, including zero-length arrays. -/
section
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {n t : ℕ} {X : Grid F}
open Panel

def scatter (toOld : Mem ℕ) (v : Mem Bool) :=
  scan (fun _ => false) (fun i a => if v i then store a (toOld i) true else a)

theorem scatter_iff (e : Mem ℕ) (v : Mem Bool) (k j : ℕ) :
    scatter e v k j = true ↔ ∃ i < k, v i = true ∧ e i = j := by
  induction k with
  | zero => simp [scatter,scan]
  | succ k ih =>
    change (if v k then store (scatter e v k) (e k) true else scatter e v k) j = true ↔ _
    have u : (∃ i < k+1, v i = true ∧ e i = j) ↔
        (v k = true ∧ e k = j) ∨ ∃ i < k, v i = true ∧ e i = j := by
      constructor
      · rintro ⟨i,m,p,q⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|a
        · exact .inl ⟨p,q⟩
        · exact .inr ⟨_,a,p,q⟩
      · rintro (p|⟨i,m,p⟩)
        · exact ⟨k,Nat.lt_succ_self _,p⟩
        · exact ⟨i,Nat.lt_succ_of_lt m,p⟩
    rw [u,← ih]
    by_cases a : v k = true
    · rw [ite_eq_left a]
      by_cases b : e k = j
      · subst j
        simp [a]
      rw [store_other _ _ (Ne.symm b)]
      simp [a,b]
    simp [a]

theorem image {e : Mem ℕ} {a : Fin n → Fin t} (h : ∀ i, (a i).val = e i.val)
    (v : Mem Bool) : mask t (scatter e v n) = a '' mask n v := by
  ext j
  rw [mask,Set.mem_ofPred_eq,scatter_iff]
  constructor
  · rintro ⟨i,m,p,q⟩
    exact ⟨⟨i,m⟩,p,Fin.ext ((h _).trans q)⟩
  · rintro ⟨i,p,rfl⟩
    exact ⟨i.val,i.isLt,p,(h _).symm⟩

end

/-! The sparse two-strip procedure returns actual indices from the original fan, including when a restricted selector has no remaining direction. -/
section
open Matrix Finset Skew Skew.Fan Rack Ordinary
namespace Heavy
variable {F : Type} [Field F]
variable {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}
open Panel
variable [DecidableEq F]

def output (x : Heavy F) (y : Ids × Ids) (v : Reply) : Reply :=
  (v.1,v.2.1,scatter (x.toOld y) v.2.2 (x.nr y))

def Good (x : Heavy F) (v : Reply) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (D : Fan I (Fin x.count) (Fin x.h))
    (f : Fin x.p × Bool → I) (row : Bool ⊕ I → Bool) (num : Bool ⊕ I → ℕ)
    (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F),
    Fringe x D f row num B → Alt B →
    (v.1 = true ↔ ∃ L C, Valid B D f L C) ∧
    (v.1 = true → Valid B D f (mask x.p v.2.1) (mask x.count v.2.2))

open Hubs

end Heavy
end

end NR53.Force
