import NR53.FlipPlan
import NR53.Argmax
import NR53.PaidSplit

/-! Only the listed rows are written. Distinct addresses ensure later writes preserve every earlier row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flip
open Finset Matrix Module Skew Wedge Wedge.Spin Elim
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {X : List (Fin n)}
  {i j : Fin n}

section

def writeRows (r : Mem ℕ) (G : Grid F) (m : ℕ) : Grid F :=
  scan (fun _ _ => 0) (fun i s => store s (r i) (G i)) m

theorem writes {r : Mem ℕ} {m : ℕ} (G : Grid F)
    (u : ∀ i < m, ∀ j < m, r i = r j → i = j) (i : ℕ) (h : i < m) :
    writeRows r G m (r i) = G i := by
  induction m with
  | zero => omega
  | succ m ih =>
    change store (writeRows r G m) (r m) (G m) (r i) = G i
    by_cases t : i = m
    · subst i;exact store_same _ _ _
    · rw [store_other _ _ (fun z => t (u _ h _ (by omega) z))]
      exact ih (fun i e j f => u i (by omega) j (by omega)) (by omega)

variable {y : Packet F}
theorem Plan.writes (a : Plan y A side X) (G : Grid F) (i : Fin y.2.2.2.1) :
    writeRows y.2.2.2.2 G y.2.2.2.1 (a.places i).val.val = G i.val :=
  Flip.writes G a.rows.inject _ i.isLt

end

/-! Solve all selected rows together by one inverse and one rectangular multiplication. -/
section

def pivotMinor (y : Packet F) : Grid F :=
  rectangle y.2.1.1 y.2.1.1 fun i j =>
    cell y.1.1 (y.2.1.2 i) (y.2.1.2 j)

def rhs (y : Packet F) : Grid F :=
  rectangle y.2.1.1 y.1.1.1 fun i j =>
    if y.1.2 j then if y.2.1.2 i = j then 1 else 0
    else cell y.1.1 (y.2.1.2 i) j

def answer (y : Packet F) : Grid F :=
  wide ((y.2.1.1,y.2.1.1),(invert y.2.1.1 (pivotMinor y)).2,rhs y) y.1.1.1

variable {y : Packet F}
namespace Plan
variable (a : Plan y A side X)
include a

theorem minor : block y.2.1.1 y.2.1.1 (pivotMinor y) =
    (corner A X).submatrix a.labels a.labels := by
  rw [pivotMinor,block_rect]
  ext i j
  exact a.ok.src.read (a.labels i).val (a.labels j).val

theorem system (e : Equations A C X) :
    block y.2.1.1 y.2.1.1 (pivotMinor y) * C.submatrix (fun i => (a.labels i).val) id =
    block y.2.1.1 n (rhs y) := by
  rw [a.minor,rhs,a.ok.src.size,block_rect]
  ext i j
  rw [Matrix.mul_apply]
  let u := (a.labels i).val
  have h := e.split u j
  rw [ite_eq_left (show u ∈ X from (a.labels i).property),add_zero] at h
  change ∑ k, A u (a.labels k).val * C (a.labels k).val j =
    if y.1.2 j.val then (if u.val=j.val then 1 else 0) else cell y.1.1 u.val j.val
  rw [a.labels.sum_comp (fun k => A u k.val * C k.val j),h,a.ok.src.read]
  simp [a.ok.mask,axis,Pi.single_apply,Fin.ext_iff,eq_comm]

theorem top (e : Equations A C X) : block y.2.1.1 n (answer y) =
    C.submatrix (fun i => (a.labels i).val) id := by
  have u : IsUnit (block y.2.1.1 y.2.1.1 (pivotMinor y)) := by
    rw [a.minor,← Skew.regular_iff,regular_perm];exact a.ok.legal
  obtain ⟨q,v⟩ := invert_spec y.2.1.1 (pivotMinor y)
  rw [answer,a.ok.src.size,block_wide,v (q.mpr u),← a.system e,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.one_mul]

end Plan

end

/-! Compute the new stored rows by a second wide product. In the selected rows negative unit entries copy back the solved values. -/
section

def left (y : Packet F) : Grid F :=
  rectangle (height y) y.2.1.1 fun i j =>
    let u := y.2.2.2.2 i
    let k := y.2.1.2 j
    if y.1.2 u then (if u = k then 0-1 else 0) else cell y.1.1 u k

def prod (y : Packet F) : Grid F :=
  wide ((height y,y.2.1.1),left y,answer y) y.1.1.1

def out (y : Packet F) : Grid F :=
  rectangle y.2.2.2.1 y.1.1.1 fun i j =>
    let u := y.2.2.2.2 i
    (if y.1.2 u || y.1.2 j then 0 else cell y.1.1 u j) - prod y i j

variable {y : Packet F}
namespace Plan
variable (a : Plan y A side X)
include a

theorem product (e : Equations A C X) (i : Fin y.2.2.2.1) (j : Fin n) :
    let u := (a.places i).val
    prod y i.val j.val = ∑ k : Chosen X,
      (if u ∈ X then (if u = k.val then 0-1 else 0) else A u k.val) * C k.val j := by
  let r : Fin (height y) := ⟨i.val,i.isLt.trans_le (le_max_right _ _)⟩
  change block (height y) n (prod y) r j = _
  rw [prod,a.ok.src.size,block_wide,a.top e,left,block_rect,Matrix.mul_apply]
  apply Fintype.sum_equiv a.labels
  intro k
  let u := (a.places i).val
  let v := (a.labels k).val
  change (if y.1.2 u.val then (if u.val = v.val then 0-1 else 0) else cell y.1.1 u.val v.val) *
    C v j = (if u ∈ X then (if u = v then 0-1 else 0) else A u v) * C v j
  simp [a.ok.mask,a.ok.src.read,Fin.ext_iff]

theorem output (e : Equations A C X) (i : Fin y.2.2.2.1) (j : Fin n) :
    out y i.val j.val = C (a.places i).val j := by
  rw [out,a.ok.src.size,rectangle_in _ i.isLt j.isLt,a.product e]
  let u := (a.places i).val
  change (if y.1.2 u.val || y.1.2 j.val then 0 else cell y.1.1 u.val j.val) -
    ∑ k : Chosen X,
      (if u ∈ X then (if u = k.val then 0-1 else 0) else A u k.val) * C k.val j = C u j
  simp only [Bool.or_eq_true,a.ok.mask,a.ok.src.read]
  by_cases h : u ∈ X
  · simp only [h, true_or, ite_true]
    rw [Fintype.sum_eq_single (⟨u,h⟩ : Chosen X)]
    · simp
    · intro b z
      simp [show u ≠ b.val from fun t => z (Subtype.ext t.symm)]
  · have l := e.split u j
    have z : axis F u j = 0 ∨ j ∉ X := by
      by_cases k : j = u
      · exact .inr (k.symm ▸ h)
      · exact .inl (Pi.single_eq_of_ne k _)
    simp only [h, false_or, ite_false] at *
    rw [sub_eq_iff_eq_add',l]
    split <;> grind

end Plan

end

/-! Read the updated board at any coordinate. When the pivot set is empty the old board is returned directly. -/
section

def execute (y : Packet F) : Board F :=
  (y.1.1.1,y.2.2.1,writeRows y.2.2.2.2 (out y) y.2.2.2.1)

def finish (y : Packet F) := if y.2.1.1=0 then y.1.1 else execute y
def run (x : Request F) : Board F := finish (build x)

variable {y : Packet F}
namespace Plan
variable (a : Plan y A side X)
include a

theorem later (e : Equations A C X) (c : Alt C) :
    Encodes (execute y) C (switched side X) := by
  refine ⟨a.ok.src.size,a.bits,?_,c,e.graded a.ok.src.alt a.ok.src.graded⟩
  intro i j h
  obtain ⟨k,t⟩ := a.places.surjective ⟨i,h⟩
  have l := a.writes (out y) k
  have b := a.output e k j
  rw [t] at l b
  exact (congrFun l j.val).trans b

theorem idle (h : y.2.1.1 = 0) (e : Equations A C X) :
    A = C ∧ switched side X = side := by
  have t (i : Fin n) : i ∉ X := by
    intro u
    obtain ⟨k,v,_⟩ := a.chosen.all _ i.isLt ((a.ok.mask _).mpr u)
    omega
  have : IsEmpty (Chosen X) := ⟨fun i => t i.val i.property⟩
  refine ⟨?_,funext (fun i => by simp [switched,t])⟩
  ext i j
  simpa [t] using (e.split i j).symm

end Plan

theorem correct {x : Request F} (a : Correct x A side X) (e : Principal X A C)
    (c : Alt C) : Encodes (run x) C (switched side X) := by
  have t := e.equations a.src.alt a.nodup a.legal
  have u := planned a
  unfold run finish
  split
  next f =>
    obtain ⟨l,g⟩ := u.idle f t
    rw [← l,g];exact a.src
  next => exact u.later t c

end

/-! Linear setup of the active lists and the final scatter. Memory accesses to reflected entries are compiled as scalar instructions. -/
section
variable {I : Type*} {T : I → ℝ} {s : ℝ}

theorem fixed_cell {U : Type} {x : U → Board F} {i j : U → ℕ}
    (a : Fixed F x) (b : Fixed F i) (c : Fixed F j) :
    Fixed F (fun u => cell (x u) (i u) (j u)) :=
  (a.snd.fst.get b).branch ((a.snd.snd.get b).get c)
    ((a.snd.fst.get c).branch ((Fixed.lit 0).sub ((a.snd.snd.get c).get b)) (.lit 0))

theorem fixed_height : Fixed F (height (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Packet F)
  have b := a.snd.fst.fst
  have c := a.snd.snd.snd.fst
  exact (Fixed.by_test (b.atMost c) c b).congr (fun y => (max_def _ _).symm)

theorem paid_build (x : I → Request F) (b : Budget T) (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => build (x i)) T := by
  have z := Fixed.var (F:=F) (X:=Request F)
  have w := Fixed.var (F:=F) (X:=Request F × ℕ)
  have e := w.fst.snd.get w.snd
  have v := w.fst.fst.snd.fst.get w.snd
  have a := Fixed.enumerate z.fst.fst e x b l
  have c : Paid F x (fun i => changed (x i)) T :=
    Fixed.payTab z.fst.fst (.bit false) (e.branch v.neg v) x b l
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  have d := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have t := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact u.pair (a.pair (c.pair ((u.fst.fst.pair c).seq
    (Fixed.enumerate d.fst (t.fst.snd.get t.snd) _ b l))))

theorem paid_write (x : I → Ids × Grid F) (b : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => writeRows (x i).1.2 (x i).2 (x i).1.1) T := by
  have z := Fixed.var (F:=F) (X:=Ids × Grid F)
  have w := Fixed.var (F:=F) (X:=((Ids × Grid F) × ℕ) × Grid F)
  exact Fixed.payScan z.fst.fst (Fixed.lit 0).empty.empty
    (w.snd.put (w.fst.fst.fst.snd.get w.fst.snd) (w.fst.fst.snd.get w.fst.snd)) x b l

end

end NR53.Flip
