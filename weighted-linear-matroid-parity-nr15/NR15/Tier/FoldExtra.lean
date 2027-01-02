import NR15.Tier.FoldScatter
import NR15.Tier.FoldChild
/-! Membership predicates form linear time lists for each directory
entry. Frame exits use bisection on the depth at the hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def inLight (w : Book F) (v : Mem ℕ) (q i : ℕ) :=
  inHead w q i && (decide (v q = 0) || !inHead w (v q-1) i)

def inFringe (w : Book F) (q i : ℕ) := inHead w q i && !inFoot w q i

def inRow (w : Book F) (f : ℕ → Bool) (i : ℕ) :=
  f i && decide (i < Level.count w.1)

theorem light_iff (p : Level.Sound n x) (q : Slot x) (i : Fin n) :
    inLight (book x) (spine (book x)) q.val i.val = true ↔ i ∈ Light p q := by
  by_cases h : ∃ r, Heavy p q r
  · obtain ⟨r,l⟩ := h
    simp only [inLight,hit l,Nat.add_sub_cancel,light_child l,mem_sdiff,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      Bool.eq_false_iff,Ne,head_iff (p:=p),Nat.succ_ne_zero,false_or]
  simp only [inLight,no_hit h,light_end h,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,head_iff (p:=p),true_or,and_true]

theorem fringe_iff (p : Level.Sound n x) (q : Slot x) (i : Fin n) :
    inFringe (book x) q.val i.val = true ↔ i ∈ Body p q \ Core p q := by
  simp only [inFringe,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    head_iff (p:=p),foot_iff (p:=p),mem_sdiff]

theorem row_test {f : ℕ → Bool} {S : Finset (Fin n)}
    (g : ∀ i : Fin n, f i.val = true ↔ i ∈ S) :
    ∀ i : Fin n, inRow (book x) f i.val = true ↔ i ∈ black x S := by
  intro i
  rw [inRow,Bool.and_eq_true,decide_eq_true_eq,g,black,mem_filter]
  rfl

def leaveAt (w : Book F) (q : ℕ) :=
  tab 0 (Level.width w.1) (Level.boundary w.1 (headAt w.2 q))

def packet (w : Book F) (v : Mem ℕ) (q : ℕ) : Lists :=
  let see := fun f => NR53.enumerate f (Level.width w.1)
  ((see (inHead w q),see (inFoot w q),see (inLight w v q)),
    (see (inRow w (inHead w q)),see (inRow w (inLight w v q)),see (inFringe w q)),
    see (childHub w q),(listsAt w q,rowsAt w q),leaveAt w q)

def blank : Lists :=
  let z : Ids := (0,fun _ => 0)
  ((z,z,z),(z,z,z),z,((fun _ => z),fun _ => z),fun _ => 0)

def extra (w : Book F) (v : Mem ℕ) := tab blank w.2.1 (packet w v)
def extras (w : Book F) := extra w (spine w)

theorem thin_boundary (x : Cabinet F) :
    Level.boundary (Uncut.thin x) = Level.boundary x := by
  have a : Level.apart (Uncut.thin x) = Level.apart x := by
    funext i j d
    simp only [Level.apart,thin_depth,thin_label]
    rfl
  funext i j
  simp only [Level.boundary,a,thin_depth]

theorem more (p : Level.Sound n x) : More p (extras (book x)) := by
  intro q
  rw [extras,extra,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  refine ⟨listed (x:=x) p (fun i => head_iff (p:=p) (q:=q) (i:=i)),
    listed (x:=x) p (fun i => foot_iff (p:=p) (q:=q) (i:=i)),listed (x:=x) p (light_iff p q),
    listed (x:=x) p (row_test (x:=x) (fun i => head_iff (p:=p) (q:=q) (i:=i))),
    listed (x:=x) p (row_test (x:=x) (light_iff p q)),listed (x:=x) p (fringe_iff p q),
    listed (x:=x) p (child_test p q),listsAt_names p q,rowsAt_names p q,?_⟩
  intro i _
  have l : i.val < Level.width (book x).1 := p.dim.symm ▸ i.isLt
  change leaveAt (book x) q.val i.val = _
  rw [leaveAt,tab_in _ _ l,show (book x).1 = Uncut.thin x from rfl,thin_boundary]
  rfl

end NR15.Tier.Fold
