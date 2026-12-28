import GMP.Panels.Marked

/-!
# The family retirement pass

After the realization pass, the buffer is read at indices zero
through the central depth, including the two source names. A split
family causes no class deletion in this pass.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

abbrev FamilyState (S : Type) := Buffer × Ticket S

variable {R S : Type} {n i h len : ℕ} (q : Directory S)

def process (z : ℕ × FamilyState S) : Run (FamilyState S) :=
  Cost.bind (Cost.read z.2.1 z.1 (0,0)) fun pair =>
  frame (notice q) (z.2.1,z.2.2,z.1,pair)

def families (z : ℕ × FamilyState S) : Run (FamilyState S) :=
  Cost.bind (Cost.add z.1 1) fun len => bounded (process q) (len,z.2)

theorem process_checked : Checked Bit (process q) := by
  certify_cost [Checked.frame (W := Buffer) (notice_checked q)]

theorem families_checked : Checked Bit (families q) := by
  certify_cost [bounded_checked (process_checked q)]

def sweepMarks (len i : ℕ) (w : FamilyState S) :=
  loopFrom (fun j s => process q (j,s)) len i w

def notices (b : Book) (z : Positions (Fin n)) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | len+1, i => noticeCost b (z i) + 4 + notices b z len (i+1)

variable {q} {u v : Front (Fin n)} {b : Book} {a : Buffer}
  {C : Catalog q n} {s : Desk S} {order : Order n} {z : Positions (Fin n)}
  {V : Board (Fin n)} {B : Board R} {name : Fin n → R}
  {g : Board.Copies V B name} {p : B.Path h} {f : Board.Footprints g p u}

theorem sweepMarks_step (q : Directory S) (a : Buffer) (b : Book) (s : Desk S)
    {pair : Pair ℕ} (len : ℕ) (here : a[i]? = some pair) :
    let r := notice q ((b,s),i,pair)
    let t := sweepMarks q len (i+1) (a,r.1)
    sweepMarks q (len+1) i (a,b,s) = (t.1,r.2+4+t.2) := by
  simp only [sweepMarks,loopFrom,process,Cost.bind,Cost.read,here,Option.getD_some,frame,
    Prod.mk.injEq,true_and]
  omega

structure Retired (C : Catalog q n) (f : Board.Footprints g p u) (a : Buffer) (b : Book)
    (z : Run (FamilyState S)) (cap : ℕ) : Prop where
  same : z.1.1 = a ∧ z.1.2.1 = b
  final : ∃ w, Fits C w z.1.2.2 ∧ Marked f (h+1) w ∧ z.2 + fund C w z.1.2.2 ≤ cap

theorem Marked.sweep (soFar : Marked f i v) (acc : V.Accurate u) (bound : i+len = h+1)
    (valid : Fits C v s) (lev : C.level = V.level) (survey : CanSurvey g p b order z)
    (ready : Holds a z h) :
    Retired C f a b (sweepMarks q len i (a,b,s)) (fund C v s + notices b z len i) := by
  induction len generalizing i s v with
  | zero =>
    rw [Nat.add_zero] at bound
    subst i
    exact ⟨⟨rfl,rfl⟩,v,valid,soFar,by simp [sweepMarks,loopFrom,notices,add_comm]⟩
  | succ len ih =>
    have le : i ≤ h := by omega
    obtain ⟨same,w,ok,marked,pay⟩ := soFar.notice acc le valid lev survey
    obtain ⟨stable,j,good,last,spent⟩ := ih marked (by omega) ok
    rw [sweepMarks_step q a b s len (ready i le)]
    let out := Commit.notice q ((b,s),i,both Fin.val (z i))
    have eq : out.1 = (b,out.1.2) := Prod.ext same rfl
    rw [eq]
    refine ⟨stable,j,good,last,?_⟩
    rw [notices]
    dsimp only
    unfold out
    omega

theorem families_spec (f : Board.Footprints g p u) (acc : V.Accurate u)
    (valid : Fits C u s) (lev : C.level = V.level) (survey : CanSurvey g p b order z)
    (ready : Holds a z h) :
    Retired C f a b (families q (h,a,b,s)) (fund C u s + notices b z (h+1) 0 + 2) := by
  obtain ⟨same,w,good,last,pay⟩ := (Marked.start f).sweep acc (Nat.zero_add _) valid lev survey ready
  refine ⟨same,w,good,last,?_⟩
  change 1 + (sweepMarks q (h+1) 0 (a,b,s)).2 + 1 + fund C w (sweepMarks q (h+1) 0 (a,b,s)).1.2.2 ≤ _
  omega

end GMP.Panels.Commit
