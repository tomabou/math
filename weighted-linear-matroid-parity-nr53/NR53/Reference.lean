import NR53.Contract
import NR53.PositiveInput

/-!
An unconditional reference algorithm and terminal cases. The search
branches on one integer ID. Its mask is an array, never a packed integer.
-/
set_option autoImplicit false
namespace NR53.Reference
open Finset
variable {F : Type} [Field F] [DecidableEq F] {r m p : ℕ} {w : Mem ℤ} {X : Grid F}

abbrev Result := Mem Bool × ℤ

def empty : Result := (noneChosen,0)

def prefer (ok : Bool) (m : ℕ) (a : ℤ) (u v : Result) : Result :=
  if ok then
    if u.2 ≤ v.2+a then (store v.1 m true,v.2+a) else u
  else u

def solve (r : ℕ) (w : Mem ℤ) : ℕ → Grid F → Result
  | 0, _ => empty
  | m+1, X =>
    prefer (Pivot.possible r m X) m (w m) (solve r w m X)
      (solve r w m (Pivot.contract r m X))

def ids (p : ℕ) (u : Result) : Selection p :=
  univ.filter (fun i => u.1 i.val)

def wt (w : Mem ℤ) (J : Selection p) := value (fun j => w j.val) J

def Legal (r m : ℕ) (X : Grid F) (J : Selection p) :=
  Before m J ∧ Free (asMat r p X) J

structure Spec (r p m : ℕ) (w : Mem ℤ) (X : Grid F) (u : Result) : Prop where
  valid : Legal r m X (ids p u)
  score : u.2 = wt w (ids p u)
  best : ∀ J : Selection p, Legal r m X J → wt w J ≤ u.2

theorem insert_ids (e : Fin p) (u : Result) (z : ℤ) :
    ids p (store u.1 e.val true,z) = insert e (ids p u) := by
  ext i
  simp [ids,store,Fin.ext_iff]

theorem wt_insert {e : Fin p} {J : Selection p} (h : Before e.val J) (w : Mem ℤ) :
    wt w (insert e J) = wt w J + w e.val := by
  have ne : e ∉ J := fun g => (Nat.lt_irrefl _) (h _ g)
  simp [wt,value,sum_insert ne,add_comm]

omit [DecidableEq F] in
theorem smaller {J : Selection p} (e : Fin p)
    (h : Legal r (e.val+1) X J) (ne : e ∉ J) :
    Legal r e.val X J := by
  refine ⟨fun i hi => ?_,h.2⟩
  have hi' := h.1 i hi
  have : i.val ≠ e.val := fun g => ne ((Fin.ext g : i = e) ▸ hi)
  omega

theorem cases_last {J : Selection p} (e : Fin p) (h : Legal r (e.val+1) X J) :
    Legal r e.val X J ∨
    Pivot.possible r e.val X = true ∧ ∃ K : Selection p,
      Legal r e.val (Pivot.contract r e.val X) K ∧ J = insert e K := by
  by_cases he : e ∈ J
  · have a := smaller (X := X) (J := J.erase e) (r := r) e
      ⟨fun j hj => h.1 j (mem_of_mem_erase hj),h.2.subset (erase_subset _ _)⟩
      (notMem_erase _ _)
    have u := (Pivot.contract_iff r X e a.1).mp (by rw [insert_erase he]; exact h.2)
    exact Or.inr ⟨u.1,_,⟨a.1,u.2⟩,(insert_erase he).symm⟩
  · exact Or.inl (smaller e h he)

theorem insert_legal {J : Selection p} (e : Fin p)
    (ok : Pivot.possible r e.val X = true)
    (h : Legal r e.val (Pivot.contract r e.val X) J) :
    Legal r (e.val+1) X (insert e J) := by
  refine ⟨fun i hi => ?_,(Pivot.contract_iff r X e h.1).mpr ⟨ok,h.2⟩⟩
  rcases mem_insert.mp hi with rfl | hi
  · omega
  · exact Nat.lt_succ_of_lt (h.1 _ hi)

theorem prefer_best {u v : Result} (e : Fin p)
    (l : Spec r p e.val w X u)
    (d : Spec r p e.val w (Pivot.contract r e.val X) v) :
    Spec r p (e.val+1) w X (prefer (Pivot.possible r e.val X) e.val (w e.val) u v) := by
  let z := prefer (Pivot.possible r e.val X) e.val (w e.val) u v
  have l' : Legal r (e.val+1) X (ids p u) :=
    ⟨fun i hi => Nat.lt_succ_of_lt (l.valid.1 _ hi),l.valid.2⟩
  have data : Legal r (e.val+1) X (ids p z) ∧ z.2 = wt w (ids p z) ∧
      u.2 ≤ z.2 ∧ (Pivot.possible r e.val X = true → v.2 + w e.val ≤ z.2) := by
    unfold z prefer
    by_cases m : Pivot.possible r e.val X = true
    · rw [ite_eq_left m]
      split
      · rw [insert_ids,wt_insert d.valid.1]
        exact ⟨insert_legal e m d.valid,by simp [d.score],‹_›,fun _ => le_rfl⟩
      · exact ⟨l',l.score,le_rfl,fun _ => by omega⟩
    · rw [ite_eq_right m]
      exact ⟨l',l.score,le_rfl,fun h => (m h).elim⟩
  refine ⟨data.1,data.2.1,fun J hJ => ?_⟩
  rcases cases_last e hJ with a | ⟨ok,K,b,rfl⟩
  · exact (l.best J a).trans data.2.2.1
  · rw [wt_insert b.1]
    exact (add_le_add_left (d.best K b) _).trans (data.2.2.2 ok)

theorem solve_spec (m : ℕ) (hm : m ≤ p) (r : ℕ) (w : Mem ℤ) (X : Grid F) :
    Spec r p m w X (solve r w m X) := by
  induction m generalizing X with
  | zero =>
    have e : ids p empty = ∅ := by ext; simp [ids,empty,noneChosen]
    rw [solve]
    refine ⟨by rw [e]; exact ⟨by simp [Before],free_empty _⟩,
      by rw [e]; simp [empty,wt,value],fun J h => ?_⟩
    have a : J = ∅ := eq_empty_of_forall_notMem (fun i g => (Nat.not_lt_zero i.val) (h.1 i g))
    simp [a,wt,value,empty]
  | succ m ih =>
    exact prefer_best (⟨m,hm⟩ : Fin p) (ih (by omega) X) (ih (by omega) _)

def answer (x : Input F) := (solve x.rows x.2.2 x.pairs x.2.1).1

theorem correct (x : Input F) : x.correct (answer x) := by
  have a := solve_spec x.pairs le_rfl x.rows x.2.2 x.2.1
  exact ⟨a.valid.2,fun J h =>
    (a.best _ ⟨fun i _ => i.isLt,h⟩).trans a.score.le⟩

end NR53.Reference
