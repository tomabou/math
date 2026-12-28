import GMP.Greedy.Commit
import GMP.Reduction.Array.Marks
import GMP.Goal
import GMP.Serial

/-! # One charged greedy trial on an indexed pair of the input -/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Working := Cells × Array Bool

def accept (i : ℕ) (s : Working) (t : Pair) : Run Working :=
  Cost.bind (commit s.1 t) fun d =>
  Cost.bind (Cost.write s.2 i true) fun bits => ret (d,bits)

def attempt (i : ℕ) (s : Working) (t : Pair) : Run Working :=
  branch (passes t) (fun _ => accept i s t) (fun _ => ret s)

def offer (edges : Array ℕ) (i : ℕ) (s : Working) : Run Working :=
  Cost.bind (readPair edges i) fun p =>
  Cost.bind (locate s.1.1 p) fun roots =>
  Cost.bind (plan s.1.2 roots) fun t =>
  attempt i s t

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem checkedAccept :
    Checked F (fun z : E × ℕ × Working × Pair =>
      keep z.1 (accept z.2.1 z.2.2.1 z.2.2.2)) := by
  have m : Move F (fun z : E × ℕ × Working × Pair =>
      ((z.1,z.2.1,z.2.2.1.2),z.2.2.2,z.2.2.1.1)) := by certify_cost
  have k : Move F (fun z : (E × ℕ × Array Bool) × Cells =>
      ((z.1.1,z.2),z.1.2.2)) := by certify_cost
  have one := Checked.input m (Checked.frame checkedCommit)
  have two := Checked.update .bit k (.fst (.snd (.fst .arg))) (.lit .bit true)
  exact Checked.pipe one (Checked.pipe two (.value .assoc))

theorem checkedAttempt :
    Checked F (fun z : E × ℕ × Working × Pair =>
      keep z.1 (attempt z.2.1 z.2.2.1 z.2.2.2)) := by
  unfold attempt
  apply branchKeep
  · exact .input (.snd (.snd (.snd .arg))) exprPasses
  · exact checkedAccept
  · exact .value (.split .arg (.comp .snd .fst))

theorem checkedOffer {edges : E → Array ℕ} (he : View F edges) :
    Checked F (fun z : ℕ × E × Working =>
      keep z.2.1 (offer (edges z.2.1) z.1 z.2.2)) := by
  unfold offer
  apply letKeep
  · exact .input (.pair (.comp (.fst (.snd .arg)) he) (.fst .arg)) exprPair
  have loc := checkedLocate (F := F)
    (parents := fun z : (ℕ × E × Working) × Pair => z.1.2.2.1.1)
    (p := fun z => z.2) (by certify_cost) (.snd .arg)
  let T := ((ℕ × E × Working) × Pair) × Pair
  have rest : Checked F (fun z : T => keep z.1.1.2.1
      (Cost.bind (plan z.1.1.2.2.1.2 z.2) (attempt z.1.1.1 z.1.1.2.2))) := by
    apply letKeep
    · exact .input (.pair (.snd (.fst (.snd (.snd (.fst (.fst .arg)))))) (.snd .arg)) exprPlan
    have m : Move F (fun z : T × Pair =>
        (z.1.1.1.2.1,z.1.1.1.1,z.1.1.1.2.2,z.2)) := by certify_cost
    exact .input m checkedAttempt
  exact Checked.pipe loc rest

end Syntax

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {c : Color n}
variable {J : Finset (Fin m)} {p : Fin m} {s : Working}

theorem mask_insert (J : Finset (Fin m)) (p : Fin m) :
    (GMP.mask J).setIfInBounds p.val true = GMP.mask (insert p J) := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_setIfInBounds]
  by_cases eq : p.val = j
  · subst j
    simp [GMP.mask,p.isLt]
  by_cases hj : j < m
  · have ne : (⟨j,hj⟩ : Fin m) ≠ p := fun e => eq (congrArg Fin.val e.symm)
    simp [GMP.mask,eq,hj,ne]
  simp [GMP.mask,eq,hj]

def Snapshot (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (s : Working) :=
  s.2 = GMP.mask J ∧ ∃ c, State G J c s.1

def next (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (p : Fin m) :=
  if Driver.Serial.test G.matrix (insert p J) then insert p J else J

theorem attempt_spec (h : State G J c s.1) (bits : s.2 = GMP.mask J) (fresh : p ∉ J) :
    Snapshot G (next G J p) (attempt p.val s (trial G s.1 c p)).1 ∧
    (attempt p.val s (trial G s.1 c p)).2 ≤ 41 := by
  have test : Driver.Serial.test G.matrix (insert p J) = true ↔
      (passes (trial G s.1 c p)).1 = true :=
    (Driver.Serial.test_iff _ _).trans
      ((G.feasible_iff_independent _).symm.trans (h.accepts fresh).symm)
  rw [next,attempt,branch,passes_cost]
  by_cases yes : (passes (trial G s.1 c p)).1 = true
  · rw [ite_eq_left (test.mpr yes),ite_eq_left yes]
    refine ⟨⟨?_,_,h.after fresh yes⟩,?_⟩
    · change s.2.setIfInBounds p.val true = _
      rw [bits,mask_insert]
    · simp only [accept,Cost.bind,Cost.write,ret,trial,commit_eq]
      decide
  rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
  exact ⟨⟨bits,c,h⟩,show 10 ≤ 41 by decide⟩

theorem Snapshot.offer (h : Snapshot G J s) (fresh : p ∉ J) :
    Snapshot G (next G J p) (Greedy.offer (encode G).2 p.val s).1 ∧
    (Greedy.offer (encode G).2 p.val s).2 ≤ 89+28*Time.width n := by
  obtain ⟨bits,c,st⟩ := h
  obtain ⟨loc,cost⟩ := st.valid.locate_spec (G.edge (p,false)) (G.edge (p,true))
  obtain ⟨ok,price⟩ := attempt_spec st bits fresh
  simp only [Greedy.offer,Cost.bind,readPair_eq,raw,loc,plan_eq]
  unfold trial at ok price
  exact ⟨ok,by omega⟩

end GMP.Greedy
