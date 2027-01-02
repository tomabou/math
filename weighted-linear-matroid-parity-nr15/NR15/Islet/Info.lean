import NR15.Islet.Sub

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
namespace WithCut
variable (s : WithCut z f d)
include s


theorem list (h : ℕ) : info (sub z f h d) = info z := by
  have c := fun (i : ℕ) (t : i < size z) => s.contact h (Nat.lt_of_lt_of_le t s.toWorking.bound)
  refine Prod.ext (winner (k:=size z) c ?_) (Prod.ext (buckets (k:=size z) c ?_) ?_)
  · intro i p u
    have a := s.toWorking.clash p ((c i p) ▸ u)
    rw [priority,s.old h a];rfl
  · intro i p u
    have a := s.toWorking.clash p ((c i p) ▸ u)
    rw [key,s.old h a];rfl
  change lights (sub z f h d) = lights z
  simp only [lights,s.pulse]
  apply buckets (k:=size z) (fun _ _ => rfl)
  intro i p u
  change names z.1.1 f h i = _
  apply names_same
  have b := p.trans_le s.toWorking.bound
  by_contra g
  simp [s.toWorking.muted b (silent b g)] at u

theorem hit (h : ℕ) :
    existsHit (sub z f h d) (info z) = existsHit z (info z) := by
  have e : size (sub z f h d) = size z := rfl
  rw [existsHit,e,existsHit]
  by_cases t : (info z).1 < size z
  · rw [s.contact h (t.trans_le s.toWorking.bound)]
  simp [t]

theorem preferred (h : ℕ) :
    atOld (sub z f h d) (choose (sub z f h d) (info z)) = atOld z (choose z (info z)) := by
  have y : point (sub z f h d) = point z := rfl
  rw [choose,choose,s.hit,y]
  split
  next t =>
    rw [s.old h s.here,s.old h (s.toWorking.hits t)]
    split
    · exact s.old _ (s.toWorking.hits t)
    exact s.old _ s.here
  exact s.old _ s.here

theorem join (h : ℕ) (t : live z.1.1 f i) :
    Front.member (sub z f h d) (info z) i = Front.member z (info z) i := by
  have y : point (sub z f h d) = point z := rfl
  simp only [Front.member,s.hit,key,y,s.old h s.here,s.old h t];rfl

theorem combined (h : ℕ) (t : live z.1.1 f i) :
    combine (sub z f h d) (info z) i = combine z (info z) i := by
  simp only [combine,s.preferred,s.join h t,s.old h t]

theorem shade (h : ℕ) (t : live z.1.1 f i) :
    recolor (sub z f h d) (info z) i = recolor z (info z) i := by
  have e : origin (sub z f h d) = origin z := by
    unfold origin
    change (point z,(book (sub z f h d) (point z)).2) = _
    rw [s.cell h s.here]
  have y : (sub z f h d).1.1.2.1 i = z.1.1.2.1 i := names_same t h
  rw [recolor,s.combined h t,e,y]
  rfl

end WithCut


end NR15.Islet
