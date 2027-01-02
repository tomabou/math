import NR53.FrontTrace
import NR53.AgeParent
import NR53.AgeWitness
import NR53.LadderCarryCost

/-! Recover the parent invariant from the same raw arrays used by the deterministic static scan. The time bound includes the zero-dimensional case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n} {t : ℕ}

theorem parent_zero (d : InputOK R x) (u : Presents R x a s)
    (h : ∀ k, (s.rooms k).time < 2) : R.Parents s := by
  intro k b
  left
  have y := u.get d (R.hub k)
  rw [R.own] at y
  have l : (s.rooms k).time = 1 := by
    have z := h k
    unfold Cell.live at b
    omega
  funext i
  rw [← y.line,read,y.time,l,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_left rfl,d.input]

def ages (x : Data F) := tab 0 x.1.1 (fun i => (lookup x (scanAll x) i).1.2.1)

theorem closed_ages (d : InputOK R x) (E : R.Resolution) :
    ∃ s, Presents R x (scanAll x) s ∧ Sealed E s.rooms s.list ∧ R.Parents s ∧
      ∀ k, (s.rooms k).time < 2+count x := by
  by_cases e : 0 < n
  · obtain ⟨s,h,p⟩ := trajectory d E e
    have u := h.sealed_result (cover e)
    have z : duration n (small n x.1.2).card = count x := by
      rw [duration,count,small_card d.bound,d.length]
    rw [z] at u
    have m (j) : R.Parents (s j) := by
      induction j with
      | zero => exact parent_zero d (p _) h.base.past
      | succ j ih => exact ih.after (h.stable j) (h.step j)
    exact ⟨_,p _,u,m _,(h.stable _).past⟩
  · obtain ⟨s,y,w⟩ := initial d E
    have z : count x = 0 := by simp [count,d.length,Nat.eq_zero_of_not_pos e]
    rw [scanAll,z]
    exact ⟨s,y,w.end_test (fun i => (e (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim),
      parent_zero d y w.past,w.past⟩

theorem Presents.age_eq (d : InputOK R x) (u : Presents R x (scanAll x) s) (i : Fin n) :
    ages x i.val = (s.rooms (R.ofAxis i)).time := by
  rw [ages,tab_in _ _ (show i.val < x.1.1 by rw [d.length];exact i.isLt)]
  exact (u.get d i).time

/-! When a raw two-axis direction hits a passive coordinate, some normalized direction of the same age does as well. Hence the raw ages satisfy the triangular parent condition. -/
section
open Guide EndTime Classical

theorem age_contact (p : Presents R x a s) (u : Sealed E s.rooms s.list)
    (g : Guide E) (h : s.list.used j) (t : (D.B *ᵥ s.list.v j) i ≠ 0) :
    ∃ l, g.active l ∧ s.rooms (R.ofAxis l) = s.rooms (R.ofAxis j) ∧
      (D.B *ᵥ g.vec l) i ≠ 0 := by
  obtain ⟨l,_,q⟩ := p.dir.matchV _ h
  let c := (a.1 j.val).2.2
  have v := g.normalize_pair (i:=j) (j:=l) (b:=c) (by rw [← q];exact u.space j h)
  have m : s.list.v j = g.normalized j - c • g.normalized l := q.trans v
  rw [m,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
  by_cases b : (D.B *ᵥ g.normalized j) i = 0
  · rw [b,zero_sub,neg_ne_zero,mul_ne_zero_iff] at t
    have r : g.active l := by
      by_contra f
      exact t.2 (by rw [normalized,ite_eq_right f,mulVec_zero];rfl)
    refine ⟨l,r,?_,by simpa only [normalized,ite_eq_left r] using t.2⟩
    by_cases e : j = l
    · rw [e]
    exact u.inner _ h _ (aux_appears q e t.1)
  have r : g.active j := by
    by_contra f
    exact b (by rw [normalized,ite_eq_right f,mulVec_zero]; rfl)
  exact ⟨j,r,rfl,by simpa only [normalized,ite_eq_left r] using b⟩

theorem ages_ranked [Fintype H] (d : InputOK R x) (g : Guide E) :
    Ranked g (fun i => ages x i.val) ∧ ∀ i < n, ages x i ≤ 2+count x := by
  obtain ⟨s,p,u,b,z⟩ := closed_ages d E
  refine ⟨?_,fun i a => ((p.age_eq d ⟨i,a⟩).trans_lt (z _)).le⟩
  intro i a
  obtain ⟨j,y,q,v,h⟩ := u.age_witness g a
  let m := (s.rooms (R.ofAxis i)).time
  have f (l) (r : g.active l) (e : g.point l = g.point i) : m ≤ ages x l.val := by
    rw [p.age_eq d,(u.age_merged (u.age_live g r) (u.age_live g a)).mpr (g.group.mp e)]
  rcases b _ (u.age_live g a) with r|⟨l,t,r,w⟩
  · exact ⟨j,m,_,y,q,f,.inl rfl,by rw [pullRow,v,dot_axis,← r];exact h⟩
  rw [w] at h
  obtain ⟨l',a',c,d'⟩ := age_contact p u g t h
  have z' : ages x l'.val < m := by rw [p.age_eq d,c]; exact r
  have o : g.point l' ≠ g.point j := fun e => z'.not_ge (f _ a' (e.trans y))
  refine ⟨j,m,_,y,q,f,.inr ⟨l',a',z',rfl⟩,?_⟩
  rw [Guide.outside,of_apply,ite_eq_left o,v,D.form.skew,axis_dot]
  exact neg_ne_zero.mpr d'

end

/-! Seed the first ranked scan by counting sort on the ages in the static scan. All active directions are examined once during this initialization. -/
section
open EndTime Reserve Reserve.Recall

def byAge (d : Data F) :=
  Windows.stable d.1.1 (2+Front.count d) (ages d)

def seedOrder (d : Data F) : RankMap :=
  (fun _ => true,(byAge d).1,byAge d)

def seedPane (c : Reserve.Config F) (r : Mem ℕ) : Pane F :=
  (c.1.1,tab (false,0,0) c.2.2.1 (fun i => (oldAt c.1 i,0,0)),r)

def beginning (c : Reserve.Config F) (r : Mem ℕ) :=
  groupStarts c (seedPane c r) c.2.2.1

def seedCode (d : Data F) (c : Reserve.Config F) (r : RankMap)
    (i : ℕ) :=
  if d.2.2.2 i = 0 then
    (Recall.limit (beginning c r.2.1 (markAt c.1 i)+2)
      (Recall.table c r c.2.2.1 i)).2 else 1

def seedMemo (d : Data F) (c : Reserve.Config F) (r : RankMap) :=
  tab 0 c.2.2.1 (seedCode d c r)

def seedConfig (d : Data F) (β : ℕ) : Reserve.Config F :=
  (guided d,d.1.2,d.1.1,β)

def seed (d : Data F) (β : ℕ) : Look.Carried F :=
  let c := seedConfig d β
  let r := seedOrder d
  (c,r,seedMemo d c r)

theorem by_age [Fintype H] (d : InputOK R x) (g : Guide E) :
    Ranked g (fun i => ages x i.val) ∧ Windows.Valid n (byAge x) ∧
      ∀ i j : Fin n, ages x i.val < ages x j.val →
        (byAge x).1 i.val < (byAge x).1 j.val := by
  obtain ⟨a,b⟩ := ages_ranked d g
  rw [byAge,d.length]
  exact ⟨a,.stable b,fun i j => Nested.Seats.key_lt b i.isLt j.isLt⟩

end

end NR53.Front
