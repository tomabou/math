import NR15.Islet.Level

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


namespace Working
variable (w : Working z f)
include w

theorem marks_live (h : (info z).2.1 i ≠ 0) : live z.1.1 f i := by
  change marks z i ≠ 0 at h
  obtain ⟨j,p,t,rfl⟩ := bucket_iff.mp h
  exact w.keys (w.clash p t)

theorem misses (u : i < z.1.1.1.1) (v : f i = false) :
    Front.member z (info z) i = false := by
  have y : f (key z i) = false := by
    rw [key,w.asleep u v]
    exact (w.openAt.group _ u).trans v
  have e : key z i ≠ key z (point z) := fun t => by
    rw [t,(w.keys w.here).2] at y
    contradiction
  have t : (info z).2.1 (key z i) = 0 := by
    by_contra q
    rw [(w.marks_live q).2] at y
    contradiction
  simp [Front.member,e,t]

theorem woke (h : (info z).2.2 i ≠ 0) :
    live z.1.1 f i ∧ live z.1.1 f ((info z).2.2 i - 1) := by
  change lights z i ≠ 0 at h
  change live z.1.1 f i ∧ live z.1.1 f (lights z i - 1)
  unfold lights at h ⊢
  rcases bucket_good z.1.1.2.1 (fun j => !(decide (signal z j = 0))) (size z) i with b|⟨j,q,c,rfl,v⟩
  · exact (h b.1).elim
  have s : live z.1.1 f j := by
    have b := q.trans_le w.bound
    by_contra g
    simp [w.muted b (silent b g)] at c
  rw [v,Nat.add_sub_cancel]
  exact ⟨w.openAt.pivot s,s⟩

theorem off (u : i < z.1.1.1.1) (v : f i = false) :
    recolor z (info z) i = zeroCard (z.1.1.2.1 i) := by
  have t : (info z).2.2 (z.1.1.2.1 i) = 0 := by
    by_contra q
    have y := (w.woke q).1.2
    rw [w.openAt.group _ u,v] at y
    contradiction
  simp [recolor,combine,w.misses u v,light,w.asleep u v,zeroCard,t]

theorem new_key (p : live z.1.1 f i) :
    live z.1.1 f (recolor z (info z) i).1.1 := by
  have q : live z.1.1 f (choose z (info z)) := by
    rw [choose]
    split
    next e =>
      split
      · exact w.hits e
      exact w.here
    exact w.here
  have t : live z.1.1 f (combine z (info z) i).1.1 := by
    rw [combine]
    split
    · exact w.keys q
    exact w.keys p
  rw [recolor,light]
  split
  · split
    · exact t
    next e =>
      dsimp only
      split_ifs <;> first | exact w.openAt.pivot p | exact (w.woke e).2
  exact t

end Working


end NR15.Islet
