import NR15.Scan.Visit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


def live (x : Front.Data F) (f : Mem Bool) (j : ℕ) : Prop := j < x.1.1 ∧ f j = true

structure Closed (x : Front.Data F) (f : Mem Bool) : Prop where
  sound : Sound x
  group : ∀ i < x.1.1, f (x.2.1 i) = f i
  src : ∀ i < x.1.1, f i = false → x.2.2.2 i = 0
  dead : ∀ i < x.1.1, f i = false → ∀ j < x.1.1, edge x i j = 0

theorem Closed.pivot (g : Closed x f) (t : live x f i) : live x f (x.2.1 i) :=
  ⟨(g.sound.names i t.1).1,(g.group i t.1).trans t.2⟩

theorem silent (p : i < x.1.1) (t : ¬ live x f i) : f i = false := by
  cases a : f i
  · rfl
  exact (t ⟨p,a⟩).elim

structure Valid (x : Front.Data F) (f : Mem Bool) (a : Desk F) : Prop where
  pointer : ∀ i, live x f i → live x f (slot a.2.1 i)
  head : ∀ i, live x f i → live x f (a.2.2 i).1.1
  book : ∀ i < x.1.1, f i = false → (a.1 i).1 = false
  cold : ∀ i < x.1.1, f i = false → a.2.2 i = zeroCard (x.2.1 i)
  link : ∀ i < x.1.1, f i = false → a.2.1 i = (setup x).2.1 i

theorem Closed.start (g : Closed x f) : Valid x f (setup x) := by
  let hits := bucket x.2.1 (fun i => !(decide (x.2.2.2 i = 0))) x.1.1
  have s (i) (p : i < x.1.1) (e : hits (x.2.1 i) ≠ 0) :
      live x f (hits (x.2.1 i)-1) ∧ f i = true := by
    rcases bucket_good x.2.1 (fun i => !(decide (x.2.2.2 i = 0))) x.1.1 (x.2.1 i) with h|⟨j,q,w,u,v⟩
    · exact (e h.1).elim
    have t : f j = true := by
      by_contra a
      simp [g.src j q (Bool.eq_false_iff.mpr a)] at w
    refine ⟨?_,(g.group i p).symm.trans ((congrArg f u.symm).trans ((g.group j q).trans t))⟩
    unfold hits
    rw [v,Nat.add_sub_cancel]
    exact ⟨q,t⟩
  constructor
  · intro i p
    change live x f (slot (bucket x.2.1 (fun _ => true) x.1.2) i)
    unfold slot
    rcases bucket_good x.2.1 (fun _ => true) x.1.2 i with h|⟨j,q,_,r,w⟩
    · rwa [ite_eq_left h.1]
    rw [w,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    exact ⟨q.trans_le g.sound.valid,(g.group _ (q.trans_le g.sound.valid)).symm.trans
      ((congrArg f r).trans p.2)⟩
  · intro i p
    simp only [setup,tab_in _ _ p.1]
    change live x f (light x hits 1 (0,0,0) (x.2.1 i) (zeroCard (x.2.1 i))).1.1
    simp only [light,zeroCard,ite_true]
    split
    · exact g.pivot p
    next t =>
      dsimp only
      split
      · exact g.pivot p
      exact (s i p.1 t).1
  · intros; rfl
  · intro i p t
    have a : hits (x.2.1 i) = 0 := by
      by_contra q
      rw [(s _ p q).2] at t
      contradiction
    simp only [setup,tab_in _ _ p,light,zeroCard,ite_true]
    rw [show bucket x.2.1 (fun i => !(decide (x.2.2.2 i = 0))) x.1.1 (x.2.1 i) = 0 from a,ite_eq_left rfl]
  · intros; rfl


end NR15.Islet
