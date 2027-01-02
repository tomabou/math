import NR15.Islet.Closed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


namespace Valid
variable (g : Closed x f) (w : Valid x f a)
include g w

theorem warm (t : live x f i) : live x f (Front.lookup x a i).1.1 :=
  w.head _ (w.pointer _ (g.pivot t))

theorem sleeping (t : i < x.1.1) (v : f i = false) :
    Front.lookup x a i = zeroCard (x.2.1 i) := by
  have l := (g.sound.names i t).1
  have e := (g.group i t).trans v
  unfold Front.lookup slot
  rw [w.link _ l e]
  change a.2.2 (if bucket x.2.1 (fun _ => true) x.1.2 (x.2.1 i) = 0 then _
    else bucket x.2.1 (fun _ => true) x.1.2 (x.2.1 i) - 1) = _
  rcases bucket_good x.2.1 (fun _ => true) x.1.2 (x.2.1 i) with b|⟨j,u,_,r,q⟩
  · rw [ite_eq_left b.1,w.cold _ l e,(g.sound.names _ t).2]
  have h := u.trans_le g.sound.valid
  rw [q,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
    w.cold _ h ((g.group _ h).symm.trans ((congrArg f r).trans e)),r]

theorem active (t : i < x.1.1) (b : eligible x a i) : live x f i := by
  by_contra y
  simp [eligible,w.sleeping g t (silent t y),zeroCard] at b
end Valid

structure Working (z : Front.Job F) (f : Mem Bool) : Prop where
  openAt : Closed z.1.1 f
  ready : Valid z.1.1 f z.1.2
  here : live z.1.1 f (point z)

namespace Working
variable (w : Working z f)
include w

theorem bound : size z ≤ z.1.1.1.1 := by
  unfold size Front.width
  split
  · exact le_rfl
  exact w.openAt.sound.valid

theorem keys (t : live z.1.1 f i) : live z.1.1 f (key z i) :=
  w.ready.warm w.openAt t

theorem asleep (t : i < z.1.1.1.1) (y : f i = false) :
    atOld z i = zeroCard (z.1.1.2.1 i) :=
  w.ready.sleeping w.openAt t y

theorem sep (_t : i < z.1.1.1.1) (y : f i = false) : i ≠ point z :=
  fun h => by rw [h,w.here.2] at y; contradiction

theorem empty (t : i < z.1.1.1.1) (y : f i = false) : (book z i).1 = false := by
  rw [book,post,store_other _ _ (w.sep t y)]
  exact w.ready.book _ t y

theorem muted (t : i < z.1.1.1.1) (y : f i = false) : signal z i = 0 := by
  have p := w.here.1
  have q : (book z (point z)).2.1 < z.1.1.1.1 := by
    rw [book,post,store_same]
    exact (w.keys w.here).1
  simp only [signal,row,origin,w.openAt.dead _ t y _ p,w.openAt.dead _ t y _ q,mul_zero,sub_zero]

theorem clash (t : i < size z) (y : collides z i) : live z.1.1 f i := by
  have p := t.trans_le w.bound
  by_contra u
  simp [collides,w.empty p (silent p u)] at y

theorem hits (t : existsHit z (info z)) : live z.1.1 f (info z).1 := by
  rw [existsHit,Bool.and_eq_true,decide_eq_true_eq] at t
  exact w.clash t.1 t.2

end Working


end NR15.Islet
