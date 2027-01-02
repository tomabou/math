import NR15.Islet.Write
import NR15.Spindle.Entry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


theorem Core_flat (g : Closed x f) (y : Fit (cut x f h) b σ) :
    flat (cut x f h) σ (guard x f h) := by
  refine ⟨?_,y.setup.2⟩
  let p := Scan.repr (cut x f h) σ
  have a (i : ℕ) (t : (guard x f h).2.1 i ≠ 0) :
      ∃ j < x.1.1, names x f h j = i := by
    change tab 0 x.1.1 (fun k => if f k then (setup x).2.1 k else 0) i ≠ 0 at t
    rw [tab] at t
    split_ifs at t
    next _ w =>
      change bucket x.2.1 (fun _ => true) x.1.2 i ≠ 0 at t
      obtain ⟨j,v,_,rfl⟩ := bucket_iff.mp t
      have m := v.trans_le g.sound.valid
      exact ⟨_,m,names_same ⟨m,(g.group _ m).symm.trans w⟩ _⟩
    all_goals contradiction
  intro i
  by_cases q : p i = i
  · exact congrArg (guard x f h).2.1 q
  refine Eq.trans (b:=0) (Classical.byContradiction fun t => ?_) (Eq.symm (Classical.byContradiction fun t => ?_))
  · obtain ⟨j,s,w⟩ := a _ t
    exact q (w.symm.trans ((y.alone j s i).mp w.symm).symm)
  obtain ⟨j,s,w⟩ := a _ t
  exact q (((y.alone j s i).mpr w.symm).trans w)

theorem Closed.core (g : Closed x f) (y : Fit (cut x f h) b σ) :
    Core (guard x f h) (cut x f h) σ := by
  refine ⟨Core_flat g y,?_⟩
  intro k t u
  let d := Rake.sequence (guard x f h) (cut x f h) k
  have p := Nat.mod_lt k (show 0 < x.1.1 from Nat.pos_of_ne_zero
    fun e => by change k < count x at t; simp [count,e] at t)
  have c := g.trace h (k:=k) t.le
  have z : eligible x (course x k) (k%x.1.1) := (c.eligible g p h).symm.trans u
  have w : WithCut (jobs x k (course x k)) f d := ⟨⟨g,c.ready,c.ready.active g p z⟩,c⟩
  let j := jobs x k (course x k)
  change (combine (sub j f h d) (info (sub j f h d)) (point j)).1.2.1 ≠ 0
  rw [w.list,w.combined h w.here]
  exact g.sound.active _ t z


end NR15.Islet
