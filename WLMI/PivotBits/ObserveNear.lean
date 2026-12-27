import WLMI.PivotBits.Delayed
import WLMI.Delay.SparsePhase
import WLMI.Delay.SpinePhase

/-!
# Delayed dictionaries in both compiled stack handlers

Indices in the returned stack are arbitrary. This includes every invalid
pivot and the empty stack. The elapsed time bounds the number of pivots
that have actually been applied to the store.
-/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Delay WLMI.Model WLMI.Layer WLMI.Height
variable {K X : Type} [Field K] [DecidableEq K] {r n k l L T h u a b : ℕ}
    {z y w : Store K r n k l}

def Advance (z y : Store K r n k l) (b : ℕ) : Prop :=
  ∃ xs, xs.length ≤ b ∧ simulate z xs = y

theorem Advance.refl (z : Store K r n k l) (b : ℕ) : Advance z z b :=
  ⟨[],Nat.zero_le _,rfl⟩

theorem Advance.mono (h : Advance z y a) (ha : a ≤ b) : Advance z y b := by
  obtain ⟨xs,hx,he⟩ := h
  exact ⟨xs,hx.trans ha,he⟩

theorem Advance.trans (h₁ : Advance z y a) (h₂ : Advance y w b) : Advance z w (a+b) := by
  obtain ⟨xs,hx,rfl⟩ := h₁
  obtain ⟨ys,hy,rfl⟩ := h₂
  exact ⟨xs++ys,by rw [List.length_append]; omega,by rw [simulate,List.foldl_append]; rfl⟩

theorem Advance.height {A : Gauss.Mat K r n} {g : Gauge K} (hk : 0 < k) (hl : 0 < l)
    (ha : Table g A a) (h : Advance (Delay.start hk hl A) z b) :
    Joint g (Stored z.1) (a+b * rate g (budget g r a)) := by
  obtain ⟨xs,hx,rfl⟩ := h
  exact (run hk hl ha xs).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) a)

theorem unwind (f : Triple r n → Stack r n → X → X × ℕ) (read : X → Store K r n k l)
    (choose : Triple r n → Fin r × Fin n)
    (h : ∀ a s v, read (f a s v).1 = Delay.next (read v) (choose a).1 (choose a).2)
    (s : Stack r n) (v : X) :
    let p := unwindRun f s v
    Advance (read v) (read p.1) p.2 := by
  induction s generalizing v with
  | nil => exact .refl _ _
  | cons a s ih =>
    have hs : Advance (read v) (read (f a s v).1) ((f a s v).2+3) :=
      ⟨[choose a],by rw [List.length_singleton]; omega,(h a s v).symm⟩
    exact hs.trans (ih _)

theorem paired (J : Sparse.Kit K r n h l) (M : MM.Shapes) (x : Sparse.RewindIn J)
    (L T : ℕ) :
    let p := (Sparse.undoCode J L T M).run x
    Advance x.2.2.1.1.1 p.1.1.1.1 p.2 ∧ Advance x.2.2.1.1.2 p.1.1.1.2 p.2 := by
  let f := Sparse.popRun J L T M x
  have h₁ (a s v) := ((Sparse.moveCode J).meter.seq
    (Sparse.commitCode J L T M)).spec (x,a,s,v)
  have hA (a s v) : (f a s v).1.1.1.1 = Delay.next v.1.1.1 a.1 a.2.2 := by
    change (((Sparse.moveCode J).meter.seq (Sparse.commitCode J L T M)).program.run
      (x,a,s,v)).1.1.1.1 = _
    rw [(h₁ a s v).1]; rfl
  have hB (a s v) : (f a s v).1.1.1.2 = Delay.next v.1.1.2 a.2.1 a.2.2 := by
    change (((Sparse.moveCode J).meter.seq (Sparse.commitCode J L T M)).program.run
      (x,a,s,v)).1.1.1.2 = _
    rw [(h₁ a s v).1]; rfl
  have ha := unwind f (fun v => v.1.1.1) (fun a => (a.1,a.2.2)) hA x.2.1 x.2.2
  have hb := unwind f (fun v => v.1.1.2) (fun a => (a.2.1,a.2.2)) hB x.2.1 x.2.2
  simp only [Sparse.undoCode,Cmd.run,Atom.ticks,addCost]
  exact ⟨ha.mono (Nat.le_add_left ..),hb.mono (Nat.le_add_left ..)⟩

theorem single (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)
    (x : Spine.RewindIn J r l) (L T : ℕ) :
    let p := (Spine.undoCode J L T M).run x
    Advance x.2.2.1.1.1 p.1.1.1.1 p.2 := by
  let f := Spine.popRun J L T M x
  have hA (a s v) : (f a s v).1.1.1.1 = Delay.next v.1.1.1 a.1 a.2.2 := by
    have hp := ((Spine.moveCode J).meter.seq (Spine.commitCode J M L T)).spec (x,a,s,v)
    change (((Spine.moveCode J).meter.seq (Spine.commitCode J M L T)).program.run
      (x,a,s,v)).1.1.1.1 = _
    rw [hp.1]; rfl
  have ha := unwind f (fun v => v.1.1.1) (fun a => (a.1,a.2.2)) hA x.2.1 x.2.2
  simp only [Spine.undoCode,Cmd.run,Atom.ticks,addCost]
  exact ha.mono (Nat.le_add_left ..)

end WLMI.PivotBits.Near
