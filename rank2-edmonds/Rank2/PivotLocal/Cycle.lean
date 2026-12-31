import Rank2.PivotLocal.Board

/-! A single call to the local solver followed by the corresponding numerical update on success. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k v a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}

open Flow

structure Team (d n p m s f w H G H' k t : ℕ) (P : ℕ[X]) where
  rig : Rig s f w H G H'
  rows : Fintype.card (Fin n) ≤ s*s
  cols : Fintype.card (Fin p) ≤ s*s
  blocks : Fintype.card (Line m) ≤ s*s
  support : 64*k^4*2 ≤ s
  search : Local.Improve.Step d n p m
  valid : Local.Improve.Wins search k t P

namespace Team

def calls (t w : ℕ) := t+1+228*w

def peak (d m s f H G H' k a : ℕ) (P : ℕ[X]) :=
  let h := extent (s*s) a
  P.eval (h+d+m+k) + (a + Rig.peak s f H G H' h)

variable (o : Team d n p m s f w H G H' k t P)

def respond : Flow (Pair d n p m) (Board d n p m) Bool :=
  Flow.test (.seq .snd .fst)
    (.exec (Board.increment o.rig d m o.rows o.cols) true) (.exec .fst false)

def cycle : Flow (Board d n p m) (Board d n p m) Bool :=
  ((Flow.exec ((Board.query d n p m).seq o.search) ()).keep).bind (fun _ => o.respond)

def Judgment (v₀ : Data n p m K) (k : ℕ) (x y : Fin m → K) : Bool → Prop
  | true => score v₀ x < score v₀ y
  | false => (Pencil.rank v₀ (Support.all m) - score v₀ y) * k^2 ≤ 100*m

theorem cycle_ok (hs : State v₀ x D) (hv : InputBound g b v₀) (hx : Stage.Bounded g h x)
    (hz : Stage.Alphabet g b z) (hb : 2 ≤ b) (ha : h+(b+3) ≤ a) :
    ∃ y D' j, Stage.Bounded g (h+(b+3)) y ∧ State v₀ y D' ∧ Judgment v₀ k x y j ∧
      Holds o.cycle (height g) (z,x,D.data) (z,y,D'.data) j
        (calls t w) (peak d m s f H G H' k a P) := by
  have hb' : b ≤ a := by omega
  have hv' : InputBound g a v₀ :=
    ⟨hv.1.mono hb',hv.2.1.mono hb',hv.2.2.mono hb'⟩
  have hh : h ≤ a := by omega
  have hd := hs.small hv' (fun i => (hx i).trans hh) (hb.trans hb') o.rows o.cols o.blocks
  have hu := hb'.trans (grows (s*s) a)
  obtain ⟨j,y,h₁,hy,hk,hp,hn⟩ := o.valid K g _ z D.L D.C D.R (hb.trans hu)
    (Large.Batch.Meeting.alphabet hz hu) hd.1 hd.2.1 hd.2.2
  have h₀ : Meets ((Board.query d n p m).run (height g) (z,x,D.data)) (z,D.data) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := (exec_spec (Code.seq_meets h₀ h₁) ()).keep
  have hj : Meets ((Code.snd.seq .fst : Code (Pair d n p m) _).run
      (height g) ((z,x,D.data),j,y)) j 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  cases j with
  | false =>
    have ht : Holds o.respond (height g) ((z,x,D.data),false,y) (z,x,D.data) false 1 0 :=
      Flow.test_no hj (exec_spec ⟨rfl,le_rfl,le_rfl⟩ _)
    exact ⟨x,D,false,fun i => (hx i).trans (Nat.le_add_right ..),hs,hs.pass (hn rfl),
      (h₂.bind (f := fun _ => o.respond) ht).weaken (by unfold calls; omega)
        (by unfold peak; dsimp only; omega)⟩
  | true =>
    have hw : (footprint y).card ≤ s := by
      rw [footprint_size]
      exact (Nat.mul_le_mul_right _ hk).trans o.support
    obtain ⟨D',hD',hr,h₃⟩ := Board.increment_ok o.rig z o.rows o.cols o.blocks hs hd hx
      (Board.grid hz hb hy) hb hu hw (hp rfl)
    have ht : Holds o.respond (height g) ((z,x,D.data),true,y) (z,x+y,D'.data) true (1+228*w)
        (max 0 (h+b+3 + Rig.peak s f H G H' (extent (s*s) a))) :=
      Flow.test_yes hj (exec_spec h₃ true)
    exact ⟨x+y,D',true,add_grid hx hz.2 hb hy,hD',hr,
      (h₂.bind (f := fun _ => o.respond) ht).weaken (by unfold calls;omega)
        (by unfold peak;dsimp only;omega)⟩

end Team
end Rank2.PivotLocal
