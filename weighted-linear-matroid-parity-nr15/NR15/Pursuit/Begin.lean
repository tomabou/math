import NR15.Pursuit.Action

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

def params (x : Source F n) (S : Set (Fin n)) (m f : Mem Bool) : Rule :=
  ((x.scale,m),f,Mouth.mass x.scale S)

def issue (x : Source F n) (S : Set (Fin n)) (m f : Mem Bool)
    (y : Panel F) (d : ℕ) (book : Mem Bank.Page) (k : ℕ) : Job F :=
  ((params x S m f,x.cap),y,(d,book),k)

def extend (book : Mem Bank.Page) (d : ℕ) (y : Panel F) (i : Fin n) :=
  store book d (page y.1 i.val)

def pick (x : Source F n) (S : Set (Fin n)) (m f : Mem Bool) (y : Panel F) :=
  search (params x S m f) y

structure Ready (x : Source F n) (S : Set (Fin n)) (m f : Mem Bool)
    (y : Panel F) (a : Bank.Old F n) : Prop where
  correct : x.State a
  shown : Screen x.color a y
  marks : Handoff.Marked x.hit m
  group : Handoff.Marked S f
  fits : Handoff.Inside S a.owner

namespace Ready
variable (z : Ready x S m f y a)
include z

theorem test :
    (pick x S m f y = 0 ∧ Done x a S) ∨
    (∃ i : Fin n, pick x S m f y = i.val+1 ∧ Lead x a S i) :=
  located z.shown.board z.marks z.group _ _

theorem start (l : Lead x a S i) :
    ∃ a₁, Meter.Step x a a₁ (page y.1 i.val) i ∧
      Ready x S m f (stage y i.val x.cap) a₁ := by
  obtain ⟨M,r,_⟩ := z.correct.forest
  have h := z.correct.space l.toHot
  have v : Meter.Step x a (Slope.advance r y i x.cap) (page y.1 i.val) i :=
    ⟨z.correct,l.toHot,layer r z.shown l.live h⟩
  exact ⟨_,v,v.post,view r z.shown l.live h,z.marks,z.group,
    fun _ _ e => z.fits _ _ (v.refine e)⟩

theorem price (v : Meter.Step x a a₁ (page y.1 i.val) i) :
    Slope.cost (y,i.val,x.cap) = Meter.fee x.cap (cell a i) := by
  have e : Handoff.Marked (cell a i) (page y.1 i.val).1 := by
    obtain ⟨r,u,_,k⟩ := v.slot.actual
    rw [k]; exact u.masked
  unfold Slope.cost Slope.wide arm
  dsimp only
  rw [z.shown.board.width,Slope.limit z.shown.board.width e]
  rfl

theorem run (v : Meter.Step x a a₁ (page y.1 i.val) i) (d : ℕ) (book : Mem Bank.Page) :
    let Y := stage y i.val x.cap
    action (issue x S m f y d book (i.val+1))
      (issue x S m f Y (d+1) (extend book d y i) (pick x S m f Y))
      (Meter.fee x.cap (cell a i)) :=
  ⟨decide_eq_true (Nat.succ_pos _),rfl,(Nat.cast_le.mpr (z.price v).le)⟩
end Ready

end NR15.Pursuit
