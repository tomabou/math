import NR53.NextRoot

/-! Certified output of an actual scan. The length guards exclude
openings strictly before the end of this interval. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

def Guarded (y : Drive F) (n : ℕ) :=
  ∀ i : Fin n, y.2.2.1 ≤ y.2.2.2 i.val

structure Inspection (R : Hubs D H) (y : Drive F) where
  root : OnRoot R y
  guard : Guarded y n
  res : (startHubs R y).Resolution
  guide : Guide res
  view : Shows (travel y).1 guide
  prefer : Prefer guide
  pos : 0 < (travel y).2
  le : (travel y).2 ≤ y.2.2.1
  safe : guide.Safe D.B D.c (evalAt n y.1.2) y.2.1 (fun i => due y (travel y).1 i.val)
    (travel y).2
  event : (travel y).2 < y.2.2.1 →
    guide.Event D.B D.c (evalAt n y.1.2) y.2.1 (fun i => due y (travel y).1 i.val)
      (travel y).2

theorem inspect [Fintype H] (h : OnRoot R y) (l : Guarded y n) (q : 0 < y.2.2.1) :
    Nonempty (Inspection R y) := by
  obtain ⟨A,g,v,f,t,b,r,e⟩ := h.travel_spec q (fun i => q.trans_le (l i))
  exact ⟨⟨h,l,A,g,v,f,t,b,((r _).mp le_rfl).2,fun w => e.resolve_left w.ne⟩⟩

def later (y : Drive F) := along y (travel y).1 (travel y).2

namespace Inspection
variable (w : Inspection R y)

def balance := w.guide.stage.fuel (evalAt n y.1.2)

def parts := w.guide.clusters D.B D.c D.form

theorem next : OnRoot w.parts (later y) := w.root.next_root w.view w.safe

include w

theorem positive : 0 < y.2.2.1 := w.pos.trans_le w.le

theorem guards : Guarded (later y) n :=
  fun i => (Nat.sub_le _ _).trans (w.guard i)

theorem price :
    evalAt n (later y).1.2 = w.guide.advance (evalAt n y.1.2) (travel y).2 :=
  funext (fun i => w.root.price_at w.view i)

theorem decrease (a : Inspection w.parts (later y)) : a.balance < w.balance := by
  have q : (travel y).2 < y.2.2.1 := Nat.sub_pos_iff_lt.mp a.positive
  have d : ∀ i : Fin n, (travel y).2 ≠ due y (travel y).1 i.val := by
    intro i
    unfold due
    split_ifs
    · exact q.ne
    · exact (q.trans_le (w.guard i)).ne
    · exact q.ne
  have h := a.root.scene
  rw [w.price] at h
  have e := w.root.end_time w.view w.pos
  unfold balance
  rw [w.price]
  exact event_drop h a.prefer w.pos (w.event q)
    ⟨fun _ _ => .inl (fun _ _ => ⟨rfl,rfl⟩)⟩ e.arrives
    (fun _ => ⟨Retains.outside _ _ _,d⟩)

end Inspection
end NR53.Front
