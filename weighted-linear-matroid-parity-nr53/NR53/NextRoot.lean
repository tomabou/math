import NR53.NextData

/-! Endpoint equality matrix and source of the next scan before
opening. All lookups remain in the initial rectangle. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

namespace OnRoot
variable (h : OnRoot R y) (m : Shows z g)
include h

omit [DecidableEq F] in
theorem next_color (g : Guide A) :
    Graded (g.outside D.B) (side (small n y.1.1.1.2)) Bool.not := by
  obtain ⟨q,b⟩ := h.lit.mono
  have u := g.parallel h.lit.color Bool.not_not b
  intro i j e
  rw [Guide.outside,of_apply] at e
  split at e
  · have v := (u i).cross ((u j).through (D := D) h.data.color Bool.not_not) e
    change side (small n y.1.1.1.2) i = !(side (small n y.1.1.1.2) j) at v
    rw [v,Bool.not_not]
  · exact (e rfl).elim

omit [DecidableEq F] in
theorem next_mono (g : Guide A) :
    ∃ q, MonoRow (side (small n y.1.1.1.2)) q (g.pullRow D.c) := by
  obtain ⟨q,b⟩ := h.lit.mono
  have u := g.parallel h.lit.color Bool.not_not b
  obtain ⟨s,d⟩ := h.data.mono
  exact ⟨s,fun i v => (d.cross (u i) v).symm⟩

include m

theorem next_ok :
    InputOK (g.clusters D.B D.c D.form) (nextData y.1.1 z) := by
  refine ⟨h.data.length,h.data.bound,h.pin m,?_,h.source_at m,h.next_color g,h.next_mono g⟩
  intro i j
  change (if i.val < y.1.1.1.2 then (nextData y.1.1 z).2.2.1 i.val j.val
    else if j.val < y.1.1.1.2 then 0 - (nextData y.1.1 z).2.2.1 j.val i.val
    else 0) = g.outside D.B i j
  split
  · exact h.turns m _ _ (by assumption)
  split
  next b => rw [h.turns m j i b,zero_sub,(g.outside_alt D.form).entry i j]
  · by_contra v
    have a := Ne.symm v
    rw [Guide.outside,of_apply] at a
    split at a
    · have := h.opposite g a; tauto
    · exact a rfl

theorem next_root (q : g.Safe D.B D.c (evalAt n y.1.2) y.2.1
      (fun i => due y z i.val) t) :
    OnRoot (g.clusters D.B D.c D.form) (along y z t) := by
  refine ⟨h.next_ok m,?_,?_,?_⟩
  · intro i j v
    change g.outside D.B i j ≠ 0 at v
    rw [Guide.outside,of_apply] at v
    change 0 ≤ newPrice y z t i.val + newPrice y z t j.val
    rw [h.price_at m,h.price_at m,g.add_price]
    split at v
    next l => exact q.2.2 i j l v
    · exact (v rfl).elim
  · intro i v
    change 0 ≤ y.2.1 - t + newPrice y z t i.val
    rw [h.price_at m,g.add_base]
    exact q.2.1 i v
  · intro i
    change tint (newPrice y z t (g.stage.pin i).val) = tint (newPrice y z t i.val)
    rw [h.price_at m,h.price_at m]
    exact g.tone h.scene _ i

omit [DecidableEq F] in
theorem end_time (pos : 0 < t) :
    EndTime g (startHubs (g.clusters D.B D.c D.form) (along y z t))
      D.B D.c (evalAt n y.1.2) y.2.1 t := by
  have o := g.aligned (c := D.c) D.form
  refine ⟨⟨o.group,o.pin,o.old⟩,h.scene,pos,?_,?_⟩
  · intro i
    change (if y.2.1 - t + newPrice y z t i.val = 0 then g.pullRow D.c i else 0) = _
    rw [h.price_at m,g.add_base]; rfl
  · intro i j
    change (trimmed (g.family D.B D.c D.form) (newPrice y z t)).B i j = _
    rw [trim_at,h.price_at m,h.price_at m,g.add_price]
    simp only [Guide.family,Guide.outside,of_apply]
    split_ifs <;> tauto

end OnRoot
end NR53.Front
