import NR53.Continue

/-! Counting an interval up to any cutoff, including the last
unfinished event and all simultaneous openings. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
variable {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G} {A : S.Resolution}
  {g : Guide E} {w : Guide A} {P : Matrix I I F} {d : I → F}
  {b : Stage I} {limit : I → ℕ}

theorem event_drop (next : Scene S P d (g.advance p t) (u-t)) (pref : Prefer w)
    (pos : 0 < t) (event : g.Event B c p u limit t)
    (s : g.stage.Opens b) (h : Arrives b S)
    (kept : b = g.stage → Retains g B c P d ∧ ∀ i, t ≠ limit i) :
    w.stage.fuel (g.advance p t) < g.stage.fuel p := by
  have j := h.joins pref
  apply Stage.progress s j (fun _ => g.decrease pos)
  intro e
  have r := j.pay.1
  rw [e] at r
  have a := kept (Stage.same_ext (s.pay.2 (le_antisymm s.pay.1 r)))
  exact retime next e a.1 event a.2

theorem EndTime.arrives [Fintype G] (h : EndTime g S B c p u t) : Arrives g.stage S := by
  constructor
  · intro i
    change g.who i = _
    by_cases y : E.full (R.ofAxis i)
    · rw [Guide.who,ite_eq_left y,h.pin i y]
    · rw [Guide.who,ite_eq_right y,h.old i y]
  · unfold Projects
    simpa only [g.falling] using (show ∀ x : I → F,
      ∃ y ∈ S.W univ C.c, ∀ i, g.active i → y i = x i from h.persistent)

end NR53.Skew.Hubs
