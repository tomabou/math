import NR53.Continue
import NR53.AllPasses

/-! The original scan already prefers the hub on a singleton
component. A proper union can never subsequently be a singleton. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
variable {M : Table F H I} {L : Posted F I} {s z : State F H I}
  {W : Finset I} {n : ℕ}

def Priority (E : R.Resolution) (M : Table F H I) :=
  ∀ k, (M k).wide → (∀ l, E.together k l → l = k) → (M k).pin = R.hub k

theorem Priority.fire (v : Priority E M) {p : H → I} (q : R.Picks c p) (n : ℕ) :
    Priority E (R.fire M c p n) := by
  intro k
  unfold Hubs.fire
  split
  · exact fun b _ => q.prefer k b
  · exact v k

theorem Priority.weld (v : Priority E M) (d : Ledger E M L) (m : L.used i) (k : H) :
    Priority E (R.weld M L i k) := by
  unfold Hubs.weld
  split
  next h =>
    intro l b u
    have out : ¬hit M (R.collect M L i) l := by
      intro y
      obtain ⟨j,t,e⟩ := h
      have a := (d.mates m y).2
      have r := (d.mates m (collect_hit t)).2
      have p := u _ (E.eqv.trans a (E.eqv.symm r))
      exact e (by unfold label; rw [u _ a,p])
    rw [merge,ite_eq_right out] at b ⊢
    exact v l b u
  · exact v

theorem Priority.step (v : Priority E s.rooms) (p : Stable E W s n)
    (h : R.Visit s n i z) : Priority E z.rooms := by
  cases h with
  | skip => exact v
  | take a k q _ y =>
    exact (v.weld (p.active a) (i := i) (Or.inl rfl) k).fire y _

theorem Priority.trajectory {states : ℕ → State F H I} {fn : ℕ → I}
    (v : Priority E (states 0).rooms) (h : History E W states fn) (n : ℕ) :
    Priority E (states n).rooms := by
  induction n with
  | zero => exact v
  | succ n ih => exact ih.step (h.stable n) (h.step n)

theorem Priority.guide [Fintype H] (v : Priority E M) (h : Sealed E M L)
    (y : E.Visible) : Prefer (h.guide y) :=
  fun k e s _ => v k ((h.status y).mpr e) s

end NR53.Skew.Hubs
