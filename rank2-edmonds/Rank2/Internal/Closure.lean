import Rank2.Internal.Pick

/-! The short phase is an induction on the remaining number of moves,
initially three. The prefix of forced pairs is carried only when the
local coefficients all vanish. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)

variable {m n d : ℕ} {K : Type} [Field K] {s : Support m} {T : Tree s}
    {r i j : Fin m} {x : K} {b : Right m K} {B S : Mid m K} {u : Fin m → K}

structure Phase (T : Tree s) (B : Mid m K) (b : Right m K) (u : Fin m → K)
    (r i j : Fin m) (n : ℕ) : Prop where
  safe : Safe T B b
  le : trio r i j ≤ s
  on : Supported (trio r i j) u
  witness : Witness (T.predicted B b) B b u
  previous : Local (T.predicted B b) B b (trio r i j) →
    (n ≤ 2 → wedge B b r i ≠ 0) ∧
    (n ≤ 1 → wedge B b j r ≠ 0) ∧
    (n ≤ 0 → wedge B b i j ≠ 0)

theorem Phase.start (h : Safe T B b) (hd : trio r i j ≤ s)
    (hu : Supported (trio r i j) u) (hw : Witness (T.predicted B b) B b u) :
    Phase T B b u r i j 3 :=
  ⟨h,hd,hu,hw,fun _ => by omega⟩

theorem Phase.finished (h : Phase T B b u r i j 0) :
    ¬ Local (T.predicted B b) B b (trio r i j) := by
  intro hl
  obtain ⟨ha,hb,hc⟩ := h.previous hl
  have h' := h.safe.active.mono h.le
  have he := complete_three hl h' (hc (by decide)) (hb (by decide)) (ha (by decide))
  exact h.witness.not_vanishes h.on 0 (hl.complete h' he 0)

theorem Phase.rotate (h : Phase T B b u r i j (n+1))
    (hl : Local (T.predicted B b) B b (trio r i j))
    (hm : Move T B b u (trio r i j) r x S) :
    Phase T (advance B S) (moveR B S b) (u-spike r x) i j r n := by
  refine ⟨hm.safe,by rw [trio_rotate]; exact h.le,?_,hm.next,?_⟩
  · rw [trio_rotate]
    exact supported_sub h.on (spike_supported (trio_one ..) _)
  · rw [trio_rotate]
    intro he
    exact ⟨fun _ => hm.forces h.le h.on hl he,
      fun hn => hm.keeps _ _ (trio_one ..) (trio_two ..) ((h.previous hl).1 (by omega)),
      fun hn => hm.keeps _ _ (trio_three ..) (trio_one ..) ((h.previous hl).2.1 (by omega))⟩

theorem Phase.done_at_zero (h : Phase T B b u r i j n)
    (hl : ¬ Local (T.predicted B b) B b (trio r i j)) : Answer T B b 0 :=
  Answer.here h.safe (fun he => hl (he.mono h.le))

theorem Phase.solve (h : Phase T B b u r i j n)
    {z : Fin d → K} (hz : Function.Injective z) (hn : 112 + 84*m < d) :
    ∃ y, Answer T B b y := by
  induction n generalizing r i j B b u with
  | zero => exact ⟨_,h.done_at_zero h.finished⟩
  | succ n ih =>
    by_cases hl : Local (T.predicted B b) B b (trio r i j)
    · obtain ⟨k,hk⟩ := pick_move h.safe h.witness h.le h.on hz hn
      obtain ⟨y,hy⟩ := ih (h.rotate hl hk)
      exact ⟨_,hy.prepend (spike_supported (Support.of_true h.le (trio_one ..)) _) hk.regular⟩
    · exact ⟨_,h.done_at_zero hl⟩

theorem obstruction_answer (h : Safe T B b) (hd : trio r i j ≤ s)
    (ho : ¬ Vanishes (T.predicted B b) B b (trio r i j) 0)
    {z : Fin d → K} (hz : Function.Injective z) (hn : 112 + 84*m < d) :
    ∃ y, Answer T B b y := by
  obtain ⟨k,hk⟩ := witness_grid ho hz (by omega)
  exact (Phase.start h hd (deltaPoint_supported _ _ _) hk).solve hz hn

end Rank2.Internal.Bridge
