import WLMI.ColorHeight.Rules
import WLMI.Circuits.SlotSeal

/-! # Matching observations when a compiler slot is supplied as an extra input

Two executions need not have the same clock or even the same number of
structural instructions. We retain equality of the erased result and
preservation of all checked real operations.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Journal
variable {A B : Type} {N b : ℕ}

structure Sim (j k : Journal A) : Prop where
  result : j.erase.eval.1 = k.erase.eval.1
  guard : ∀ b, Checked b k → Checked b j

variable {j k : Journal A} {u v : A → Journal B}

theorem check_bind (j : Journal A) (u : A → Journal B) :
    Checked b (j.bind u) ↔ Checked b j ∧ Checked b (u j.erase.eval.1) := by
  simp only [Checked,events_bind,List.forall_mem_append]

theorem Sim.identical (j : Journal A) : Sim j j := ⟨rfl,fun _ h => h⟩

theorem Sim.done (x : A) : Sim (.done x) (.done x) := identical _

theorem Sim.bind (h : Sim j k) (f : ∀ x, Sim (u x) (v x)) : Sim (j.bind u) (k.bind v) := by
  constructor
  · rw [result_bind,result_bind,h.result]
    exact (f _).result
  · intro b hb
    rw [check_bind,h.result]
    rw [check_bind] at hb
    exact ⟨h.guard b hb.1,(f _).guard b hb.2⟩

theorem Sim.delay {u v : Unit → Journal A} (m : ℕ) (h : Sim (u ()) (v ())) :
    Sim (pay m u) (pay m v) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ⟨ih.result,ih.guard⟩

theorem Sim.tab {u v : Fin N → Journal A} (h : ∀ i, Sim (u i) (v i)) :
    Sim (fill N u) (fill N v) := by
  induction N with
  | zero => exact identical _
  | succ N ih =>
    rw [fill,fill]
    apply delay
    apply (h _).bind
    intro x
    apply bind (ih (fun i => h i.succ))
    exact fun _ => .done _

theorem Sim.down {u v : Fin N → A → Journal A} (h : ∀ i x, Sim (u i x) (v i x))
    (m : ℕ) (hm : m ≤ N) (x : A) :
    Sim (Journal.countdown u m hm x) (Journal.countdown v m hm x) := by
  induction m generalizing x with
  | zero => exact identical _
  | succ _ ih =>
    rw [Journal.countdown,Journal.countdown]
    apply delay
    apply (h _ _).bind
    intro; apply ih

variable {a a' c c' d d' : Twin.Tree} {x y : V}

theorem Sim.seq (ha : Sim (observe a x) (observe a' y))
    (hc : Sim (observe c (out a x)) (observe c' (out a' y))) :
    Sim (observe (.seq a c) x) (observe (.seq a' c') y) := by
  constructor
  · rw [observe,observe,result_bind,result_bind]
    exact hc.result
  · intro b hb
    rw [observe,check_bind] at hb ⊢
    exact ⟨ha.guard b hb.1,hc.guard b hb.2⟩

theorem Sim.pre (h : Atoms Plain a)
    (g : Sim (observe c (out a x)) (observe d y)) :
    Sim (observe (.seq a c) x) (observe d y) := by
  constructor
  · rw [observe,result_bind]
    exact g.result
  · intro b hb
    rw [observe,check_bind]
    exact ⟨Safe.of_atoms h x,g.guard b hb⟩

theorem Sim.right (g : Sim (observe d y) (observe c (out a x))) :
    Sim (observe d y) (observe (.seq a c) x) := by
  constructor
  · rw [observe,result_bind]
    exact g.result
  · intro b hb
    rw [observe,check_bind] at hb
    exact g.guard b hb.2

theorem Sim.follow (ha : Sim (observe a x) (observe a' y)) (c : Twin.Tree) :
    Sim (observe (.seq a c) x) (observe (.seq a' c) y) := by
  apply ha.seq
  rw [show out _ _ = out _ _ from ha.result]
  exact identical _

theorem Sim.plain (h : Atoms Plain a) (g : out a x = out a' y) :
    Sim (observe a x) (observe a' y) :=
  ⟨g,fun _ _ => Safe.of_atoms h x⟩

theorem Sim.pair (ha : Sim (observe a x) (observe a' y))
    (hc : Sim (observe c x) (observe c' y)) :
    Sim (observe (.pair a c) x) (observe (.pair a' c') y) := by
  rw [observe,observe]
  apply ha.bind
  intro
  apply hc.bind
  intro; exact identical _

theorem Sim.branch (ha : Sim (observe a x) (observe a' y))
    (hc : Sim (observe c x) (observe c' y)) (hd : Sim (observe d x) (observe d' y)) :
    Sim (observe (.branch a c d) x) (observe (.branch a' c' d') y) := by
  rw [observe,observe]
  apply ha.bind
  intro v
  apply delay
  split; exact hc; exact hd

theorem Sim.table (ha : ∀ i : Fin N,
    Sim (observe a (.prod x (.nat i.val))) (observe a' (.prod y (.nat i.val)))) :
    Sim (observe (.table N a) x) (observe (.table N a') y) := by
  rw [observe,observe]
  apply bind
  · exact tab ha
  · intro; exact identical _

theorem Sim.fold (ha : Sim (observe a x) (observe a' y))
    (hc : ∀ (i : Fin N) (z : V), Sim (observe c (.prod x (.prod (.nat i.val) z)))
      (observe c' (.prod y (.prod (.nat i.val) z)))) :
    Sim (observe (.fold N a c) x) (observe (.fold N a' c') y) := by
  rw [observe,observe]
  apply delay
  rw [Journal.fold,Journal.fold]
  apply ha.bind
  intro
  exact down hc _ _ _

end WLMI.ColorHeight
