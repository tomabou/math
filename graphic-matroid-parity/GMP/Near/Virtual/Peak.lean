import GMP.Near.Virtual.Stack
import GMP.Near.Virtual.Timing

/-!
# Stack transitions

The stack top is the deepest open interval, with zero representing
the empty set. Leaving a vertex restores exactly the set present
before its entrance.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Near.Radix

def Peak (s : Store) (a : Tape) (P : ℕ → Prop) (t : ℕ) :=
  (t = 0 ∨ P t) ∧ ∀ u, P u → P t ∧ Above s a u t

def Upper (s : Store) (a : Tape) (u v : ℕ) := Live a v ∧ Strict s a v u

def Present (s : Store) (a : Tape) (u v : ℕ) := Live a v ∧ Above s a v u

variable {s : Store} {a q : Tape} {b : Array ℕ} {R N K H u v w i j e : ℕ}
  {P Q : ℕ → Prop}

theorem Peak.congr (h : Peak s a P u) (eq : ∀ v, P v ↔ Q v) : Peak s a Q u :=
  (funext fun v => propext (eq v) : P = Q) ▸ h

theorem Peak.active (h : Peak s a P u) (yes : P v) : P u := (h.2 v yes).1

theorem Peak.above (h : Peak s a P u) (yes : P v) : Above s a v u := (h.2 v yes).2

theorem Peak.here (hu : Live a u) (s : Store) : Peak s a (Present s a u) u :=
  ⟨.inr ⟨hu,Above.refl ..⟩,fun _ hv => ⟨⟨hu,Above.refl ..⟩,hv.2⟩⟩

theorem Sweep.locate (h : Sweep s a q R N K H b)
    (he : e < events a q) (hi : i < events a q) (eq : position b e = position b i) : e = i := by
  rw [← h.sorted.get_pos he,eq,h.sorted.get_pos hi]

theorem Sweep.entered (h : Sweep s a q R N K H b) (hu : Live a u) (v : ℕ) :
    Open a b (position b (enter u)+1) v ↔ Present s a u v := by
  by_cases eq : u = v
  · subst v
    exact ⟨fun _ => ⟨hu,Above.refl ..⟩, fun _ => ⟨hu,Nat.lt_succ_self _,h.increasing hu⟩⟩
  by_cases live : Live a v
  · have unequal := mt (h.locate (enter_lt hu q) (enter_lt live q))
      (show enter u ≠ enter v by unfold enter; omega)
    have odd := mt (h.locate (enter_lt hu q) (leave_lt live q))
      (show enter u ≠ leave v by unfold enter leave; omega)
    have iff := h.enter_open (u := v) hu
    simp only [Strict,Ne,Ne.symm eq,not_false_eq_true,and_true] at iff
    rw [Present,← iff]
    unfold Open
    exact and_congr_right' (by omega)
  simp [Open,Present,live]

theorem Sweep.left (h : Sweep s a q R N K H b) (hu : Live a u) (v : ℕ) :
    Open a b (position b (leave u)+1) v ↔ Upper s a u v := by
  by_cases eq : u = v
  · subst v
    simp [Open,Upper,Strict]
  by_cases live : Live a v
  · have unequal := mt (h.locate (leave_lt hu q) (leave_lt live q))
      (show leave u ≠ leave v by unfold leave; omega)
    have odd := mt (h.locate (leave_lt hu q) (enter_lt live q))
      (show leave u ≠ enter v by unfold enter leave; omega)
    have iff := h.leave_open (u := v) hu
    simp only [Upper,Strict,Ne,Ne.symm eq,not_false_eq_true,and_true,← iff]
    unfold Open
    exact and_congr_right' (by omega)
  simp [Open,Upper,live]

theorem Sweep.idle (h : Sweep s a q R N K H b) (he : e < events a q)
    (zero : idAt a (e/2) = 0) (v : ℕ) :
    Open a b (position b e+1) v ↔ Open a b (position b e) v := by
  by_cases live : Live a v
  · have diff : e/2 ≠ v := fun eq => live (eq ▸ zero)
    have lo := mt (h.locate he (enter_lt live q)) (show e ≠ enter v by unfold enter; omega)
    have hi := mt (h.locate he (leave_lt live q)) (show e ≠ leave v by unfold leave; omega)
    unfold Open
    exact and_congr_right' (by omega)
  simp [Open,live]

theorem Sweep.probed (h : Sweep s a q R N K H b) (hj : j < q.size)
    (top : Peak s a (Open a b (position b (probe a j)+1)) v) :
    Anchor s a (item q j).1 (item q j).2 v := by
  have outside : a.size ≤ probe a j / 2 := by unfold probe; omega
  have zero : idAt a (probe a j / 2) = 0 := congrArg Prod.snd (item_absent a outside)
  have peak : Peak s a (Encloses s a (item q j).1 (item q j).2) v :=
    top.congr (fun u => (h.idle (probe_lt a hj) zero u).trans (h.probe_open hj))
  obtain ⟨hr,hx⟩ := h.fit j hj
  have root : Encloses s a (item q j).1 (item q j).2 ((item q j).1+1) := by
    refine ⟨h.reg.root_live hr,?_⟩
    rw [owner,idAt,h.reg.root _ hr]
    exact ⟨rfl,Inorder.Zone.root h.reg.tree.toLayout hx⟩
  exact ⟨peak.active root,fun _ hu => peak.above hu⟩

end GMP.Near.Virtual
