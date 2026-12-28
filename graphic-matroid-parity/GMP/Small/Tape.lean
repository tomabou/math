import GMP.Graphic.Pivot
import GMP.Structures.Generate
import GMP.Greedy.Commit
import GMP.Outer.Scales

/-!
# A transposable sequence of binary additions

One gate adds its source cell to its destination. Transposing swaps these
two indices and reverses the order of execution. Both directions use the
same tape, even with repeated vertices, loops and empty components.
-/

namespace GMP.Small

open Finset

abbrev Bit := ZMod 2
abbrev Gate := ℕ × ℕ
abbrev Tape := Array Gate
abbrev Values := ℕ → Bit

def update (g : Gate) (x : Values) : Values :=
  fun i => x i + if g.2 = i then x g.1 else 0

def forward (t : Tape) (x : Values) :=
  t.toList.foldl (fun y g => update g y) x

def reverse (t : Tape) (x : Values) :=
  t.toList.foldr (fun g y => update g.swap y) x

def Fits (w : ℕ) (t : Tape) := ∀ g ∈ t, g.1 < w ∧ g.2 < w

def pair (w : ℕ) (x y : Values) := ∑ i ∈ range w, x i * y i

variable {w : ℕ} {t : Tape}

theorem Fits.push (h : Fits w t) (g : Gate) (a : g.1 < w) (b : g.2 < w) :
    Fits w (t.push g) := by
  intro e he
  rcases Array.mem_push.mp he with c|rfl
  · exact h _ c
  exact ⟨a,b⟩

theorem forward_push (t : Tape) (x : Values) (g : Gate) :
    forward (t.push g) x = update g (forward t x) := by
  simp [forward]

theorem reverse_push (t : Tape) (y : Values) (g : Gate) :
    reverse (t.push g) y = reverse t (update g.swap y) := by
  simp [reverse]

theorem update_pair (g : Gate) (a : g.1 < w) (b : g.2 < w) (x y : Values) :
    pair w (update g x) y = pair w x (update g.swap y) := by
  simp [pair,update,add_mul,mul_add,ite_mul,mul_ite,sum_add_distrib,a,b]

theorem Fits.transpose (h : Fits w t) (x y : Values) :
    pair w (forward t x) y = pair w x (reverse t y) := by
  have hs : ∀ g ∈ t.toList, g.1 < w ∧ g.2 < w := fun g hg => h g (by simpa using hg)
  unfold forward reverse
  generalize t.toList = l at hs ⊢
  induction l generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,b⟩ := hs g (by simp)
    simp only [List.foldl_cons,List.foldr_cons]
    rw [ih _ (fun i hi => hs i (by simp [hi])),update_pair g a b]

variable {r : ℕ}

def inject (k : ℕ) (z : Fin r → Bit) : Values :=
  fun i => ∑ j, if k + j.val = i then z j else 0

@[simp] theorem inject_at (k : ℕ) (z : Fin r → Bit) (i : Fin r) :
    inject k z (k + i.val) = z i := by simp [inject,Fin.val_inj]

theorem inject_zero (k : ℕ) (z : Fin r → Bit) (i : ℕ)
    (h : i < k ∨ k+r ≤ i) : inject k z i = 0 := by
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem pair_inject (k : ℕ) (z : Fin r → Bit) (x : Values) (h : k+r ≤ w) :
    pair w x (inject k z) = ∑ j, x (k+j.val) * z j := by
  unfold pair inject
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [show k+i.val < w by omega]

theorem inject_pair (k : ℕ) (z : Fin r → Bit) (x : Values) (h : k+r ≤ w) :
    pair w (inject k z) x = ∑ j, z j * x (k+j.val) := by
  rw [show pair w (inject k z) x = pair w x (inject k z) by
    unfold pair; exact sum_congr rfl fun _ _ => mul_comm _ _, pair_inject _ _ _ h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end GMP.Small
