import FastLDMI.Tier.Stream.Blank

/-! # One visit in the upper traversal -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material


def tick (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n) :=
  beginCode e s w u ++ ([gate n e s] ++ drops r n e s)

def enqueue (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) := do
  let c ← insertAll r e s tail
  let z ← Stream.ordinary n e s
  let y ← Pulse.cons z c
  Stream.prepend r e s w u y

omit [Fintype V] in
theorem enqueue_val (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) :
    (enqueue r e s w u tail).val = tick r e s w u ++ tail := by
  simp only [enqueue,bind_val,insertAll_val,ordinary_val,Pulse.cons,
    prepend_val,tick,List.append_assoc,List.cons_append,List.nil_append]

omit [DecidableEq V] [Field K] in
theorem axis_length (r : Axis V) (e : V ≃ Fin m) : r.len = m := by
  rw [r.length_eq,Fintype.card_congr e,Fintype.card_fin]

theorem enqueue_time (r : Axis V) (e : V ≃ Fin m) (s : Entry V K) (w u : Fin n)
    (tail : Program K (m+n)) :
    (enqueue r e s w u tail).time ≤
      2304*((m+n+1)*(1+s.charge.1)+s.charge.2+pairs r s) := by
  have a := insertAll_time r e s tail
  have b := ordinary_time n e s
  have p := prepend_time r e s w u
    ((Stream.ordinary n e s).val :: (insertAll r e s tail).val)
  rw [axis_length r e] at a
  simp only [enqueue,bind_time,Pulse.cons]
  rw [Nat.mul_add (m+n+1) 1,Nat.mul_one]
  omega

structure Shape (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (xs : Program K (m+n)) : Prop where
  regular : ∀ i ∈ xs, i.Regular
  width : Material.width xs = 1+breadth xs
  broad : breadth xs ≤ 4*s.charge.1
  length : xs.length ≤ s.charge.2+pairs r s+6
  active : ∀ i, frequency xs i = flagged (area n e s i)

theorem tick_shape (r : Axis V) (e : V ≃ Fin m) (a : Good s) (t : Packed e s)
    (w u : Fin n) : Shape r e s (tick r e s w u) := by
  obtain ⟨h,g,p,q⟩ := head_size e s w u
  obtain ⟨b,y,z⟩ := drops_spec r n e s
  unfold tick
  constructor
  · intro i m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with k|rfl|k
    · exact h.1 _ k
    · exact gate_regular n a t
    exact b.1 _ k
  · simp only [width_append,breadth_append,g,y,z]
    rw [show Material.width [gate n e s] = 1 from rfl,
      show breadth [gate n e s] = 0 from rfl]
    omega
  · rw [breadth_append,breadth_append,z,show breadth [gate n e s] = 0 from rfl]
    exact p
  · rw [List.length_append,List.length_append,List.length_singleton,drops_length]
    omega
  intro i
  have a := Nat.eq_zero_of_le_zero (h.2 i)
  have b := Nat.eq_zero_of_le_zero (b.2 i)
  rw [frequency_append,frequency_append,a,b,zero_add,add_zero]
  rfl

def motion (e : V ≃ Fin m) (s : Entry V K) : Polar.Change (Fin m) K :=
  primary e s * fuse (e s.origin) (base e s) (contact e s)

variable {E : Finset (Fin n)} {T : Polar.Change (Fin m) K} {v₀ : Fin n}
theorem after_gate (r : Axis V) (e : V ≃ Fin m) (a : Good s)
    (g : Pull (Pending.decode G) E T) :
    Pull (Pending.decode (applyList G ([gate n e s] ++ drops r n e s))) E
      (T * fuse (e s.origin) (base e s) (contact e s)) := by
  rw [Pending.apply_append,drop_exact r a,
    show applyList G [gate n e s] = Instruction.apply G (gate n e s) from rfl,
    gate_exact,fuse,← Matrix.mul_assoc]
  exact (g.linear (linear_unit e a)).contact (contact_alt a e)

theorem tick_pull (r : Axis V) (e : V ≃ Fin m) (a : Good s)
    (g : Pull (Pending.decode G) E T) (d : w ∉ E) (k : u ∉ insert w E)
    (b : FreeAt (Pending.decode G) u) :
    let R := Pending.decode (applyList G (tick r e s w u))
    Pull R (activate s w u E) (T * motion e s) ∧
      Pull R {u} (trial e s G * motion e s) := by
  obtain ⟨y,z⟩ := head_pull e a g d k b
  simp only [tick,Pending.apply_append G (beginCode e s w u),motion,
    ← Matrix.mul_assoc T,← Matrix.mul_assoc (trial e s G)]
  exact ⟨after_gate _ _ a y,after_gate _ _ a z⟩

theorem tick_free (r : Axis V) (e : V ≃ Fin m) (a : Good s)
    (g : FreeAt (Pending.decode G) v₀) (d : v₀ ≠ w) (k : v₀ ≠ u) :
    FreeAt (Pending.decode (applyList G (tick r e s w u))) v₀ := by
  rw [tick,Pending.apply_append,Pending.apply_append,drop_exact r a,
    show ∀ Z : Sq K (m+n), applyList Z [gate n e s] =
      Instruction.apply Z (gate n e s) from fun _ => rfl,gate_exact]
  exact ((g.head e a d k).move _).plus _

end
end FastLDMI.Tier.Stream
