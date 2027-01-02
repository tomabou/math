import NR15.WP.Crown

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Union
variable {b₀ b₁ : Heap} {f₀ f₁ : ℕ → ℕ} {κ : Type}

open Forest

def Legal (n h : ℕ) (b : Heap) :=
  n < 2^h ∧ (∀ i < n, seed b.1 i < n) ∧ ∃ r, Good (range n) b.2 r

theorem new (l : n < 2^h) (v : ∀ i < n, seed s i < n) : Legal n h (s,Forest.zero) :=
  ⟨l,v,id,Forest.initial _⟩

theorem beginning : Heap.label h (s,Forest.zero) = seed s := by
  funext k
  exact Function.iterate_fixed (f:=Forest.parent Forest.zero) rfl _

theorem Legal.bounds (l : Legal n h b₀) (x : i < n) :
    Heap.label h b₀ i < n ∧ Forest.parent b₀.2 (Heap.label h b₀ i) = Heap.label h b₀ i := by
  obtain ⟨p,z,r,y⟩ := l
  have e := mem_range.mpr (z i x)
  have t := y.root _ e
  rw [Heap.label,y.climb e (by simpa using p)]
  exact ⟨mem_range.mp t,(y.atRoot _ t).mpr (y.fixed _ e)⟩

theorem Legal.join (l : Legal n h b₀) (x : i < n) (y : j < n) :
    Legal n h (Heap.join h b₀ i j) := by
  obtain ⟨a,b⟩ := l.bounds x
  obtain ⟨c,d⟩ := l.bounds y
  obtain ⟨p,z,r,v⟩ := l
  exact ⟨p,z,_,v.merge (mem_range.mpr a) (mem_range.mpr c)
    ((v.atRoot _ (mem_range.mpr a)).mp b) ((v.atRoot _ (mem_range.mpr c)).mp d)⟩

theorem Legal.effect (l : Legal n h b₀) (x : i < n) (y : j < n) (z : k < n) :
    Heap.label h (Heap.join h b₀ i j) k =
      Forest.after b₀.2 (Heap.label h b₀) (Heap.label h b₀ i) (Heap.label h b₀ j) k := by
  obtain ⟨a,b⟩ := l.bounds x
  obtain ⟨c,d⟩ := l.bounds y
  obtain ⟨p,w,r,v⟩ := l
  have g := v.merge (mem_range.mpr a) (mem_range.mpr c)
    ((v.atRoot _ (mem_range.mpr a)).mp b) ((v.atRoot _ (mem_range.mpr c)).mp d)
  have t := mem_range.mpr (w _ z)
  change climb (merge b₀.2 (Heap.label h b₀ i) (Heap.label h b₀ j)) (seed b₀.1 k) h = _
  rw [g.climb (k:=h) t (by simpa using p)]
  unfold Forest.after redirect
  have u : Heap.label h b₀ k = r (seed b₀.1 k) := v.climb t (by simpa using p)
  split_ifs <;> simp [u]

def near (f : ℕ → ℕ) (i j k : ℕ) := f k = f i ∨ f k = f j

theorem Legal.identify (l : Legal n h b₀) (x : i < n) (y : j < n) (z : k < n)
    (w : u < n) :
    Heap.label h (Heap.join h b₀ i j) k = Heap.label h (Heap.join h b₀ i j) u ↔
      Heap.label h b₀ k = Heap.label h b₀ u ∨
        near (Heap.label h b₀) i j k ∧ near (Heap.label h b₀) i j u := by
  rw [l.effect x y z,l.effect x y w,Forest.after_iff]
  unfold near;grind

theorem Legal.locate (l : Legal n h b₀) (x : i < n) (y : j < n) (z : k < n) :
    (near (Heap.label h b₀) i j k →
      Heap.label h (Heap.join h b₀ i j) k = Heap.label h b₀ i ∨
      Heap.label h (Heap.join h b₀ i j) k = Heap.label h b₀ j) ∧
    (¬near (Heap.label h b₀) i j k →
      Heap.label h (Heap.join h b₀ i j) k = Heap.label h b₀ k) := by
  rw [l.effect x y z]
  unfold near Forest.after redirect
  split_ifs <;> grind

end Union
end NR15.WP
