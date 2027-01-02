import NR15.WP.Weld

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

open Forest
abbrev Heap := Mem ℕ × Forest.Data
def seed (s : Mem ℕ) (i : ℕ) := if s i = 0 then i else s i - 1
def Heap.label (h : ℕ) (d : Heap) (i : ℕ) := climb d.2 (seed d.1 i) h
def Heap.join (h : ℕ) (d : Heap) (i j : ℕ) : Heap :=
  (d.1,merge d.2 (Heap.label h d i) (Heap.label h d j))
def In (n h : ℕ) (d : Heap) (p : Atlas R V A) :=
  n < 2^h ∧ (∀ i < n, seed d.1 i < n) ∧
  ∃ r, Good (range n) d.2 r ∧ p.key = r ∘ seed d.1

theorem In.root {d : Heap} (l : In n h d p) (hi : i < n) : Heap.label h d i = p.key i := by
  obtain ⟨b,a,r,g,e⟩ := l
  rw [e]
  exact g.climb (mem_range.mpr (a i hi)) (by simpa using b)

theorem In.next {d : Heap} (l : In n h d p) (hi : i < n) (hj : j < n)
    (u : q.key = after d.2 p.key (p.key i) (p.key j)) : In n h (Heap.join h d i j) q := by
  simp only [Heap.join,l.root hi,l.root hj]
  obtain ⟨b,a,r,g,e⟩ := l
  have t := mem_range.mpr (a i hi)
  have s := mem_range.mpr (a j hj)
  refine ⟨b,a,after d.2 r (p.key i) (p.key j),?_,?_⟩
  · rw [e];exact g.merge (g.root _ t) (g.root _ s) (g.fixed _ t) (g.fixed _ s)
  rw [u,e]
  funext k
  simp only [Function.comp_apply,after]
  split_ifs <;> rfl

theorem In.merge {d : Heap} (l : In n h d p) (hi : i < n) (hj : j < n)
    (g : DP.Open R V A) (v : Present R a) (x : p.Agrees i a) (y : p.Agrees j a) :
    ∃ q, Weld p q i j ∧ In n h (Heap.join h d i j) q := by
  obtain ⟨q,u,e⟩ := weld g v x y d.2
  exact ⟨_,u,l.next hi hj e⟩

theorem quick_join : Quick F (fun a : ℕ × Heap × ℕ × ℕ => a.1)
    (fun a => Heap.join a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold Heap.join Heap.label;quick

theorem In.start (v : n < 2^h) (e : p.key = seed s)
    (b : ∀ i < n, seed s i < n) : In n h (s,Forest.zero) p :=
  ⟨v,b,id,Forest.initial _,e⟩

end Atlas
end NR15.WP
