import NR15.WP.Journal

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
variable {d₀ : Heap}

structure Clear (n h : ℕ) (d : Heap) (p : Atlas R V A) : Prop where
  good : In n h d p
  away : ∀ i, n ≤ i → seed d.1 i = i ∧ parent d.2 i = i ∧ p.key i = i

theorem Clear.key (e : Clear n h d₀ p) : Heap.label h d₀ = p.key := by
  funext j
  by_cases v : j < n
  · exact e.good.root v
  obtain ⟨x,y,z⟩ := e.away j (le_of_not_gt v)
  rw [Heap.label,x,z,climb]
  exact Function.iterate_fixed y _

theorem Clear.lt (e : Clear n h d₀ p) (v : i < n) : p.key i < n := by
  obtain ⟨_,b,r,t,y⟩ := e.good
  rw [y]
  exact mem_range.mp (t.root _ (mem_range.mpr (b _ v)))

theorem Clear.start (v : n < 2^h) (e : p.key = seed s)
    (b : ∀ i < n, seed s i < n) (y : ∀ i, n ≤ i → seed s i = i) : Clear n h (s,Forest.zero) p :=
  ⟨In.start v e b,fun i l => ⟨y i l,rfl,by rw [e,y i l]⟩⟩

theorem Clear.join (l : Clear n h d₀ p) (hi : i < n) (hj : j < n)
    (g : DP.Open R V A) (v : Present R a) (x : p.Agrees i a) (y : p.Agrees j a) :
    ∃ q, Weld p q i j ∧ Clear n h (Heap.join h d₀ i j) q := by
  obtain ⟨q,t,m⟩ := weld g v x y d₀.2
  refine ⟨_,t,l.good.next hi hj m,fun k w => ?_⟩
  obtain ⟨a₀,u,o⟩ := l.away k w
  have u₁ := l.lt hi
  have u₂ := l.lt hj
  have e : k ≠ p.key i := by omega
  have f : k ≠ p.key j := by omega
  refine ⟨a₀,?_,?_⟩
  · simp only [Heap.join,l.key,merge]
    split
    · exact u
    all_goals split <;> simp only [Forest.attach,parent,store_other _ _ e,store_other _ _ f] <;>
      exact u
  rw [m]
  unfold after
  split_ifs <;> simp [redirect,o,e,f]

theorem quick_issue : Quick F (fun p : ℕ × Heap × Journal F => p.2.2.1*(p.1+1)) issued := by
  let X := ℕ × Heap × Journal F
  let n (x : X) := x.2.2.1
  let s (x : X) := walkFlags (Heap.label x.1 x.2.1) x.2.2
  let U (x : X) := (x.1:ℝ)+1
  have b := Quick.unit (fun x : X => n x*(x.1+1))
  refine Paid.loop (s:=s) (n:=n) (U:=U) b (Quick.unit (fun x : X => x.1)) 1 ?_
    Paid.input.snd.snd.fst (fixed_cleanFlags.paid _ b) ?_
  · intro x; simp [U,n]
  exact quick_raise.app (fun _ => le_add_of_nonneg_left (by positivity))
    (fun _ => le_add_of_nonneg_right zero_le_one)

end Atlas
end NR15.WP
