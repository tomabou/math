import NR15.WP.Flags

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

abbrev Journal (F : Type) := ℕ × Mem (Action F)
def blank (F : Type) [Field F] : Journal F := (0,fun _ => take F 0)
def put (a : Action F) (b : Journal F) : Journal F := (b.1+1,store b.2 b.1 a)
def Lists (b : Journal F) (l : List (Action F)) := b.1 = l.length ∧ Run.Flow.Shows b.2 l

variable {d₀ : Journal F} {L : List (Action F)}

theorem blank_lists : Lists (blank F) [] := ⟨rfl,.nil _⟩

theorem Lists.push (t : Lists d₀ L) (a : Action F) : Lists (put a d₀) (L ++ [a]) := by
  refine ⟨by simp [put,t.1],?_⟩
  intro j hj
  change store _ _ _ _ = _
  rw [t.1]
  by_cases k : j < L.length
  · rw [store_other _ _ k.ne,List.getElem_append_left k,t.2 _ k]
  rw [List.getElem_append_right (le_of_not_gt k)]
  have v : j = L.length := by rw [List.length_append,List.length_singleton] at hj;omega
  subst j;simp

def walkFlags (s : ℕ → ℕ) (b : Journal F) : ℕ → Flags F
  | 0 => cleanFlags _
  | n+1 =>
    let a := b.2 (b.1-(n+1))
    raiseFlag a (s a.2.1) n (walkFlags s b n)

theorem Lists.walk (w : Lists d₀ L) (s : ℕ → ℕ) :
    walkFlags s d₀ d₀.1 = flagsFor s L := by
  suffices ∀ n ≤ d₀.1, walkFlags s d₀ n = flagsFor s (L.drop (d₀.1-n)) by
    simpa using this d₀.1 le_rfl
  intro n
  induction n with
  | zero => simp [w.1,walkFlags,flagsFor]
  | succ n ih =>
    intro h
    have el := w.1
    have y : d₀.1-(n+1) < L.length := by omega
    rw [walkFlags,ih (by omega),w.2 _ y,List.drop_eq_getElem_cons y,flagsFor]
    rw [show d₀.1-(n+1)+1 = d₀.1-n by omega,List.length_drop]
    rw [show L.length - (d₀.1-n) = n by omega]

def issued (p : ℕ × Heap × Journal F) :=
  walkFlags (Heap.label p.1 p.2.1) p.2.2 p.2.2.1

theorem fixed_cleanFlags : Fixed F (fun _ : X => cleanFlags F) := by
  unfold cleanFlags none raw; circuit

theorem quick_raise : Quick F (fun y : ((ℕ × Heap × Journal F) × ℕ) × Flags F => y.1.1.1)
    (fun y =>
      let d := y.1.1.2.2
      let a := d.2 (d.1-(y.1.2+1))
      raiseFlag a (Heap.label y.1.1.1 y.1.1.2.1 a.2.1) y.1.2 y.2) := by
  unfold Heap.label
  quick

end Atlas
end NR15.WP
