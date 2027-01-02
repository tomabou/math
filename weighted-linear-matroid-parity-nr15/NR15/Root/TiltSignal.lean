import NR15.Root.TiltBoth

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


theorem Twin.low (t : Twin V A a b j k) (w : Best R (Pair V A a b) P)
    (g : V ⊆ R) (n : Needle V A a b P j x)
    (p : k ∈ V) (m : j < k) : read P x (A k) = 0 := by
  by_contra h
  have y := n.jump w.ok p t t (fun _ _ _ => rfl) h
  have r := w.top _ (insert_subset (g p) ((erase_subset ..).trans w.sub)) y
  obtain ⟨l,d,u,v⟩ := r k (mem_insert_self ..)
    (fun e => m.ne (t.unique w.ok (mem_inter.mp n.col).1 e))
  exact u (mem_insert_of_mem (mem_erase.mpr ⟨(m.trans v).ne',d⟩))

structure Crux (R V : Finset ℕ) (A : Columns F) (a b : Col F)
    (P : Finset ℕ) (j : ℕ) (x : Col F) : Prop where
  supports : P ⊆ R
  current : read P x (A j) ≠ 0
  blocked : ∀ k ∈ V, j < k → Twin V A a b j k → read P x (A k) = 0

theorem crux (w : Best R (Pair V A a b) P) (g : V ⊆ R) (r : j ∈ P ∩ V) :
    ∃ x, Crux R V A a b P j x := by
  obtain ⟨x,n⟩ := needle w.ok r
  exact ⟨x,w.sub,n.value.trans_ne one_ne_zero,fun _ h l t => t.low w g n h l⟩

def Quiet (V : Finset ℕ) (A : Columns F) (a b : Col F) (j : ℕ) (Q : Finset ℕ)
    (x : Col F) := ∀ k ∈ V, j < k → Twin V A a b j k → read Q x (A k) = 0

theorem quiet_live (w : Best R (Pair V A a b) P) (g : Open R V A) (h : j ∈ P)
    (r : Reach R V A a b P i) (v : Project V A a b P i x) :
    Quiet V A a b j (insert i P) (Function.update (-x) i 1) := by
  intro k t m u
  rw [read_act r.row.2,u.killed w g h t m r v]

end NR15.Root.Tilt
