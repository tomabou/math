import NR15.Root.TiltNeedle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


def jump (P : Finset ℕ) (j k : ℕ) := insert k (P.erase j)

theorem jump_read (r : j ∈ P) (n : k ∉ P.erase j) (y : Col F) (h : c j = c k) :
    read (jump P j k) y c = read P (Function.update y j (y k)) c := by
  rw [jump,read_insert n]
  have w : read P (Function.update y j (y k)) c =
      y k * c j + read (P.erase j) (Function.update y j (y k)) c := by
    rw [← insert_erase r,read_insert (notMem_erase _ _),Function.update_self,
      erase_insert (notMem_erase _ _)]
  rw [w,h]
  exact congrArg (_ + ·) (read_congr (fun i m => (Function.update_of_ne
    (mem_erase.mp m).1 _ _).symm) (fun _ _ => rfl))

theorem jump_sdiff (l : j ∈ V) (q : k ∈ V) :
    jump P j k \ V = P \ V := by
  ext i
  by_cases w : i = k
  · simp [w,q]
  by_cases h : i = j
  · simp [h,l]
  simp [jump,h,w]

theorem jump_later (n : k ∉ P.erase j) (t : j ≤ k) :
    Covers (jump P j k) P := by
  intro i u h
  have m : i = j := by_contra fun e => h (mem_insert_of_mem (mem_erase.mpr ⟨e,u⟩))
  have a : j ≠ k := fun e => h (mem_insert.mpr (Or.inl (m.trans e)))
  exact ⟨k,mem_insert_self ..,fun s => n (mem_erase.mpr ⟨a.symm,s⟩),m ▸ lt_of_le_of_ne t a⟩

theorem Needle.jump (u : Needle V A a b P j x) (w : Pair V A a b P) (v : k ∈ V)
    (e : Twin V A a b j k) (g : Twin V B a b j k)
    (same : ∀ l ∈ P ∩ V, l ≠ j → B l = A l)
    (n : read P x (B k) ≠ 0) : Pair V B a b (jump P j k) := by
  obtain ⟨m,s⟩ := mem_inter.mp u.col
  have z : k ∉ P.erase j := fun h => (mem_erase.mp h).1 (e.unique w m (mem_erase.mp h).2).symm
  refine ⟨by rw [jump_sdiff s v,w.two],?_⟩
  intro y l p q
  have t : Vanish P (Function.update y j (y k)) := by
    refine u.use w ?_ ((jump_read m z y g.first).symm.trans p)
      ((jump_read m z y g.second).symm.trans q) ?_ n
    · intro a h r
      obtain ⟨i,f⟩ := mem_inter.mp h
      rw [← same _ h r,← jump_read m z y (g.equal _ f)]
      exact l _ (mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨r,i⟩),f⟩)
    rw [← jump_read m z y (g.equal _ v)]
    exact l _ (mem_inter.mpr ⟨mem_insert_self ..,v⟩)
  intro i h
  rcases mem_insert.mp h with rfl|r
  · simpa using t j m
  rw [← Function.update_of_ne (mem_erase.mp r).1 (y k) y]
  exact t _ (mem_erase.mp r).2

end NR15.Root.Tilt
