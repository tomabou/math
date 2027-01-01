import FastLDMI.Arms.TJ.Shield.Peel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

theorem Dead.repair (w : Dead D F k x) (d : k ≤ n)
    (u : Supp s x) (h : ∀ i, Supp s (F.arm i)) (g : Grade s F x) :
    ∃ y, Supp D y ∧ Grade s F y ∧
      ∀ r, (∀ i : Fin n, i.val < k → r ⬝ᵥ F.arm i = 0) → r ⬝ᵥ y = r ⬝ᵥ x := by
  induction k generalizing x with
  | zero =>
    refine ⟨x,?_,g,fun _ _ => rfl⟩
    intro i m
    rw [←Star.unit_dot i x]
    refine w _ ?_ (by simp)
    intro j z
    have r : j ≠ i := fun e => m (e ▸ z)
    simp [r]
  | succ k ih =>
    let p : Fin n := ⟨k,d⟩
    obtain ⟨a,w',v⟩ := Dead.peel (p:=p) w u h g
    obtain ⟨y,m,b,z⟩ := ih w' (Nat.le_of_succ_le d)
      (fun i l => by simp [u _ l,h p _ l]) v
    refine ⟨y,m,b,?_⟩
    intro r q
    rw [z r (fun _ b => q _ (Nat.lt_succ_of_lt b)),dotProduct_sub,dotProduct_smul,
      q p (Nat.lt_succ_self _),smul_zero,sub_zero]

def Audit (D : Finset V) (F : TF.Book V K n) (u : ℕ → Bool) :=
  ∀ i : Fin n, u i.val = false ↔ accepts D F i

structure Repair (s D : Finset V) (F G : TF.Book V K n) (u : ℕ → Bool) : Prop where
  pick : G.pick = F.pick
  audit : Audit D F u
  grade : ∀ i, Grade s F (G.arm i)
  same : ∀ i, u i.val = false → G.arm i = F.arm i
  zero : ∀ i, u i.val = true → Supp D (G.arm i)
  diag : ∀ i r, F.before r i → r ⬝ᵥ G.arm i = r ⬝ᵥ F.arm i

theorem fix (h : ∀ i, Supp s (F.arm i)) (a : Audit D F u) :
    ∃ G, Repair s D F G u := by
  have w (i : Fin n) : ∃ y, Grade s F y ∧
      (u i.val = false → y = F.arm i) ∧ (u i.val = true → Supp D y) ∧
      ∀ r, F.before r i → r ⬝ᵥ y = r ⬝ᵥ F.arm i := by
    by_cases q : u i.val = false
    · exact ⟨_,fun _ v => v i,fun _ => rfl,by simp [q],fun _ _ => rfl⟩
    have b : Dead D F i.val (F.arm i) := fun r z v =>
      Classical.byContradiction fun g => q ((a i).mpr ⟨r,z,v,g⟩)
    obtain ⟨y,c,p,d⟩ := b.repair i.isLt.le (h i) h (fun _ v => v _)
    exact ⟨y,p,fun t => (q t).elim,fun _ => c,d⟩
  choose g e using w
  exact ⟨⟨g,F.pick⟩,rfl,a,fun i => (e i).1,fun i => (e i).2.1,
    fun i => (e i).2.2.1,fun i => (e i).2.2.2⟩

end Shield

end
end FastLDMI.Arms.TJ
