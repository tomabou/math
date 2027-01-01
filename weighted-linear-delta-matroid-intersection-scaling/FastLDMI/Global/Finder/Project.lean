import FastLDMI.Global.Finder.Discharge

/-! # For every nonempty virtual choice the hub probe may be erased -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


variable {E : Matrix U V K} {s : Finset U}

def eraseHub (k : V) (r : V → K) := Function.update r k 0

omit [Fintype V] in
@[simp] theorem eraseHub_at (k : V) (r : V → K) : eraseHub k r k = 0 :=
  Function.update_self ..

theorem eraseHub_dot {z : V → K} (h : z k = 0) : eraseHub k r ⬝ᵥ z = r ⬝ᵥ z := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j = k
  · rw [eq,h,mul_zero,mul_zero]
  rw [eraseHub,Function.update_of_ne eq]

theorem changeProbe (p : Plane P) (m : ¬Shows P ∅) (d : Tests P k r)
    {r' : V → K} (e : ∀ z : V → K, z k = 0 → r ⬝ᵥ z = r' ⬝ᵥ z) :
    Tests P k r' := by
  intro x a b c
  apply d _ a b
  rw [e _ (by
    by_contra ne
    exact m (by simpa [pattern] using d.single p a b ne)),c]

theorem test_erased (p : Plane P) (m : ¬Shows P ∅) :
    Tests P k r ↔ Tests P k (eraseHub k r) :=
  ⟨fun t => changeProbe p m t (fun _ h => (eraseHub_dot h).symm),
    fun t => changeProbe p m t (fun _ h => eraseHub_dot h)⟩

theorem probe_transfer (c : Conormal E s P) (n : f k = 1) (b : Alt B)
    (parity : s.card % 2 = 0) (fail : ¬Reg (gram E B) s) :
    Tests (fuse k f B * P) k r ↔
      KernelTest (gram E B) s (E *ᵥ f) (E *ᵥ eraseHub k r) := by
  have p := (fuse_count n b).toIso.map c.plane
  have m : ¬Shows (fuse k f B * P) ∅ := by
    rw [fuse,Matrix.mul_assoc,basis_empty (fan_unit n) ((slide_iso b).map c.plane),c.close]
    exact fail
  rw [test_erased p m]
  have z : Broken (gram E B) s := ⟨gram_alt _ b,parity,fail⟩
  exact ⟨fun t => z.test.mpr (probe_forward c n (eraseHub_at ..) b t),
    probe_reverse c n (eraseHub_at ..)⟩

theorem probe_empty (c : Conormal E ∅ P) (n : f k = 1) (b : Alt B) :
    Tests (fuse k f B * P) k r ↔ r k ≠ 0 := by
  have e : Same P (Polar.graph ∅ 0) := by
    apply Same.symm
    apply Same.eq_of_on c.plane (coord_plane _)
    intro x h
    obtain ⟨z,m,d⟩ := c.position _ h
    have t : z = 0 := funext fun i => m i (notMem_empty _)
    rw [t,zero_vecMul] at d
    rw [coord_on]
    exact ⟨fun i _ => congrFun d i,fun _ u => (notMem_empty _ u).elim⟩
  rw [(e.map _).tests,← (Port.empty_fuse b n).tests,(vertical_ray K k).tests,Star.dot_unit]

end
end FastLDMI.Global.Finder
