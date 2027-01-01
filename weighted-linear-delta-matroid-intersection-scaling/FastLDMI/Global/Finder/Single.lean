import FastLDMI.Global.Finder.PricePair

/-! # Price of any singleton, with no basis vectors expanded at runtime -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

variable {u : Record V K} {m : Machine V K}

theorem Exact.probe (e : Exact k s B f q a u r) (n : j ≠ k) :
    ∃ x, s.Success B f (u.pick j) x ∧ ∀ i, x i ≠ 0 → q i = r j := by
  have p : j ∈ u.indices := e.covers_all ▸ mem_erase.mpr ⟨n,mem_univ j⟩
  obtain ⟨y,w,t⟩ := e.free.one p
  let x : V → K := fun i => if q i = r j then y i else 0
  have h (i : V) (b : i ∈ u.indices) :
      x ⬝ᵥ u.vector i = if r i = r j then y ⬝ᵥ u.vector i else 0 := by
    have hi : i ≠ k := fun h => e.spare (h ▸ b)
    split
    · rename_i z
      refine sum_congr rfl fun l _ => ?_
      by_cases n : u.vector i l = 0
      · simp [n]
      simp [x,e.pure i hi l n,z]
    rename_i z
    refine sum_eq_zero fun l _ => ?_
    by_cases n : u.vector i l = 0
    · simp [n]
    simp [x,e.pure i hi l n,z]
  have no : ¬u.higher j x := by
    rintro ⟨i,b,o,t'⟩
    exact t' (by simp [h i b,t i b (ne_of_apply_ne u.height o.ne')])
  refine ⟨x,(e.leading _ p _ no).mpr (by simpa [h _ p] using w),fun i v => ?_⟩
  exact by_contra fun n => v (if_neg n)

theorem singleton (p : Problem s B f h q a)
    (e : Exact k s B f q a u m.price) : Singleton k s h q a u m := by
  intro j n y w b
  obtain ⟨x,c,d⟩ := e.probe n
  rw [w] at c
  have z := crossed c
  rw [b] at z
  exact z.imp (fun t => ⟨(p.row _ t.1).symm,(d _ t.2).symm⟩)
    (fun t => ⟨(p.row _ t.1).symm,(d _ t.2).symm⟩)

end Heavy

end
end FastLDMI.Global.Finder
