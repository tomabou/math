import FastLDMI.Window.Shear

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D E : Data V K} {s : State V K} {M : Model D}
  {i j k y t : V} {a b : Option V} {m n : ℕ}
  {f : V → K} {P : Finset V} {T : V → Finset V}

namespace Trace
variable {z : Trace V}

namespace Ordered
variable (p : z.Ordered E)
include p

omit [Fintype V] [DecidableEq V] in
theorem unique' (u : 0 < z.rank a) (v : 0 < z.rank b) (e : z.rank a = z.rank b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i => exact ((p.real i v).ne e).elim
  | some i =>
    cases b with
    | none => exact ((p.real i u).ne' e).elim
    | some j => exact congrArg some (p.unique _ _ u e)

theorem ready (q : z.Opens E D f) (v : z.Offered E D f T) :
    (z.roster E f T).Ready D :=
  ⟨q.lifted.alt,p.real,p.unique,v.owned,
    fun _ h _ e _ n => q.apart h (v.owned _ h _ e) (v.only _ h _ e) n,
    fun _ h _ e _ n => q.factor_eq h (v.owned _ h _ e) (v.only _ h _ e) n,
    fun i h => ⟨z.via i,(p.links _ h).1,p.earlier _ h,v.demo _ h⟩⟩

omit [Fintype V] in
theorem mother (u : z.on i) (j : V) (v : z.on j) (e : E.hub j = E.hub i) :
    z.via j = z.via i ∧ z.target j = z.target i := by
  have aa : z.target j = z.target i := by
    rcases p.cell i u with a|a <;> rcases p.cell j v with b|b
    · rw [b,a] at e; rw [e]
    · rw [b,a] at e; exact (p.passive _ v (e.symm ▸ u)).elim
    · rw [b,a] at e; exact (p.passive _ u (e ▸ v)).elim
    · exact b.symm.trans (e.trans a)
  have l := p.links _ v
  have k := p.links _ u
  rw [aa] at l
  exact ⟨p.unique' l.1 k.1 (le_antisymm (l.2.2 _ k.1 k.2.1) (k.2.2 _ l.1 l.2.1)),aa⟩

omit [Fintype V] in
theorem changed (u : z.on i) (w : z.Opens E D f) (T : V → Finset V)
    (l : z.rank (z.via i) ≤ n) :
    Lead (z.roster E f T).rank n ((z.roster E f T).past D (z.target i)) (z.via i) := by
  have g : (z.roster E f T).past D (z.target i) = row E (z.target i) := by
    ext j
    cases j with
    | none => exact congrFun w.source _
    | some j => simp [Roster.past,roster,edge,p.passive _ u,row]
  have eq : (z.roster E f T).rank = z.rank := by funext j; cases j <;> rfl
  rw [g,eq]
  have y := p.links _ u
  exact ⟨⟨⟨y.1,l⟩,y.2.1⟩,fun j k => y.2.2 j k.1.1 k.2⟩

end Ordered

end Trace

end
end FastLDMI.Gliding
