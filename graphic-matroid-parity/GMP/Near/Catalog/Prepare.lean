import GMP.Near.Catalog.Update
import GMP.Near.Catalog.Code

/-!
# Preparing a batch once

Both services consume the very same graph and registration file.
The initial cuts are empty, so the first numerical state can
choose any family of cuts.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short GMP.Reduction.ArrayCode

variable {k : ℕ} {E D T H Q : Type} {p : Method k} {s : Source k} {r : Aggregate.Axes}
    {d : D} {l : Local E D T H Q} {a : Access E} {g : Gate E} {u : Constants}
    {f : Bool} {S : Snapshot E} {e : E}

def empty : Cuts := (0,#[])

def Loaded (l : Local E D T H Q) (d : D) (g : Graph) (z : Depot)
    (b : Ledger E T H) (P : ℕ) :=
  let r := l.setup (d,g,z)
  (∀ S, b.stored empty S r.1) ∧ r.2+b.money r.1 ≤ P

def Provision (p : Method k) (C : ℕ) (s : Source k) (r : Aggregate.Axes)
    (l : Local E D T H Q) (d : D) (L : Network → Depot → Ledger E T H → ℕ → Prop) :=
  ∀ N z, Formed p C s r N → Stock z → Records (feed N.g r) (file z) →
    ∃ b P, L N z b P ∧ Loaded l d N.g z b P

theorem prepare_spec {C : ℕ} {rates : Rates}
    (lists : Bins.Bounds a g rates) (method : Near.Correct f p C)
    (ready : Near.Ready s) (axes : Admissible s r) (valid : S.valid e)
    {L : Network → Depot → Ledger E T H → ℕ → Prop}
    (provision : Provision p C s r l d L) :
    let v := prepare p l (d,s,r,e)
    ∃ N z b P, Formed p C s r N ∧ Records (feed N.g r) (file z) ∧ L N z b P ∧
      Staged p s N z b S empty v.1 ∧ (out v.1).2 = e ∧
      v.2+reserve b rates S v.1 ≤ S.bank e+material s r N C rates.start+P+1 := by
  obtain ⟨N,formed,base,graph,pay,boot,cost⟩ :=
    Aggregate.prepare_spec lists method ready axes valid empty
  obtain ⟨b,P,cert,data⟩ := provision N _ formed boot.2.stock boot.1
  obtain ⟨stable,time⟩ := data
  simp only [prepare,Cost.bind,keep,graph,reserve,out]
  refine ⟨N,_,b,P,formed,boot.1,cert,⟨base,rfl,rfl,boot.2,stable _⟩,pay,?_⟩
  omega

theorem refine_empty (c : Cuts) : Refines empty c := by
  intro u j hj
  exact (Nat.not_lt_zero j hj).elim

end GMP.Near.Catalog
