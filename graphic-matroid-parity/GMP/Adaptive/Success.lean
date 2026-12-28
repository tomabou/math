import GMP.Adaptive.Compare
import GMP.Adaptive.Rate
import GMP.Compact.Equation

/-!
# What a successful observation certifies

Every hit determines the exact optimum mask and the entire scalar
trace for every choice of continuation. The explicit guarantee for
the allowed region is linear even though k is unbounded.
-/

namespace GMP.Adaptive

open Execution

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def Certified (x : GMP.Input) (z : Log Shortcut.Answer) : Prop :=
  probe L x = (.inl z.1,z.2) ∧
  z.1.size = m ∧ G.Maximum (GMP.decode m z.1) ∧
  z.2.length = Compact.outside G (GMP.decode m z.1).card +
    Compact.attempted (chosen L G) G + overhead L G ∧
  (allowed G L = true → z.2.length ≤ factor L*(n+m+1)) ∧
  ∀ p : GraphicCode, (algorithm L p).Executes x z

theorem certificate {z : Log Shortcut.Answer}
    (yes : probe L (GMP.encode G) = (.inl z.1,z.2)) : Certified L G (GMP.encode G) z := by
  let c := chosen L G
  let a := Compact.probe c (GMP.encode G)
  let y : Log Shortcut.Answer := (z.1,a.2)
  have ext := compare_probe L G
  have first : (probe L (GMP.encode G)).1 = .inl z.1 := congrArg Prod.fst yes
  have old : a = (.inl y.1,y.2) := Prod.ext
    (ext.same.symm.trans first) rfl
  have data := Compact.certificate c G (z := y) old
  have length : z.2.length = y.2.length + overhead L G :=
    (congrArg (fun t => t.2.length) yes.symm).trans ext.count
  refine ⟨yes,data.2.1,data.2.2.1,?_,?_,hit yes⟩
  · exact length.trans (congrArg (· + overhead L G) (Compact.hit_price c G (z := y) old))
  intro admit
  have t := data.2.2.2.2.1
  have eq : c = G.retained.card := ite_eq_left admit
  rw [eq] at t
  rw [length]
  exact (Nat.add_le_add t (le_refl _)).trans (bound L G admit)

theorem returns (admit : allowed G L = true) :
    ∃ z : Log Shortcut.Answer, probe L (GMP.encode G) = (.inl z.1,z.2) := by
  have small : G.retained.card ≤ chosen L G := by rw [chosen,ite_eq_left admit]
  obtain ⟨y,ok⟩ := Compact.returns (chosen L G) G (Compact.ready_small _ _ small)
  have h := (compare_probe L G).same.trans (congrArg Prod.fst ok)
  exact ⟨(y.1,(probe L (GMP.encode G)).2),Prod.ext h rfl⟩

theorem complete {a : Array ℕ} (valid : Endpoints.Valid n m a)
    (admit : 4^((Endpoints.graph valid).retained.card-L) ≤ n+m+1) :
    ∃! z : Log Shortcut.Answer, Certified L (Endpoints.graph valid) (n,a) z := by
  obtain ⟨z,yes⟩ := returns L (Endpoints.graph valid) (decide_eq_true admit)
  have status := certificate L (Endpoints.graph valid) yes
  rw [Endpoints.roundtrip valid] at status
  refine ⟨z,status,?_⟩
  intro y hy
  have eq : ((.inl y.1 : Compact.Result),y.2) = (.inl z.1,z.2) := hy.1.symm.trans status.1
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

end GMP.Adaptive
