import FastLDMI.Wave.Access

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
namespace Turn
variable (e : Turn C A p k s x b y J ψ P v)
include e


theorem lift (a : Allowed v.free τ) :
    ∃ ρ c, Allowed s.free ρ ∧ Good y c ∧ QuietList (next k ρ c) v.keep ∧
      ∀ i ∈ cells A (result k J ψ v), ρ i = τ i := by
  obtain ⟨r,h,j,q⟩ := e.cull.lift _ a
  refine ⟨Function.update r k 0,r k,?_,enabled e.start.hidden h,?_,?_⟩
  · intro i m
    by_cases d : i = k
    · subst i;simp
    rw [Function.update_of_ne d]
    exact h i (fun n => (mem_step.mp n).elim m (fun a => d a.1))
  · simpa [next] using j
  intro i m
  rw [Function.update_of_ne (show i ≠ k from fun a => e.valid.gap (a ▸ m))]
  exact q _ (e.end_eq.symm ▸ m)

theorem needed {a t : List (Label I K)} {u : Label I K} (h : v.keep = a ++ u :: t) :
    ∃ ρ c, Allowed s.free ρ ∧ Good y c ∧ QuietList (next k ρ c) a ∧
      u.2.f.val (next k ρ c) ≠ 0 := by
  obtain ⟨r,m,z,y⟩ := e.cull.use _ _ _ h
  refine ⟨Function.update r k 0,r k,?_,enabled e.start.hidden m,?_⟩
  · intro i n
    by_cases d : i = k
    · subst i;simp
    rw [Function.update_of_ne d]
    exact m i (fun h => (mem_step.mp h).elim n (fun a => d a.1))
  simpa [next] using And.intro z y

theorem constrain (u : Fits A s ρ) (g : Good y c) (h : QuietList (next k ρ c) v.keep) :
    c = (if b then v.ratio k else 0) * ρ (ψ p) := by
  have j := joined e.zero.1 (sub_step e.dock.hub) (mem_insert_self ..) e.probe
  by_cases d : b = true
  · have a : k ∈ step k A b := by simp [d,step]
    have n := e.cull.ratio _ (allowed limit_allowed g) (e.stored u g h) k
      (mem_roots.mpr ⟨a,plug_self⟩)
    rw [j.1 a,e.valid.fresh (ψ p) (e.valid.root e.dock.hub),
      ←u.eq (ψ p) (e.subset (e.valid.root e.dock.hub))] at n
    simpa [next,d] using n
  have m : k ∉ step k A b := by simp [step,d,e.dock.gap]
  have q := (j.2 m).2 _ ((e.quiet u g).mp h)
  simpa [next,d] using q

theorem visible (d : y = true) : v.keep ≠ [] := by
  intro m
  have h := e.constrain (ρ := 0) (c := 1) (fun _ _ _ => rfl)
    (by simp [Good,d]) (by simp [m,QuietList])
  simp at h


end Turn
end
end FastLDMI.Wave
