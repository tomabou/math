import FastLDMI.Window.Cache.Preview

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Warm
variable (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
include u₀

theorem summary (a : Archive E D (C.plan z E) g w) (b : Compass C z E D g keep) (h : V) :
    let x := y.summary C p w g keep h
    (D.hub h = h → s.mode h ≠ .full → Interval D s g h x.value) ∧
    (D.hub h = h → s.mode h = .off → x.value.cut = s.last) ∧
    x.cost ≤ unit κ * overhead C z D s q (headCut C y keep w) h := by
  have m := minimum κ
  simp only [Notebook.summary,u₀.book.now.hub,u₀.operating.program.mode,u₀.operating.program.last,
    steps,List.length_nil,List.length_cons]
  by_cases e : D.hub h = h ∧ s.mode h ≠ .full
  · rw [if_pos e]
    obtain ⟨v,t⟩ := u₀.fetch_ok a b e.1 e.2
    by_cases x : s.mode h = .off
    · rw [if_pos x]
      obtain ⟨r,k⟩ := u₀.toFront.query v b.inj
      rw [u₀.horizon_eq e.1 x] at k
      refine ⟨fun _ _ => quiet_interval u₀.clean.valid e.1 x r,fun _ _ => rfl,?_⟩
      simp only [overhead,mul_add,mul_one] at t k ⊢
      omega
    rw [if_neg x]
    refine ⟨fun _ _ => v,fun _ y => (x y).elim,?_⟩
    simp only [overhead,mul_add,mul_one] at t ⊢
    omega
  rw [if_neg e]
  refine ⟨fun x n => (e ⟨x,n⟩).elim,fun x n => (e ⟨x,by rw [n];simp⟩).elim,?_⟩
  simp only [overhead,mul_add]
  omega

end Warm

end
end FastLDMI.Gliding
