import NR15.Tier.WireResponse
import NR15.Tier.Inside
import NR53.PrintCuts

/-! Feed the original external contacts and parity wire into the
compiled board. Root trials can now use the printed file directly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {A B C : Matrix I I F} {root a : I → I} {u : I → I → F}
  {T : Board F I E V} {R : I → V → F}
  {D : Trail V} {s w p : I → ℤ} {M : Matrix I I F → Matrix I I F}

def port (T : Board F I E V) := oldAt ∘ T.port
def lift (R : I → V → F) (i : I) := Skew.cons 0 (Skew.cons 0 (R i))

theorem simple (c : T.Sound D s w root a p M) (q : Alt B)
    (inset : ∀ e i, T.names.extra e true ≠ T.port i)
    (blank : ∀ e f, T.mat (T.names.extra e true) (T.names.extra f true) = 0) :
    Simple (T.finish p B) := by
  refine ⟨((c.fits.alt.add (q.plug T.port)).border 0).border _,?_,?_⟩
  · rintro (_|e) (_|f)
    · rfl
    · rfl
    · exact neg_zero
    change T.mat (T.names.extra e true) (T.names.extra f true) +
      plug T.port B (T.names.extra e true) (T.names.extra f true) = _
    rw [plug_left (inset e),blank,add_zero]
  rw [c.terminal q ∅ (fun _ _ _ => Iff.rfl)]
  exact fun x t _ => funext fun i => t _ (Set.notMem_empty i)

theorem finish (r : Trace T root a C 0 u R)
    (old : ∀ i k, A i k = C i k + u i ⬝ᵥ B *ᵥ u k) (p : I → ℤ) :
    Lifted (T.finish p B) root A u (port T) (lift R) := by
  have b (i : I) :
      (T.finish p B).mat *ᵥ lift R i =
      Skew.cons 0 (Skew.cons 0 ((T.mat + plug T.port B) *ᵥ R i)) := by
    change stopper (T.mat + plug T.port B) 0 0 *ᵥ Skew.cons 0 (Skew.cons 0 (R i)) = _
    rw [stopper_action]
    simp
  refine ⟨?_,r.ports,?_,r.fixed⟩
  · intro i
    refine ⟨?_,?_⟩
    · rintro (_|e)
      · rfl
      exact r.empty _ _
    rintro (_|e)
    · rw [b];rfl
    rw [b]
    change ((T.mat + plug T.port B) *ᵥ R i) (T.names.extra e true) = _
    rw [add_mulVec,Pi.add_apply,r.killed,zero_add]
    apply sum_eq_zero
    exact fun _ _ => mul_eq_zero_of_left (plug_left (r.inward e)) _
  intro i k
  rw [old,r.form,b,lift,dot_cons,dot_cons,add_mulVec,dotProduct_add,
    plug_pairing,r.ports,r.ports]
  simp

section
open NR53.Front
variable {n : ℕ} {h : Fin n → Pile F} {A B : Matrix (Fin n) (Fin n) F}
  {a root : Fin n → Fin n} {u : Fin n → Fin n → F}

theorem full (v : View A root h a B u) (zero : ∀ i k, a i = a k → B i k = 0)
    (i k : Fin n) :
    A i k = Sector.inside a A i k + u i ⬝ᵥ B *ᵥ u k := by
  unfold Sector.inside
  rw [Matrix.of_apply]
  by_cases t : a i = a k
  · rw [ite_eq_left t]
    have e := (v.support i).local_eq (v.support k) (B:=0) (A:=B)
      (fun _ h _ g => zero _ _ ((Eq.trans h t).trans (Eq.symm g)))
    rw [e,zero_mulVec,dotProduct_zero,add_zero]
  rw [ite_eq_right t,zero_add,v.cross i k t]

end
end NR15.Tier.Wire
