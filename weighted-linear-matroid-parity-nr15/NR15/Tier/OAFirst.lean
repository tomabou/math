import NR15.Tier.OADecisive
/-! A saturated section has one fixed exit. Attach the
highest successful continuation uniformly to every local label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

def close (Y : Finset I) (v : Note I F) : Note I F := (v.1,v.2 ∪ Y)
def complete (A : Sequence I F) : Option (Finset I) → Sequence I F
  | none => []
  | some Y => A.map (close Y)

theorem lost_close (a : Lost g (A.map (close Y))) : Lost g A :=
  fun v m => a (close Y v) (List.mem_map.mpr ⟨v,m,rfl⟩)

theorem earliest_close (u : Earliest g (A.map (close Y)) v) :
    ∃ z, Earliest g A z ∧ v = close Y z := by
  obtain ⟨M,D,e,q,t⟩ := u
  obtain ⟨L,B,s,a,b⟩ := List.map_eq_append_iff.mp e
  cases B with
  | nil => simp at b
  | cons z B =>
    simp only [List.map_cons,List.cons.injEq] at b
    subst M
    rw [← b.1] at t
    exact ⟨z,⟨L,B,s,lost_close q,t⟩,b.1.symm⟩

variable (p : Cut K h S T ι) (l : Later K (slice S c) T)
  (e : End S c (axis F i)) (a : ∀ x ∈ slice S c, f ⬝ᵥ x = 0)
include p l e a

theorem first_best (b : Best K h S c ρ ι g X) (u : Probe K h T f ρ ι i (some Y)) :
    Best K h (S ∪ T) f ρ ι g (X ∪ Y) := by
  rw [Probe] at u
  have m := b.1.hit.1
  refine ⟨(p.first l e a m u.1.next).mpr ⟨b.1,u.1⟩,?_⟩
  intro Z r w
  obtain ⟨D,E,d,y,rfl⟩ := (p.decompose w).resolve_left (p.changed m u.1.next r)
  have t := (p.first l e a d y).mp w
  have h := p.earlier m.1 u.1.sub d.1 y.sub r
  have q := b.2 _ h.1 t.1
  rw [q,u.2 E (h.2 q) t.2]

theorem first {d : Option (Finset I)} (b : Highest h ρ ι (Realizes K h S c) A)
    (u : Probe K h T f ρ ι i d) : Front K h S T f ρ ι (complete A d) := by
  constructor
  · intro g v Q w
    rcases p.decompose w with z|⟨X,Y,m,n,rfl⟩
    · exact z
    have t := (p.first l e a m n).mp w
    cases d with
    | none => exact False.elim (u Y t.2)
    | some Y => exact False.elim (b.ordered.skip _ (lost_close v) _ t.1)
  intro g v s
  cases d with
  | none => simp [Earliest,complete] at s
  | some Y =>
    obtain ⟨j,t,rfl⟩ := earliest_close s
    exact first_best p l e a (earliest b t) u

end NR15.Tier.OA
