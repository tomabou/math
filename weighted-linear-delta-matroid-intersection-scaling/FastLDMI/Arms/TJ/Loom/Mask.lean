import FastLDMI.Arms.TJ.Loom.Uniform

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

/-- A deleted coordinate newly appearing at the outer level kills one
exposed label, unless it is the cap itself. -/
def kill (s D : Finset V) (m : V → V) (t : Finset V) (o : Extended.Reply V K)
    (a : ℕ) (i : V) : Prop :=
  i ∈ erased D m s ∧ m i ∉ t ∧ i ≠ o.pivot ∧ o.label i = some a

instance (s D : Finset V) (m : V → V) (t : Finset V) (o : Extended.Reply V K)
    (a : ℕ) (i : V) : Decidable (kill s D m t o a i) := by
  unfold kill;infer_instance

def live (d : Axis V) (s D : Finset V) (m : V → V) (t : Finset V)
    (o : Extended.Reply V K) (a : ℕ) : Measured Bool :=
  let l := Coordinates.order d t
  ⟨!(o.omitColumn a || l.any (fun i => decide (kill s D m t o a i))),
    steps [
      .read,.read,.jump,.read,.read,.write,.write,.write,.write,.read] + l.length*steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.jump,
      .write,.write]⟩

theorem live_eq : (live d s D m t o k).result = false ↔
    o.omitColumn k = true ∨ ∃ i ∈ t, kill s D m t o k i := by
  cases h : o.omitColumn k <;> simp [live,h,Coordinates.mem_order]

theorem live_time : (live d s D m t o k).time ≤ 30*(t.card+1) := by
  simp only [live,Coordinates.length_order,steps,List.length_cons,List.length_nil]
  omega

theorem erased_mono (h : t ⊆ s) : erased D m t ⊆ erased D m s := by
  intro i k
  obtain ⟨a,b,c⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨h a,b,h c⟩

theorem Part.dead (z : Part h B s D m c W G o) (a : W.zone ⊆ s)
    (w : blank (erased D m s) r) {p : Fin b}
    (e : (live d s D m W.zone o p.val).result = false) :
    r ⬝ᵥ G.arm p = 0 := by
  rcases live_eq.mp e with u|⟨i,t,i',m',f,g⟩
  · exact vanish w ((z.hidden.vanish _ u).mono (erased_mono a))
  have y : W.normal i = 0 := by
    by_contra q
    exact f (z.pivot.trans (z.forced _ t (mem_filter.mp i').2.1 q)).symm
  obtain ⟨j,l,b,k⟩ := z.isolated i ⟨t,(mem_filter.mp i').2.1,m',y⟩
  have d : j = p := Fin.ext (Option.some.inj (l.symm.trans g))
  rw [← d,b,Star.dot_unit]
  exact w _ i'

end Loom

end
end FastLDMI.Arms.TJ
