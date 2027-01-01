import FastLDMI.Arms.Restore.Append

/-! # Surveying a projective representative of the new source -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} {M : I → Site V K} {A : Finset I}

def SameLine (s : Finset V) (f g : V → K) :=
  ∃ c : K, c ≠ 0 ∧ ∀ i ∈ s, f i = c * g i

omit [Fintype V] [DecidableEq V] in
theorem SameLine.symm (m : SameLine s f g) : SameLine s g f := by
  obtain ⟨c,k,e⟩ := m
  exact ⟨c⁻¹,inv_ne_zero k,fun i u => by rw [e _ u,inv_mul_cancel_left₀ k]⟩

omit [DecidableEq V] in
theorem SameLine.zero (m : SameLine s f g) (a : Supp s x) :
    f ⬝ᵥ x = 0 ↔ g ⬝ᵥ x = 0 := by
  obtain ⟨c,k,e⟩ := m
  rw [dotProduct_comm,support_dot a (w := c • g) e,dotProduct_comm,smul_dotProduct,
    smul_eq_mul,mul_eq_zero,or_iff_right k]

theorem SameLine.pass (m : SameLine s f g) (c : Clean h B s) (w : hit h B s f r) :
    hit h B s g r := by
  obtain ⟨t,n,v,y⟩ := w
  refine ⟨t,n,v,?_⟩
  rw [(c.broken n v (nonempty_of_test y)).test]
  exact fun z q b => tested y z q ((m.zero (q.1.mono n)).mpr b)

theorem survey_line (m : SameLine s f g) (w : Survey h B s f M A) :
    Survey h B s g M A := by
  refine ⟨w.toNetwork,?_,?_,w.vanish,?_⟩
  · intro i k
    apply (w.active _ k).off_of
    intro x z
    exact (m.zero (z.1.mono (w.sub _ k))).mp ((w.source _ k).silent z)
  · intro i k v
    obtain ⟨c,n,e⟩ := m.symm
    rw [e i k,w.off _ k v,mul_zero]
  intro r
  rw [← w.exact]
  exact ⟨m.symm.pass w.clean,m.pass w.clean⟩

theorem Used.sameLine (p : Used h B X s) (a : Clean h B X.zone)
    (m : flat B s X.normal x) (v : x ≠ 0)
    (r : ∀ i ∈ t, f i = (B *ᵥ x) i) :
    SameLine t f (wire B X s) := by
  obtain ⟨c,rfl⟩ := p.line a m
  exact ⟨c,fun z => v (by rw [z,zero_smul]),fun i k => by
    rw [r _ k,mulVec_smul,Pi.smul_apply,smul_eq_mul,wire]⟩

end FastLDMI.Arms.Restore
