import NR15.Tier.Paths

/-!
Along an incidence cycle, omitting the heaviest child leaves a path.
Every other child can connect the mirror copies of the endpoints it
owns by one edge, at cost at most the size of its own block.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] (m : Merge C E I) (z : C)
  (f : Finset I → Bool)

def chosen (e : E) (a : Bool) := m.geometry.side z e ^^ a

theorem selected (e : E) (a : Bool) :
    m.chosen z e (m.geometry.pat e a (m.geometry.anchor z)) = a := by
  rw [chosen,m.geometry.anchor_val]
  cases m.geometry.side z e <;> cases a <;> rfl

def Seen (c : C) (a : Bool) (e : E) := m.edge e (m.owner c e ^^ a)

variable [Nonempty E] [Nonempty C]
theorem component
    (old : ∀ c, ∀ x ∈ m.labels c, ∀ y ∈ m.labels c, f x = f y)
    (mirror : ∀ c, c ≠ z → ∀ e ∈ m.part c, ∀ g ∈ m.part c,
      f (m.Seen c true e) = f (m.Seen c true g))
    (a : Bool) (e g : E) : f (m.edge e (m.chosen z e a)) = f (m.edge g (m.chosen z g a)) := by
  apply m.geometry.separation.connected m.cycle z
    (fun u => f (m.edge u (m.chosen z u a))) _ e g
  intro c n u hu v hv
  have eq := m.geometry.agree c u hu v hv (m.geometry.anchor z)
    (Set.disjoint_left.mp (m.geometry.sep z c (Ne.symm n)) (m.geometry.inside z))
  rw [m.geometry.anchor_val,m.geometry.anchor_val] at eq
  change m.chosen z u (m.owner c u) = m.chosen z v (m.owner c v) at eq
  have d := old c _ (m.inside c u hu) _ (m.inside c v hv)
  have r := mirror c n u hu v hv
  unfold Seen at r
  unfold chosen at *
  cases h : m.geometry.side z u <;> cases j : m.geometry.side z v <;>
    cases k : m.owner c u <;> cases l : m.owner c v <;> cases a <;>
    simp only [h,j,k,l,Bool.true_xor,Bool.false_xor,Bool.not_false,Bool.not_true] at * <;>
    first | exact d | exact r | contradiction

theorem connect_all
    (old : ∀ c, ∀ x ∈ m.labels c, ∀ y ∈ m.labels c, f x = f y)
    (mirror : ∀ c, c ≠ z → ∀ e ∈ m.part c, ∀ g ∈ m.part c,
      f (m.Seen c true e) = f (m.Seen c true g)) :
    ∀ x ∈ m.combined, ∀ y ∈ m.combined, f x = f y := by
  have reach (e : E) (a : Bool) : ∃ w ∈ m.labels z, f (m.edge e a) = f w := by
    let t := m.geometry.pat e a (m.geometry.anchor z)
    obtain ⟨g,hg,r⟩ := m.geometry.get_anchor z t
    have l := m.component z f old mirror t e g
    have p : m.chosen z g t = m.owner z g := by
      rw [← r]
      exact m.selected z g _
    rw [p,m.selected] at l
    exact ⟨_,m.inside _ _ hg,l⟩
  have enters (x : Finset I) (hx : x ∈ m.combined) : ∃ w ∈ m.labels z, f x = f w := by
    rcases m.mem_combined.mp hx with ⟨c,q⟩|⟨e,a,rfl⟩
    · obtain ⟨g,hg,_⟩ := m.geometry.get_anchor c true
      obtain ⟨w,hw,k⟩ := reach g (m.owner c g)
      exact ⟨w,hw,(old c _ q _ (m.inside _ _ hg)).trans k⟩
    · exact reach _ _
  intro x hx y hy
  obtain ⟨v,hv,l⟩ := enters x hx
  obtain ⟨w,hw,r⟩ := enters y hy
  exact l.trans ((old z _ hv _ hw).trans r.symm)

theorem mirrors (c : C) (K : Finset I) :
    ∃ e : Finset I × Finset I, distance K e.1 e.2 ≤ (m.block c ∩ K).card ∧
      ∀ f : Finset I → Bool, f e.1 = f e.2 → ∀ a ∈ m.part c, ∀ b ∈ m.part c,
        f (m.Seen c true a) = f (m.Seen c true b) := by
  obtain ⟨a,b,n,e⟩ := card_eq_two.mp (m.cycle.rows c)
  refine ⟨(m.Seen c true a,m.Seen c true b),?_,?_⟩
  · apply distance_le
    intro i hi
    have h := m.geometry.switch_bit a b (m.owner c a) (m.owner c b) i
      (m.geometry.agree c a (by simp [e]) b (by simp [e]) i hi)
    change bits (m.edge a (!(m.owner c a))) i = bits (m.edge b (!(m.owner c b))) i at h
    simp [Seen]
    simpa [bits] using h
  · intro f t u hu v hv
    simp [e] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | rfl | exact t | exact t.symm

end NR15.Tier.Incidence.Merge
