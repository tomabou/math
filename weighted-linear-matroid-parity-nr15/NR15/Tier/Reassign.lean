import NR15.Tier.MergeBound
import NR15.Tier.Clear

/-!
At a first-cost edge exactly two parts contribute. Their two incident
terms each have the prescribed leading row and column, so we can give
one to each endpoint without changing the represented bilinear form.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset Factorization
variable {C E I F : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] [Field F] [Nonempty C] [Nonempty E]
  (m : Merge C E I)

theorem orient :
    ∃ p : E → Bool → C, ∀ e, p e false ≠ p e true ∧
      incident m.part e = {p e false,p e true} := by
  choose f g n eq using fun e => card_eq_two.mp (m.cycle.cols e)
  exact ⟨fun e b => if b then g e else f e,fun e => ⟨n e,eq e⟩⟩

def atEdge (c : C) (e : E) := m.edge e (m.owner c e)

theorem assign {M : Type} [Nonempty M] (u : C → Finset I → M)
    (p : E → Bool → C) :
    ∃ v : Finset I → M, (∀ c, ∀ x ∈ m.retained c, v x = u c x) ∧
      ∀ e b, v (m.edge e b) = u (p e b) (m.atEdge (p e b) e) := by
  classical
  have ex (x : Finset I) : ∃ a : M,
      (∀ c, x ∈ m.retained c → a = u c x) ∧
      ∀ e b, x = m.edge e b → a = u (p e b) (m.atEdge (p e b) e) := by
    by_cases h : x ∈ m.edgeSet
    · obtain ⟨e,b,rfl⟩ := m.mem_edgeSet.mp h
      refine ⟨u (p e b) (m.atEdge (p e b) e),?_,?_⟩
      · exact fun c t => False.elim ((mem_sdiff.mp t).2 h)
      · intro f d q
        have r : (e,b) = (f,d) := m.injective_edge q
        cases r
        rfl
    have z : ∀ e b, x ≠ m.edge e b := fun e b t => h (m.mem_edgeSet.mpr ⟨e,b,t⟩)
    by_cases a : ∃ c, x ∈ m.retained c
    · obtain ⟨c,hc⟩ := a
      refine ⟨u c x,?_,fun e b q => False.elim (z e b q)⟩
      intro d hd
      have eq : c = d := by
        by_contra n
        exact disjoint_left.mp (m.separate n) hc hd
      rw [eq]
    · obtain ⟨y⟩ := ‹Nonempty M›
      exact ⟨y,fun c h => False.elim (a ⟨c,h⟩),fun e b q => False.elim (z e b q)⟩
  choose v s t using ex
  exact ⟨v,fun c x hx => s x c hx,fun e b => t _ e b rfl⟩

omit [Nonempty C] [Nonempty E] in
theorem switch_sum {M : Type} [AddCommMonoid M] (f : C → E → M)
    {p : E → Bool → C}
    (hp : ∀ e, p e false ≠ p e true ∧ incident m.part e = {p e false,p e true}) :
    ∑ c, ∑ e ∈ m.part c, f c e = ∑ e, (f (p e false) e + f (p e true) e) := by
  calc
    _ = ∑ e, ∑ c ∈ incident m.part e, f c e := by
      simp only [incident, sum_filter]
      rw [sum_comm (s := (univ : Finset E))]
      apply sum_congr rfl
      intro c _
      rw [← sum_filter]
      simp
    _ = _ := sum_congr rfl (fun e _ => by rw [(hp e).2, sum_pair (hp e).1])

theorem assigned_sum {M : Type} [AddCommMonoid M] (u : C → Finset I → M)
    {p : E → Bool → C}
    (hp : ∀ e, p e false ≠ p e true ∧ incident m.part e = {p e false,p e true})
    (v : Finset I → M) (s : ∀ c, ∀ x ∈ m.retained c, v x = u c x)
    (t : ∀ e b, v (m.edge e b) = u (p e b) (m.atEdge (p e b) e)) :
    ∑ x ∈ m.combined, v x = ∑ c, ∑ x ∈ m.labels c, u c x := by
  rw [m.target_sum v]
  simp_rw [m.source_sum]
  conv_rhs => rw [sum_add_distrib]
  congr 1
  · exact sum_congr rfl (fun c _ => sum_congr rfl (s c))
  · simp_rw [t]
    exact (m.switch_sum (fun c e => u c (m.atEdge c e)) hp).symm

variable {key : Finset I → ℤ}

theorem reassign (u : C → Finset I → Atom (Finset I) F)
    (own : ∀ c, Owns key m.col (m.labels c) (u c))
    (leading : ∀ c, ∀ e ∈ m.part c,
      Lead key (u c (m.atEdge c e)).r (m.edge e false) ∧
      Lead key (u c (m.atEdge c e)).c (m.edge e true)) :
    ∃ v, Owns key m.col m.combined v ∧
      ∀ i j, Value m.combined v i j = ∑ c, Value (m.labels c) (u c) i j := by
  obtain ⟨p,hp⟩ := m.orient
  have hit (e : E) (b : Bool) : e ∈ m.part (p e b) := by
    have a : p e b ∈ incident m.part e := by rw [(hp e).2]; cases b <;> simp
    exact (mem_filter.mp a).2
  let : Nonempty (Atom (Finset I) F) := ⟨⟨0,0⟩⟩
  obtain ⟨v,s,t⟩ := m.assign u p
  refine ⟨v,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨c,_,hc⟩ := mem_biUnion.mp a
      rw [s c _ hc]
      exact own _ _ (mem_sdiff.mp hc).1
    · obtain ⟨e,b,rfl⟩ := m.mem_edgeSet.mp a
      rw [t,Atom.Own,m.side]
      have k := leading _ e (hit e b)
      cases b
      · exact k.1
      · exact k.2
  · intro i j
    exact m.assigned_sum (fun c x => (u c x).atPair i j) hp (fun x => (v x).atPair i j)
      (fun c x h => by rw [s c x h]) (fun e b => by rw [t e b])

end NR15.Tier.Incidence.Merge
