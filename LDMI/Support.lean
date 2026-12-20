import LDMI.Hole

/-! Support lemmas. Only vanishing of the determinant is needed, so a
kernel-line argument replaces the odd-cycle cancellation proof. -/

open Finset
open scoped symmDiff
namespace LDMI

variable {K V : Type*} [Field K] [DecidableEq V] [Fintype V] {s t : Finset V}
  {A B : Mat V K} {x y : V} {m : V → V}

theorem Reg.edge_minor (h : Reg A s) (a : Alt A) (hx : x ∈ s) :
    ∃ y ∈ s.erase x, Edge A x y ∧ Reg A (s \ {x,y}) := by
  obtain ⟨z,hz,e⟩ := h.hole a hx
  rw [mv_sum _ hz.null.1] at e
  by_contra! no
  apply zero_ne_one (α := K)
  refine Eq.trans (Eq.symm ?_) e
  refine sum_eq_zero fun j hj => ?_
  by_cases h0 : A x j = 0
  · rw [h0, zero_mul]
  · have no_here := no j hj h0
    rw [show s \ {x,j} = (s.erase x).erase j by ext; grind, hz.reg_erase a hj] at no_here
    rw [not_not.mp no_here, mul_zero]

theorem Reg.matching (h : Reg A s) (a : Alt A) : ∃ m, Match (Edge A) s m := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨y,hy,he,hr⟩ := h.edge_minor a hx
      have hs : ({x,y} : Finset V) ⊆ s := by grind
      obtain ⟨m,hm⟩ := ih _ (sdiff_ssubset hs (by simp)) hr
      have hp := hm.link (x := x) (y := y) (by simp) (by simp) (a.ne he) he (a.flip he)
      rw [show insert x (insert y (s \ {x,y})) = s by ext; grind] at hp
      exact ⟨_,hp⟩
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact ⟨id, Match.empty ..⟩

theorem Reg.even (h : Reg A s) (a : Alt A) : s.card % 2 = 0 := by
  obtain ⟨_,hm⟩ := h.matching a
  exact hm.toPaired.even

/-- A unique possible first edge followed by a regular minor suffices.
The uniqueness test is over *regular minors*, so a graph witness is enough. -/
theorem reg_of_one_edge (a : Alt A) (hx : x ∈ s) (hy : y ∈ s.erase x)
    (e : Edge A x y) (h : Reg A (s \ {x,y}))
    (uniq : ∀ j ∈ s.erase x, Edge A x j → Reg A (s \ {x,j}) → j = y) : Reg A s := by
  rw [show s \ {x,y} = (s.erase x).erase y by ext; grind] at h
  obtain ⟨z,hz,ey⟩ := h.fill a hy
  have n : mv A z x ≠ 0 := by
    rw [mv_sum _ hz.null.1, sum_eq_single_of_mem y hy, ey, mul_one]
    · exact e
    intro j hj hne
    by_cases h0 : A x j = 0
    · rw [h0,zero_mul]
    · by_cases h1 : z j = 0
      · rw [h1,mul_zero]
      exact False.elim (hne (uniq j hj h0 (by
        rw [show s \ {x,j} = (s.erase x).erase j by ext; grind, hz.reg_erase a hj]
        exact h1)))
  simpa [insert_erase hx] using (hz.reg_insert a x).mpr n

theorem Rigid.reg (h : Rigid (Edge A) s m) (a : Alt A) : Reg A s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨x,hx⟩ := e
      have hy := h.1.mem hx
      have hn := h.1.ne hx
      have sub : ({x,m x} : Finset V) ⊆ s := by grind
      have hr := ih _ (sdiff_ssubset sub (by simp)) (h.remove hx)
      apply reg_of_one_edge a hx (mem_erase.mpr ⟨hn,hy⟩) (h.1.edge hx) hr
      intro j hj he ht
      obtain ⟨n,hn'⟩ := ht.matching a
      have hp := hn'.link (x := x) (y := j) (by simp) (by simp) (a.ne he) he (a.flip he)
      rw [show insert x (insert j (s \ {x,j})) = s by ext; grind] at hp
      simpa using h.2 _ hp x hx
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact reg_empty _

theorem reg_leaf (a : Alt A) (hx : x ∈ s) (hy : y ∈ s) (e : Edge A x y)
    (only : ∀ j ∈ s, Edge A x j → j = y) :
    Reg A s ↔ Reg A (s \ {x,y}) := by
  constructor
  · intro h
    obtain ⟨k,hk,hk',hr⟩ := h.edge_minor a hx
    rwa [only k (mem_erase.mp hk).2 hk'] at hr
  · intro h
    exact reg_of_one_edge a hx (mem_erase.mpr ⟨(a.ne e).symm,hy⟩) e h
      fun j hj e' _ => only j (mem_erase.mp hj).2 e'

theorem Reg.change_row (h : Reg A s) (a : Alt A) (b : Alt B) (hx : x ∈ s)
    (same : ∀ i ∈ s.erase x, ∀ j ∈ s.erase x, A i j = B i j)
    (good : ∀ j ∈ s.erase x, Reg A (s \ {x,j}) → A x j = B x j) :
    Reg B s := by
  obtain ⟨z,hz,e⟩ := h.hole a hx
  have e' : mv B z x = mv A z x := by
    rw [mv_sum _ hz.null.1, mv_sum _ hz.null.1]
    refine sum_congr rfl fun j hj => ?_
    by_cases h0 : z j = 0
    · simp [h0]
    · rw [good j hj (by
        rw [show s \ {x,j} = (s.erase x).erase j by ext; grind, hz.reg_erase a hj]
        exact h0)]
  have hr := ((hz.congr same).reg_insert b x).mpr
    (ne_of_eq_of_ne (e'.trans e) one_ne_zero)
  rwa [insert_erase hx] at hr

/-- Agreeing on all edges used in any perfect matching in the union of
the supports implies equivalent regularity. -/
theorem Reg.of_support (h : Reg A s) (a : Alt A) (b : Alt B)
    (agree : ∀ m, Match (fun i j => Edge A i j ∨ Edge B i j) s m →
      ∀ i ∈ s, A i (m i) = B i (m i)) : Reg B s := by
  let mix (u : Finset V) : Mat V K := fun i j => if i ∈ u ∨ j ∈ u then B i j else A i j
  have alt : ∀ u, Alt (mix u) := by
    intro u
    constructor
    · intro i; simp [mix, a.diag, b.diag]
    · intro i j; unfold mix; simp only [or_comm (a := j ∈ u)]; split
      · exact b.skew i j
      · exact a.skew i j
  suffices hh : ∀ u ⊆ s, Reg (mix u) s from
    (hh s (Subset.refl _)).congr fun i hi j _ => by simp [mix,hi]
  intro u
  induction u using Finset.induction_on with
  | empty => simpa [mix] using fun _ : (∅ : Finset V) ⊆ s => h
  | @insert x u nx ih =>
    intro sub
    have hx : x ∈ s := sub (mem_insert_self ..)
    have hr := ih (by grind)
    apply hr.change_row (alt u) (alt _) hx
    · intro i hi j hj; unfold mix; grind
    · intro j hj ht
      by_cases he : A x j = B x j
      · simp [mix,he]
      have ed : Edge A x j ∨ Edge B x j := by unfold Edge; grind
      obtain ⟨m,hm⟩ := ht.matching (alt u)
      have hp : Match (fun i j => Edge A i j ∨ Edge B i j) (s \ {x,j}) m := by
        apply hm.mono
        intro i _ k _ h'
        unfold Edge mix at *
        grind
      have ed' : Edge A j x ∨ Edge B j x := ed.imp a.flip b.flip
      have hu := hp.link (x := x) (y := j) (by simp) (by simp)
        (mem_erase.mp hj).1.symm ed ed'
      rw [show insert x (insert j (s \ {x,j})) = s by ext; grind] at hu
      exact False.elim (he (by simpa using agree _ hu x hx))

end LDMI
