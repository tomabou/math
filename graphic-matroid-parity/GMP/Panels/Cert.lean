import GMP.Panels.Front

/-!
# A color certificate requiring no stored support labels

Each pair of numerically nonzero columns of a pending color either agrees
on all lower pending rows or is supported on a common lower color. A
numerically zero column is allowed in either case. A merge is justified
only through columns with actual nonzero entries. This permits an S color
hit by a pivot to change to E without touching its members.
-/

namespace GMP.Panels

open UMP.Root UMP.Profile UMP.Root.UnitStep

variable {R J X K : Type} [Field K]

/-- Columns are indexed first, then rows. -/
abbrev Table (R J : Type) := J → R → Bit

variable {s t : Front R} {u : Front J} {A : Table R J} {i j : J} {D : R}

def Related (s : Front R) (c d : R → Bit) : Prop :=
  s.Agree c d ∨ ∃ D, s.On c D ∧ s.On d D

def Certified (A : Table R J) (s : Front R) (u : Front J) : Prop :=
  ∀ i j, u.keep i = true → u.keep j = true → u.tint i = u.tint j →
    s.Hit (A i) → s.Hit (A j) → Related s (A i) (A j)

section Relation

variable {c d e : R → Bit}

theorem Related.symm (h : Related s c d) : Related s d c := by
  rcases h with h|⟨D,hc,hd⟩
  · exact .inl h.symm
  · exact .inr ⟨D,hd,hc⟩

/-- Transitivity needs a nonzero numerical witness at the shared column. -/
theorem Related.trans (h : Related s c d) (g : Related s d e) (hit : s.Hit d) :
    Related s c e := by
  rcases h with cd|⟨C,hc,hd⟩ <;> rcases g with de|⟨D,kd,ke⟩
  · exact .inl (cd.trans de)
  · exact .inr ⟨D,cd.symm.on kd,ke⟩
  · exact .inr ⟨C,hc,de.on hd⟩
  · obtain ⟨a,ha,ne⟩ := hit
    have eq : C = D := (hd a ha ne).symm.trans (kd a ha ne)
    exact .inr ⟨C,hc,eq.symm ▸ ke⟩

theorem Front.Hit.was (h : t.Hit c) (f : s.Refines t) : s.Hit c := by
  obtain ⟨a,ha,ne⟩ := h
  exact ⟨a,f.kept a ha,ne⟩

theorem Related.lower (h : Related s c d) (f : s.Refines t) : Related t c d := by
  rcases h with h|⟨D,hc,hd⟩
  · exact .inl (h.of_refines f)
  · right
    by_cases occurs : ∃ a, s.tint a = D
    · obtain ⟨a,ha⟩ := occurs
      exact ⟨t.tint a,fun b hb ne => f.same b a ((hc b (f.kept b hb) ne).trans ha.symm),
        fun b hb ne => f.same b a ((hd b (f.kept b hb) ne).trans ha.symm)⟩
    · exact ⟨D,fun b hb ne => (occurs ⟨b,hc b (f.kept b hb) ne⟩).elim,
        fun b hb ne => (occurs ⟨b,hd b (f.kept b hb) ne⟩).elim⟩

end Relation

theorem Certified.fresh (A : Table R J) (s : Front R) :
    Certified A s (.initial (fun _ => true)) := by
  intro i j _ _ eq _ _
  change i = j at eq
  subst j
  exact .inl (.refl _ _)

theorem Certified.lower (h : Certified A s u) (f : s.Refines t) : Certified A t u :=
  fun i j hi hj eq ci cj => (h i j hi hj eq (ci.was f) (cj.was f)).lower f

theorem Certified.restrict {u' : Front J} (h : Certified A s u)
    (hk : ∀ i, u'.keep i = true → u.keep i = true)
    (hc : u'.tint = u.tint) : Certified A s u' :=
  fun i j hi hj eq => h i j (hk i hi) (hk j hj) (by rwa [hc] at eq)

theorem Certified.delete [DecidableEq J] (h : Certified A s u) (i : J) :
    Certified A s (u.erase i) :=
  h.restrict (u.refines_erase i).kept rfl


section Merge

variable [DecidableEq J]

theorem Certified.unite (h : Certified A s u) (hi : u.keep i = true)
    (hj : u.keep j = true) (ni : s.Hit (A i)) (nj : s.Hit (A j))
    (rel : Related s (A i) (A j)) : Certified A s (u.join i j) := by
  intro a b ha hb eq na nb
  rcases Front.join_tint eq with e | ⟨left,right⟩
  · exact h _ _ ha hb e na nb
  rcases left with ai|aj <;> rcases right with bi|bj
  · exact h _ _ ha hb (ai.trans bi.symm) na nb
  · exact ((h _ _ ha hi ai na ni).trans rel ni).trans (h _ _ hj hb bj.symm nj nb) nj
  · exact ((h _ _ ha hj aj na nj).trans rel.symm nj).trans (h _ _ hi hb bi.symm ni nb) ni
  · exact h _ _ ha hb (aj.trans bj.symm) na nb

theorem Certified.join_support (h : Certified A s u)
    (hi : u.keep i = true) (hj : u.keep j = true)
    (ni : s.Hit (A i)) (nj : s.Hit (A j))
    (ha : s.On (A i) D) (hb : s.On (A j) D) :
    Certified A s (u.join i j) :=
  h.unite hi hj ni nj (.inr ⟨D,ha,hb⟩)

theorem Certified.join_equal (h : Certified A s u)
    (hi : u.keep i = true) (hj : u.keep j = true)
    (ni : s.Hit (A i)) (nj : s.Hit (A j)) (agree : s.Agree (A i) (A j)) :
    Certified A s (u.join i j) :=
  h.unite hi hj ni nj (.inl agree)

end Merge

section Meaning

variable [Fintype R] {v : R → X → K}

/-- The field at the previous depth can already contain the earlier variables. -/
noncomputable def next (σ : Bit →+* K) (v : R → X → K) (A : Table R J) (i : J) :=
  pass v (σ ∘ A i)

theorem pass_vanish (σ : Bit →+* K) (h : s.Valid v)
    {c : R → Bit} (hz : s.Empty c) : pass v (σ ∘ c) = 0 := by
  rw [pass_zero]
  intro a ha
  simp [hz a (h.live a ha)]

theorem next_pair (σ : Bit →+* K) (v : R → X → K) (A : Table R J) (i j : J) :
    Independent (next σ v A i) (next σ v A j) ↔
      ∃ e f, Cross (A i) (A j) e f ∧ Independent (v e) (v f) := by
  simp only [next,pass_pair,Cross,Function.comp_apply,← map_mul,ne_eq,σ.injective.eq_iff]

/-- Soundness remains true when a certified color contains hidden zeros. -/
theorem Certified.parallel (h : Certified A s u) (σ : Bit →+* K) (lo : s.Valid v)
    (hi : u.keep i = true) (hj : u.keep j = true) (eq : u.tint i = u.tint j) :
    Parallel (next σ v A i) (next σ v A j) := by
  by_contra bad
  obtain ⟨a,b,cross,ind⟩ := (next_pair σ v A i j).mp ((independent_iff _ _).mpr bad)
  obtain ⟨ha,hb,diff⟩ := lo.request ind
  have ni : s.Hit (A i) := by
    by_contra no
    have za : A i a = 0 := Classical.byContradiction (fun ne => no ⟨a,ha,ne⟩)
    have zb : A i b = 0 := Classical.byContradiction (fun ne => no ⟨b,hb,ne⟩)
    exact cross (by rw [za,zb,zero_mul,zero_mul])
  have nj : s.Hit (A j) := by
    by_contra no
    have za : A j a = 0 := Classical.byContradiction (fun ne => no ⟨a,ha,ne⟩)
    have zb : A j b = 0 := Classical.byContradiction (fun ne => no ⟨b,hb,ne⟩)
    exact cross (by rw [za,zb,mul_zero,mul_zero])
  rcases h i j hi hj eq ni nj with same | ⟨D,mono,other⟩
  · apply cross
    rw [same a ha,same b hb,mul_comm]
  · have atD (x : R) (hx : s.keep x = true) (nz : Incident (A i) (A j) x) :
        s.tint x = D := nz.elim (mono x hx) (other x hx)
    exact diff ((atD a ha cross.left).trans (atD b hb cross.flip.left).symm)

structure Good (σ : Bit →+* K) (v : R → X → K) (A : Table R J)
    (s : Front R) (u : Front J) : Prop where
  lower : s.Valid v
  live : ∀ i, next σ v A i ≠ 0 → u.keep i = true
  cert : Certified A s u

variable {σ : Bit →+* K}

theorem Good.upper (h : Good σ v A s u) : u.Valid (next σ v A) :=
  ⟨h.live,fun _ _ => h.cert.parallel σ h.lower⟩

theorem Good.fresh (σ : Bit →+* K) (A : Table R J) (h : s.Valid v) :
    Good σ v A s (.initial (fun _ => true)) :=
  ⟨h, fun _ _ => rfl, Certified.fresh _ _⟩

theorem Good.lower_change (h : Good σ v A s u) (refine : s.Refines t) (valid : t.Valid v) :
    Good σ v A t u := ⟨valid,h.live,h.cert.lower refine⟩

theorem Good.delete [DecidableEq J] (h : Good σ v A s u) (hz : s.Empty (A i)) :
    Good σ v A s (u.erase i) := by
  refine ⟨h.lower,?_,h.cert.delete i⟩
  intro a ha
  have ne : a ≠ i := fun he => ha (he.symm ▸ pass_vanish σ h.lower hz)
  simp [Front.erase,ne,h.live a ha]

end Meaning

end GMP.Panels
