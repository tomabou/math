import GMP.Time.Search.Targets

/-!
# The new exposed forest

Absorbing all old exposed tokens except the new seed creates exactly
one more exposed token, the wall just recorded. Unrelated blocks
retain their ports.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI

variable {V : Type} [DecidableEq V] [Fintype V] {t w : State V Bit} {f : Family V}
  {p : Token V} {x z b : V} {xs : List V} {i j : ℕ} {v : Wall V}
  (a : Sound f t) (u : Transfer t w b xs)
include a u

omit a [Fintype V] in
theorem old_anchor (self : w.block x = x) : t.block x = x := by
  by_cases e : x = b
  · subst x; exact u.seed
  exact (u.away self e).1

omit a u [Fintype V] in
theorem old_exposed (on : f.active p) (root : (f.add b xs v).parent p = none) :
    f.parent p = none ∧ ¬ f.Hit b xs p := by
  have no : ¬ f.Hit b xs p := fun hit =>
    Option.some_ne_none _ ((parents_hit on hit v).symm.trans root)
  exact ⟨(parents_out on no v).symm.trans root,no⟩

theorem add_ports (eq : v.members = region w b) : Ports (f.add b xs v) w := by
  constructor
  · intro x self
    have prior := old_anchor u self
    have out : ¬ f.Hit b xs (.raw x) := by
      by_cases e : x = b
      · subst x; exact fun h => h.1 rfl
      exact no_hit a u (u.away self e).2 prior (.inl rfl)
    exact (parents_out (p := .raw x) True.intro out v).trans (a.seed _ prior)
  · intro x self none
    have ne : x ≠ b := fun e => by subst x; rw [new_port] at none; contradiction
    obtain ⟨prior,out⟩ := u.away self ne
    rw [old_port ne] at none
    intro z hit
    by_cases e : z = x
    · exact e
    have m : z ∈ region w x := mem_region.mpr ⟨hit,e⟩
    rw [u.preserve prior out] at m
    exact a.idle x prior none _ (mem_region.mp m).1
  · intro x self p e
    by_cases ne : x = b
    · subst x
      rw [new_port] at e
      cases Option.some.inj e
      exact ⟨Nat.lt_succ_self f.size,new_parent ..,by rw [support,new_row,eq]⟩
    obtain ⟨prior,out⟩ := u.away self ne
    rw [old_port ne] at e
    obtain ⟨on,root,h⟩ := a.endpoint x prior _ e
    rw [parents_out on (no_hit a u out prior (.inr e)),old_support on,u.preserve prior out]
    exact ⟨active_in on _ _ _,root,h⟩
  · intro p on root
    rcases active_out on with old|rfl
    · obtain ⟨clear,no⟩ := old_exposed old root
      obtain ⟨x,prior,atX⟩ := a.all _ old clear
      by_cases seed : p = .raw b
      · exact ⟨_,u.at_seed,.inl seed⟩
      have out : x ∉ b::xs := fun h => no ⟨seed,x,h,atX⟩
      have ne : x ≠ b := fun e => out (by simp [e])
      exact ⟨_,u.survives prior out,atX.imp_right (fun e => (old_port ne _ _ _).trans e)⟩
    exact ⟨_,u.at_seed,.inr (new_port ..)⟩

theorem add_external (eq : v.bud = b) (self : w.block x = x)
    (hit : (f.add b xs v).port x = some (.wall i)) : ((f.add b xs v).row i).bud = x := by
  by_cases ne : x = b
  · subst x
    rw [new_port] at hit
    cases Option.some.inj hit
    rw [new_row,eq]
  have prior := old_anchor u self
  rw [old_port ne] at hit
  have hi : i < f.size := (a.endpoint x prior _ hit).1
  rw [old_row hi]
  exact a.external _ prior _ hit

end GMP.Search.Cuts.Family
