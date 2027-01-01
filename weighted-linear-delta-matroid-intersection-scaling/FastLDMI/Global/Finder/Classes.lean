import FastLDMI.Global.Finder.Label

/-! # Order and padding of ambient labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


theorem flag_zero (u : s.Label i) : (s.flags i).level u = 0 ↔ u.val = h i :=
  (s.valid i).zero u.val u.property

theorem nonempty (s : Shelf h K) :
    ∀ i v, (s.flags i).support v = ∅ → (s.flags i).level v = 0 :=
  fun i => (s.valid i).nonempty

theorem rise (up : s.flags.ge p q) : s.slots.Beyond (s.selected p) (s.selected q) := by
  intro x u
  let i := g x
  obtain ⟨y,z⟩ := (select_iff (p := p) (x := x) (i := i) rfl).mp u
  refine ⟨idx (q i),?_,(Port.hub_eq h).mpr (group _),?_⟩
  · apply (included _).mpr
    rcases up i with e|e
    · rw [← e]; exact z
    exact fun t => e.not_ge (((flag_zero _).mpr t).trans_le (Nat.zero_le _))
  rcases up i with e|e
  · exact .inl ((congrArg idx e).symm.trans y)
  right
  change (s.item i).height (p i).val < (s.item i).height (q i).val at e
  exact lt_of_eq_of_lt (y ▸ (s.height (p i).val)) (e.trans_eq (s.height (q i).val).symm)

def key (s : Shelf h K) (i : G) (u : s.Label i) : Option V :=
  if u.val = h i then none else some (idx u)

theorem key_zero (s : Shelf h K) (i : G) : s.key i (s.valid i).blank = none := if_pos rfl

theorem key_inj (s : Shelf h K) (i : G) : Function.Injective (s.key i) := by
  intro v w b
  unfold key at b
  by_cases a : v.val = h i <;> by_cases d : w.val = h i
  · exact Subtype.ext (a.trans d.symm)
  · simp [a,d] at b
  · simp [a,d] at b
  exact index_inj (Option.some.inj (by simpa [a,d] using b))

theorem key_some {u : s.Label i} (b : s.key i u = some x) :
    idx u = x ∧ u.val ≠ h i := by
  unfold key at b
  split at b
  · contradiction
  exact ⟨Option.some.inj b,by assumption⟩

def level (s : Shelf h K) (x : V) :=
  if x ∈ s.slots.usable then s.slots.height x - 1 else 0

def ranking (s : Shelf h K) : Ranking G V s.Label where
  group := g
  level := s.level
  key := s.key
  blank := fun i => (s.valid i).blank
  zero := s.key_zero
  distinct := s.key_inj
  local_key := fun i u _ b => by rw [← (key_some b).1]; exact group u
  filled := by
    intro x v p
    rw [level] at p
    split at p
    · obtain ⟨y,z,q,k⟩ := s.valid_slots.packed x (by assumption) (v+1) (by omega)
      exact ⟨y,(Port.hub_eq h).mp q,by rw [level,if_pos z,k];omega⟩
    omega

theorem levels (s : Shelf h K) (i : G) (v : s.Label i) :
    (s.flags i).level v = s.ranking.height i v := by
  by_cases w : v.val = h i
  · rw [(flag_zero v).mpr w,Ranking.height]
    change 0 = match s.key _ _ with | none => 0 | some x => s.level x + 1
    rw [key,if_pos w]
  have z : s.key i v = some (idx v) := if_neg w
  have hi := (flag_zero v).not.mpr w
  rw [Ranking.height]
  change _ = match s.key i v with | none => 0 | some x => s.level x + 1
  rw [z]
  change (s.flags i).level v = s.level (idx v)+1
  rw [level,idx,if_pos ((s.usable v.val).mpr v.property),s.height]
  exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)).symm

theorem ends :
    s.ranking.ends p x ↔ x ∈ s.selected p := by
  rw [select_iff (i := g x) rfl]
  exact ⟨key_some,fun ⟨a,n⟩ => by
    change s.key (g x) (p (g x)) = _
    rw [key,if_neg n,a]⟩

end Shelf

end
end FastLDMI.Global.Finder
