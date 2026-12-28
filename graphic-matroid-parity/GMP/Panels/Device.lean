import GMP.Panels.Engine
import GMP.Panels.Transport

/-!
# Changing numerical tables and carrying a registry across successful queries

A device stores the tables separately from the comparison state. Every
commit executes the two-column elimination and the delayed color update
at each level. The associated semantic objects are used only in proofs.
-/

namespace GMP.Panels

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R J X M T N K : Type} [Field K]

/-- N holds the numerical tables and the active source mask.
M holds all pending masks and their color maps. -/
structure Device (R M T N : Type) where
  read : N → Engine R M T
  commit : N → M → R → R → T → N × M
  capacity : ℕ
  depth : ℕ

namespace Device

def fund (d : Device R M T N) (x : N × M) : ℕ := (d.read x.1).bank x.2

def admissible (d : Device R M T N) (x : N × M) : Front R := (d.read x.1).front x.2

def initial (d : Device R M T N) (n : N) := (n,(d.read n).start)

end Device

structure Transition (d : Device R M T N) (v : N → R → X → K) (ok : N → M → Prop)
    (before after : N × M) (i j : R) : Prop where
  valid : ok after.1 after.2
  progress : Progress (v before.1) (v after.1) i j
  cleared : Removed (d.admissible before) (d.admissible after) i j
  fund : d.fund after ≤ d.fund before

structure Model (d : Device R M T N) (v : N → R → X → K) (ok : N → M → Prop)
    (chain : N → R → R → T → Prop) : Prop where
  check : ∀ n, Verified (d.read n) (v n) (ok n) (chain n)
  bound : ∀ x, d.fund x ≤ d.capacity
  depth : ∀ n, (d.read n).depth = d.depth
  step : ∀ n s i j p, ok n s → chain n i j p →
    Transition d v ok (n,s) (d.commit n s i j p) i j

def base (X : Type) [DecidableEq X] : Device X Unit Unit (X → Bool) where
  read := origin
  commit a _ i j _ := (erase a i j,())
  capacity := 0
  depth := 0

theorem base_model (X : Type) [DecidableEq X] :
    Model (base X) (source Bit) (fun _ _ => True) OriginPath := by
  refine ⟨origin_verified,fun _ => le_rfl,fun _ => rfl,?_⟩
  rintro a s i j _ _ ⟨hi,hj,ij⟩
  refine ⟨trivial,beginStep Bit hi hj ij,?_,le_rfl⟩
  have old (b : X) (hb : erase a i j b = true) :
      a b = true ∧ b ≠ i ∧ b ≠ j := by
    unfold erase at hb
    split at hb
    · contradiction
    · rename_i ne
      exact ⟨hb,not_or.mp ne⟩
  exact ⟨fun b hb => (old b hb).1,rfl,
    fun b hb => (old b hb).2.1,fun b hb => (old b hb).2.2⟩

abbrev Tables (J R N : Type) := Table R J × N

section Build

variable [DecidableEq R] [Fintype R] [DecidableEq J] [Fintype J]

/-- On any valid chain the determinant is nonzero. The other branch
makes the function total even on externally supplied invalid paths. -/
def Device.up (d : Device R M T N) (J : Type) [DecidableEq J] [Fintype J]
    (find : Index R) : Device J (Registry J M) (Path R T) (Tables J R N) where
  read n := (d.read n.2).extend n.1 find
  commit n s i j path :=
    let a := path.1.1
    let b := path.1.2
    if valid : Cross (n.1 i) (n.1 j) a b then
      let p : Pivot R Bit := ⟨a,b,n.1 i,n.1 j,valid⟩
      let r := d.commit n.2 s.2 a b path.2
      ((update p n.1,r.1),(post s.1 i j,r.2))
    else (n,s)
  capacity := d.capacity + 2 * Fintype.card J
  depth := d.depth + 1

variable {d : Device R M T N} {v : N → R → X → K} {ok : N → M → Prop}
    {chain : N → R → R → T → Prop}

theorem Model.up (h : Model d v ok chain) (σ : Bit →+* K) (find : Index R)
    (law : ∀ s, SearchLaw s (find s)) :
    Model (d.up J find)
      (fun n => next σ (v n.2) n.1)
      (fun n => Stage (d.read n.2) σ (v n.2) n.1 (ok n.2))
      (fun n => Chain n.1 (chain n.2)) := by
  constructor
  · exact fun n => (h.check n.2).extend σ n.1 find law
  · rintro ⟨⟨A,n⟩,u,s⟩
    exact ((d.read n).bank_bound A find (u,s)).trans (Nat.add_le_add_right
      (h.bound (n,s)) (2 * Fintype.card J))
  · exact fun n => congrArg Nat.succ (h.depth n.2)
  · rintro ⟨A,n⟩ ⟨u,s⟩ i j ⟨⟨a,b⟩,path⟩ ⟨hs,old⟩ ⟨cross,sub⟩
    let p : Pivot R Bit := ⟨a,b,A i,A j,cross⟩
    have lower := h.step n s a b path hs sub
    have valid := (h.check _).front _ lower.valid
    have cleared := removed_post u i j
    have gn := Good.post_valid (p := p) (i := i) (j := j) old
      lower.cleared valid lower.progress rfl rfl
    simp only [Device.up,dite_eq_left cross]
    exact ⟨⟨lower.valid,gn⟩,nextLevel p σ lower.progress A rfl rfl,
      cleared,Nat.add_le_add cleared.mass_le lower.fund⟩

end Build

end GMP.Panels
