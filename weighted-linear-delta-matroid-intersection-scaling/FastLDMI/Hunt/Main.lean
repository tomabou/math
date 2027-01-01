import FastLDMI.Hunt.Bins

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

open Motion Pulse
variable {o : V → V → Pulse K}

/-- Local first-contact search, from the membership mask alone. A
seed merely provides a default index if the mask is empty. -/
def search (d : Axis V) (C : Finset V) (m : V → V) (o : V → V → Pulse K) (f : V → K)
    (seed : V) := do
  let x ← Code.prepare d m C seed
  let h ← ref x.hub
  let l ← ref x.major
  let b ← ref x.minor
  Code.solve d m o f h l b

theorem search_spec (d : Axis V) (seed : V) (r : Range D C) (u : Priced D q c)
    (y : Code.Reads D o) (m : M.Facts) :
    (search d C D.hub o D.c seed).Ensures (Code.Solved M C q c)
      (70000*(d.len+1+Code.pairs D.hub C)) := by
  unfold search
  apply (Code.prepare_spec d D.hub C seed).then_le
    (m:=68000*(d.len+1+Code.pairs D.hub C)) (by omega)
  intro x z
  have a : Code.Setup D o C x.hub x.major x.minor q c := ⟨r,u,y,z.major,z.minor⟩
  have e : (C.card+1)*((small D C x.hub).card+1) ≤ 2*(d.len+1)+Code.pairs D.hub C :=
    Code.product_bound d z.large
  refine (local_read (local_read (local_read (a.solve d m)))).mono ?_
  rw [Nat.mul_assoc 32768]; omega

namespace Code
theorem shape (x : s.Valid M) : Shape D.hub ∅ (decision D s) := by
  refine ⟨x.shape.fix,x.shape.star,fun _ _ e => (State.has_tag e).1,?_,
    fun i e => (notMem_empty _ e).elim,fun _ e => x.label_one e,
    fun _ e => State.label_zero _ e⟩
  intro i j y n
  change s.tag i = s.tag j at y
  change s.mode i ≠ .full at n
  have g := (State.has_tag y).1
  cases f : s.mode i with
  | off => rw [← x.shape.off f,← x.shape.off (g.symm.trans f),y]
  | pin => rw [← x.shape.alone f,← x.shape.alone (g.symm.trans f),y]
  | full => contradiction

theorem column (p : s.free D i ∨ s.mode i = .off) :
    (decision D s).column i = s.finalCol D i := by
  have e : (decision D s).rate i = s.label D i := by
    simp only [Decision.rate,decision]
    split
    · apply Eq.symm; apply State.label_zero; intro y
      rcases p with (⟨z,_⟩|⟨_,z⟩)|z <;> grind only
    rfl
  rw [Decision.column,e]; rfl

theorem clear (x : s.Closed M) : Clear D.hub (decision D s) D.B := by
  intro i j z y e
  change s.free D i ∨ s.mode i = .off at y
  change s.free D j at e
  rw [column y,column (.inl e)]
  exact x.orthogonal y e z

theorem vanish (x : s.Closed M) (i : V)
    (p : (decision D s).down D.hub i ∨ (decision D s).mode i = .off) :
    D.c ⬝ᵥ (decision D s).column i = 0 := by
  change s.free D i ∨ s.mode i = .off at p
  rw [column p]
  exact x.valid.final_in p (x.source (RingHom.id K))
end Code


end
end FastLDMI.Hunt
