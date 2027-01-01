import FastLDMI.Blocking.Pipe.Scalar.ApproveTime

/-! The mask conversion pays one scan of the whole axis plus the actual square of the selected dimension. The output retains both the compact index map and the panel factors. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

theorem compact_local (s : Flags N) :
    (compact s).cost ≤ 24*(N+1)+12*((compact s).value.size+1)^2 := by
  have y := (gather_spec s (List.finRange N)).2
  rw [List.length_finRange] at y
  have z := freeze_spec (gather s (List.finRange N)).value
  simp only [compact,z.1,y]
  have e := z.2
  unfold MM.loopCost at e
  ring_nf at e ⊢
  omega

structure Packet (K : Type) (N : ℕ) where
  size : ℕ
  index : Fin size → Fin N
  update : Update K N size

def pivot (θ : MM.Kernels) (q : ℕ) (x : Physical N K) (b : Flags N) :
    Result (Physical N K × Packet K N) :=
  let s := compact b
  let y := approve θ q x s.value.index
  ⟨(y.value.1,⟨s.value.size,s.value.index,y.value.2⟩),
    callWith 1+s.cost+fields 2+callWith 4+y.cost+fields 2+produce 3+produce 2⟩

structure Correct (x : Physical N K) (A : Sq K N) (b : Flags N)
    (y : Physical N K) (p : Packet K N) (q : ℕ) : Prop where
  chosen : MM.Schur.Chosen b p.index
  factors : Valid x A p.index p.update
  input : y.coeff = x.coeff
  capacity : y.table.pending.length ≤ q
  output : y.Represents (correction A p.index p.update.inverse)
  swap : Pivot A (MM.Schur.mask b) (correction A p.index p.update.inverse)

def Units (x : Physical N K) (b : Flags N) :=
  ∀ i, ∀ j ∈ MM.Schur.mask b, x.coeff i j = if i = j then 1 else 0

theorem pivot_ok (g : Permit θ N q C) (e : (MM.Schur.mask mask₀).Nonempty)
    (p : x.table.pending.length ≤ q) (h : x.Represents A) (v : x.Units mask₀)
    (d : Reg A (MM.Schur.mask mask₀)) :
    Correct x A mask₀ (pivot θ q x mask₀).value.1 (pivot θ q x mask₀).value.2 q := by
  have a := compact_chosen mask₀
  have y : 0 < (compact mask₀).value.size := by rw [a.card];exact card_pos.mpr e
  have w : x.Own (compact mask₀).value.index :=
    fun i j => v _ _ ((a.range _).mpr ⟨j,rfl⟩)
  obtain ⟨u,t,s,v,z⟩ := approve_valid g y p a h w d
  exact ⟨a,u,t,s,v,z⟩

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
