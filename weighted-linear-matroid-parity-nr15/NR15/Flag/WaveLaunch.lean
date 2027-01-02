import NR15.Flag.WaveTotal

/-! The public one-level call reads its depth from the packed
schedule. Its rightmost state supplies the persistent archive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}

variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} (r : Profile M x τ f)
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    (pos : 0 < δ)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (z₁ : Schedule r.sound M ℓ e₀)
    (p : Population r.sound M e₀ n Q ψ Φ)


abbrev Call (F : Type) := (Feed F × Archive F) × Duo (Grid F)
def rows (x : Call F) := (order x.1.1).1
def root (x : Call F) := (frame x.1.1 x.1.2 0 (rows x) x.2,logFactor (rows x)+1)
def payment (δ : ℝ) (N R : ℕ) := max (logFactor (quota R):ℝ) (bill δ N R)
def Launch (J : Relay.Solver F) (δ : ℝ) (x : Call F) (Y : Archive F) (t : ℝ) :=
  (logFactor (rows x):ℝ) ≤ t ∧ ∃ W b, Divide J δ (root x) W b ∧ data W = Y ∧ b ≤ t

include pos in
theorem paid_launch (J : Relay.Solver F) : Bill F (Launch J δ) := by
  apply Bill.uniform
  intro I a b T h
  choose Y t f g q using fun i => (h i).2
  have m : Budget T := fun i =>
    (Nat.one_le_cast.mpr (logFactor_pos _)).trans (h i).1
  have k : Fixed F (rows (F:=F)) := by unfold rows; circuit
  have p := ((k.asInt.paid a m).seq (NR53.paid_log F (fun i => rows (a i)) m
    (fun i => (h i).1))).thenFixed (Fixed.var.inc (Fixed.num 1)) m
  have x : Fixed F (fun x : Call F => (root x).1) := by
    dsimp only [root,frame]; circuit
  exact (((x.paid a m).pair p).seq (((billed pos J).paid f).mono q)).fst.snd.congr g

include light r ok calendar grows pos z₁ p
theorem launch (current : Running r.sound M e₀ y s n G ξ γ ψ 0)
    (inp : Live e₀ n ξ γ ψ Q Φ 0 L V) (u : bounded Q N (Level.count x)) :
    ∃ Y ξ' γ', Launch J δ ((Q,G),V) Y (payment δ N (Level.count x)) ∧
      Running r.sound M e₀ y s n Y ξ' γ' ψ L ∧ Extends e₀ 0 G ξ γ Y ξ' γ' := by
  obtain ⟨Y,v,g,h,z,l⟩ := tree light r ok calendar grows pos z₁ p (logFactor L+1)
    current inp (Nat.zero_le _) le_rfl (by rw [Nat.sub_zero];exact depth L)
  have eq : rows ((Q,G),V) = L := by
    change (Fold.Panel.order (panel Q) (level Q)).1 = _
    rw [p.panel,p.level,z₁.length]
  refine ⟨_,v,g,⟨?_,Y,_,?_,rfl,(ceiling (e:=e₀) pos u).trans (le_max_right _ _)⟩,z,l⟩
  · rw [eq]
    exact (Nat.cast_le.mpr (logFactor_mono (length_cap e₀))).trans (le_max_left _ _)
  rw [root,eq]
  exact h

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
