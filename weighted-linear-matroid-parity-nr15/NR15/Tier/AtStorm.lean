import NR15.Tier.AsStorm
import NR15.Flag.MatchingRetie
import NR15.Flag.RTEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}



namespace Oversee
variable (mode : Oversee κ π J χ chk chk₁)
include mode

theorem upper (h : Upper.Kept chk r o c root π' p σ P A₀)
    (f : (orderTag n κ).Fresh o c.zone) (base : ∀ i ∈ c.zone, π' i = π i)
    (fit : FitsInside c.full A₀ J) :
    Upper.Kept chk₁ r o c root π' p σ P A₀ := by
  induction h with
  | real u => exact .real (mode.real u f base fit)
  | cut p m n e o => exact .cut p m n e o
  | @merge o c d _ _ _ _ _ _ _ _ a b e x y =>
    obtain ⟨l,m⟩ := FitsInside.join (α:=c.full) (β:=d.full) fit a.clean.build.confined b.clean.build.confined e
    exact .merge (x (f.sub Set.subset_union_left) (fun i u => base i (.inl u)) l)
      (y (f.next e (refine_upper a mode.known).taped.span) (fun i u => base i (.inr u)) m) e
  | @raise o c _ _ _ _ _ _ l _ _ _ _ a pos held allow legal off cross small bound all entry u =>
    have top := mode.known _ _ _ _ _ _ _ _ _ entry
    refine .raise (u f base (Upper.Build.down fit a.clean.build cross)) pos held allow legal off cross
      small bound all (mode.check _ _ _ _ _ _ _ _ _ entry ?_)
    exact staged (γ:=.rise l c) mode.straight (.raise (refine_upper a mode.known)
      pos held allow legal off cross small bound all top) f base fit
      (fun _ i _ j => ⟨i,j⟩) (Set.ext (fun i => (top.area i).symm))
      (by simp only [Upper.nodes,Nat.add_assoc]) top.valid
  | adjust _ o e u =>
    exact .adjust (u f (fun i x => (e i x).1.trans (base i x)) fit) o e

end Oversee

def AtSlot (chk : Check F (Fin n)) (k : ℕ) :=
  ∃ L π p s l j v B, chk k L π p s l j v B

theorem at_real (u : Kept chk r o α π p σ P A₀) (h : o ≤ k) (d : k < o+α.nodes) :
    AtSlot chk k := by
  induction u with
  | void | pair => rw [Spin.Structure.nodes] at d;omega
  | @merge o a b _ _ _ _ _ _ _ x₁ y₁ _ x y =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge k (o+a.nodes) with a|a
    · exact x h a
    exact y a d
  | raise _ _ _ _ _ _ _ _ _ _ e u =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|a
    · exact ⟨_,_,_,_,_,_,_,_,e⟩
    exact u h a
  | adjust _ _ _ x => exact x h d

theorem at_upper (u : Upper.Kept chk r o c root π p σ P A₀) (h : o ≤ k) (d : k < o+c.nodes) :
    AtSlot chk k := by
  induction u with
  | real a => exact at_real a h d
  | cut => rw [Upper.nodes] at d;omega
  | @merge o a b _ _ _ _ _ _ _ _ x₁ y₁ _ x y =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge k (o+a.nodes) with a|a
    · exact x h a
    exact y a d
  | raise _ _ _ _ _ _ _ _ _ _ e u =>
    rw [Upper.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|a
    · exact ⟨_,_,_,_,_,_,_,_,e⟩
    exact u h a
  | adjust _ _ _ x => exact x h d


end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
