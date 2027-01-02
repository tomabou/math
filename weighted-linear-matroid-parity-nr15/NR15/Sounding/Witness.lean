import NR15.Shore.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


open NR53.Skew NR53.Phys.Reader.Collect
variable {G E R K : Matrix (Fin n) (Fin n) F}
  {M W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {a₀ : Layout p₀ S n} {X₁ : Reprice.Task (Ordinary.Name p₀ S) n}

open scoped symmDiff
variable {w : Fin p₀ → ℤ} {J₀ : Selection p₀}
  {G₀ : Matrix (Fin n) (Fin n) F} {ρ : Fin n → ℤ}


def VerifiedPart (n d : ℕ) (f : Replace.Packet F) (μ : Fin n → Prop) (Q₀ : ℕ) : Prop :=
  ∃ α π p s T B Z,
    Kept (orderTag n f).Known true 0 α π p s T B ∧ f.1 = α.nodes ∧
    (∀ i ∈ α.zone, s i = Branched.signs (rowBits n d) i) ∧
    (∀ i : Fin n, μ i → i ∈ Z) ∧ Height.Limited (orderTag n f) α Z (Q₀:ℤ)

theorem rotated (u : Archived (Branched.layout τ) α π D false f)
    (b : Old.basis n f f.1 = M)
    (h : Bridge.History τ T L c J₀ J σ W K)
    (g : BasisMove (Branched.layout τ) G)
    (y : Pulls E M (Gauge.relabel W G)) (z : Repair.Carries σ π E)
    (e : readable n D = Repair.transport G K)
    (r : Rates (Branched.layout τ) J (markedCost c J₀) L ρ)
    (j : Holds T (markedCost c J) L J S (Branched.layout τ) d v l₀ D)
    (a : shades n D = Branched.signs (rowBits n d)) :
    VerifiedPart n d (Retie.next n f D.2)
      (fun i => i ∈ (Branched.layout τ).order (J₀ ∆ J)) (56*(J₀ ∆ J).card+8) := by
  obtain ⟨Y,A₀,H,t,l₀,b₀,u₀⟩ := u.stored
  obtain ⟨Q₀,Y',B,H',P₁,b₁,t',l',b',v₁,_⟩ :=
    Retie.replay_part (fees:=D.2) t u.length (fun _ => rfl) u.uniform l₀ b₀
  have eq := (Old.final_basis t.taped u.length).symm.trans b
  rw [← eq] at y
  have a₁ : Spin.physical (forestForm H' B) = readable n D := by rw [v₁,u₀]
  have a₂ : BaseForm T J S (Branched.layout τ) (Spin.physical (forestForm H' B)) := by
    obtain ⟨_,_,b,c,_⟩ := j.form
    rwa [a₁,same_board c]
  obtain ⟨X,g₀,v₂⟩ := h.limited g (b₁.keep.comp z) (b₁.pull.comp y) (a₁.trans e) u.sites
    t' u.length (Retie.sign_odd _) b' l' a₂ r j.cost
  refine ⟨α,_,_,_,_,_,X,t',u.length,fun i _ => congrFun a i,
    fun i m => g₀.mem_iff.mpr m,?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using v₂


end NR15.Root.High.Logbook
