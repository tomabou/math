import NR15.Root.Bookings

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable (a₀ : Received K owner f ρ G₀ R V X D v η x p J w L k₀ n y z₀ M i j a v₀)
    (c₀ : Fabric X D x w v L B line shade)

local notation "tokens" => Sheet.sequence x w v η L
include a₀

theorem Received.bounds : i < ceiling X ∧ ceiling X ≤ j ∧
    v₀.2.1 ∈ x.named ∧ v₀.2.1 < ceiling X ∧ Key v j k₀ ∧
    v₀.2.1 = y.link i ∧ y.link (v₀.2.1) = y.link p ∧
    v₀.2.2 = odd X y z₀ i j ∧ (v₀.2.2 = false → Clear y z₀ j (y.link i)) := by
  obtain ⟨_,_,_,_,_,_,s,_,_,u,h,_,r⟩ := a₀.item
  obtain ⟨b,q⟩ := entry_mark s.site r
  rw [b,q]
  exact ⟨u,s.site.arm.height,s.site.receiver,(s.site.prior.done.all _).trans_lt u,
    s.tag,rfl,(s.site.prior.done.2.fixed _ s.site.hub).trans (s.site.prior.ext.merge _ _ h),
    rfl,fun w => s.site.plain u (by simp [w])⟩

theorem Received.earlier : EarlierArm K owner f ρ (· ∈ G₀) tokens k₀ := by
  obtain ⟨_,_,_,_,_,rfl,s,_⟩ := a₀.item
  exact s.prior

theorem Received.ratio (q : Fin (tokens).length) (m : a ≤ q.val)
    (o : l ∈ x.named) (t : y.link l = y.link p)
    (u : b ∈ normal X) (v' : x.cols v₀.2.1 b ≠ 0) :
    v l - ratio x.cols l v₀.2.1 b • v v₀.2.1 ∈ priorSpan tokens q := by
  obtain ⟨_,_,_,_,_,e,s,_,rfl,_,w,_,r⟩ := a₀.item
  rw [(entry_mark s.site r).1] at v' ⊢
  subst L
  exact s.proportion q m o (t.trans (s.site.prior.ext.merge _ _ w).symm) u v'

include c₀
theorem Received.marked :
    Measured K owner f tokens k₀ y z₀ i j v a M.length (measure B v₀ j) := by
  obtain ⟨_,_,_,_,_,rfl,s,_,rfl,_,_,_,r⟩ := a₀.item
  exact measure_stamp s (marker s.site
    (fun i m => (c₀.known _ (s.rest.ext.sub m)).trans (s.rest.ext.tagged i m))
    (focus c₀.listed) r)

end NR15.Root.Loom
