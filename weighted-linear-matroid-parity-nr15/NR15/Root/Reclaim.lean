import NR15.Root.DebitArm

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

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (z₀' : Stack.Lists g₁ (G₀.image e₀))

local notation "tick" => o₀ (e₀ k₀)
local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "id₀" => chargeId history o₀
local notation "hit" => prizes B history o₀ order J.length

include b₀ d₀

theorem Booking.tax (q : k < J.length) (β : Bool) :
    Loom.tax X G₀ (A₀ (k+1)) p β ≤ Loom.tax X G₀ (A₀ k) p β := by
  unfold Loom.tax
  split
  · exact le_rfl
  next h =>
    obtain ⟨m,y⟩ := b₀.common (nonempty_iff_ne_empty.mpr h)
    exact (d₀.charge q all).2.2 _ m y _

include p₀
theorem Booking.source :
    w.free + w.lead.card + ∑ k ∈ G₀, sourceTax x (order (o₀ (e₀ k))).2 ≤
      x.free + x.lead.card := by
  have h := debit_path (n:=J.length) (fun i => (A₀ i).free + (A₀ i).lead.card)
    (fun k => sourceTax x (order (o₀ (e₀ k))).2) (fun _ q => (d₀.charge q all).1)
    b₀.inj (fun _ m => b₀.bound m) (fun _ m => (b₀.received d₀ p₀ m).source)
  rwa [d₀.first,d₀.last] at h

include c₀
theorem Booking.exceptions (β : Bool) :
    ∑ k ∈ G₀, ((hit (e₀ k)).1 && decide (χ k = β)).toNat ≤ Loom.tax X G₀ x p β := by
  have h := debit_path (n:=J.length) (fun i => Loom.tax X G₀ (A₀ i) p β)
    (fun k => ((hit (e₀ k)).1 && decide (χ k = β)).toNat)
    (fun _ m => b₀.tax d₀ m β) b₀.inj (fun _ m => b₀.bound m)
  rw [d₀.first] at h
  refine (Nat.le_add_left _ _).trans (h ?_)
  intro k m
  have w : G₀.Nonempty := ⟨k,m⟩
  simp only [Loom.tax,ite_eq_right w.ne_empty]
  exact (b₀.received d₀ p₀ m).exception c₀ (b₀.common w).1 β

include z₀'
theorem Booking.dark
    (m : k₀ ∈ G₀) :
    (A₀ (tick+1)).account + loss w L (remaining g₁ hit) (r₀ (tick+1)) +
        Loom.tax X G₀ (A₀ (tick+1)) p true + 2 * reserved x (order tick).2 ≤
    (A₀ tick).account + loss w L (remaining g₁ hit) (r₀ tick) +
        Loom.tax X G₀ (A₀ tick) p true := by
  have s := b₀.received d₀ p₀ m
  have u : G₀.Nonempty := ⟨k₀,m⟩
  have a := s.black c₀ (b₀.common u).1 (keep:=remaining g₁ hit)
  have d : (history tick).2.2 = false →
      remaining g₁ hit (measure B (history tick) (order tick).2).1 = false := by
    intro h
    apply Bool.eq_false_iff.mpr
    intro r
    apply (remaining_spec z₀' hit _).mp r
    refine mem_image.mpr ⟨k₀,mem_filter.mpr ⟨m,by change (!(history tick).2.2) = true; simp [h]⟩,?_⟩
    simp only [prizes,badge,page_get (b₀.bound m),tips]
  have z := a d
  obtain ⟨_,_,_,_,_,e,r,_,l,_⟩ := s.item
  rw [loss_piece (r.site.advance.test.feed r.site.prior.done) r.rest.ext e l
    (d₀.tick (b₀.bound m)).2.1]
  simp only [Loom.tax,ite_eq_right u.ne_empty]
  omega

end NR15.Root.Loom
