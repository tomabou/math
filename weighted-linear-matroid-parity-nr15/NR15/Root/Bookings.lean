import NR15.Root.TallyRun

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

structure SeatOf (K : Matrix I I F) (owner : I → I) (f : I → F)
    (ρ : I → ℕ) (G : Finset I) (R V X D : Finset ℕ)
    (v : ℕ → I → F) (η : ℕ → Finset I) (x : Sheet F)
    (p : ℕ) (J : Net.Plan) (k : I) (n : ℕ) : Prop where
  chart : ∃ A i j H, J = A ++ (i,j)::H ∧ A.length = n ∧
    Sheet.Arm X D x A i j ∧ i < ceiling X ∧ x.link i = x.link p ∧
    Key v j k ∧ Shut K owner f x v η R V (A ++ [(i,j)]) k ∧
    ∀ l ∈ G, ρ k < ρ l → Shut K owner f x v η R V A l

structure Booking (K : Matrix I I F) (owner : I → I) (f : I → F)
    (ρ : I → ℕ) (G : Finset I) (e : I → ℕ) (o : Mem ℕ)
    (R V X D : Finset ℕ) (v : ℕ → I → F) (η : ℕ → Finset I) (x : Sheet F)
    (p : ℕ) (J : Net.Plan) : Prop where
  venue : Venue K owner f ρ (· ∈ G) x R V X D v η
  names : Named x D J
  common : G.Nonempty → p ∈ x.named ∧ p < ceiling X
  slot : ∀ k ∈ G, SeatOf K owner f ρ G R V X D v η x p J k (o (e k))
  inj : Set.InjOn (o ∘ e) G

structure Received (K : Matrix I I F) (owner : I → I) (f : I → F)
    (ρ : I → ℕ) (G : Finset I) (R V X D : Finset ℕ)
    (v : ℕ → I → F) (η : ℕ → Finset I) (x : Sheet F) (p : ℕ)
    (J : Net.Plan) (w : Sheet F) (L : Log F)
    (k : I) (n : ℕ) (y z : Sheet F) (M : Log F)
    (i j a : ℕ) (v₀ : Index.Receipt) : Prop where
  item : ∃ J₁ P J₂ H, J = J₁ ++ (i,j)::J₂ ∧ L = P ++ (raises {i} M ++ H) ∧
    Slot K owner f ρ (· ∈ G) R V X D v η x J₁ y P i j z M J₂ w H k ∧
    J₁.length = n ∧ a = P.length ∧ i < ceiling X ∧ x.link i = x.link p ∧
    Charged X D y i j z M ∧ Index.entry X y z i j P.length M.length v₀

theorem order_get (e : Index.Presents order 0 J) (w : J = J₁ ++ (i,j)::J₂) :
    order J₁.length = (i,j) := by
  subst J
  have l := e J₁.length (by simp)
  simpa using l

variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)

local notation "tick" => o₀ (e₀ k₀)
include b₀

theorem Booking.bound (m : k₀ ∈ G₀) : tick < J.length := by
  obtain ⟨A,i,j,H,w,t,_⟩ := (b₀.slot _ m).chart
  rw [w,← t];simp

include d₀ p₀
theorem Booking.received (m : k₀ ∈ G₀) :
    Received K owner f ρ G₀ R V X D v η x p J w L k₀ tick (A₀ tick) (A₀ (tick+1))
      (U₀ tick) (order tick).1 (order tick).2 (r₀ tick) (history tick) := by
  obtain ⟨A,i,j,H,w',t,a,y,u,l,g,z⟩ := (b₀.slot _ m).chart
  obtain ⟨P,N,e,q,d,h,c,_,r⟩ := d₀.part _ _ _ _ w'
  rw [← t,order_get p₀ w']
  have n : Named x D (A ++ [(i,j)]) := by
    intro l m
    apply b₀.names
    rw [w']
    simpa using ((List.mem_append_left H m) : l ∈ (A ++ [(i,j)]) ++ H)
  rw [zero_add] at c
  rw [zero_add,c] at r
  exact ⟨A,P,H,N,w',e,⟨⟨b₀.venue.domain.issued,a,q,d.toAdvanced⟩,b₀.venue,n,l,g,z,h⟩,
    rfl,c,y,u,d,r⟩

end NR15.Root.Loom
