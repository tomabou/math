import NR15.Root.Reckon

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

def chargeId (history : Mem Index.Receipt) (o : Mem ℕ) (m : ℕ) := (history (o m)).2.1
def flagAt (history : Mem Index.Receipt) (o : Mem ℕ) (m : ℕ) := (history (o m)).2.2
def response (history : Mem Index.Receipt) (o : Mem ℕ) (v : ℕ → I → F) (e : I → ℕ) :=
  fun k => v (chargeId history o (e k))
def formula (history : Mem Index.Receipt) (o a : Mem ℕ) (L : Grid F) : Wires.Formula F :=
  let id := chargeId history o
  (L,id,fun i => a (id i))
def badge (P : Cable) (history : Mem Index.Receipt) (o : Mem ℕ) (tips : Mem (Tip F)) :=
  fun i => (flagAt history o i,(tips (o i)).1,(P (chargeId history o i)).1,(tips (o i)).2)

def prizes (B : Pack F) (history : Mem Index.Receipt) (o : Mem ℕ) (order : Mem (ℕ × ℕ))
    (n : ℕ) := badge (names B) history o (page (B,history,order) n)

structure Record (K : Matrix I I F) (owner : I → I) (f : I → F)
    (W : Sequence I F) (k : I) (a b : ℕ) (q : I → F)
    (e : Wires.Principal F) : Prop where
  length : e.2.1 < W.length
  first : a ≤ e.2.1
  last : e.2.1 < b
  valid : Primary W k ⟨_,length⟩
  only : ∀ j : Fin W.length, j.val ≠ e.2.1 → emitted W j k = 0
  correction : ¬e.1 → Contribution K owner f W k ⟨_,length⟩ q e.2.2.2


variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line shade)
    (m₀ : k₀ ∈ G₀)

local notation "tick" => o₀ (e₀ k₀)
local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "id₀" => chargeId history o₀
local notation "hit" => prizes B history o₀ order J.length

include b₀ d₀ p₀ m₀


theorem Booking.prior : EarlierArm K owner f ρ (· ∈ G₀) tokens k₀ :=
  (b₀.received d₀ p₀ m₀).earlier

theorem Booking.quiet (m : k₁ ∈ G₀) : ret k₀ k₁ = 0 := by
  obtain ⟨_,_,_,h,_⟩ := (b₀.received d₀ p₀ m₀).bounds
  obtain ⟨_,t,_,_,y,_⟩ := (b₀.received d₀ p₀ m).bounds
  exact y.other _ (h.trans_le t).ne

include c₀
theorem Booking.record :
    Record K owner f tokens k₀ (r₀ tick) (r₀ (tick+1)) (ret k₀) (hit (e₀ k₀)) := by
  have s := b₀.received d₀ p₀ m₀
  obtain ⟨_,_,_,_,_,v',_,u,m⟩ := s.bounds
  obtain ⟨q,y,e,t⟩ := (s.marked c₀).stamp
  simp only [prizes,badge,response,chargeId,flagAt,page_get (b₀.bound m₀),tips,
    ← e, v']
  refine ⟨q.isLt,y.lower,?_,y.center,fun j d => y.single _ (fun w => d (congrArg Fin.val w)),?_⟩
  · rw [(d₀.tick (b₀.bound m₀)).2.1]
    exact y.upper
  intro l
  exact (t (m (Bool.eq_false_iff.mpr l))).1

end NR15.Root.Loom
