import NR15.Root.Sky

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



def chair (order : Mem (ℕ × ℕ)) (o : Mem ℕ) (e : I → ℕ) (k : I) :=
  (order (o (e k))).2
def shadow (x : Sheet F) := x.lead.filter fun i => x.ink i
def quota (s : Finset I) := Fintype.card I - s.card
def darkQuota (χ : I → Bool) (s : Finset I) :=
  (Spine.dark χ univ).card - (Spine.dark χ s).card

theorem allot (Y : Finset ℕ) (g : I → ℕ) (m : Set.InjOn g G₀)
    (h : (Y ∪ G₀.image g).card ≤ n) :
    (Y \ G₀.image g).card ≤ n-G₀.card := by
  have y : Y ∪ G₀.image g = (Y \ G₀.image g) ∪ G₀.image g := by
    ext; simp
  rw [y,card_union_of_disjoint disjoint_sdiff.symm,card_image_of_injOn m] at h
  omega

theorem charged_set (Y : Finset ℕ) (g : I → ℕ) (m : Set.InjOn g G₀) :
    Y.card = (Y \ G₀.image g).card + ∑ k ∈ G₀, if g k ∈ Y then 1 else 0 := by
  have w : G₀.image g ∩ Y = (G₀.filter (fun k => g k ∈ Y)).image g := by
    ext i
    simp only [mem_inter,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨k,t,rfl⟩,u⟩
      exact ⟨_,⟨t,u⟩,rfl⟩
    rintro ⟨k,⟨t,u⟩,rfl⟩
    exact ⟨⟨_,t,rfl⟩,u⟩
  rw [← card_filter,← card_image_of_injOn (f:=g) (m.mono (filter_subset _ _)),← w,
    inter_comm]
  exact (card_sdiff_add_card_inter ..).symm

local notation "seats" => chair order o₀ e₀
include b₀ d₀ p₀

theorem Booking.places (m : k₀ ∈ G₀) :
    seats k₀ ∈ atlas x D ∧ ceiling X ≤ seats k₀ ∧ Key v (seats k₀) k₀ := by
  obtain ⟨_,_,_,_,_,_,s,_⟩ := (b₀.received d₀ p₀ m).item
  refine ⟨mem_union.mpr (s.site.arm.arm.imp_right fun y => ?_),s.site.arm.height,s.tag⟩
  exact s.site.issued.live ▸ y.2

theorem Booking.sparse : Set.InjOn seats G₀ := by
  intro i m j l t
  have e := (b₀.places d₀ p₀ m).2.2.root
  rw [show seats i = _ from t,(b₀.places d₀ p₀ l).2.2.root] at e
  by_contra v
  have z := congrFun e i
  simp [axis,v,Ne.symm v] at z

theorem Booking.below :
    (x.lead \ G₀.image seats).card ≤ quota G₀ := by
  apply allot _ _ (b₀.sparse d₀ p₀)
  refine (card_le_card (union_subset subset_union_left ?_)).trans (Venue.indices b₀.venue)
  exact image_subset_iff.mpr fun _ m => (b₀.places d₀ p₀ m).1

theorem Booking.low (d : Bool) : (minor X x d).card ≤ quota G₀ := by
  apply le_trans _ (b₀.below d₀ p₀)
  apply card_le_card
  intro i m
  obtain ⟨y,l,_⟩ := mem_filter.mp m
  refine mem_sdiff.mpr ⟨y,?_⟩
  intro e
  obtain ⟨j,w,rfl⟩ := mem_image.mp e
  exact l.not_ge (b₀.places d₀ p₀ w).2.1

end NR15.Root.Loom
