import NR15.Root.Chairs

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



local notation "seats" => chair order o₀ e₀
local notation "darkArms" => Spine.dark χ G₀

theorem account_eq (q : Issued X D x) : x.account = 2*(shadow x).card := by
  rw [account,shadow,card_filter]
  have d (i) : x.black i = if x.ink i then 1 else 0 := by cases t : x.ink i <;> simp [black,t]
  simp only [d]
  rw [add_eq_left]
  apply sum_eq_zero
  intro i m
  rw [q.origin _ m]
  simp [Symbol.direct]

theorem reserved_card (m : Set.InjOn e₀ G₀) (x : Sheet F) :
    (shadow x).card = (shadow x \ G₀.image e₀).card + ∑ k ∈ G₀, reserved x (e₀ k) := by
  rw [charged_set _ _ m]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases t : e₀ k ∈ x.lead <;> cases y : x.ink (e₀ k) <;> simp [reserved,shadow,t,black,y]

include c₀
theorem Fabric.dark (m : i ∈ x.lead) : Wires.Mono χ (x.ink i) (v i) := by
  have y := (c₀.ready.issued.good.2.leaders_iff.mp m).1
  have q := c₀.ready.grows.ext.sub y
  have z := ((c₀.ribbon false).ink _ q).trans (c₀.ready.grows.ext.mono _ y)
  have a := ((c₀.ribbon false).bound _ (mem_union_left D q)).2
  rw [tones,inherit_old (c₀.ready.issued.good.1.early _ y)] at a
  intro k h
  have t := c₀.ready.paint.single _ (mem_union_left D y) k h
  exact (congrArg Prod.fst (t.trans a.symm)).trans z

include b₀ d₀ p₀
theorem Booking.dark_seats :
    ((shadow x) ∪ (darkArms).image seats).card ≤ (Spine.dark χ univ).card := by
  apply Venue.count b₀.venue
  · refine union_subset (fun i z => mem_union_left _ (mem_filter.mp z).1) ?_
    exact image_subset_iff.mpr fun _ m => (b₀.places d₀ p₀ (mem_filter.mp m).1).1
  intro i m
  rcases mem_union.mp m with a|a
  · obtain ⟨y,q⟩ := mem_filter.mp a
    rw [← q]; exact c₀.dark y
  obtain ⟨j,w,rfl⟩ := mem_image.mp a
  obtain ⟨z,y⟩ := mem_filter.mp w
  rw [(b₀.places d₀ p₀ z).2.2.root]
  intro l h
  by_cases t : l = j
  · rwa [t]
  simp [axis,t] at h

theorem Booking.excess :
    (shadow x \ G₀.image seats).card ≤ darkQuota χ G₀ := by
  have r := allot _ _ ((b₀.sparse d₀ p₀).mono (filter_subset _ _)) (b₀.dark_seats d₀ p₀ c₀)
  exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) (image_mono _ (filter_subset _ _)))).trans r

theorem Booking.deep : (minor X x true).card ≤ darkQuota χ G₀ := by
  apply le_trans _ (b₀.excess d₀ p₀ c₀)
  apply card_le_card
  intro i m
  obtain ⟨y,l,u⟩ := mem_filter.mp m
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨y,u⟩,?_⟩
  intro e
  obtain ⟨j,w,rfl⟩ := mem_image.mp e
  exact l.not_ge (b₀.places d₀ p₀ w).2.1

end NR15.Root.Loom
