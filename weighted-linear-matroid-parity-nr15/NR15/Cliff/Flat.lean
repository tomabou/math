import NR15.Cliff.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cliff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Ledge
open NR15.Flag.Aux NR15.Root.High NR15.Root.High.Logbook NR15.Tangent
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR53.Phys.Bands.Level (boundary depth)
open NR15.Tier.Fold (Slot Body top hub)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b N R H k : ℕ}
  {x y : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ} {u : Log}
  {p : Mouth.Scale} {a c : Node n} {f g h : Replace.Packet F}
  {e : Fin m ↪ Fin n} {fee v : Fin m → ℕ}
local notation "L₀" => Level.count x
local notation "A" => nodes n x
local notation "bd" => fun z : Fin n => boundary x i.val z.val
local notation "edge₀" => second x (Level.count x) Z
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 380000
variable {C : Finset (Node n)}


def hue (x : Cabinet F) (a : Node n) := Level.row x n a.1

theorem block (w : Level.Sound n x) (p₀ : i ∈ region x a) (p₁ : i ∈ region x c)
    (b₀ : listed x a) (b₁ : listed x c) (d₀ : black x a = black x c)
    (t₀ : hue x a = hue x c) : a = c := by
  obtain ⟨q,rfl⟩ := label w b₀
  obtain ⟨r,rfl⟩ := label w b₁
  have s : Flag.Aux.Ridge.dark w q = Flag.Aux.Ridge.dark w r := congrArg Finset.card d₀
  have y : Flag.Aux.Ridge.pigment w q = Flag.Aux.Ridge.pigment w r := t₀
  have h : i ∈ Body w q := p₀
  have g : i ∈ Body w r := p₁
  have e : q = r := by
    rcases le_total (top q) (top r) with b|b
    · exact Flag.Aux.Ridge.injection h g b s y
    exact (Flag.Aux.Ridge.injection g h b s.symm y.symm).symm
  rw [e]

theorem flat (w : Level.Sound n x)
    (h : ∀ a ∈ C, i ∈ region x a ∧ listed x a ∧ risk x Z i ≤ a.2 ∧ a.2 < edge₀ i) : #C ≤ 2 := by
  have y : #C ≤ #(univ : Finset Bool) := by
    apply card_le_card_of_injOn (hue x) (fun _ _ => mem_univ _)
    intro a m c v e
    obtain ⟨r,t,s,q⟩ := h a m
    obtain ⟨r',t',s',q'⟩ := h c v
    exact block w r r' t t' ((group w r s q).trans (group w r' s' q').symm) e
  simpa using y

theorem span (s : ∀ a ∈ C, i ∈ region x a ∧ l ≤ a.2 ∧ a.2 < l + d) : #C ≤ d := by
  rw [← card_range d]
  apply card_le_card_of_injOn (fun a : Node n => a.2 - l)
  · intro a m
    rw [mem_coe,mem_range]
    have := (s a m).2
    change a.2 - l < d
    omega
  intro a m c b e
  have r := s a m
  have t := s c b
  apply identify r.1 t.1
  dsimp at e
  omega

def early (x : Cabinet F) (Z : Set (Fin n)) (pay : Fin n → ℕ) (a : Node n) :=
  ∀ i ∈ region x a, a.2 ≤ 3 ∨ a.2 ≤ second x (Level.count x) Z i + pay i

theorem narrow (w : Level.Sound n x)
    (h : ∀ a ∈ C, i ∈ region x a ∧ listed x a ∧
      Disjoint (region x a : Set (Fin n)) Z ∧ early x Z pay a) : #C ≤ 7 + pay i := by
  let D₀ := C.filter fun a => a.2 ≤ 3
  let D₁ := C.filter fun a => ¬ a.2 ≤ 3
  have b : #D₀ ≤ 4 := by
    apply span (i:=i) (x:=x) (l:=0)
    intro a m
    obtain ⟨m,t⟩ := mem_filter.mp m
    exact ⟨(h a m).1,Nat.zero_le _,by omega⟩
  let D₂ := D₁.filter fun a => a.2 < edge₀ i
  let D₃ := D₁.filter fun a => ¬ a.2 < edge₀ i
  have g : #D₂ ≤ 2 := by
    apply flat (i:=i) (Z:=Z) w
    intro a m
    obtain ⟨m,t⟩ := mem_filter.mp m
    obtain ⟨r,y,d,_⟩ := h a (mem_filter.mp m).1
    exact ⟨r,y,(disjoint_iff w r).mp d,t⟩
  have q : #D₃ ≤ pay i + 1 := by
    apply span (i:=i) (x:=x) (l:=edge₀ i)
    intro a m
    obtain ⟨m,t⟩ := mem_filter.mp m
    obtain ⟨m,z⟩ := mem_filter.mp m
    obtain ⟨r,_,_,e⟩ := h a m
    have := (e i r).resolve_left z
    exact ⟨r,le_of_not_gt t,by omega⟩
  have y : #D₀ + #D₁ = #C := card_filter_add_card_filter_not (s:=C) (fun a => a.2 ≤ 3)
  have r : #D₂ + #D₃ = #D₁ := card_filter_add_card_filter_not (s:=D₁) (fun a => a.2 < edge₀ i)
  omega


end NR15.Cliff
