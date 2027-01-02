import NR15.Flag.RampBand
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

namespace Rack
open Mix
variable {B' : Mem (Mix.Reg F N)} {U' : Mem Ids × Mem Ids} {c : Bool}
    {ι : Type} {Z : ι → ℝ}

abbrev ListAt := Mem Ids × Mem Ids
abbrev Span := ListAt × ℕ × ℕ
def choose (U : ListAt) (c : Bool) := if c then U.2 else U.1
def atIds (U : ListAt) (i : ℕ) : Shelf := (U.1 i,U.2 i)
def batch (w : Span) (c : Bool) : Mix.Batch :=
  ((w.2.2,NR53.tab 0 w.2.2 (fun i => w.2.1+i)),choose w.1 c)
def unionAt (w : Span) : Shelf := (combine (batch w false),combine (batch w true))
def scope (B : Mem (Reg F N)) (o t : ℕ) : Reg F N :=
  fun c j v => ∃ i < t, B (o+i) c j v

theorem get_eq (c : Bool) (w : Span) :
    Mix.get (unionAt w) c = combine (batch w c) := by
  cases c <;> rfl

theorem orderly (w : Span) : Orderly (unionAt w) := by
  intro c
  rw [get_eq]
  exact combine_simple _

theorem both (c : Bool) (U : ListAt) (i : ℕ) :
    choose U c i = Mix.get (atIds U i) c := by
  cases c <;> rfl

theorem sized (c : Bool) (o t : ℕ) (U : ListAt) :
    Mix.tally (batch (U,o,t) c) = ∑ i ∈ range t, ((Mix.get (atIds U (o+i)) c).1+1) := by
  unfold Mix.tally
  apply sum_congr (by rfl)
  intro i h
  change (choose U c (NR53.tab 0 t _ i)).1 + 1 = _
  rw [tab_in _ _ (mem_range.mp h),both]

theorem lists (U : ListAt) (c : Bool) (o t j : ℕ) :
    member (unionAt (U,o,t)) c j ↔ ∃ i < t, member (atIds U (o+i)) c j := by
  rw [Mix.member,get_eq,mem_combine]
  constructor
  · rintro ⟨u,e,g⟩
    obtain ⟨i,h,rfl⟩ := mem_image.mp e
    change j ∈ Tile.names (choose U c (NR53.tab 0 t _ i)) at g
    rw [tab_in _ _ (show i < t from mem_range.mp h),both] at g
    exact ⟨i,mem_range.mp h,g⟩
  rintro ⟨i,h,m⟩
  exact ⟨o+i,mem_image.mpr ⟨i,mem_range.mpr h,tab_in _ _ h⟩,by
    change j ∈ Tile.names (choose U c (o+i))
    rw [both];exact m⟩

theorem records (h₀ : ∀ i < t, Records (atIds U' (o+i)) (B' (o+i))) :
    Records (unionAt (U',o,t)) (scope B' o t) := by
  intro c j
  rw [lists]
  constructor
  · rintro ⟨i,h,g⟩
    obtain ⟨v,l⟩ := (h₀ i h c j).mp g
    exact ⟨v,i,h,l⟩
  rintro ⟨v,i,h,g⟩
  exact ⟨i,h,(h₀ i h c j).mpr ⟨v,g⟩⟩

theorem scope_add (B : Mem (Reg F N)) (o t n : ℕ) :
    scope B o (t+n) = scope B o t ⊔ scope B (o+t) n := by
  apply le_antisymm
  · rintro c j v ⟨i,h,y⟩
    rcases lt_or_ge i t with m|m
    · exact .inl ⟨i,m,y⟩
    exact .inr ⟨i-t,by omega,by rwa [show o+t+(i-t)=o+i by omega]⟩
  rintro c j v (⟨i,h,y⟩|⟨i,h,y⟩)
  · exact ⟨i,by omega,y⟩
  exact ⟨t+i,by omega,by rwa [← Nat.add_assoc]⟩

theorem scope_one (B : Mem (Reg F N)) (o : ℕ) :
    scope B o 1 = B o := by
  funext c j v
  simp [scope]

structure BatchBound (p : Level.Sound N x) (q : Fold.Slot x) (U : ListAt) (o t : ℕ) : Prop where
  small : ∀ i < t, ∀ c, (Mix.get (atIds U (o+i)) c).1+1 ≤ 6*Ridge.allot p q c (o+i)

theorem BatchBound.price (w : BatchBound p q U' o t) (c : Bool) :
    Mix.tally (batch (U',o,t) c) ≤ 6*band p q c o t := by
  rw [sized,band,Debt.use,mul_sum]
  exact sum_le_sum fun i h => w.small i (mem_range.mp h) c

theorem BatchBound.size (w : BatchBound p q U' o t) (c : Bool) :
    (Mix.get (unionAt (U',o,t)) c).1 ≤ 6*band p q c o t := by
  rw [get_eq]
  exact (combine_le _).trans (w.price c)

end Rack
end NR15.Flag.Aux.Ramp
