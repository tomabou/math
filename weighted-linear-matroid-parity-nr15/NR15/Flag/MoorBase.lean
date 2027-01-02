import NR15.Flag.StationUnit
import NR15.Flag.Shelflet
import NR15.Flag.MenuPass

/-! Handoff between two adaptive subtrees. An address can name a
physical row already present at the left edge or first admitted at a
later step. The latter has kept its original contacts while dormant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} 
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
    {Q : Mix.Reg F N} {U : Set ℕ}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "test₀" => (((deck d,a),b),G)
local notation "public₀" => (Mix.call test₀ c)
local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "height₀" => (Prod.fst (Prod.snd d))
local notation "last₀" => (start₀ + len₀)
local notation "cols₀" => (Prod.fst (Mix.get a (!c)))


namespace Moor
variable {P R H V : Mix.Reg F N} {B₀ : Mix.Form F N}
    {α β : ℕ} {i₁ : Fin N} {v₀ : Fin N → F}
    {j₁ : Mem Bundle.Packet}

def current (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (A : ℕ → Node F N) (t : ℕ) :=
  Mix.localReg s uid (A t).chart (Node.list ∘ A) (Node.arms ∘ A) t

def incoming (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N) (o n : ℕ) : Mix.Reg F N :=
  fun c i v => ∃ t, o ≤ t ∧ t < n ∧
    ((D t).side c i v ∨ ∃ j ∈ (D t).start.dom, j ∉ (A t).chart.dom ∧ uid j = i ∧
      Beam.want s c j ∧ (D t).start.atRow j = v)

theorem divided (a₀ : o ≤ m) (b₀ : m ≤ n) :
    incoming s uid A D o n = incoming s uid A D o m ⊔ incoming s uid A D m n := by
  apply le_antisymm
  · rintro c i v ⟨t,h,k,y⟩
    exact (lt_or_ge t m).elim (fun b => .inl ⟨t,h,b,y⟩) (fun b => .inr ⟨t,b,k,y⟩)
  rintro c i v (⟨t,h,k,y⟩|⟨t,h,k,y⟩)
  · exact ⟨t,h,k.trans_le b₀,y⟩
  exact ⟨t,a₀.trans h,k,y⟩

variable (r₀ : Sequence s uid n A D)
include r₀

theorem admitted (a₀ : o ≤ n) (h : i₁ ∈ (A n).chart.dom)
    (w : i₁ ∉ (A o).chart.dom) :
    ∃ t, o ≤ t ∧ t < n ∧ i₁ ∈ (D t).start.dom ∧ i₁ ∉ (A t).chart.dom := by
  suffices u : ∀ m, o ≤ m → m ≤ n → i₁ ∈ (A m).chart.dom →
      ∃ t, o ≤ t ∧ t < m ∧ i₁ ∈ (D t).start.dom ∧ i₁ ∉ (A t).chart.dom from
    u n a₀ le_rfl h
  intro m b
  induction b with
  | refl => exact fun _ p => (w p).elim
  | @step m u ih =>
    intro l g
    by_cases b : i₁ ∈ (A m).chart.dom
    · obtain ⟨t,a,e,c⟩ := ih (Nat.le_of_succ_le l) b
      exact ⟨t,a,e.trans (Nat.lt_succ_self _),c⟩
    exact ⟨m,u,Nat.lt_succ_self _,(r₀.step _ l).phase.dom.symm ▸ g,b⟩

theorem included (a₀ : o ≤ n) :
    current s uid A o ≤ registry s uid n A D o := by
  rintro c i v (⟨j,h,rfl,g,rfl⟩|u)
  · have e := r₀.physical.destination a₀
    exact Or.inl ⟨j,e.1 h,rfl,g,((e.2 _ h).2).symm⟩
  exact .inr u

theorem stage (a₀ : o ≤ n) :
    direct s uid (A o).chart (A o) ≤ current s uid A o := by
  rintro c i v (l|⟨h,rfl⟩)
  · exact .inl l
  exact .inr ⟨saved_at (X:=Node.list ∘ A) (i:=o) le_rfl h,
    (r₀.flags c).archived (Y:=Node.arms ∘ A) (i:=o) a₀ (.inl ⟨rfl,h⟩)⟩

theorem before (a₀ : o ≤ n) :
    registry s uid n A D o ≤ current s uid A o ⊔ incoming s uid A D o n := by
  rintro c i v (⟨j,h,rfl,g,rfl⟩|u)
  · by_cases y : j ∈ (A o).chart.dom
    · exact .inl (.inl ⟨j,y,rfl,g,((r₀.physical.destination a₀).2 _ y).2⟩)
    have v : j ∈ (A n).chart.dom := (r₀.physical.final_size a₀) ▸ h
    obtain ⟨t,b,l,m,u⟩ := admitted r₀ a₀ v y
    exact .inr ⟨t,b,l,.inr ⟨j,m,u,rfl,g,(r₀.physical.dormant b l u m).symm⟩⟩
  exact .inl (.inr u)

end Moor
end NR15.Flag.Aux.Station.Menu

