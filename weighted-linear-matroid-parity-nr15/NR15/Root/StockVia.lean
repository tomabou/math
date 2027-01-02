import NR15.Root.StockRoster

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

def between (v : View F) (y z : Answer) (j : ℕ) : Bool :=
  let i := label v j
  let a := currentTip v y j
  let b := currentTip v z j
  if kind v i = 0 then y.2.2 i && !z.2.2 i
  else decide (a ≠ b) &&
       (if j < total v then
         if kind v i = 1 then decide (a = 0)
         else decide (b = i+1)
        else decide (a = i+1))

def via (v : View F) (y z : Answer) := markers v (between v y z)

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.revise :
    Port.chosen id o a i = Port.chosen id o b i ↔ a i = b i := by
  by_cases h : o i = b i
  · have u : Port.chosen id o b i = 0 := ite_eq_left h
    rw [u,Port.chosen,← h]
    split <;> simp_all
    exact Ne.symm ‹_›
  rw [show Port.chosen id o b i = id (.inr ⟨i,b i⟩)+1 from ite_eq_right h,
    w.isChosen h]
  exact ⟨fun p => p.2.symm,fun e => ⟨fun t => h (t.trans e),e.symm⟩⟩

theorem Setup.between (a₀ : Returns id o a W (W \ U) l y₀)
    (b₀ : Returns id o b W (W \ (U ∪ Z)) l₁ y₁)
    (q : Z ⊆ W \ U) (r : Slots.Weak rank a b)
    (u : x ∈ Board.stock rank o o W) :
    Board.between v y₀ y₁ (slot v id x) = true ↔ x ∈ next o a b Z := by
  have p := w.foot u
  have h := plain_present w.first u
  simp only [Board.between,w.label_eq u,w.kind _ h]
  generalize hx : x = z at *
  clear hx
  revert z
  apply split_axis a
  · intro k u _ p
    have m : k ∈ W := p
    change (y₀.2.2 (id (.inl (.inl k))) && !y₁.2.2 (id (.inl (.inl k)))) = true ↔ _
    rw [Bool.and_eq_true, Bool.not_eq_true',Bool.eq_false_iff,ne_eq,a₀.live _ m,b₀.live _ m,next_unit]
    simp only [mem_sdiff,mem_union] at *
    have z := fun t => (mem_sdiff.mp (q (show k ∈ Z from t))).2
    tauto
  · intro i u p _
    change slot v id (hub I Y i) < total v at p
    rw [w.current a₀ u (i:=i) rfl,w.current b₀ u (i:=i) rfl,ite_eq_left p]
    change (decide (Port.chosen id o a i ≠ Port.chosen id o b i) &&
      decide (Port.chosen id o a i = 0)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,ne_eq,w.revise,next_hub]
    rw [Port.chosen]
    split <;> simp_all

  · intro c i u p h
    change slot v id (tip I c i) < total v at p
    rw [w.current a₀ u (i:=i) rfl,w.current b₀ u (i:=i) rfl,ite_eq_left p]
    change (decide (Port.chosen id o a i ≠ Port.chosen id o b i) &&
      decide (Port.chosen id o b i = id (.inr ⟨i,c i⟩)+1)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,ne_eq,w.revise,
      w.isChosen (show o i ≠ c i from h),next_tip]
    have m : o i ≠ c i := h
    grind
  intro c i u p h
  rw [w.current a₀ u (i:=i) rfl,w.current b₀ u (i:=i) rfl,
    ite_eq_right (show ¬slot v id (plug I c i) < total v by rw [slot_plug]; omega)]
  change (decide (Port.chosen id o a i ≠ Port.chosen id o b i) &&
    decide (Port.chosen id o a i = id (.inr ⟨i,c i⟩)+1)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,ne_eq,w.revise,
    w.isChosen (show o i ≠ c i from h),next_plug]

theorem Setup.via (a₀ : Returns id o a W (W \ U) l y₀)
    (b₀ : Returns id o b W (W \ (U ∪ Z)) l₁ y₁)
    (q : Z ⊆ W \ U) (r : Slots.Weak rank a b) :
    Pointed (slot v id) (next o a b Z) (Board.via v y₀ y₁) :=
  w.select ⟨(in_next r q).trans (world_sub.trans (w.stock a U)),fun _ h =>
    w.between a₀ b₀ q r h⟩

end NR15.Root.Board
