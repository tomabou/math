import NR15.Root.MarksSlots

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Marks
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

variable (a : ArmLine h ρ Q x l ι χ m s paint)
include a
local notation "prior" => Gate.tests (Prod.fst d₀)
local notation "pad" => Gate.size (Prod.fst d₀)
local notation "nextD" => add c paint (ι x) s d₀

def recent (d₀ d₁ : Diary F) := Ico (Gate.size d₀.1) (Gate.size d₁.1)

theorem recent_end (p : j ∈ recent d₀ (nextD)) :
    ∃ y ∈ Q, Gate.target (nextD).1 j = Display.tip ι χ y (tick c) := by
  obtain ⟨p,q⟩ := mem_Ico.mp p
  change j < (pad)+(s.1+1) at q
  by_cases z : j = (pad)
  · rw [z];exact ⟨x,a.arms.star.mem,base a⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : (pad)+1 ≤ j)
  have y : i < l.length := by rw [←a.names.1];omega
  exact ⟨_,((a.arms.all _).mp (List.getElem_mem y)).1,slot a y⟩

def idAt (d₀ : Diary F) (i : ℕ) := (Gate.target d₀.1 i).1.1

theorem recent_id :
    Set.InjOn (idAt (nextD)) (recent d₀ (nextD)) := by
  have split (j : ℕ) (p : j ∈ recent d₀ (nextD)) :
      (j = (pad) ∧ idAt (nextD) j = ι x) ∨
      ∃ i, ∃ r : i < l.length, j = (pad)+1+i ∧ idAt (nextD) j = ι l[i] := by
    obtain ⟨p,q⟩ := mem_Ico.mp p
    change j < (pad)+(s.1+1) at q
    by_cases z : j = (pad)
    · exact Or.inl ⟨z,by rw [idAt,z,base a];rfl⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : (pad)+1 ≤ j)
    have y : i < l.length := by rw [←a.names.1];omega
    exact Or.inr ⟨i,y,rfl,by rw [idAt,slot a y];rfl⟩
  have atArm (i : ℕ) (p : i < l.length) : l[i] ∈ Q ∧ l[i] ≠ x :=
    (a.arms.all _).mp (List.getElem_mem p)
  intro i p j q y
  rcases split i p with ⟨rfl,u⟩|⟨i,hi,rfl,u⟩ <;>
    rcases split j q with ⟨rfl,v⟩|⟨j,hj,rfl,v⟩ <;> replace y := u.symm.trans (y.trans v)
  · rfl
  · exact ((atArm j hj).2 (a.distinct (atArm j hj).1 a.arms.star.mem y.symm)).elim
  · exact ((atArm i hi).2 (a.distinct (atArm i hi).1 a.arms.star.mem y)).elim
  have d : l.Nodup := a.arms.order.imp (fun t => t.2)
  rw [d.getElem_inj_iff.mp (a.distinct (atArm i hi).1 (atArm j hj).1 y)]

theorem recent_black :
    ((recent d₀ (nextD)).filter (Gate.color (nextD).1 · = true)).card ≤ (dark χ Q).card := by
  rw [←card_image_iff.mpr ((recent_id a).mono (show
    (↑((recent d₀ (nextD)).filter (Gate.color (nextD).1 · = true)) : Set ℕ)
    ⊆ recent d₀ (nextD) from filter_subset ..))]
  apply le_trans _ (card_image_le (f:=ι))
  refine card_le_card ?_
  intro j p
  obtain ⟨i,w,rfl⟩ := mem_image.mp p
  obtain ⟨w,b⟩ := mem_filter.mp w
  obtain ⟨y,m,z⟩ := recent_end a w
  rw [Gate.color,z] at b
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨m,b⟩,by rw [idAt,z];rfl⟩

end NR15.Root.Marks
