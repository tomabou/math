import NR53.CommonWidth

/-! Choose one capped search for a common move. Rule three requires the full list of widths. The empty mask needs neither search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {H : Type} [Fintype H] {D₀ : Skew.Family F (Fin n) (Ordinary.Name p S)}
  {R : Skew.Hubs D₀ H} {e : LocalAxes J S ≃ Fin m}
  {place : Ordinary.End p S → Fin n} {g : Fin n → Prop}
  {x : Front.PricedData F} {d : Mem ℕ}

variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Ordinary.Key F}

def awake (x : Request) := NR53.flagged x.1.1 x.2.2.2
def separate (x : Request) := (plan x).1.2

def admissible (z : CommonJob F) :=
  awake z.1 = true → separate z.1 = false → Threshold z (commonWidth z)

def made (z : CommonJob F) :=
  if awake z.1 then
    if separate z.1 then sendTrials z.1 z.2.1 z.2.2 else commonTree z
  else z.1.2.2.1

def forward (z : CommonJob F) : TreeData := (z.1.2.2.1.1,(made z).2)

theorem fixed_edge_count (z : CommonJob F) : (made z).1 = z.1.2.2.1.1 := by
  unfold made
  split
  · split <;> rfl
  · rfl

theorem forward_eq (z : CommonJob F) : forward z = made z :=
  Prod.ext (fixed_edge_count z).symm rfl

namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

omit [DecidableEq F] b in
theorem awake_iff :
    awake X = true ↔ 0 < S.card := by
  rw [awake,NR53.flagged_iff,card_pos]
  exact ⟨fun ⟨k,l,h⟩ => ⟨⟨k,l⟩,(v _).mp h⟩,fun ⟨i,h⟩ => ⟨i.val,i.isLt,(v i).mpr h⟩⟩

theorem works (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (endpoints : ∃ f, G.Maxima A W D J S f)
    (full : Completed A K ∅) (l : 0 < S.card) :
    admissible (X,key) ∧
    Instruction G A W D J S (readTree m (forward (X,key))) := by
  have s : separate X = true ↔ (G.nodes S).special S.card := b.special v
  have z : awake X = true := (awake_iff (a:=a) (p:=p) (t:=t) v).mpr l
  by_cases t₀ : separate X = true
  · refine ⟨fun _ a => False.elim (Bool.noConfusion (a.symm.trans t₀)),?_⟩
    have q : forward (X,key) = sendTrials X key.1 key.2 := by
      rw [forward_eq];exact (ite_eq_left z).trans (ite_eq_left t₀)
    change Instruction G A W D J S (readTree m (forward (X,key)))
    have y := b.using_key (a:=a) (key:=key) v u h endpoints full
    unfold readTree at y ⊢
    simp only [q]
    exact y
  have a₀ := b.commit_common v u h endpoints (mt s.mpr t₀)
  refine ⟨fun _ _ => a₀.1,?_⟩
  have q : forward (X,key) = commonTree (X,key) := by
    rw [forward_eq]; exact (ite_eq_left z).trans (ite_eq_right t₀)
  have y := a₀.2
  unfold readTree at y ⊢
  simp only [q]
  exact y

end ForSet

end NR53.Forest
