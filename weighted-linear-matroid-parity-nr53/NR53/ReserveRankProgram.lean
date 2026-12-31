import NR53.ReserveRankAction
import NR53.ReserveArouse
import NR53.ReserveOfficeCost

/-! The outer interface consumes data arrays and the collision log. Binning, building the incidence index, and the complete counted loop all contribute to the cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}
variable {Cₐ : I → Rulebook F} {G₁ G₂ : I → Cursor F} {g₁ : X → Cursor F}
  {b₃ : X → Rulebook F}

abbrev Settings (F : Type) := Mem ℕ × Mem ℕ × Mem Bool × Mem ℕ × Shifts F
abbrev RankInput (F : Type) := Config F × Data F × Alarm.Record × Settings F

def rankRules (z : RankInput F) : Rulebook F :=
  ((z.1,groups z.2.1,z.2.2.1.1),z.2.2.2.2)

def rankStart (z : RankInput F) : Cursor F :=
  (((fun _ => false),(Reserve.initial z.2.1,seed z.1.2.1 z.2.2.1),Reserve.nil,
    (fun _ => false)),emptySides,emptyNames)

def Ran (z : RankInput F) (y : Cursor F) (t : ℕ) :=
  Sequence (rankRules z) (calendar z.1 z.2.2.2.1) (rankStart z) (z.1.2.2.1+1) y t

def passCost (z : RankInput F) (t : ℕ) := t+z.1.2.2.1+z.2.2.1.1+1

theorem paid_ran {z : I → RankInput F}
    (a : ∀ i, 1 ≤ (z i).1.2.2.2)
    (e : ∀ i, (z i).2.1.1.1 ≤ (z i).1.2.2.1)
    (f : ∀ i, Ran (z i) (G₁ i) (L i)) :
    Paid F z G₁ (fun i => (passCost (z i) (L i):ℝ)) := by
  let q := fun i => (passCost (z i) (L i):ℝ)
  have h : Budget q := fun i => by simp [q,passCost]; positivity
  have n (i : I) : ((z i).1.2.2.1:ℝ) ≤ q i := Nat.cast_le.mpr (by unfold passCost; omega)
  have b := Fixed.var (F:=F) (X:=RankInput F)
  have r := b.paid z h
  have g := paid_groups b.snd.fst h (x:=z) (fun i => (Nat.cast_le.mpr (e i)).trans (n i))
  have y := paid_seed b.fst.snd.fst b.snd.snd.fst h (x:=z) (fun i =>
    Nat.cast_le.mpr (by unfold passCost; omega))
  have m := paid_calendar r.fst r.snd.snd.snd.fst h n
  have d := (Fixed.bit (F:=F) (X:=RankInput F) false).empty
  have j := (fixed_initial b.snd.fst).paid z h
  have u := (d.paid z h).pair ((j.pair y).pair ((fixed_nil.pair d).paid z h))
  have v := u.pair ((fixed_emptySides.pair fixed_emptyNames).paid z h)
  have p := (r.fst.pair (g.pair r.snd.snd.fst.fst)).pair r.snd.snd.snd.snd
  have k := (b.fst.snd.snd.fst.inc (.num 1)).paid z h
  have step := paid_sequence (Cₐ:=fun i => rankRules (z i))
    (U:=fun i => calendar (z i).1 (z i).2.2.2.1) (G₁:=fun i => rankStart (z i))
    (N:=fun i => (z i).1.2.2.1+1) (L:=L) (G₂:=G₁) f a
  exact (((p.pair m).pair k).pair v).seq (step.mono fun i => by
    unfold q passCost
    exact_mod_cast (show L i + 1 ≤ L i + (z i).1.2.2.1 + (z i).2.2.1.1 + 1 by omega))

theorem rank_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (RankInput F) (Cursor F)) (C : ℕ),
    ∀ (z : RankInput F) (y : Cursor F) (t : ℕ), 1 ≤ z.1.2.2.2 →
      z.2.1.1.1 ≤ z.1.2.2.1 → Ran z y t →
      ∃! v : Cursor F × ℕ, Returns p z v.1 v.2 ∧ v.1 = y ∧ v.2 ≤ C*passCost z t := by
  let J := {u : RankInput F × Cursor F × ℕ // 1 ≤ u.1.1.2.2.2 ∧
    u.1.2.1.1.1 ≤ u.1.1.2.2.1 ∧ Ran u.1 u.2.1 u.2.2}
  obtain ⟨p,C,g⟩ := paid_ran (z:=fun i : J => i.val.1) (G₁:=fun i => i.val.2.1)
    (L:=fun i => i.val.2.2) (fun i => i.property.1) (fun i => i.property.2.1)
    (fun i => i.property.2.2)
  refine ⟨p,C,fun z y t a e f => ?_⟩
  have b := g ⟨(z,y,t),a,e,f⟩
  refine ⟨p.run z,⟨rfl,b.1,?_⟩,fun _ v => v.1.symm⟩
  exact_mod_cast (show ((p.run z).2:ℝ) ≤ C*(passCost z t:ℝ) from b.2)

end NR53.Reserve
