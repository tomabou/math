import NR53.WideLabCircuitConfirmed

/-! Inside a stored cell, the aggregate transfer coincides with that cell's delayed map. All other real positions and every mandatory slot are fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}

section

def footprintAt (B : Base V n) (g : V) := (original n) '' B.area g

theorem apart (B : Base V n) (g h : V) (d : g ≠ h) :
    Disjoint (footprintAt B g) (footprintAt B h) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,p,rfl⟩ ⟨y,q,t⟩
  exact Set.disjoint_left.mp (B.apart _ _ d) p ((original n).injective t ▸ q)

theorem here (v : i ∈ B.area g) : original n i ∈ footprintAt B g := ⟨i,v,rfl⟩

structure CutList (l : List V) : Prop where
  nodup : l.Nodup
  all : ∀ g, g ∈ l

def middleStep (D : V → Act F n) (l : List V) :=
  Circuit.Part.series (reshuffle (original n) D) l

def formStep (D : V → Act F n) (l : List V) :=
  Circuit.Part.series (correctionAt (original n) D) l

def firstStep (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (l : List V) :=
  Circuit.Part.series (player (original n) U) l

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem local_middle (g : V) :
    Quiet (footprintAt B g) (reshuffle (original n) D g) :=
  (Quiet.middle (h₀.valid g) (fun _ v => here v)).1

theorem local_form (g : V) :
    Quiet (footprintAt B g) (correctionAt (original n) D g) :=
  (Quiet.middle (h₀.valid g) (fun _ v => here v)).2

theorem middle_axis (t : CutList l₀) (g : V) (v : i ∈ B.area g) :
    (middleStep D l₀).transfer (axis F (original n i)) =
      incl F (original n) ((D g).map (axis F i)) := by
  refine (Quiet.active h₀.local_middle (apart B) t.nodup (t.all g) (here v)).1.trans ?_
  change Circuit.extend (original n) (D g).map.toLinearMap (axis F (original n i)) = _
  rw [← incl_axis,extend_on];rfl

theorem unused {i : Fin (span n)} (f : ∀ g, i ∉ footprintAt B g) (l : List V) :
    (middleStep D l).transfer (axis F i) = axis F i ∧
    (formStep D l).contact.val (axis F i) = 0 :=
  ⟨(Quiet.idle_axis h₀.local_middle (l:=l) (fun g _ => f g)).1,
    (Quiet.idle_axis h₀.local_form (l:=l) (fun g _ => f g)).2⟩

end Closing

end

/-! The stored flag and strict contact determine the two sides for the intermediate congruence. -/
namespace Closing
variable (h₀ : Closing d e B D k σ H)

include h₀

theorem middle_side (g : V) (i j : Fin n) (z : (D g).map (axis F i) j ≠ 0) :
    stageColor d.screen B D (original n i) = stageColor d.screen B D (original n j) := by
  by_cases p : i = j
  · rw [p]
  have a : i ∈ B.area g := by
    by_contra f
    rw [(h₀.valid g).locality i f] at z
    simp [axis,Ne.symm p] at z
  have b : j ∈ B.area g := by
    by_contra f
    rw [(h₀.valid g).sparse j (mt (@(h₀.valid g).marks j) f)] at z
    simp [axis,Ne.symm p] at z
  have eq : hues B g j = hues B g i := ((h₀.valid g).order i j z).2
  rw [h₀.middle_color _ _ b,h₀.middle_color _ _ a] at eq
  unfold Branched.signs at eq
  cases x : stageColor d.screen B D (original n i) <;>
    cases y : stageColor d.screen B D (original n j) <;> simp [x,y] at eq ⊢

theorem form_side (g : V) :
    Graded (physical (D g).form) (stageColor d.screen B D ∘ original n) Bool.not := by
  intro i j z
  change (D g).form.val (axis F i) (axis F j) ≠ 0 at z
  have a : i ∈ B.area g := by
    by_contra f
    exact z (by rw [(h₀.valid g).zero i f,LinearMap.zero_apply])
  have b : j ∈ B.area g := by
    by_contra f
    exact z (by rw [(D g).form.skew,(h₀.valid g).zero j f,LinearMap.zero_apply,neg_zero])
  have eq : hues B g i + hues B g j = 0 := ((h₀.valid g).strict i j z).2
  rw [h₀.middle_color _ _ b,h₀.middle_color _ _ a] at eq
  unfold Branched.signs at eq
  cases x : stageColor d.screen B D (original n i) <;>
    cases y : stageColor d.screen B D (original n j) <;> simp [x,y] at eq ⊢

theorem middle_preserves (u : l₀.Nodup) :
    Preserves (middleStep D l₀) (stageColor d.screen B D) := by
  refine .series h₀.local_middle (apart B) u (fun g => ?_)
  exact .direct (f:=(D g).map.toLinearMap) (h₀.middle_side g) (fun _ _ p => (p rfl).elim)

theorem form_preserves (u : l₀.Nodup) :
    Preserves (formStep D l₀) (stageColor d.screen B D) := by
  refine .series h₀.local_form (apart B) u (fun g => ?_)
  refine ⟨pad_grade (fun _ => rfl) (h₀.form_side g),?_⟩
  intro i j p
  change axis F i j ≠ 0 at p
  have m : j = i := by by_contra f; simp [axis,f] at p
  rw [m]

end Closing

/-! A stored contact has support entirely in one extended cell. The two real labels identify that cell by the same owner at the entrance. -/
section

namespace Desk
variable (d : Desk F)

def share (i j : ℕ) :=
  decide (i < d.width) && decide (j < d.width) && d.marked i && d.marked j &&
    decide (d.item i = d.item j)

def due (o : Bool) (c : Flip.Board F) (i j : ℕ) :=
  if d.share i j then if o then Flip.cell c i j
    else value (d.log.leaf (d.item i)) d.log.pigment i j
  else 0

end Desk

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem shares (i j : Fin (span n)) :
    d.share i.val j.val = true ↔ ∃ g, i ∈ footprintAt B g ∧ j ∈ footprintAt B g := by
  simp only [Desk.share,Bool.and_eq_true,decide_eq_true_eq,h₀.width]
  constructor
  · rintro ⟨⟨⟨⟨l,t⟩,q⟩,w⟩,r⟩
    let a : Fin n := ⟨i.val,l⟩
    let b : Fin n := ⟨j.val,t⟩
    obtain ⟨g,u⟩ := (h₀.applies a).mp q
    obtain ⟨h,v⟩ := (h₀.applies b).mp w
    have m := B.injective (Fin.ext (((h₀.owned g a u).symm.trans r).trans (h₀.owned h b v)))
    exact ⟨g,⟨a,u,rfl⟩,⟨b,m.symm ▸ v,rfl⟩⟩
  rintro ⟨g,⟨i,v,rfl⟩,⟨j,w,rfl⟩⟩
  exact ⟨⟨⟨⟨i.isLt,j.isLt⟩,h₀.yes v⟩,h₀.yes w⟩,(h₀.owned g i v).trans
    (h₀.owned g j w).symm⟩

theorem ledger_value {b : Flip.Board F} {o : Bool}
    {pieces : V → Circuit.Part F (Fin (span n))}
    (m : ∀ g, Quiet (footprintAt B g) (pieces g))
    (t : CutList l₀)
    (a : ∀ g, ∀ i ∈ B.area g, ∀ j ∈ B.area g,
      (if o then Flip.cell b i.val j.val else
        value (d.log.leaf (B.axis g).val) d.log.pigment i.val j.val) =
        physical (pieces g).contact (original n i) (original n j))
    (i j : Fin (span n)) :
    d.due o b i.val j.val = physical (Circuit.Part.series pieces l₀).contact i j := by
  unfold Desk.due
  by_cases z : d.share i.val j.val = true
  · rw [ite_eq_left z]
    obtain ⟨g,⟨i,u,rfl⟩,⟨j,v,rfl⟩⟩ := (h₀.shares _ _).mp z
    have x := (Quiet.active m (apart B) t.nodup (t.all g) (here u)).2
    change (if o then Flip.cell b i.val j.val else
      value (d.log.leaf (d.item i.val)) d.log.pigment i.val j.val) =
      (Circuit.Part.series pieces l₀).contact.val (axis F (original n i)) (axis F (original n j))
    rw [h₀.owned g i u,x]
    exact a g _ u _ v
  rw [ite_eq_right z]
  change 0 = (Circuit.Part.series pieces l₀).contact.val (axis F i) (axis F j)
  by_cases y : ∃ g, i ∈ footprintAt B g
  · obtain ⟨g,h⟩ := y
    have r : j ∉ footprintAt B g := fun f => z ((h₀.shares _ _).mpr ⟨g,h,f⟩)
    rw [(Quiet.active m (apart B) t.nodup (t.all g) h).2,(pieces g).contact.skew,
      (m g).off j r,LinearMap.zero_apply,neg_zero]
  push Not at y
  rw [(Quiet.idle_axis m (l:=l₀) (fun g _ => y g)).2,LinearMap.zero_apply]

end Closing

end

/-! Look up the accumulated contact from the frozen local palette, then add the known visible entry. -/
theorem Closing.new_charges (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    (b : Flip.Board F) (i j : Fin (span n)) :
    d.due false b i.val j.val = physical (formStep D l₀).contact i j := by
  refine h₀.ledger_value h₀.local_form t ?_ i j
  intro g i u j v
  change value (d.log.leaf (B.axis g).val) d.log.pigment i.val j.val =
    (D g).form.val (Crop.take F (original n) (axis F (original n i)))
      (Crop.take F (original n) (axis F (original n j)))
  rw [take_axis,take_axis]
  exact (h₀.stored.localData g).block i u j v

theorem passive (l : List V) (D : V → Act F n) :
    (formStep D l).transfer = LinearMap.id :=
  Circuit.Part.passive (pieces:=correctionAt (original n) D) (fun _ => rfl) l

theorem linear_only (l : List V) (D : V → Act F n) :
    (middleStep D l).contact.val = 0 :=
  Circuit.Part.transport (pieces:=reshuffle (original n) D) (fun _ => rfl) l

def patchEntry (old : Bool) (a : (Desk F × Flip.Board F) × Flip.Board F) (i j : ℕ) :=
  a.1.1.due old a.1.2 i j + Flip.cell a.2 i j

def decorate (old : Bool) (a : (Desk F × Flip.Board F) × Flip.Board F) :=
  Circuit.paint (fun x : (Desk F × Flip.Board F) × Flip.Board F => x.2.1)
    (fun x => x.2.2.1) (patchEntry old) a

theorem decorated {o : Bool} {v : Flip.Board F} {c₀ : Fin (span n) → Bool}
    {U : Form F (Fin (span n) → F)} {Z : Form F (Fin (span n) → F)}
    (q : Flip.Encodes board (physical U) c₀)
    (p : Graded (physical Z) c₀ Bool.not)
    (f : ∀ i j : Fin (span n), physical Z i j = d.due o v i.val j.val + physical U i j) :
    Flip.Encodes (decorate o ((d,v),board)) (physical Z) c₀ := by
  let x := ((d,v),board)
  refine Circuit.colored (x:=x) (w:=fun y : (Desk F × Flip.Board F) × Flip.Board F => y.2.1)
    (c:=fun y => y.2.2.1) (h:=patchEntry o)
    q.size q.color ?_ p
  intro i j _
  change d.due o v i.val j.val + Flip.cell board i.val j.val = _
  rw [q.read,f]

end Ledger

end NR53.Wedge.Spin.Deferred
