import NR15.Root.MdGrade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
section
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ q : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}

open NR15.Root.Slice NR15.Root.Tidy Matrix
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair.Actual.Forest NR53.Contacts.Remap
open NR53.Postorder.Split
variable {N H a R₀ M₀ P₀ Q₀ d₀ : ℕ}
  {D D₁ : Postorder.Split.Table} {p₀ p₁ : Mem ℕ}
  {V V₀ V₁ : Grid F} {r₁ : Fin z.width → Fin z.width}
local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))


open NR15.Root.Needles NR15.Tier.Track Finset
variable {s₀ l₀ e₀ : ℕ} {β : ℤ} {μ : Replace.Packet F}


open NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Front (Pile)
open NR53.Phys.Reader.Collect NR53.Branched.Rescan.Period NR15.Flag.Panel
open NR53.Branched.Restitch NR53.Postorder.Job

open NR15.Flag
variable {b : ℕ} {lit : Mem Bool} {f : Fin n → Fin n}
  {P' : FamilyOut F (Fin n)} {G' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


open NR15.Cedar NR15.Root.Labels NR15.Root.Weave
open NR53.Repair.Actual.Middle.Veil.Release
variable {Y : Set (Fin z.width)}

structure Flexible (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n)) (ρ : Fin n → Fin n)
    (δ : Fin n → Bool) (μ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (lit : Mem Bool) : Prop where
  strong : Strong d
  pair : Partners d.zone
  cpt : Bands.Compact n lit μ
  pad : Padded n μ
  sound : Splice.Sound n (μ,D,p₀)
  room : Space n N H a b M
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

variable (v₁ : Flexible z.width N H a b M₀ d ρ δ z.old D p₀ z.board.2.1)
  (v : Wave.Ready z true d r ρ π₀ τ δ T E M ∅ [])
include v₁ v

theorem Flexible.boundary :
    Wave.Eligible z (supplyAt z D p₀) (D.1+1) [] ∧
    Conditions z (supplyAt z D p₀) (D.1+1) [] N H (size H M₀ 0) (widthBound b M₀) ∧
    z.notes.1 + 1 ≤ H*H - Fintype.card {i // δ i = true} ∧
    Weave.Shadow δ z.old δ z.job.refreshed ∧
    Nearby δ z.job.refreshed z.notes ∧ Windowed δ z.job.refreshed z.notes := by
  have g := v.tape.clean.build
  have h₀ := g.good.sound.empty
  have y : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (M.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ d.zone E 1 := ⟨[],by simp,fun i => by simp,g.confined.one.symm⟩
  have k := packet (z:=z) v₁.sound
  have p (i : Fin z.width) : i ∈ ([] : List (Fin z.width)) ↔ i ∈ (∅ : Set (Fin z.width)) := by simp
  have t := qualify v v₁.strong.ripe v₁.pair h₀ y h ch (D:=D) (p₀:=p₀)
    (by rw [k];exact v₁.cpt) (by rw [k];exact v₁.pad)
    (by rw [k];exact v₁.sound) (Z:=[]) (by simp) p
  have sh := Labels.shadow v h₀ y h ch (Z₀:=[]) (by simp) p
  rw [show switched δ ([]++[]) = δ by funext i;simp [switched]] at sh
  have small := sparse t sh
  have win := windowed t sh
  have tint : Bands.colors z.width z.board.2.1 = δ := funext v.values.color
  rw [tint,k] at sh
  obtain ⟨_,_,_,_,height⟩ := Wave.capacity v h₀ y h ch
  have len := t.records (j:=2*z.height) le_rfl
  have a₀ := v₁.rows
  refine ⟨t,?_,by omega,sh,small,win⟩
  have dep : Relaxed z.width z.job.1 (Bands.colors z.width z.board.2.1) D
      (heavy z.width z.job.1 z.board.2.1 (Slice.sort N H (b+1))) (M₀*M₀) := by
    rw [k]
    exact unmarked_relaxed (by rw [tint]; exact v₁.tally)
  have logs : logFactor (D.1+1) ≤ 8*logFactor N := by
    have e := v₁.run
    have f := v₁.room.cols
    exact (logFactor_mono (by omega : D.1+1 ≤ N)).trans (by omega)
  exact shelter t dep v₁.room.cols (by omega) v₁.count logs v₁.room.depth
    (arithmetic v₁.room (by simp [widthBound]) (by omega))
    (by rw [v.pivots (Z:=[]) (fun i => by simp) (by simp)]
        exact arithmetic v₁.room (by simp [widthBound]) (by omega))


end
end NR15.Root.Pivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR15.Root.Pivot

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}

open NR15.Root.Slice NR15.Root.Tidy Matrix
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair.Actual.Forest NR53.Contacts.Remap
open NR53.Postorder.Split
variable {N H a R₀ M₀ P₀ Q₀ d₀ : ℕ}
  {D D₁ : Postorder.Split.Table} {p₀ p₁ : Mem ℕ}
  {V V₀ V₁ : Grid F} {r₁ : Fin z.width → Fin z.width}
local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))


open NR15.Root.Needles NR15.Tier.Track Finset
variable {s₀ l₀ e₀ : ℕ} {β : ℤ} {μ : Replace.Packet F}


open NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Front (Pile)
open NR53.Phys.Reader.Collect NR53.Branched.Rescan.Period NR15.Flag.Panel
open NR53.Branched.Restitch NR53.Postorder.Job

open NR15.Flag
variable {b : ℕ} {lit : Mem Bool} {f : Fin n → Fin n}
  {P' : FamilyOut F (Fin n)} {G' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


open NR15.Cedar NR15.Root.Labels NR15.Root.Weave
open NR53.Repair.Actual.Middle.Veil.Release
variable {Y : Set (Fin z.width)}


open NR15.Root.Slice

local notation "N'" => wide N H
local notation "H'" => tall H

structure Flex (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n)) (ρ : Fin n → Fin n)
    (δ : Fin n → Bool) (μ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (lit : Mem Bool) : Prop where
  strong : Strong d
  pair : Partners d.zone
  cpt : Bands.Compact n lit μ
  pad : Padded n μ
  sound : Splice.Sound n (μ,D,p₀)
  room : Limit n N H a b M
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

structure Travel (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n))
    (ρ : Fin n → Fin n) (π₀ : Fin n → ℤ) (δ : Fin n → Bool)
    (μ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) (lit : Mem Bool) : Prop
    where
  strong : Strong d
  pair : Partners d.zone
  rated : Weave.Rated n μ d.zone π₀
  cpt : Bands.Compact n lit μ
  pad : Padded n μ
  bound : Bound n δ μ D p₀
  close : Nearby δ μ D
  window : Windowed δ μ D
  room : Limit n N H a b M
  tint : Bands.colors n lit = δ
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

namespace Travel
variable (w₂ : Travel n N H a b M₀ γ f π χ μ D p₀ lit)
include w₂

theorem primary :
    Relaxed n μ (Bands.colors n lit) D (heavy n μ lit (sort N H (b+1))) (M₀*M₀) :=
  unmarked_relaxed (by rw [w₂.tint];exact w₂.tally)

theorem permit : Shell.Permit n N H a (b+1) M₀ μ D p₀ lit := by
  have h := w₂.room
  refine ⟨⟨?_,h.room,?_,w₂.count,h.big,h.active,h.small,h.width,w₂.primary⟩,?_,h.span,h.scale⟩
  · change Raw n (Bands.colors n lit) μ D p₀
    rw [w₂.tint]
    exact w₂.bound.toRaw
  · rw [Pivot.rows,w₂.tint]
    have := w₂.run
    omega
  rw [w₂.tint]
  exact w₂.window

theorem maid (k : Upper.Kept (orderTag n μ).Known true 0 γ f π p (signs χ) P' G')
    (l : μ.1 = γ.nodes) (g : γ.Lasting f (signs χ)) :
    Maid n N H a M₀ μ D p₀ lit := by
  have v := w₂.permit.toLayout
  refine ⟨{ v with bottom := le_rfl, depth := v.depth.mono (fun k _ => v.both k) },
    ?_,w₂.room.hinge,?_⟩
  · rw [w₂.tint]
    exact w₂.close
  rw [w₂.tint]
  exact ⟨γ,f,π,p,P',G',k,l,w₂.strong.ripe,w₂.leaves.deep g k⟩


end Travel

namespace Flex
variable (q : Flex n N H a b M₀ γ f χ μ D p₀ lit)
include q

theorem regular (h : 2*(M₀*M₀) ≤ H) :
    Flexible n N H a b M₀ γ f χ μ D p₀ lit :=
  ⟨q.strong,q.pair,q.cpt,q.pad,q.sound,q.room.regular h,
    q.leaves,q.tally,q.count,q.rows,q.run⟩

theorem inflated : Flexible n (N') (H') a b M₀ γ f χ μ D p₀ lit := by
  have h := q.room.grow
  have j := lt_of_lt_of_le (by decide : 0 < 2) q.room.big
  refine ⟨q.strong,q.pair,q.cpt,q.pad,q.sound,q.room.inflated,
    (anchored_raised j).mpr q.leaves,?_,q.count.trans h.1,q.rows.trans h.2,
    q.run.trans (Nat.sub_le_sub_right h.2 _)⟩
  rw [marked_raised j];exact q.tally

end Flex


end NR15.Root.Tilt

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Root.Tilt
open NR15.Root.Solo
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}

open NR15.Cedar NR15.Root.Labels NR53.Repair.Actual.Middle.Veil.Release
local notation "pv" => primer z D p₀
local notation "rv" => report (pv)


variable (v : Flex n N H a b₀ M₀ c ρ s z.old D p₀ z.board.2.1)
  (u : Shelf.Ok z c r ρ π τ s Q A₀ A)
include u v

open NR53.Repair.Actual.Middle
open NR15.Root.Needles
namespace Flex
theorem ready_count :
    (idle z).height ≤ 3 * Fintype.card {i // s i = true} := by
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  have g := d.tape.clean.build
  have h₀ := g.good.sound.empty
  have y : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (A.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ c.zone A₀ 1 := ⟨[],by simp,fun i => by simp,g.confined.one.symm⟩
  obtain ⟨_,_,_,_,h⟩ := Wave.capacity d h₀ y h ch
  exact h

theorem status :
    Prepared (idle z) (supplyAt (idle z) D p₀) (D.1+1) [] N H M₀ (size H M₀ 0) (widthBound b₀ M₀) ∧
    operate (pv) = (idle z).operand := by
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  have k := (v.inflated.boundary d).1
  have dep := v.room.hinge
  have cnt := v.rows
  have span := v.room.room
  have h := ready_count v u
  have r := v.run
  have s := Nat.le_mul_of_pos_right H v.room.active
  refine ⟨⟨⟨v.room.room,by omega,by omega,v.count,?_⟩,
    k,by unfold Pivot.size; rw [mul_assoc,Nat.zero_div];omega,
    fun l => ((v.regular l).boundary d).2.1⟩,?_⟩
  · exact (logFactor_mono (by omega : D.1+1 ≤ N)).trans (by omega)
  exact congrArg (fun j => (z.board.2.1,j)) (empty_job (x:=idle z) (d.pivots (Z:=[]) (fun i => by simp) (by simp)) rfl).symm

theorem height :
    (Prod.fst (Prod.snd (rv))).1+1 ≤ H*H - Fintype.card {i // s i = true} := by
  obtain ⟨p,t⟩ := status v u
  have y := p.eligible.records (j:=2*(idle z).height) le_rfl
  have h := ready_count v u
  have g := v.rows
  have b : report (pv) = shortOutput (idle z).operand := congrArg shortOutput t
  rw [b]
  change (idle z).notes.1 + 1 ≤ _
  omega


theorem travel (val : Weave.Rated n z.old c.zone π) :
    Travel n N H a b₀ M₀ c ρ π s z.old (Prod.fst (Prod.snd (rv)))
      (Prod.snd (Prod.snd (rv))) z.board.2.1 := by
  have h := height v u
  have t := u.width
  subst n
  have d := u.wave (v:=fun _ => false) (ω:=fun _ => false) (Δ:=∅) (W:=[])
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (Set.empty_subset _)
  obtain ⟨_,_,_,sh,_,win⟩ := v.inflated.boundary d
  obtain ⟨_,l,snd,cl⟩ := spare d v.strong.ripe val v.pair v.cpt v.pad v.sound
  have r : (idle z).job = renew z.width z.old z.fee := empty_job (x:=idle z) l rfl
  have blocks : (Prod.fst (Prod.snd (rv))).1+1 ≤ 100*Fintype.card {i // s i = true}+10 := by
    obtain ⟨p,t⟩ := status v u
    have y := p.eligible.records (j:=2*(idle z).height) le_rfl
    have h := ready_count v u
    have b : report (pv) = shortOutput (idle z).operand := congrArg shortOutput t
    rw [b]
    change (idle z).notes.1 + 1 ≤ _
    omega
  refine ⟨v.strong,v.pair,val,v.cpt,v.pad,?_,?_,?_,v.room,funext d.values.color,
      v.leaves,v.tally.map id le_rfl (Or.inr blocks),v.count,v.rows,h⟩
  · change Bound _ _ _ (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.1
      (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.2
    rw [← r]
    exact Needles.prepared d.tape v.strong.ripe d.length snd
  · change Nearby _ _ (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.1
    rw [← r]; exact cl
  change Windowed _ _ (shortOutput (z.board.2.1,renew z.width z.old z.fee)).2.1
  rw [← r]
  exact win.same (fun k h => (sh.2 _ (snd.blocks.room h)).area.symm)

omit u v in
theorem enabled (q : Flex n N H a b₀ M₀ c ρ s z.old D p₀ z.board.2.1)
    (p : Shelf.Ok z c r ρ π τ s Q A₀ A) :
    Enabled (primer z D p₀) N H b₀ M₀ := by
  obtain ⟨g,r⟩ := status q p
  exact ⟨idle z,r,rfl,p.width.trans_le ((Nat.le_add_right _ _).trans q.room.cols)
    ,q.count,q.run.trans (Nat.sub_le ..),g⟩
end Flex
end NR15.Root.Tilt
