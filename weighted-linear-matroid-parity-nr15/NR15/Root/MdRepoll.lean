import NR15.Root.MdQuietMode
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

structure Starter (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n)) (ρ : Fin n → Fin n)
    (δ : Fin n → Bool) (μ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (lit : Mem Bool) : Prop where
  strong : Strong d
  pair : Partners d.zone
  cpt : Bands.Compact n lit μ
  pad : Padded n μ
  short : Coat.Short δ μ
  sound : Splice.Sound n (μ,D,p₀)
  room : Space n N H a b M
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

def replaceTape (z : Wave F) : Shelf F :=
  ((z.1.1,z.job.refreshed),z.owner,z.cut)

variable (v₁ : Starter z.width N H a b M₀ d ρ δ z.old D p₀ z.board.2.1)
  (v : Wave.Ready z true d r ρ π₀ τ δ T E M ∅ [])
include v₁ v

theorem Starter.boundary :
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

theorem Starter.note_budget :
    z.notes.1+1 ≤ 100*Fintype.card {i // δ i = true}+10 := by
  have g := v.tape.clean.build
  have h₀ := g.good.sound.empty
  have y : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (M.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ d.zone E 1 := ⟨[],by simp,fun i => by simp,g.confined.one.symm⟩
  obtain ⟨_,_,_,_,height⟩ := Wave.capacity v h₀ y h ch
  have count := (v₁.boundary v).1.records (j:=2*z.height) le_rfl
  omega

set_option maxHeartbeats 1600000 in
theorem Starter.active
    (pre : Initial (firstAt z) z.width (clean z.width (firstAt z) Y))
    (scope : ∀ i ∉ d.zone, r i = i) :
    ∃ q Q' E' C',
      Shelf.Ok (replaceTape z) d r ρ π₀ q δ Q' E' C' ∧
      Tray z.width N H a b M₀ d ρ π₀ δ z.job.refreshed z.notes z.mapAt z.board.2.1 ∧
      (∀ i ∉ d.zone, q i = τ i) ∧
      forestForm C' E' = forestForm M E ∧
      Pivot.Same z.width z.old z.job.refreshed (fun i => i ∈ Y) z.board.2.1 z.board.2.1 ∧
      Weave.Shadow δ z.old δ z.job.refreshed := by
  obtain ⟨t,_,len,sh,small,win⟩ := v₁.boundary v
  have u := v.tape.clean.build
  have a₀ := u.good.sound.empty
  have y : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (M.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ d.zone E 1 := ⟨[],by simp,fun i => by simp,u.confined.one.symm⟩
  obtain ⟨r',φ,Z,q,Q',E',C',B',g,e,_⟩ := v.act a₀ y h ch
  have nil : Z = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun i q => ((g.reversal.mask ch i).mp q).2)
  subst Z
  have pl := Pivot.played v g (g.reversal.mask ch)
  have w := e.tape
  have prev := remain v pre w (rated e.tape e.length pl) (fun i => congrFun e.fees i) sh
  have law := e.display
  have eq := inactive ⟨v.tape.clean,v.direct,v.openAt⟩ g.reversal
  rw [twist_empty,show switched δ ([]++[]) = δ by funext i;simp [switched]] at w
  rw [twist_empty,show switched δ ([]++[]) = δ by funext i;simp [switched]] at law
  rw [twist_empty] at pl
  have r₀ := hidden_kept w (fun i h => hidden_same g.reversal.changes h)
  have f : Shelf.Ok (replaceTape z) d r ρ π₀ q δ Q' E' C' := by
    refine ⟨rfl,r₀,e.length,v.uniform,law.legal,law.cross,?_,v.fees,v.names,v.virtual,
      v.fixed,v.labels,v.leaves,v.lasting,scope⟩
    rw [eq]
    exact v.values
  have k := packet (z:=z) v₁.sound
  have comp := compression f v₁.pair (of_played pl) (v₁.strong.full r₀ e.length) v₁.strong.ripe
  refine ⟨q,Q',E',C',f,⟨⟨v₁.strong,v₁.pair,rated r₀ e.length pl,comp,
    Pivot.padded z.job ?_,sh.short v₁.short,Needles.prepared r₀ v₁.strong.ripe e.length
      (publish t),small,win⟩,v₁.room,funext v.values.color,v₁.leaves,sh.relaxed v₁.tally le_rfl (v₁.note_budget v),
      v₁.count,v₁.rows,len⟩,?_,eq,prev,sh⟩
  · rw [k];exact v₁.pad
  intro i h
  exact (g.outside i h).trans (twist_empty τ ▸ rfl)


theorem Starter.silent (val : Weave.Rated z.width z.old d.zone π₀) :
    Tray z.width N H a b M₀ d ρ π₀ δ z.old z.notes z.mapAt z.board.2.1 := by
  obtain ⟨t,_,len,sh,_,win⟩ := v₁.boundary v
  obtain ⟨_,_,snd,cl⟩ := spare v v₁.strong.ripe val v₁.pair v₁.cpt v₁.pad v₁.sound
  refine ⟨⟨v₁.strong,v₁.pair,val,v₁.cpt,v₁.pad,v₁.short,
    Needles.prepared v.tape v₁.strong.ripe v.length snd,cl,?_⟩,v₁.room,funext v.values.color,
      v₁.leaves,v₁.tally.map id le_rfl (Or.inr (v₁.note_budget v)),v₁.count,v₁.rows,len⟩
  exact win.same (fun k h => (sh.2 _ (snd.blocks.room h)).area.symm)

end
end NR15.Root.Pivot
