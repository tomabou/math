import NR15.Flag.MZRotate
import NR15.Flag.MZThaw
import NR15.Root.MdLamps
import NR15.Tier.EeStorm
import NR15.Tier.FaStorm
import NR15.Tier.FbStorm
import NR15.Tier.FcStorm
import NR15.Tier.FeStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {L : NR15.Port.Book F}


def convertedAt (n m : ℕ) (l w : Mem ℕ) (u : NR15.Port.Data F) (z : Shelf F) (p₁ : Mem ℕ) :
    NR15.Port.Data F :=
  ((Macro.Migrate.address n m l w u.1.1,Macro.Migrate.badge n l u.1.2.1,
    z,u.1.2.2.2.1,p₁),u.2)

set_option maxHeartbeats 650000 in
theorem move_base
    (h : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (v : Code σ l w) (fr : UpperFrame σ.toEmbedding c ξ)
    (tr : Crop.Tracks σ.toEmbedding A₀ E)
    (ok : Shelf.Ok z₁ ξ (turn σ r) (turn σ ρ) (π ∘ σ) (τ ∘ σ) (s ∘ σ) P E
        (A.pull (incl F σ.toEmbedding)))
    (st : Pivot.Stored n ξ (π ∘ σ) (s ∘ σ) z₁.old u.1.2.2.2.1 p₁ z₁.board.2.1)
    (len : z₁.old.1 = u.1.2.2.1.old.1) :
    NR15.Port.Base t X S₀ (convertedAt n t.rows l w u z₁ p₁) n (Macro.Migrate.shift σ e)
      ξ (turn σ r) (turn σ ρ) (π ∘ σ) (τ ∘ σ) (s ∘ σ) P E (A.pull (incl F σ.toEmbedding)) := by
  have shift₀ := Nested.Cycle.seats h.seats fr
  have count : t.pairs ≤ n := by rw [h.width]; omega
  have access := v.access (r:=t.rows) fr count (permit_base h)
  have sync : Crop.Tracks σ.toEmbedding (LinearEquiv.refl F (Ext F (Fin n → F)))
      (LinearEquiv.refl F (Ext F (Fin n → F))) := fun _ => rfl
  refine ⟨shift₀,fun i x => h.entire _ (fr.hidden.mp x),ok,st,?_,clear_over fr h.clear,
    access.names,access.initial,?_,h.snapshot,h.prepared,h.simple,?_,?_,h.width,
    len.trans_le h.count,h.levels⟩
  · exact Nested.Cycle.scene h.scene ok.tape.clean.build fr tr sync
  · intro i
    change Macro.Migrate.badge n l u.1.2.1 i.val = true ↔ _
    rw [Macro.Migrate.badge,tab_in _ _ i.isLt,v.direct,h.real]
    exact fr.full.mem.symm
  · intro i
    change s (σ (σ.symm ((layout e).leg (i,false)))) = true ↔ _
    rw [σ.apply_symm_apply,h.orient]
  exact le_trans (le_of_eq (Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl)))) h.height

theorem move_chart
    (h : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (v : Code σ l w) (q : s ∘ σ = rowBits n d)
    (c₀ : NR15.Chart.Recorded t.array.matrix X.chosen ((layout e).restrict h.seats.sub)
      u.1.2.2.1.1.1 u.2.2.2.2) (η : Replace.Packet F) :
    NR15.Chart.Recorded t.array.matrix X.chosen
      ((layout (Macro.Migrate.shift σ e)).restrict h.seats.sub)
      (Macro.Migrate.shelf n d l w u.1.2.2.1 η).1.1 u.2.2.2.2 :=
  chart_along (σ:=σ) (z₁:=Macro.Migrate.shelf n d l w u.1.2.2.1 η)
    (t₂:=(layout (Macro.Migrate.shift σ e)).restrict h.seats.sub) h.shelf
    (v.table (η:=η) q h.shelf.values) (fun _ => rfl) (fun _ => rfl) c₀

end NR15.Root.Solo.Relaunch

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {L : NR15.Port.Book F}


def ink (n : ℕ) (u : NR15.Port.Data F) := black n u.1.2.2.1.board.2.1

def ferry (n : ℕ) (u : NR15.Port.Data F) : Seed F :=
  seed n (ink n u).2.1 (ink n u).2.2 u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.2.2

def convertPort (n m : ℕ) (u : NR15.Port.Data F) :=
  let i := ink n u
  let j := ferry n u
  convertedAt n m i.2.1 i.2.2 u (Macro.Migrate.shelf n i.1 i.2.1 i.2.2 u.1.2.2.1 j.transform) j.rewrite

def Launchable (t : Stage F) (X : t.Snapshot) (S₀ : Selection t.rows) (n d : ℕ) [NeZero n]
    (v : NR15.Port.Data F) :=
  ∃ (e : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)),
    ∃ h : NR15.Port.Base t X S₀ v n e c r ρ π τ (rowBits n d) Q A₀ A,
      NR15.Port.Ordered v ∧ NR15.Chart.Recorded t.array.matrix X.chosen
        ((layout e).restrict h.seats.sub) v.1.2.2.1.1.1 v.2.2.2.2

set_option maxHeartbeats 800000 in
theorem convert_order
    (h : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (c₀ : NR15.Chart.Recorded t.array.matrix X.chosen ((layout e).restrict h.seats.sub)
      u.1.2.2.1.1.1 u.2.2.2.2)
    (sorted : NR15.Port.Ordered u) (mono : NR15.Port.Monochrome u)
    (ok : Shelf.Seen u.1.2.2.1 V c r ρ π τ s Q A₀ A) :
    Launchable t X S₀ n (ink n u).1 (convertPort n t.rows u) := by
  let m := u.1.2.2.1.board.2.1
  let σ := ordered n m
  let j := ferry n u
  have b := black_code n m
  have f : s ∘ σ = rowBits n (ink n u).1 := by
    rw [← show Bands.colors n m = s from funext h.shelf.values.color]
    exact black_tint _ _
  have x : Macro.Migrate.Trace n s u.1.2.2.1.old j.transform σ u.1.2.2.2.1 u.1.2.2.2.2 j.rewrite :=
    seed_trace b h.stored.bound
  have pad : Padded n j.transform := seed_pad j (NeZero.pos n)
  obtain ⟨ξ,P,E,fr,tr,_,o,_⟩ := bring b f x h.shelf ok
  have orig := old_order h mono
  have st := stored_over h.shelf h.stored orig x rfl pad fr o
  have y := move_base h b fr tr o st x.count
  have s₁ := old_sorted h.shelf (sorted_base sorted h.shelf.width) orig x
  have has : NR15.Port.Base t X S₀ (convertPort n t.rows u) n (Macro.Migrate.shift σ e)
      ξ (turn σ r) (turn σ ρ) (π ∘ σ) (τ ∘ σ) (rowBits n (ink n u).1) P E
      (A.pull (incl F σ.toEmbedding)) := by
    rw [← f]; exact y
  exact ⟨_,_,_,_,_,_,_,_,_,has,s₁,move_chart h b f c₀ j.transform⟩

end NR15.Root.Solo.Relaunch

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {L : NR15.Port.Book F}


def wagon (n m : ℕ) (u : NR15.Port.Data F) (i : ℕ × Mem ℕ × Mem ℕ) : Rig F × Side F :=
  let x := u.1.2.2
  (rig n i.1 i.2.1 i.2.2 x.1 x.2.1 x.2.2 x.1.board.2.2 x.1.board.2.2,
   Macro.Migrate.side m u.1.1 (fun _ => 0) u.1.1.2.1 u.1.2.1)

theorem hauled {m : ℕ} :
    let o := Macro.Migrate.forward (wagon n m u (ink n u))
    convertPort n m u = ((o.2.1,o.2.2.2.2,o.1.1),u.2) := by
  rfl

def enroll (n m N H a : ℕ) (u : NR15.Port.Data F) :=
  let v := convertPort n m u
  ((ink n u).1,launch_base N H a v,sidesAt v)

structure Clearance (n m N H a : ℕ) (u : NR15.Port.Data F) : Prop where
  fit : Macro.Migrate.Fits (wagon n m u (ink n u)).1 N H
  size : m ≤ N
  span : n ≤ N
  bill : StaticCost.Shape N H H
  lines : Lines N H a (convertPort n m u).1.2.2

def Enrolled (t : Stage F) (X : t.Snapshot) (S₀ : Selection t.rows) (n N H a b : ℕ)
    [NeZero n] (u : NR15.Port.Data F) :=
  let v := convertPort n t.rows u
  let y := enroll n t.rows N H a u
  ∃ (e : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)),
    ∃ h : NR15.Port.Base t X S₀ v n e c r ρ π τ (rowBits n y.1) Q A₀ A,
      NR15.Chart.Recorded t.array.matrix X.chosen ((layout e).restrict h.seats.sub)
        v.1.2.2.1.1.1 u.2.2.2.2 ∧
      let g := dock N H a v c r ρ π τ (rowBits n y.1) Q A₀ A
      Given e y.2.2 g ∧ Cargo.Part.Ready g N H a b H ∧
        NR15.Canopy.Sorted n g.chart ∧ g.actual = y.2.1

theorem wagon_fits
    (h : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (room : Tilt.Limit n N H a b H)
    (wide : 13*(n+1) ≤ N) (rows : 10000*(t.rows+1) ≤ H*H) :
    Macro.Migrate.Fits (wagon n t.rows u (ink n u)).1 N H := by
  have d₀ : (ink n u).1 = Fintype.card {i : Fin n // s i = true} := by
    have f : Bands.colors n u.1.2.2.1.board.2.1 = s := funext h.shelf.values.color
    rw [← f,Fintype.card_subtype]
    exact black_count _ _
  have d₁ : Fintype.card {i : Fin n // s i = true} ≤ n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have x := airy h room (by omega) rows
  have count := Rank.concise u.1.2.2.1.old s c ⟨_,_,_,_,_,h.shelf.tape⟩ h.shelf.length h.stored.short
  have pos := NeZero.pos n
  have rn := x.run.trans (Nat.sub_le ..)
  have width := h.height
  exact ⟨show u.1.2.2.1.old.1 ≤ 10*n by omega,wide,rn,d₀.le.trans d₁,
    show (ink n u).1 ≤ H*H by omega⟩

set_option maxHeartbeats 900000 in
theorem enrolled
    (h : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (c₀ : NR15.Chart.Recorded t.array.matrix X.chosen ((layout e).restrict h.seats.sub)
      u.1.2.2.1.1.1 u.2.2.2.2)
    (sorted : NR15.Port.Ordered u) (mono : NR15.Port.Monochrome u)
    (room : Tilt.Limit n N H a b H)
    (wide : 13*(n+1) ≤ N) (rows : 10000*(t.rows+1) ≤ H*H) :
    Clearance n t.rows N H a u ∧ Enrolled t X S₀ n N H a b u := by
  have old := opening h sorted room (by omega) rows
  obtain ⟨e',c',r',ρ',π',τ',Q',E',A',h',sorted',c₁⟩ :=
    convert_order h c₀ sorted mono (seen_packed old.2.1)
  obtain ⟨ln,ok,ordered,eq⟩ := opening h' sorted' room (by omega) rows
  have lim := room.room
  have pos := room.active
  exact ⟨⟨wagon_fits h room wide rows,by omega,by omega,⟨pos,by omega,pos⟩,ln⟩,
    e',c',r',ρ',π',τ',Q',E',A',h',c₁,permit_base h',ok,ordered,eq⟩

end NR15.Root.Solo.Relaunch
end
