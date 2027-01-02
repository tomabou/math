import NR15.Tier.GbStorm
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

variable {g : Cargo.Part F n} {side₀ : EntryData F}
variable {p m : ℕ} {S : Selection m} {J : Selection p} {B : Mat F m p}
  {t₁ : Branched.Layout p S n} {o : NR15.Chart.Marks F}
  {R : Set (Fin n)} {M : Form F (Fin n → F)}
  {e₀ : Reprice.Task (Ordinary.Name p S) n} {S₁ : Selection m} {u₂ : Addr}

def relabel (side₀ : EntryData F) : Addr := (side₀.1.1,side₀.2.2.1,side₀.1.2.2)

theorem named (v : Given e side₀ g) :
    Branched.Names (layout e) (relabel side₀) := by
  refine ⟨v.names.tip,?_,v.names.one⟩
  intro i
  change side₀.2.2.1 (side₀.1.1 i.val) = _
  rw [v.names.tip,v.initial]
  change (Recording.label e (e.fst (.inl i))).val = (e.snd (.inl i)).val
  simp [Recording.label]

theorem cover_live (h : Seats e₀ S₁ c s) (v : Branched.Names (layout e₀) u₂) (i : Fin n) :
    Branched.bits (covering n p u₂) i.val = true ↔ i ∈ c.zone := by
  have q (k : ℕ) (g : k < p) :
      Branched.diff p ((fun _ => true),fun _ => false) ((fun _ => false),fun _ => false) k = true := by
    rw [Branched.diff,tab_in _ _ g]
    rfl
  rw [h.cover]
  simp only [Branched.bits,covering,Branched.united,tab_in _ _ i.isLt,Bool.or_eq_true,scatter_spec]
  constructor
  · rintro ((⟨k,b,_,e⟩|⟨k,b,_,e⟩)|⟨k,b,_⟩)
    · exact ⟨(⟨k,b⟩,false),Fin.ext ((v.tip _).symm.trans e)⟩
    · rw [addr2,tab_in _ _ b] at e
      exact ⟨(⟨k,b⟩,true),Fin.ext ((v.other _).symm.trans e)⟩
    omega
  rintro ⟨⟨k,_|_⟩,rfl⟩
  · exact .inl (.inl ⟨_,k.isLt,q _ k.isLt,v.tip k⟩)
  exact .inl (.inr ⟨_,k.isLt,q _ k.isLt,by rw [addr2,tab_in _ _ k.isLt,v.other k]⟩)


theorem balance_restrict
    (h : NR15.Chart.Balance B J t₁ K)
    (leg : ∀ i, t₁.leg i ∈ R) (unit : ∀ j, t₁.unit j ∈ R)
    {G : Matrix (Fin n) (Fin n) F}
    (sub : ∀ i ∈ R, ∀ j ∈ R, G i j = K i j) :
    NR15.Chart.Balance B J t₁ G := by
  intro w z₀
  have eq (i : Fin n) (hi : i ∈ R) : (G *ᵥ w) i = (K *ᵥ w) i := by
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases b : j ∈ R
    · rw [sub i hi j b]
    rw [z₀ j (fun k e => b (e.symm ▸ leg k)) (fun k e => b (e.symm ▸ unit k)),mul_zero,mul_zero]
  have y : (G *ᵥ w) ∘ t₁.leg = (K *ᵥ w) ∘ t₁.leg := funext fun i => eq _ (leg i)
  have z : NR15.Chart.units t₁ (G *ᵥ w) = NR15.Chart.units t₁ (K *ᵥ w) := by
    funext i
    unfold NR15.Chart.units
    split
    · exact eq _ (unit _)
    rfl
  rw [y,z]
  exact h w z₀

theorem record_closed (h : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (ok : Shelf.Ok z₁ c r ρ (zeroAt R π) (zeroAt R τ) s Q A₀ (Nested.shut R A))
    (d : c.zone ⊆ R) (leg : ∀ i, t₁.leg i ∈ R) (unit : ∀ j, t₁.unit j ∈ R)
    (ch : NR15.Chart.Recorded B J t₁ z.1.1 o) :
    NR15.Chart.Recorded B J t₁ z₁.1.1 o := by
  obtain ⟨U,f,g⟩ := ch
  rw [same_board (x:=z.1.1) h.values] at g
  refine ⟨U,f,?_⟩
  rw [same_board (x:=z₁.1.1) ok.values]
  exact balance_restrict g leg unit fun i hi j hj => by
    rw [shut_square h.tape.clean.build d,ite_eq_left ⟨hi,hj⟩]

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

variable {g : Cargo.Part F n} {side₀ : EntryData F}
variable {p m : ℕ} {S : Selection m} {J : Selection p} {B : Mat F m p}
  {t₁ : Branched.Layout p S n} {o : NR15.Chart.Marks F}
  {R : Set (Fin n)} {M : Form F (Fin n → F)}
  {e₀ : Reprice.Task (Ordinary.Name p S) n} {S₁ : Selection m} {u₂ : Addr}

structure Withdraw (t : Stage F) (X : t.Snapshot) (S₀ : Selection t.rows)
    (e : Reprice.Task (Ordinary.Name t.pairs S₀) n) (g : Cargo.Part F n)
    (side₀ : EntryData F) (L : NR15.Port.Book F) (N H a b : ℕ) : Prop where
  ready : Cargo.Part.Ready g N H a b H
  access : Given e side₀ g
  seats : Seats e X.live g.shape g.bits
  entire : Entire g.shape
  scene : Scene t.array.matrix (markedCost t.charge X.marks) X.dual X.chosen
    ((layout e).restrict seats.sub) g.shape g.owner g.fees g.endFee
    (signs g.bits) g.offer g.op g.edge (LinearEquiv.refl _ _) g.fees
  record : NR15.Chart.Recorded t.array.matrix X.chosen ((layout e).restrict seats.sub)
    g.z.1.1 L.2.2.2
  snapshot : NR15.Port.view t L = X
  prepared : Snapshot.Prepared t.array.matrix t.charge X
  simple : X.dual.Simple X.live
  orient : ∀ i : Fin t.pairs, g.bits ((layout e).leg (i,false)) = true ↔ i ∈ X.chosen
  height : Fintype.card {i : Fin n // g.bits i = true} ≤ 2*t.rows
  width : n = 2*(t.pairs+S₀.card)

def disembark (n p N H a : ℕ) (x : Pivot.Scroller F) (side₀ : EntryData F)
    (L : NR15.Port.Book F) : NR15.Port.Data F :=
  ((relabel side₀,Branched.bits (covering n p side₀.1),
    rinse n p side₀.1 (unload N H a x)),L)

namespace Withdraw
variable (h : Withdraw t X S₀ e g side₀ L N H a b)
include h

theorem count :
    g.chart.1 ≤ 20000*span t*logFactor (span t)^3 := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _))
  have c₀ := Rank.concise g.chart g.bits g.shape ⟨_,_,_,_,_,h.ready.ok.tape⟩ h.ready.ok.length
    h.ready.tray.short
  have w := h.width
  have few : S₀.card ≤ t.rows := card_finset_fin_le _
  have pos := NeZero.pos n
  unfold Tier.Study.span
  omega

theorem levels :
    g.cuts.1 ≤ 20000*t.rows*logFactor (span t)^3 := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _))
  have q := h.ready.tray
  have cnt := h.height
  have raw : Slice.Raw n (Bands.colors n g.lit) g.chart g.cuts g.index := by
    rw [q.tint]
    exact q.bound.toRaw
  have rn := short_directory raw q.cpt (by rw [q.tint];exact q.window)
  rw [q.tint] at rn
  have := t.bounds.2.1
  omega

set_option maxHeartbeats 780000 in
theorem delivered :
    NR15.Port.Ready t X S₀ (disembark n t.pairs N H a g.actual side₀ L) := by
  let R := remaining g.shape g.bits
  let live := Branched.bits (covering n t.pairs side₀.1)
  let y := unload N H a g.actual
  let m := sealAt y.1 live
  have ok := unloaded h.ready
  have f : ∀ i : Fin n, live i.val = true ↔ i ∈ g.shape.zone :=
    cover_live h.seats h.access.names
  have inside : g.shape.zone ⊆ R := fun _ x => Or.inl x
  have on (i : Fin n) : m i.val = true ↔ i ∈ R := by
    unfold m
    rw [sealAt,tab_in _ _ (i.isLt.trans_eq ok.width.symm),Bool.or_eq_true,
      ok.values.color,f]
    rfl
  have y₁ := Pivot.chromatic ok inside on
  have s₁ := h.scene.shut (.base h.entire) inside h.seats.alive
  have clear : Clear g.shape (zeroAt R g.fees) g.bits (Nested.shut R g.edge) := by
    exact fun i u => ⟨by simp [zeroAt,R,u],shut_out u⟩
  have tr := h.ready.tray.toStored
  have rated : Weave.Rated n g.chart g.shape.zone (zeroAt R g.fees) :=
    fun x w v => tr.rated x w (fun i p => (v i p).trans (zeroAt_in (inside p)))
  have s₂ : Pivot.Stored n g.shape (zeroAt R g.fees) g.bits g.chart g.cuts g.index g.lit :=
    {tr with rated := rated}
  have p₂ : NR15.Port.Base t X S₀ (disembark n t.pairs N H a g.actual side₀ L) n e
      g.shape g.root g.owner (zeroAt R g.fees) (zeroAt R g.endFee) g.bits g.offer g.op
      (Nested.shut R g.edge) :=
    ⟨h.seats,h.entire,y₁,s₂,s₁,clear,named h.access,h.access.initial,f,h.snapshot,h.prepared,
      h.simple,h.orient,h.height,h.width,h.count,h.levels⟩
  refine ⟨n,‹NeZero n›,_,_,_,_,_,_,_,_,_,_,p₂,?_⟩
  exact record_closed h.ready.ok y₁ inside (fun i => inside (by
    rw [h.seats.cover]
    exact ⟨i,rfl⟩)) h.seats.alive h.record
end Withdraw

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

variable {g : Cargo.Part F n} {side₀ : EntryData F}
variable {p m : ℕ} {S : Selection m} {J : Selection p} {B : Mat F m p}
  {t₁ : Branched.Layout p S n} {o : NR15.Chart.Marks F}
  {R : Set (Fin n)} {M : Form F (Fin n → F)}
  {e₀ : Reprice.Task (Ordinary.Name p S) n} {S₁ : Selection m} {u₂ : Addr}
open NR15.Flag.StaticCost
variable {xs : ι → Pivot.Scroller F} {ps₀ : ι → ℕ}
  {sides : ι → EntryData F} {logs : ι → NR15.Port.Book F}

structure Unloading (n p N H a b : ℕ) (x : Pivot.Scroller F) : Prop where
  lines : Lines N H a x
  filed : Pivot.Filed x N H a b H
  names : p ≤ N
  columns : n ≤ N
  size : StaticCost.Shape N H H

theorem Withdraw.unloading (h : Withdraw t X S₀ e g side₀ L N H a b) :
    Unloading n t.pairs N H a b g.actual := by
  have q := h.ready.tray.room
  have y := q.room
  have z := h.width
  obtain ⟨l,f⟩ := unload_bill h.ready
  exact ⟨l,f,by omega,by omega,⟨q.active,by omega,q.active⟩⟩

abbrev BundleOut (F : Type) := ℕ × ℕ × ℕ × ℕ × Pivot.Scroller F

def request_out (u : BundleOut F) : Slice.Show F :=
  let x := u.2.2.2.2
  Slice.ticket x.1.width u.1 u.2.1 u.2.2.1 u.2.1 x.1.old x.2.1 x.2.2 x.1.board.2.1
    x.1.board.2.2 x.1.board.2.2

theorem fixed_request_out : Fixed F (request_out (F:=F)) := by circuit

theorem fixed_landed : Fixed F (fun v : BundleOut F × Grid F =>
    let x := v.1.2.2.2.2
    Pivot.wheel x.1 v.2 x.2.1 x.2.2) := by circuit

set_option maxHeartbeats 650000 in
theorem paid_unload
    (w : ∀ i, Lines (Ns i) (Hs i) (as₀ i) (xs i))
    (shape : ∀ i, StaticCost.Shape (Ns i) (Hs i) (Hs i)) (dt : 0 < δ) (bs : ι → ℕ) :
    Paid F (fun i => (Ns i,Hs i,as₀ i,bs i,xs i))
      (fun i => unload (Ns i) (Hs i) (as₀ i) (xs i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let X := fun i => (Ns i,Hs i,as₀ i,bs i,xs i)
  let T := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  have h (i) : StaticCost.cap δ (Ns i) (Hs i) (Hs i) 0 0 ≤ T i :=
    (shape i).envelope_base dt
  have l (i) : Slice.price δ (Ns i) (Hs i) (Hs i) ≤ T i :=
    ((shape i).bounds dt).road.trans (h i)
  have b : Budget T := fun i => ((shape i).bounds dt).one.trans (h i)
  have g := paid_unroll dt (fun i => (w i).1) (fun i => (w i).2) (fun i =>
    (xs i).1.board.2.2)
  have z := (fixed_request_out.paid X b).seq (g.mono l)
  exact (Paid.input.pair z).thenFixed fixed_landed b



theorem paid_cover
    (h : Budget T) (ns ps : ι → ℕ) (us : ι → Addr)
    (w : ∀ i, (ns i:ℝ) ≤ T i) (p : ∀ i, (ps i:ℝ) ≤ T i) :
    Paid F (fun i => (ns i,ps i,us i))
      (fun i => Branched.bits (covering (ns i) (ps i) (us i))) T := by
  have z : Fixed F (fun x : ℕ × ℕ × Addr => covering x.1 x.2.1 x.2.2) := by circuit
  exact (z.paid _ h).seq (Branched.paid_bits F _ h p (fun i => by
    change ((0:ℕ):ℝ) ≤ _
    simpa using le_trans (by norm_num : (0:ℝ) ≤ 1) (h i)) w)

set_option maxHeartbeats 600000 in
theorem paid_disembark
    (ok : ∀ i, Unloading (ns i) (ps₀ i) (Ns i) (Hs i) (as₀ i) (bs i) (xs i))
    (dt : 0 < δ) (sides : ι → EntryData F) (logs : ι → NR15.Port.Book F) :
    Paid F (fun i => (ns i,ps₀ i,Ns i,Hs i,as₀ i,bs i,xs i,sides i,logs i))
      (fun i => disembark (ns i) (ps₀ i) (Ns i) (Hs i) (as₀ i) (xs i) (sides i) (logs i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let T₀ := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  let X := fun i => (ns i,ps₀ i,Ns i,Hs i,as₀ i,bs i,xs i,sides i,logs i)
  have h (i) : soap (Ns i) (Hs i) ≤ T₀ i := soap_bound (ok i).size dt
  have b : Budget T₀ := fun i => soap_one.trans (h i)
  have y (i) : (Ns i:ℝ) ≤ T₀ i := soap_small.trans (h i)
  have r := Paid.input (F:=F) (a:=X) (T:=T₀)
  have v := r.snd.snd
  have j := v.snd.snd.snd.snd
  have l := j.snd.fst
  have q := r.fst.pair (r.snd.fst.pair l.fst)
  have f := q.seq (paid_cover b ns ps₀ (fun i => (sides i).1)
    (fun i => (Nat.cast_le.mpr (ok i).columns).trans (y i))
    (fun i => (Nat.cast_le.mpr (ok i).names).trans (y i)))
  have m := (v.fst.pair (v.snd.fst.pair (v.snd.snd.fst.pair (v.snd.snd.snd.fst.pair j.fst)))).seq
    (paid_unload (fun i => (ok i).lines) (fun i => (ok i).size) dt bs)
  have file (i) : Pivot.Filed (unload (Ns i) (Hs i) (as₀ i) (xs i))
      (Ns i) (Hs i) (as₀ i) (bs i) (Hs i) := (ok i).filed
  have z := (m.pair q).seq (paid_rinse file (fun i => (ok i).columns)
    (fun i => (ok i).names) h (fun i => (sides i).1))
  have ad := l.fst.fst.pair (l.snd.snd.fst.pair l.fst.snd.snd)
  exact (ad.pair (f.pair z)).pair j.snd.snd

end NR15.Root.Solo.Relaunch
end
