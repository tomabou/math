import NR53.TieLabMidInputBoard
import NR53.TieLabRetiePack
import NR53.TieLabRaiseBatch
import NR53.TieLabSigns
import NR53.TieLabLocalPairing

/-! Combine the bound and the orientation with the exact table supplied to the solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F} {b : Bool}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}

theorem build_board [NeZero n]
    (q : (Repair.printed z).1.1 = n) (a : (Repair.printed z).1.2 = d)
    (u : runsReady (deposit z)) (o : Organized (readColors n x) (slips z))
    (b : d ≤ n) (j : readColors n x = shade n z)
    (m : Imported τ α P (Repair.printed z).2.1 (prior n z x).1 (prior n z x).2 M)
    (t : Branched.Twin (Branched.layout τ) (shades n x))
    (v₀ : Replayed α Q (prior n z x).1 (Retie.next n (prior n z x).2 (prior n z x).1.2) B)
    (p₀ : Reduce.Peel.Trace n (slips z) (prior n z x).2)
    (h : Holds A w L J S (Branched.layout τ) d v l (prior n z x).1) :
    ReaderReady n z (prior n z x).1 (prior n z x).2 ∧
      BoardReady τ A w L J l (batch n d p cap v old newer z x) α Q B := by
  have c := after_reader q u o b (posted_colors j a) m t v₀ p₀
  exact ⟨c,rfl,rfl,h,t,m.sites,c.directory v₀,m.tags,v₀⟩

theorem after_basis [NeZero n]
    (h : Retie.Between side P Q (Gauge.relabel M G) N D)
    (v : C = transport G (Uncut.change K M)) :
    C = Uncut.change (transport D K) N :=
  v.trans ((Gauge.relabel_chart G K M).symm.trans (h.pull.change K).symm)

/-! Ordinary extraction and normalization at one cut, including the singleton charges and the full basis change. -/
set_option maxHeartbeats 2000000 in
theorem slice [NeZero n]
    (q : (Repair.printed z).1.1 = n) (a : (Repair.printed z).1.2 = d)
    (e : Proper n z) (b : d ≤ n)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (c : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (ready : runsReady (deposit z)) (o : Organized (readColors n x) (slips z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x))
    (cap : ℕ) (old newer : Mem Bool) :
    let s := batch n d p cap v old newer z x
    ReaderReady n z (prior n z x).1 (prior n z x).2 ∧
      ∃ α Q B D, BoardReady τ A w L J l s α Q B ∧ Sliced τ z K M x s α Q B D := by
  obtain ⟨α,i⟩ := detach q e u c f j r₀
  obtain ⟨u₀,⟨β,m⟩,r,t,_,w₀⟩ := strip i h tw
  have k := keyed m.tags e
  obtain ⟨Q,B,D,v₀,y₀,int⟩ := normalize m tw k
  obtain ⟨u₂,p₀⟩ := build_board (cap:=cap) (old:=old) (newer:=newer)
    q a ready o b j m tw v₀ t u₀
  refine ⟨u₂,β,Q,B,D,p₀,k,j,?_,int,after_basis y₀ ?_,?_⟩
  · rw [← j]
    exact y₀
  · rw [r₀] at r
    exact r
  intro j
  change |_ - _| + (spanAt (Retie.next n (prior n z x).2 (prior n z x).1.2) j.val:ℤ) ≤ _
  rw [Retie.len]
  exact (w₀ j).trans (Int.ofNat_le.mpr (u.bound q e j))

/-! One exposed leg suffices to control both coordinates of every increased real pair. -/
def exposedPairs (s : Raise.Batch F) (a : Layout p S n) :=
  ∀ i : Fin p, s.input.inc i.val ≠ 0 → ∃ b,
    (heightSet n (members n s.heads (s.heads (a.leg (i,b)).val)) s.raw.2.1).card ≤ s.cap

theorem cell_members [NeZero n] (k : Keyed α g) (t : Tags α heads)
    (m : i ∈ α.zone) (lit : Mem Bool) :
    heightSet n (members n heads (heads i.val)) lit =
      Bands.rows (fun j => lit j.val) {j | g j = g i} := by
  ext j
  simp only [heightSet,mem_filter,mem_univ,true_and,Bands.in_rows,
    Set.mem_ofPred_eq]
  have z := (t i m j).symm.trans (k i m j)
  exact and_congr ((Forest.member_at j).trans (eq_comm.trans (z.trans eq_comm))) Iff.rfl

theorem BoardReady.siblings [NeZero n] (t : BoardReady τ A w L J l s α Q B)
    (i : Fin p) (b c : Bool) :
    s.heads ((Branched.layout τ).leg (i,b)).val =
      s.heads ((Branched.layout τ).leg (i,c)).val := by
  let a := Branched.layout τ
  let j := a.leg (i,b)
  have h : j ∈ α.zone := by rw [t.sites.zone];exact ⟨_,rfl⟩
  obtain ⟨_,e⟩ := t.tape.kept
  have q : α.together j j := (t.tags j h j).mpr rfl
  apply (t.tags j h _).mp
  have y := same_end t.sites e.taped.built i j
  change α.together j (a.leg (i,b)) at q
  cases b <;> cases c
  · exact q
  · exact y.mp q
  · exact y.mpr q
  · exact q

/-! The lower directory and singleton formulas meet the conditions of the ordinary solver. -/
section
open Substitute.Pool
namespace BoardReady

section
variable (t : BoardReady τ A w L J l s α Q B)

include t

theorem names : LegNames (Branched.layout τ) s.run.file.root s.run.mates := by
  change LegNames _ (s.input.fill s.pairs).1 (s.input.fill s.pairs).2.1
  rw [t.count]
  exact Raise.named t.holds.names

theorem rise (i : Fin n) : s.start.2 i.val ≤ s.run.start n i := by
  change s.input.fees i.val ≤ (s.input.fill s.pairs).2.2 i.val
  rw [t.count]
  exact Raise.rise t.holds.names i

theorem fixed (i : Fin n) (h : i ∉ α.zone) :
    s.start.2 i.val = s.run.start n i := by
  change s.input.fees i.val = (s.input.fill s.pairs).2.2 i.val
  rw [t.count]
  rw [t.sites.zone] at h
  exact (Raise.off_legs t.holds.names h le_rfl).symm

theorem light [NeZero n] (b : exposedPairs s (Branched.layout τ))
    (i : Fin n) (h : s.run.old n i ≠ s.run.start n i) :
    (heightSet n (members n s.heads (s.heads i.val)) s.raw.2.1).card ≤ s.cap := by
  change s.input.fees i.val ≠ (s.input.fill s.pairs).2.2 i.val at h
  rw [t.count] at h
  obtain ⟨u,m,c,rfl⟩ := Raise.changed_leg t.holds.names h
  have v := Raise.change_bit s.input u
  rw [ite_eq_left m] at v
  obtain ⟨a,y⟩ := b u (by omega)
  rw [t.siblings u c a]
  exact y

theorem direct : Flip.Encodes s.raw (readable n s.start) (readColors n s.start) := by
  obtain ⟨C,side,_,u,_⟩ := t.holds.form
  have z : readColors n s.start = side := funext u.color
  rw [z,same_board u]
  exact u

theorem rows : s.run.rows = s.rows := by
  obtain ⟨_,_,_,u,y⟩ := t.holds.form
  change (Bands.rowSet s.width s.raw.2.1).card = s.rows
  rw [t.width,← y,Fintype.card_subtype]
  apply congrArg Finset.card
  ext i
  simp only [Bands.rowSet,mem_filter,mem_univ,true_and]
  rw [show s.raw.2.1 i.val = _ from u.color i]

end

/-! Completely instantiate the local solver on the lower cut with its current physical pairing. -/
section
variable {c : Fin p → ℤ} (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
  (u : Observe J (chosen p s.input.old) (chosen p s.input.next))

include t u

theorem rates : Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n) := by
  change Rates _ _ _ _ (fun i => (s.input.fill s.pairs).2.2 i.val)
  rw [t.count]
  exact Raise.adjusted t.holds.names u t.holds.cost

theorem prepared [NeZero n] (m : exposedPairs s (Branched.layout τ)) :
    Review.Prepared s.run (Branched.layout τ) α (readable n s.start) (readColors n s.start) := by
  obtain ⟨Y,k⟩ := t.tape.kept
  exact ⟨t.directory,t.tags,t.sites,t.tape.size,⟨Q,Y,B,k,t.tape.raw⟩,t.direct,t.twin,t.names,
    ⟨h,J,s.newCost p c,L,t.rates u⟩,t.rise,t.light m⟩

end

end BoardReady
end

/-! Keep the motion and its two separate exterior forms, retaining only the interior inequalities. -/
section
variable {O R : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {σ init : Fin n → ℤ}

theorem joined [NeZero n] (d : Shifted a α β P Q σ A₀ A₁ G D O)
    (b : Spin.Blank α R) :
    let H' := O.plus (Forest.rest D R)
    Spin.Blank β H' ∧
      physical (forestForm H' A₁) = transport G (physical (forestForm R A₀)) := by
  refine ⟨?_,?_⟩
  · intro i j t
    change O.val _ _ + (Forest.rest D R).val _ _ = 0
    rw [d.blank i j t,d.move.cleared b i j t,add_zero]
  rw [realized _ d.target d.into.one,realized _ d.source d.earlier.one,physical_sum,
    rest_table,moved_sum,moved_sum,← add_assoc,d.raw,transport_comp,d.carry,transport_comp]

structure Joined (a : Layout p S n) (α β : Spin.Structure (Fin n)) (P Q σ π : Fin n → ℤ)
    (A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F))
    (κ' : Replace.Packet F) (op : Sparse.Diagonal F) : Prop where
  sites : Branched.Aligned a β
  same : β.uniform σ
  other : ∀ i ∉ β.zone, Q i = π i
  outside : ∀ i ∉ α.zone, P i = Q i
  count : κ'.1 = β.nodes
  kept : ∃ U, Kept (orderTag n κ').Known true 0 β π Q σ U A₁
  motion : Shifted a α β P Q σ A₀ A₁ G D O
  rows : ∀ i, Line op G i

theorem join_record [NeZero n] (g : Record a α A₀ P σ init κ 0 π κ' 0 κ'.1 op)
    (h : Branched.Aligned a α) (s : Branched.Twin a σ) (odd : ∀ i, σ i % 2 = 1)
    (external : ∀ i ∉ α.zone, P i = π i ∧ op i.val = (i.val,1,0)) :
    ∃ β Q A₁ G D O, Joined a α β P Q σ π A₀ A₁ G D O κ' op := by
  obtain ⟨β,U,A₁,Q,G,D,R,t,y,k,e,l⟩ := g.issued
  let W := fun i => if i ∈ α.zone then Q i else P i
  obtain ⟨t',u⟩ := y.renew (Q':=W) t odd (fun _ m => (ite_eq_left m).symm)
  have outside (i) (m : i ∉ α.zone) : P i = W i := (ite_eq_right m).symm
  have area := u.move.size.trans h.zone
  refine ⟨β,W,A₁,G,D,R,⟨area,e⟩,Forest.uniform s area.subset e,?_,outside,k.symm,
    ⟨U,t'⟩,u,?_⟩
  · rw [u.move.size]
    exact fun i m => (outside _ m).symm.trans (external _ m).1
  intro i
  by_cases m : i ∈ α.zone
  · exact l i m
  exact (Line.self (external _ m).2).unchanged
    (funext (fun _ => (u.localGauge.outer (.inl m)).symm))

end

/-! Record the completed lower run and its operation on the full raw matrix. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track

section
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}

structure Renewed (s : Raise.Batch F) (a : Layout p S n) (α β : Spin.Structure (Fin n))
    (Q P : Fin n → ℤ) (B A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F))
    (y : Raise.Done F) (op : Sparse.Diagonal F) : Prop where
  joined : Joined a α β Q P (shades n s.start) (leafValues n y.1) B A₁ G D O y.2.1 op
  chart : readable n y.1 = transport G (readable n s.start)
  stable : ∀ i ∉ α.zone, s.start.2 i.val = y.1.2 i.val
  span : ∀ i : Fin n, |y.1.2 i.val - s.run.start n i| + (spanAt y.2.1 i.val : ℤ)
    ≤ (spanAt s.tape i.val : ℤ)
  tint : y.1.1.2.1 = s.raw.2.1
  sound : Splice.Sound n y.2
  count : y.2.1.1 ≤ 10*n
  pages : y.2.2.1.1 ≤ 6*s.rows

theorem BoardReady.record [NeZero n] (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (u : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (m : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : Solves solver) :
    Record (Branched.layout τ) α B Q (shades n s.start) (s.run.start n) s.tape 0
      (leafValues n (s.done solver).1) (s.done solver).2.1 0 (s.done solver).2.1.1
      (Review.output solver s.run).2.2 := by
  have e := t.prepared u m
  have w := e.maps (solver:=solver)
  obtain ⟨Y,k⟩ := t.tape.kept
  have v := (e.partitioned issuer g).record issuer g w.1 k t.tape.raw t.sites.closed
    (Branched.sign_odd (readColors n s.start)) (fun i _ => t.rise i)
  have f : s.run.file.tape.1 = α.nodes := t.tape.size
  rw [offsetSize,zero_add,← f,w.2.2,w.2.1,Nat.sub_zero] at v
  exact v

end

/-! The prescribed lower solver yields a new basis with a compatible postorder. -/
section
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}

set_option maxHeartbeats 720000 in
theorem BoardReady.renewed [NeZero n] (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (u : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (m : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : Solves solver) :
    Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l (s.done solver).1 ∧
    ∃ β P A₁ G D O, Renewed s (Branched.layout τ) α β Q P B A₁ G D O
      (s.done solver) (Review.output solver s.run).2.2 := by
  have z := t.record u m issuer g
  have e := t.prepared u m
  have y (i) (b : i ∉ α.zone) :
      leafValues n (s.done solver).1 i = s.run.start n i := (e.free issuer g i b).1
  have h (i) (b : i ∉ α.zone) :
      s.start.2 i.val = (s.done solver).1.2 i.val := (t.fixed _ b).trans (y _ b).symm
  obtain ⟨β,P,A₁,G,D,O,k⟩ := join_record z t.sites t.twin (Branched.sign_odd _) (fun i b =>
    ⟨(t.tape.other i b).trans (h _ b),(e.free issuer g i b).2⟩)
  have x := board_correct t.direct k.rows t.twin k.motion.gauge
  have w := e.bounds issuer g
  rw [t.rows,e.width] at w
  obtain ⟨C,side,b,o,f⟩ := t.holds.form
  rw [← same_board o] at b
  have a : side = readColors n s.start := (funext o.color).symm
  rw [a] at f
  exact ⟨⟨t.holds.names,t.holds.mask,⟨_,_,k.motion.gauge.base b,x,f⟩,
    charged (t.rates u) t.sites z.fees y⟩,β,P,A₁,G,D,O,k,same_board x,h,
    z.duration_le t.tape.size y,rfl,e.sound issuer g,w.1,w.2⟩

end

end

/-! Pass from the dual row identity to the primal transport and recover color preservation. -/
section
open Retie
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}

theorem pull [NeZero n] (h : dual M * D = G * dual N) :
    Pulls D M (Gauge.relabel N G) := by
  intro x
  change Dᵀ *ᵥ M x = N (Gᵀ *ᵥ x)
  rw [← dual_apply M,Matrix.mulVec_mulVec,← Matrix.transpose_mul,h,
    Matrix.transpose_mul,← Matrix.mulVec_mulVec,dual_apply]

theorem Joined.between [NeZero n]
    (v : Joined a α β Q P (Branched.signs side) π B A₁ G D O κ op) :
    Retie.Between side Q P (Gauge.relabel (mat B) G) (mat A₁) D := by
  have d := v.motion
  refine ⟨?_,pull d.carry,d.move.total v.outside,?_⟩
  · have h : IsUnit (dual (mat A₁) * D) := by
      rw [d.carry]
      exact d.gauge.unit.mul (dual_unit (mat_bij d.source (vac_ne d.earlier.one)).1)
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at h
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact h.2
  intro i j e
  have h := d.move.signs i j e
  cases t : side i <;> cases u : side j <;> simp [Branched.signs,t,u] at h ⊢

theorem local_relabel (t : LocalMap g M) (e : Internal g G) :
    LocalMap g (Gauge.relabel M G) := by
  refine t.comp ?_
  intro i j u
  have z : (Matrix.toLin' Gᵀ) (axis F i) j = G i j := dot_axis (Gᵀ j) i
  exact (e i j (z ▸ u)).symm

end

end NR53.Repair.Actual.Middle
