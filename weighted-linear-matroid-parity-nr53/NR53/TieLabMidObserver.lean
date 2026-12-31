import NR53.TieLabMidImport
import NR53.TieLabMidPartialReplay
import NR53.TieLabLocalPairing
import NR53.TieLabPieceSigns
import NR53.TieLabRecovery
import NR53.TieLabRetieLicensed
import NR53.TieLabMidCutTickets
import NR53.TieLabRaiseBatch
import NR53.TieLabEconomyDirectory
import NR53.SparsePressReady

/-! Keep the exact top keys and the offered prices of the ordinary axes. -/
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

theorem detach [NeZero n] (l : (Repair.printed z).1.1 = n) (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (v : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r : readable n x = Uncut.change K M) :
    ∃ α, Imported τ α (evalAt n z.1.1.1.2) (Repair.printed z).2.1 x
      (Collect.extract (Roll.layer z)) M := by
  obtain ⟨α,Y,A₀,k⟩ := generate l e u v
  obtain ⟨H,h,b⟩ := k.full
  have y : shades n x = Branched.signs (shade n z) :=
    congrArg Branched.signs j
  refine ⟨α,compatible_layout k.pairs k.area,k.pairs,?_,k.size,tags_of v e k,Y,A₀,H,?_,k.dual,b,h.trans r.symm⟩
  · intro i d
    rw [f]
    rw [k.area] at d
    exact (original_base (u.valid i) (v.flat i d) i (currentPin n z i) _).symm
  rw [f,y]
  exact k.kept

theorem tags_strip (e : Fold.ByOwner.Compatible α β) (k : Tags α heads) :
    Tags β heads := by
  intro i h j
  rw [e.zone] at h
  rw [← k i h j]
  exact ⟨fun u => e.cross u,fun u => e.back u⟩

def removed (n : ℕ) (x : Tableau F) (κ : Replace.Packet F) :=
  Reduce.Peel.clean n x κ

def changeOf (τ : Reprice.Task (Ordinary.Name p S) n) (x : Tableau F) (κ : Replace.Packet F) :=
  Gauge.axesMap τ (Gauge.trim n κ x.2).2.1

/-! Peeling two-axis slips changes the raw basis and preserves the other prices. -/
section
open Wedge.Spin.Fold Branched.Reduce.Peel

set_option maxHeartbeats 1800000 in
theorem strip [NeZero n] (m : Imported τ α P heads x κ M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x)) :
    let y := removed n x κ
    let X := changeOf τ x κ
    Holds A w L J S (Branched.layout τ) d v l y.1 ∧
      (∃ β, Imported τ β P heads y.1 y.2 (Gauge.relabel M X)) ∧
      readable n y.1 = transport X (readable n x) ∧
      Reduce.Peel.Trace n κ y.2 ∧ Wide n y.2 ∧
      ∀ i : Fin n, |leafValues n y.1 i - leafValues n x i| + (spanAt y.2 i.val:ℤ) ≤ spanAt κ i.val := by
  obtain ⟨P₀,A₀,H,c,q,b,r⟩ := m.saved
  obtain ⟨xs,k,_,u,β,Q₀,t,j,_⟩ := Fold.ByOwner.forest c (Retie.sign_odd _)
  obtain ⟨γ,B,E,e,y,p₀,r₀⟩ := Fold.ByOwner.strip t (Retie.sign_odd _)
  have a₀ := j.trans e
  have u₀ : Branched.Aligned (Branched.layout τ) β :=
    ⟨j.zone.trans m.sites.zone,fun V => j.edge (m.sites.closed V)⟩
  have old := m.size.trans k.symm
  have g := Reduce.stack u old
  have h₀ := Reduce.Peel.gather (π:=leafValues n x) g (Layout.peers t u₀) (p₀:=x.2) (fun _ => rfl)
  obtain ⟨v₀,b₀⟩ := h.peeled tw u₀ t y p₀ r₀ r h₀
  have l₀ := Gauge.pair_slips t (τ:=τ) (Gauge.lift_respects j.toSimilar m.pairs)
  have c₀ := Reduce.Peel.gather (π:=leafValues n x) g l₀ (p₀:=x.2) (fun _ => rfl)
  have f : changeOf τ x κ = _ := Gauge.read_mix c₀.2.1
  have s₀ : mat B = Gauge.relabel M (changeOf τ x κ) := by
    rw [f];exact Gauge.new_map p₀ l₀ r₀ q
  refine ⟨v₀,⟨γ,⟨a₀.zone.trans m.sites.zone,fun V => a₀.edge (m.sites.closed V)⟩,
    Gauge.lift_respects a₀.toSimilar m.pairs,?_,h₀.1.1.trans y.length,tags_strip a₀ m.tags,
    Q₀,B,H,?_,s₀,fun i k d => b i k (a₀.cross d),b₀⟩,?_,⟨xs,⟨old,u⟩,h₀.1⟩,
    Reduce.Peel.wide h₀.1,?_⟩
  · rw [e.zone]
    intro i hi
    refine Eq.trans (m.other i (by rwa [← j.zone])) (Eq.trans ?_ (h₀.2.2 i).symm)
    rw [posted,no_change t.under hi,add_zero]
  · have k₀ := y.kept h₀.1.2
    rw [← funext h₀.2.2] at k₀
    exact k₀
  · refine b₀.symm.trans ?_
    rw [f,← r,r₀]
    exact (Gauge.raw_cut p₀ l₀ (B.trans (pairing H))).symm
  intro i
  change |(Gauge.trim n κ x.2).2.2 i.val - _| + _ ≤ _
  rw [Gauge.trim,h₀.2.2 i]
  exact (Gauge.spent g t h₀.1 y i).trans (Int.ofNat_le.mpr (Reduce.Peel.BySpan.packed _ _ _))

end

/-! The actual pin of each ordinary axis determines every incident top. -/
def Keyed (α : Spin.Structure (Fin n)) (g : Fin n → Fin n) :=
  ∀ i ∈ α.zone, ∀ j, α.together i j ↔ g i = g j

theorem keyed (t : Tags α (Repair.printed z).2.1) (v : Proper n z) :
    Keyed α (currentPin n z) := by
  intro i h j
  rw [t i h j,v i,v j,Fin.val_inj]

theorem Keyed.local (e : Keyed α g) : Contained g α :=
  fun i j h => (e i (Spin.Structure.member h).1 j).mp h

theorem Keyed.blank [NeZero n] (e : Keyed α g) (d : Internal g D) (b : Spin.Blank α H) :
    Spin.Blank α (rest D H) := by
  intro i j t
  change physical (rest D H) i j = 0
  rw [rest_table]
  by_contra c
  obtain ⟨k,m,x,y,f⟩ := transport_trace c
  have u := (Spin.Structure.member t).1
  have a := (e i u k).mpr (d _ _ x)
  have h := (Spin.Structure.member a).2
  exact f (b _ _ ((e k h m).mpr
    ((d _ _ x).symm.trans ((e.local _ _ t).trans (d _ _ y)))))

def silent (F : Type) [Field F] (n : ℕ) : Form F (Fin n → F) :=
  matrixForm Alt.zero

theorem silent_eq (i j : Fin n) :
    (silent F n).val (axis F i) (axis F j) = 0 := matrix_at Alt.zero i j

theorem silent_legal : Legal P Q (silent F n) :=
  fun _ _ h => (h (silent_eq _ _)).elim

theorem silent_blank : Spin.Blank α (silent F n) :=
  fun i j _ => silent_eq i j

/-! Move the unsolved exterior form past normalization using its precise dual transfer. -/
section
open Retie

theorem dual_of [NeZero n] (v : Pulls D M N) : dual M * D = dual N := by
  have b : (Matrix.toLin' Dᵀ).comp M = N := LinearMap.ext v
  have t := congrArg dual b
  rw [Gauge.dual_comp,Sparse.dual_shift] at t
  exact t

theorem silent_entry [NeZero n] (a : Spin A₀) (b : A₀ 1 = 1) :
    physical (forestForm (silent F n) A₀) = physical (form A₀) := by
  have y : physical (silent F n) = 0 := by
    ext i j
    exact silent_eq i j
  rw [realized _ a b,y,transport,Matrix.mul_zero,Matrix.zero_mul,add_zero]

set_option maxHeartbeats 720000 in
theorem rebind [NeZero n] {Z : FamilyOut F (Fin n)} {O : Form F (Fin n → F)}
    (a : Built false α π P (Branched.signs side) Y A₀)
    (b : Built true α π Q (Branched.signs side) Z B)
    (u : Keyed α g) (v : Retie.Between side P Q (mat A₀) (mat B) D)
    (k : forestForm O B = forestForm (silent F n) A₀)
    (m : Spin.Blank α O) (h : Spin.Blank α H) :
    Internal g D ∧ Spin.Blank α (O.plus (rest D H)) ∧
      physical (forestForm (O.plus (rest D H)) B) = physical (forestForm H A₀) := by
  have d := v.pull.recover (local_built b u.local)
    (mat_bij b.operator (vac_ne b.confined.one)).1 (local_built a u.local)
  refine ⟨d,?_,?_⟩
  · intro i j t
    change O.val _ _ + (rest D H).val _ _ = 0
    rw [m _ _ t,u.blank d h i j t,add_zero]
  have c := congrArg physical k
  rw [realized _ b.operator b.confined.one,silent_entry a.operator a.confined.one] at c
  rw [realized _ b.operator b.confined.one,realized _ a.operator a.confined.one,physical_sum,
    rest_table,moved_sum,← add_assoc,c,transport_comp,dual_of v.pull]

/-! Normalization supplies a full pairing and one change of basis internal to each group. -/
structure Replayed (α : Spin.Structure (Fin n)) (Q : Fin n → ℤ)
    (x : Tableau F) (κ : Replace.Packet F)
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  size : κ.1 = α.nodes
  other : ∀ i ∉ α.zone, Q i = leafValues n x i
  kept : ∃ Y, Kept (orderTag n κ).Known true 0 α (leafValues n x) Q (shades n x) Y A₀
  played : Restitch.Played (orderTag n κ) α.zone (leafValues n x)
  field : ∃ H, Spin.Blank α H ∧ physical (forestForm H A₀) = readable n x

theorem Replayed.raw [NeZero n] (z : Replayed α Q x κ A₀) : RawAt α A₀ (readable n x) := by
  obtain ⟨Y,e⟩ := z.kept
  obtain ⟨H,b,f⟩ := z.field
  rw [← f]
  exact rawAt e.taped.built b

set_option maxHeartbeats 920000 in
theorem normalize [NeZero n] (u : Imported τ α P heads x κ M)
    (t : Branched.Twin (Branched.layout τ) (shades n x)) (e : Keyed α g) :
    ∃ Q B D, Replayed α Q x (next n κ x.2) B ∧
      Retie.Between (readColors n x) P Q M (mat B) D ∧ Internal g D := by
  obtain ⟨Y,A₀,H,h,m,b,x₀⟩ := u.saved
  have s := Forest.uniform t u.sites.zone.subset u.sites.closed
  obtain ⟨q,Z,B,O,D,r,k,_,d,f,w,l⟩ := replay_part (color:=readColors n x) h u.size
    (fees:=x.2) (fun _ => rfl) s silent_legal silent_blank
  obtain ⟨a,c,j⟩ := rebind h.taped.built k.taped.built e r f d b
  rw [m] at r
  exact ⟨q,B,D,⟨u.size,fun i v => (w i v).trans (u.other i v),⟨Z,k⟩,l,_,c,j.trans x₀⟩,r,a⟩

/-! The priority rule on a retained partial forest uses its complete replayed pairing. -/
theorem Replayed.rules [NeZero n] (e : Replayed α Q x κ B)
    (u : d ≤ n) (v : shades n x = tones n d)
    (w : respects (Recording.label τ) α)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val) :
    ∃ bks, ∀ j < κ.1, Restitch.FollowsAt (page n d labels x.2 κ bks) n j := by
  obtain ⟨Y,k⟩ := e.kept
  obtain ⟨H,b,_⟩ := e.field
  rw [v] at k
  let y := page n d labels x.2 κ (memo n d κ (forestForm H B))
  let f := Function.Embedding.refl (Fin n)
  have s : Crop.Slots f (orderTag n κ) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have t := e.played.ordering (x:=y) s (fun i _ => ⟨i,rfl⟩) (fun i _ => rfl)
  have z := Retie.setup (τ:=τ) (y:=y) rfl u lab t.priority
  obtain ⟨γ,T',r,l,q,_⟩ := (open_memo (a:=d) (labels:=labels) (fees:=x.2) k e.size b).orient
    (Actual.paired k.taped.built w) (Retie.sign_odd _)
  refine ⟨memo n d κ (forestForm H B),?_⟩
  intro j h
  apply Restitch.all_rules z q (name_all l) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro _ c;omega) j (Nat.zero_le j)
  rw [zero_add,r.nodes,← e.size]
  exact h

/-! The masked job with silent exterior admits an actual empty exchange. -/
theorem Imported.prepared [NeZero n] (u : Imported τ α P heads x κ M)
    (t : Branched.Twin (Branched.layout τ) (shades n x)) :
    ∃ Y B, Postorder.Prepared (job n κ x.2) (Equiv.refl (Fin n)) false α
      (leafValues n x) P (shades n x) Y B (silent F n) [] [] := by
  obtain ⟨Y,B,_,k,_⟩ := u.saved
  have s := Forest.uniform t u.sites.zone.subset u.sites.closed
  refine ⟨Y,B,k,u.size,?_,Retie.sign_odd _,s,silent_legal,silent_blank,closed_empty _,.nil,
    fun i h => False.elim (List.not_mem_nil h),.nil,fun i h => False.elim (List.not_mem_nil h),
    by simp,?_⟩
  · refine ⟨fun _ => rfl,?_,?_⟩
    · intro i
      exact iff_of_false Bool.false_ne_true List.not_mem_nil
    intro i h
    exact False.elim (List.not_mem_nil h)
  intro x _
  funext i
  exact False.elim (List.not_mem_nil i.property)

end

/-! Ordered slots of the replay certify reuse across every compressed run. -/
section
open Retie Actual.Old

set_option maxHeartbeats 1100000 in
theorem Imported.licensed [NeZero n] (b : Imported τ α P heads x κ M)
    (t : Branched.Twin (Branched.layout τ) (shades n x))
    (e : Replayed α Q x (next n κ x.2) B) (u : d ≤ n) (v : shades n x = tones n d) :
    Restart.Licensed (job n κ x.2) (Equiv.refl (Fin n)) (shades n x) [] := by
  obtain ⟨Y,A₀,k⟩ := b.prepared t
  let names := padAxes (fun i => (Recording.label τ i).val) 0
  obtain ⟨g,l⟩ := e.rules u v b.pairs (labels:=names) (fun i => pad_axis _ _ i)
  let y := page n d names x.2 (next n κ x.2) g
  let f := Function.Embedding.refl (Fin n)
  have s : Crop.Slots f ((job n κ x.2).next (Equiv.refl (Fin n))) (Refill.tag y n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ t => t,
      fun _ _ _ => rfl⟩
  have c := Restitch.traced k s (fun i _ => ⟨i,rfl⟩) (by
    intro i _
    change tones n d i = Restitch.sideAt [] (shades n x) i
    rw [v]
    simp [Restitch.sideAt,onSide]) l
  refine ⟨_,_,_,_,_,_,_,_,k,?_⟩
  intro Y e cut len lag y w
  exact c.reuses k y (w.broad k y)

end

/-! The compressed run interpreter may operate directly on the lower part of the old forest. -/
section
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}

def slips (z : Cabinet F) := Collect.extract (Roll.layer z)

def prior (n : ℕ) (z : Cabinet F) (x : Tableau F) := removed n x (slips z)

def stageJob (n : ℕ) (x : Tableau F) (κ : Replace.Packet F) :=
  Retie.job n κ x.2

structure ReaderReady (n : ℕ) (z : Cabinet F) (x : Tableau F) (κ : Replace.Packet F) : Prop where
  ready : runsReady (deposit z)
  width : (Repair.printed z).1.1 = n
  economy : Economy n x.1.2.1 (stageJob n x κ).1
  valid : Pages.ValidInput x.1.2.1 (stageJob n x κ) []
  uses : Uses n (stageJob n x κ).1 z.2

theorem after_reader [NeZero n]
    (q : (Repair.printed z).1.1 = n) (u : runsReady (deposit z))
    (o : Organized (readColors n x) (slips z)) (b : d ≤ n)
    (s : shades n x = tones n d)
    (m : Imported τ α P heads (prior n z x).1 (prior n z x).2 M)
    (t : Branched.Twin (Branched.layout τ) (shades n x))
    (v : Replayed α Q (prior n z x).1
      (Retie.next n (prior n z x).2 (prior n z x).1.2) B)
    (p₀ : Reduce.Peel.Trace n (slips z) (prior n z x).2) :
    ReaderReady n z (prior n z x).1 (prior n z x).2 := by
  have a : Collect.Rapid.Good n (Roll.layer z) := by
    change Collect.Rapid.Good (Repair.printed z).1.1 (Roll.layer z) at u
    rwa [q] at u
  have f := Collect.Balance.keep a o p₀
  have r : Economy n x.1.2.1 (prior n z x).2 := economy_of_trace o p₀
  have w : Reduce.Peel.Padded n (slips z) := by
    have k := Reduce.Peel.initial_pad (deposit z)
    change Reduce.Peel.Padded (Repair.printed z).1.1 (slips z) at k
    rwa [q] at k
  exact ⟨u,q,⟨r.compact,r.distinct⟩,⟨m.licensed t v b s,r.compact,w.clean x⟩,f⟩

/-! Use the charged postorder job and the same numerical data layout as the ordinary observation. -/
def preparedBatch (n d p cap : ℕ) (v : Addr) (old newer : Mem Bool) (heads : Mem ℕ)
    (x : Tableau F) (κ : Replace.Packet F) : Raise.Batch F :=
  let y := stageJob n x κ
  (((n,d),p,cap),((v,old,newer,x.2),heads),x.1,y.refreshed,spansOf x.1.2.1 y)

def batch (n d p cap : ℕ) (v : Addr) (old newer : Mem Bool)
    (z : Cabinet F) (x : Tableau F) :=
  preparedBatch n d p cap v old newer (Repair.printed z).2.1 (prior n z x).1 (prior n z x).2

theorem ReaderReady.directory [NeZero n]
    (r₀ : ReaderReady n z x κ)
    (v₀ : Replayed α Q x (Retie.next n κ x.2) B) :
    let U := preparedBatch n d p cap v old newer heads x κ
    Directory n U.raw.2.1 U.run.file U.runs := by
  obtain ⟨Y,k⟩ := v₀.kept
  let y := stageJob n x κ
  let : NeZero y.width := (inferInstance : NeZero n)
  exact Economy.directory (x:=y) r₀.economy r₀.valid k v₀.size _ _ _

theorem row_bits (n : ℕ) (z : Cabinet F) :
    shade n z = rowBits n (Repair.printed z).1.2 := by
  funext i
  simp [shade,Hubs.side,rowBits]

theorem posted_colors (j : readColors n x = shade n z) (u : (Repair.printed z).1.2 = d) :
    shades n x = tones n d := by
  rw [row_bits,u] at j
  exact congrArg Branched.signs j

end

end NR53.Repair.Actual.Middle
