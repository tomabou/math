import NR53.TieLabSparseJourney
import NR53.TieLabObserveCommit
import NR53.DelayLoop

/-! Isolating the current interval provides a permitted launch as well as the next complete step of the same run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Sparse
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
open Wedge.Spin.Fold Branched.Reduce
variable {xs ys : List (Slip F (Fin n))} {z₀ : Reduce.Peel.State F}
  {γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {b₀ : Slip F (Fin n)} {l₀ : X}
  {G : Matrix (Fin n) (Fin n) F} {mp : Mem (ℕ × F × F)} {g : Fin n → Y}
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init π' p' : Fin n → ℤ} {κ' : Replace.Packet F}
  {G' : Matrix (Fin n) (Fin n) F} {fees' : Mem ℤ}
open Gauge Retie Observed Branched.Refill
variable {ι : Type*} {t : ι → ℝ} {n₀ a₀ : ι → ℕ}
  {vs : Fast.Ranges} {f : Fin n → F × F} {w : Mem F} {δ : ℝ}
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}
variable {vs' : Fast.Ranges} {op : Diagonal F}
local notation "u₀" => Old.replay τ y H
local notation "o₀" => cut (Prod.fst vs) k
local notation "b₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n y vs k

section
local notation "r₀" => request y vs c k n κ π vs' op

set_option maxHeartbeats 550000 in
theorem DataAt.accept (f₀ : DataAt τ y vs c init H) (e : k < vs.1.1)
    (d : Indexed n y.rows κ vs') (g : GaugeAt τ op G)
    (x₀ : Gauge.Run τ u₀ y.rows (rowBits n y.rows) init vs.1 k κ π p G) :
    ∃ z, Permitted n y.rows (r₀).dispatch z ∧
      extension τ u₀ y.rows init vs.1 k G z := by
  obtain ⟨β,D,M,v⟩ := (x₀.verified f₀.flow f₀.start).table
  have h := f₀.flow.interval e
  have t := (u₀).deadline o₀ b₀
  obtain ⟨bks,j,_⟩ := v.table.isolate h.formation (fun _ _ z => h.together z le_rfl) h.confine
    (labels:=canonical τ) (fees:=padAxes π 0)
    (c:=padAxes (D *ᵥ origin u₀ o₀ b₀ s₀) 0)
    (fun i => pad_axis _ _ i) (fun i => (pad_axis _ _ i).symm) (fun i => pad_axis _ _ i) t
  have r := journey e x₀ v j
  have w := permission j (f₀.display e d g v).depicts
    (v.rank (fun i => (pad_axis _ _ i).symm) (canonical τ)) v.table.rows d h.duration_positive
  rw [f₀.dispatch e d g v]
  exact ⟨_,w,r⟩

end

/-! The stored file and pair coefficients follow the scheduled mathematical run, including initialization. -/
section
open Phys.Uncut Phys.Uncut.Timeline.Track
variable {w₁ : Call F} {issuer : Issuer F} {work : Stage F} {e : ℕ}
  {req : Request F} {reqs : ι → Request F} {outs : ι → Stage F} {Z₀ : ι → Cabinet F}

structure Live (τ : Reprice.Task X n) (y : Refill.File F) (vs : Fast.Ranges)
    (init : Fin n → ℤ) (H : Form F (Fin n → F)) (k : ℕ) (w : Stage F) : Prop where
  current : ∃ κ π p G vs' op,
    Gauge.Run τ (Old.replay τ y H) y.rows (rowBits n y.rows) init vs.1 k κ π p G ∧
    Indexed n y.rows κ vs' ∧ GaugeAt τ op G ∧
    w = (mount n y.rows κ y.root π vs',op)

theorem start (y : Refill.File F) (vs : Fast.Ranges) (init : Fin n → ℤ)
    (H : Form F (Fin n → F)) (w : Adjacent τ labels) :
    Live τ y vs init H 0 (Observed.initial F n y.rows y.root init,pairInit F n labels) := by
  have r := Gauge.Run.start (τ:=τ) (u:=Old.replay τ y H) (a:=y.rows) (color:=rowBits n y.rows)
    (init:=init) (cuts:=vs.1)
  rw [first_resume,first_charges,first_turn] at r
  exact ⟨_,_,_,_,_,_,r,first_indexed _ _ _,gauge_start F w,rfl⟩

def returned (n a : ℕ) (r : Request F) (z : Cabinet F) : Stage F :=
  let w := Observed.step n a r.dispatch z
  (w.1,combine n r.op w.2)

structure CarriesOut (n a : ℕ) (r : Request F) (w : Stage F) : Prop where
  shape : Request.Ready n a r
  run : ∃ z, Permitted n a r.dispatch z ∧ w = returned n a r z

/-! Every call returns an index for the tape produced by that very call. No index or semantic state is supplied to the next step by an oracle. -/
theorem finished (issuer : Issuer F) (w : Permitted n a w₁ z) : Observed.Full n a (conclude z) := by
  obtain ⟨U,H,inst,D,R,P,A,root,C,M,x,b,q,y,v⟩ := w.ready
  obtain ⟨k,Q,_,t⟩ := Extra.brief_completed_counted issuer (Extra.root_padding w.padding) x b q y v
  exact w.report _ _ _ t

set_option maxHeartbeats 850000 in
theorem advance (issuer : Issuer F) (f₀ : DataAt τ y vs c init H)
    (v : Live τ y vs init H k work) (e : k < vs.1.1) :
    ∃ w, CarriesOut n y.rows ((((y,vs),c),k),work) w ∧ Live τ y vs init H (k+1) w := by
  obtain ⟨κ,π,p,G,vs',op,x,d,g,rfl⟩ := v.current
  obtain ⟨z,u,b⟩ := f₀.accept e d g x
  unfold extension at b
  obtain ⟨β,D,M,t⟩ := (b.verified f₀.flow f₀.start).table
  obtain ⟨_,j⟩ := t.clean
  exact ⟨_,⟨f₀.ready e d,z,u,rfl⟩,⟨_,_,_,_,_,_,b,(finished issuer u).indexed j,g.merge _,rfl⟩⟩

/-! Charge the rectangular passes, the wide motion and reconstruction, and each update of the two-entry inverses. -/
set_option maxHeartbeats 950000 in
theorem paced (v : Wide.Service issuer δ (Wide.price δ e) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2)
    (s : ∀ i, CarriesOut (n₀ i) (a₀ i) (reqs i) (outs i)) :
    Paced F reqs outs (fun i => tariff e (n₀ i) (a₀ i)) (fun i => logFactor (allot (n₀ i))) := by
  let T := fun i => tariff e (n₀ i) (a₀ i)
  let Q := fun i => logFactor (allot (n₀ i))
  choose Z w g using fun i => (s i).run
  have b : Budget T := fun i => (rate_pos _ _).trans (rate_le_tariff _ _ _)
  have l (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans ((rate_room _ _).trans (rate_le_tariff _ _ _))
  have y := Paced.input (F:=F) (a:=reqs) (T:=T) (Q:=Q)
  have x := ((Request.paid (fun i => (s i).shape)).mono
    (U:=T) (fun _ => rate_le_tariff ..)).paced Q
  have r := x.seq (Observed.commit v d u w)
  have n := y.fst.fst.snd.fst.fst.congr (fun i => congrArg Prod.fst (s i).shape.good)
  have p := (n.pair (y.snd.snd.pair r.snd)).thenPaid (paid_combine _ b l)
  exact (r.fst.pair p).congr (fun i => (g i).symm)

/-! The path cost is stated for an executable input with no dependent types or hidden pointers to old matrix data. -/
section

abbrev Input (F : Type) := Reference F × Mem ℕ × Mem ℤ

namespace Input

variable (p₀ : Input F)

abbrev file := p₀.1.1.1
abbrev spans := p₀.1.1.2
abbrev limit := p₀.spans.1.1

def entry (n a : ℕ) (x : Input F) : Stage F :=
  (Observed.initial F n a x.file.root (rawFee n x.2.2),pairInit F n x.2.1)

end Input

structure Trace (n a : ℕ) (x : Input F) (w : Stage F) : Prop where
  shape : Extent n a x.1.1
  size : x.1.2.1 = (n,a)
  path : ∃ f : ℕ → Stage F, f 0 = Input.entry n a x ∧ f x.limit = w ∧
    ∀ k < x.limit, CarriesOut n a ((x.1,k),f k) (f (k+1))

def volume (e n a : ℕ) := ((a:ℝ)+1)*tariff e n a

theorem volume_le (e n a : ℕ) : tariff e n a ≤ volume e n a :=
  le_mul_of_one_le_left (zero_le_one.trans ((rate_pos _ _).trans (rate_le_tariff _ _ _)))
    (by simp)

theorem amount_le (e n a : ℕ) : (n:ℝ)+1 ≤ volume e n a :=
  ((rate_room _ _).trans (rate_le_tariff _ _ _)).trans (volume_le _ _ _)

omit [NeZero n] in
theorem bound (x : Input F) (h : Trace n a x work) (e : ℕ) :
    ∑ _j ∈ Finset.range x.limit, tariff e n a ≤ 4*volume e n a := by
  have t : (x.limit:ℝ) ≤ 4*((a:ℝ)+1) := by
    have l : (x.limit:ℝ) ≤ (↑(4*a+2:ℕ):ℝ) := Nat.cast_le.mpr h.shape.blocks
    push_cast at l;linarith
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,volume,← mul_assoc]
  exact mul_le_mul_of_nonneg_right t
    (zero_le_one.trans ((rate_pos _ _).trans (rate_le_tariff _ _ _)))

end

/-! The loop is driven by the number of old intervals. Its initial state and every intermediate array are constructed explicitly. -/
section
variable {inputs : ι → Input F}

theorem pay_entry (s : ∀ i, Trace (n₀ i) (a₀ i) (inputs i) (outs i)) (e : ℕ) :
    Paid F inputs (fun i => Input.entry (n₀ i) (a₀ i) (inputs i))
      (fun i => volume e (n₀ i) (a₀ i)) := by
  let T := fun i => volume e (n₀ i) (a₀ i)
  have b : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (amount_le _ _ _)
  have l (i) : (n₀ i:ℝ) ≤ T i := (le_add_of_nonneg_right zero_le_one).trans (amount_le _ _ _)
  have y := Paid.input (F:=F) (a:=inputs) (T:=T)
  have m := y.fst.snd.fst.congr (fun i => (s i).size)
  have r := y.fst.fst.fst.snd
  have t := (m.fst.pair y.snd.snd).seq (Observed.pay_copy n₀ (fun i => (inputs i).2.2) b l)
  exact ((m.pair (r.pair t)).seq (Observed.paid_initial n₀ a₀
    (fun i => (inputs i).file.root) (fun i => rawFee (n₀ i) (inputs i).2.2) b l)).pair
    ((m.fst.pair y.snd.fst).seq (paid_pairInit _ _ b l))

set_option maxHeartbeats 1000000 in
theorem loop (v : Wide.Service issuer δ (Wide.price δ e) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2)
    (s : ∀ i, Trace (n₀ i) (a₀ i) (inputs i) (outs i)) :
    Paced F inputs outs (fun i => volume e (n₀ i) (a₀ i))
      (fun i => logFactor (allot (n₀ i))) := by
  let T := fun i => volume e (n₀ i) (a₀ i)
  let U := fun i (_ : ℕ) => tariff e (n₀ i) (a₀ i)
  let Q := fun i => logFactor (allot (n₀ i))
  let R := fun i => (inputs i).limit
  choose stages start stop step using fun i => (s i).path
  have b : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (amount_le _ _ _)
  have hr : Paced F inputs R T Q := Paced.input.fst.fst.snd.fst.fst
  have hi := ((pay_entry s e).congr (fun i => (start i).symm)).paced Q
  refine (Paced.amortized (U:=U) (s:=stages) b
    (fun _ _ _ => (rate_pos _ _).trans (rate_le_tariff _ _ _)) 4
    (fun i => by rw [Nat.cast_ofNat];exact bound _ (s i) e) hr hi ?_).congr stop
  let req : Tick R → Request F := fun j => (((inputs j.1).1,j.2.val),stages j.1 j.2.val)
  have p : ∀ j, CarriesOut (n₀ j.1) (a₀ j.1) (req j) (stages j.1 (j.2.val+1)) :=
    fun j => step j.1 _ j.2.isLt
  have x := Paced.input (F:=F)
    (a:=fun j : Tick R => ((inputs j.1,j.2.val),stages j.1 j.2.val))
    (T:=fun j => U j.1 j.2.val) (Q:=fun j => Q j.1)
  exact ((x.fst.fst.fst.pair x.fst.snd).pair x.snd).seq (paced v d u p)

end

/-! Construct a numerical path of the requested length with the scheduled invariant at its endpoint. -/
def problem (y : Refill.File F) (vs : Fast.Ranges) (c : Display F)
    (labels : Mem ℕ) (init : Fin n → ℤ) : Input F := (((y,vs),c),labels,padAxes init 0)

theorem begin_at (τ : Reprice.Task X n) (y : Refill.File F) (vs : Fast.Ranges)
    (c : Display F) (H : Form F (Fin n → F)) (init : Fin n → ℤ) (g : Adjacent τ labels) :
    Live τ y vs init H 0 (Input.entry n y.rows (problem y vs c labels init)) := by
  have t : rawFee n (padAxes init 0) = init := funext (fun i => pad_axis _ _ _)
  change Live _ _ _ _ _ _ (Observed.initial F n y.rows y.root
    (rawFee n (padAxes init 0)),pairInit F n labels)
  rw [t]
  exact start y vs init H g

theorem path (issuer : Issuer F) (f₀ : DataAt τ y vs c init H)
    (g : Adjacent τ labels) (r : m ≤ vs.1.1) :
    ∃ f : ℕ → Stage F, f 0 = Input.entry n y.rows (problem y vs c labels init) ∧
      (∀ k < m, CarriesOut n y.rows ((((y,vs),c),k),f k) (f (k+1))) ∧
      Live τ y vs init H m (f m) := by
  induction m with
  | zero =>
    exact ⟨fun _ => _,rfl,fun _ t => (Nat.not_lt_zero _ t).elim,begin_at _ _ _ _ _ _ g⟩
  | succ m ih =>
    obtain ⟨f,b,v,x⟩ := ih (Nat.le_of_succ_le r)
    obtain ⟨w,d,h⟩ := advance issuer f₀ x r
    refine ⟨Function.update f (m+1) w,?_,?_,?_⟩
    · rwa [Function.update_of_ne (Nat.succ_ne_zero _).symm]
    · intro i a
      rw [Function.update_of_ne (Nat.ne_of_lt a)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl | k
      · rw [Function.update_self];exact d
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ k))]
      exact v _ k
    rw [Function.update_self]
    exact h

theorem execute (issuer : Issuer F) (f₀ : DataAt τ y vs c init H)
    (g : Adjacent τ labels) :
    ∃ w, Trace n y.rows (problem y vs c labels init) w ∧ Live τ y vs init H vs.1.1 w := by
  obtain ⟨f,b,v,x⟩ := path issuer f₀ g le_rfl
  exact ⟨_,⟨f₀.extent,f₀.raw.size,f,b,rfl,v⟩,x⟩

/-! The executable loop returns the rebuilt full-contact file together with its compact coordinates. Every pair meets its new toll and its individual span bound. -/
structure ValidOutput (τ : Reprice.Task X n) (y : Refill.File F)
    (β : Spin.Structure (Fin n)) (p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (w : Stage F) : Prop where
  realizes : ∃ κ' π' p' G vs' op,
    Gauge.Restitched τ y β p init J C W κ' π' p' G ∧
    Indexed n y.rows κ' vs' ∧ GaugeAt τ op G ∧ w = (mount n y.rows κ' y.root π' vs',op)

theorem rebuild (issuer : Issuer F) (e : Old.Source τ y r β π p init J C W)
    (b : Extent n y.rows (y,vs)) (t : Fast.Good y vs) (l : y.root = canonical τ)
    (d : Displays y.rows J 0 c) (g : Adjacent τ labels) :
    ∃ w, Trace n y.rows (problem y vs c labels init) w ∧
      ValidOutput τ y β p init J C W w := by
  obtain ⟨H,s,f⟩ := dataAt e b t l d
  obtain ⟨w,h,u⟩ := execute issuer f g
  obtain ⟨_,_,_,_,_,_,z,q,j,y⟩ := u.current
  exact ⟨w,h,_,_,_,_,_,_,conclude_run s z,q,j,y⟩

end

end NR53.Repair.Actual.Sparse
