import NR53.TieLabSparseRead

/-! A common rate covers a pass over either list, the old directory cache, and any single matrix operation. -/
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

section
variable {Z₀ : Type} {w₀ : ι → Z₀} {y₀ : ι → Refill.File F} {vs₀ : ι → Fast.Ranges}
  {h₀ : ι → Bool} {m₀ : ι → ℕ} {c₀ : ι → Display F} {op₀ : ι → Diagonal F}
  {ctx : ι → Handle F} {input : ι → Fast.Input F}

def allowance (n a : ℕ) := 20*Observed.rate n a

theorem area_le (n a : ℕ) : areaCost n a ≤ allowance n a := by
  unfold areaCost allowance Observed.rate
  rw [← sub_nonneg];ring_nf;positivity

theorem enough (n a : ℕ) : 1 ≤ allowance n a :=
  (area_room _ _).1.trans (area_le _ _)

theorem count_le (n a : ℕ) {m : ℕ} (l : m ≤ 4*a+2) :
    (m:ℝ)*areaCost n a ≤ allowance n a :=
  (pass_room n a m l).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (zero_le_one.trans (Observed.rate_pos _ _)))

structure Extent (n a : ℕ) (x : Fast.Input F) : Prop where
  width : x.1.width = n
  count : x.1.count ≤ 10*n
  blocks : x.2.1.1 ≤ 4*a+2

theorem Extent.timing {x : Fast.Input F} (u : Extent n a x) :
    Fast.timing x ≤ allowance n a := by
  have b := u.blocks
  have c := u.count
  rw [Fast.timing,Fast.visit,u.width]
  refine le_trans (b:= (↑(10*n:ℕ):ℝ)+((↑(4*a+2:ℕ):ℝ)+1)*((n:ℝ)+1)) (by gcongr) ?_
  unfold allowance Observed.rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

def Fits (n a : ι → ℕ) (x : ι → Display F) := ∀ i, (x i).1 = (n i,a i)

theorem lift_pass (s : ∀ i, Extent (n₀ i) (a₀ i) (input i))
    (w : Fits n₀ a₀ c₀) (l : ∀ i, m₀ i ≤ (input i).2.1.1)
    (z : Paid F w₀ input (fun i => allowance (n₀ i) (a₀ i)))
    (h : Paid F w₀ h₀ (fun i => allowance (n₀ i) (a₀ i)))
    (m : Paid F w₀ m₀ (fun i => allowance (n₀ i) (a₀ i)))
    (v : Paid F w₀ c₀ (fun i => allowance (n₀ i) (a₀ i))) :
    let out := fun i => pass ((input i,h₀ i,m₀ i),c₀ i)
    Paid F w₀ out (fun i => allowance (n₀ i) (a₀ i)) ∧ Fits n₀ a₀ out := by
  refine ⟨((z.pair (h.pair m)).pair v).seq (pay_pass _ ?_ (fun _ => enough ..) ?_),?_⟩
  · intro i
    exact (s i).width.trans (congrArg Prod.fst (w i)).symm
  · intro i
    dsimp only
    rw [w i]
    exact count_le _ _ ((l i).trans (s i).blocks)
  intro i
  exact (sameSize ((input i,h₀ i,m₀ i),c₀ i) (m₀ i)).trans (w i)

theorem lift_handle (s : ∀ i, Extent (n₀ i) (a₀ i) (input i))
    (z : Paid F w₀ input (fun i => allowance (n₀ i) (a₀ i)))
    (m : Paid F w₀ m₀ (fun i => allowance (n₀ i) (a₀ i))) :
    Paid F w₀ (fun i => handle (input i).1 (input i).2 (m₀ i))
      (fun i => allowance (n₀ i) (a₀ i)) :=
  (z.seq ((Fast.paid_cache input).mono (fun i => (s i).timing))).pair m

/-! The cost of each rectangular operation is paid on the same instance dimensions. -/
theorem lift_correct (w : Fits n₀ a₀ c₀)
    (h : Paid F w₀ ctx (fun i => allowance (n₀ i) (a₀ i)))
    (v : Paid F w₀ c₀ (fun i => allowance (n₀ i) (a₀ i))) :
    let out := fun i => (ctx i).corrected (c₀ i)
    Paid F w₀ out (fun i => allowance (n₀ i) (a₀ i)) ∧ Fits n₀ a₀ out := by
  refine ⟨(h.pair v).seq ((pay_correction _).mono ?_),fun i => w i⟩
  intro i
  dsimp only
  rw [w i]
  exact area_le _ _

theorem lift_shift (w : Fits n₀ a₀ c₀)
    (h : Paid F w₀ op₀ (fun i => allowance (n₀ i) (a₀ i)))
    (v : Paid F w₀ c₀ (fun i => allowance (n₀ i) (a₀ i))) :
    let out := fun i => shift (op₀ i) (c₀ i)
    Paid F w₀ out (fun i => allowance (n₀ i) (a₀ i)) ∧ Fits n₀ a₀ out := by
  refine ⟨(h.pair v).seq ((pay_shift _).mono ?_),fun i => w i⟩
  intro i
  dsimp only
  rw [w i]
  exact area_le _ _

theorem lift_output (w : Fits n₀ a₀ c₀)
    (v : Paid F w₀ c₀ (fun i => allowance (n₀ i) (a₀ i))) :
    Paid F w₀ (fun i => (grid (c₀ i),source (c₀ i)))
      (fun i => allowance (n₀ i) (a₀ i)) := by
  refine v.seq ((paid_grid _).mono ?_)
  intro i
  rw [w i];exact area_le _ _

/-! Generate every launch argument from two compact files and the old raw matrix. Three passes through compressed records suffice. -/
section

abbrev Stage (F : Type) := Mounted F × Diagonal F
abbrev Reference (F : Type) := Fast.Input F × Display F
abbrev Request (F : Type) := (Reference F × ℕ) × Stage F

namespace Request
variable (r : Request F)
abbrev old := r.1.1.1
abbrev original := r.1.1.2
abbrev val := r.1.2
abbrev current := r.2.1.1
abbrev op := r.2.2
def prev := handle r.old.1 r.old.2 r.val
def exposed := pass ((r.old,true,r.val),r.original)
def altered := r.prev.corrected r.exposed
def back := pass ((r.old,false,r.val),r.altered)
def moved := shift r.op r.back
def final := pass ((r.current,true,r.current.2.1.1),r.moved)
def dispatch := Observed.setup r.2.1 (source r.final) r.prev.quote r.prev.length (grid r.final)

structure Ready (n a : ℕ) (r : Request F) : Prop where
  old : Extent n a r.old
  current : Extent n a r.current
  good : r.original.1 = (n,a)
  next : r.val < r.old.2.1.1

variable {X₀ : ι → Request F}

set_option maxHeartbeats 800000 in
theorem paid (w : ∀ i, Ready (n₀ i) (a₀ i) (X₀ i)) :
    Paid F X₀ (fun i => (X₀ i).dispatch) (fun i => Observed.rate (n₀ i) (a₀ i)) := by
  let T := fun i => allowance (n₀ i) (a₀ i)
  have b : Budget T := fun _ => enough ..
  have y := Paid.input (F:=F) (a:=X₀) (T:=T)
  have u := y.fst.fst.fst
  have r := y.fst.snd
  have v := y.snd.fst.fst
  have p := Fixed.bit (F:=F) (X:=Request F) true
  have h := lift_handle (fun i => (w i).old) u r
  obtain ⟨q,ks⟩ := lift_pass (fun i => (w i).old) (fun i => (w i).good)
    (fun i => (w i).next.le) u (p.paid X₀ b) r y.fst.fst.snd
  obtain ⟨m,l⟩ := lift_correct ks h q
  obtain ⟨g,c⟩ := lift_pass (fun i => (w i).old) l (fun i => (w i).next.le)
    u ((Fixed.bit false).paid X₀ b) r m
  obtain ⟨d,s⟩ := lift_shift c y.snd.snd g
  obtain ⟨f,a⟩ := lift_pass (fun i => (w i).current) s (fun i => le_rfl)
    v (p.paid X₀ b) v.snd.fst.fst d
  have x := lift_output a f
  have e := h.thenFixed (fix_clock Fixed.var) b
  refine Paid.grow (T:=T) ?_ 20 (fun _ => by rw [Nat.cast_ofNat];exact le_rfl)
  exact (v.pair (x.snd.pair e)).pair (x.fst.pair y.snd.fst.snd)

end Request

end

end

/-! The operator used to transform a launch matrix can be recovered without retaining any dense change of coordinates. -/
section
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}
variable {vs' : Fast.Ranges} {op : Diagonal F}
local notation "u₀" => Old.replay τ y H
local notation "o₀" => cut (Prod.fst vs) k
local notation "b₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n y vs k

theorem recovered (v : Pulls D M (Gauge.relabel W G)) (h : IsUnit (dual M)) :
    (dual M)⁻¹ * (G * dual W) = D := by
  have b : (Matrix.toLin' Dᵀ).comp M = Gauge.relabel W G := LinearMap.ext v
  have t := congrArg dual b
  rw [Gauge.relabel,dual_comp,dual_comp,dual_shift,dual_shift] at t
  rw [← t,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mul]

theorem last_blade (e : Listed n a y vs)
    (v : Footprint r y.tape β root π p σ J C M) :
    blade n y vs vs.1.1 = dual M := by
  obtain ⟨_,_,_,h,w,_⟩ := v.saved
  rw [blade,e.good.partition.last]
  exact congrArg dual ((Old.final_basis h.taped v.size).trans w)

def request (y : Refill.File F) (vs : Fast.Ranges) (c : Display F) (k n : ℕ)
    (κ : Replace.Packet F) (π : Fin n → ℤ) (vs' : Fast.Ranges) (op : Diagonal F) :
    Request F := ((((y,vs),c),k),mount n y.rows κ y.root π vs',op)

theorem transformed (w : Listed n a y vs) (l : k ≤ vs.1.1)
    (e : Listed n a (emptyPage n a labels fees κ) vs')
    (v : Footprint r κ β root π p σ J C M)
    (g : GaugeAt τ op G) (s : Twins (Recording.label τ) (tones n a))
    (r₁ : Pulls D M (Gauge.relabel (Old.basis n y.tape o₀) G))
    (d : Displays a K x c) :
    Displays a (transport D K) (D *ᵥ x)
      (pass (((emptyPage n a labels fees κ,vs'),true,vs'.1.1),
        shift op (pass (((y,vs),false,k),c)))) := by
  have m := last_blade e v
  have h := e.regular le_rfl
  rw [m] at h
  have u := e.inverse le_rfl (g.shift s (w.direct l d))
  rw [m,transport_comp,transport_comp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc] at u
  rw [show (dual M)⁻¹ * (G * blade n y vs k) = D from recovered r₁ h] at u
  exact u

/-! The fixed old file, new leaf prices and old physical contacts determine every subsequent call. -/
section

def canonical (τ : Reprice.Task X n) : Mem ℕ :=
  padAxes (fun i => (Recording.label τ i).val) 0

structure DataAt (τ : Reprice.Task X n) (y : Refill.File F) (vs : Fast.Ranges)
    (c : Display F) (init : Fin n → ℤ) (H : Form F (Fin n → F)) : Prop where
  list : Listed n y.rows y vs
  extent : Extent n y.rows (y,vs)
  label : y.root = canonical τ
  pairs : Twins (Recording.label τ) (tones n y.rows)
  raw : Displays y.rows (physical H) 0 c
  flow : Schedule (Old.replay τ y H) (rowBits n y.rows) y.count vs.1
  start : CheckPoint τ (Old.replay τ y H) y.rows (rowBits n y.rows) init
    0 (firstTape F n) init init

theorem dataAt (e : Old.Source τ y r β π p init J C W)
    (b : Extent n y.rows (y,vs)) (t : Fast.Good y vs) (l : y.root = canonical τ)
    (d : Displays y.rows J 0 c) :
    ∃ H, Old.Scene τ y r β p init J C W vs.1 H ∧ DataAt τ y vs c init H := by
  obtain ⟨H,s⟩ := e.scene t.partition
  exact ⟨H,s,listed e.book b.width t,b,l,e.same,s.raw.symm ▸ d,s.flow,s.start⟩

namespace DataAt
variable (f₀ : DataAt τ y vs c init H)
include f₀

theorem focal (e : k < vs.1.1) :
    Focus y.rows y vs k (Recording.label τ) H :=
  ⟨f₀.list,fun i => by rw [f₀.label];exact pad_axis _ _ i,f₀.flow,e⟩

theorem exposed (e : k < vs.1.1) :
    Displays y.rows ((u₀).contact o₀) 0 (pass (((y,vs),true,k),c)) := by
  have t := f₀.list.inverse e.le f₀.raw
  rw [at_cut f₀.list f₀.flow e.le,Matrix.mulVec_zero] at t
  exact t

theorem ready (e : k < vs.1.1) (d : Indexed n y.rows κ vs') :
    Request.Ready n y.rows (request y vs c k n κ π vs' op) :=
  ⟨f₀.extent,⟨rfl,d.length,d.count⟩,f₀.raw.size,e⟩

end DataAt

end

/-! The generated rectangular input has the precise restricted and corrected form needed by the isolated motion. -/
section
local notation "r₀" => request y vs c k n κ π vs' op

theorem DataAt.display (f₀ : DataAt τ y vs c init H) (e : k < vs.1.1)
    (d : Indexed n y.rows κ vs') (g : GaugeAt τ op G)
    (v : Polished τ ((u₀).owner o₀) y.rows κ β ((u₀).contact o₀) D M
      (relabel ((u₀).basis o₀) G) π p ((u₀).price o₀) (rowBits n y.rows)) :
    Displays y.rows (transport D (corrected u₀ o₀ b₀ s₀)) (D *ᵥ origin u₀ o₀ b₀ s₀) (r₀).final := by
  obtain ⟨_,t⟩ := v.clean
  have x := listed (y:=emptyPage n y.rows y.root (padAxes π 0) κ)
    t rfl (d.good _ _)
  exact transformed f₀.list e.le x t g f₀.pairs v.table.link ((f₀.focal e).display (f₀.exposed e))

theorem DataAt.dispatch (f₀ : DataAt τ y vs c init H) (e : k < vs.1.1)
    (d : Indexed n y.rows κ vs') (g : GaugeAt τ op G)
    (v : Polished τ ((u₀).owner o₀) y.rows κ β ((u₀).contact o₀) D M
      (relabel ((u₀).basis o₀) G) π p ((u₀).price o₀) (rowBits n y.rows)) :
    (r₀).dispatch = Observed.setup (mount n y.rows κ (canonical τ) π vs')
      (padAxes (D *ᵥ origin u₀ o₀ b₀ s₀) 0) ((u₀).price o₀ s₀) ((u₀).limit o₀ b₀)
      (grid (r₀).final) := by
  rw [Request.dispatch,(f₀.display e d g v).padded]
  have a : (r₀).prev = handle y vs k := rfl
  have b : (r₀).2.1 = mount n y.rows κ (canonical τ) π vs' :=
    congrArg (fun w => mount n y.rows κ w π vs') f₀.label
  rw [a,b,f₀.list.quote e,f₀.list.elapsed e (Recording.label τ) H]
  rfl

end

/-! Recover the raw journey before turning the completed cabinet into an indexed output. -/
section

def extension (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (init : Fin n → ℤ)
    (cuts : Postorder.Split.Table) (k : ℕ) (G : Matrix (Fin n) (Fin n) F) (z : Cabinet F) :=
  let w := result n (conclude z)
  Gauge.Run τ u a (rowBits n a) init cuts (k+1)
    w.1 (rawFee n w.2.2) (Retie.price n (stack n (conclude z)).1 w.2.2) (axesMap τ w.2.1 * G)

local notation "j₀" => cut cuts k
local notation "t₀" => blockSize cuts k
local notation "a₀" => u.blockTop cuts k

set_option maxHeartbeats 180000 in
theorem journey (e : k < cuts.1)
    (x₀ : Gauge.Run τ u a (rowBits n a) init cuts k κ π p G)
    (v : Polished τ (u.owner j₀) a κ β (u.contact j₀) D M
      (Gauge.relabel (u.basis j₀) G) π p (u.price j₀) (rowBits n a))
    (j : Result τ (u.owner (j₀+t₀)) a a₀ (u.price j₀) (u.delay j₀ t₀)
      (restricted u j₀ t₀) D (u.columns j₀ t₀) (Gauge.relabel (u.basis j₀) G)
      (rowBits n a) κ π p (canonical τ) (padAxes π 0)
      (padAxes (D *ᵥ origin u j₀ t₀ a₀) 0) (u.limit j₀ t₀) z) :
    extension τ u a init cuts k G z := by
  have b : Journey τ (Gauge.shifted u G) a (rowBits n a) j₀ t₀ a₀ κ π p
      (record (Uncut.thin (conclude z))) (leafPrice n (Uncut.thin (conclude z)))
      (evalAt n (Uncut.thin (conclude z)).1.1.1.2) :=
    ⟨β,D,M,z,v.table,j,rfl,rfl,rfl⟩
  have g := Gauge.Run.step e x₀ b
  simp only [extension,Observed.result,Observed.next,Observed.stack,Gauge.resume,Gauge.charges,
    Gauge.quotes,Gauge.now,Gauge.turn] at g ⊢
  exact g

end

end

end NR53.Repair.Actual.Sparse
