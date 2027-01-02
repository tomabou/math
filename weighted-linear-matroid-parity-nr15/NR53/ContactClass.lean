import NR53.ContactProduct
import NR53.SpinShear
import NR53.PartialProgram
import NR53.MinTable

/-! Every recorded shear is a single row or column operation on the bipartite rectangle. The schedule is independent of all the values read from the work table. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Contacts
section
open Matrix Finset Skew

/-! One read per axis and binary size class suffices. A node cannot have two disjoint descendants in its own class. -/
section
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {M N A B K : Matrix I I F}
open Wedge Wedge.Spin
local notation "V" => I → F

section
local notation "D" => Ext F (I → F)
local notation "Symp" => (I → F) ≃ₗ[F] (I → F)
variable {C Z : Form F (I → F)} {g h : (I → F) ≃ₗ[F] (I → F)}
variable [DecidableEq H] {l : List H} {B₀ : Ext F (I → F) → Ext F (I → F)}
  {L : H → Matrix I I F} {P : H → Form F (I → F)} {R : H → I → I → Prop}
variable {S : H → Finset I} {x y : H} {m : H → (I → F) ≃ₗ[F] (I → F)}
open PartialMove
variable {d : I → ℕ} {r₀ c₀ : I → Prop} {T : Grid F} {a : Mem (PartialMove.Op F)}
variable {i j : I} {r : List H}

section

def level (S : H → Finset I) (x : H) := Nat.log 2 (S x).card

omit [DecidableEq I] [Fintype I] [DecidableEq H] in
theorem half (h : i ∈ S y) (d : level S x = level S y) :
    (S x).card < 2*(S y).card := by
  have p := Nat.lt_pow_succ_log_self (by decide : 1<2) (S x).card
  unfold level at d
  rw [d,pow_succ] at p
  have k := Nat.pow_log_le_self 2 (Finset.card_pos.mpr ⟨_,h⟩).ne'
  omega

end

/-! The computed read time uses a scalar minimum. For an off-child entry the later of the two axis reads is scheduled exactly at the prescribed node. -/
section

abbrev Mask := Mem (Mem Bool)

def firstRead (n b : ℕ) (e : Mem ℕ) (q : Mask) (i : ℕ) :=
  leastTime n n fun k => if decide (e k = b) && q k i then k else n

variable {q : Mask} {e : Mem ℕ} {n t : ℕ}

end

end

/-! In each binary size class take the later sample of the two endpoints. The resulting entry is read immediately before the first common node. -/
section
local notation "Symp" => (I → F) ≃ₗ[F] (I → F)
variable {C Z : Form F (I → F)} {g h : (I → F) ≃ₗ[F] (I → F)}
variable [DecidableEq H] {l : List H} {B₀ : Ext F (I → F) → Ext F (I → F)}
  {L : H → Matrix I I F} {P : H → Form F (I → F)} {R : H → I → I → Prop}
variable {S : H → Finset I} {x y : H} {m : H → (I → F) ≃ₗ[F] (I → F)}
open PartialMove
variable {d : I → ℕ} {r₀ c₀ : I → Prop} {T : Grid F} {a : Mem (PartialMove.Op F)}
variable {i j : I} {r : List H}
namespace Batch

abbrev Input (F : Type) := (ℕ × ℕ) × Grid F × Mem (PartialMove.Op F) × Mem ℕ × Mask × Mask

def n (z : Input F) := z.1.1
def t (z : Input F) := z.1.2
def tags (z : Input F) := z.2.2.2.1
def rows (z : Input F) := z.2.2.2.2.1
def cols (z : Input F) := z.2.2.2.2.2
def layers (z : Input F) := logFactor (2*t z)+1
def request (b m n : ℕ) (q : Mask) (e : Mem ℕ) : Mem ℕ :=
  tab 0 m (fun i => firstRead n b e q i)
def requests (m : ℕ) (w : Mem ℕ) : Reads := tab (0,0) m (fun i => (i,w i))

def row (z : Input F) (b : ℕ) := request b (n z) (n z) (rows z) (tags z)
def col (z : Input F) (b : ℕ) := request b (t z) (n z) (cols z) (tags z)

def task (z : Input F) (r c : Mem ℕ) : PartialMove.Job F :=
  (z.1,z.2.1,z.2.2.1,requests (n z) r,requests (t z) c)

def combine (n t : ℕ) (r c : Mem ℕ) (U W : Grid F) :=
  rectangle n t fun i j => if c j < r i then U i j else W i j

def layer (z : Input F) (b : ℕ) :=
  combine (n z) (t z) (row z b) (col z b)
    (PartialMove.solve (task z (row z b) (fun _ => n z)))
    (PartialMove.solve (task z (fun _ => n z) (col z b)))

def solve (z : Input F) := tab (fun _ _ => 0) (layers z) (layer z)

structure Ready (z : Input F) : Prop where
  pos : 0 < n z
  box : n z ≤ t z
  known : Known z.2.2.1 0 (n z) (t z)

variable {z : Input F}

theorem sample (v : Ready z) (r c : Mem ℕ) {i j : ℕ}
    (a : i < n z) (b : j < t z) :
    PartialMove.solve (task z r c) i j =
      execute z.2.1 z.2.2.1 (min (n z) (min (r i) (c j))) i j := by
  have h := exact_result (D:=z.2.1) (requests (n z) r) (requests (t z) c)
    (computed (v.pos.trans_le v.box) v.known)
  have w := h i a j b (by simpa [requests,a] using a.trans_le v.box) (by simp [requests,b])
  simp only [time,requests,tab_in _ _ a,tab_in _ _ b] at w
  exact w

theorem at_layer (v : Ready z) (b : ℕ) {i j k : ℕ}
    (a : i < n z) (c : j < t z) (u : k ≤ n z)
    (time : max (firstRead (n z) b (tags z) (rows z) i)
      (firstRead (n z) b (tags z) (cols z) j) = k) :
    layer z b i j = execute z.2.1 z.2.2.1 k i j := by
  have m : max (row z b i) (col z b j) = k := by
    simpa only [row,col,request,tab_in _ _ a,tab_in _ _ c] using time
  rw [layer,combine,rectangle_in _ a c]
  split
  · rw [sample v _ _ a c,show min (n z) (min (row z b i) (n z)) = k by omega]
  · rw [sample v _ _ a c,show min (n z) (min (n z) (col z b j)) = k by omega]

end Batch
end

end

end

/-! The two read schedules are computed by charged scalar comparisons. Column reads may outnumber the operations. -/
section
open Matrix Finset Elim PartialMove
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {s : ℝ} {x : I → X}
namespace Batch
variable {z : I → Input F} {p b : I → ℕ}
  {r c : I → Mem ℕ} {q : I → Mask}

def cost (s : ℝ) (z : I → Input F) := WideChoice.invoice s (n ∘ z) (t ∘ z)

variable (h : Dense F s (n ∘ z) (t ∘ z)) (hz : Paid F x z (cost s z))
include h hz

theorem paid_request (hb : Paid F x b (cost s z))
    (hp : Paid F x p (cost s z)) (e : ∀ i, p i ≤ t (z i))
    (hq : Paid F x q (cost s z)) :
    Paid F x (fun i => request (b i) (p i) (n (z i)) (q i) (tags (z i))) (cost s z) := by
  let A := ℕ × ℕ × ℕ × Mask × Mem ℕ
  have u := Fixed.var (F:=F) (X:=A)
  have v := Fixed.var (F:=F) (X:=(A × ℕ) × ℕ)
  have w := v.fst.fst.snd.snd
  have f := ((w.snd.snd.get v.snd).eq v.fst.fst.fst).both
    ((w.snd.fst.get v.snd).get v.fst.snd)
  let T := fun i => 2*cost s z i
  have g : Budget T := fun i => by
    have l : 1 ≤ cost s z i := h.limit i
    unfold T; linarith
  have d (i : I) : (p i:ℝ)*((n (z i):ℝ)+1) ≤ T i := by
    obtain ⟨_,a,c⟩ := WideChoice.panel (h.pos i) (h.box i) h.gt.le
    have r : (p i:ℝ) ≤ t (z i) := Nat.cast_le.mpr (e i)
    have b := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (n (z i)))
    unfold T cost WideChoice.invoice
    simp only [Function.comp_apply] at *
    linarith
  apply (hb.pair (hp.pair (hz.fst.fst.pair (hq.pair hz.snd.snd.snd.fst)))).seq
  exact (u.snd.fst.minTable u.snd.snd.fst (Fixed.left.seq u.snd.snd.fst)
    (f.branch v.snd w.fst) _ g d).grow 2 (fun i => by simp [T])

theorem paid_task (hr : Paid F x r (cost s z)) (hc : Paid F x c (cost s z)) :
    Paid F x (fun i => PartialMove.solve (task (z i) (r i) (c i))) (cost s z) := by
  have a := Fixed.var (F:=F) (X:=ℕ × Mem ℕ)
  have l := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ) × ℕ)
  have v := (Fixed.num 0).pair (Fixed.num 0) (F:=F) (X:=ℕ × Mem ℕ)
  have e := l.snd.pair (l.fst.snd.get l.snd)
  have y := fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le
  have b := (hz.fst.fst.pair hr).seq (a.fst.payTab v e _ h.limit (fun i => (y i).1))
  have d := (hz.fst.snd.pair hc).seq (a.fst.payTab v e _ h.limit (fun i => (y i).2.1))
  exact (hz.fst.pair (hz.snd.fst.pair (hz.snd.snd.fst.pair (b.pair d)))).seq
    (PartialMove.paid (fun i => task (z i) (r i) (c i)) h)

end Batch
end

/-! The entire output is indexed by size class and two scalar labels. Every inter-child entry is served, even when several branches have the same size or reuse the same pivot. -/
section
open Matrix Finset Skew
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {M N A B K : Matrix I I F}
open Wedge Wedge.Spin
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Symp" => (I → F) ≃ₗ[F] (I → F)
variable {C Z : Form F (I → F)} {g h : (I → F) ≃ₗ[F] (I → F)}
variable [DecidableEq H] {l : List H} {B₀ : Ext F (I → F) → Ext F (I → F)}
  {L : H → Matrix I I F} {P : H → Form F (I → F)} {R : H → I → I → Prop}
variable {S : H → Finset I} {x y : H} {m : H → (I → F) ≃ₗ[F] (I → F)}
open PartialMove
variable {d : I → ℕ} {r₀ c₀ : I → Prop} {T : Grid F} {a : Mem (PartialMove.Op F)}
variable {i j : I} {r : List H}
namespace Batch
variable {z : Input F}

end Batch
end

/-! Run two scheduled passes per size class. All scalar comparisons for selecting the later sample are charged. -/
section
open Matrix Finset Elim PartialMove
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {s : ℝ} {x : I → X}
namespace Batch
variable {z : I → Input F} {p b : I → ℕ}
  {r c : I → Mem ℕ} {q : I → Mask}

theorem paid_layer (h : Dense F s (n ∘ z) (t ∘ z)) (hz : Paid F x z (cost s z))
    (hb : Paid F x b (cost s z)) :
    Paid F x (fun i => layer (z i) (b i)) (cost s z) := by
  have a := hz.snd.snd.snd.snd
  have u := paid_request h hz hb hz.fst.fst h.box a.fst
  have v := paid_request h hz hb hz.fst.snd (fun _ => le_rfl) a.snd
  have w := hz.fst.fst.thenFixed Fixed.var.empty h.limit
  have l := paid_task h hz u w
  have g := paid_task h hz w v
  let A := (ℕ × ℕ) × Mem ℕ × Mem ℕ × Grid F × Grid F
  have y := Fixed.var (F:=F) (X:=A)
  have k := Fixed.var (F:=F) (X:=(A × ℕ) × ℕ)
  have q := k.fst.fst.snd
  have r := q.snd.snd
  have f := Fixed.by_test ((q.snd.fst.get k.snd).lt (q.fst.get k.fst.snd))
    ((r.fst.get k.fst.snd).get k.snd) ((r.snd.get k.fst.snd).get k.snd)
  exact (hz.fst.pair (u.pair (v.pair (l.pair g)))).seq
    (y.fst.fst.payRect y.fst.snd f _ h.limit
      (fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le))

def bound (s : ℝ) (z : Input F) := (layers z:ℝ) * WideChoice.tariff s (n z) (t z)

theorem paid (h : Dense F s (n ∘ z) (t ∘ z)) :
    Paid F z (fun i => solve (z i)) (fun i => bound s (z i)) := by
  let T := fun i => bound s (z i)
  have e (i : I) : ((layers (z i)):ℝ) ≤ T i :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (h.limit i)
  have v : Budget T := fun i => le_trans (by simp [layers]) (e i)
  have k := Fixed.var (F:=F) (X:=Input F)
  have q := (((Fixed.num 2).times k.fst.snd).asInt.paid z v).seq
    (paid_log F (fun i => 2*t (z i)) v (fun i => by
      refine le_trans ?_ (e i)
      simp [layers]))
  have u := q.thenFixed (Fixed.var.inc (.num 1)) v
  refine Paid.tabulate (n:=layers ∘ z) (f:=fun i => layer (z i)) v h.limit 1
    (fun i => by simp only [bound,Function.comp_apply,WideChoice.invoice,Nat.cast_one,one_mul]; exact le_rfl)
    u ((Fixed.lit 0).empty.empty.paid z v) ?_
  have a := Paid.input (F:=F) (a:=fun j : Tick (layers ∘ z) => (z j.1,j.2.val))
    (T:=fun j => cost s z j.1)
  exact paid_layer (s:=s) (z:=fun j : Tick (layers ∘ z) => z j.1)
    ⟨h.prod,h.gt,fun j => h.pos j.1,fun j => h.box j.1⟩ a.fst a.snd

end Batch
end

end NR53.Contacts
