import WLMI.PivotBits.Wide

/-!
# A costed test for wide-panel pivots

No price invariant is required for the bit estimate. Only the full pivot
entry, sparse part and allocated sizes matter. Structural properties of
unused coordinates follow by induction.
-/
noncomputable section
namespace WLMI.PivotBits.Wide
open WLMI.Panel WLMI.Model WLMI.Model.Build WLMI.Height
variable {K : Type} [Field K] {n d k l τ m : ℕ}
    {w : Base K n d} {z : Journal K n d k}
    {i : Fin n} {e : Fin (n+n)} {hk : 0 < k}

structure Buffered (z : Journal K n d k) : Prop where
  len : z.count < k
  room : Space z.B.1 z.s
  slots : ∀ t, z.count ≤ t.val → Fresh z.B.2 t

theorem initial (hk : 0 < k) (hs : Space w m) :
    Buffered (Panel.empty k w,m,0) :=
  ⟨hk,hs,fun _ _ => ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩⟩

theorem save_space {B : Pack K n d k} {s : ℕ} (hs : Space B.1 s) :
    Space (Panel.save B s) (s+(k+k)) :=
  ⟨fun u => extend_quiet (hs.1 u) _, fun f => extend_quiet (hs.2 f) _⟩

variable [DecidableEq K]

def permit (z : Journal K n d k) (i : Fin n) (e : Fin (n+n)) : Bool :=
  decide (z.s + (z.count+z.count) + 2 ≤ d) &&
    decide (locate z.B.1.1 e = none) && !decide (Panel.value z.B i e = 0)

theorem permit_iff : permit z i e = true ↔
    span z + 2 ≤ d ∧ (∀ u, z.B.1.1 u ≠ some e) ∧ Panel.value z.B i e ≠ 0 := by
  have h : locate z.B.1.1 e = none ↔ ∀ u, z.B.1.1 u ≠ some e := by
    constructor
    · exact Panel.not_found
    · intro ha
      cases he : locate z.B.1.1 e with
      | none => rfl
      | some j => exact (ha _ (Layer.locate_mem he)).elim
  simp [permit,span,two_mul,h,and_assoc]

abbrev Test (K : Type) (n d k : ℕ) :=
  Journal K n d k × Fin n × Fin (n+n) × ℕ

def checkFee (n d k : ℕ) := 1000*(n+1) + 1180*(k+1)*(d+k+1)

/-- Full unmasked probe, sparse-column scan and capacity check. -/
def checkCode (hk : 0 < k) :
    Build K (fun z : Test K n d k => permit z.1 z.2.1 z.2.2.1) (checkFee n d k) := by
  apply Build.limit
  · unfold permit Journal.B Journal.s Journal.count
    apply bandB
    · apply bandB
      · apply natLE
        · apply nadd
          · apply nadd
            · scalar
            · apply nadd <;> scalar
          · exact natural 2
        · exact natural d
      · apply Build.empty
        apply locateCode <;> scalar
    · apply bn; apply isZero
      apply Build.seq (q:=Panel.valueCode)
        (f:=fun z : Test K n d k => (z.1.1,(⟨0,hk⟩ : Fin k),z.2))
      exact pair (atom .fst).proj₁ (pair (atom (.index _)) (atom .snd))
  · unfold checkFee; omega

theorem accepted (hz : Buffered z) (hp : permit z i e = true)
    (hist : Steps w k z.B m) (hk : 0 < k) (v : ℕ) :
    Steps w k (entry hk z i e v).B (m+1) := by
  obtain ⟨_,he,hn⟩ := permit_iff.mp hp
  exact hist.push (hz.slots _ (tip_val hk hz.len).ge) he hn v

variable {H : Press K l n d k τ} {α : WLMI.Flag.Alphabet K l}

/-- The logical product equations are the only requirement on a flush.
In particular the result applies whenever the validated maps implement
the two products, including an otherwise unsuccessful trial. -/
def Exact (H : Press K l n d k τ) (α : WLMI.Flag.Alphabet K l) : Prop :=
  ∀ B s, Panel.flush H α B s = Panel.save B s

theorem exact_good (H : Press K l n d k τ) (α : Weave.Good K l) :
    Exact H α.val := Panel.flush_ok H α

theorem buffered_put (hz : Buffered z) (hp : permit z i e = true) (hist : Steps w k z.B m)
    (hk : 0 < k) (v : ℕ) (hf : Exact H α) :
    Buffered (Panel.put H hk α z i e v) ∧
      (Steps w k (Panel.put H hk α z i e v).B (m+1) ∨
       Steps w k (Panel.put H hk α z i e v).B (m+2)) := by
  have hnew := accepted hz hp hist hk v
  have hr : Space (entry hk z i e v).B.1 z.s := hz.room
  unfold Panel.put Panel.roll
  split
  · rename_i hfull
    have hroom := (permit_iff.mp hp).1
    have heq : z.count + 1 = k := hfull
    have hfit : z.s + (k+k) ≤ d := by unfold span at hroom; omega
    rw [hf]
    exact ⟨initial hk (save_space hr),.inr (hnew.save hr hfit)⟩
  · rename_i hpartial
    have hne : z.count + 1 ≠ k := hpartial
    have hm := hz.len
    refine ⟨⟨show z.count + 1 < k by omega,hr,?_⟩,.inl hnew⟩
    intro u hu
    change z.count + 1 ≤ u.val at hu
    have hneq : u ≠ tip hk z.count := by
      intro eq
      rw [eq,tip_val hk hm] at hu
      omega
    exact Panel.Fresh.other (hz.slots u (by omega)) hneq

/-- Reset of a possibly partial buffer, including at a phase boundary. -/
def cleared (H : Press K l n d k τ) (α : WLMI.Flag.Alphabet K l)
    (z : Journal K n d k) : Journal K n d k :=
  (Panel.empty k (Panel.flush H α z.B z.s),z.s+(k+k),0)

theorem buffered_clear (hz : Buffered z) (hs : z.s + (k+k) ≤ d)
    (hist : Steps w k z.B m) (hf : Exact H α) :
    Buffered (cleared H α z) ∧ Steps w k (cleared H α z).B (m+1) := by
  unfold cleared
  rw [hf]
  exact ⟨initial (Nat.zero_lt_of_lt hz.len) (save_space hz.room),hist.save hz.room hs⟩

/-- A prefix of accepted commands. Checks may fail immediately afterwards. -/
inductive Accepted (H : Press K l n d k τ) (α : WLMI.Flag.Alphabet K l)
    (hk : 0 < k) (w : Base K n d) : Journal K n d k → ℕ → Prop
  | start {s} (hs : Space w s) : Accepted H α hk w (Panel.empty k w,s,0) 0
  | put {z p i e} (h : Accepted H α hk w z p) (hp : permit z i e = true) (v : ℕ) :
      Accepted H α hk w (Panel.put H hk α z i e v) (p+1)
  | clear {z p} (h : Accepted H α hk w z p) (hs : z.s + (k+k) ≤ d) :
      Accepted H α hk w (cleared H α z) (p+1)

theorem Accepted.sound (hist : Accepted H α hk w z m) (hf : Exact H α) :
    Buffered z ∧ ∃ j ≤ 2*m, Steps w k z.B j := by
  induction hist with
  | start hs => exact ⟨initial hk hs,0,by omega,.start⟩
  | put _ hp v ih =>
    obtain ⟨hz,j,hj,hr⟩ := ih
    obtain ⟨hbuf,h|h⟩ := buffered_put hz hp hr hk v hf
    · exact ⟨hbuf,j+1,by omega,h⟩
    · exact ⟨hbuf,j+2,by omega,h⟩
  | clear _ hs ih =>
    obtain ⟨hz,j,hj,hr⟩ := ih
    obtain ⟨hbuf,h⟩ := buffered_clear hz hs hr hf
    exact ⟨hbuf,j+1,by omega,h⟩

theorem Accepted.height {g : Gauge K} {b : ℕ} (hist : Accepted H α hk w z m)
    (hf : Exact H α) (hb : Joint g (BaseCells w) b) :
    Joint g (Factors z.B) (b+2*m*stepCost g (chartCost g n d b)) ∧
    Joint g (Records z.B) (2*m * recordRate g k (chartCost g n d b) b (2*m)) ∧
    Table g (dict z.B) (chartCost g n d b) := by
  obtain ⟨_,j,hj,hs⟩ := hist.sound hf
  exact ⟨(hs.factors hb).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) b),
    (hs.records hb hj).mono (Nat.mul_le_mul_right _ hj), hs.table hb⟩

end WLMI.PivotBits.Wide
